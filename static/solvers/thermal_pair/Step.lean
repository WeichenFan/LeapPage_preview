import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 3, [
    .bin .add 3 4,
    .lit 0x4072526666666666 (5863) 20,
    .bin .sub 6 0,
    .bin .add 2 7,
    .bin .sub 6 1,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 9 10,
    .bin .add 5 11,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 1 0,
    .bin .mul 13 14,
    .bin .add 8 15,
    .bin .sub 12 15,
    .lit 0x3f2a36e2eb1c432d (1) 5000,
    .bin .mul 16 18,
    .bin .add 0 19,
    .lit 0x3f20624dd2f1a9fc (1) 8000,
    .bin .mul 17 21,
    .bin .add 1 22,
    .bin .sub 6 20,
    .bin .add 2 24,
    .bin .sub 23 20,
    .bin .mul 13 26,
    .bin .add 25 27,
    .bin .add 16 28,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .mul 29 30,
    .bin .add 0 31,
    .bin .sub 6 23,
    .bin .mul 10 33,
    .bin .add 5 34,
    .bin .sub 35 27,
    .bin .add 17 36,
    .lit 0x3f10624dd2f1a9fc (1) 16000,
    .bin .mul 37 38,
    .bin .add 1 39,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x408f400000000000 (1000) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x40c3880000000000 (10000) 1],
  [32, 40], [⟨.ge, 0, 41⟩, ⟨.le, 0, 42⟩, ⟨.ge, 1, 41⟩, ⟨.le, 1, 42⟩, ⟨.ge, 2, 43⟩, ⟨.le, 2, 44⟩, ⟨.ge, 3, 43⟩, ⟨.le, 3, 44⟩, ⟨.ge, 4, 43⟩, ⟨.le, 4, 44⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 67, 129, 29, [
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
    .ldF 127 7 0,
    .ldF 128 7 8,
    .cvta 11 2,
    .madw 13 1 24 11,
    .ldF 13 13 0,
    .ldF 14 13 8,
    .ldF 15 13 16,
    .bin .add 16 14 15,
    .immF 28 0,
    .bit .ge 15 13 28,
    .imm32 66 1,
    .and32 16 66 15,
    .immF 30 4666723172467343360,
    .bit .le 19 13 30,
    .and32 20 16 19,
    .bit .ge 23 14 28,
    .and32 24 20 23,
    .bit .le 27 14 30,
    .and32 28 24 27,
    .bit .ge 31 15 28,
    .and32 32 28 31,
    .bit .le 35 15 30,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 66 1,
    .imm32 64 0,
    .movF 125 128,
    .movF 126 127], .next⟩,
  ⟨some 3, true, [
    .and32 42 66 36,
    .immF 95 4643864765530531430,
    .bin .sub 31 95 126,
    .bin .add 34 13 31,
    .bin .sub 37 95 125,
    .immF 98 4611686018427387904,
    .bin .mul 40 37 98,
    .bin .add 43 16 40,
    .bin .sub 46 125 126,
    .immF 80 4617315517961601024,
    .bin .mul 49 80 46,
    .bin .add 52 34 49,
    .bin .sub 55 43 49,
    .immF 60 4551510721646314285,
    .bin .mul 58 52 60,
    .bin .add 61 126 58,
    .immF 66 4548743710035257852,
    .bin .mul 64 55 66,
    .bin .add 67 125 64,
    .bin .sub 70 95 61,
    .bin .add 73 13 70,
    .bin .sub 76 67 61,
    .bin .mul 79 80 76,
    .bin .add 82 73 79,
    .bin .add 85 52 82,
    .immF 90 4547007122018943789,
    .bin .mul 88 85 90,
    .bin .add 127 126 88,
    .bin .sub 94 95 67,
    .bin .mul 97 98 94,
    .bin .add 100 16 97,
    .bin .sub 103 100 79,
    .bin .add 106 55 103,
    .immF 111 4544240110407887356,
    .bin .mul 109 106 111,
    .bin .add 128 125 109,
    .immF 120 4641240890982006784,
    .bit .ge 45 126 120,
    .and32 46 42 45,
    .immF 122 4652007308841189376,
    .bit .le 49 126 122,
    .and32 50 46 49,
    .bit .ge 53 125 120,
    .and32 54 50 53,
    .bit .le 57 125 122,
    .and32 66 54 57,
    .add32 64 64 1,
    .setpR .lt 3 64 8,
    .movF 125 128,
    .movF 126 127], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 18 3,
    .madw 20 1 16 18,
    .cvta 22 4,
    .madw 24 1 4 22,
    .stF 20 0 127,
    .stF 20 8 128,
    .st32 24 0 66], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 5, 6, 10, 13, 18, 21, 30, 38, 41, 42, 43, 44],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 4, 5, 0, 4, 0, 0, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 0],
  [0, 0, 0, 0],
  [0, 0, 7, 8, 9, 0, 11, 12, 14, 0, 15, 16, 17, 0, 19, 20, 0, 22, 23, 24, 25, 26, 27, 28, 29, 0, 31, 32, 33, 34, 35, 36, 37, 0, 39, 40, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(126, (.val 0)), (13, (.val 2)), (125, (.val 1)), (16, (.val 5))], [(66, (.flg true 0)), (36, (.flg false 1008)), (64, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(127, (.val 0)), (128, (.val 1))], [(1, .env), (66, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 u0 u1 u2 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 : ℝ)
    (ex5 : x5 = (u1 + u2))
    (ex6 : x6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (ex7 : x7 = (x6 - s0))
    (ex8 : x8 = (u0 + x7))
    (ex9 : x9 = (x6 - s1))
    (ex10 : x10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (x5 + x11))
    (ex13 : x13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = (s1 - s0))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x8 + x15))
    (ex17 : x17 = (x12 - x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (ex19 : x19 = (x16 * x18))
    (ex20 : x20 = (s0 + x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (ex22 : x22 = (x17 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex24 : x24 = (x6 - x20))
    (ex25 : x25 = (u0 + x24))
    (ex26 : x26 = (x23 - x20))
    (ex27 : x27 = (x13 * x26))
    (ex28 : x28 = (x25 + x27))
    (ex29 : x29 = (x16 + x28))
    (ex30 : x30 = ((1:ℤ):ℝ)/((10000:ℕ):ℝ))
    (ex31 : x31 = (x29 * x30))
    (ex32 : x32 = (s0 + x31))
    (ex33 : x33 = (x6 - x23))
    (ex34 : x34 = (x10 * x33))
    (ex35 : x35 = (x5 + x34))
    (ex36 : x36 = (x35 - x27))
    (ex37 : x37 = (x17 + x36))
    (ex38 : x38 = ((1:ℤ):ℝ)/((16000:ℕ):ℝ))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s1 + x39))
    (ey0 : y0 = ((500:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x32 * y0))
    (ey2 : y2 = ((800:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (x40 * y2))
    (ey4 : y4 = (y1 + y3))
    (ey5 : y5 = (u1 + u2))
    (ey6 : y6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (ey7 : y7 = (y6 - s0))
    (ey8 : y8 = (y6 - s1))
    (ey9 : y9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey10 : y10 = (y8 * y9))
    (ey11 : y11 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (s1 - s0))
    (ey13 : y13 = (y11 * y12))
    (ey14 : y14 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (ey15 : y15 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (ey16 : y16 = (u0 + y13))
    (ey17 : y17 = (y7 + y16))
    (ey18 : y18 = (s0 - s1))
    (ey19 : y19 = (y11 * y18))
    (ey20 : y20 = (y5 + y19))
    (ey21 : y21 = (y10 + y20))
    (ey22 : y22 = (y14 * y17))
    (ey23 : y23 = (s0 + y22))
    (ey24 : y24 = (y15 * y21))
    (ey25 : y25 = (s1 + y24))
    (ey26 : y26 = (s0 - y6))
    (ey27 : y27 = (y23 - y6))
    (ey28 : y28 = (y26 + y27))
    (ey29 : y29 = (s1 - y6))
    (ey30 : y30 = (y25 - y6))
    (ey31 : y31 = (y29 + y30))
    (ey32 : y32 = (y9 * y31))
    (ey33 : y33 = (y28 + y32))
    (ey34 : y34 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey35 : y35 = (y33 * y34))
    (ey36 : y36 = (s0 * y0))
    (ey37 : y37 = (s1 * y2))
    (ey38 : y38 = (y36 + y37))
    (ey39 : y39 = (u0 + y5))
    (ey40 : y40 = (y39 - y35))
    (ey41 : y41 = ((1:ℤ):ℝ)/((10:ℕ):ℝ))
    (ey42 : y42 = (y40 * y41))
    (ey43 : y43 = (y38 + y42))
    : y4 = y43 := by
  have h10 : x7 = 5863/20 - s0 := by linear_combination ex7 + ex6
  have h11 : x8 = 5863/20 - s0 + u0 := by linear_combination ex8 + h10
  have h12 : x9 = 5863/20 - s1 := by linear_combination ex9 + ex6
  have h13 : x11 = 5863/10 - 2*s1 := by linear_combination ex11 + (x10)*h12 + (5863/20 - s1)*ex10
  have h14 : x12 = 5863/10 - 2*s1 + u1 + u2 := by linear_combination ex12 + ex5 + h13
  have h15 : x15 = -5*s0 + 5*s1 := by linear_combination ex15 + (x14)*ex13 + (5)*ex14
  have h16 : x16 = 5863/20 - 6*s0 + 5*s1 + u0 := by linear_combination ex16 + h11 + h15
  have h17 : x17 = 5863/10 + 5*s0 - 7*s1 + u1 + u2 := by linear_combination ex17 + h14 - h15
  have h18 : x19 = 5863/100000 - 3/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex19 + (x18)*h16 + (5863/20 - 6*s0 + 5*s1 + u0)*ex18
  have h19 : x20 = 5863/100000 + 2497/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex20 + h18
  have h20 : x24 = 29309137/100000 - 2497/2500*s0 - 1/1000*s1 - 1/5000*u0 := by linear_combination ex24 + ex6 - h19
  have h21 : x25 = 29309137/100000 - 2497/2500*s0 - 1/1000*s1 + 4999/5000*u0 := by linear_combination ex25 + h20
  have h22 : x22 = 5863/80000 + 1/1600*s0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex22 + (x21)*h17 + (5863/10 + 5*s0 - 7*s1 + u1 + u2)*ex21
  have h23 : x23 = 5863/80000 + 1/1600*s0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex23 + h22
  have h24 : x26 = 5863/400000 - 39927/40000*s0 + 1597/1600*s1 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex26 + h23 - h19
  have h25 : x27 = 5863/80000 - 39927/8000*s0 + 1597/320*s1 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex27 + (x26)*ex13 + (5)*h24
  have h26 : x28 = 117265863/400000 - 239587/40000*s0 + 39917/8000*s1 + 2497/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex28 + h21 + h25
  have h27 : x29 = 234525863/400000 - 479587/40000*s0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex29 + h16 + h26
  have h28 : x31 = 234525863/4000000000 - 479587/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination ex31 + (x30)*h27 + (234525863/400000 - 479587/40000*s0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2)*ex30
  have h29 : x32 = 234525863/4000000000 + 399520413/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination ex32 + h28
  have h30 : x33 = 23446137/80000 - 1/1600*s0 - 7993/8000*s1 - 1/8000*u1 - 1/8000*u2 := by linear_combination ex33 + ex6 - h23
  have h31 : x34 = 23446137/40000 - 1/800*s0 - 7993/4000*s1 - 1/4000*u1 - 1/4000*u2 := by linear_combination ex34 + (x33)*ex10 + (2)*h30
  have h32 : x35 = 23446137/40000 - 1/800*s0 - 7993/4000*s1 + 3999/4000*u1 + 3999/4000*u2 := by linear_combination ex35 + ex5 + h31
  have h33 : x36 = 46886411/80000 + 39917/8000*s0 - 55911/8000*s1 + 1/1000*u0 + 7993/8000*u1 + 7993/8000*u2 := by linear_combination ex36 + h32 - h25
  have h34 : x37 = 93790411/80000 + 79917/8000*s0 - 111911/8000*s1 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2 := by linear_combination ex37 + h17 + h33
  have h35 : x39 = 93790411/1280000000 + 79917/128000000*s0 - 111911/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination ex39 + (x38)*h34 + (93790411/80000 + 79917/8000*s0 - 111911/8000*s1 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2)*ex38
  have h36 : x40 = 93790411/1280000000 + 79917/128000000*s0 + 127888089/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination ex40 + h35
  have h37 : y1 = 234525863/8000000 + 399520413/800000*s0 + 79917/160000*s1 + 4997/50000*u0 + 1/32000*u1 + 1/32000*u2 := by linear_combination ey1 + (y0)*h29 + (234525863/4000000000 + 399520413/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2)*ey0
  have h38 : y3 = 93790411/1600000 + 79917/160000*s0 + 127888089/160000*s1 + 1/20000*u0 + 15993/160000*u1 + 15993/160000*u2 := by linear_combination ey3 + (y2)*h36 + (93790411/1280000000 + 79917/128000000*s0 + 127888089/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2)*ey2
  have h39 : y26 = -5863/20 + s0 := by linear_combination ey26 - ey6
  have h40 : y7 = 5863/20 - s0 := by linear_combination ey7 + ey6
  have h41 : y13 = -5*s0 + 5*s1 := by linear_combination ey13 + (y12)*ey11 + (5)*ey12
  have h42 : y16 = -5*s0 + 5*s1 + u0 := by linear_combination ey16 + h41
  have h43 : y17 = 5863/20 - 6*s0 + 5*s1 + u0 := by linear_combination ey17 + h40 + h42
  have h44 : y22 = 5863/100000 - 3/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ey22 + (y17)*ey14 + (1/5000)*h43
  have h45 : y23 = 5863/100000 + 2497/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ey23 + h44
  have h46 : y27 = -29309137/100000 + 2497/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ey27 + h45 - ey6
  have h47 : y28 = -58624137/100000 + 4997/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ey28 + h39 + h46
  have h48 : y29 = -5863/20 + s1 := by linear_combination ey29 - ey6
  have h49 : y8 = 5863/20 - s1 := by linear_combination ey8 + ey6
  have h50 : y10 = 5863/10 - 2*s1 := by linear_combination ey10 + (y9)*h49 + (5863/20 - s1)*ey9
  have h51 : y19 = 5*s0 - 5*s1 := by linear_combination ey19 + (y18)*ey11 + (5)*ey18
  have h52 : y20 = 5*s0 - 5*s1 + u1 + u2 := by linear_combination ey20 + ey5 + h51
  have h53 : y21 = 5863/10 + 5*s0 - 7*s1 + u1 + u2 := by linear_combination ey21 + h50 + h52
  have h54 : y24 = 5863/80000 + 1/1600*s0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ey24 + (y21)*ey15 + (1/8000)*h53
  have h55 : y25 = 5863/80000 + 1/1600*s0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ey25 + h54
  have h56 : y30 = -23446137/80000 + 1/1600*s0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ey30 + h55 - ey6
  have h57 : y31 = -46898137/80000 + 1/1600*s0 + 15993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ey31 + h48 + h56
  have h58 : y32 = -46898137/40000 + 1/800*s0 + 15993/4000*s1 + 1/4000*u1 + 1/4000*u2 := by linear_combination ey32 + (y31)*ey9 + (2)*h57
  have h59 : y33 = -351738959/200000 + 40001/20000*s0 + 15997/4000*s1 + 1/5000*u0 + 1/4000*u1 + 1/4000*u2 := by linear_combination ey33 + h47 + h58
  have h60 : y35 = -351738959/400000 + 40001/40000*s0 + 15997/8000*s1 + 1/10000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination ey35 + (y34)*h59 + (-351738959/200000 + 40001/20000*s0 + 15997/4000*s1 + 1/5000*u0 + 1/4000*u1 + 1/4000*u2)*ey34
  have h61 : y36 = 500*s0 := by linear_combination ey36 + (s0)*ey0
  have h62 : y37 = 800*s1 := by linear_combination ey37 + (s1)*ey2
  have h63 : y38 = 500*s0 + 800*s1 := by linear_combination ey38 + h61 + h62
  have h64 : y39 = u0 + u1 + u2 := by linear_combination ey39 + ey5
  have h65 : y40 = 351738959/400000 - 40001/40000*s0 - 15997/8000*s1 + 9999/10000*u0 + 7999/8000*u1 + 7999/8000*u2 := by linear_combination ey40 + h64 - h60
  have h66 : y42 = 351738959/4000000 - 40001/400000*s0 - 15997/80000*s1 + 9999/100000*u0 + 7999/80000*u1 + 7999/80000*u2 := by linear_combination ey42 + (y41)*h65 + (351738959/400000 - 40001/40000*s0 - 15997/8000*s1 + 9999/10000*u0 + 7999/8000*u1 + 7999/8000*u2)*ey41
  have h67 : y4 = 351738959/4000000 + 199959999/400000*s0 + 63984003/80000*s1 + 9999/100000*u0 + 7999/80000*u1 + 7999/80000*u2 := by linear_combination ey4 + h37 + h38
  have h68 : y43 = 351738959/4000000 + 199959999/400000*s0 + 63984003/80000*s1 + 9999/100000*u0 + 7999/80000*u1 + 7999/80000*u2 := by linear_combination ey43 + h63 + h66
  have h69 : y4 = y43 := by linear_combination h67 - h68
  exact h69

/-- heat balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 0) * (500:ℝ)) + ((n 1) * (800:ℝ))) = ((((s 0) * (500:ℝ)) + ((s 1) * (800:ℝ))) + ((((u 0) + ((u 1) + (u 2))) - (((((s 0) - (5863/20:ℝ)) + (((s 0) + ((1/5000:ℝ) * (((5863/20:ℝ) - (s 0)) + ((u 0) + ((5:ℝ) * ((s 1) - (s 0))))))) - (5863/20:ℝ))) + ((2:ℝ) * (((s 1) - (5863/20:ℝ)) + (((s 1) + ((1/8000:ℝ) * ((((5863/20:ℝ) - (s 1)) * (2:ℝ)) + (((u 1) + (u 2)) + ((5:ℝ) * ((s 0) - (s 1))))))) - (5863/20:ℝ))))) * (1/2:ℝ))) * (1/10:ℝ)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (500:ℝ) _ (800:ℝ) _ _ _ (5863/20:ℝ) _ _ (2:ℝ) _ (5:ℝ) _ _ (1/5000:ℝ) (1/8000:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (1/2:ℝ) _ _ _ _ _ _ (1/10:ℝ) _ _ (Graph.row wf s u 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s u 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s u 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s u 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s u 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s u 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s u 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 19 24 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 20 25 (.bin .add 2 24) rfl rfl) (Graph.row wf s u 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s u 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s u 23 28 (.bin .add 25 27) rfl rfl) (Graph.row wf s u 24 29 (.bin .add 16 28) rfl rfl) (Graph.row wf s u 25 30 (.lit 0x3f1a36e2eb1c432d (1) 10000) rfl rfl) (Graph.row wf s u 26 31 (.bin .mul 29 30) rfl rfl) (Graph.row wf s u 27 32 (.bin .add 0 31) rfl rfl) (Graph.row wf s u 28 33 (.bin .sub 6 23) rfl rfl) (Graph.row wf s u 29 34 (.bin .mul 10 33) rfl rfl) (Graph.row wf s u 30 35 (.bin .add 5 34) rfl rfl) (Graph.row wf s u 31 36 (.bin .sub 35 27) rfl rfl) (Graph.row wf s u 32 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s u 33 38 (.lit 0x3f10624dd2f1a9fc (1) 16000) rfl rfl) (Graph.row wf s u 34 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 35 40 (.bin .add 1 39) rfl rfl) (by norm_num) rfl (by norm_num) rfl rfl rfl (by norm_num) rfl rfl (by norm_num) rfl (by norm_num) rfl rfl (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl

theorem core1 (s0 s1 u0 u1 u2 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x43 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex5 : x5 = (u1 + u2))
    (ex6 : x6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (ex7 : x7 = (x6 - s0))
    (ex8 : x8 = (u0 + x7))
    (ex9 : x9 = (x6 - s1))
    (ex10 : x10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (x5 + x11))
    (ex13 : x13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = (s1 - s0))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x8 + x15))
    (ex17 : x17 = (x12 - x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (ex19 : x19 = (x16 * x18))
    (ex20 : x20 = (s0 + x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (ex22 : x22 = (x17 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex24 : x24 = (x6 - x20))
    (ex25 : x25 = (u0 + x24))
    (ex26 : x26 = (x23 - x20))
    (ex27 : x27 = (x13 * x26))
    (ex28 : x28 = (x25 + x27))
    (ex29 : x29 = (x16 + x28))
    (ex30 : x30 = ((1:ℤ):ℝ)/((10000:ℕ):ℝ))
    (ex31 : x31 = (x29 * x30))
    (ex32 : x32 = (s0 + x31))
    (ex43 : x43 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x43 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g6 : x43 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g8 : x43 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (ey1 : y1 = (s0 - s1))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (max y1 y2))
    (ey4 : y4 = (s0 - y3))
    (ey5 : y5 = (y4 - y0))
    (ey6 : y6 = (max y5 y2))
    (ey7 : y7 = (y4 - y6))
    : y7 ≤ x32 := by
  have h4 : (0:ℝ) ≤ u0 := by linear_combination g4 - ex43
  have h6 : (0:ℝ) ≤ u1 := by linear_combination g6 - ex43
  have h8 : (0:ℝ) ≤ u2 := by linear_combination g8 - ex43
  have h10 : (0:ℝ) ≤ -s0 + s1 + y3 := by linear_combination ((le_max_left _ _).trans_eq ey3.symm) - ey1
  have h11 : (0:ℝ) ≤ y3 := by linear_combination ((le_max_right _ _).trans_eq ey3.symm) - ey2
  have h12 : y5 = -5863/20 + s0 - y3 := by linear_combination ey5 + ey4 - ey0
  have h13 : (0:ℝ) ≤ 5863/20 - s0 + y3 + y6 := by linear_combination ((le_max_left _ _).trans_eq ey6.symm) - h12
  have h14 : (0:ℝ) ≤ y6 := by linear_combination ((le_max_right _ _).trans_eq ey6.symm) - ey2
  have h15 : y7 = s0 - y3 - y6 := by linear_combination ey7 + ey4
  have h16 : x7 = 5863/20 - s0 := by linear_combination ex7 + ex6
  have h17 : x8 = 5863/20 - s0 + u0 := by linear_combination ex8 + h16
  have h18 : x15 = -5*s0 + 5*s1 := by linear_combination ex15 + (x14)*ex13 + (5)*ex14
  have h19 : x16 = 5863/20 - 6*s0 + 5*s1 + u0 := by linear_combination ex16 + h17 + h18
  have h20 : x19 = 5863/100000 - 3/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex19 + (x18)*h19 + (5863/20 - 6*s0 + 5*s1 + u0)*ex18
  have h21 : x20 = 5863/100000 + 2497/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex20 + h20
  have h22 : x24 = 29309137/100000 - 2497/2500*s0 - 1/1000*s1 - 1/5000*u0 := by linear_combination ex24 + ex6 - h21
  have h23 : x25 = 29309137/100000 - 2497/2500*s0 - 1/1000*s1 + 4999/5000*u0 := by linear_combination ex25 + h22
  have h24 : x9 = 5863/20 - s1 := by linear_combination ex9 + ex6
  have h25 : x11 = 5863/10 - 2*s1 := by linear_combination ex11 + (x10)*h24 + (5863/20 - s1)*ex10
  have h26 : x12 = 5863/10 - 2*s1 + u1 + u2 := by linear_combination ex12 + ex5 + h25
  have h27 : x17 = 5863/10 + 5*s0 - 7*s1 + u1 + u2 := by linear_combination ex17 + h26 - h18
  have h28 : x22 = 5863/80000 + 1/1600*s0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex22 + (x21)*h27 + (5863/10 + 5*s0 - 7*s1 + u1 + u2)*ex21
  have h29 : x23 = 5863/80000 + 1/1600*s0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex23 + h28
  have h30 : x26 = 5863/400000 - 39927/40000*s0 + 1597/1600*s1 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex26 + h29 - h21
  have h31 : x27 = 5863/80000 - 39927/8000*s0 + 1597/320*s1 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex27 + (x26)*ex13 + (5)*h30
  have h32 : x28 = 117265863/400000 - 239587/40000*s0 + 39917/8000*s1 + 2497/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex28 + h23 + h31
  have h33 : x29 = 234525863/400000 - 479587/40000*s0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex29 + h19 + h32
  have h34 : x31 = 234525863/4000000000 - 479587/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination ex31 + (x30)*h33 + (234525863/400000 - 479587/40000*s0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2)*ex30
  have h35 : x32 = 234525863/4000000000 + 399520413/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination ex32 + h34
  have h40 : (0:ℝ) ≤ 234525863/4000000000 - 479587/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 + y3 + y6 := by linear_combination 4997/25000000*h4 + 1/16000000*h6 + 1/16000000*h8 + 79917/80000000*h10 + 399520413/400000000*h11 + 40001/200000000*h13 + 199959999/200000000*h14
  have h41 : y7 ≤ x32 := by linear_combination h40 + h15 - h35
  exact h41

/-- body 0 stays above the coldest -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((s 0) - (max ((s 0) - (s 1)) (0:ℝ))) - (max (((s 0) - (max ((s 0) - (s 1)) (0:ℝ))) - (5863/20:ℝ)) (0:ℝ))) ≤ (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 43) (5863/20:ℝ) _ (0:ℝ) _ _ _ _ _ (Graph.row wf s u 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s u 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s u 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s u 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s u 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s u 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s u 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 19 24 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 20 25 (.bin .add 2 24) rfl rfl) (Graph.row wf s u 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s u 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s u 23 28 (.bin .add 25 27) rfl rfl) (Graph.row wf s u 24 29 (.bin .add 16 28) rfl rfl) (Graph.row wf s u 25 30 (.lit 0x3f1a36e2eb1c432d (1) 10000) rfl rfl) (Graph.row wf s u 26 31 (.bin .mul 29 30) rfl rfl) (Graph.row wf s u 27 32 (.bin .add 0 31) rfl rfl) (Graph.row wf s u 38 43 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 4 ⟨.ge, 2, 43⟩ rfl) (h.get 6 ⟨.ge, 3, 43⟩ rfl) (h.get 8 ⟨.ge, 4, 43⟩ rfl) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core2 (s0 s1 u0 u1 u2 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x33 x34 x35 x36 x37 x38 x39 x40 x43 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex5 : x5 = (u1 + u2))
    (ex6 : x6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (ex7 : x7 = (x6 - s0))
    (ex8 : x8 = (u0 + x7))
    (ex9 : x9 = (x6 - s1))
    (ex10 : x10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (x5 + x11))
    (ex13 : x13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = (s1 - s0))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x8 + x15))
    (ex17 : x17 = (x12 - x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (ex19 : x19 = (x16 * x18))
    (ex20 : x20 = (s0 + x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (ex22 : x22 = (x17 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex26 : x26 = (x23 - x20))
    (ex27 : x27 = (x13 * x26))
    (ex33 : x33 = (x6 - x23))
    (ex34 : x34 = (x10 * x33))
    (ex35 : x35 = (x5 + x34))
    (ex36 : x36 = (x35 - x27))
    (ex37 : x37 = (x17 + x36))
    (ex38 : x38 = ((1:ℤ):ℝ)/((16000:ℕ):ℝ))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s1 + x39))
    (ex43 : x43 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x43 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g6 : x43 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g8 : x43 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (ey1 : y1 = (s0 - s1))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (max y1 y2))
    (ey4 : y4 = (s0 - y3))
    (ey5 : y5 = (y4 - y0))
    (ey6 : y6 = (max y5 y2))
    (ey7 : y7 = (y4 - y6))
    : y7 ≤ x40 := by
  have h4 : (0:ℝ) ≤ u0 := by linear_combination g4 - ex43
  have h6 : (0:ℝ) ≤ u1 := by linear_combination g6 - ex43
  have h8 : (0:ℝ) ≤ u2 := by linear_combination g8 - ex43
  have h10 : (0:ℝ) ≤ -s0 + s1 + y3 := by linear_combination ((le_max_left _ _).trans_eq ey3.symm) - ey1
  have h11 : (0:ℝ) ≤ y3 := by linear_combination ((le_max_right _ _).trans_eq ey3.symm) - ey2
  have h12 : y5 = -5863/20 + s0 - y3 := by linear_combination ey5 + ey4 - ey0
  have h13 : (0:ℝ) ≤ 5863/20 - s0 + y3 + y6 := by linear_combination ((le_max_left _ _).trans_eq ey6.symm) - h12
  have h14 : (0:ℝ) ≤ y6 := by linear_combination ((le_max_right _ _).trans_eq ey6.symm) - ey2
  have h15 : y7 = s0 - y3 - y6 := by linear_combination ey7 + ey4
  have h16 : x9 = 5863/20 - s1 := by linear_combination ex9 + ex6
  have h17 : x11 = 5863/10 - 2*s1 := by linear_combination ex11 + (x10)*h16 + (5863/20 - s1)*ex10
  have h18 : x12 = 5863/10 - 2*s1 + u1 + u2 := by linear_combination ex12 + ex5 + h17
  have h19 : x15 = -5*s0 + 5*s1 := by linear_combination ex15 + (x14)*ex13 + (5)*ex14
  have h20 : x17 = 5863/10 + 5*s0 - 7*s1 + u1 + u2 := by linear_combination ex17 + h18 - h19
  have h21 : x22 = 5863/80000 + 1/1600*s0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex22 + (x21)*h20 + (5863/10 + 5*s0 - 7*s1 + u1 + u2)*ex21
  have h22 : x23 = 5863/80000 + 1/1600*s0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex23 + h21
  have h23 : x33 = 23446137/80000 - 1/1600*s0 - 7993/8000*s1 - 1/8000*u1 - 1/8000*u2 := by linear_combination ex33 + ex6 - h22
  have h24 : x34 = 23446137/40000 - 1/800*s0 - 7993/4000*s1 - 1/4000*u1 - 1/4000*u2 := by linear_combination ex34 + (x33)*ex10 + (2)*h23
  have h25 : x35 = 23446137/40000 - 1/800*s0 - 7993/4000*s1 + 3999/4000*u1 + 3999/4000*u2 := by linear_combination ex35 + ex5 + h24
  have h26 : x7 = 5863/20 - s0 := by linear_combination ex7 + ex6
  have h27 : x8 = 5863/20 - s0 + u0 := by linear_combination ex8 + h26
  have h28 : x16 = 5863/20 - 6*s0 + 5*s1 + u0 := by linear_combination ex16 + h27 + h19
  have h29 : x19 = 5863/100000 - 3/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex19 + (x18)*h28 + (5863/20 - 6*s0 + 5*s1 + u0)*ex18
  have h30 : x20 = 5863/100000 + 2497/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex20 + h29
  have h31 : x26 = 5863/400000 - 39927/40000*s0 + 1597/1600*s1 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex26 + h22 - h30
  have h32 : x27 = 5863/80000 - 39927/8000*s0 + 1597/320*s1 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex27 + (x26)*ex13 + (5)*h31
  have h33 : x36 = 46886411/80000 + 39917/8000*s0 - 55911/8000*s1 + 1/1000*u0 + 7993/8000*u1 + 7993/8000*u2 := by linear_combination ex36 + h25 - h32
  have h34 : x37 = 93790411/80000 + 79917/8000*s0 - 111911/8000*s1 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2 := by linear_combination ex37 + h20 + h33
  have h35 : x39 = 93790411/1280000000 + 79917/128000000*s0 - 111911/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination ex39 + (x38)*h34 + (93790411/80000 + 79917/8000*s0 - 111911/8000*s1 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2)*ex38
  have h36 : x40 = 93790411/1280000000 + 79917/128000000*s0 + 127888089/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination ex40 + h35
  have h41 : (0:ℝ) ≤ 93790411/1280000000 - 127920083/128000000*s0 + 127888089/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 + y3 + y6 := by linear_combination 1/16000000*h4 + 15993/128000000*h6 + 15993/128000000*h8 + 127888089/128000000*h10 + 79917/128000000*h11 + 15997/64000000*h13 + 63984003/64000000*h14
  have h42 : y7 ≤ x40 := by linear_combination h41 + h15 - h36
  exact h42

/-- body 1 stays above the coldest -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((s 0) - (max ((s 0) - (s 1)) (0:ℝ))) - (max (((s 0) - (max ((s 0) - (s 1)) (0:ℝ))) - (5863/20:ℝ)) (0:ℝ))) ≤ (n 1)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 26) (g.valR s u 27) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 43) (5863/20:ℝ) _ (0:ℝ) _ _ _ _ _ (Graph.row wf s u 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s u 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s u 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s u 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s u 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s u 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s u 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s u 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s u 28 33 (.bin .sub 6 23) rfl rfl) (Graph.row wf s u 29 34 (.bin .mul 10 33) rfl rfl) (Graph.row wf s u 30 35 (.bin .add 5 34) rfl rfl) (Graph.row wf s u 31 36 (.bin .sub 35 27) rfl rfl) (Graph.row wf s u 32 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s u 33 38 (.lit 0x3f10624dd2f1a9fc (1) 16000) rfl rfl) (Graph.row wf s u 34 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 35 40 (.bin .add 1 39) rfl rfl) (Graph.row wf s u 38 43 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 4 ⟨.ge, 2, 43⟩ rfl) (h.get 6 ⟨.ge, 3, 43⟩ rfl) (h.get 8 ⟨.ge, 4, 43⟩ rfl) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core3 (s0 s1 u0 u1 u2 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 S0 S1 U0 U1 U2 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 X30 X31 X32 : ℝ)
    (ex5 : x5 = (u1 + u2))
    (ex6 : x6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (ex7 : x7 = (x6 - s0))
    (ex8 : x8 = (u0 + x7))
    (ex9 : x9 = (x6 - s1))
    (ex10 : x10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (x5 + x11))
    (ex13 : x13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = (s1 - s0))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x8 + x15))
    (ex17 : x17 = (x12 - x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (ex19 : x19 = (x16 * x18))
    (ex20 : x20 = (s0 + x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (ex22 : x22 = (x17 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex24 : x24 = (x6 - x20))
    (ex25 : x25 = (u0 + x24))
    (ex26 : x26 = (x23 - x20))
    (ex27 : x27 = (x13 * x26))
    (ex28 : x28 = (x25 + x27))
    (ex29 : x29 = (x16 + x28))
    (ex30 : x30 = ((1:ℤ):ℝ)/((10000:ℕ):ℝ))
    (ex31 : x31 = (x29 * x30))
    (ex32 : x32 = (s0 + x31))
    (eS1 : S1 = s1)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eX5 : X5 = (U1 + U2))
    (eX6 : X6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (eX7 : X7 = (X6 - S0))
    (eX8 : X8 = (U0 + X7))
    (eX9 : X9 = (X6 - S1))
    (eX10 : X10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX11 : X11 = (X9 * X10))
    (eX12 : X12 = (X5 + X11))
    (eX13 : X13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX14 : X14 = (S1 - S0))
    (eX15 : X15 = (X13 * X14))
    (eX16 : X16 = (X8 + X15))
    (eX17 : X17 = (X12 - X15))
    (eX18 : X18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (eX19 : X19 = (X16 * X18))
    (eX20 : X20 = (S0 + X19))
    (eX21 : X21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (eX22 : X22 = (X17 * X21))
    (eX23 : X23 = (S1 + X22))
    (eX24 : X24 = (X6 - X20))
    (eX25 : X25 = (U0 + X24))
    (eX26 : X26 = (X23 - X20))
    (eX27 : X27 = (X13 * X26))
    (eX28 : X28 = (X25 + X27))
    (eX29 : X29 = (X16 + X28))
    (eX30 : X30 = ((1:ℤ):ℝ)/((10000:ℕ):ℝ))
    (eX31 : X31 = (X29 * X30))
    (eX32 : X32 = (S0 + X31))
    (hl : s0 ≤ S0)
    : x32 ≤ X32 := by
  have h12 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
  have h13 : x7 = 5863/20 - s0 := by linear_combination ex7 + ex6
  have h14 : x8 = 5863/20 - s0 + u0 := by linear_combination ex8 + h13
  have h15 : x15 = -5*s0 + 5*s1 := by linear_combination ex15 + (x14)*ex13 + (5)*ex14
  have h16 : x16 = 5863/20 - 6*s0 + 5*s1 + u0 := by linear_combination ex16 + h14 + h15
  have h17 : x19 = 5863/100000 - 3/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex19 + (x18)*h16 + (5863/20 - 6*s0 + 5*s1 + u0)*ex18
  have h18 : x20 = 5863/100000 + 2497/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex20 + h17
  have h19 : x24 = 29309137/100000 - 2497/2500*s0 - 1/1000*s1 - 1/5000*u0 := by linear_combination ex24 + ex6 - h18
  have h20 : x25 = 29309137/100000 - 2497/2500*s0 - 1/1000*s1 + 4999/5000*u0 := by linear_combination ex25 + h19
  have h21 : x9 = 5863/20 - s1 := by linear_combination ex9 + ex6
  have h22 : x11 = 5863/10 - 2*s1 := by linear_combination ex11 + (x10)*h21 + (5863/20 - s1)*ex10
  have h23 : x12 = 5863/10 - 2*s1 + u1 + u2 := by linear_combination ex12 + ex5 + h22
  have h24 : x17 = 5863/10 + 5*s0 - 7*s1 + u1 + u2 := by linear_combination ex17 + h23 - h15
  have h25 : x22 = 5863/80000 + 1/1600*s0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex22 + (x21)*h24 + (5863/10 + 5*s0 - 7*s1 + u1 + u2)*ex21
  have h26 : x23 = 5863/80000 + 1/1600*s0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex23 + h25
  have h27 : x26 = 5863/400000 - 39927/40000*s0 + 1597/1600*s1 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex26 + h26 - h18
  have h28 : x27 = 5863/80000 - 39927/8000*s0 + 1597/320*s1 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex27 + (x26)*ex13 + (5)*h27
  have h29 : x28 = 117265863/400000 - 239587/40000*s0 + 39917/8000*s1 + 2497/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex28 + h20 + h28
  have h30 : x29 = 234525863/400000 - 479587/40000*s0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex29 + h16 + h29
  have h31 : x31 = 234525863/4000000000 - 479587/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination ex31 + (x30)*h30 + (234525863/400000 - 479587/40000*s0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2)*ex30
  have h32 : x32 = 234525863/4000000000 + 399520413/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination ex32 + h31
  have h33 : X7 = 5863/20 - S0 := by linear_combination eX7 + eX6
  have h34 : X8 = 5863/20 - S0 + u0 := by linear_combination eX8 + eU0 + h33
  have h35 : X14 = -S0 + s1 := by linear_combination eX14 + eS1
  have h36 : X15 = -5*S0 + 5*s1 := by linear_combination eX15 + (X14)*eX13 + (5)*h35
  have h37 : X16 = 5863/20 - 6*S0 + 5*s1 + u0 := by linear_combination eX16 + h34 + h36
  have h38 : X19 = 5863/100000 - 3/2500*S0 + 1/1000*s1 + 1/5000*u0 := by linear_combination eX19 + (X18)*h37 + (5863/20 - 6*S0 + 5*s1 + u0)*eX18
  have h39 : X20 = 5863/100000 + 2497/2500*S0 + 1/1000*s1 + 1/5000*u0 := by linear_combination eX20 + h38
  have h40 : X24 = 29309137/100000 - 2497/2500*S0 - 1/1000*s1 - 1/5000*u0 := by linear_combination eX24 + eX6 - h39
  have h41 : X25 = 29309137/100000 - 2497/2500*S0 - 1/1000*s1 + 4999/5000*u0 := by linear_combination eX25 + eU0 + h40
  have h42 : X5 = u1 + u2 := by linear_combination eX5 + eU1 + eU2
  have h43 : X9 = 5863/20 - s1 := by linear_combination eX9 + eX6 - eS1
  have h44 : X11 = 5863/10 - 2*s1 := by linear_combination eX11 + (X10)*h43 + (5863/20 - s1)*eX10
  have h45 : X12 = 5863/10 - 2*s1 + u1 + u2 := by linear_combination eX12 + h42 + h44
  have h46 : X17 = 5863/10 + 5*S0 - 7*s1 + u1 + u2 := by linear_combination eX17 + h45 - h36
  have h47 : X22 = 5863/80000 + 1/1600*S0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX22 + (X21)*h46 + (5863/10 + 5*S0 - 7*s1 + u1 + u2)*eX21
  have h48 : X23 = 5863/80000 + 1/1600*S0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX23 + eS1 + h47
  have h49 : X26 = 5863/400000 - 39927/40000*S0 + 1597/1600*s1 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX26 + h48 - h39
  have h50 : X27 = 5863/80000 - 39927/8000*S0 + 1597/320*s1 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination eX27 + (X26)*eX13 + (5)*h49
  have h51 : X28 = 117265863/400000 - 239587/40000*S0 + 39917/8000*s1 + 2497/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination eX28 + h41 + h50
  have h52 : X29 = 234525863/400000 - 479587/40000*S0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination eX29 + h37 + h51
  have h53 : X31 = 234525863/4000000000 - 479587/400000000*S0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination eX31 + (X30)*h52 + (234525863/400000 - 479587/40000*S0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2)*eX30
  have h54 : X32 = 234525863/4000000000 + 399520413/400000000*S0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination eX32 + h53
  have h55 : (0:ℝ) ≤ 399520413/400000000*S0 - 399520413/400000000*s0 := by linear_combination 399520413/400000000*h12
  have h56 : x32 ≤ X32 := by linear_combination h55 + h32 - h54
  exact h56

/-- body 0 with temperature 0 -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 0) ≤ (n' 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (Graph.row wf s u 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s u 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s u 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s u 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s u 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s u 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s u 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 19 24 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 20 25 (.bin .add 2 24) rfl rfl) (Graph.row wf s u 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s u 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s u 23 28 (.bin .add 25 27) rfl rfl) (Graph.row wf s u 24 29 (.bin .add 16 28) rfl rfl) (Graph.row wf s u 25 30 (.lit 0x3f1a36e2eb1c432d (1) 10000) rfl rfl) (Graph.row wf s u 26 31 (.bin .mul 29 30) rfl rfl) (Graph.row wf s u 27 32 (.bin .add 0 31) rfl rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1 (by decide)).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.input wf s' u' 0 2 rfl rfl).trans ((hu 0).trans (Graph.input wf s u 0 2 rfl rfl).symm)) ((Graph.input wf s' u' 1 3 rfl rfl).trans ((hu 1).trans (Graph.input wf s u 1 3 rfl rfl).symm)) ((Graph.input wf s' u' 2 4 rfl rfl).trans ((hu 2).trans (Graph.input wf s u 2 4 rfl rfl).symm)) (Graph.row wf s' u' 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s' u' 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s' u' 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s' u' 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s' u' 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s' u' 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s' u' 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s' u' 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s' u' 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s' u' 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s' u' 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s' u' 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s' u' 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s' u' 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s' u' 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s' u' 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s' u' 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s' u' 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s' u' 19 24 (.bin .sub 6 20) rfl rfl) (Graph.row wf s' u' 20 25 (.bin .add 2 24) rfl rfl) (Graph.row wf s' u' 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s' u' 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s' u' 23 28 (.bin .add 25 27) rfl rfl) (Graph.row wf s' u' 24 29 (.bin .add 16 28) rfl rfl) (Graph.row wf s' u' 25 30 (.lit 0x3f1a36e2eb1c432d (1) 10000) rfl rfl) (Graph.row wf s' u' 26 31 (.bin .mul 29 30) rfl rfl) (Graph.row wf s' u' 27 32 (.bin .add 0 31) rfl rfl) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

theorem core4 (s0 s1 u0 u1 u2 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 S0 S1 U0 U1 U2 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 X30 X31 X32 : ℝ)
    (ex5 : x5 = (u1 + u2))
    (ex6 : x6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (ex7 : x7 = (x6 - s0))
    (ex8 : x8 = (u0 + x7))
    (ex9 : x9 = (x6 - s1))
    (ex10 : x10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (x5 + x11))
    (ex13 : x13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = (s1 - s0))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x8 + x15))
    (ex17 : x17 = (x12 - x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (ex19 : x19 = (x16 * x18))
    (ex20 : x20 = (s0 + x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (ex22 : x22 = (x17 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex24 : x24 = (x6 - x20))
    (ex25 : x25 = (u0 + x24))
    (ex26 : x26 = (x23 - x20))
    (ex27 : x27 = (x13 * x26))
    (ex28 : x28 = (x25 + x27))
    (ex29 : x29 = (x16 + x28))
    (ex30 : x30 = ((1:ℤ):ℝ)/((10000:ℕ):ℝ))
    (ex31 : x31 = (x29 * x30))
    (ex32 : x32 = (s0 + x31))
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eX5 : X5 = (U1 + U2))
    (eX6 : X6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (eX7 : X7 = (X6 - S0))
    (eX8 : X8 = (U0 + X7))
    (eX9 : X9 = (X6 - S1))
    (eX10 : X10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX11 : X11 = (X9 * X10))
    (eX12 : X12 = (X5 + X11))
    (eX13 : X13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX14 : X14 = (S1 - S0))
    (eX15 : X15 = (X13 * X14))
    (eX16 : X16 = (X8 + X15))
    (eX17 : X17 = (X12 - X15))
    (eX18 : X18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (eX19 : X19 = (X16 * X18))
    (eX20 : X20 = (S0 + X19))
    (eX21 : X21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (eX22 : X22 = (X17 * X21))
    (eX23 : X23 = (S1 + X22))
    (eX24 : X24 = (X6 - X20))
    (eX25 : X25 = (U0 + X24))
    (eX26 : X26 = (X23 - X20))
    (eX27 : X27 = (X13 * X26))
    (eX28 : X28 = (X25 + X27))
    (eX29 : X29 = (X16 + X28))
    (eX30 : X30 = ((1:ℤ):ℝ)/((10000:ℕ):ℝ))
    (eX31 : X31 = (X29 * X30))
    (eX32 : X32 = (S0 + X31))
    (hl : s1 ≤ S1)
    : x32 ≤ X32 := by
  have h12 : (0:ℝ) ≤ S1 - s1 := by linear_combination hl
  have h13 : x7 = 5863/20 - s0 := by linear_combination ex7 + ex6
  have h14 : x8 = 5863/20 - s0 + u0 := by linear_combination ex8 + h13
  have h15 : x15 = -5*s0 + 5*s1 := by linear_combination ex15 + (x14)*ex13 + (5)*ex14
  have h16 : x16 = 5863/20 - 6*s0 + 5*s1 + u0 := by linear_combination ex16 + h14 + h15
  have h17 : x19 = 5863/100000 - 3/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex19 + (x18)*h16 + (5863/20 - 6*s0 + 5*s1 + u0)*ex18
  have h18 : x20 = 5863/100000 + 2497/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex20 + h17
  have h19 : x24 = 29309137/100000 - 2497/2500*s0 - 1/1000*s1 - 1/5000*u0 := by linear_combination ex24 + ex6 - h18
  have h20 : x25 = 29309137/100000 - 2497/2500*s0 - 1/1000*s1 + 4999/5000*u0 := by linear_combination ex25 + h19
  have h21 : x9 = 5863/20 - s1 := by linear_combination ex9 + ex6
  have h22 : x11 = 5863/10 - 2*s1 := by linear_combination ex11 + (x10)*h21 + (5863/20 - s1)*ex10
  have h23 : x12 = 5863/10 - 2*s1 + u1 + u2 := by linear_combination ex12 + ex5 + h22
  have h24 : x17 = 5863/10 + 5*s0 - 7*s1 + u1 + u2 := by linear_combination ex17 + h23 - h15
  have h25 : x22 = 5863/80000 + 1/1600*s0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex22 + (x21)*h24 + (5863/10 + 5*s0 - 7*s1 + u1 + u2)*ex21
  have h26 : x23 = 5863/80000 + 1/1600*s0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex23 + h25
  have h27 : x26 = 5863/400000 - 39927/40000*s0 + 1597/1600*s1 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex26 + h26 - h18
  have h28 : x27 = 5863/80000 - 39927/8000*s0 + 1597/320*s1 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex27 + (x26)*ex13 + (5)*h27
  have h29 : x28 = 117265863/400000 - 239587/40000*s0 + 39917/8000*s1 + 2497/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex28 + h20 + h28
  have h30 : x29 = 234525863/400000 - 479587/40000*s0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex29 + h16 + h29
  have h31 : x31 = 234525863/4000000000 - 479587/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination ex31 + (x30)*h30 + (234525863/400000 - 479587/40000*s0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2)*ex30
  have h32 : x32 = 234525863/4000000000 + 399520413/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination ex32 + h31
  have h33 : X7 = 5863/20 - s0 := by linear_combination eX7 + eX6 - eS0
  have h34 : X8 = 5863/20 - s0 + u0 := by linear_combination eX8 + eU0 + h33
  have h35 : X14 = S1 - s0 := by linear_combination eX14 - eS0
  have h36 : X15 = 5*S1 - 5*s0 := by linear_combination eX15 + (X14)*eX13 + (5)*h35
  have h37 : X16 = 5863/20 + 5*S1 - 6*s0 + u0 := by linear_combination eX16 + h34 + h36
  have h38 : X19 = 5863/100000 + 1/1000*S1 - 3/2500*s0 + 1/5000*u0 := by linear_combination eX19 + (X18)*h37 + (5863/20 + 5*S1 - 6*s0 + u0)*eX18
  have h39 : X20 = 5863/100000 + 1/1000*S1 + 2497/2500*s0 + 1/5000*u0 := by linear_combination eX20 + eS0 + h38
  have h40 : X24 = 29309137/100000 - 1/1000*S1 - 2497/2500*s0 - 1/5000*u0 := by linear_combination eX24 + eX6 - h39
  have h41 : X25 = 29309137/100000 - 1/1000*S1 - 2497/2500*s0 + 4999/5000*u0 := by linear_combination eX25 + eU0 + h40
  have h42 : X5 = u1 + u2 := by linear_combination eX5 + eU1 + eU2
  have h43 : X9 = 5863/20 - S1 := by linear_combination eX9 + eX6
  have h44 : X11 = 5863/10 - 2*S1 := by linear_combination eX11 + (X10)*h43 + (5863/20 - S1)*eX10
  have h45 : X12 = 5863/10 - 2*S1 + u1 + u2 := by linear_combination eX12 + h42 + h44
  have h46 : X17 = 5863/10 - 7*S1 + 5*s0 + u1 + u2 := by linear_combination eX17 + h45 - h36
  have h47 : X22 = 5863/80000 - 7/8000*S1 + 1/1600*s0 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX22 + (X21)*h46 + (5863/10 - 7*S1 + 5*s0 + u1 + u2)*eX21
  have h48 : X23 = 5863/80000 + 7993/8000*S1 + 1/1600*s0 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX23 + h47
  have h49 : X26 = 5863/400000 + 1597/1600*S1 - 39927/40000*s0 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX26 + h48 - h39
  have h50 : X27 = 5863/80000 + 1597/320*S1 - 39927/8000*s0 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination eX27 + (X26)*eX13 + (5)*h49
  have h51 : X28 = 117265863/400000 + 39917/8000*S1 - 239587/40000*s0 + 2497/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination eX28 + h41 + h50
  have h52 : X29 = 234525863/400000 + 79917/8000*S1 - 479587/40000*s0 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination eX29 + h37 + h51
  have h53 : X31 = 234525863/4000000000 + 79917/80000000*S1 - 479587/400000000*s0 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination eX31 + (X30)*h52 + (234525863/400000 + 79917/8000*S1 - 479587/40000*s0 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2)*eX30
  have h54 : X32 = 234525863/4000000000 + 79917/80000000*S1 + 399520413/400000000*s0 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination eX32 + eS0 + h53
  have h55 : (0:ℝ) ≤ 79917/80000000*S1 - 79917/80000000*s1 := by linear_combination 79917/80000000*h12
  have h56 : x32 ≤ X32 := by linear_combination h55 + h32 - h54
  exact h56

/-- body 0 with temperature 1 -/
def Fact4 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 1 → s' i = s i) → (∀ i, u' i = u i) → s 1 ≤ s' 1 → (n 0) ≤ (n' 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact4 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact4
  intro hs hu le
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (Graph.row wf s u 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s u 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s u 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s u 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s u 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s u 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s u 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 19 24 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 20 25 (.bin .add 2 24) rfl rfl) (Graph.row wf s u 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s u 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s u 23 28 (.bin .add 25 27) rfl rfl) (Graph.row wf s u 24 29 (.bin .add 16 28) rfl rfl) (Graph.row wf s u 25 30 (.lit 0x3f1a36e2eb1c432d (1) 10000) rfl rfl) (Graph.row wf s u 26 31 (.bin .mul 29 30) rfl rfl) (Graph.row wf s u 27 32 (.bin .add 0 31) rfl rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0 (by decide)).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 2 rfl rfl).trans ((hu 0).trans (Graph.input wf s u 0 2 rfl rfl).symm)) ((Graph.input wf s' u' 1 3 rfl rfl).trans ((hu 1).trans (Graph.input wf s u 1 3 rfl rfl).symm)) ((Graph.input wf s' u' 2 4 rfl rfl).trans ((hu 2).trans (Graph.input wf s u 2 4 rfl rfl).symm)) (Graph.row wf s' u' 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s' u' 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s' u' 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s' u' 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s' u' 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s' u' 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s' u' 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s' u' 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s' u' 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s' u' 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s' u' 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s' u' 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s' u' 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s' u' 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s' u' 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s' u' 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s' u' 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s' u' 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s' u' 19 24 (.bin .sub 6 20) rfl rfl) (Graph.row wf s' u' 20 25 (.bin .add 2 24) rfl rfl) (Graph.row wf s' u' 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s' u' 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s' u' 23 28 (.bin .add 25 27) rfl rfl) (Graph.row wf s' u' 24 29 (.bin .add 16 28) rfl rfl) (Graph.row wf s' u' 25 30 (.lit 0x3f1a36e2eb1c432d (1) 10000) rfl rfl) (Graph.row wf s' u' 26 31 (.bin .mul 29 30) rfl rfl) (Graph.row wf s' u' 27 32 (.bin .add 0 31) rfl rfl) ((Graph.state wf s u 1 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 1 rfl).symm))

theorem core5 (s0 s1 u0 u1 u2 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x33 x34 x35 x36 x37 x38 x39 x40 S0 S1 U0 U1 U2 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X26 X27 X33 X34 X35 X36 X37 X38 X39 X40 : ℝ)
    (ex5 : x5 = (u1 + u2))
    (ex6 : x6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (ex7 : x7 = (x6 - s0))
    (ex8 : x8 = (u0 + x7))
    (ex9 : x9 = (x6 - s1))
    (ex10 : x10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (x5 + x11))
    (ex13 : x13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = (s1 - s0))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x8 + x15))
    (ex17 : x17 = (x12 - x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (ex19 : x19 = (x16 * x18))
    (ex20 : x20 = (s0 + x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (ex22 : x22 = (x17 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex26 : x26 = (x23 - x20))
    (ex27 : x27 = (x13 * x26))
    (ex33 : x33 = (x6 - x23))
    (ex34 : x34 = (x10 * x33))
    (ex35 : x35 = (x5 + x34))
    (ex36 : x36 = (x35 - x27))
    (ex37 : x37 = (x17 + x36))
    (ex38 : x38 = ((1:ℤ):ℝ)/((16000:ℕ):ℝ))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s1 + x39))
    (eS1 : S1 = s1)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eX5 : X5 = (U1 + U2))
    (eX6 : X6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (eX7 : X7 = (X6 - S0))
    (eX8 : X8 = (U0 + X7))
    (eX9 : X9 = (X6 - S1))
    (eX10 : X10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX11 : X11 = (X9 * X10))
    (eX12 : X12 = (X5 + X11))
    (eX13 : X13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX14 : X14 = (S1 - S0))
    (eX15 : X15 = (X13 * X14))
    (eX16 : X16 = (X8 + X15))
    (eX17 : X17 = (X12 - X15))
    (eX18 : X18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (eX19 : X19 = (X16 * X18))
    (eX20 : X20 = (S0 + X19))
    (eX21 : X21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (eX22 : X22 = (X17 * X21))
    (eX23 : X23 = (S1 + X22))
    (eX26 : X26 = (X23 - X20))
    (eX27 : X27 = (X13 * X26))
    (eX33 : X33 = (X6 - X23))
    (eX34 : X34 = (X10 * X33))
    (eX35 : X35 = (X5 + X34))
    (eX36 : X36 = (X35 - X27))
    (eX37 : X37 = (X17 + X36))
    (eX38 : X38 = ((1:ℤ):ℝ)/((16000:ℕ):ℝ))
    (eX39 : X39 = (X37 * X38))
    (eX40 : X40 = (S1 + X39))
    (hl : s0 ≤ S0)
    : x40 ≤ X40 := by
  have h12 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
  have h13 : x9 = 5863/20 - s1 := by linear_combination ex9 + ex6
  have h14 : x11 = 5863/10 - 2*s1 := by linear_combination ex11 + (x10)*h13 + (5863/20 - s1)*ex10
  have h15 : x12 = 5863/10 - 2*s1 + u1 + u2 := by linear_combination ex12 + ex5 + h14
  have h16 : x15 = -5*s0 + 5*s1 := by linear_combination ex15 + (x14)*ex13 + (5)*ex14
  have h17 : x17 = 5863/10 + 5*s0 - 7*s1 + u1 + u2 := by linear_combination ex17 + h15 - h16
  have h18 : x22 = 5863/80000 + 1/1600*s0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex22 + (x21)*h17 + (5863/10 + 5*s0 - 7*s1 + u1 + u2)*ex21
  have h19 : x23 = 5863/80000 + 1/1600*s0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex23 + h18
  have h20 : x33 = 23446137/80000 - 1/1600*s0 - 7993/8000*s1 - 1/8000*u1 - 1/8000*u2 := by linear_combination ex33 + ex6 - h19
  have h21 : x34 = 23446137/40000 - 1/800*s0 - 7993/4000*s1 - 1/4000*u1 - 1/4000*u2 := by linear_combination ex34 + (x33)*ex10 + (2)*h20
  have h22 : x35 = 23446137/40000 - 1/800*s0 - 7993/4000*s1 + 3999/4000*u1 + 3999/4000*u2 := by linear_combination ex35 + ex5 + h21
  have h23 : x7 = 5863/20 - s0 := by linear_combination ex7 + ex6
  have h24 : x8 = 5863/20 - s0 + u0 := by linear_combination ex8 + h23
  have h25 : x16 = 5863/20 - 6*s0 + 5*s1 + u0 := by linear_combination ex16 + h24 + h16
  have h26 : x19 = 5863/100000 - 3/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex19 + (x18)*h25 + (5863/20 - 6*s0 + 5*s1 + u0)*ex18
  have h27 : x20 = 5863/100000 + 2497/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex20 + h26
  have h28 : x26 = 5863/400000 - 39927/40000*s0 + 1597/1600*s1 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex26 + h19 - h27
  have h29 : x27 = 5863/80000 - 39927/8000*s0 + 1597/320*s1 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex27 + (x26)*ex13 + (5)*h28
  have h30 : x36 = 46886411/80000 + 39917/8000*s0 - 55911/8000*s1 + 1/1000*u0 + 7993/8000*u1 + 7993/8000*u2 := by linear_combination ex36 + h22 - h29
  have h31 : x37 = 93790411/80000 + 79917/8000*s0 - 111911/8000*s1 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2 := by linear_combination ex37 + h17 + h30
  have h32 : x39 = 93790411/1280000000 + 79917/128000000*s0 - 111911/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination ex39 + (x38)*h31 + (93790411/80000 + 79917/8000*s0 - 111911/8000*s1 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2)*ex38
  have h33 : x40 = 93790411/1280000000 + 79917/128000000*s0 + 127888089/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination ex40 + h32
  have h34 : X5 = u1 + u2 := by linear_combination eX5 + eU1 + eU2
  have h35 : X9 = 5863/20 - s1 := by linear_combination eX9 + eX6 - eS1
  have h36 : X11 = 5863/10 - 2*s1 := by linear_combination eX11 + (X10)*h35 + (5863/20 - s1)*eX10
  have h37 : X12 = 5863/10 - 2*s1 + u1 + u2 := by linear_combination eX12 + h34 + h36
  have h38 : X14 = -S0 + s1 := by linear_combination eX14 + eS1
  have h39 : X15 = -5*S0 + 5*s1 := by linear_combination eX15 + (X14)*eX13 + (5)*h38
  have h40 : X17 = 5863/10 + 5*S0 - 7*s1 + u1 + u2 := by linear_combination eX17 + h37 - h39
  have h41 : X22 = 5863/80000 + 1/1600*S0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX22 + (X21)*h40 + (5863/10 + 5*S0 - 7*s1 + u1 + u2)*eX21
  have h42 : X23 = 5863/80000 + 1/1600*S0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX23 + eS1 + h41
  have h43 : X33 = 23446137/80000 - 1/1600*S0 - 7993/8000*s1 - 1/8000*u1 - 1/8000*u2 := by linear_combination eX33 + eX6 - h42
  have h44 : X34 = 23446137/40000 - 1/800*S0 - 7993/4000*s1 - 1/4000*u1 - 1/4000*u2 := by linear_combination eX34 + (X33)*eX10 + (2)*h43
  have h45 : X35 = 23446137/40000 - 1/800*S0 - 7993/4000*s1 + 3999/4000*u1 + 3999/4000*u2 := by linear_combination eX35 + h34 + h44
  have h46 : X7 = 5863/20 - S0 := by linear_combination eX7 + eX6
  have h47 : X8 = 5863/20 - S0 + u0 := by linear_combination eX8 + eU0 + h46
  have h48 : X16 = 5863/20 - 6*S0 + 5*s1 + u0 := by linear_combination eX16 + h47 + h39
  have h49 : X19 = 5863/100000 - 3/2500*S0 + 1/1000*s1 + 1/5000*u0 := by linear_combination eX19 + (X18)*h48 + (5863/20 - 6*S0 + 5*s1 + u0)*eX18
  have h50 : X20 = 5863/100000 + 2497/2500*S0 + 1/1000*s1 + 1/5000*u0 := by linear_combination eX20 + h49
  have h51 : X26 = 5863/400000 - 39927/40000*S0 + 1597/1600*s1 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX26 + h42 - h50
  have h52 : X27 = 5863/80000 - 39927/8000*S0 + 1597/320*s1 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination eX27 + (X26)*eX13 + (5)*h51
  have h53 : X36 = 46886411/80000 + 39917/8000*S0 - 55911/8000*s1 + 1/1000*u0 + 7993/8000*u1 + 7993/8000*u2 := by linear_combination eX36 + h45 - h52
  have h54 : X37 = 93790411/80000 + 79917/8000*S0 - 111911/8000*s1 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2 := by linear_combination eX37 + h40 + h53
  have h55 : X39 = 93790411/1280000000 + 79917/128000000*S0 - 111911/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination eX39 + (X38)*h54 + (93790411/80000 + 79917/8000*S0 - 111911/8000*s1 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2)*eX38
  have h56 : X40 = 93790411/1280000000 + 79917/128000000*S0 + 127888089/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination eX40 + eS1 + h55
  have h57 : (0:ℝ) ≤ 79917/128000000*S0 - 79917/128000000*s0 := by linear_combination 79917/128000000*h12
  have h58 : x40 ≤ X40 := by linear_combination h57 + h33 - h56
  exact h58

/-- body 1 with temperature 0 -/
def Fact5 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 1) ≤ (n' 1)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact5 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact5
  intro hs hu le
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 26) (g.valR s u 27) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (Graph.row wf s u 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s u 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s u 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s u 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s u 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s u 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s u 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s u 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s u 28 33 (.bin .sub 6 23) rfl rfl) (Graph.row wf s u 29 34 (.bin .mul 10 33) rfl rfl) (Graph.row wf s u 30 35 (.bin .add 5 34) rfl rfl) (Graph.row wf s u 31 36 (.bin .sub 35 27) rfl rfl) (Graph.row wf s u 32 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s u 33 38 (.lit 0x3f10624dd2f1a9fc (1) 16000) rfl rfl) (Graph.row wf s u 34 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 35 40 (.bin .add 1 39) rfl rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1 (by decide)).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.input wf s' u' 0 2 rfl rfl).trans ((hu 0).trans (Graph.input wf s u 0 2 rfl rfl).symm)) ((Graph.input wf s' u' 1 3 rfl rfl).trans ((hu 1).trans (Graph.input wf s u 1 3 rfl rfl).symm)) ((Graph.input wf s' u' 2 4 rfl rfl).trans ((hu 2).trans (Graph.input wf s u 2 4 rfl rfl).symm)) (Graph.row wf s' u' 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s' u' 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s' u' 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s' u' 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s' u' 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s' u' 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s' u' 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s' u' 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s' u' 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s' u' 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s' u' 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s' u' 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s' u' 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s' u' 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s' u' 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s' u' 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s' u' 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s' u' 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s' u' 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s' u' 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s' u' 28 33 (.bin .sub 6 23) rfl rfl) (Graph.row wf s' u' 29 34 (.bin .mul 10 33) rfl rfl) (Graph.row wf s' u' 30 35 (.bin .add 5 34) rfl rfl) (Graph.row wf s' u' 31 36 (.bin .sub 35 27) rfl rfl) (Graph.row wf s' u' 32 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s' u' 33 38 (.lit 0x3f10624dd2f1a9fc (1) 16000) rfl rfl) (Graph.row wf s' u' 34 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s' u' 35 40 (.bin .add 1 39) rfl rfl) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

theorem core6 (s0 s1 u0 u1 u2 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x27 x33 x34 x35 x36 x37 x38 x39 x40 S0 S1 U0 U1 U2 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X26 X27 X33 X34 X35 X36 X37 X38 X39 X40 : ℝ)
    (ex5 : x5 = (u1 + u2))
    (ex6 : x6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (ex7 : x7 = (x6 - s0))
    (ex8 : x8 = (u0 + x7))
    (ex9 : x9 = (x6 - s1))
    (ex10 : x10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (x5 + x11))
    (ex13 : x13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = (s1 - s0))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x8 + x15))
    (ex17 : x17 = (x12 - x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (ex19 : x19 = (x16 * x18))
    (ex20 : x20 = (s0 + x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (ex22 : x22 = (x17 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex26 : x26 = (x23 - x20))
    (ex27 : x27 = (x13 * x26))
    (ex33 : x33 = (x6 - x23))
    (ex34 : x34 = (x10 * x33))
    (ex35 : x35 = (x5 + x34))
    (ex36 : x36 = (x35 - x27))
    (ex37 : x37 = (x17 + x36))
    (ex38 : x38 = ((1:ℤ):ℝ)/((16000:ℕ):ℝ))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s1 + x39))
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eX5 : X5 = (U1 + U2))
    (eX6 : X6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (eX7 : X7 = (X6 - S0))
    (eX8 : X8 = (U0 + X7))
    (eX9 : X9 = (X6 - S1))
    (eX10 : X10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX11 : X11 = (X9 * X10))
    (eX12 : X12 = (X5 + X11))
    (eX13 : X13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX14 : X14 = (S1 - S0))
    (eX15 : X15 = (X13 * X14))
    (eX16 : X16 = (X8 + X15))
    (eX17 : X17 = (X12 - X15))
    (eX18 : X18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (eX19 : X19 = (X16 * X18))
    (eX20 : X20 = (S0 + X19))
    (eX21 : X21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (eX22 : X22 = (X17 * X21))
    (eX23 : X23 = (S1 + X22))
    (eX26 : X26 = (X23 - X20))
    (eX27 : X27 = (X13 * X26))
    (eX33 : X33 = (X6 - X23))
    (eX34 : X34 = (X10 * X33))
    (eX35 : X35 = (X5 + X34))
    (eX36 : X36 = (X35 - X27))
    (eX37 : X37 = (X17 + X36))
    (eX38 : X38 = ((1:ℤ):ℝ)/((16000:ℕ):ℝ))
    (eX39 : X39 = (X37 * X38))
    (eX40 : X40 = (S1 + X39))
    (hl : s1 ≤ S1)
    : x40 ≤ X40 := by
  have h12 : (0:ℝ) ≤ S1 - s1 := by linear_combination hl
  have h13 : x9 = 5863/20 - s1 := by linear_combination ex9 + ex6
  have h14 : x11 = 5863/10 - 2*s1 := by linear_combination ex11 + (x10)*h13 + (5863/20 - s1)*ex10
  have h15 : x12 = 5863/10 - 2*s1 + u1 + u2 := by linear_combination ex12 + ex5 + h14
  have h16 : x15 = -5*s0 + 5*s1 := by linear_combination ex15 + (x14)*ex13 + (5)*ex14
  have h17 : x17 = 5863/10 + 5*s0 - 7*s1 + u1 + u2 := by linear_combination ex17 + h15 - h16
  have h18 : x22 = 5863/80000 + 1/1600*s0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex22 + (x21)*h17 + (5863/10 + 5*s0 - 7*s1 + u1 + u2)*ex21
  have h19 : x23 = 5863/80000 + 1/1600*s0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex23 + h18
  have h20 : x33 = 23446137/80000 - 1/1600*s0 - 7993/8000*s1 - 1/8000*u1 - 1/8000*u2 := by linear_combination ex33 + ex6 - h19
  have h21 : x34 = 23446137/40000 - 1/800*s0 - 7993/4000*s1 - 1/4000*u1 - 1/4000*u2 := by linear_combination ex34 + (x33)*ex10 + (2)*h20
  have h22 : x35 = 23446137/40000 - 1/800*s0 - 7993/4000*s1 + 3999/4000*u1 + 3999/4000*u2 := by linear_combination ex35 + ex5 + h21
  have h23 : x7 = 5863/20 - s0 := by linear_combination ex7 + ex6
  have h24 : x8 = 5863/20 - s0 + u0 := by linear_combination ex8 + h23
  have h25 : x16 = 5863/20 - 6*s0 + 5*s1 + u0 := by linear_combination ex16 + h24 + h16
  have h26 : x19 = 5863/100000 - 3/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex19 + (x18)*h25 + (5863/20 - 6*s0 + 5*s1 + u0)*ex18
  have h27 : x20 = 5863/100000 + 2497/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex20 + h26
  have h28 : x26 = 5863/400000 - 39927/40000*s0 + 1597/1600*s1 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex26 + h19 - h27
  have h29 : x27 = 5863/80000 - 39927/8000*s0 + 1597/320*s1 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex27 + (x26)*ex13 + (5)*h28
  have h30 : x36 = 46886411/80000 + 39917/8000*s0 - 55911/8000*s1 + 1/1000*u0 + 7993/8000*u1 + 7993/8000*u2 := by linear_combination ex36 + h22 - h29
  have h31 : x37 = 93790411/80000 + 79917/8000*s0 - 111911/8000*s1 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2 := by linear_combination ex37 + h17 + h30
  have h32 : x39 = 93790411/1280000000 + 79917/128000000*s0 - 111911/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination ex39 + (x38)*h31 + (93790411/80000 + 79917/8000*s0 - 111911/8000*s1 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2)*ex38
  have h33 : x40 = 93790411/1280000000 + 79917/128000000*s0 + 127888089/128000000*s1 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination ex40 + h32
  have h34 : X5 = u1 + u2 := by linear_combination eX5 + eU1 + eU2
  have h35 : X9 = 5863/20 - S1 := by linear_combination eX9 + eX6
  have h36 : X11 = 5863/10 - 2*S1 := by linear_combination eX11 + (X10)*h35 + (5863/20 - S1)*eX10
  have h37 : X12 = 5863/10 - 2*S1 + u1 + u2 := by linear_combination eX12 + h34 + h36
  have h38 : X14 = S1 - s0 := by linear_combination eX14 - eS0
  have h39 : X15 = 5*S1 - 5*s0 := by linear_combination eX15 + (X14)*eX13 + (5)*h38
  have h40 : X17 = 5863/10 - 7*S1 + 5*s0 + u1 + u2 := by linear_combination eX17 + h37 - h39
  have h41 : X22 = 5863/80000 - 7/8000*S1 + 1/1600*s0 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX22 + (X21)*h40 + (5863/10 - 7*S1 + 5*s0 + u1 + u2)*eX21
  have h42 : X23 = 5863/80000 + 7993/8000*S1 + 1/1600*s0 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX23 + h41
  have h43 : X33 = 23446137/80000 - 7993/8000*S1 - 1/1600*s0 - 1/8000*u1 - 1/8000*u2 := by linear_combination eX33 + eX6 - h42
  have h44 : X34 = 23446137/40000 - 7993/4000*S1 - 1/800*s0 - 1/4000*u1 - 1/4000*u2 := by linear_combination eX34 + (X33)*eX10 + (2)*h43
  have h45 : X35 = 23446137/40000 - 7993/4000*S1 - 1/800*s0 + 3999/4000*u1 + 3999/4000*u2 := by linear_combination eX35 + h34 + h44
  have h46 : X7 = 5863/20 - s0 := by linear_combination eX7 + eX6 - eS0
  have h47 : X8 = 5863/20 - s0 + u0 := by linear_combination eX8 + eU0 + h46
  have h48 : X16 = 5863/20 + 5*S1 - 6*s0 + u0 := by linear_combination eX16 + h47 + h39
  have h49 : X19 = 5863/100000 + 1/1000*S1 - 3/2500*s0 + 1/5000*u0 := by linear_combination eX19 + (X18)*h48 + (5863/20 + 5*S1 - 6*s0 + u0)*eX18
  have h50 : X20 = 5863/100000 + 1/1000*S1 + 2497/2500*s0 + 1/5000*u0 := by linear_combination eX20 + eS0 + h49
  have h51 : X26 = 5863/400000 + 1597/1600*S1 - 39927/40000*s0 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX26 + h42 - h50
  have h52 : X27 = 5863/80000 + 1597/320*S1 - 39927/8000*s0 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination eX27 + (X26)*eX13 + (5)*h51
  have h53 : X36 = 46886411/80000 - 55911/8000*S1 + 39917/8000*s0 + 1/1000*u0 + 7993/8000*u1 + 7993/8000*u2 := by linear_combination eX36 + h45 - h52
  have h54 : X37 = 93790411/80000 - 111911/8000*S1 + 79917/8000*s0 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2 := by linear_combination eX37 + h40 + h53
  have h55 : X39 = 93790411/1280000000 - 111911/128000000*S1 + 79917/128000000*s0 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination eX39 + (X38)*h54 + (93790411/80000 - 111911/8000*S1 + 79917/8000*s0 + 1/1000*u0 + 15993/8000*u1 + 15993/8000*u2)*eX38
  have h56 : X40 = 93790411/1280000000 + 127888089/128000000*S1 + 79917/128000000*s0 + 1/16000000*u0 + 15993/128000000*u1 + 15993/128000000*u2 := by linear_combination eX40 + h55
  have h57 : (0:ℝ) ≤ 127888089/128000000*S1 - 127888089/128000000*s1 := by linear_combination 127888089/128000000*h12
  have h58 : x40 ≤ X40 := by linear_combination h57 + h33 - h56
  exact h58

/-- body 1 with temperature 1 -/
def Fact6 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 1 → s' i = s i) → (∀ i, u' i = u i) → s 1 ≤ s' 1 → (n 1) ≤ (n' 1)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact6 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact6
  intro hs hu le
  exact core6 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 26) (g.valR s u 27) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (Graph.row wf s u 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s u 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s u 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s u 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s u 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s u 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s u 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s u 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s u 28 33 (.bin .sub 6 23) rfl rfl) (Graph.row wf s u 29 34 (.bin .mul 10 33) rfl rfl) (Graph.row wf s u 30 35 (.bin .add 5 34) rfl rfl) (Graph.row wf s u 31 36 (.bin .sub 35 27) rfl rfl) (Graph.row wf s u 32 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s u 33 38 (.lit 0x3f10624dd2f1a9fc (1) 16000) rfl rfl) (Graph.row wf s u 34 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 35 40 (.bin .add 1 39) rfl rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0 (by decide)).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 2 rfl rfl).trans ((hu 0).trans (Graph.input wf s u 0 2 rfl rfl).symm)) ((Graph.input wf s' u' 1 3 rfl rfl).trans ((hu 1).trans (Graph.input wf s u 1 3 rfl rfl).symm)) ((Graph.input wf s' u' 2 4 rfl rfl).trans ((hu 2).trans (Graph.input wf s u 2 4 rfl rfl).symm)) (Graph.row wf s' u' 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s' u' 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s' u' 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s' u' 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s' u' 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s' u' 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s' u' 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s' u' 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s' u' 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s' u' 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s' u' 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s' u' 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s' u' 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s' u' 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s' u' 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s' u' 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s' u' 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s' u' 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s' u' 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s' u' 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s' u' 28 33 (.bin .sub 6 23) rfl rfl) (Graph.row wf s' u' 29 34 (.bin .mul 10 33) rfl rfl) (Graph.row wf s' u' 30 35 (.bin .add 5 34) rfl rfl) (Graph.row wf s' u' 31 36 (.bin .sub 35 27) rfl rfl) (Graph.row wf s' u' 32 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s' u' 33 38 (.lit 0x3f10624dd2f1a9fc (1) 16000) rfl rfl) (Graph.row wf s' u' 34 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s' u' 35 40 (.bin .add 1 39) rfl rfl) ((Graph.state wf s u 1 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 1 rfl).symm))

theorem core7 (s0 s1 u0 u1 u2 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 S0 S1 U0 U1 U2 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 X30 X31 X32 : ℝ)
    (ex5 : x5 = (u1 + u2))
    (ex6 : x6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (ex7 : x7 = (x6 - s0))
    (ex8 : x8 = (u0 + x7))
    (ex9 : x9 = (x6 - s1))
    (ex10 : x10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 * x10))
    (ex12 : x12 = (x5 + x11))
    (ex13 : x13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = (s1 - s0))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x8 + x15))
    (ex17 : x17 = (x12 - x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (ex19 : x19 = (x16 * x18))
    (ex20 : x20 = (s0 + x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (ex22 : x22 = (x17 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex24 : x24 = (x6 - x20))
    (ex25 : x25 = (u0 + x24))
    (ex26 : x26 = (x23 - x20))
    (ex27 : x27 = (x13 * x26))
    (ex28 : x28 = (x25 + x27))
    (ex29 : x29 = (x16 + x28))
    (ex30 : x30 = ((1:ℤ):ℝ)/((10000:ℕ):ℝ))
    (ex31 : x31 = (x29 * x30))
    (ex32 : x32 = (s0 + x31))
    (eS0 : S0 = s0)
    (eS1 : S1 = s1)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eX5 : X5 = (U1 + U2))
    (eX6 : X6 = ((5863:ℤ):ℝ)/((20:ℕ):ℝ))
    (eX7 : X7 = (X6 - S0))
    (eX8 : X8 = (U0 + X7))
    (eX9 : X9 = (X6 - S1))
    (eX10 : X10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX11 : X11 = (X9 * X10))
    (eX12 : X12 = (X5 + X11))
    (eX13 : X13 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX14 : X14 = (S1 - S0))
    (eX15 : X15 = (X13 * X14))
    (eX16 : X16 = (X8 + X15))
    (eX17 : X17 = (X12 - X15))
    (eX18 : X18 = ((1:ℤ):ℝ)/((5000:ℕ):ℝ))
    (eX19 : X19 = (X16 * X18))
    (eX20 : X20 = (S0 + X19))
    (eX21 : X21 = ((1:ℤ):ℝ)/((8000:ℕ):ℝ))
    (eX22 : X22 = (X17 * X21))
    (eX23 : X23 = (S1 + X22))
    (eX24 : X24 = (X6 - X20))
    (eX25 : X25 = (U0 + X24))
    (eX26 : X26 = (X23 - X20))
    (eX27 : X27 = (X13 * X26))
    (eX28 : X28 = (X25 + X27))
    (eX29 : X29 = (X16 + X28))
    (eX30 : X30 = ((1:ℤ):ℝ)/((10000:ℕ):ℝ))
    (eX31 : X31 = (X29 * X30))
    (eX32 : X32 = (S0 + X31))
    (hl : u0 ≤ U0)
    : x32 ≤ X32 := by
  have h12 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
  have h13 : x7 = 5863/20 - s0 := by linear_combination ex7 + ex6
  have h14 : x8 = 5863/20 - s0 + u0 := by linear_combination ex8 + h13
  have h15 : x15 = -5*s0 + 5*s1 := by linear_combination ex15 + (x14)*ex13 + (5)*ex14
  have h16 : x16 = 5863/20 - 6*s0 + 5*s1 + u0 := by linear_combination ex16 + h14 + h15
  have h17 : x19 = 5863/100000 - 3/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex19 + (x18)*h16 + (5863/20 - 6*s0 + 5*s1 + u0)*ex18
  have h18 : x20 = 5863/100000 + 2497/2500*s0 + 1/1000*s1 + 1/5000*u0 := by linear_combination ex20 + h17
  have h19 : x24 = 29309137/100000 - 2497/2500*s0 - 1/1000*s1 - 1/5000*u0 := by linear_combination ex24 + ex6 - h18
  have h20 : x25 = 29309137/100000 - 2497/2500*s0 - 1/1000*s1 + 4999/5000*u0 := by linear_combination ex25 + h19
  have h21 : x9 = 5863/20 - s1 := by linear_combination ex9 + ex6
  have h22 : x11 = 5863/10 - 2*s1 := by linear_combination ex11 + (x10)*h21 + (5863/20 - s1)*ex10
  have h23 : x12 = 5863/10 - 2*s1 + u1 + u2 := by linear_combination ex12 + ex5 + h22
  have h24 : x17 = 5863/10 + 5*s0 - 7*s1 + u1 + u2 := by linear_combination ex17 + h23 - h15
  have h25 : x22 = 5863/80000 + 1/1600*s0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex22 + (x21)*h24 + (5863/10 + 5*s0 - 7*s1 + u1 + u2)*ex21
  have h26 : x23 = 5863/80000 + 1/1600*s0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex23 + h25
  have h27 : x26 = 5863/400000 - 39927/40000*s0 + 1597/1600*s1 - 1/5000*u0 + 1/8000*u1 + 1/8000*u2 := by linear_combination ex26 + h26 - h18
  have h28 : x27 = 5863/80000 - 39927/8000*s0 + 1597/320*s1 - 1/1000*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex27 + (x26)*ex13 + (5)*h27
  have h29 : x28 = 117265863/400000 - 239587/40000*s0 + 39917/8000*s1 + 2497/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex28 + h20 + h28
  have h30 : x29 = 234525863/400000 - 479587/40000*s0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2 := by linear_combination ex29 + h16 + h29
  have h31 : x31 = 234525863/4000000000 - 479587/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination ex31 + (x30)*h30 + (234525863/400000 - 479587/40000*s0 + 79917/8000*s1 + 4997/2500*u0 + 1/1600*u1 + 1/1600*u2)*ex30
  have h32 : x32 = 234525863/4000000000 + 399520413/400000000*s0 + 79917/80000000*s1 + 4997/25000000*u0 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination ex32 + h31
  have h33 : X7 = 5863/20 - s0 := by linear_combination eX7 + eX6 - eS0
  have h34 : X8 = 5863/20 + U0 - s0 := by linear_combination eX8 + h33
  have h35 : X14 = -s0 + s1 := by linear_combination eX14 + eS1 - eS0
  have h36 : X15 = -5*s0 + 5*s1 := by linear_combination eX15 + (X14)*eX13 + (5)*h35
  have h37 : X16 = 5863/20 + U0 - 6*s0 + 5*s1 := by linear_combination eX16 + h34 + h36
  have h38 : X19 = 5863/100000 + 1/5000*U0 - 3/2500*s0 + 1/1000*s1 := by linear_combination eX19 + (X18)*h37 + (5863/20 + U0 - 6*s0 + 5*s1)*eX18
  have h39 : X20 = 5863/100000 + 1/5000*U0 + 2497/2500*s0 + 1/1000*s1 := by linear_combination eX20 + eS0 + h38
  have h40 : X24 = 29309137/100000 - 1/5000*U0 - 2497/2500*s0 - 1/1000*s1 := by linear_combination eX24 + eX6 - h39
  have h41 : X25 = 29309137/100000 + 4999/5000*U0 - 2497/2500*s0 - 1/1000*s1 := by linear_combination eX25 + h40
  have h42 : X5 = u1 + u2 := by linear_combination eX5 + eU1 + eU2
  have h43 : X9 = 5863/20 - s1 := by linear_combination eX9 + eX6 - eS1
  have h44 : X11 = 5863/10 - 2*s1 := by linear_combination eX11 + (X10)*h43 + (5863/20 - s1)*eX10
  have h45 : X12 = 5863/10 - 2*s1 + u1 + u2 := by linear_combination eX12 + h42 + h44
  have h46 : X17 = 5863/10 + 5*s0 - 7*s1 + u1 + u2 := by linear_combination eX17 + h45 - h36
  have h47 : X22 = 5863/80000 + 1/1600*s0 - 7/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX22 + (X21)*h46 + (5863/10 + 5*s0 - 7*s1 + u1 + u2)*eX21
  have h48 : X23 = 5863/80000 + 1/1600*s0 + 7993/8000*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX23 + eS1 + h47
  have h49 : X26 = 5863/400000 - 1/5000*U0 - 39927/40000*s0 + 1597/1600*s1 + 1/8000*u1 + 1/8000*u2 := by linear_combination eX26 + h48 - h39
  have h50 : X27 = 5863/80000 - 1/1000*U0 - 39927/8000*s0 + 1597/320*s1 + 1/1600*u1 + 1/1600*u2 := by linear_combination eX27 + (X26)*eX13 + (5)*h49
  have h51 : X28 = 117265863/400000 + 2497/2500*U0 - 239587/40000*s0 + 39917/8000*s1 + 1/1600*u1 + 1/1600*u2 := by linear_combination eX28 + h41 + h50
  have h52 : X29 = 234525863/400000 + 4997/2500*U0 - 479587/40000*s0 + 79917/8000*s1 + 1/1600*u1 + 1/1600*u2 := by linear_combination eX29 + h37 + h51
  have h53 : X31 = 234525863/4000000000 + 4997/25000000*U0 - 479587/400000000*s0 + 79917/80000000*s1 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination eX31 + (X30)*h52 + (234525863/400000 + 4997/2500*U0 - 479587/40000*s0 + 79917/8000*s1 + 1/1600*u1 + 1/1600*u2)*eX30
  have h54 : X32 = 234525863/4000000000 + 4997/25000000*U0 + 399520413/400000000*s0 + 79917/80000000*s1 + 1/16000000*u1 + 1/16000000*u2 := by linear_combination eX32 + eS0 + h53
  have h55 : (0:ℝ) ≤ 4997/25000000*U0 - 4997/25000000*u0 := by linear_combination 4997/25000000*h12
  have h56 : x32 ≤ X32 := by linear_combination h55 + h32 - h54
  exact h56

/-- load with its power -/
def Fact7 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n 0) ≤ (n' 0)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact7 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact7
  intro hs hu le
  exact core7 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (Graph.row wf s u 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s u 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s u 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s u 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s u 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s u 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s u 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s u 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 19 24 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 20 25 (.bin .add 2 24) rfl rfl) (Graph.row wf s u 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s u 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s u 23 28 (.bin .add 25 27) rfl rfl) (Graph.row wf s u 24 29 (.bin .add 16 28) rfl rfl) (Graph.row wf s u 25 30 (.lit 0x3f1a36e2eb1c432d (1) 10000) rfl rfl) (Graph.row wf s u 26 31 (.bin .mul 29 30) rfl rfl) (Graph.row wf s u 27 32 (.bin .add 0 31) rfl rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.state wf s' u' 1 rfl).trans ((hs 1).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.input wf s' u' 1 3 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 3 rfl rfl).symm)) ((Graph.input wf s' u' 2 4 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 4 rfl rfl).symm)) (Graph.row wf s' u' 0 5 (.bin .add 3 4) rfl rfl) (Graph.row wf s' u' 1 6 (.lit 0x4072526666666666 (5863) 20) rfl rfl) (Graph.row wf s' u' 2 7 (.bin .sub 6 0) rfl rfl) (Graph.row wf s' u' 3 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s' u' 4 9 (.bin .sub 6 1) rfl rfl) (Graph.row wf s' u' 5 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 6 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s' u' 7 12 (.bin .add 5 11) rfl rfl) (Graph.row wf s' u' 8 13 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s' u' 9 14 (.bin .sub 1 0) rfl rfl) (Graph.row wf s' u' 10 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s' u' 11 16 (.bin .add 8 15) rfl rfl) (Graph.row wf s' u' 12 17 (.bin .sub 12 15) rfl rfl) (Graph.row wf s' u' 13 18 (.lit 0x3f2a36e2eb1c432d (1) 5000) rfl rfl) (Graph.row wf s' u' 14 19 (.bin .mul 16 18) rfl rfl) (Graph.row wf s' u' 15 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s' u' 16 21 (.lit 0x3f20624dd2f1a9fc (1) 8000) rfl rfl) (Graph.row wf s' u' 17 22 (.bin .mul 17 21) rfl rfl) (Graph.row wf s' u' 18 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s' u' 19 24 (.bin .sub 6 20) rfl rfl) (Graph.row wf s' u' 20 25 (.bin .add 2 24) rfl rfl) (Graph.row wf s' u' 21 26 (.bin .sub 23 20) rfl rfl) (Graph.row wf s' u' 22 27 (.bin .mul 13 26) rfl rfl) (Graph.row wf s' u' 23 28 (.bin .add 25 27) rfl rfl) (Graph.row wf s' u' 24 29 (.bin .add 16 28) rfl rfl) (Graph.row wf s' u' 25 30 (.lit 0x3f1a36e2eb1c432d (1) 10000) rfl rfl) (Graph.row wf s' u' 26 31 (.bin .mul 29 30) rfl rfl) (Graph.row wf s' u' 27 32 (.bin .add 0 31) rfl rfl) ((Graph.input wf s u 0 2 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 2 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact4 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact5 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact6 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact7 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fun _ _ h' => fact3 h h', fun _ _ h' => fact4 h h', fun _ _ h' => fact5 h h', fun _ _ h' => fact6 h h', fun _ _ h' => fact7 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 5 40])
def gStep : StepCert := ⟨100, gPlan, [(0, 1041843, 63), (1, 522169, 62)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0)], [], true⟩
def gRun : RunCert := ⟨100, 1000, [0, 1], true, [⟨[], [], gPlan, [129175685630070514748, 127393808527211149791], [(0, [143189781314915619, 143532597012794710], [[1266130728357200261861915389724, 1266335412730492613630096201], [791459632956557883518812278, 1266542287366337671961269577334]])]⟩], [(0, 917849, 53), (1, 226297, 51)], [(0, 917849, 53), (1, 917849, 53), (2, 226297, 51), (3, 226297, 51), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(1041843, 63), (522169, 62)], [], 1000, [(917849, 53), (226297, 51)], []⟩

theorem accepted : check g K c = true := by decide +kernel

theorem ranged : g.ranged = true := by decide +kernel

theorem oneStep : stepOk g gStep = true := by decide +kernel

theorem oneStepFits : bounds.fitsStep g gStep = true := by decide +kernel

theorem allSteps : runOk g gRun = true := by decide +kernel

theorem allStepsFits : bounds.fitsRun g gRun = true := by decide +kernel

theorem law : Verified K g Facts bounds :=
  verified (P := Facts) (n := bounds) accepted wf ranged facts oneStep oneStepFits allSteps allStepsFits

#print axioms law
#eval IO.println K.text

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open LeapLib.Law.KernelIR
def stepSource : Source := ⟨2, 0, 3, [
    .act 0,
    .act 1,
    .act 2,
    .bin .add 1 2,
    .lit 0x4072526666666666 (5863) 20,
    .state 0,
    .state 1,
    .bin .sub 4 5,
    .bin .add 0 7,
    .bin .sub 4 6,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 9 10,
    .bin .add 3 11,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 6 5,
    .bin .mul 13 14,
    .bin .add 8 15,
    .bin .sub 12 15,
    .lit 0x3f2a36e2eb1c432d (1) 5000,
    .bin .mul 16 18,
    .bin .add 5 19,
    .lit 0x3f20624dd2f1a9fc (1) 8000,
    .bin .mul 17 21,
    .bin .add 6 22,
    .bin .sub 4 20,
    .bin .add 0 24,
    .bin .sub 4 23,
    .bin .mul 10 26,
    .bin .add 3 27,
    .bin .sub 23 20,
    .bin .mul 13 29,
    .bin .add 25 30,
    .bin .sub 28 30,
    .bin .add 16 31,
    .lit 0x3f1a36e2eb1c432d (1) 10000,
    .bin .mul 33 34,
    .bin .add 5 35,
    .bin .add 17 32,
    .lit 0x3f10624dd2f1a9fc (1) 16000,
    .bin .mul 37 38,
    .bin .add 6 39,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x408f400000000000 (1000) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x40c3880000000000 (10000) 1],
  [36, 40], [⟨.ge, 5, 41⟩, ⟨.le, 5, 42⟩, ⟨.ge, 6, 41⟩, ⟨.le, 6, 42⟩, ⟨.ge, 0, 43⟩, ⟨.le, 0, 44⟩, ⟨.ge, 1, 43⟩, ⟨.le, 1, 44⟩, ⟨.ge, 2, 43⟩, ⟨.le, 2, 44⟩]⟩
def stepIds : List Nat := [2, 3, 4, 5, 6, 0, 1, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 33, 34, 35, 26, 27, 28, 36, 29, 30, 31, 32, 37, 38, 39, 40, 41, 42, 43, 44]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
