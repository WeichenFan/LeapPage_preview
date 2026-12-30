import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨8, 0, [
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 0 9,
    .bin .sub 7 10,
    .una .neg 1,
    .bin .sub 11 12,
    .bin .mul 8 13,
    .bin .add 0 14,
    .bin .mul 1 9,
    .bin .sub 0 16,
    .una .neg 2,
    .bin .sub 17 18,
    .bin .mul 8 19,
    .bin .add 1 20,
    .bin .mul 2 9,
    .bin .sub 1 22,
    .una .neg 3,
    .bin .sub 23 24,
    .bin .mul 8 25,
    .bin .add 2 26,
    .bin .mul 3 9,
    .bin .sub 2 28,
    .una .neg 4,
    .bin .sub 29 30,
    .bin .mul 8 31,
    .bin .add 3 32,
    .bin .mul 4 9,
    .bin .sub 3 34,
    .una .neg 5,
    .bin .sub 35 36,
    .bin .mul 8 37,
    .bin .add 4 38,
    .bin .mul 5 9,
    .bin .sub 4 40,
    .una .neg 6,
    .bin .sub 41 42,
    .bin .mul 8 43,
    .bin .add 5 44,
    .bin .mul 6 9,
    .bin .sub 5 46,
    .una .neg 7,
    .bin .sub 47 48,
    .bin .mul 8 49,
    .bin .add 6 50,
    .bin .mul 7 9,
    .bin .sub 6 52,
    .una .neg 0,
    .bin .sub 53 54,
    .bin .mul 8 55,
    .bin .add 7 56,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [15, 21, 27, 33, 39, 45, 51, 57], [⟨.ge, 0, 58⟩, ⟨.le, 0, 59⟩, ⟨.ge, 1, 58⟩, ⟨.le, 1, 59⟩, ⟨.ge, 2, 58⟩, ⟨.le, 2, 59⟩, ⟨.ge, 3, 58⟩, ⟨.le, 3, 59⟩, ⟨.ge, 4, 58⟩, ⟨.le, 4, 59⟩, ⟨.ge, 5, 58⟩, ⟨.le, 5, 59⟩, ⟨.ge, 6, 58⟩, ⟨.le, 6, 59⟩, ⟨.ge, 7, 58⟩, ⟨.le, 7, 59⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 86, 233, 33, [
  ⟨none, false, [
    .param32 8 0,
    .param32 7 1,
    .param64 1 2,
    .param64 2 4,
    .param64 3 5,
    .special 9 .ctaid,
    .special 10 .ntid,
    .special 11 .tid,
    .mad32 1 9 10 11,
    .setpR .ge 1 1 8], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 4 1,
    .madw 6 1 64 4,
    .ldF 225 6 0,
    .ldF 226 6 8,
    .ldF 227 6 16,
    .ldF 228 6 24,
    .ldF 229 6 32,
    .ldF 230 6 40,
    .ldF 231 6 48,
    .ldF 232 6 56,
    .setpK .lt 2 7 1,
    .imm32 85 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 85 1,
    .imm32 83 0,
    .movF 217 232,
    .movF 218 231,
    .movF 219 230,
    .movF 220 229,
    .movF 221 228,
    .movF 222 227,
    .movF 223 226,
    .movF 224 225], .next⟩,
  ⟨some 3, true, [
    .immF 162 4611686018427387904,
    .bin .mul 41 224 162,
    .bin .sub 44 217 41,
    .una .neg 47 223,
    .bin .sub 49 44 47,
    .immF 172 4591870180066957722,
    .bin .mul 52 172 49,
    .bin .add 225 224 52,
    .bin .mul 58 223 162,
    .bin .sub 61 224 58,
    .una .neg 64 222,
    .bin .sub 66 61 64,
    .bin .mul 69 172 66,
    .bin .add 226 223 69,
    .bin .mul 75 222 162,
    .bin .sub 78 223 75,
    .una .neg 81 221,
    .bin .sub 83 78 81,
    .bin .mul 86 172 83,
    .bin .add 227 222 86,
    .bin .mul 92 221 162,
    .bin .sub 95 222 92,
    .una .neg 98 220,
    .bin .sub 100 95 98,
    .bin .mul 103 172 100,
    .bin .add 228 221 103,
    .bin .mul 109 220 162,
    .bin .sub 112 221 109,
    .una .neg 115 219,
    .bin .sub 117 112 115,
    .bin .mul 120 172 117,
    .bin .add 229 220 120,
    .bin .mul 126 219 162,
    .bin .sub 129 220 126,
    .una .neg 132 218,
    .bin .sub 134 129 132,
    .bin .mul 137 172 134,
    .bin .add 230 219 137,
    .bin .mul 143 218 162,
    .bin .sub 146 219 143,
    .una .neg 149 217,
    .bin .sub 151 146 149,
    .bin .mul 154 172 151,
    .bin .add 231 218 154,
    .bin .mul 160 217 162,
    .bin .sub 163 218 160,
    .una .neg 166 224,
    .bin .sub 168 163 166,
    .bin .mul 171 172 168,
    .bin .add 232 217 171,
    .immF 206 13830554455654793216,
    .bit .ge 16 224 206,
    .and32 17 85 16,
    .immF 208 4607182418800017408,
    .bit .le 20 224 208,
    .and32 21 17 20,
    .bit .ge 24 223 206,
    .and32 25 21 24,
    .bit .le 28 223 208,
    .and32 29 25 28,
    .bit .ge 32 222 206,
    .and32 33 29 32,
    .bit .le 36 222 208,
    .and32 37 33 36,
    .bit .ge 40 221 206,
    .and32 41 37 40,
    .bit .le 44 221 208,
    .and32 45 41 44,
    .bit .ge 48 220 206,
    .and32 49 45 48,
    .bit .le 52 220 208,
    .and32 53 49 52,
    .bit .ge 56 219 206,
    .and32 57 53 56,
    .bit .le 60 219 208,
    .and32 61 57 60,
    .bit .ge 64 218 206,
    .and32 65 61 64,
    .bit .le 68 218 208,
    .and32 69 65 68,
    .bit .ge 72 217 206,
    .and32 73 69 72,
    .bit .le 76 217 208,
    .and32 85 73 76,
    .add32 83 83 1,
    .setpR .lt 3 83 7,
    .movF 217 232,
    .movF 218 231,
    .movF 219 230,
    .movF 220 229,
    .movF 221 228,
    .movF 222 227,
    .movF 223 226,
    .movF 224 225], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 16 2,
    .madw 18 1 64 16,
    .cvta 20 3,
    .madw 22 1 4 20,
    .stF 18 0 225,
    .stF 18 8 226,
    .stF 18 16 227,
    .stF 18 24 228,
    .stF 18 32 229,
    .stF 18 40 230,
    .stF 18 48 231,
    .stF 18 56 232,
    .st32 22 0 85], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[8, 9, 58, 59],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 10, 11, 12, 13, 0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(224, (.val 0)), (217, (.val 7)), (223, (.val 1)), (222, (.val 2)), (221, (.val 3)), (220, (.val 4)), (219, (.val 5)), (218, (.val 6))], [(85, (.flg true 0)), (83, (.ctr 0)), (7, .TT), (1, .env)], [(2, .xO, 0), (3, .flag, 0)]⟩,
  ⟨[(225, (.val 0)), (226, (.val 1)), (227, (.val 2)), (228, (.val 3)), (229, (.val 4)), (230, (.val 5)), (231, (.val 6)), (232, (.val 7))], [(1, .env), (85, (.flg true 0))], [(2, .xO, 0), (3, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 s3 s4 s5 s6 s7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (s0 * x9))
    (ex11 : x11 = (s7 - x10))
    (ex12 : x12 = (-s1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex16 : x16 = (s1 * x9))
    (ex17 : x17 = (s0 - x16))
    (ex18 : x18 = (-s2))
    (ex19 : x19 = (x17 - x18))
    (ex20 : x20 = (x8 * x19))
    (ex21 : x21 = (s1 + x20))
    (ex22 : x22 = (s2 * x9))
    (ex23 : x23 = (s1 - x22))
    (ex24 : x24 = (-s3))
    (ex25 : x25 = (x23 - x24))
    (ex26 : x26 = (x8 * x25))
    (ex27 : x27 = (s2 + x26))
    (ex28 : x28 = (s3 * x9))
    (ex29 : x29 = (s2 - x28))
    (ex30 : x30 = (-s4))
    (ex31 : x31 = (x29 - x30))
    (ex32 : x32 = (x8 * x31))
    (ex33 : x33 = (s3 + x32))
    (ex34 : x34 = (s4 * x9))
    (ex35 : x35 = (s3 - x34))
    (ex36 : x36 = (-s5))
    (ex37 : x37 = (x35 - x36))
    (ex38 : x38 = (x8 * x37))
    (ex39 : x39 = (s4 + x38))
    (ex40 : x40 = (s5 * x9))
    (ex41 : x41 = (s4 - x40))
    (ex42 : x42 = (-s6))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x8 * x43))
    (ex45 : x45 = (s5 + x44))
    (ex46 : x46 = (s6 * x9))
    (ex47 : x47 = (s5 - x46))
    (ex48 : x48 = (-s7))
    (ex49 : x49 = (x47 - x48))
    (ex50 : x50 = (x8 * x49))
    (ex51 : x51 = (s6 + x50))
    (ex52 : x52 = (s7 * x9))
    (ex53 : x53 = (s6 - x52))
    (ex54 : x54 = (-s0))
    (ex55 : x55 = (x53 - x54))
    (ex56 : x56 = (x8 * x55))
    (ex57 : x57 = (s7 + x56))
    (ey0 : y0 = (x15 + x21))
    (ey1 : y1 = (x27 + y0))
    (ey2 : y2 = (x33 + y1))
    (ey3 : y3 = (x39 + y2))
    (ey4 : y4 = (x45 + y3))
    (ey5 : y5 = (x51 + y4))
    (ey6 : y6 = (x57 + y5))
    (ey7 : y7 = (s0 + s1))
    (ey8 : y8 = (s2 + y7))
    (ey9 : y9 = (s3 + y8))
    (ey10 : y10 = (s4 + y9))
    (ey11 : y11 = (s5 + y10))
    (ey12 : y12 = (s6 + y11))
    (ey13 : y13 = (s7 + y12))
    : y6 = y13 := by
  have h16 : x10 = 2*s0 := by linear_combination ex10 + (s0)*ex9
  have h17 : x11 = -2*s0 + s7 := by linear_combination ex11 - h16
  have h18 : x13 = -2*s0 + s1 + s7 := by linear_combination ex13 + h17 - ex12
  have h19 : x14 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex14 + (x13)*ex8 + (3602879701896397/36028797018963968)*h18
  have h20 : x15 = 14411518807585587/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex15 + h19
  have h21 : x16 = 2*s1 := by linear_combination ex16 + (s1)*ex9
  have h22 : x17 = s0 - 2*s1 := by linear_combination ex17 - h21
  have h23 : x19 = s0 - 2*s1 + s2 := by linear_combination ex19 + h22 - ex18
  have h24 : x20 = 3602879701896397/36028797018963968*s0 - 3602879701896397/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex20 + (x19)*ex8 + (3602879701896397/36028797018963968)*h23
  have h25 : x21 = 3602879701896397/36028797018963968*s0 + 14411518807585587/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex21 + h24
  have h26 : x22 = 2*s2 := by linear_combination ex22 + (s2)*ex9
  have h27 : x23 = s1 - 2*s2 := by linear_combination ex23 - h26
  have h28 : x25 = s1 - 2*s2 + s3 := by linear_combination ex25 + h27 - ex24
  have h29 : x26 = 3602879701896397/36028797018963968*s1 - 3602879701896397/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex26 + (x25)*ex8 + (3602879701896397/36028797018963968)*h28
  have h30 : x27 = 3602879701896397/36028797018963968*s1 + 14411518807585587/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex27 + h29
  have h31 : x28 = 2*s3 := by linear_combination ex28 + (s3)*ex9
  have h32 : x29 = s2 - 2*s3 := by linear_combination ex29 - h31
  have h33 : x31 = s2 - 2*s3 + s4 := by linear_combination ex31 + h32 - ex30
  have h34 : x32 = 3602879701896397/36028797018963968*s2 - 3602879701896397/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex32 + (x31)*ex8 + (3602879701896397/36028797018963968)*h33
  have h35 : x33 = 3602879701896397/36028797018963968*s2 + 14411518807585587/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex33 + h34
  have h36 : x34 = 2*s4 := by linear_combination ex34 + (s4)*ex9
  have h37 : x35 = s3 - 2*s4 := by linear_combination ex35 - h36
  have h38 : x37 = s3 - 2*s4 + s5 := by linear_combination ex37 + h37 - ex36
  have h39 : x38 = 3602879701896397/36028797018963968*s3 - 3602879701896397/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex38 + (x37)*ex8 + (3602879701896397/36028797018963968)*h38
  have h40 : x39 = 3602879701896397/36028797018963968*s3 + 14411518807585587/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex39 + h39
  have h41 : x40 = 2*s5 := by linear_combination ex40 + (s5)*ex9
  have h42 : x41 = s4 - 2*s5 := by linear_combination ex41 - h41
  have h43 : x43 = s4 - 2*s5 + s6 := by linear_combination ex43 + h42 - ex42
  have h44 : x44 = 3602879701896397/36028797018963968*s4 - 3602879701896397/18014398509481984*s5 + 3602879701896397/36028797018963968*s6 := by linear_combination ex44 + (x43)*ex8 + (3602879701896397/36028797018963968)*h43
  have h45 : x45 = 3602879701896397/36028797018963968*s4 + 14411518807585587/18014398509481984*s5 + 3602879701896397/36028797018963968*s6 := by linear_combination ex45 + h44
  have h46 : x46 = 2*s6 := by linear_combination ex46 + (s6)*ex9
  have h47 : x47 = s5 - 2*s6 := by linear_combination ex47 - h46
  have h48 : x49 = s5 - 2*s6 + s7 := by linear_combination ex49 + h47 - ex48
  have h49 : x50 = 3602879701896397/36028797018963968*s5 - 3602879701896397/18014398509481984*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ex50 + (x49)*ex8 + (3602879701896397/36028797018963968)*h48
  have h50 : x51 = 3602879701896397/36028797018963968*s5 + 14411518807585587/18014398509481984*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ex51 + h49
  have h51 : x52 = 2*s7 := by linear_combination ex52 + (s7)*ex9
  have h52 : x53 = s6 - 2*s7 := by linear_combination ex53 - h51
  have h53 : x55 = s0 + s6 - 2*s7 := by linear_combination ex55 + h52 - ex54
  have h54 : x56 = 3602879701896397/36028797018963968*s0 + 3602879701896397/36028797018963968*s6 - 3602879701896397/18014398509481984*s7 := by linear_combination ex56 + (x55)*ex8 + (3602879701896397/36028797018963968)*h53
  have h55 : x57 = 3602879701896397/36028797018963968*s0 + 3602879701896397/36028797018963968*s6 + 14411518807585587/18014398509481984*s7 := by linear_combination ex57 + h54
  have h56 : y0 = 32425917317067571/36028797018963968*s0 + 32425917317067571/36028797018963968*s1 + 3602879701896397/36028797018963968*s2 + 3602879701896397/36028797018963968*s7 := by linear_combination ey0 + h20 + h25
  have h57 : y1 = 32425917317067571/36028797018963968*s0 + s1 + 32425917317067571/36028797018963968*s2 + 3602879701896397/36028797018963968*s3 + 3602879701896397/36028797018963968*s7 := by linear_combination ey1 + h30 + h56
  have h58 : y2 = 32425917317067571/36028797018963968*s0 + s1 + s2 + 32425917317067571/36028797018963968*s3 + 3602879701896397/36028797018963968*s4 + 3602879701896397/36028797018963968*s7 := by linear_combination ey2 + h35 + h57
  have h59 : y3 = 32425917317067571/36028797018963968*s0 + s1 + s2 + s3 + 32425917317067571/36028797018963968*s4 + 3602879701896397/36028797018963968*s5 + 3602879701896397/36028797018963968*s7 := by linear_combination ey3 + h40 + h58
  have h60 : y4 = 32425917317067571/36028797018963968*s0 + s1 + s2 + s3 + s4 + 32425917317067571/36028797018963968*s5 + 3602879701896397/36028797018963968*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ey4 + h45 + h59
  have h61 : y5 = 32425917317067571/36028797018963968*s0 + s1 + s2 + s3 + s4 + s5 + 32425917317067571/36028797018963968*s6 + 3602879701896397/18014398509481984*s7 := by linear_combination ey5 + h50 + h60
  have h62 : y8 = s0 + s1 + s2 := by linear_combination ey8 + ey7
  have h63 : y9 = s0 + s1 + s2 + s3 := by linear_combination ey9 + h62
  have h64 : y10 = s0 + s1 + s2 + s3 + s4 := by linear_combination ey10 + h63
  have h65 : y11 = s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ey11 + h64
  have h66 : y12 = s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ey12 + h65
  have h67 : y6 = s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ey6 + h55 + h61
  have h68 : y13 = s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ey13 + h66
  have h69 : y6 = y13 := by linear_combination h67 - h68
  exact h69

/-- conservation over the periodic ring -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 7) + ((n 6) + ((n 5) + ((n 4) + ((n 3) + ((n 2) + ((n 0) + (n 1)))))))) = ((s 7) + ((s 6) + ((s 5) + ((s 4) + ((s 3) + ((s 2) + ((s 0) + (s 1))))))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 0 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 7 10) rfl rfl) (Graph.row wf s u 4 12 (.una .neg 1) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 0 16) rfl rfl) (Graph.row wf s u 10 18 (.una .neg 2) rfl rfl) (Graph.row wf s u 11 19 (.bin .sub 17 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 2 9) rfl rfl) (Graph.row wf s u 15 23 (.bin .sub 1 22) rfl rfl) (Graph.row wf s u 16 24 (.una .neg 3) rfl rfl) (Graph.row wf s u 17 25 (.bin .sub 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 8 25) rfl rfl) (Graph.row wf s u 19 27 (.bin .add 2 26) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 3 9) rfl rfl) (Graph.row wf s u 21 29 (.bin .sub 2 28) rfl rfl) (Graph.row wf s u 22 30 (.una .neg 4) rfl rfl) (Graph.row wf s u 23 31 (.bin .sub 29 30) rfl rfl) (Graph.row wf s u 24 32 (.bin .mul 8 31) rfl rfl) (Graph.row wf s u 25 33 (.bin .add 3 32) rfl rfl) (Graph.row wf s u 26 34 (.bin .mul 4 9) rfl rfl) (Graph.row wf s u 27 35 (.bin .sub 3 34) rfl rfl) (Graph.row wf s u 28 36 (.una .neg 5) rfl rfl) (Graph.row wf s u 29 37 (.bin .sub 35 36) rfl rfl) (Graph.row wf s u 30 38 (.bin .mul 8 37) rfl rfl) (Graph.row wf s u 31 39 (.bin .add 4 38) rfl rfl) (Graph.row wf s u 32 40 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 33 41 (.bin .sub 4 40) rfl rfl) (Graph.row wf s u 34 42 (.una .neg 6) rfl rfl) (Graph.row wf s u 35 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 36 44 (.bin .mul 8 43) rfl rfl) (Graph.row wf s u 37 45 (.bin .add 5 44) rfl rfl) (Graph.row wf s u 38 46 (.bin .mul 6 9) rfl rfl) (Graph.row wf s u 39 47 (.bin .sub 5 46) rfl rfl) (Graph.row wf s u 40 48 (.una .neg 7) rfl rfl) (Graph.row wf s u 41 49 (.bin .sub 47 48) rfl rfl) (Graph.row wf s u 42 50 (.bin .mul 8 49) rfl rfl) (Graph.row wf s u 43 51 (.bin .add 6 50) rfl rfl) (Graph.row wf s u 44 52 (.bin .mul 7 9) rfl rfl) (Graph.row wf s u 45 53 (.bin .sub 6 52) rfl rfl) (Graph.row wf s u 46 54 (.una .neg 0) rfl rfl) (Graph.row wf s u 47 55 (.bin .sub 53 54) rfl rfl) (Graph.row wf s u 48 56 (.bin .mul 8 55) rfl rfl) (Graph.row wf s u 49 57 (.bin .add 7 56) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 s7 x8 x9 x10 x11 x12 x13 x14 x15 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (s0 * x9))
    (ex11 : x11 = (s7 - x10))
    (ex12 : x12 = (-s1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ey0 : y0 = (x15 - s0))
    (ey1 : y1 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ey2 : y2 = (s7 - s0))
    (ey3 : y3 = (s1 - s0))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (y1 * y4))
    : y0 = y5 := by
  have h6 : x10 = 2*s0 := by linear_combination ex10 + (s0)*ex9
  have h7 : x11 = -2*s0 + s7 := by linear_combination ex11 - h6
  have h8 : x13 = -2*s0 + s1 + s7 := by linear_combination ex13 + h7 - ex12
  have h9 : x14 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex14 + (x13)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x15 = 14411518807585587/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex15 + h9
  have h11 : y0 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ey0 + h10
  have h12 : y4 = -2*s0 + s1 + s7 := by linear_combination ey4 + ey2 + ey3
  have h13 : y5 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ey5 + (y4)*ey1 + (3602879701896397/36028797018963968)*h12
  have h14 : y0 = y5 := by linear_combination h11 - h13
  exact h14

/-- prefix balance through cell 0 -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) = ((3602879701896397/36028797018963968:ℝ) * (((s 7) - (s 0)) + ((s 1) - (s 0))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) _ (3602879701896397/36028797018963968:ℝ) _ _ _ _ (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 0 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 7 10) rfl rfl) (Graph.row wf s u 4 12 (.una .neg 1) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 0 14) rfl rfl) rfl (by norm_num) rfl rfl rfl rfl

theorem core2 (s0 s1 s2 s7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (s0 * x9))
    (ex11 : x11 = (s7 - x10))
    (ex12 : x12 = (-s1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex16 : x16 = (s1 * x9))
    (ex17 : x17 = (s0 - x16))
    (ex18 : x18 = (-s2))
    (ex19 : x19 = (x17 - x18))
    (ex20 : x20 = (x8 * x19))
    (ex21 : x21 = (s1 + x20))
    (ey0 : y0 = (x15 + x21))
    (ey1 : y1 = (s0 + s1))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ey4 : y4 = (s7 - s0))
    (ey5 : y5 = (s2 - s1))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (y3 * y6))
    : y2 = y7 := by
  have h8 : x10 = 2*s0 := by linear_combination ex10 + (s0)*ex9
  have h9 : x11 = -2*s0 + s7 := by linear_combination ex11 - h8
  have h10 : x13 = -2*s0 + s1 + s7 := by linear_combination ex13 + h9 - ex12
  have h11 : x14 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex14 + (x13)*ex8 + (3602879701896397/36028797018963968)*h10
  have h12 : x15 = 14411518807585587/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex15 + h11
  have h13 : x16 = 2*s1 := by linear_combination ex16 + (s1)*ex9
  have h14 : x17 = s0 - 2*s1 := by linear_combination ex17 - h13
  have h15 : x19 = s0 - 2*s1 + s2 := by linear_combination ex19 + h14 - ex18
  have h16 : x20 = 3602879701896397/36028797018963968*s0 - 3602879701896397/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex20 + (x19)*ex8 + (3602879701896397/36028797018963968)*h15
  have h17 : x21 = 3602879701896397/36028797018963968*s0 + 14411518807585587/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex21 + h16
  have h18 : y0 = 32425917317067571/36028797018963968*s0 + 32425917317067571/36028797018963968*s1 + 3602879701896397/36028797018963968*s2 + 3602879701896397/36028797018963968*s7 := by linear_combination ey0 + h12 + h17
  have h19 : y6 = -s0 - s1 + s2 + s7 := by linear_combination ey6 + ey4 + ey5
  have h20 : y2 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s2 + 3602879701896397/36028797018963968*s7 := by linear_combination ey2 + h18 - ey1
  have h21 : y7 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s2 + 3602879701896397/36028797018963968*s7 := by linear_combination ey7 + (y6)*ey3 + (3602879701896397/36028797018963968)*h19
  have h22 : y2 = y7 := by linear_combination h20 - h21
  exact h22

/-- prefix balance through cell 1 -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 0) + (n 1)) - ((s 0) + (s 1))) = ((3602879701896397/36028797018963968:ℝ) * (((s 7) - (s 0)) + ((s 2) - (s 1))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) _ _ _ (3602879701896397/36028797018963968:ℝ) _ _ _ _ (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 0 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 7 10) rfl rfl) (Graph.row wf s u 4 12 (.una .neg 1) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 0 16) rfl rfl) (Graph.row wf s u 10 18 (.una .neg 2) rfl rfl) (Graph.row wf s u 11 19 (.bin .sub 17 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 1 20) rfl rfl) rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core3 (s0 s1 s2 s3 s7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (s0 * x9))
    (ex11 : x11 = (s7 - x10))
    (ex12 : x12 = (-s1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex16 : x16 = (s1 * x9))
    (ex17 : x17 = (s0 - x16))
    (ex18 : x18 = (-s2))
    (ex19 : x19 = (x17 - x18))
    (ex20 : x20 = (x8 * x19))
    (ex21 : x21 = (s1 + x20))
    (ex22 : x22 = (s2 * x9))
    (ex23 : x23 = (s1 - x22))
    (ex24 : x24 = (-s3))
    (ex25 : x25 = (x23 - x24))
    (ex26 : x26 = (x8 * x25))
    (ex27 : x27 = (s2 + x26))
    (ey0 : y0 = (x15 + x21))
    (ey1 : y1 = (x27 + y0))
    (ey2 : y2 = (s0 + s1))
    (ey3 : y3 = (s2 + y2))
    (ey4 : y4 = (y1 - y3))
    (ey5 : y5 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ey6 : y6 = (s7 - s0))
    (ey7 : y7 = (s3 - s2))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (y5 * y8))
    : y4 = y9 := by
  have h10 : x10 = 2*s0 := by linear_combination ex10 + (s0)*ex9
  have h11 : x11 = -2*s0 + s7 := by linear_combination ex11 - h10
  have h12 : x13 = -2*s0 + s1 + s7 := by linear_combination ex13 + h11 - ex12
  have h13 : x14 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex14 + (x13)*ex8 + (3602879701896397/36028797018963968)*h12
  have h14 : x15 = 14411518807585587/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex15 + h13
  have h15 : x16 = 2*s1 := by linear_combination ex16 + (s1)*ex9
  have h16 : x17 = s0 - 2*s1 := by linear_combination ex17 - h15
  have h17 : x19 = s0 - 2*s1 + s2 := by linear_combination ex19 + h16 - ex18
  have h18 : x20 = 3602879701896397/36028797018963968*s0 - 3602879701896397/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex20 + (x19)*ex8 + (3602879701896397/36028797018963968)*h17
  have h19 : x21 = 3602879701896397/36028797018963968*s0 + 14411518807585587/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex21 + h18
  have h20 : x22 = 2*s2 := by linear_combination ex22 + (s2)*ex9
  have h21 : x23 = s1 - 2*s2 := by linear_combination ex23 - h20
  have h22 : x25 = s1 - 2*s2 + s3 := by linear_combination ex25 + h21 - ex24
  have h23 : x26 = 3602879701896397/36028797018963968*s1 - 3602879701896397/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex26 + (x25)*ex8 + (3602879701896397/36028797018963968)*h22
  have h24 : x27 = 3602879701896397/36028797018963968*s1 + 14411518807585587/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex27 + h23
  have h25 : y0 = 32425917317067571/36028797018963968*s0 + 32425917317067571/36028797018963968*s1 + 3602879701896397/36028797018963968*s2 + 3602879701896397/36028797018963968*s7 := by linear_combination ey0 + h14 + h19
  have h26 : y1 = 32425917317067571/36028797018963968*s0 + s1 + 32425917317067571/36028797018963968*s2 + 3602879701896397/36028797018963968*s3 + 3602879701896397/36028797018963968*s7 := by linear_combination ey1 + h24 + h25
  have h27 : y3 = s0 + s1 + s2 := by linear_combination ey3 + ey2
  have h28 : y8 = -s0 - s2 + s3 + s7 := by linear_combination ey8 + ey6 + ey7
  have h29 : y4 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s2 + 3602879701896397/36028797018963968*s3 + 3602879701896397/36028797018963968*s7 := by linear_combination ey4 + h26 - h27
  have h30 : y9 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s2 + 3602879701896397/36028797018963968*s3 + 3602879701896397/36028797018963968*s7 := by linear_combination ey9 + (y8)*ey5 + (3602879701896397/36028797018963968)*h28
  have h31 : y4 = y9 := by linear_combination h29 - h30
  exact h31

/-- prefix balance through cell 2 -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 2) + ((n 0) + (n 1))) - ((s 2) + ((s 0) + (s 1)))) = ((3602879701896397/36028797018963968:ℝ) * (((s 7) - (s 0)) + ((s 3) - (s 2))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 3 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) _ _ _ _ _ (3602879701896397/36028797018963968:ℝ) _ _ _ _ (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 0 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 7 10) rfl rfl) (Graph.row wf s u 4 12 (.una .neg 1) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 0 16) rfl rfl) (Graph.row wf s u 10 18 (.una .neg 2) rfl rfl) (Graph.row wf s u 11 19 (.bin .sub 17 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 2 9) rfl rfl) (Graph.row wf s u 15 23 (.bin .sub 1 22) rfl rfl) (Graph.row wf s u 16 24 (.una .neg 3) rfl rfl) (Graph.row wf s u 17 25 (.bin .sub 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 8 25) rfl rfl) (Graph.row wf s u 19 27 (.bin .add 2 26) rfl rfl) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core4 (s0 s1 s2 s3 s4 s7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (s0 * x9))
    (ex11 : x11 = (s7 - x10))
    (ex12 : x12 = (-s1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex16 : x16 = (s1 * x9))
    (ex17 : x17 = (s0 - x16))
    (ex18 : x18 = (-s2))
    (ex19 : x19 = (x17 - x18))
    (ex20 : x20 = (x8 * x19))
    (ex21 : x21 = (s1 + x20))
    (ex22 : x22 = (s2 * x9))
    (ex23 : x23 = (s1 - x22))
    (ex24 : x24 = (-s3))
    (ex25 : x25 = (x23 - x24))
    (ex26 : x26 = (x8 * x25))
    (ex27 : x27 = (s2 + x26))
    (ex28 : x28 = (s3 * x9))
    (ex29 : x29 = (s2 - x28))
    (ex30 : x30 = (-s4))
    (ex31 : x31 = (x29 - x30))
    (ex32 : x32 = (x8 * x31))
    (ex33 : x33 = (s3 + x32))
    (ey0 : y0 = (x15 + x21))
    (ey1 : y1 = (x27 + y0))
    (ey2 : y2 = (x33 + y1))
    (ey3 : y3 = (s0 + s1))
    (ey4 : y4 = (s2 + y3))
    (ey5 : y5 = (s3 + y4))
    (ey6 : y6 = (y2 - y5))
    (ey7 : y7 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ey8 : y8 = (s7 - s0))
    (ey9 : y9 = (s4 - s3))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (y7 * y10))
    : y6 = y11 := by
  have h12 : x10 = 2*s0 := by linear_combination ex10 + (s0)*ex9
  have h13 : x11 = -2*s0 + s7 := by linear_combination ex11 - h12
  have h14 : x13 = -2*s0 + s1 + s7 := by linear_combination ex13 + h13 - ex12
  have h15 : x14 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex14 + (x13)*ex8 + (3602879701896397/36028797018963968)*h14
  have h16 : x15 = 14411518807585587/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex15 + h15
  have h17 : x16 = 2*s1 := by linear_combination ex16 + (s1)*ex9
  have h18 : x17 = s0 - 2*s1 := by linear_combination ex17 - h17
  have h19 : x19 = s0 - 2*s1 + s2 := by linear_combination ex19 + h18 - ex18
  have h20 : x20 = 3602879701896397/36028797018963968*s0 - 3602879701896397/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex20 + (x19)*ex8 + (3602879701896397/36028797018963968)*h19
  have h21 : x21 = 3602879701896397/36028797018963968*s0 + 14411518807585587/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex21 + h20
  have h22 : x22 = 2*s2 := by linear_combination ex22 + (s2)*ex9
  have h23 : x23 = s1 - 2*s2 := by linear_combination ex23 - h22
  have h24 : x25 = s1 - 2*s2 + s3 := by linear_combination ex25 + h23 - ex24
  have h25 : x26 = 3602879701896397/36028797018963968*s1 - 3602879701896397/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex26 + (x25)*ex8 + (3602879701896397/36028797018963968)*h24
  have h26 : x27 = 3602879701896397/36028797018963968*s1 + 14411518807585587/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex27 + h25
  have h27 : x28 = 2*s3 := by linear_combination ex28 + (s3)*ex9
  have h28 : x29 = s2 - 2*s3 := by linear_combination ex29 - h27
  have h29 : x31 = s2 - 2*s3 + s4 := by linear_combination ex31 + h28 - ex30
  have h30 : x32 = 3602879701896397/36028797018963968*s2 - 3602879701896397/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex32 + (x31)*ex8 + (3602879701896397/36028797018963968)*h29
  have h31 : x33 = 3602879701896397/36028797018963968*s2 + 14411518807585587/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex33 + h30
  have h32 : y0 = 32425917317067571/36028797018963968*s0 + 32425917317067571/36028797018963968*s1 + 3602879701896397/36028797018963968*s2 + 3602879701896397/36028797018963968*s7 := by linear_combination ey0 + h16 + h21
  have h33 : y1 = 32425917317067571/36028797018963968*s0 + s1 + 32425917317067571/36028797018963968*s2 + 3602879701896397/36028797018963968*s3 + 3602879701896397/36028797018963968*s7 := by linear_combination ey1 + h26 + h32
  have h34 : y2 = 32425917317067571/36028797018963968*s0 + s1 + s2 + 32425917317067571/36028797018963968*s3 + 3602879701896397/36028797018963968*s4 + 3602879701896397/36028797018963968*s7 := by linear_combination ey2 + h31 + h33
  have h35 : y4 = s0 + s1 + s2 := by linear_combination ey4 + ey3
  have h36 : y5 = s0 + s1 + s2 + s3 := by linear_combination ey5 + h35
  have h37 : y10 = -s0 - s3 + s4 + s7 := by linear_combination ey10 + ey8 + ey9
  have h38 : y6 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s3 + 3602879701896397/36028797018963968*s4 + 3602879701896397/36028797018963968*s7 := by linear_combination ey6 + h34 - h36
  have h39 : y11 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s3 + 3602879701896397/36028797018963968*s4 + 3602879701896397/36028797018963968*s7 := by linear_combination ey11 + (y10)*ey7 + (3602879701896397/36028797018963968)*h37
  have h40 : y6 = y11 := by linear_combination h38 - h39
  exact h40

/-- prefix balance through cell 3 -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((n 3) + ((n 2) + ((n 0) + (n 1)))) - ((s 3) + ((s 2) + ((s 0) + (s 1))))) = ((3602879701896397/36028797018963968:ℝ) * (((s 7) - (s 0)) + ((s 4) - (s 3))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 4 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) _ _ _ _ _ _ _ (3602879701896397/36028797018963968:ℝ) _ _ _ _ (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 0 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 7 10) rfl rfl) (Graph.row wf s u 4 12 (.una .neg 1) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 0 16) rfl rfl) (Graph.row wf s u 10 18 (.una .neg 2) rfl rfl) (Graph.row wf s u 11 19 (.bin .sub 17 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 2 9) rfl rfl) (Graph.row wf s u 15 23 (.bin .sub 1 22) rfl rfl) (Graph.row wf s u 16 24 (.una .neg 3) rfl rfl) (Graph.row wf s u 17 25 (.bin .sub 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 8 25) rfl rfl) (Graph.row wf s u 19 27 (.bin .add 2 26) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 3 9) rfl rfl) (Graph.row wf s u 21 29 (.bin .sub 2 28) rfl rfl) (Graph.row wf s u 22 30 (.una .neg 4) rfl rfl) (Graph.row wf s u 23 31 (.bin .sub 29 30) rfl rfl) (Graph.row wf s u 24 32 (.bin .mul 8 31) rfl rfl) (Graph.row wf s u 25 33 (.bin .add 3 32) rfl rfl) rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core5 (s0 s1 s2 s3 s4 s5 s7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (s0 * x9))
    (ex11 : x11 = (s7 - x10))
    (ex12 : x12 = (-s1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex16 : x16 = (s1 * x9))
    (ex17 : x17 = (s0 - x16))
    (ex18 : x18 = (-s2))
    (ex19 : x19 = (x17 - x18))
    (ex20 : x20 = (x8 * x19))
    (ex21 : x21 = (s1 + x20))
    (ex22 : x22 = (s2 * x9))
    (ex23 : x23 = (s1 - x22))
    (ex24 : x24 = (-s3))
    (ex25 : x25 = (x23 - x24))
    (ex26 : x26 = (x8 * x25))
    (ex27 : x27 = (s2 + x26))
    (ex28 : x28 = (s3 * x9))
    (ex29 : x29 = (s2 - x28))
    (ex30 : x30 = (-s4))
    (ex31 : x31 = (x29 - x30))
    (ex32 : x32 = (x8 * x31))
    (ex33 : x33 = (s3 + x32))
    (ex34 : x34 = (s4 * x9))
    (ex35 : x35 = (s3 - x34))
    (ex36 : x36 = (-s5))
    (ex37 : x37 = (x35 - x36))
    (ex38 : x38 = (x8 * x37))
    (ex39 : x39 = (s4 + x38))
    (ey0 : y0 = (x15 + x21))
    (ey1 : y1 = (x27 + y0))
    (ey2 : y2 = (x33 + y1))
    (ey3 : y3 = (x39 + y2))
    (ey4 : y4 = (s0 + s1))
    (ey5 : y5 = (s2 + y4))
    (ey6 : y6 = (s3 + y5))
    (ey7 : y7 = (s4 + y6))
    (ey8 : y8 = (y3 - y7))
    (ey9 : y9 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ey10 : y10 = (s7 - s0))
    (ey11 : y11 = (s5 - s4))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y9 * y12))
    : y8 = y13 := by
  have h14 : x10 = 2*s0 := by linear_combination ex10 + (s0)*ex9
  have h15 : x11 = -2*s0 + s7 := by linear_combination ex11 - h14
  have h16 : x13 = -2*s0 + s1 + s7 := by linear_combination ex13 + h15 - ex12
  have h17 : x14 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex14 + (x13)*ex8 + (3602879701896397/36028797018963968)*h16
  have h18 : x15 = 14411518807585587/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex15 + h17
  have h19 : x16 = 2*s1 := by linear_combination ex16 + (s1)*ex9
  have h20 : x17 = s0 - 2*s1 := by linear_combination ex17 - h19
  have h21 : x19 = s0 - 2*s1 + s2 := by linear_combination ex19 + h20 - ex18
  have h22 : x20 = 3602879701896397/36028797018963968*s0 - 3602879701896397/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex20 + (x19)*ex8 + (3602879701896397/36028797018963968)*h21
  have h23 : x21 = 3602879701896397/36028797018963968*s0 + 14411518807585587/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex21 + h22
  have h24 : x22 = 2*s2 := by linear_combination ex22 + (s2)*ex9
  have h25 : x23 = s1 - 2*s2 := by linear_combination ex23 - h24
  have h26 : x25 = s1 - 2*s2 + s3 := by linear_combination ex25 + h25 - ex24
  have h27 : x26 = 3602879701896397/36028797018963968*s1 - 3602879701896397/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex26 + (x25)*ex8 + (3602879701896397/36028797018963968)*h26
  have h28 : x27 = 3602879701896397/36028797018963968*s1 + 14411518807585587/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex27 + h27
  have h29 : x28 = 2*s3 := by linear_combination ex28 + (s3)*ex9
  have h30 : x29 = s2 - 2*s3 := by linear_combination ex29 - h29
  have h31 : x31 = s2 - 2*s3 + s4 := by linear_combination ex31 + h30 - ex30
  have h32 : x32 = 3602879701896397/36028797018963968*s2 - 3602879701896397/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex32 + (x31)*ex8 + (3602879701896397/36028797018963968)*h31
  have h33 : x33 = 3602879701896397/36028797018963968*s2 + 14411518807585587/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex33 + h32
  have h34 : x34 = 2*s4 := by linear_combination ex34 + (s4)*ex9
  have h35 : x35 = s3 - 2*s4 := by linear_combination ex35 - h34
  have h36 : x37 = s3 - 2*s4 + s5 := by linear_combination ex37 + h35 - ex36
  have h37 : x38 = 3602879701896397/36028797018963968*s3 - 3602879701896397/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex38 + (x37)*ex8 + (3602879701896397/36028797018963968)*h36
  have h38 : x39 = 3602879701896397/36028797018963968*s3 + 14411518807585587/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex39 + h37
  have h39 : y0 = 32425917317067571/36028797018963968*s0 + 32425917317067571/36028797018963968*s1 + 3602879701896397/36028797018963968*s2 + 3602879701896397/36028797018963968*s7 := by linear_combination ey0 + h18 + h23
  have h40 : y1 = 32425917317067571/36028797018963968*s0 + s1 + 32425917317067571/36028797018963968*s2 + 3602879701896397/36028797018963968*s3 + 3602879701896397/36028797018963968*s7 := by linear_combination ey1 + h28 + h39
  have h41 : y2 = 32425917317067571/36028797018963968*s0 + s1 + s2 + 32425917317067571/36028797018963968*s3 + 3602879701896397/36028797018963968*s4 + 3602879701896397/36028797018963968*s7 := by linear_combination ey2 + h33 + h40
  have h42 : y3 = 32425917317067571/36028797018963968*s0 + s1 + s2 + s3 + 32425917317067571/36028797018963968*s4 + 3602879701896397/36028797018963968*s5 + 3602879701896397/36028797018963968*s7 := by linear_combination ey3 + h38 + h41
  have h43 : y5 = s0 + s1 + s2 := by linear_combination ey5 + ey4
  have h44 : y6 = s0 + s1 + s2 + s3 := by linear_combination ey6 + h43
  have h45 : y7 = s0 + s1 + s2 + s3 + s4 := by linear_combination ey7 + h44
  have h46 : y12 = -s0 - s4 + s5 + s7 := by linear_combination ey12 + ey10 + ey11
  have h47 : y8 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s4 + 3602879701896397/36028797018963968*s5 + 3602879701896397/36028797018963968*s7 := by linear_combination ey8 + h42 - h45
  have h48 : y13 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s4 + 3602879701896397/36028797018963968*s5 + 3602879701896397/36028797018963968*s7 := by linear_combination ey13 + (y12)*ey9 + (3602879701896397/36028797018963968)*h46
  have h49 : y8 = y13 := by linear_combination h47 - h48
  exact h49

/-- prefix balance through cell 4 -/
def Fact5 (s u n : Nat → ℝ) : Prop := (((n 4) + ((n 3) + ((n 2) + ((n 0) + (n 1))))) - ((s 4) + ((s 3) + ((s 2) + ((s 0) + (s 1)))))) = ((3602879701896397/36028797018963968:ℝ) * (((s 7) - (s 0)) + ((s 5) - (s 4))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 5 rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) _ _ _ _ _ _ _ _ _ (3602879701896397/36028797018963968:ℝ) _ _ _ _ (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 0 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 7 10) rfl rfl) (Graph.row wf s u 4 12 (.una .neg 1) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 0 16) rfl rfl) (Graph.row wf s u 10 18 (.una .neg 2) rfl rfl) (Graph.row wf s u 11 19 (.bin .sub 17 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 2 9) rfl rfl) (Graph.row wf s u 15 23 (.bin .sub 1 22) rfl rfl) (Graph.row wf s u 16 24 (.una .neg 3) rfl rfl) (Graph.row wf s u 17 25 (.bin .sub 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 8 25) rfl rfl) (Graph.row wf s u 19 27 (.bin .add 2 26) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 3 9) rfl rfl) (Graph.row wf s u 21 29 (.bin .sub 2 28) rfl rfl) (Graph.row wf s u 22 30 (.una .neg 4) rfl rfl) (Graph.row wf s u 23 31 (.bin .sub 29 30) rfl rfl) (Graph.row wf s u 24 32 (.bin .mul 8 31) rfl rfl) (Graph.row wf s u 25 33 (.bin .add 3 32) rfl rfl) (Graph.row wf s u 26 34 (.bin .mul 4 9) rfl rfl) (Graph.row wf s u 27 35 (.bin .sub 3 34) rfl rfl) (Graph.row wf s u 28 36 (.una .neg 5) rfl rfl) (Graph.row wf s u 29 37 (.bin .sub 35 36) rfl rfl) (Graph.row wf s u 30 38 (.bin .mul 8 37) rfl rfl) (Graph.row wf s u 31 39 (.bin .add 4 38) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core6 (s0 s1 s2 s3 s4 s5 s6 s7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (s0 * x9))
    (ex11 : x11 = (s7 - x10))
    (ex12 : x12 = (-s1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex16 : x16 = (s1 * x9))
    (ex17 : x17 = (s0 - x16))
    (ex18 : x18 = (-s2))
    (ex19 : x19 = (x17 - x18))
    (ex20 : x20 = (x8 * x19))
    (ex21 : x21 = (s1 + x20))
    (ex22 : x22 = (s2 * x9))
    (ex23 : x23 = (s1 - x22))
    (ex24 : x24 = (-s3))
    (ex25 : x25 = (x23 - x24))
    (ex26 : x26 = (x8 * x25))
    (ex27 : x27 = (s2 + x26))
    (ex28 : x28 = (s3 * x9))
    (ex29 : x29 = (s2 - x28))
    (ex30 : x30 = (-s4))
    (ex31 : x31 = (x29 - x30))
    (ex32 : x32 = (x8 * x31))
    (ex33 : x33 = (s3 + x32))
    (ex34 : x34 = (s4 * x9))
    (ex35 : x35 = (s3 - x34))
    (ex36 : x36 = (-s5))
    (ex37 : x37 = (x35 - x36))
    (ex38 : x38 = (x8 * x37))
    (ex39 : x39 = (s4 + x38))
    (ex40 : x40 = (s5 * x9))
    (ex41 : x41 = (s4 - x40))
    (ex42 : x42 = (-s6))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x8 * x43))
    (ex45 : x45 = (s5 + x44))
    (ey0 : y0 = (x15 + x21))
    (ey1 : y1 = (x27 + y0))
    (ey2 : y2 = (x33 + y1))
    (ey3 : y3 = (x39 + y2))
    (ey4 : y4 = (x45 + y3))
    (ey5 : y5 = (s0 + s1))
    (ey6 : y6 = (s2 + y5))
    (ey7 : y7 = (s3 + y6))
    (ey8 : y8 = (s4 + y7))
    (ey9 : y9 = (s5 + y8))
    (ey10 : y10 = (y4 - y9))
    (ey11 : y11 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ey12 : y12 = (s7 - s0))
    (ey13 : y13 = (s6 - s5))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y11 * y14))
    : y10 = y15 := by
  have h16 : x10 = 2*s0 := by linear_combination ex10 + (s0)*ex9
  have h17 : x11 = -2*s0 + s7 := by linear_combination ex11 - h16
  have h18 : x13 = -2*s0 + s1 + s7 := by linear_combination ex13 + h17 - ex12
  have h19 : x14 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex14 + (x13)*ex8 + (3602879701896397/36028797018963968)*h18
  have h20 : x15 = 14411518807585587/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex15 + h19
  have h21 : x16 = 2*s1 := by linear_combination ex16 + (s1)*ex9
  have h22 : x17 = s0 - 2*s1 := by linear_combination ex17 - h21
  have h23 : x19 = s0 - 2*s1 + s2 := by linear_combination ex19 + h22 - ex18
  have h24 : x20 = 3602879701896397/36028797018963968*s0 - 3602879701896397/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex20 + (x19)*ex8 + (3602879701896397/36028797018963968)*h23
  have h25 : x21 = 3602879701896397/36028797018963968*s0 + 14411518807585587/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex21 + h24
  have h26 : x22 = 2*s2 := by linear_combination ex22 + (s2)*ex9
  have h27 : x23 = s1 - 2*s2 := by linear_combination ex23 - h26
  have h28 : x25 = s1 - 2*s2 + s3 := by linear_combination ex25 + h27 - ex24
  have h29 : x26 = 3602879701896397/36028797018963968*s1 - 3602879701896397/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex26 + (x25)*ex8 + (3602879701896397/36028797018963968)*h28
  have h30 : x27 = 3602879701896397/36028797018963968*s1 + 14411518807585587/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex27 + h29
  have h31 : x28 = 2*s3 := by linear_combination ex28 + (s3)*ex9
  have h32 : x29 = s2 - 2*s3 := by linear_combination ex29 - h31
  have h33 : x31 = s2 - 2*s3 + s4 := by linear_combination ex31 + h32 - ex30
  have h34 : x32 = 3602879701896397/36028797018963968*s2 - 3602879701896397/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex32 + (x31)*ex8 + (3602879701896397/36028797018963968)*h33
  have h35 : x33 = 3602879701896397/36028797018963968*s2 + 14411518807585587/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex33 + h34
  have h36 : x34 = 2*s4 := by linear_combination ex34 + (s4)*ex9
  have h37 : x35 = s3 - 2*s4 := by linear_combination ex35 - h36
  have h38 : x37 = s3 - 2*s4 + s5 := by linear_combination ex37 + h37 - ex36
  have h39 : x38 = 3602879701896397/36028797018963968*s3 - 3602879701896397/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex38 + (x37)*ex8 + (3602879701896397/36028797018963968)*h38
  have h40 : x39 = 3602879701896397/36028797018963968*s3 + 14411518807585587/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex39 + h39
  have h41 : x40 = 2*s5 := by linear_combination ex40 + (s5)*ex9
  have h42 : x41 = s4 - 2*s5 := by linear_combination ex41 - h41
  have h43 : x43 = s4 - 2*s5 + s6 := by linear_combination ex43 + h42 - ex42
  have h44 : x44 = 3602879701896397/36028797018963968*s4 - 3602879701896397/18014398509481984*s5 + 3602879701896397/36028797018963968*s6 := by linear_combination ex44 + (x43)*ex8 + (3602879701896397/36028797018963968)*h43
  have h45 : x45 = 3602879701896397/36028797018963968*s4 + 14411518807585587/18014398509481984*s5 + 3602879701896397/36028797018963968*s6 := by linear_combination ex45 + h44
  have h46 : y0 = 32425917317067571/36028797018963968*s0 + 32425917317067571/36028797018963968*s1 + 3602879701896397/36028797018963968*s2 + 3602879701896397/36028797018963968*s7 := by linear_combination ey0 + h20 + h25
  have h47 : y1 = 32425917317067571/36028797018963968*s0 + s1 + 32425917317067571/36028797018963968*s2 + 3602879701896397/36028797018963968*s3 + 3602879701896397/36028797018963968*s7 := by linear_combination ey1 + h30 + h46
  have h48 : y2 = 32425917317067571/36028797018963968*s0 + s1 + s2 + 32425917317067571/36028797018963968*s3 + 3602879701896397/36028797018963968*s4 + 3602879701896397/36028797018963968*s7 := by linear_combination ey2 + h35 + h47
  have h49 : y3 = 32425917317067571/36028797018963968*s0 + s1 + s2 + s3 + 32425917317067571/36028797018963968*s4 + 3602879701896397/36028797018963968*s5 + 3602879701896397/36028797018963968*s7 := by linear_combination ey3 + h40 + h48
  have h50 : y4 = 32425917317067571/36028797018963968*s0 + s1 + s2 + s3 + s4 + 32425917317067571/36028797018963968*s5 + 3602879701896397/36028797018963968*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ey4 + h45 + h49
  have h51 : y6 = s0 + s1 + s2 := by linear_combination ey6 + ey5
  have h52 : y7 = s0 + s1 + s2 + s3 := by linear_combination ey7 + h51
  have h53 : y8 = s0 + s1 + s2 + s3 + s4 := by linear_combination ey8 + h52
  have h54 : y9 = s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ey9 + h53
  have h55 : y14 = -s0 - s5 + s6 + s7 := by linear_combination ey14 + ey12 + ey13
  have h56 : y10 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s5 + 3602879701896397/36028797018963968*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ey10 + h50 - h54
  have h57 : y15 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s5 + 3602879701896397/36028797018963968*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ey15 + (y14)*ey11 + (3602879701896397/36028797018963968)*h55
  have h58 : y10 = y15 := by linear_combination h56 - h57
  exact h58

/-- prefix balance through cell 5 -/
def Fact6 (s u n : Nat → ℝ) : Prop := (((n 5) + ((n 4) + ((n 3) + ((n 2) + ((n 0) + (n 1)))))) - ((s 5) + ((s 4) + ((s 3) + ((s 2) + ((s 0) + (s 1))))))) = ((3602879701896397/36028797018963968:ℝ) * (((s 7) - (s 0)) + ((s 6) - (s 5))))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 6 rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) _ _ _ _ _ _ _ _ _ _ _ (3602879701896397/36028797018963968:ℝ) _ _ _ _ (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 0 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 7 10) rfl rfl) (Graph.row wf s u 4 12 (.una .neg 1) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 0 16) rfl rfl) (Graph.row wf s u 10 18 (.una .neg 2) rfl rfl) (Graph.row wf s u 11 19 (.bin .sub 17 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 2 9) rfl rfl) (Graph.row wf s u 15 23 (.bin .sub 1 22) rfl rfl) (Graph.row wf s u 16 24 (.una .neg 3) rfl rfl) (Graph.row wf s u 17 25 (.bin .sub 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 8 25) rfl rfl) (Graph.row wf s u 19 27 (.bin .add 2 26) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 3 9) rfl rfl) (Graph.row wf s u 21 29 (.bin .sub 2 28) rfl rfl) (Graph.row wf s u 22 30 (.una .neg 4) rfl rfl) (Graph.row wf s u 23 31 (.bin .sub 29 30) rfl rfl) (Graph.row wf s u 24 32 (.bin .mul 8 31) rfl rfl) (Graph.row wf s u 25 33 (.bin .add 3 32) rfl rfl) (Graph.row wf s u 26 34 (.bin .mul 4 9) rfl rfl) (Graph.row wf s u 27 35 (.bin .sub 3 34) rfl rfl) (Graph.row wf s u 28 36 (.una .neg 5) rfl rfl) (Graph.row wf s u 29 37 (.bin .sub 35 36) rfl rfl) (Graph.row wf s u 30 38 (.bin .mul 8 37) rfl rfl) (Graph.row wf s u 31 39 (.bin .add 4 38) rfl rfl) (Graph.row wf s u 32 40 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 33 41 (.bin .sub 4 40) rfl rfl) (Graph.row wf s u 34 42 (.una .neg 6) rfl rfl) (Graph.row wf s u 35 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 36 44 (.bin .mul 8 43) rfl rfl) (Graph.row wf s u 37 45 (.bin .add 5 44) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core7 (s0 s1 s2 s3 s4 s5 s6 s7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (s0 * x9))
    (ex11 : x11 = (s7 - x10))
    (ex12 : x12 = (-s1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex16 : x16 = (s1 * x9))
    (ex17 : x17 = (s0 - x16))
    (ex18 : x18 = (-s2))
    (ex19 : x19 = (x17 - x18))
    (ex20 : x20 = (x8 * x19))
    (ex21 : x21 = (s1 + x20))
    (ex22 : x22 = (s2 * x9))
    (ex23 : x23 = (s1 - x22))
    (ex24 : x24 = (-s3))
    (ex25 : x25 = (x23 - x24))
    (ex26 : x26 = (x8 * x25))
    (ex27 : x27 = (s2 + x26))
    (ex28 : x28 = (s3 * x9))
    (ex29 : x29 = (s2 - x28))
    (ex30 : x30 = (-s4))
    (ex31 : x31 = (x29 - x30))
    (ex32 : x32 = (x8 * x31))
    (ex33 : x33 = (s3 + x32))
    (ex34 : x34 = (s4 * x9))
    (ex35 : x35 = (s3 - x34))
    (ex36 : x36 = (-s5))
    (ex37 : x37 = (x35 - x36))
    (ex38 : x38 = (x8 * x37))
    (ex39 : x39 = (s4 + x38))
    (ex40 : x40 = (s5 * x9))
    (ex41 : x41 = (s4 - x40))
    (ex42 : x42 = (-s6))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x8 * x43))
    (ex45 : x45 = (s5 + x44))
    (ex46 : x46 = (s6 * x9))
    (ex47 : x47 = (s5 - x46))
    (ex48 : x48 = (-s7))
    (ex49 : x49 = (x47 - x48))
    (ex50 : x50 = (x8 * x49))
    (ex51 : x51 = (s6 + x50))
    (ey0 : y0 = (x15 + x21))
    (ey1 : y1 = (x27 + y0))
    (ey2 : y2 = (x33 + y1))
    (ey3 : y3 = (x39 + y2))
    (ey4 : y4 = (x45 + y3))
    (ey5 : y5 = (x51 + y4))
    (ey6 : y6 = (s0 + s1))
    (ey7 : y7 = (s2 + y6))
    (ey8 : y8 = (s3 + y7))
    (ey9 : y9 = (s4 + y8))
    (ey10 : y10 = (s5 + y9))
    (ey11 : y11 = (s6 + y10))
    (ey12 : y12 = (y5 - y11))
    (ey13 : y13 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ey14 : y14 = (s7 - s0))
    (ey15 : y15 = (s7 - s6))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (y13 * y16))
    : y12 = y17 := by
  have h16 : x10 = 2*s0 := by linear_combination ex10 + (s0)*ex9
  have h17 : x11 = -2*s0 + s7 := by linear_combination ex11 - h16
  have h18 : x13 = -2*s0 + s1 + s7 := by linear_combination ex13 + h17 - ex12
  have h19 : x14 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex14 + (x13)*ex8 + (3602879701896397/36028797018963968)*h18
  have h20 : x15 = 14411518807585587/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex15 + h19
  have h21 : x16 = 2*s1 := by linear_combination ex16 + (s1)*ex9
  have h22 : x17 = s0 - 2*s1 := by linear_combination ex17 - h21
  have h23 : x19 = s0 - 2*s1 + s2 := by linear_combination ex19 + h22 - ex18
  have h24 : x20 = 3602879701896397/36028797018963968*s0 - 3602879701896397/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex20 + (x19)*ex8 + (3602879701896397/36028797018963968)*h23
  have h25 : x21 = 3602879701896397/36028797018963968*s0 + 14411518807585587/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex21 + h24
  have h26 : x22 = 2*s2 := by linear_combination ex22 + (s2)*ex9
  have h27 : x23 = s1 - 2*s2 := by linear_combination ex23 - h26
  have h28 : x25 = s1 - 2*s2 + s3 := by linear_combination ex25 + h27 - ex24
  have h29 : x26 = 3602879701896397/36028797018963968*s1 - 3602879701896397/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex26 + (x25)*ex8 + (3602879701896397/36028797018963968)*h28
  have h30 : x27 = 3602879701896397/36028797018963968*s1 + 14411518807585587/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex27 + h29
  have h31 : x28 = 2*s3 := by linear_combination ex28 + (s3)*ex9
  have h32 : x29 = s2 - 2*s3 := by linear_combination ex29 - h31
  have h33 : x31 = s2 - 2*s3 + s4 := by linear_combination ex31 + h32 - ex30
  have h34 : x32 = 3602879701896397/36028797018963968*s2 - 3602879701896397/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex32 + (x31)*ex8 + (3602879701896397/36028797018963968)*h33
  have h35 : x33 = 3602879701896397/36028797018963968*s2 + 14411518807585587/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex33 + h34
  have h36 : x34 = 2*s4 := by linear_combination ex34 + (s4)*ex9
  have h37 : x35 = s3 - 2*s4 := by linear_combination ex35 - h36
  have h38 : x37 = s3 - 2*s4 + s5 := by linear_combination ex37 + h37 - ex36
  have h39 : x38 = 3602879701896397/36028797018963968*s3 - 3602879701896397/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex38 + (x37)*ex8 + (3602879701896397/36028797018963968)*h38
  have h40 : x39 = 3602879701896397/36028797018963968*s3 + 14411518807585587/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex39 + h39
  have h41 : x40 = 2*s5 := by linear_combination ex40 + (s5)*ex9
  have h42 : x41 = s4 - 2*s5 := by linear_combination ex41 - h41
  have h43 : x43 = s4 - 2*s5 + s6 := by linear_combination ex43 + h42 - ex42
  have h44 : x44 = 3602879701896397/36028797018963968*s4 - 3602879701896397/18014398509481984*s5 + 3602879701896397/36028797018963968*s6 := by linear_combination ex44 + (x43)*ex8 + (3602879701896397/36028797018963968)*h43
  have h45 : x45 = 3602879701896397/36028797018963968*s4 + 14411518807585587/18014398509481984*s5 + 3602879701896397/36028797018963968*s6 := by linear_combination ex45 + h44
  have h46 : x46 = 2*s6 := by linear_combination ex46 + (s6)*ex9
  have h47 : x47 = s5 - 2*s6 := by linear_combination ex47 - h46
  have h48 : x49 = s5 - 2*s6 + s7 := by linear_combination ex49 + h47 - ex48
  have h49 : x50 = 3602879701896397/36028797018963968*s5 - 3602879701896397/18014398509481984*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ex50 + (x49)*ex8 + (3602879701896397/36028797018963968)*h48
  have h50 : x51 = 3602879701896397/36028797018963968*s5 + 14411518807585587/18014398509481984*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ex51 + h49
  have h51 : y0 = 32425917317067571/36028797018963968*s0 + 32425917317067571/36028797018963968*s1 + 3602879701896397/36028797018963968*s2 + 3602879701896397/36028797018963968*s7 := by linear_combination ey0 + h20 + h25
  have h52 : y1 = 32425917317067571/36028797018963968*s0 + s1 + 32425917317067571/36028797018963968*s2 + 3602879701896397/36028797018963968*s3 + 3602879701896397/36028797018963968*s7 := by linear_combination ey1 + h30 + h51
  have h53 : y2 = 32425917317067571/36028797018963968*s0 + s1 + s2 + 32425917317067571/36028797018963968*s3 + 3602879701896397/36028797018963968*s4 + 3602879701896397/36028797018963968*s7 := by linear_combination ey2 + h35 + h52
  have h54 : y3 = 32425917317067571/36028797018963968*s0 + s1 + s2 + s3 + 32425917317067571/36028797018963968*s4 + 3602879701896397/36028797018963968*s5 + 3602879701896397/36028797018963968*s7 := by linear_combination ey3 + h40 + h53
  have h55 : y4 = 32425917317067571/36028797018963968*s0 + s1 + s2 + s3 + s4 + 32425917317067571/36028797018963968*s5 + 3602879701896397/36028797018963968*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ey4 + h45 + h54
  have h56 : y5 = 32425917317067571/36028797018963968*s0 + s1 + s2 + s3 + s4 + s5 + 32425917317067571/36028797018963968*s6 + 3602879701896397/18014398509481984*s7 := by linear_combination ey5 + h50 + h55
  have h57 : y7 = s0 + s1 + s2 := by linear_combination ey7 + ey6
  have h58 : y8 = s0 + s1 + s2 + s3 := by linear_combination ey8 + h57
  have h59 : y9 = s0 + s1 + s2 + s3 + s4 := by linear_combination ey9 + h58
  have h60 : y10 = s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ey10 + h59
  have h61 : y11 = s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ey11 + h60
  have h62 : y16 = -s0 - s6 + 2*s7 := by linear_combination ey16 + ey14 + ey15
  have h63 : y12 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s6 + 3602879701896397/18014398509481984*s7 := by linear_combination ey12 + h56 - h61
  have h64 : y17 = -3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s6 + 3602879701896397/18014398509481984*s7 := by linear_combination ey17 + (y16)*ey13 + (3602879701896397/36028797018963968)*h62
  have h65 : y12 = y17 := by linear_combination h63 - h64
  exact h65

/-- prefix balance through cell 6 -/
def Fact7 (s u n : Nat → ℝ) : Prop := (((n 6) + ((n 5) + ((n 4) + ((n 3) + ((n 2) + ((n 0) + (n 1))))))) - ((s 6) + ((s 5) + ((s 4) + ((s 3) + ((s 2) + ((s 0) + (s 1)))))))) = ((3602879701896397/36028797018963968:ℝ) * (((s 7) - (s 0)) + ((s 7) - (s 6))))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 7 rfl)]
  exact core7 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) _ _ _ _ _ _ _ _ _ _ _ _ _ (3602879701896397/36028797018963968:ℝ) _ _ _ _ (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 0 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 7 10) rfl rfl) (Graph.row wf s u 4 12 (.una .neg 1) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 0 16) rfl rfl) (Graph.row wf s u 10 18 (.una .neg 2) rfl rfl) (Graph.row wf s u 11 19 (.bin .sub 17 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 2 9) rfl rfl) (Graph.row wf s u 15 23 (.bin .sub 1 22) rfl rfl) (Graph.row wf s u 16 24 (.una .neg 3) rfl rfl) (Graph.row wf s u 17 25 (.bin .sub 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 8 25) rfl rfl) (Graph.row wf s u 19 27 (.bin .add 2 26) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 3 9) rfl rfl) (Graph.row wf s u 21 29 (.bin .sub 2 28) rfl rfl) (Graph.row wf s u 22 30 (.una .neg 4) rfl rfl) (Graph.row wf s u 23 31 (.bin .sub 29 30) rfl rfl) (Graph.row wf s u 24 32 (.bin .mul 8 31) rfl rfl) (Graph.row wf s u 25 33 (.bin .add 3 32) rfl rfl) (Graph.row wf s u 26 34 (.bin .mul 4 9) rfl rfl) (Graph.row wf s u 27 35 (.bin .sub 3 34) rfl rfl) (Graph.row wf s u 28 36 (.una .neg 5) rfl rfl) (Graph.row wf s u 29 37 (.bin .sub 35 36) rfl rfl) (Graph.row wf s u 30 38 (.bin .mul 8 37) rfl rfl) (Graph.row wf s u 31 39 (.bin .add 4 38) rfl rfl) (Graph.row wf s u 32 40 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 33 41 (.bin .sub 4 40) rfl rfl) (Graph.row wf s u 34 42 (.una .neg 6) rfl rfl) (Graph.row wf s u 35 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 36 44 (.bin .mul 8 43) rfl rfl) (Graph.row wf s u 37 45 (.bin .add 5 44) rfl rfl) (Graph.row wf s u 38 46 (.bin .mul 6 9) rfl rfl) (Graph.row wf s u 39 47 (.bin .sub 5 46) rfl rfl) (Graph.row wf s u 40 48 (.una .neg 7) rfl rfl) (Graph.row wf s u 41 49 (.bin .sub 47 48) rfl rfl) (Graph.row wf s u 42 50 (.bin .mul 8 49) rfl rfl) (Graph.row wf s u 43 51 (.bin .add 6 50) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core8 (s0 s1 s7 x8 x9 x10 x11 x12 x13 x14 x15 x58 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (s0 * x9))
    (ex11 : x11 = (s7 - x10))
    (ex12 : x12 = (-s1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex58 : x58 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x58 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x58 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g14 : x58 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x15 := by
  have h0 : (0:ℝ) ≤ 1 + s0 := by linear_combination g0 - ex58
  have h2 : (0:ℝ) ≤ 1 + s1 := by linear_combination g2 - ex58
  have h4 : (0:ℝ) ≤ 1 + s7 := by linear_combination g14 - ex58
  have h6 : x10 = 2*s0 := by linear_combination ex10 + (s0)*ex9
  have h7 : x11 = -2*s0 + s7 := by linear_combination ex11 - h6
  have h8 : x13 = -2*s0 + s1 + s7 := by linear_combination ex13 + h7 - ex12
  have h9 : x14 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex14 + (x13)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x15 = 14411518807585587/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex15 + h9
  have h11 : (0:ℝ) ≤ 1 + 14411518807585587/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination 14411518807585587/18014398509481984*h0 + 3602879701896397/36028797018963968*h2 + 3602879701896397/36028797018963968*h4
  have h12 : y0 ≤ x15 := by linear_combination h11 + ey0 - h10
  exact h12

/-- cell 0 lower bound -/
def Fact8 (s u n : Nat → ℝ) : Prop := (-1:ℝ) ≤ (n 0)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  exact core8 (g.valR s u 0) (g.valR s u 1) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 58) (-1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 0 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 7 10) rfl rfl) (Graph.row wf s u 4 12 (.una .neg 1) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 50 58 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 58⟩ rfl) (h.get 2 ⟨.ge, 1, 58⟩ rfl) (h.get 14 ⟨.ge, 7, 58⟩ rfl) (by norm_num)

theorem core9 (s0 s1 s7 x8 x9 x10 x11 x12 x13 x14 x15 x59 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (s0 * x9))
    (ex11 : x11 = (s7 - x10))
    (ex12 : x12 = (-s1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex59 : x59 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g1 : s0 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g3 : s1 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g15 : s7 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x15 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex59
  have h3 : (0:ℝ) ≤ 1 - s1 := by linear_combination g3 + ex59
  have h5 : (0:ℝ) ≤ 1 - s7 := by linear_combination g15 + ex59
  have h6 : x10 = 2*s0 := by linear_combination ex10 + (s0)*ex9
  have h7 : x11 = -2*s0 + s7 := by linear_combination ex11 - h6
  have h8 : x13 = -2*s0 + s1 + s7 := by linear_combination ex13 + h7 - ex12
  have h9 : x14 = -3602879701896397/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex14 + (x13)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x15 = 14411518807585587/18014398509481984*s0 + 3602879701896397/36028797018963968*s1 + 3602879701896397/36028797018963968*s7 := by linear_combination ex15 + h9
  have h11 : (0:ℝ) ≤ 1 - 14411518807585587/18014398509481984*s0 - 3602879701896397/36028797018963968*s1 - 3602879701896397/36028797018963968*s7 := by linear_combination 14411518807585587/18014398509481984*h1 + 3602879701896397/36028797018963968*h3 + 3602879701896397/36028797018963968*h5
  have h12 : x15 ≤ y0 := by linear_combination h11 + h10 - ey0
  exact h12

/-- cell 0 upper bound -/
def Fact9 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (1:ℝ)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  exact core9 (g.valR s u 0) (g.valR s u 1) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 59) (1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 0 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 7 10) rfl rfl) (Graph.row wf s u 4 12 (.una .neg 1) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 51 59 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 1 ⟨.le, 0, 59⟩ rfl) (h.get 3 ⟨.le, 1, 59⟩ rfl) (h.get 15 ⟨.le, 7, 59⟩ rfl) (by norm_num)

theorem core10 (s0 s1 s2 x8 x9 x16 x17 x18 x19 x20 x21 x58 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = (s1 * x9))
    (ex17 : x17 = (s0 - x16))
    (ex18 : x18 = (-s2))
    (ex19 : x19 = (x17 - x18))
    (ex20 : x20 = (x8 * x19))
    (ex21 : x21 = (s1 + x20))
    (ex58 : x58 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x58 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x58 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x58 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x21 := by
  have h0 : (0:ℝ) ≤ 1 + s0 := by linear_combination g0 - ex58
  have h2 : (0:ℝ) ≤ 1 + s1 := by linear_combination g2 - ex58
  have h4 : (0:ℝ) ≤ 1 + s2 := by linear_combination g4 - ex58
  have h6 : x16 = 2*s1 := by linear_combination ex16 + (s1)*ex9
  have h7 : x17 = s0 - 2*s1 := by linear_combination ex17 - h6
  have h8 : x19 = s0 - 2*s1 + s2 := by linear_combination ex19 + h7 - ex18
  have h9 : x20 = 3602879701896397/36028797018963968*s0 - 3602879701896397/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex20 + (x19)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x21 = 3602879701896397/36028797018963968*s0 + 14411518807585587/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex21 + h9
  have h11 : (0:ℝ) ≤ 1 + 3602879701896397/36028797018963968*s0 + 14411518807585587/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination 3602879701896397/36028797018963968*h0 + 14411518807585587/18014398509481984*h2 + 3602879701896397/36028797018963968*h4
  have h12 : y0 ≤ x21 := by linear_combination h11 + ey0 - h10
  exact h12

/-- cell 1 lower bound -/
def Fact10 (s u n : Nat → ℝ) : Prop := (-1:ℝ) ≤ (n 1)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  exact core10 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 8) (g.valR s u 9) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 58) (-1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 0 16) rfl rfl) (Graph.row wf s u 10 18 (.una .neg 2) rfl rfl) (Graph.row wf s u 11 19 (.bin .sub 17 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 50 58 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 58⟩ rfl) (h.get 2 ⟨.ge, 1, 58⟩ rfl) (h.get 4 ⟨.ge, 2, 58⟩ rfl) (by norm_num)

theorem core11 (s0 s1 s2 x8 x9 x16 x17 x18 x19 x20 x21 x59 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = (s1 * x9))
    (ex17 : x17 = (s0 - x16))
    (ex18 : x18 = (-s2))
    (ex19 : x19 = (x17 - x18))
    (ex20 : x20 = (x8 * x19))
    (ex21 : x21 = (s1 + x20))
    (ex59 : x59 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g1 : s0 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g3 : s1 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x21 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex59
  have h3 : (0:ℝ) ≤ 1 - s1 := by linear_combination g3 + ex59
  have h5 : (0:ℝ) ≤ 1 - s2 := by linear_combination g5 + ex59
  have h6 : x16 = 2*s1 := by linear_combination ex16 + (s1)*ex9
  have h7 : x17 = s0 - 2*s1 := by linear_combination ex17 - h6
  have h8 : x19 = s0 - 2*s1 + s2 := by linear_combination ex19 + h7 - ex18
  have h9 : x20 = 3602879701896397/36028797018963968*s0 - 3602879701896397/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex20 + (x19)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x21 = 3602879701896397/36028797018963968*s0 + 14411518807585587/18014398509481984*s1 + 3602879701896397/36028797018963968*s2 := by linear_combination ex21 + h9
  have h11 : (0:ℝ) ≤ 1 - 3602879701896397/36028797018963968*s0 - 14411518807585587/18014398509481984*s1 - 3602879701896397/36028797018963968*s2 := by linear_combination 3602879701896397/36028797018963968*h1 + 14411518807585587/18014398509481984*h3 + 3602879701896397/36028797018963968*h5
  have h12 : x21 ≤ y0 := by linear_combination h11 + h10 - ey0
  exact h12

/-- cell 1 upper bound -/
def Fact11 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (1:ℝ)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  exact core11 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 8) (g.valR s u 9) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 59) (1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 0 16) rfl rfl) (Graph.row wf s u 10 18 (.una .neg 2) rfl rfl) (Graph.row wf s u 11 19 (.bin .sub 17 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 51 59 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 1 ⟨.le, 0, 59⟩ rfl) (h.get 3 ⟨.le, 1, 59⟩ rfl) (h.get 5 ⟨.le, 2, 59⟩ rfl) (by norm_num)

theorem core12 (s1 s2 s3 x8 x9 x22 x23 x24 x25 x26 x27 x58 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (s2 * x9))
    (ex23 : x23 = (s1 - x22))
    (ex24 : x24 = (-s3))
    (ex25 : x25 = (x23 - x24))
    (ex26 : x26 = (x8 * x25))
    (ex27 : x27 = (s2 + x26))
    (ex58 : x58 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x58 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x58 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x58 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x27 := by
  have h0 : (0:ℝ) ≤ 1 + s1 := by linear_combination g2 - ex58
  have h2 : (0:ℝ) ≤ 1 + s2 := by linear_combination g4 - ex58
  have h4 : (0:ℝ) ≤ 1 + s3 := by linear_combination g6 - ex58
  have h6 : x22 = 2*s2 := by linear_combination ex22 + (s2)*ex9
  have h7 : x23 = s1 - 2*s2 := by linear_combination ex23 - h6
  have h8 : x25 = s1 - 2*s2 + s3 := by linear_combination ex25 + h7 - ex24
  have h9 : x26 = 3602879701896397/36028797018963968*s1 - 3602879701896397/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex26 + (x25)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x27 = 3602879701896397/36028797018963968*s1 + 14411518807585587/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex27 + h9
  have h11 : (0:ℝ) ≤ 1 + 3602879701896397/36028797018963968*s1 + 14411518807585587/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination 3602879701896397/36028797018963968*h0 + 14411518807585587/18014398509481984*h2 + 3602879701896397/36028797018963968*h4
  have h12 : y0 ≤ x27 := by linear_combination h11 + ey0 - h10
  exact h12

/-- cell 2 lower bound -/
def Fact12 (s u n : Nat → ℝ) : Prop := (-1:ℝ) ≤ (n 2)

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  exact core12 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 58) (-1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 2 9) rfl rfl) (Graph.row wf s u 15 23 (.bin .sub 1 22) rfl rfl) (Graph.row wf s u 16 24 (.una .neg 3) rfl rfl) (Graph.row wf s u 17 25 (.bin .sub 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 8 25) rfl rfl) (Graph.row wf s u 19 27 (.bin .add 2 26) rfl rfl) (Graph.row wf s u 50 58 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 58⟩ rfl) (h.get 4 ⟨.ge, 2, 58⟩ rfl) (h.get 6 ⟨.ge, 3, 58⟩ rfl) (by norm_num)

theorem core13 (s1 s2 s3 x8 x9 x22 x23 x24 x25 x26 x27 x59 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (s2 * x9))
    (ex23 : x23 = (s1 - x22))
    (ex24 : x24 = (-s3))
    (ex25 : x25 = (x23 - x24))
    (ex26 : x26 = (x8 * x25))
    (ex27 : x27 = (s2 + x26))
    (ex59 : x59 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g3 : s1 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x27 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1 - s1 := by linear_combination g3 + ex59
  have h3 : (0:ℝ) ≤ 1 - s2 := by linear_combination g5 + ex59
  have h5 : (0:ℝ) ≤ 1 - s3 := by linear_combination g7 + ex59
  have h6 : x22 = 2*s2 := by linear_combination ex22 + (s2)*ex9
  have h7 : x23 = s1 - 2*s2 := by linear_combination ex23 - h6
  have h8 : x25 = s1 - 2*s2 + s3 := by linear_combination ex25 + h7 - ex24
  have h9 : x26 = 3602879701896397/36028797018963968*s1 - 3602879701896397/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex26 + (x25)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x27 = 3602879701896397/36028797018963968*s1 + 14411518807585587/18014398509481984*s2 + 3602879701896397/36028797018963968*s3 := by linear_combination ex27 + h9
  have h11 : (0:ℝ) ≤ 1 - 3602879701896397/36028797018963968*s1 - 14411518807585587/18014398509481984*s2 - 3602879701896397/36028797018963968*s3 := by linear_combination 3602879701896397/36028797018963968*h1 + 14411518807585587/18014398509481984*h3 + 3602879701896397/36028797018963968*h5
  have h12 : x27 ≤ y0 := by linear_combination h11 + h10 - ey0
  exact h12

/-- cell 2 upper bound -/
def Fact13 (s u n : Nat → ℝ) : Prop := (n 2) ≤ (1:ℝ)

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  exact core13 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 59) (1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 2 9) rfl rfl) (Graph.row wf s u 15 23 (.bin .sub 1 22) rfl rfl) (Graph.row wf s u 16 24 (.una .neg 3) rfl rfl) (Graph.row wf s u 17 25 (.bin .sub 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 8 25) rfl rfl) (Graph.row wf s u 19 27 (.bin .add 2 26) rfl rfl) (Graph.row wf s u 51 59 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 3 ⟨.le, 1, 59⟩ rfl) (h.get 5 ⟨.le, 2, 59⟩ rfl) (h.get 7 ⟨.le, 3, 59⟩ rfl) (by norm_num)

theorem core14 (s2 s3 s4 x8 x9 x28 x29 x30 x31 x32 x33 x58 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = (s3 * x9))
    (ex29 : x29 = (s2 - x28))
    (ex30 : x30 = (-s4))
    (ex31 : x31 = (x29 - x30))
    (ex32 : x32 = (x8 * x31))
    (ex33 : x33 = (s3 + x32))
    (ex58 : x58 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x58 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x58 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x58 ≤ s4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x33 := by
  have h0 : (0:ℝ) ≤ 1 + s2 := by linear_combination g4 - ex58
  have h2 : (0:ℝ) ≤ 1 + s3 := by linear_combination g6 - ex58
  have h4 : (0:ℝ) ≤ 1 + s4 := by linear_combination g8 - ex58
  have h6 : x28 = 2*s3 := by linear_combination ex28 + (s3)*ex9
  have h7 : x29 = s2 - 2*s3 := by linear_combination ex29 - h6
  have h8 : x31 = s2 - 2*s3 + s4 := by linear_combination ex31 + h7 - ex30
  have h9 : x32 = 3602879701896397/36028797018963968*s2 - 3602879701896397/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex32 + (x31)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x33 = 3602879701896397/36028797018963968*s2 + 14411518807585587/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex33 + h9
  have h11 : (0:ℝ) ≤ 1 + 3602879701896397/36028797018963968*s2 + 14411518807585587/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination 3602879701896397/36028797018963968*h0 + 14411518807585587/18014398509481984*h2 + 3602879701896397/36028797018963968*h4
  have h12 : y0 ≤ x33 := by linear_combination h11 + ey0 - h10
  exact h12

/-- cell 3 lower bound -/
def Fact14 (s u n : Nat → ℝ) : Prop := (-1:ℝ) ≤ (n 3)

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  exact core14 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 8) (g.valR s u 9) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 58) (-1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 3 9) rfl rfl) (Graph.row wf s u 21 29 (.bin .sub 2 28) rfl rfl) (Graph.row wf s u 22 30 (.una .neg 4) rfl rfl) (Graph.row wf s u 23 31 (.bin .sub 29 30) rfl rfl) (Graph.row wf s u 24 32 (.bin .mul 8 31) rfl rfl) (Graph.row wf s u 25 33 (.bin .add 3 32) rfl rfl) (Graph.row wf s u 50 58 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 4 ⟨.ge, 2, 58⟩ rfl) (h.get 6 ⟨.ge, 3, 58⟩ rfl) (h.get 8 ⟨.ge, 4, 58⟩ rfl) (by norm_num)

theorem core15 (s2 s3 s4 x8 x9 x28 x29 x30 x31 x32 x33 x59 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = (s3 * x9))
    (ex29 : x29 = (s2 - x28))
    (ex30 : x30 = (-s4))
    (ex31 : x31 = (x29 - x30))
    (ex32 : x32 = (x8 * x31))
    (ex33 : x33 = (s3 + x32))
    (ex59 : x59 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g5 : s2 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g9 : s4 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x33 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1 - s2 := by linear_combination g5 + ex59
  have h3 : (0:ℝ) ≤ 1 - s3 := by linear_combination g7 + ex59
  have h5 : (0:ℝ) ≤ 1 - s4 := by linear_combination g9 + ex59
  have h6 : x28 = 2*s3 := by linear_combination ex28 + (s3)*ex9
  have h7 : x29 = s2 - 2*s3 := by linear_combination ex29 - h6
  have h8 : x31 = s2 - 2*s3 + s4 := by linear_combination ex31 + h7 - ex30
  have h9 : x32 = 3602879701896397/36028797018963968*s2 - 3602879701896397/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex32 + (x31)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x33 = 3602879701896397/36028797018963968*s2 + 14411518807585587/18014398509481984*s3 + 3602879701896397/36028797018963968*s4 := by linear_combination ex33 + h9
  have h11 : (0:ℝ) ≤ 1 - 3602879701896397/36028797018963968*s2 - 14411518807585587/18014398509481984*s3 - 3602879701896397/36028797018963968*s4 := by linear_combination 3602879701896397/36028797018963968*h1 + 14411518807585587/18014398509481984*h3 + 3602879701896397/36028797018963968*h5
  have h12 : x33 ≤ y0 := by linear_combination h11 + h10 - ey0
  exact h12

/-- cell 3 upper bound -/
def Fact15 (s u n : Nat → ℝ) : Prop := (n 3) ≤ (1:ℝ)

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  exact core15 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 8) (g.valR s u 9) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 59) (1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 3 9) rfl rfl) (Graph.row wf s u 21 29 (.bin .sub 2 28) rfl rfl) (Graph.row wf s u 22 30 (.una .neg 4) rfl rfl) (Graph.row wf s u 23 31 (.bin .sub 29 30) rfl rfl) (Graph.row wf s u 24 32 (.bin .mul 8 31) rfl rfl) (Graph.row wf s u 25 33 (.bin .add 3 32) rfl rfl) (Graph.row wf s u 51 59 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 5 ⟨.le, 2, 59⟩ rfl) (h.get 7 ⟨.le, 3, 59⟩ rfl) (h.get 9 ⟨.le, 4, 59⟩ rfl) (by norm_num)

theorem core16 (s3 s4 s5 x8 x9 x34 x35 x36 x37 x38 x39 x58 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = (s4 * x9))
    (ex35 : x35 = (s3 - x34))
    (ex36 : x36 = (-s5))
    (ex37 : x37 = (x35 - x36))
    (ex38 : x38 = (x8 * x37))
    (ex39 : x39 = (s4 + x38))
    (ex58 : x58 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x58 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x58 ≤ s4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x58 ≤ s5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x39 := by
  have h0 : (0:ℝ) ≤ 1 + s3 := by linear_combination g6 - ex58
  have h2 : (0:ℝ) ≤ 1 + s4 := by linear_combination g8 - ex58
  have h4 : (0:ℝ) ≤ 1 + s5 := by linear_combination g10 - ex58
  have h6 : x34 = 2*s4 := by linear_combination ex34 + (s4)*ex9
  have h7 : x35 = s3 - 2*s4 := by linear_combination ex35 - h6
  have h8 : x37 = s3 - 2*s4 + s5 := by linear_combination ex37 + h7 - ex36
  have h9 : x38 = 3602879701896397/36028797018963968*s3 - 3602879701896397/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex38 + (x37)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x39 = 3602879701896397/36028797018963968*s3 + 14411518807585587/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex39 + h9
  have h11 : (0:ℝ) ≤ 1 + 3602879701896397/36028797018963968*s3 + 14411518807585587/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination 3602879701896397/36028797018963968*h0 + 14411518807585587/18014398509481984*h2 + 3602879701896397/36028797018963968*h4
  have h12 : y0 ≤ x39 := by linear_combination h11 + ey0 - h10
  exact h12

/-- cell 4 lower bound -/
def Fact16 (s u n : Nat → ℝ) : Prop := (-1:ℝ) ≤ (n 4)

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  exact core16 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 8) (g.valR s u 9) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 58) (-1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 26 34 (.bin .mul 4 9) rfl rfl) (Graph.row wf s u 27 35 (.bin .sub 3 34) rfl rfl) (Graph.row wf s u 28 36 (.una .neg 5) rfl rfl) (Graph.row wf s u 29 37 (.bin .sub 35 36) rfl rfl) (Graph.row wf s u 30 38 (.bin .mul 8 37) rfl rfl) (Graph.row wf s u 31 39 (.bin .add 4 38) rfl rfl) (Graph.row wf s u 50 58 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 6 ⟨.ge, 3, 58⟩ rfl) (h.get 8 ⟨.ge, 4, 58⟩ rfl) (h.get 10 ⟨.ge, 5, 58⟩ rfl) (by norm_num)

theorem core17 (s3 s4 s5 x8 x9 x34 x35 x36 x37 x38 x39 x59 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = (s4 * x9))
    (ex35 : x35 = (s3 - x34))
    (ex36 : x36 = (-s5))
    (ex37 : x37 = (x35 - x36))
    (ex38 : x38 = (x8 * x37))
    (ex39 : x39 = (s4 + x38))
    (ex59 : x59 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g7 : s3 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g9 : s4 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g11 : s5 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x39 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1 - s3 := by linear_combination g7 + ex59
  have h3 : (0:ℝ) ≤ 1 - s4 := by linear_combination g9 + ex59
  have h5 : (0:ℝ) ≤ 1 - s5 := by linear_combination g11 + ex59
  have h6 : x34 = 2*s4 := by linear_combination ex34 + (s4)*ex9
  have h7 : x35 = s3 - 2*s4 := by linear_combination ex35 - h6
  have h8 : x37 = s3 - 2*s4 + s5 := by linear_combination ex37 + h7 - ex36
  have h9 : x38 = 3602879701896397/36028797018963968*s3 - 3602879701896397/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex38 + (x37)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x39 = 3602879701896397/36028797018963968*s3 + 14411518807585587/18014398509481984*s4 + 3602879701896397/36028797018963968*s5 := by linear_combination ex39 + h9
  have h11 : (0:ℝ) ≤ 1 - 3602879701896397/36028797018963968*s3 - 14411518807585587/18014398509481984*s4 - 3602879701896397/36028797018963968*s5 := by linear_combination 3602879701896397/36028797018963968*h1 + 14411518807585587/18014398509481984*h3 + 3602879701896397/36028797018963968*h5
  have h12 : x39 ≤ y0 := by linear_combination h11 + h10 - ey0
  exact h12

/-- cell 4 upper bound -/
def Fact17 (s u n : Nat → ℝ) : Prop := (n 4) ≤ (1:ℝ)

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  exact core17 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 8) (g.valR s u 9) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 59) (1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 26 34 (.bin .mul 4 9) rfl rfl) (Graph.row wf s u 27 35 (.bin .sub 3 34) rfl rfl) (Graph.row wf s u 28 36 (.una .neg 5) rfl rfl) (Graph.row wf s u 29 37 (.bin .sub 35 36) rfl rfl) (Graph.row wf s u 30 38 (.bin .mul 8 37) rfl rfl) (Graph.row wf s u 31 39 (.bin .add 4 38) rfl rfl) (Graph.row wf s u 51 59 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 7 ⟨.le, 3, 59⟩ rfl) (h.get 9 ⟨.le, 4, 59⟩ rfl) (h.get 11 ⟨.le, 5, 59⟩ rfl) (by norm_num)

theorem core18 (s4 s5 s6 x8 x9 x40 x41 x42 x43 x44 x45 x58 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = (s5 * x9))
    (ex41 : x41 = (s4 - x40))
    (ex42 : x42 = (-s6))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x8 * x43))
    (ex45 : x45 = (s5 + x44))
    (ex58 : x58 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g8 : x58 ≤ s4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x58 ≤ s5 + ((0:ℕ):ℝ)/2^0)
    (g12 : x58 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x45 := by
  have h0 : (0:ℝ) ≤ 1 + s4 := by linear_combination g8 - ex58
  have h2 : (0:ℝ) ≤ 1 + s5 := by linear_combination g10 - ex58
  have h4 : (0:ℝ) ≤ 1 + s6 := by linear_combination g12 - ex58
  have h6 : x40 = 2*s5 := by linear_combination ex40 + (s5)*ex9
  have h7 : x41 = s4 - 2*s5 := by linear_combination ex41 - h6
  have h8 : x43 = s4 - 2*s5 + s6 := by linear_combination ex43 + h7 - ex42
  have h9 : x44 = 3602879701896397/36028797018963968*s4 - 3602879701896397/18014398509481984*s5 + 3602879701896397/36028797018963968*s6 := by linear_combination ex44 + (x43)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x45 = 3602879701896397/36028797018963968*s4 + 14411518807585587/18014398509481984*s5 + 3602879701896397/36028797018963968*s6 := by linear_combination ex45 + h9
  have h11 : (0:ℝ) ≤ 1 + 3602879701896397/36028797018963968*s4 + 14411518807585587/18014398509481984*s5 + 3602879701896397/36028797018963968*s6 := by linear_combination 3602879701896397/36028797018963968*h0 + 14411518807585587/18014398509481984*h2 + 3602879701896397/36028797018963968*h4
  have h12 : y0 ≤ x45 := by linear_combination h11 + ey0 - h10
  exact h12

/-- cell 5 lower bound -/
def Fact18 (s u n : Nat → ℝ) : Prop := (-1:ℝ) ≤ (n 5)

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  exact core18 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 8) (g.valR s u 9) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 58) (-1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 32 40 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 33 41 (.bin .sub 4 40) rfl rfl) (Graph.row wf s u 34 42 (.una .neg 6) rfl rfl) (Graph.row wf s u 35 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 36 44 (.bin .mul 8 43) rfl rfl) (Graph.row wf s u 37 45 (.bin .add 5 44) rfl rfl) (Graph.row wf s u 50 58 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 8 ⟨.ge, 4, 58⟩ rfl) (h.get 10 ⟨.ge, 5, 58⟩ rfl) (h.get 12 ⟨.ge, 6, 58⟩ rfl) (by norm_num)

theorem core19 (s4 s5 s6 x8 x9 x40 x41 x42 x43 x44 x45 x59 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = (s5 * x9))
    (ex41 : x41 = (s4 - x40))
    (ex42 : x42 = (-s6))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x8 * x43))
    (ex45 : x45 = (s5 + x44))
    (ex59 : x59 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g9 : s4 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g11 : s5 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g13 : s6 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x45 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1 - s4 := by linear_combination g9 + ex59
  have h3 : (0:ℝ) ≤ 1 - s5 := by linear_combination g11 + ex59
  have h5 : (0:ℝ) ≤ 1 - s6 := by linear_combination g13 + ex59
  have h6 : x40 = 2*s5 := by linear_combination ex40 + (s5)*ex9
  have h7 : x41 = s4 - 2*s5 := by linear_combination ex41 - h6
  have h8 : x43 = s4 - 2*s5 + s6 := by linear_combination ex43 + h7 - ex42
  have h9 : x44 = 3602879701896397/36028797018963968*s4 - 3602879701896397/18014398509481984*s5 + 3602879701896397/36028797018963968*s6 := by linear_combination ex44 + (x43)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x45 = 3602879701896397/36028797018963968*s4 + 14411518807585587/18014398509481984*s5 + 3602879701896397/36028797018963968*s6 := by linear_combination ex45 + h9
  have h11 : (0:ℝ) ≤ 1 - 3602879701896397/36028797018963968*s4 - 14411518807585587/18014398509481984*s5 - 3602879701896397/36028797018963968*s6 := by linear_combination 3602879701896397/36028797018963968*h1 + 14411518807585587/18014398509481984*h3 + 3602879701896397/36028797018963968*h5
  have h12 : x45 ≤ y0 := by linear_combination h11 + h10 - ey0
  exact h12

/-- cell 5 upper bound -/
def Fact19 (s u n : Nat → ℝ) : Prop := (n 5) ≤ (1:ℝ)

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  exact core19 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 8) (g.valR s u 9) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 59) (1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 32 40 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 33 41 (.bin .sub 4 40) rfl rfl) (Graph.row wf s u 34 42 (.una .neg 6) rfl rfl) (Graph.row wf s u 35 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 36 44 (.bin .mul 8 43) rfl rfl) (Graph.row wf s u 37 45 (.bin .add 5 44) rfl rfl) (Graph.row wf s u 51 59 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 9 ⟨.le, 4, 59⟩ rfl) (h.get 11 ⟨.le, 5, 59⟩ rfl) (h.get 13 ⟨.le, 6, 59⟩ rfl) (by norm_num)

theorem core20 (s5 s6 s7 x8 x9 x46 x47 x48 x49 x50 x51 x58 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex46 : x46 = (s6 * x9))
    (ex47 : x47 = (s5 - x46))
    (ex48 : x48 = (-s7))
    (ex49 : x49 = (x47 - x48))
    (ex50 : x50 = (x8 * x49))
    (ex51 : x51 = (s6 + x50))
    (ex58 : x58 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g10 : x58 ≤ s5 + ((0:ℕ):ℝ)/2^0)
    (g12 : x58 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x58 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x51 := by
  have h0 : (0:ℝ) ≤ 1 + s5 := by linear_combination g10 - ex58
  have h2 : (0:ℝ) ≤ 1 + s6 := by linear_combination g12 - ex58
  have h4 : (0:ℝ) ≤ 1 + s7 := by linear_combination g14 - ex58
  have h6 : x46 = 2*s6 := by linear_combination ex46 + (s6)*ex9
  have h7 : x47 = s5 - 2*s6 := by linear_combination ex47 - h6
  have h8 : x49 = s5 - 2*s6 + s7 := by linear_combination ex49 + h7 - ex48
  have h9 : x50 = 3602879701896397/36028797018963968*s5 - 3602879701896397/18014398509481984*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ex50 + (x49)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x51 = 3602879701896397/36028797018963968*s5 + 14411518807585587/18014398509481984*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ex51 + h9
  have h11 : (0:ℝ) ≤ 1 + 3602879701896397/36028797018963968*s5 + 14411518807585587/18014398509481984*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination 3602879701896397/36028797018963968*h0 + 14411518807585587/18014398509481984*h2 + 3602879701896397/36028797018963968*h4
  have h12 : y0 ≤ x51 := by linear_combination h11 + ey0 - h10
  exact h12

/-- cell 6 lower bound -/
def Fact20 (s u n : Nat → ℝ) : Prop := (-1:ℝ) ≤ (n 6)

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  exact core20 (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 58) (-1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 38 46 (.bin .mul 6 9) rfl rfl) (Graph.row wf s u 39 47 (.bin .sub 5 46) rfl rfl) (Graph.row wf s u 40 48 (.una .neg 7) rfl rfl) (Graph.row wf s u 41 49 (.bin .sub 47 48) rfl rfl) (Graph.row wf s u 42 50 (.bin .mul 8 49) rfl rfl) (Graph.row wf s u 43 51 (.bin .add 6 50) rfl rfl) (Graph.row wf s u 50 58 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 10 ⟨.ge, 5, 58⟩ rfl) (h.get 12 ⟨.ge, 6, 58⟩ rfl) (h.get 14 ⟨.ge, 7, 58⟩ rfl) (by norm_num)

theorem core21 (s5 s6 s7 x8 x9 x46 x47 x48 x49 x50 x51 x59 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex46 : x46 = (s6 * x9))
    (ex47 : x47 = (s5 - x46))
    (ex48 : x48 = (-s7))
    (ex49 : x49 = (x47 - x48))
    (ex50 : x50 = (x8 * x49))
    (ex51 : x51 = (s6 + x50))
    (ex59 : x59 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g11 : s5 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g13 : s6 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g15 : s7 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x51 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1 - s5 := by linear_combination g11 + ex59
  have h3 : (0:ℝ) ≤ 1 - s6 := by linear_combination g13 + ex59
  have h5 : (0:ℝ) ≤ 1 - s7 := by linear_combination g15 + ex59
  have h6 : x46 = 2*s6 := by linear_combination ex46 + (s6)*ex9
  have h7 : x47 = s5 - 2*s6 := by linear_combination ex47 - h6
  have h8 : x49 = s5 - 2*s6 + s7 := by linear_combination ex49 + h7 - ex48
  have h9 : x50 = 3602879701896397/36028797018963968*s5 - 3602879701896397/18014398509481984*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ex50 + (x49)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x51 = 3602879701896397/36028797018963968*s5 + 14411518807585587/18014398509481984*s6 + 3602879701896397/36028797018963968*s7 := by linear_combination ex51 + h9
  have h11 : (0:ℝ) ≤ 1 - 3602879701896397/36028797018963968*s5 - 14411518807585587/18014398509481984*s6 - 3602879701896397/36028797018963968*s7 := by linear_combination 3602879701896397/36028797018963968*h1 + 14411518807585587/18014398509481984*h3 + 3602879701896397/36028797018963968*h5
  have h12 : x51 ≤ y0 := by linear_combination h11 + h10 - ey0
  exact h12

/-- cell 6 upper bound -/
def Fact21 (s u n : Nat → ℝ) : Prop := (n 6) ≤ (1:ℝ)

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  exact core21 (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 59) (1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 38 46 (.bin .mul 6 9) rfl rfl) (Graph.row wf s u 39 47 (.bin .sub 5 46) rfl rfl) (Graph.row wf s u 40 48 (.una .neg 7) rfl rfl) (Graph.row wf s u 41 49 (.bin .sub 47 48) rfl rfl) (Graph.row wf s u 42 50 (.bin .mul 8 49) rfl rfl) (Graph.row wf s u 43 51 (.bin .add 6 50) rfl rfl) (Graph.row wf s u 51 59 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 11 ⟨.le, 5, 59⟩ rfl) (h.get 13 ⟨.le, 6, 59⟩ rfl) (h.get 15 ⟨.le, 7, 59⟩ rfl) (by norm_num)

theorem core22 (s0 s6 s7 x8 x9 x52 x53 x54 x55 x56 x57 x58 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex52 : x52 = (s7 * x9))
    (ex53 : x53 = (s6 - x52))
    (ex54 : x54 = (-s0))
    (ex55 : x55 = (x53 - x54))
    (ex56 : x56 = (x8 * x55))
    (ex57 : x57 = (s7 + x56))
    (ex58 : x58 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x58 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g12 : x58 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x58 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x57 := by
  have h0 : (0:ℝ) ≤ 1 + s0 := by linear_combination g0 - ex58
  have h2 : (0:ℝ) ≤ 1 + s6 := by linear_combination g12 - ex58
  have h4 : (0:ℝ) ≤ 1 + s7 := by linear_combination g14 - ex58
  have h6 : x52 = 2*s7 := by linear_combination ex52 + (s7)*ex9
  have h7 : x53 = s6 - 2*s7 := by linear_combination ex53 - h6
  have h8 : x55 = s0 + s6 - 2*s7 := by linear_combination ex55 + h7 - ex54
  have h9 : x56 = 3602879701896397/36028797018963968*s0 + 3602879701896397/36028797018963968*s6 - 3602879701896397/18014398509481984*s7 := by linear_combination ex56 + (x55)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x57 = 3602879701896397/36028797018963968*s0 + 3602879701896397/36028797018963968*s6 + 14411518807585587/18014398509481984*s7 := by linear_combination ex57 + h9
  have h11 : (0:ℝ) ≤ 1 + 3602879701896397/36028797018963968*s0 + 3602879701896397/36028797018963968*s6 + 14411518807585587/18014398509481984*s7 := by linear_combination 3602879701896397/36028797018963968*h0 + 3602879701896397/36028797018963968*h2 + 14411518807585587/18014398509481984*h4
  have h12 : y0 ≤ x57 := by linear_combination h11 + ey0 - h10
  exact h12

/-- cell 7 lower bound -/
def Fact22 (s u n : Nat → ℝ) : Prop := (-1:ℝ) ≤ (n 7)

theorem fact22 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact22 s u (g.stepR u s) := by
  unfold Fact22
  exact core22 (g.valR s u 0) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (-1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 44 52 (.bin .mul 7 9) rfl rfl) (Graph.row wf s u 45 53 (.bin .sub 6 52) rfl rfl) (Graph.row wf s u 46 54 (.una .neg 0) rfl rfl) (Graph.row wf s u 47 55 (.bin .sub 53 54) rfl rfl) (Graph.row wf s u 48 56 (.bin .mul 8 55) rfl rfl) (Graph.row wf s u 49 57 (.bin .add 7 56) rfl rfl) (Graph.row wf s u 50 58 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 58⟩ rfl) (h.get 12 ⟨.ge, 6, 58⟩ rfl) (h.get 14 ⟨.ge, 7, 58⟩ rfl) (by norm_num)

theorem core23 (s0 s6 s7 x8 x9 x52 x53 x54 x55 x56 x57 x59 y0 : ℝ)
    (ex8 : x8 = ((3602879701896397:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex52 : x52 = (s7 * x9))
    (ex53 : x53 = (s6 - x52))
    (ex54 : x54 = (-s0))
    (ex55 : x55 = (x53 - x54))
    (ex56 : x56 = (x8 * x55))
    (ex57 : x57 = (s7 + x56))
    (ex59 : x59 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g1 : s0 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g13 : s6 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (g15 : s7 ≤ x59 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x57 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex59
  have h3 : (0:ℝ) ≤ 1 - s6 := by linear_combination g13 + ex59
  have h5 : (0:ℝ) ≤ 1 - s7 := by linear_combination g15 + ex59
  have h6 : x52 = 2*s7 := by linear_combination ex52 + (s7)*ex9
  have h7 : x53 = s6 - 2*s7 := by linear_combination ex53 - h6
  have h8 : x55 = s0 + s6 - 2*s7 := by linear_combination ex55 + h7 - ex54
  have h9 : x56 = 3602879701896397/36028797018963968*s0 + 3602879701896397/36028797018963968*s6 - 3602879701896397/18014398509481984*s7 := by linear_combination ex56 + (x55)*ex8 + (3602879701896397/36028797018963968)*h8
  have h10 : x57 = 3602879701896397/36028797018963968*s0 + 3602879701896397/36028797018963968*s6 + 14411518807585587/18014398509481984*s7 := by linear_combination ex57 + h9
  have h11 : (0:ℝ) ≤ 1 - 3602879701896397/36028797018963968*s0 - 3602879701896397/36028797018963968*s6 - 14411518807585587/18014398509481984*s7 := by linear_combination 3602879701896397/36028797018963968*h1 + 3602879701896397/36028797018963968*h3 + 14411518807585587/18014398509481984*h5
  have h12 : x57 ≤ y0 := by linear_combination h11 + h10 - ey0
  exact h12

/-- cell 7 upper bound -/
def Fact23 (s u n : Nat → ℝ) : Prop := (n 7) ≤ (1:ℝ)

theorem fact23 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact23 s u (g.stepR u s) := by
  unfold Fact23
  exact core23 (g.valR s u 0) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 59) (1:ℝ) (Graph.row wf s u 0 8 (.lit 0x3fb999999999999a (3602879701896397) 36028797018963968) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 44 52 (.bin .mul 7 9) rfl rfl) (Graph.row wf s u 45 53 (.bin .sub 6 52) rfl rfl) (Graph.row wf s u 46 54 (.una .neg 0) rfl rfl) (Graph.row wf s u 47 55 (.bin .sub 53 54) rfl rfl) (Graph.row wf s u 48 56 (.bin .mul 8 55) rfl rfl) (Graph.row wf s u 49 57 (.bin .add 7 56) rfl rfl) (Graph.row wf s u 51 59 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 1 ⟨.le, 0, 59⟩ rfl) (h.get 13 ⟨.le, 6, 59⟩ rfl) (h.get 15 ⟨.le, 7, 59⟩ rfl) (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s) ∧
    Fact8 s u (g.stepR u s) ∧
    Fact9 s u (g.stepR u s) ∧
    Fact10 s u (g.stepR u s) ∧
    Fact11 s u (g.stepR u s) ∧
    Fact12 s u (g.stepR u s) ∧
    Fact13 s u (g.stepR u s) ∧
    Fact14 s u (g.stepR u s) ∧
    Fact15 s u (g.stepR u s) ∧
    Fact16 s u (g.stepR u s) ∧
    Fact17 s u (g.stepR u s) ∧
    Fact18 s u (g.stepR u s) ∧
    Fact19 s u (g.stepR u s) ∧
    Fact20 s u (g.stepR u s) ∧
    Fact21 s u (g.stepR u s) ∧
    Fact22 s u (g.stepR u s) ∧
    Fact23 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h, fact14 h, fact15 h, fact16 h, fact17 h, fact18 h, fact19 h, fact20 h, fact21 h, fact22 h, fact23 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 8 52])
def gStep : StepCert := ⟨100, gPlan, [(0, 707789, 71), (1, 707789, 71), (2, 707789, 71), (3, 707789, 71), (4, 707789, 71), (5, 707789, 71), (6, 707789, 71), (7, 707789, 71)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(707789, 71), (707789, 71), (707789, 71), (707789, 71), (707789, 71), (707789, 71), (707789, 71), (707789, 71)], [], 1, [(707789, 71), (707789, 71), (707789, 71), (707789, 71), (707789, 71), (707789, 71), (707789, 71), (707789, 71)], []⟩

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
def stepSource : Source := ⟨8, 0, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 0 9,
    .bin .sub 7 10,
    .una .neg 1,
    .bin .sub 11 12,
    .bin .mul 8 13,
    .bin .add 0 14,
    .bin .mul 1 9,
    .bin .sub 0 16,
    .una .neg 2,
    .bin .sub 17 18,
    .bin .mul 8 19,
    .bin .add 1 20,
    .bin .mul 2 9,
    .bin .sub 1 22,
    .una .neg 3,
    .bin .sub 23 24,
    .bin .mul 8 25,
    .bin .add 2 26,
    .bin .mul 3 9,
    .bin .sub 2 28,
    .una .neg 4,
    .bin .sub 29 30,
    .bin .mul 8 31,
    .bin .add 3 32,
    .bin .mul 4 9,
    .bin .sub 3 34,
    .una .neg 5,
    .bin .sub 35 36,
    .bin .mul 8 37,
    .bin .add 4 38,
    .bin .mul 5 9,
    .bin .sub 4 40,
    .una .neg 6,
    .bin .sub 41 42,
    .bin .mul 8 43,
    .bin .add 5 44,
    .bin .mul 6 9,
    .bin .sub 5 46,
    .una .neg 7,
    .bin .sub 47 48,
    .bin .mul 8 49,
    .bin .add 6 50,
    .bin .mul 7 9,
    .bin .sub 6 52,
    .una .neg 0,
    .bin .sub 53 54,
    .bin .mul 8 55,
    .bin .add 7 56,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [15, 21, 27, 33, 39, 45, 51, 57], [⟨.ge, 0, 58⟩, ⟨.le, 0, 59⟩, ⟨.ge, 1, 58⟩, ⟨.le, 1, 59⟩, ⟨.ge, 2, 58⟩, ⟨.le, 2, 59⟩, ⟨.ge, 3, 58⟩, ⟨.le, 3, 59⟩, ⟨.ge, 4, 58⟩, ⟨.le, 4, 59⟩, ⟨.ge, 5, 58⟩, ⟨.le, 5, 59⟩, ⟨.ge, 6, 58⟩, ⟨.le, 6, 59⟩, ⟨.ge, 7, 58⟩, ⟨.le, 7, 59⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
