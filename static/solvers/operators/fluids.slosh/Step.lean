import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 2, [
    .una .neg 3,
    .lit 0x3fe56488fd49da14 (3342611764450407) 5000000000000000,
    .bin .mul 4 6,
    .bin .mul 1 7,
    .bin .sub 5 8,
    .lit 0x3fe0888961ea4472 (5166670715717727) 10000000000000000,
    .bin .mul 4 10,
    .bin .mul 2 11,
    .bin .sub 5 12,
    .lit 0x3fb8000000000000 (3) 32,
    .bin .mul 1 14,
    .lit 0x3fa0000000000000 (1) 32,
    .bin .mul 2 16,
    .bin .add 15 17,
    .bin .mul 9 14,
    .bin .mul 13 16,
    .bin .add 19 20,
    .lit 0x3fd2000000000000 (9) 32,
    .bin .mul 9 22,
    .lit 0xbfb0000000000000 (-1) 16,
    .bin .mul 13 24,
    .bin .add 23 25,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 0 27,
    .bin .mul 4 18,
    .bin .add 28 29,
    .bin .sub 30 26,
    .lit 0x3fcc000000000000 (7) 32,
    .bin .mul 21 32,
    .lit 0x3ff2492492492492 (8) 7,
    .bin .mul 33 34,
    .bin .sub 31 35,
    .lit 0x3fd5805601580560 (128) 381,
    .bin .mul 36 37,
    .bin .mul 32 38,
    .bin .sub 21 39,
    .bin .mul 34 40,
    .bin .add 9 41,
    .lit 0x4008000000000000 (3) 1,
    .bin .mul 38 43,
    .bin .sub 42 44,
    .bin .add 13 41,
    .lit 0xc000000000000000 (-2) 1,
    .bin .mul 38 47,
    .bin .sub 46 48,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0xbfc0000000000000 (-1) 8,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x403e000000000000 (30) 1],
  [38, 45, 49], [⟨.ge, 0, 50⟩, ⟨.le, 0, 51⟩, ⟨.ge, 1, 52⟩, ⟨.le, 1, 53⟩, ⟨.ge, 2, 52⟩, ⟨.le, 2, 53⟩, ⟨.ge, 3, 54⟩, ⟨.le, 3, 27⟩, ⟨.ge, 4, 55⟩, ⟨.le, 4, 56⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 67, 149, 30, [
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
    .ldF 146 7 0,
    .ldF 147 7 8,
    .ldF 148 7 16,
    .cvta 12 2,
    .madw 14 1 16 12,
    .ldF 20 14 0,
    .ldF 21 14 8,
    .una .neg 22 20,
    .immF 26 4604196733584005652,
    .bin .mul 24 21 26,
    .immF 29 4602828942807286898,
    .bin .mul 27 21 29,
    .immF 31 13839561654909534208,
    .bit .ge 15 20 31,
    .imm32 66 1,
    .and32 16 66 15,
    .immF 33 4616189618054758400,
    .bit .le 19 20 33,
    .and32 20 16 19,
    .immF 35 4602678819172646912,
    .bit .ge 23 21 35,
    .and32 24 20 23,
    .immF 37 4629137466983448576,
    .bit .le 27 21 37,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 66 1,
    .imm32 64 0,
    .movF 143 148,
    .movF 144 147,
    .movF 145 146], .next⟩,
  ⟨some 3, true, [
    .and32 34 66 28,
    .bin .mul 38 144 24,
    .bin .sub 41 22 38,
    .bin .mul 44 143 27,
    .bin .sub 47 22 44,
    .immF 61 4591419820104220672,
    .bin .mul 50 144 61,
    .immF 64 4584664420663164928,
    .bin .mul 53 143 64,
    .bin .add 56 50 53,
    .bin .mul 59 41 61,
    .bin .mul 62 47 64,
    .bin .add 65 59 62,
    .immF 70 4598738169498697728,
    .bin .mul 68 41 70,
    .immF 73 13812540057145311232,
    .bin .mul 71 47 73,
    .bin .add 74 68 71,
    .immF 79 4616189618054758400,
    .bin .mul 77 145 79,
    .bin .mul 80 21 56,
    .bin .add 83 77 80,
    .bin .sub 86 83 74,
    .immF 102 4597049319638433792,
    .bin .mul 89 65 102,
    .immF 108 4607825790175356050,
    .bin .mul 92 89 108,
    .bin .sub 95 86 92,
    .immF 100 4599723701306918240,
    .bin .mul 146 95 100,
    .bin .mul 101 102 146,
    .bin .sub 104 65 101,
    .bin .mul 107 108 104,
    .bin .add 110 41 107,
    .immF 115 4613937818241073152,
    .bin .mul 113 146 115,
    .bin .sub 147 110 113,
    .bin .add 119 47 107,
    .immF 124 13835058055282163712,
    .bin .mul 122 146 124,
    .bin .sub 148 119 122,
    .immF 129 13830554455654793216,
    .bit .ge 37 145 129,
    .and32 38 34 37,
    .immF 131 4607182418800017408,
    .bit .le 41 145 131,
    .and32 42 38 41,
    .immF 137 13817043656772681728,
    .bit .ge 45 144 137,
    .and32 46 42 45,
    .immF 139 4593671619917905920,
    .bit .le 49 144 139,
    .and32 50 46 49,
    .bit .ge 53 143 137,
    .and32 54 50 53,
    .bit .le 57 143 139,
    .and32 66 54 57,
    .add32 64 64 1,
    .setpR .lt 3 64 8,
    .movF 143 148,
    .movF 144 147,
    .movF 145 146], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 18 3,
    .madw 20 1 24 18,
    .cvta 22 4,
    .madw 24 1 4 22,
    .stF 20 0 146,
    .stF 20 8 147,
    .stF 20 16 148,
    .st32 24 0 66], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 6, 7, 10, 11, 14, 16, 22, 24, 27, 32, 34, 37, 43, 47, 50, 51, 52, 53, 54, 55, 56],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 0, 7, 0, 11, 0, 6, 0, 0, 0, 7, 0, 0, 8, 0, 0, 9, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 8, 9, 12, 13, 0, 15, 0, 17, 18, 19, 20, 21, 0, 23, 0, 25, 26, 0, 28, 29, 30, 31, 0, 33, 0, 35, 36, 0, 38, 39, 40, 41, 42, 0, 44, 45, 46, 0, 48, 49, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(144, (.val 1)), (24, (.val 7)), (22, (.val 5)), (143, (.val 2)), (27, (.val 11)), (145, (.val 0)), (21, (.val 4))], [(66, (.flg true 0)), (28, (.flg false 960)), (64, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(146, (.val 0)), (147, (.val 1)), (148, (.val 2))], [(1, .env), (66, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 u0 u1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : ℝ)
    (ex5 : x5 = (-u0))
    (ex6 : x6 = ((3342611764450407:ℤ):ℝ)/((5000000000000000:ℕ):ℝ))
    (ex7 : x7 = (u1 * x6))
    (ex8 : x8 = (s1 * x7))
    (ex9 : x9 = (x5 - x8))
    (ex10 : x10 = ((5166670715717727:ℤ):ℝ)/((10000000000000000:ℕ):ℝ))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (s2 * x11))
    (ex13 : x13 = (x5 - x12))
    (ex14 : x14 = ((3:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex15 : x15 = (s1 * x14))
    (ex16 : x16 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex17 : x17 = (s2 * x16))
    (ex18 : x18 = (x15 + x17))
    (ex19 : x19 = (x9 * x14))
    (ex20 : x20 = (x13 * x16))
    (ex21 : x21 = (x19 + x20))
    (ex22 : x22 = ((9:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex23 : x23 = (x9 * x22))
    (ex24 : x24 = ((-1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex25 : x25 = (x13 * x24))
    (ex26 : x26 = (x23 + x25))
    (ex27 : x27 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = (s0 * x27))
    (ex29 : x29 = (u1 * x18))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (x30 - x26))
    (ex32 : x32 = ((7:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex33 : x33 = (x21 * x32))
    (ex34 : x34 = ((8:ℤ):ℝ)/((7:ℕ):ℝ))
    (ex35 : x35 = (x33 * x34))
    (ex36 : x36 = (x31 - x35))
    (ex37 : x37 = ((128:ℤ):ℝ)/((381:ℕ):ℝ))
    (ex38 : x38 = (x36 * x37))
    (ex39 : x39 = (x32 * x38))
    (ex40 : x40 = (x21 - x39))
    (ex41 : x41 = (x34 * x40))
    (ex42 : x42 = (x9 + x41))
    (ex43 : x43 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = (x38 * x43))
    (ex45 : x45 = (x42 - x44))
    (ex46 : x46 = (x13 + x41))
    (ex47 : x47 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex48 : x48 = (x38 * x47))
    (ex49 : x49 = (x46 - x48))
    (ey0 : y0 = ((9:ℤ):ℝ)/((32:ℕ):ℝ))
    (ey1 : y1 = ((-1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (x38 - s0))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = (x45 * y0))
    (ey6 : y6 = (x49 * y1))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (y4 + y7))
    (ey9 : y9 = ((3:ℤ):ℝ)/((32:ℕ):ℝ))
    (ey10 : y10 = (s1 * y9))
    (ey11 : y11 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ey12 : y12 = (s2 * y11))
    (ey13 : y13 = (y10 + y12))
    (ey14 : y14 = (u1 * y13))
    : y8 = y14 := by
  have h10 : x7 = 3342611764450407/5000000000000000*u1 := by linear_combination ex7 + (u1)*ex6
  have h11 : x8 = 3342611764450407/5000000000000000*s1*u1 := by linear_combination ex8 + (s1)*h10
  have h12 : x9 = -3342611764450407/5000000000000000*s1*u1 - u0 := by linear_combination ex9 + ex5 - h11
  have h13 : x23 = -30083505880053663/160000000000000000*s1*u1 - 9/32*u0 := by linear_combination ex23 + (x22)*h12 + (-3342611764450407/5000000000000000*s1*u1 - u0)*ex22
  have h14 : x11 = 5166670715717727/10000000000000000*u1 := by linear_combination ex11 + (u1)*ex10
  have h15 : x12 = 5166670715717727/10000000000000000*s2*u1 := by linear_combination ex12 + (s2)*h14
  have h16 : x13 = -5166670715717727/10000000000000000*s2*u1 - u0 := by linear_combination ex13 + ex5 - h15
  have h17 : x25 = 5166670715717727/160000000000000000*s2*u1 + 1/16*u0 := by linear_combination ex25 + (x24)*h16 + (-5166670715717727/10000000000000000*s2*u1 - u0)*ex24
  have h18 : x26 = -30083505880053663/160000000000000000*s1*u1 + 5166670715717727/160000000000000000*s2*u1 - 7/32*u0 := by linear_combination ex26 + h13 + h17
  have h19 : x28 = 4*s0 := by linear_combination ex28 + (s0)*ex27
  have h20 : x15 = 3/32*s1 := by linear_combination ex15 + (s1)*ex14
  have h21 : x17 = 1/32*s2 := by linear_combination ex17 + (s2)*ex16
  have h22 : x18 = 3/32*s1 + 1/32*s2 := by linear_combination ex18 + h20 + h21
  have h23 : x29 = 3/32*s1*u1 + 1/32*s2*u1 := by linear_combination ex29 + (u1)*h22
  have h24 : x30 = 4*s0 + 3/32*s1*u1 + 1/32*s2*u1 := by linear_combination ex30 + h19 + h23
  have h25 : x31 = 4*s0 + 45083505880053663/160000000000000000*s1*u1 - 166670715717727/160000000000000000*s2*u1 + 7/32*u0 := by linear_combination ex31 + h24 - h18
  have h26 : x19 = -10027835293351221/160000000000000000*s1*u1 - 3/32*u0 := by linear_combination ex19 + (x14)*h12 + (-3342611764450407/5000000000000000*s1*u1 - u0)*ex14
  have h27 : x20 = -5166670715717727/320000000000000000*s2*u1 - 1/32*u0 := by linear_combination ex20 + (x16)*h16 + (-5166670715717727/10000000000000000*s2*u1 - u0)*ex16
  have h28 : x21 = -10027835293351221/160000000000000000*s1*u1 - 5166670715717727/320000000000000000*s2*u1 - 1/8*u0 := by linear_combination ex21 + h26 + h27
  have h29 : x33 = -70194847053458547/5120000000000000000*s1*u1 - 36166695010024089/10240000000000000000*s2*u1 - 7/256*u0 := by linear_combination ex33 + (x32)*h28 + (-10027835293351221/160000000000000000*s1*u1 - 5166670715717727/320000000000000000*s2*u1 - 1/8*u0)*ex32
  have h30 : x35 = -10027835293351221/640000000000000000*s1*u1 - 5166670715717727/1280000000000000000*s2*u1 - 1/32*u0 := by linear_combination ex35 + (x34)*h29 + (-70194847053458547/5120000000000000000*s1*u1 - 36166695010024089/10240000000000000000*s2*u1 - 7/256*u0)*ex34
  have h31 : x36 = 4*s0 + 190361858813565873/640000000000000000*s1*u1 + 3833304989975911/1280000000000000000*s2*u1 + 1/4*u0 := by linear_combination ex36 + h25 - h30
  have h32 : x38 = 512/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0 := by linear_combination ex38 + (x37)*h31 + (4*s0 + 190361858813565873/640000000000000000*s1*u1 + 3833304989975911/1280000000000000000*s2*u1 + 1/4*u0)*ex37
  have h33 : x39 = 112/381*s0 + 444177670564987037/20320000000000000000*s1*u1 + 26833134929831377/121920000000000000000*s2*u1 + 7/381*u0 := by linear_combination ex39 + (x38)*ex32 + (7/32)*h32
  have h34 : x40 = -112/381*s0 - 214714094102574013/2540000000000000000*s1*u1 - 498833669404571341/30480000000000000000*s2*u1 - 437/3048*u0 := by linear_combination ex40 + h28 - h33
  have h35 : x41 = -128/381*s0 - 214714094102574013/2222500000000000000*s1*u1 - 498833669404571341/26670000000000000000*s2*u1 - 437/2667*u0 := by linear_combination ex41 + (x40)*ex34 + (8/7)*h34
  have h36 : x42 = -128/381*s0 - 3401010046801559849/4445000000000000000*s1*u1 - 498833669404571341/26670000000000000000*s2*u1 - 3104/2667*u0 := by linear_combination ex42 + h12 + h35
  have h37 : x44 = 512/127*s0 + 190361858813565873/635000000000000000*s1*u1 + 3833304989975911/1270000000000000000*s2*u1 + 32/127*u0 := by linear_combination ex44 + (x43)*h32 + (512/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0)*ex43
  have h38 : x45 = -1664/381*s0 - 3698080514450407/3472656250000000*s1*u1 - 9052079284282273/416718750000000000*s2*u1 - 3776/2667*u0 := by linear_combination ex45 + h36 - h37
  have h39 : x46 = -128/381*s0 - 214714094102574013/2222500000000000000*s1*u1 - 57113377872894997/106680000000000000*s2*u1 - 3104/2667*u0 := by linear_combination ex46 + h16 + h35
  have h40 : x48 = -1024/381*s0 - 63453952937855291/317500000000000000*s1*u1 - 3833304989975911/1905000000000000000*s2*u1 - 64/381*u0 := by linear_combination ex48 + (x47)*h32 + (512/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0)*ex47
  have h41 : x49 = 896/381*s0 + 7170736764450407/69453125000000000*s1*u1 - 444521193698877703/833437500000000000*s2*u1 - 2656/2667*u0 := by linear_combination ex49 + h39 - h40
  have h42 : y3 = 131/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0 := by linear_combination ey3 + h32
  have h43 : y4 = 524/381*s0 + 63453952937855291/158750000000000000*s1*u1 + 3833304989975911/952500000000000000*s2*u1 + 128/381*u0 := by linear_combination ey4 + (y3)*ey2 + (4)*h42
  have h44 : y5 = -156/127*s0 - 33282724630053663/111125000000000000*s1*u1 - 27156237852846819/4445000000000000000*s2*u1 - 354/889*u0 := by linear_combination ey5 + (y0)*h38 + (-1664/381*s0 - 3698080514450407/3472656250000000*s1*u1 - 9052079284282273/416718750000000000*s2*u1 - 3776/2667*u0)*ey0
  have h45 : y6 = -56/381*s0 - 7170736764450407/1111250000000000000*s1*u1 + 444521193698877703/13335000000000000000*s2*u1 + 166/2667*u0 := by linear_combination ey6 + (y1)*h41 + (896/381*s0 + 7170736764450407/69453125000000000*s1*u1 - 444521193698877703/833437500000000000*s2*u1 - 2656/2667*u0)*ey1
  have h46 : y7 = -524/381*s0 - 48571140437855291/158750000000000000*s1*u1 + 25932320010024089/952500000000000000*s2*u1 - 128/381*u0 := by linear_combination ey7 + h44 + h45
  have h47 : y8 = 3/32*s1*u1 + 1/32*s2*u1 := by linear_combination ey8 + h43 + h46
  have h48 : y10 = 3/32*s1 := by linear_combination ey10 + (s1)*ey9
  have h49 : y12 = 1/32*s2 := by linear_combination ey12 + (s2)*ey11
  have h50 : y13 = 3/32*s1 + 1/32*s2 := by linear_combination ey13 + h48 + h49
  have h51 : y14 = 3/32*s1*u1 + 1/32*s2*u1 := by linear_combination ey14 + (u1)*h50
  have h52 : y8 = y14 := by linear_combination h47 - h51
  exact h52

/-- transverse momentum balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((4:ℝ) * ((n 0) - (s 0))) + (((n 1) * (9/32:ℝ)) + ((n 2) * (-1/16:ℝ)))) = ((u 1) * (((s 1) * (3/32:ℝ)) + ((s 2) * (1/32:ℝ))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (9/32:ℝ) (-1/16:ℝ) (4:ℝ) _ _ _ _ _ _ (3/32:ℝ) _ (1/32:ℝ) _ _ _ (Graph.row wf s u 0 5 (.una .neg 3) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x3fe56488fd49da14 (3342611764450407) 5000000000000000) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 4 6) rfl rfl) (Graph.row wf s u 3 8 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .sub 5 8) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x3fe0888961ea4472 (5166670715717727) 10000000000000000) rfl rfl) (Graph.row wf s u 6 11 (.bin .mul 4 10) rfl rfl) (Graph.row wf s u 7 12 (.bin .mul 2 11) rfl rfl) (Graph.row wf s u 8 13 (.bin .sub 5 12) rfl rfl) (Graph.row wf s u 9 14 (.lit 0x3fb8000000000000 (3) 32) rfl rfl) (Graph.row wf s u 10 15 (.bin .mul 1 14) rfl rfl) (Graph.row wf s u 11 16 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 12 17 (.bin .mul 2 16) rfl rfl) (Graph.row wf s u 13 18 (.bin .add 15 17) rfl rfl) (Graph.row wf s u 14 19 (.bin .mul 9 14) rfl rfl) (Graph.row wf s u 15 20 (.bin .mul 13 16) rfl rfl) (Graph.row wf s u 16 21 (.bin .add 19 20) rfl rfl) (Graph.row wf s u 17 22 (.lit 0x3fd2000000000000 (9) 32) rfl rfl) (Graph.row wf s u 18 23 (.bin .mul 9 22) rfl rfl) (Graph.row wf s u 19 24 (.lit 0xbfb0000000000000 (-1) 16) rfl rfl) (Graph.row wf s u 20 25 (.bin .mul 13 24) rfl rfl) (Graph.row wf s u 21 26 (.bin .add 23 25) rfl rfl) (Graph.row wf s u 22 27 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 23 28 (.bin .mul 0 27) rfl rfl) (Graph.row wf s u 24 29 (.bin .mul 4 18) rfl rfl) (Graph.row wf s u 25 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 26 31 (.bin .sub 30 26) rfl rfl) (Graph.row wf s u 27 32 (.lit 0x3fcc000000000000 (7) 32) rfl rfl) (Graph.row wf s u 28 33 (.bin .mul 21 32) rfl rfl) (Graph.row wf s u 29 34 (.lit 0x3ff2492492492492 (8) 7) rfl rfl) (Graph.row wf s u 30 35 (.bin .mul 33 34) rfl rfl) (Graph.row wf s u 31 36 (.bin .sub 31 35) rfl rfl) (Graph.row wf s u 32 37 (.lit 0x3fd5805601580560 (128) 381) rfl rfl) (Graph.row wf s u 33 38 (.bin .mul 36 37) rfl rfl) (Graph.row wf s u 34 39 (.bin .mul 32 38) rfl rfl) (Graph.row wf s u 35 40 (.bin .sub 21 39) rfl rfl) (Graph.row wf s u 36 41 (.bin .mul 34 40) rfl rfl) (Graph.row wf s u 37 42 (.bin .add 9 41) rfl rfl) (Graph.row wf s u 38 43 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 39 44 (.bin .mul 38 43) rfl rfl) (Graph.row wf s u 40 45 (.bin .sub 42 44) rfl rfl) (Graph.row wf s u 41 46 (.bin .add 13 41) rfl rfl) (Graph.row wf s u 42 47 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 43 48 (.bin .mul 38 47) rfl rfl) (Graph.row wf s u 44 49 (.bin .sub 46 48) rfl rfl) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl rfl rfl

theorem core1 (s0 s1 s2 u0 u1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex5 : x5 = (-u0))
    (ex6 : x6 = ((3342611764450407:ℤ):ℝ)/((5000000000000000:ℕ):ℝ))
    (ex7 : x7 = (u1 * x6))
    (ex8 : x8 = (s1 * x7))
    (ex9 : x9 = (x5 - x8))
    (ex10 : x10 = ((5166670715717727:ℤ):ℝ)/((10000000000000000:ℕ):ℝ))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (s2 * x11))
    (ex13 : x13 = (x5 - x12))
    (ex14 : x14 = ((3:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex15 : x15 = (s1 * x14))
    (ex16 : x16 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex17 : x17 = (s2 * x16))
    (ex18 : x18 = (x15 + x17))
    (ex19 : x19 = (x9 * x14))
    (ex20 : x20 = (x13 * x16))
    (ex21 : x21 = (x19 + x20))
    (ex22 : x22 = ((9:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex23 : x23 = (x9 * x22))
    (ex24 : x24 = ((-1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex25 : x25 = (x13 * x24))
    (ex26 : x26 = (x23 + x25))
    (ex27 : x27 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = (s0 * x27))
    (ex29 : x29 = (u1 * x18))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (x30 - x26))
    (ex32 : x32 = ((7:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex33 : x33 = (x21 * x32))
    (ex34 : x34 = ((8:ℤ):ℝ)/((7:ℕ):ℝ))
    (ex35 : x35 = (x33 * x34))
    (ex36 : x36 = (x31 - x35))
    (ex37 : x37 = ((128:ℤ):ℝ)/((381:ℕ):ℝ))
    (ex38 : x38 = (x36 * x37))
    (ex39 : x39 = (x32 * x38))
    (ex40 : x40 = (x21 - x39))
    (ex41 : x41 = (x34 * x40))
    (ex42 : x42 = (x9 + x41))
    (ex43 : x43 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = (x38 * x43))
    (ex45 : x45 = (x42 - x44))
    (ex46 : x46 = (x13 + x41))
    (ex47 : x47 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex48 : x48 = (x38 * x47))
    (ex49 : x49 = (x46 - x48))
    (ey0 : y0 = ((3:ℤ):ℝ)/((32:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ey2 : y2 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (x45 * y0))
    (ey4 : y4 = (x49 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (x45 - y5))
    (ey7 : y7 = (x38 * y2))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (u0 + y8))
    (ey10 : y10 = ((3342611764450407:ℤ):ℝ)/((5000000000000000:ℕ):ℝ))
    (ey11 : y11 = (-u1))
    (ey12 : y12 = (y10 * y11))
    (ey13 : y13 = (s1 * y12))
    : y9 = y13 := by
  have h10 : x7 = 3342611764450407/5000000000000000*u1 := by linear_combination ex7 + (u1)*ex6
  have h11 : x8 = 3342611764450407/5000000000000000*s1*u1 := by linear_combination ex8 + (s1)*h10
  have h12 : x9 = -3342611764450407/5000000000000000*s1*u1 - u0 := by linear_combination ex9 + ex5 - h11
  have h13 : x19 = -10027835293351221/160000000000000000*s1*u1 - 3/32*u0 := by linear_combination ex19 + (x14)*h12 + (-3342611764450407/5000000000000000*s1*u1 - u0)*ex14
  have h14 : x11 = 5166670715717727/10000000000000000*u1 := by linear_combination ex11 + (u1)*ex10
  have h15 : x12 = 5166670715717727/10000000000000000*s2*u1 := by linear_combination ex12 + (s2)*h14
  have h16 : x13 = -5166670715717727/10000000000000000*s2*u1 - u0 := by linear_combination ex13 + ex5 - h15
  have h17 : x20 = -5166670715717727/320000000000000000*s2*u1 - 1/32*u0 := by linear_combination ex20 + (x16)*h16 + (-5166670715717727/10000000000000000*s2*u1 - u0)*ex16
  have h18 : x21 = -10027835293351221/160000000000000000*s1*u1 - 5166670715717727/320000000000000000*s2*u1 - 1/8*u0 := by linear_combination ex21 + h13 + h17
  have h19 : x28 = 4*s0 := by linear_combination ex28 + (s0)*ex27
  have h20 : x15 = 3/32*s1 := by linear_combination ex15 + (s1)*ex14
  have h21 : x17 = 1/32*s2 := by linear_combination ex17 + (s2)*ex16
  have h22 : x18 = 3/32*s1 + 1/32*s2 := by linear_combination ex18 + h20 + h21
  have h23 : x29 = 3/32*s1*u1 + 1/32*s2*u1 := by linear_combination ex29 + (u1)*h22
  have h24 : x30 = 4*s0 + 3/32*s1*u1 + 1/32*s2*u1 := by linear_combination ex30 + h19 + h23
  have h25 : x23 = -30083505880053663/160000000000000000*s1*u1 - 9/32*u0 := by linear_combination ex23 + (x22)*h12 + (-3342611764450407/5000000000000000*s1*u1 - u0)*ex22
  have h26 : x25 = 5166670715717727/160000000000000000*s2*u1 + 1/16*u0 := by linear_combination ex25 + (x24)*h16 + (-5166670715717727/10000000000000000*s2*u1 - u0)*ex24
  have h27 : x26 = -30083505880053663/160000000000000000*s1*u1 + 5166670715717727/160000000000000000*s2*u1 - 7/32*u0 := by linear_combination ex26 + h25 + h26
  have h28 : x31 = 4*s0 + 45083505880053663/160000000000000000*s1*u1 - 166670715717727/160000000000000000*s2*u1 + 7/32*u0 := by linear_combination ex31 + h24 - h27
  have h29 : x33 = -70194847053458547/5120000000000000000*s1*u1 - 36166695010024089/10240000000000000000*s2*u1 - 7/256*u0 := by linear_combination ex33 + (x32)*h18 + (-10027835293351221/160000000000000000*s1*u1 - 5166670715717727/320000000000000000*s2*u1 - 1/8*u0)*ex32
  have h30 : x35 = -10027835293351221/640000000000000000*s1*u1 - 5166670715717727/1280000000000000000*s2*u1 - 1/32*u0 := by linear_combination ex35 + (x34)*h29 + (-70194847053458547/5120000000000000000*s1*u1 - 36166695010024089/10240000000000000000*s2*u1 - 7/256*u0)*ex34
  have h31 : x36 = 4*s0 + 190361858813565873/640000000000000000*s1*u1 + 3833304989975911/1280000000000000000*s2*u1 + 1/4*u0 := by linear_combination ex36 + h28 - h30
  have h32 : x38 = 512/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0 := by linear_combination ex38 + (x37)*h31 + (4*s0 + 190361858813565873/640000000000000000*s1*u1 + 3833304989975911/1280000000000000000*s2*u1 + 1/4*u0)*ex37
  have h33 : x39 = 112/381*s0 + 444177670564987037/20320000000000000000*s1*u1 + 26833134929831377/121920000000000000000*s2*u1 + 7/381*u0 := by linear_combination ex39 + (x38)*ex32 + (7/32)*h32
  have h34 : x40 = -112/381*s0 - 214714094102574013/2540000000000000000*s1*u1 - 498833669404571341/30480000000000000000*s2*u1 - 437/3048*u0 := by linear_combination ex40 + h18 - h33
  have h35 : x41 = -128/381*s0 - 214714094102574013/2222500000000000000*s1*u1 - 498833669404571341/26670000000000000000*s2*u1 - 437/2667*u0 := by linear_combination ex41 + (x40)*ex34 + (8/7)*h34
  have h36 : x42 = -128/381*s0 - 3401010046801559849/4445000000000000000*s1*u1 - 498833669404571341/26670000000000000000*s2*u1 - 3104/2667*u0 := by linear_combination ex42 + h12 + h35
  have h37 : x44 = 512/127*s0 + 190361858813565873/635000000000000000*s1*u1 + 3833304989975911/1270000000000000000*s2*u1 + 32/127*u0 := by linear_combination ex44 + (x43)*h32 + (512/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0)*ex43
  have h38 : x45 = -1664/381*s0 - 3698080514450407/3472656250000000*s1*u1 - 9052079284282273/416718750000000000*s2*u1 - 3776/2667*u0 := by linear_combination ex45 + h36 - h37
  have h39 : y3 = -52/127*s0 - 11094241543351221/111125000000000000*s1*u1 - 9052079284282273/4445000000000000000*s2*u1 - 118/889*u0 := by linear_combination ey3 + (y0)*h38 + (-1664/381*s0 - 3698080514450407/3472656250000000*s1*u1 - 9052079284282273/416718750000000000*s2*u1 - 3776/2667*u0)*ey0
  have h40 : x46 = -128/381*s0 - 214714094102574013/2222500000000000000*s1*u1 - 57113377872894997/106680000000000000*s2*u1 - 3104/2667*u0 := by linear_combination ex46 + h16 + h35
  have h41 : x48 = -1024/381*s0 - 63453952937855291/317500000000000000*s1*u1 - 3833304989975911/1905000000000000000*s2*u1 - 64/381*u0 := by linear_combination ex48 + (x47)*h32 + (512/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0)*ex47
  have h42 : x49 = 896/381*s0 + 7170736764450407/69453125000000000*s1*u1 - 444521193698877703/833437500000000000*s2*u1 - 2656/2667*u0 := by linear_combination ex49 + h40 - h41
  have h43 : y4 = 28/381*s0 + 7170736764450407/2222500000000000000*s1*u1 - 444521193698877703/26670000000000000000*s2*u1 - 83/2667*u0 := by linear_combination ey4 + (y1)*h42 + (896/381*s0 + 7170736764450407/69453125000000000*s1*u1 - 444521193698877703/833437500000000000*s2*u1 - 2656/2667*u0)*ey1
  have h44 : y5 = -128/381*s0 - 214714094102574013/2222500000000000000*s1*u1 - 498833669404571341/26670000000000000000*s2*u1 - 437/2667*u0 := by linear_combination ey5 + h39 + h43
  have h45 : y6 = -512/127*s0 - 307436776449383781/317500000000000000*s1*u1 - 3833304989975911/1270000000000000000*s2*u1 - 159/127*u0 := by linear_combination ey6 + h38 - h44
  have h46 : y12 = -3342611764450407/5000000000000000*u1 := by linear_combination ey12 + (y11)*ey10 + (3342611764450407/5000000000000000)*ey11
  have h47 : y7 = 512/127*s0 + 190361858813565873/635000000000000000*s1*u1 + 3833304989975911/1270000000000000000*s2*u1 + 32/127*u0 := by linear_combination ey7 + (y2)*h32 + (512/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0)*ey2
  have h48 : y8 = -3342611764450407/5000000000000000*s1*u1 - u0 := by linear_combination ey8 + h45 + h47
  have h49 : y9 = -3342611764450407/5000000000000000*s1*u1 := by linear_combination ey9 + h48
  have h50 : y13 = -3342611764450407/5000000000000000*s1*u1 := by linear_combination ey13 + (s1)*h46
  have h51 : y9 = y13 := by linear_combination h49 - h50
  exact h51

/-- tank 1 relative acceleration balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((u 0) + (((n 1) - (((n 1) * (3/32:ℝ)) + ((n 2) * (1/32:ℝ)))) + ((n 0) * (3:ℝ)))) = ((s 1) * ((3342611764450407/5000000000000000:ℝ) * (-(u 1))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 4 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (3/32:ℝ) (1/32:ℝ) (3:ℝ) _ _ _ _ _ _ _ (3342611764450407/5000000000000000:ℝ) _ _ _ (Graph.row wf s u 0 5 (.una .neg 3) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x3fe56488fd49da14 (3342611764450407) 5000000000000000) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 4 6) rfl rfl) (Graph.row wf s u 3 8 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .sub 5 8) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x3fe0888961ea4472 (5166670715717727) 10000000000000000) rfl rfl) (Graph.row wf s u 6 11 (.bin .mul 4 10) rfl rfl) (Graph.row wf s u 7 12 (.bin .mul 2 11) rfl rfl) (Graph.row wf s u 8 13 (.bin .sub 5 12) rfl rfl) (Graph.row wf s u 9 14 (.lit 0x3fb8000000000000 (3) 32) rfl rfl) (Graph.row wf s u 10 15 (.bin .mul 1 14) rfl rfl) (Graph.row wf s u 11 16 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 12 17 (.bin .mul 2 16) rfl rfl) (Graph.row wf s u 13 18 (.bin .add 15 17) rfl rfl) (Graph.row wf s u 14 19 (.bin .mul 9 14) rfl rfl) (Graph.row wf s u 15 20 (.bin .mul 13 16) rfl rfl) (Graph.row wf s u 16 21 (.bin .add 19 20) rfl rfl) (Graph.row wf s u 17 22 (.lit 0x3fd2000000000000 (9) 32) rfl rfl) (Graph.row wf s u 18 23 (.bin .mul 9 22) rfl rfl) (Graph.row wf s u 19 24 (.lit 0xbfb0000000000000 (-1) 16) rfl rfl) (Graph.row wf s u 20 25 (.bin .mul 13 24) rfl rfl) (Graph.row wf s u 21 26 (.bin .add 23 25) rfl rfl) (Graph.row wf s u 22 27 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 23 28 (.bin .mul 0 27) rfl rfl) (Graph.row wf s u 24 29 (.bin .mul 4 18) rfl rfl) (Graph.row wf s u 25 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 26 31 (.bin .sub 30 26) rfl rfl) (Graph.row wf s u 27 32 (.lit 0x3fcc000000000000 (7) 32) rfl rfl) (Graph.row wf s u 28 33 (.bin .mul 21 32) rfl rfl) (Graph.row wf s u 29 34 (.lit 0x3ff2492492492492 (8) 7) rfl rfl) (Graph.row wf s u 30 35 (.bin .mul 33 34) rfl rfl) (Graph.row wf s u 31 36 (.bin .sub 31 35) rfl rfl) (Graph.row wf s u 32 37 (.lit 0x3fd5805601580560 (128) 381) rfl rfl) (Graph.row wf s u 33 38 (.bin .mul 36 37) rfl rfl) (Graph.row wf s u 34 39 (.bin .mul 32 38) rfl rfl) (Graph.row wf s u 35 40 (.bin .sub 21 39) rfl rfl) (Graph.row wf s u 36 41 (.bin .mul 34 40) rfl rfl) (Graph.row wf s u 37 42 (.bin .add 9 41) rfl rfl) (Graph.row wf s u 38 43 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 39 44 (.bin .mul 38 43) rfl rfl) (Graph.row wf s u 40 45 (.bin .sub 42 44) rfl rfl) (Graph.row wf s u 41 46 (.bin .add 13 41) rfl rfl) (Graph.row wf s u 42 47 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 43 48 (.bin .mul 38 47) rfl rfl) (Graph.row wf s u 44 49 (.bin .sub 46 48) rfl rfl) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl

theorem core2 (s0 s1 s2 u0 u1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex5 : x5 = (-u0))
    (ex6 : x6 = ((3342611764450407:ℤ):ℝ)/((5000000000000000:ℕ):ℝ))
    (ex7 : x7 = (u1 * x6))
    (ex8 : x8 = (s1 * x7))
    (ex9 : x9 = (x5 - x8))
    (ex10 : x10 = ((5166670715717727:ℤ):ℝ)/((10000000000000000:ℕ):ℝ))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (s2 * x11))
    (ex13 : x13 = (x5 - x12))
    (ex14 : x14 = ((3:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex15 : x15 = (s1 * x14))
    (ex16 : x16 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex17 : x17 = (s2 * x16))
    (ex18 : x18 = (x15 + x17))
    (ex19 : x19 = (x9 * x14))
    (ex20 : x20 = (x13 * x16))
    (ex21 : x21 = (x19 + x20))
    (ex22 : x22 = ((9:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex23 : x23 = (x9 * x22))
    (ex24 : x24 = ((-1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex25 : x25 = (x13 * x24))
    (ex26 : x26 = (x23 + x25))
    (ex27 : x27 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = (s0 * x27))
    (ex29 : x29 = (u1 * x18))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (x30 - x26))
    (ex32 : x32 = ((7:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex33 : x33 = (x21 * x32))
    (ex34 : x34 = ((8:ℤ):ℝ)/((7:ℕ):ℝ))
    (ex35 : x35 = (x33 * x34))
    (ex36 : x36 = (x31 - x35))
    (ex37 : x37 = ((128:ℤ):ℝ)/((381:ℕ):ℝ))
    (ex38 : x38 = (x36 * x37))
    (ex39 : x39 = (x32 * x38))
    (ex40 : x40 = (x21 - x39))
    (ex41 : x41 = (x34 * x40))
    (ex42 : x42 = (x9 + x41))
    (ex43 : x43 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = (x38 * x43))
    (ex45 : x45 = (x42 - x44))
    (ex46 : x46 = (x13 + x41))
    (ex47 : x47 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex48 : x48 = (x38 * x47))
    (ex49 : x49 = (x46 - x48))
    (ey0 : y0 = ((3:ℤ):ℝ)/((32:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ey2 : y2 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (x45 * y0))
    (ey4 : y4 = (x49 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (x49 - y5))
    (ey7 : y7 = (x38 * y2))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (u0 + y8))
    (ey10 : y10 = ((5166670715717727:ℤ):ℝ)/((10000000000000000:ℕ):ℝ))
    (ey11 : y11 = (-u1))
    (ey12 : y12 = (y10 * y11))
    (ey13 : y13 = (s2 * y12))
    : y9 = y13 := by
  have h10 : x11 = 5166670715717727/10000000000000000*u1 := by linear_combination ex11 + (u1)*ex10
  have h11 : x12 = 5166670715717727/10000000000000000*s2*u1 := by linear_combination ex12 + (s2)*h10
  have h12 : x13 = -5166670715717727/10000000000000000*s2*u1 - u0 := by linear_combination ex13 + ex5 - h11
  have h13 : x7 = 3342611764450407/5000000000000000*u1 := by linear_combination ex7 + (u1)*ex6
  have h14 : x8 = 3342611764450407/5000000000000000*s1*u1 := by linear_combination ex8 + (s1)*h13
  have h15 : x9 = -3342611764450407/5000000000000000*s1*u1 - u0 := by linear_combination ex9 + ex5 - h14
  have h16 : x19 = -10027835293351221/160000000000000000*s1*u1 - 3/32*u0 := by linear_combination ex19 + (x14)*h15 + (-3342611764450407/5000000000000000*s1*u1 - u0)*ex14
  have h17 : x20 = -5166670715717727/320000000000000000*s2*u1 - 1/32*u0 := by linear_combination ex20 + (x16)*h12 + (-5166670715717727/10000000000000000*s2*u1 - u0)*ex16
  have h18 : x21 = -10027835293351221/160000000000000000*s1*u1 - 5166670715717727/320000000000000000*s2*u1 - 1/8*u0 := by linear_combination ex21 + h16 + h17
  have h19 : x28 = 4*s0 := by linear_combination ex28 + (s0)*ex27
  have h20 : x15 = 3/32*s1 := by linear_combination ex15 + (s1)*ex14
  have h21 : x17 = 1/32*s2 := by linear_combination ex17 + (s2)*ex16
  have h22 : x18 = 3/32*s1 + 1/32*s2 := by linear_combination ex18 + h20 + h21
  have h23 : x29 = 3/32*s1*u1 + 1/32*s2*u1 := by linear_combination ex29 + (u1)*h22
  have h24 : x30 = 4*s0 + 3/32*s1*u1 + 1/32*s2*u1 := by linear_combination ex30 + h19 + h23
  have h25 : x23 = -30083505880053663/160000000000000000*s1*u1 - 9/32*u0 := by linear_combination ex23 + (x22)*h15 + (-3342611764450407/5000000000000000*s1*u1 - u0)*ex22
  have h26 : x25 = 5166670715717727/160000000000000000*s2*u1 + 1/16*u0 := by linear_combination ex25 + (x24)*h12 + (-5166670715717727/10000000000000000*s2*u1 - u0)*ex24
  have h27 : x26 = -30083505880053663/160000000000000000*s1*u1 + 5166670715717727/160000000000000000*s2*u1 - 7/32*u0 := by linear_combination ex26 + h25 + h26
  have h28 : x31 = 4*s0 + 45083505880053663/160000000000000000*s1*u1 - 166670715717727/160000000000000000*s2*u1 + 7/32*u0 := by linear_combination ex31 + h24 - h27
  have h29 : x33 = -70194847053458547/5120000000000000000*s1*u1 - 36166695010024089/10240000000000000000*s2*u1 - 7/256*u0 := by linear_combination ex33 + (x32)*h18 + (-10027835293351221/160000000000000000*s1*u1 - 5166670715717727/320000000000000000*s2*u1 - 1/8*u0)*ex32
  have h30 : x35 = -10027835293351221/640000000000000000*s1*u1 - 5166670715717727/1280000000000000000*s2*u1 - 1/32*u0 := by linear_combination ex35 + (x34)*h29 + (-70194847053458547/5120000000000000000*s1*u1 - 36166695010024089/10240000000000000000*s2*u1 - 7/256*u0)*ex34
  have h31 : x36 = 4*s0 + 190361858813565873/640000000000000000*s1*u1 + 3833304989975911/1280000000000000000*s2*u1 + 1/4*u0 := by linear_combination ex36 + h28 - h30
  have h32 : x38 = 512/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0 := by linear_combination ex38 + (x37)*h31 + (4*s0 + 190361858813565873/640000000000000000*s1*u1 + 3833304989975911/1280000000000000000*s2*u1 + 1/4*u0)*ex37
  have h33 : x39 = 112/381*s0 + 444177670564987037/20320000000000000000*s1*u1 + 26833134929831377/121920000000000000000*s2*u1 + 7/381*u0 := by linear_combination ex39 + (x38)*ex32 + (7/32)*h32
  have h34 : x40 = -112/381*s0 - 214714094102574013/2540000000000000000*s1*u1 - 498833669404571341/30480000000000000000*s2*u1 - 437/3048*u0 := by linear_combination ex40 + h18 - h33
  have h35 : x41 = -128/381*s0 - 214714094102574013/2222500000000000000*s1*u1 - 498833669404571341/26670000000000000000*s2*u1 - 437/2667*u0 := by linear_combination ex41 + (x40)*ex34 + (8/7)*h34
  have h36 : x46 = -128/381*s0 - 214714094102574013/2222500000000000000*s1*u1 - 57113377872894997/106680000000000000*s2*u1 - 3104/2667*u0 := by linear_combination ex46 + h12 + h35
  have h37 : x48 = -1024/381*s0 - 63453952937855291/317500000000000000*s1*u1 - 3833304989975911/1905000000000000000*s2*u1 - 64/381*u0 := by linear_combination ex48 + (x47)*h32 + (512/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0)*ex47
  have h38 : x49 = 896/381*s0 + 7170736764450407/69453125000000000*s1*u1 - 444521193698877703/833437500000000000*s2*u1 - 2656/2667*u0 := by linear_combination ex49 + h36 - h37
  have h39 : x42 = -128/381*s0 - 3401010046801559849/4445000000000000000*s1*u1 - 498833669404571341/26670000000000000000*s2*u1 - 3104/2667*u0 := by linear_combination ex42 + h15 + h35
  have h40 : x44 = 512/127*s0 + 190361858813565873/635000000000000000*s1*u1 + 3833304989975911/1270000000000000000*s2*u1 + 32/127*u0 := by linear_combination ex44 + (x43)*h32 + (512/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0)*ex43
  have h41 : x45 = -1664/381*s0 - 3698080514450407/3472656250000000*s1*u1 - 9052079284282273/416718750000000000*s2*u1 - 3776/2667*u0 := by linear_combination ex45 + h39 - h40
  have h42 : y3 = -52/127*s0 - 11094241543351221/111125000000000000*s1*u1 - 9052079284282273/4445000000000000000*s2*u1 - 118/889*u0 := by linear_combination ey3 + (y0)*h41 + (-1664/381*s0 - 3698080514450407/3472656250000000*s1*u1 - 9052079284282273/416718750000000000*s2*u1 - 3776/2667*u0)*ey0
  have h43 : y4 = 28/381*s0 + 7170736764450407/2222500000000000000*s1*u1 - 444521193698877703/26670000000000000000*s2*u1 - 83/2667*u0 := by linear_combination ey4 + (y1)*h38 + (896/381*s0 + 7170736764450407/69453125000000000*s1*u1 - 444521193698877703/833437500000000000*s2*u1 - 2656/2667*u0)*ey1
  have h44 : y5 = -128/381*s0 - 214714094102574013/2222500000000000000*s1*u1 - 498833669404571341/26670000000000000000*s2*u1 - 437/2667*u0 := by linear_combination ey5 + h42 + h43
  have h45 : y6 = 1024/381*s0 + 63453952937855291/317500000000000000*s1*u1 - 392166986541700433/762000000000000000*s2*u1 - 317/381*u0 := by linear_combination ey6 + h38 - h44
  have h46 : y12 = -5166670715717727/10000000000000000*u1 := by linear_combination ey12 + (y11)*ey10 + (5166670715717727/10000000000000000)*ey11
  have h47 : y7 = -1024/381*s0 - 63453952937855291/317500000000000000*s1*u1 - 3833304989975911/1905000000000000000*s2*u1 - 64/381*u0 := by linear_combination ey7 + (y2)*h32 + (512/381*s0 + 63453952937855291/635000000000000000*s1*u1 + 3833304989975911/3810000000000000000*s2*u1 + 32/381*u0)*ey2
  have h48 : y8 = -5166670715717727/10000000000000000*s2*u1 - u0 := by linear_combination ey8 + h45 + h47
  have h49 : y9 = -5166670715717727/10000000000000000*s2*u1 := by linear_combination ey9 + h48
  have h50 : y13 = -5166670715717727/10000000000000000*s2*u1 := by linear_combination ey13 + (s2)*h46
  have h51 : y9 = y13 := by linear_combination h49 - h50
  exact h51

/-- tank 2 relative acceleration balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((u 0) + (((n 2) - (((n 1) * (3/32:ℝ)) + ((n 2) * (1/32:ℝ)))) + ((n 0) * (-2:ℝ)))) = ((s 2) * ((5166670715717727/10000000000000000:ℝ) * (-(u 1))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 1 4 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (3/32:ℝ) (1/32:ℝ) (-2:ℝ) _ _ _ _ _ _ _ (5166670715717727/10000000000000000:ℝ) _ _ _ (Graph.row wf s u 0 5 (.una .neg 3) rfl rfl) (Graph.row wf s u 1 6 (.lit 0x3fe56488fd49da14 (3342611764450407) 5000000000000000) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 4 6) rfl rfl) (Graph.row wf s u 3 8 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 4 9 (.bin .sub 5 8) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x3fe0888961ea4472 (5166670715717727) 10000000000000000) rfl rfl) (Graph.row wf s u 6 11 (.bin .mul 4 10) rfl rfl) (Graph.row wf s u 7 12 (.bin .mul 2 11) rfl rfl) (Graph.row wf s u 8 13 (.bin .sub 5 12) rfl rfl) (Graph.row wf s u 9 14 (.lit 0x3fb8000000000000 (3) 32) rfl rfl) (Graph.row wf s u 10 15 (.bin .mul 1 14) rfl rfl) (Graph.row wf s u 11 16 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 12 17 (.bin .mul 2 16) rfl rfl) (Graph.row wf s u 13 18 (.bin .add 15 17) rfl rfl) (Graph.row wf s u 14 19 (.bin .mul 9 14) rfl rfl) (Graph.row wf s u 15 20 (.bin .mul 13 16) rfl rfl) (Graph.row wf s u 16 21 (.bin .add 19 20) rfl rfl) (Graph.row wf s u 17 22 (.lit 0x3fd2000000000000 (9) 32) rfl rfl) (Graph.row wf s u 18 23 (.bin .mul 9 22) rfl rfl) (Graph.row wf s u 19 24 (.lit 0xbfb0000000000000 (-1) 16) rfl rfl) (Graph.row wf s u 20 25 (.bin .mul 13 24) rfl rfl) (Graph.row wf s u 21 26 (.bin .add 23 25) rfl rfl) (Graph.row wf s u 22 27 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 23 28 (.bin .mul 0 27) rfl rfl) (Graph.row wf s u 24 29 (.bin .mul 4 18) rfl rfl) (Graph.row wf s u 25 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 26 31 (.bin .sub 30 26) rfl rfl) (Graph.row wf s u 27 32 (.lit 0x3fcc000000000000 (7) 32) rfl rfl) (Graph.row wf s u 28 33 (.bin .mul 21 32) rfl rfl) (Graph.row wf s u 29 34 (.lit 0x3ff2492492492492 (8) 7) rfl rfl) (Graph.row wf s u 30 35 (.bin .mul 33 34) rfl rfl) (Graph.row wf s u 31 36 (.bin .sub 31 35) rfl rfl) (Graph.row wf s u 32 37 (.lit 0x3fd5805601580560 (128) 381) rfl rfl) (Graph.row wf s u 33 38 (.bin .mul 36 37) rfl rfl) (Graph.row wf s u 34 39 (.bin .mul 32 38) rfl rfl) (Graph.row wf s u 35 40 (.bin .sub 21 39) rfl rfl) (Graph.row wf s u 36 41 (.bin .mul 34 40) rfl rfl) (Graph.row wf s u 37 42 (.bin .add 9 41) rfl rfl) (Graph.row wf s u 38 43 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 39 44 (.bin .mul 38 43) rfl rfl) (Graph.row wf s u 40 45 (.bin .sub 42 44) rfl rfl) (Graph.row wf s u 41 46 (.bin .add 13 41) rfl rfl) (Graph.row wf s u 42 47 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 43 48 (.bin .mul 38 47) rfl rfl) (Graph.row wf s u 44 49 (.bin .sub 46 48) rfl rfl) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 5 52])
def gStep : StepCert := ⟨100, gPlan, [(0, 904793, 69), (1, 390825, 65), (2, 601509, 66)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(904793, 69), (390825, 65), (601509, 66)], [], 1, [(904793, 69), (390825, 65), (601509, 66)], []⟩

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
def stepSource : Source := ⟨3, 2, 0, [
    .state 0,
    .state 1,
    .state 2,
    .inp 0,
    .inp 1,
    .una .neg 3,
    .lit 0x3fe56488fd49da14 (3342611764450407) 5000000000000000,
    .bin .mul 4 6,
    .bin .mul 1 7,
    .bin .sub 5 8,
    .lit 0x3fe0888961ea4472 (5166670715717727) 10000000000000000,
    .bin .mul 4 10,
    .bin .mul 2 11,
    .bin .sub 5 12,
    .lit 0x3fb8000000000000 (3) 32,
    .bin .mul 1 14,
    .lit 0x3fa0000000000000 (1) 32,
    .bin .mul 2 16,
    .bin .add 15 17,
    .bin .mul 9 14,
    .bin .mul 13 16,
    .bin .add 19 20,
    .lit 0x3fd2000000000000 (9) 32,
    .bin .mul 9 22,
    .lit 0xbfb0000000000000 (-1) 16,
    .bin .mul 13 24,
    .bin .add 23 25,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 0 27,
    .bin .mul 4 18,
    .bin .add 28 29,
    .bin .sub 30 26,
    .lit 0x3fcc000000000000 (7) 32,
    .bin .mul 21 32,
    .lit 0x3ff2492492492492 (8) 7,
    .bin .mul 33 34,
    .bin .sub 31 35,
    .lit 0x3fd5805601580560 (128) 381,
    .bin .mul 36 37,
    .bin .mul 32 38,
    .bin .sub 21 39,
    .bin .mul 34 40,
    .bin .add 9 41,
    .lit 0x4008000000000000 (3) 1,
    .bin .mul 38 43,
    .bin .sub 42 44,
    .bin .add 13 41,
    .lit 0xc000000000000000 (-2) 1,
    .bin .mul 38 47,
    .bin .sub 46 48,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0xbfc0000000000000 (-1) 8,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x403e000000000000 (30) 1],
  [38, 45, 49], [⟨.ge, 0, 50⟩, ⟨.le, 0, 51⟩, ⟨.ge, 1, 52⟩, ⟨.le, 1, 53⟩, ⟨.ge, 2, 52⟩, ⟨.le, 2, 53⟩, ⟨.ge, 3, 54⟩, ⟨.le, 3, 27⟩, ⟨.ge, 4, 55⟩, ⟨.le, 4, 56⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
