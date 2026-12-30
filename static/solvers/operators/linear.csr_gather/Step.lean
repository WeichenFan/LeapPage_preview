import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨6, 16, [
    .bin .mul 0 6,
    .bin .mul 1 7,
    .bin .add 22 23,
    .bin .mul 2 8,
    .bin .add 24 25,
    .bin .mul 1 9,
    .bin .add 26 27,
    .bin .mul 0 10,
    .bin .mul 4 11,
    .bin .add 29 30,
    .bin .mul 3 12,
    .bin .add 31 32,
    .bin .mul 5 13,
    .bin .mul 2 14,
    .bin .add 34 35,
    .bin .mul 4 15,
    .bin .mul 0 16,
    .bin .add 37 38,
    .bin .mul 3 17,
    .bin .add 39 40,
    .bin .mul 5 18,
    .bin .add 41 42,
    .bin .mul 1 19,
    .bin .mul 3 20,
    .bin .mul 2 21,
    .bin .add 45 46,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4],
  [28, 33, 36, 43, 44, 47], [⟨.ge, 0, 48⟩, ⟨.le, 0, 49⟩, ⟨.ge, 1, 48⟩, ⟨.le, 1, 49⟩, ⟨.ge, 2, 48⟩, ⟨.le, 2, 49⟩, ⟨.ge, 3, 48⟩, ⟨.le, 3, 49⟩, ⟨.ge, 4, 48⟩, ⟨.le, 4, 49⟩, ⟨.ge, 5, 48⟩, ⟨.le, 5, 49⟩, ⟨.ge, 6, 50⟩, ⟨.le, 6, 51⟩, ⟨.ge, 7, 50⟩, ⟨.le, 7, 51⟩, ⟨.ge, 8, 50⟩, ⟨.le, 8, 51⟩, ⟨.ge, 9, 50⟩, ⟨.le, 9, 51⟩, ⟨.ge, 10, 50⟩, ⟨.le, 10, 51⟩, ⟨.ge, 11, 50⟩, ⟨.le, 11, 51⟩, ⟨.ge, 12, 50⟩, ⟨.le, 12, 51⟩, ⟨.ge, 13, 50⟩, ⟨.le, 13, 51⟩, ⟨.ge, 14, 50⟩, ⟨.le, 14, 51⟩, ⟨.ge, 15, 50⟩, ⟨.le, 15, 51⟩, ⟨.ge, 16, 50⟩, ⟨.le, 16, 51⟩, ⟨.ge, 17, 50⟩, ⟨.le, 17, 51⟩, ⟨.ge, 18, 50⟩, ⟨.le, 18, 51⟩, ⟨.ge, 19, 50⟩, ⟨.le, 19, 51⟩, ⟨.ge, 20, 50⟩, ⟨.le, 20, 51⟩, ⟨.ge, 21, 50⟩, ⟨.le, 21, 51⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 203, 247, 50, [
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
    .madw 7 1 48 5,
    .ldF 241 7 0,
    .ldF 242 7 8,
    .ldF 243 7 16,
    .ldF 244 7 24,
    .ldF 245 7 32,
    .ldF 246 7 40,
    .cvta 15 2,
    .madw 17 1 128 15,
    .ldF 47 17 0,
    .ldF 48 17 8,
    .ldF 49 17 16,
    .ldF 50 17 24,
    .ldF 51 17 32,
    .ldF 52 17 40,
    .ldF 53 17 48,
    .ldF 54 17 56,
    .ldF 55 17 64,
    .ldF 56 17 72,
    .ldF 57 17 80,
    .ldF 58 17 88,
    .ldF 59 17 96,
    .ldF 60 17 104,
    .ldF 61 17 112,
    .ldF 62 17 120,
    .immF 124 13821547256400052224,
    .bit .ge 15 47 124,
    .imm32 202 1,
    .and32 16 202 15,
    .immF 126 4598175219545276416,
    .bit .le 19 47 126,
    .and32 20 16 19,
    .bit .ge 23 48 124,
    .and32 24 20 23,
    .bit .le 27 48 126,
    .and32 28 24 27,
    .bit .ge 31 49 124,
    .and32 32 28 31,
    .bit .le 35 49 126,
    .and32 36 32 35,
    .bit .ge 39 50 124,
    .and32 40 36 39,
    .bit .le 43 50 126,
    .and32 44 40 43,
    .bit .ge 47 51 124,
    .and32 48 44 47,
    .bit .le 51 51 126,
    .and32 52 48 51,
    .bit .ge 55 52 124,
    .and32 56 52 55,
    .bit .le 59 52 126,
    .and32 60 56 59,
    .bit .ge 63 53 124,
    .and32 64 60 63,
    .bit .le 67 53 126,
    .and32 68 64 67,
    .bit .ge 71 54 124,
    .and32 72 68 71,
    .bit .le 75 54 126,
    .and32 76 72 75,
    .bit .ge 79 55 124,
    .and32 80 76 79,
    .bit .le 83 55 126,
    .and32 84 80 83,
    .bit .ge 87 56 124,
    .and32 88 84 87,
    .bit .le 91 56 126,
    .and32 92 88 91,
    .bit .ge 95 57 124,
    .and32 96 92 95,
    .bit .le 99 57 126,
    .and32 100 96 99,
    .bit .ge 103 58 124,
    .and32 104 100 103,
    .bit .le 107 58 126,
    .and32 108 104 107,
    .bit .ge 111 59 124,
    .and32 112 108 111,
    .bit .le 115 59 126,
    .and32 116 112 115,
    .bit .ge 119 60 124,
    .and32 120 116 119,
    .bit .le 123 60 126,
    .and32 124 120 123,
    .bit .ge 127 61 124,
    .and32 128 124 127,
    .bit .le 131 61 126,
    .and32 132 128 131,
    .bit .ge 135 62 124,
    .and32 136 132 135,
    .bit .le 139 62 126,
    .and32 140 136 139,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 202 1,
    .imm32 200 0,
    .movF 235 246,
    .movF 236 245,
    .movF 237 244,
    .movF 238 243,
    .movF 239 242,
    .movF 240 241], .next⟩,
  ⟨some 3, true, [
    .and32 146 202 140,
    .bin .mul 127 240 47,
    .bin .mul 130 239 48,
    .bin .add 133 127 130,
    .bin .mul 136 238 49,
    .bin .add 139 133 136,
    .bin .mul 142 239 50,
    .bin .add 241 139 142,
    .bin .mul 148 240 51,
    .bin .mul 151 236 52,
    .bin .add 154 148 151,
    .bin .mul 157 237 53,
    .bin .add 242 154 157,
    .bin .mul 163 235 54,
    .bin .mul 166 238 55,
    .bin .add 243 163 166,
    .bin .mul 172 236 56,
    .bin .mul 175 240 57,
    .bin .add 178 172 175,
    .bin .mul 181 237 58,
    .bin .add 184 178 181,
    .bin .mul 187 235 59,
    .bin .add 244 184 187,
    .bin .mul 245 239 60,
    .bin .mul 196 237 61,
    .bin .mul 199 238 62,
    .bin .add 246 196 199,
    .immF 226 13839561654909534208,
    .bit .ge 149 240 226,
    .and32 150 146 149,
    .immF 228 4616189618054758400,
    .bit .le 153 240 228,
    .and32 154 150 153,
    .bit .ge 157 239 226,
    .and32 158 154 157,
    .bit .le 161 239 228,
    .and32 162 158 161,
    .bit .ge 165 238 226,
    .and32 166 162 165,
    .bit .le 169 238 228,
    .and32 170 166 169,
    .bit .ge 173 237 226,
    .and32 174 170 173,
    .bit .le 177 237 228,
    .and32 178 174 177,
    .bit .ge 181 236 226,
    .and32 182 178 181,
    .bit .le 185 236 228,
    .and32 186 182 185,
    .bit .ge 189 235 226,
    .and32 190 186 189,
    .bit .le 193 235 228,
    .and32 202 190 193,
    .add32 200 200 1,
    .setpR .lt 3 200 8,
    .movF 235 246,
    .movF 236 245,
    .movF 237 244,
    .movF 238 243,
    .movF 239 242,
    .movF 240 241], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 35 3,
    .madw 37 1 48 35,
    .cvta 39 4,
    .madw 41 1 4 39,
    .stF 37 0 241,
    .stF 37 8 242,
    .stF 37 16 243,
    .stF 37 24 244,
    .stF 37 32 245,
    .stF 37 40 246,
    .st32 41 0 202], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 48, 49, 50, 51],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 0, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 0, 12, 0, 0, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 42, 0, 43, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(240, (.val 0)), (47, (.val 6)), (239, (.val 1)), (48, (.val 7)), (238, (.val 2)), (49, (.val 8)), (50, (.val 9)), (51, (.val 10)), (236, (.val 4)), (52, (.val 11)), (237, (.val 3)), (53, (.val 12)), (235, (.val 5)), (54, (.val 13)), (55, (.val 14)), (56, (.val 15)), (57, (.val 16)), (58, (.val 17)), (59, (.val 18)), (60, (.val 19)), (61, (.val 20)), (62, (.val 21))], [(202, (.flg true 0)), (140, (.flg false 17592186040320)), (200, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(241, (.val 0)), (242, (.val 1)), (243, (.val 2)), (244, (.val 3)), (245, (.val 4)), (246, (.val 5))], [(1, .env), (202, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 s3 s4 s5 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 : ℝ)
    (ex22 : x22 = (s0 * u0))
    (ex23 : x23 = (s1 * u1))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (s2 * u2))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (s1 * u3))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (s0 * u4))
    (ex30 : x30 = (s4 * u5))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (s3 * u6))
    (ex33 : x33 = (x31 + x32))
    (ex34 : x34 = (s5 * u7))
    (ex35 : x35 = (s2 * u8))
    (ex36 : x36 = (x34 + x35))
    (ex37 : x37 = (s4 * u9))
    (ex38 : x38 = (s0 * u10))
    (ex39 : x39 = (x37 + x38))
    (ex40 : x40 = (s3 * u11))
    (ex41 : x41 = (x39 + x40))
    (ex42 : x42 = (s5 * u12))
    (ex43 : x43 = (x41 + x42))
    (ex44 : x44 = (s1 * u13))
    (ex45 : x45 = (s3 * u14))
    (ex46 : x46 = (s2 * u15))
    (ex47 : x47 = (x45 + x46))
    (ey0 : y0 = (x28 + x33))
    (ey1 : y1 = (x36 + y0))
    (ey2 : y2 = (x43 + y1))
    (ey3 : y3 = (x44 + y2))
    (ey4 : y4 = (x47 + y3))
    (ey5 : y5 = (u1 + u3))
    (ey6 : y6 = (u0 + u4))
    (ey7 : y7 = (u2 + u8))
    (ey8 : y8 = (u5 + u9))
    (ey9 : y9 = (u10 + y6))
    (ey10 : y10 = (u6 + u11))
    (ey11 : y11 = (u7 + u12))
    (ey12 : y12 = (u13 + y5))
    (ey13 : y13 = (u14 + y10))
    (ey14 : y14 = (u15 + y7))
    (ey15 : y15 = (s0 * y9))
    (ey16 : y16 = (s1 * y12))
    (ey17 : y17 = (y15 + y16))
    (ey18 : y18 = (s2 * y14))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (s3 * y13))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (s4 * y8))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (s5 * y11))
    (ey25 : y25 = (y23 + y24))
    : y4 = y25 := by
  have h44 : x24 = s0*u0 + s1*u1 := by linear_combination ex24 + ex22 + ex23
  have h45 : x26 = s0*u0 + s1*u1 + s2*u2 := by linear_combination ex26 + h44 + ex25
  have h46 : x28 = s0*u0 + s1*u1 + s1*u3 + s2*u2 := by linear_combination ex28 + h45 + ex27
  have h47 : x31 = s0*u4 + s4*u5 := by linear_combination ex31 + ex29 + ex30
  have h48 : x33 = s0*u4 + s3*u6 + s4*u5 := by linear_combination ex33 + h47 + ex32
  have h49 : x36 = s2*u8 + s5*u7 := by linear_combination ex36 + ex34 + ex35
  have h50 : x39 = s0*u10 + s4*u9 := by linear_combination ex39 + ex37 + ex38
  have h51 : x41 = s0*u10 + s3*u11 + s4*u9 := by linear_combination ex41 + h50 + ex40
  have h52 : x43 = s0*u10 + s3*u11 + s4*u9 + s5*u12 := by linear_combination ex43 + h51 + ex42
  have h53 : x47 = s2*u15 + s3*u14 := by linear_combination ex47 + ex45 + ex46
  have h54 : y0 = s0*u0 + s0*u4 + s1*u1 + s1*u3 + s2*u2 + s3*u6 + s4*u5 := by linear_combination ey0 + h46 + h48
  have h55 : y1 = s0*u0 + s0*u4 + s1*u1 + s1*u3 + s2*u2 + s2*u8 + s3*u6 + s4*u5 + s5*u7 := by linear_combination ey1 + h49 + h54
  have h56 : y2 = s0*u0 + s0*u10 + s0*u4 + s1*u1 + s1*u3 + s2*u2 + s2*u8 + s3*u11 + s3*u6 + s4*u5 + s4*u9 + s5*u12 + s5*u7 := by linear_combination ey2 + h52 + h55
  have h57 : y3 = s0*u0 + s0*u10 + s0*u4 + s1*u1 + s1*u13 + s1*u3 + s2*u2 + s2*u8 + s3*u11 + s3*u6 + s4*u5 + s4*u9 + s5*u12 + s5*u7 := by linear_combination ey3 + ex44 + h56
  have h58 : y9 = u0 + u10 + u4 := by linear_combination ey9 + ey6
  have h59 : y12 = u1 + u13 + u3 := by linear_combination ey12 + ey5
  have h60 : y13 = u11 + u14 + u6 := by linear_combination ey13 + ey10
  have h61 : y14 = u15 + u2 + u8 := by linear_combination ey14 + ey7
  have h62 : y15 = s0*u0 + s0*u10 + s0*u4 := by linear_combination ey15 + (s0)*h58
  have h63 : y16 = s1*u1 + s1*u13 + s1*u3 := by linear_combination ey16 + (s1)*h59
  have h64 : y17 = s0*u0 + s0*u10 + s0*u4 + s1*u1 + s1*u13 + s1*u3 := by linear_combination ey17 + h62 + h63
  have h65 : y18 = s2*u15 + s2*u2 + s2*u8 := by linear_combination ey18 + (s2)*h61
  have h66 : y19 = s0*u0 + s0*u10 + s0*u4 + s1*u1 + s1*u13 + s1*u3 + s2*u15 + s2*u2 + s2*u8 := by linear_combination ey19 + h64 + h65
  have h67 : y20 = s3*u11 + s3*u14 + s3*u6 := by linear_combination ey20 + (s3)*h60
  have h68 : y21 = s0*u0 + s0*u10 + s0*u4 + s1*u1 + s1*u13 + s1*u3 + s2*u15 + s2*u2 + s2*u8 + s3*u11 + s3*u14 + s3*u6 := by linear_combination ey21 + h66 + h67
  have h69 : y22 = s4*u5 + s4*u9 := by linear_combination ey22 + (s4)*ey8
  have h70 : y23 = s0*u0 + s0*u10 + s0*u4 + s1*u1 + s1*u13 + s1*u3 + s2*u15 + s2*u2 + s2*u8 + s3*u11 + s3*u14 + s3*u6 + s4*u5 + s4*u9 := by linear_combination ey23 + h68 + h69
  have h71 : y24 = s5*u12 + s5*u7 := by linear_combination ey24 + (s5)*ey11
  have h72 : y4 = s0*u0 + s0*u10 + s0*u4 + s1*u1 + s1*u13 + s1*u3 + s2*u15 + s2*u2 + s2*u8 + s3*u11 + s3*u14 + s3*u6 + s4*u5 + s4*u9 + s5*u12 + s5*u7 := by linear_combination ey4 + h53 + h57
  have h73 : y25 = s0*u0 + s0*u10 + s0*u4 + s1*u1 + s1*u13 + s1*u3 + s2*u15 + s2*u2 + s2*u8 + s3*u11 + s3*u14 + s3*u6 + s4*u5 + s4*u9 + s5*u12 + s5*u7 := by linear_combination ey25 + h70 + h71
  have h74 : y4 = y25 := by linear_combination h72 - h73
  exact h74

/-- total by source column -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 5) + ((n 4) + ((n 3) + ((n 2) + ((n 0) + (n 1)))))) = (((((((s 0) * ((u 10) + ((u 0) + (u 4)))) + ((s 1) * ((u 13) + ((u 1) + (u 3))))) + ((s 2) * ((u 15) + ((u 2) + (u 8))))) + ((s 3) * ((u 14) + ((u 6) + (u 11))))) + ((s 4) * ((u 5) + (u 9)))) + ((s 5) * ((u 7) + (u 12))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 10 16 rfl rfl), ← (Graph.input wf s u 0 6 rfl rfl), ← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 13 19 rfl rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 15 21 rfl rfl), ← (Graph.input wf s u 2 8 rfl rfl), ← (Graph.input wf s u 8 14 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 14 20 rfl rfl), ← (Graph.input wf s u 6 12 rfl rfl), ← (Graph.input wf s u 11 17 rfl rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 5 11 rfl rfl), ← (Graph.input wf s u 9 15 rfl rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 7 13 rfl rfl), ← (Graph.input wf s u 12 18 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 22 (.bin .mul 0 6) rfl rfl) (Graph.row wf s u 1 23 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 2 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 3 25 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 4 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 5 27 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 6 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 7 29 (.bin .mul 0 10) rfl rfl) (Graph.row wf s u 8 30 (.bin .mul 4 11) rfl rfl) (Graph.row wf s u 9 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 10 32 (.bin .mul 3 12) rfl rfl) (Graph.row wf s u 11 33 (.bin .add 31 32) rfl rfl) (Graph.row wf s u 12 34 (.bin .mul 5 13) rfl rfl) (Graph.row wf s u 13 35 (.bin .mul 2 14) rfl rfl) (Graph.row wf s u 14 36 (.bin .add 34 35) rfl rfl) (Graph.row wf s u 15 37 (.bin .mul 4 15) rfl rfl) (Graph.row wf s u 16 38 (.bin .mul 0 16) rfl rfl) (Graph.row wf s u 17 39 (.bin .add 37 38) rfl rfl) (Graph.row wf s u 18 40 (.bin .mul 3 17) rfl rfl) (Graph.row wf s u 19 41 (.bin .add 39 40) rfl rfl) (Graph.row wf s u 20 42 (.bin .mul 5 18) rfl rfl) (Graph.row wf s u 21 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 22 44 (.bin .mul 1 19) rfl rfl) (Graph.row wf s u 23 45 (.bin .mul 3 20) rfl rfl) (Graph.row wf s u 24 46 (.bin .mul 2 21) rfl rfl) (Graph.row wf s u 25 47 (.bin .add 45 46) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 s2 u0 u1 u2 u3 x22 x23 x24 x25 x26 x27 x28 x48 x49 x50 x51 y0 : ℝ)
    (ex22 : x22 = (s0 * u0))
    (ex23 : x23 = (s1 * u1))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (s2 * u2))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (s1 * u3))
    (ex28 : x28 = (x26 + x27))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x48 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g2 : x48 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g3 : s1 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g4 : x48 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g12 : x50 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g13 : u0 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g14 : x50 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g15 : u1 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g16 : x50 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g17 : u2 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g18 : x50 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g19 : u3 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x28 := by
  have h0 : (0:ℝ) ≤ 4 + s0 := by linear_combination g0 - ex48
  have h1 : (0:ℝ) ≤ 4 - s0 := by linear_combination g1 + ex49
  have h2 : (0:ℝ) ≤ 4 + s1 := by linear_combination g2 - ex48
  have h3 : (0:ℝ) ≤ 4 - s1 := by linear_combination g3 + ex49
  have h4 : (0:ℝ) ≤ 4 + s2 := by linear_combination g4 - ex48
  have h5 : (0:ℝ) ≤ 4 - s2 := by linear_combination g5 + ex49
  have h6 : (0:ℝ) ≤ 1/4 + u0 := by linear_combination g12 - ex50
  have h7 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g13 + ex51
  have h8 : (0:ℝ) ≤ 1/4 + u1 := by linear_combination g14 - ex50
  have h9 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g15 + ex51
  have h10 : (0:ℝ) ≤ 1/4 + u2 := by linear_combination g16 - ex50
  have h11 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g17 + ex51
  have h12 : (0:ℝ) ≤ 1/4 + u3 := by linear_combination g18 - ex50
  have h13 : (0:ℝ) ≤ 1/4 - u3 := by linear_combination g19 + ex51
  have h14 : x24 = s0*u0 + s1*u1 := by linear_combination ex24 + ex22 + ex23
  have h15 : x26 = s0*u0 + s1*u1 + s2*u2 := by linear_combination ex26 + h14 + ex25
  have h16 : x28 = s0*u0 + s1*u1 + s1*u3 + s2*u2 := by linear_combination ex28 + h15 + ex27
  have h17 : (0:ℝ) ≤ 4 + s0*u0 + s1*u1 + s1*u3 + s2*u2 := by linear_combination 1/2*(mul_nonneg h0 h6) + 1/2*(mul_nonneg h1 h7) + 1/2*(mul_nonneg h2 h8) + 1/2*(mul_nonneg h2 h12) + 1/2*(mul_nonneg h3 h9) + 1/2*(mul_nonneg h3 h13) + 1/2*(mul_nonneg h4 h10) + 1/2*(mul_nonneg h5 h11)
  have h18 : y0 ≤ x28 := by linear_combination h17 + ey0 - h16
  exact h18

/-- row 0 lower bound -/
def Fact1 (s u n : Nat → ℝ) : Prop := (-4:ℝ) ≤ (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (-4:ℝ) (Graph.row wf s u 0 22 (.bin .mul 0 6) rfl rfl) (Graph.row wf s u 1 23 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 2 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 3 25 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 4 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 5 27 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 6 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 48⟩ rfl) (h.get 1 ⟨.le, 0, 49⟩ rfl) (h.get 2 ⟨.ge, 1, 48⟩ rfl) (h.get 3 ⟨.le, 1, 49⟩ rfl) (h.get 4 ⟨.ge, 2, 48⟩ rfl) (h.get 5 ⟨.le, 2, 49⟩ rfl) (h.get 12 ⟨.ge, 6, 50⟩ rfl) (h.get 13 ⟨.le, 6, 51⟩ rfl) (h.get 14 ⟨.ge, 7, 50⟩ rfl) (h.get 15 ⟨.le, 7, 51⟩ rfl) (h.get 16 ⟨.ge, 8, 50⟩ rfl) (h.get 17 ⟨.le, 8, 51⟩ rfl) (h.get 18 ⟨.ge, 9, 50⟩ rfl) (h.get 19 ⟨.le, 9, 51⟩ rfl) (by norm_num)

theorem core2 (s0 s1 s2 u0 u1 u2 u3 x22 x23 x24 x25 x26 x27 x28 x48 x49 x50 x51 y0 : ℝ)
    (ex22 : x22 = (s0 * u0))
    (ex23 : x23 = (s1 * u1))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (s2 * u2))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (s1 * u3))
    (ex28 : x28 = (x26 + x27))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x48 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g2 : x48 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g3 : s1 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g4 : x48 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g12 : x50 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g13 : u0 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g14 : x50 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g15 : u1 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g16 : x50 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g17 : u2 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g18 : x50 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g19 : u3 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    : x28 ≤ y0 := by
  have h0 : (0:ℝ) ≤ 4 + s0 := by linear_combination g0 - ex48
  have h1 : (0:ℝ) ≤ 4 - s0 := by linear_combination g1 + ex49
  have h2 : (0:ℝ) ≤ 4 + s1 := by linear_combination g2 - ex48
  have h3 : (0:ℝ) ≤ 4 - s1 := by linear_combination g3 + ex49
  have h4 : (0:ℝ) ≤ 4 + s2 := by linear_combination g4 - ex48
  have h5 : (0:ℝ) ≤ 4 - s2 := by linear_combination g5 + ex49
  have h6 : (0:ℝ) ≤ 1/4 + u0 := by linear_combination g12 - ex50
  have h7 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g13 + ex51
  have h8 : (0:ℝ) ≤ 1/4 + u1 := by linear_combination g14 - ex50
  have h9 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g15 + ex51
  have h10 : (0:ℝ) ≤ 1/4 + u2 := by linear_combination g16 - ex50
  have h11 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g17 + ex51
  have h12 : (0:ℝ) ≤ 1/4 + u3 := by linear_combination g18 - ex50
  have h13 : (0:ℝ) ≤ 1/4 - u3 := by linear_combination g19 + ex51
  have h14 : x24 = s0*u0 + s1*u1 := by linear_combination ex24 + ex22 + ex23
  have h15 : x26 = s0*u0 + s1*u1 + s2*u2 := by linear_combination ex26 + h14 + ex25
  have h16 : x28 = s0*u0 + s1*u1 + s1*u3 + s2*u2 := by linear_combination ex28 + h15 + ex27
  have h17 : (0:ℝ) ≤ 4 - s0*u0 - s1*u1 - s1*u3 - s2*u2 := by linear_combination 1/2*(mul_nonneg h0 h7) + 1/2*(mul_nonneg h1 h6) + 1/2*(mul_nonneg h2 h9) + 1/2*(mul_nonneg h2 h13) + 1/2*(mul_nonneg h3 h8) + 1/2*(mul_nonneg h3 h12) + 1/2*(mul_nonneg h4 h11) + 1/2*(mul_nonneg h5 h10)
  have h18 : x28 ≤ y0 := by linear_combination h17 + h16 - ey0
  exact h18

/-- row 0 upper bound -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (4:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (4:ℝ) (Graph.row wf s u 0 22 (.bin .mul 0 6) rfl rfl) (Graph.row wf s u 1 23 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 2 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 3 25 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 4 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 5 27 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 6 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 48⟩ rfl) (h.get 1 ⟨.le, 0, 49⟩ rfl) (h.get 2 ⟨.ge, 1, 48⟩ rfl) (h.get 3 ⟨.le, 1, 49⟩ rfl) (h.get 4 ⟨.ge, 2, 48⟩ rfl) (h.get 5 ⟨.le, 2, 49⟩ rfl) (h.get 12 ⟨.ge, 6, 50⟩ rfl) (h.get 13 ⟨.le, 6, 51⟩ rfl) (h.get 14 ⟨.ge, 7, 50⟩ rfl) (h.get 15 ⟨.le, 7, 51⟩ rfl) (h.get 16 ⟨.ge, 8, 50⟩ rfl) (h.get 17 ⟨.le, 8, 51⟩ rfl) (h.get 18 ⟨.ge, 9, 50⟩ rfl) (h.get 19 ⟨.le, 9, 51⟩ rfl) (by norm_num)

theorem core3 (s0 s3 s4 u4 u5 u6 x29 x30 x31 x32 x33 x48 x49 x50 x51 y0 : ℝ)
    (ex29 : x29 = (s0 * u4))
    (ex30 : x30 = (s4 * u5))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (s3 * u6))
    (ex33 : x33 = (x31 + x32))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x48 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g6 : x48 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g8 : x48 ≤ s4 + ((0:ℕ):ℝ)/2^0)
    (g9 : s4 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g20 : x50 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g21 : u4 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g22 : x50 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g23 : u5 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g24 : x50 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g25 : u6 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-3:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x33 := by
  have h0 : (0:ℝ) ≤ 4 + s0 := by linear_combination g0 - ex48
  have h1 : (0:ℝ) ≤ 4 - s0 := by linear_combination g1 + ex49
  have h2 : (0:ℝ) ≤ 4 + s3 := by linear_combination g6 - ex48
  have h3 : (0:ℝ) ≤ 4 - s3 := by linear_combination g7 + ex49
  have h4 : (0:ℝ) ≤ 4 + s4 := by linear_combination g8 - ex48
  have h5 : (0:ℝ) ≤ 4 - s4 := by linear_combination g9 + ex49
  have h6 : (0:ℝ) ≤ 1/4 + u4 := by linear_combination g20 - ex50
  have h7 : (0:ℝ) ≤ 1/4 - u4 := by linear_combination g21 + ex51
  have h8 : (0:ℝ) ≤ 1/4 + u5 := by linear_combination g22 - ex50
  have h9 : (0:ℝ) ≤ 1/4 - u5 := by linear_combination g23 + ex51
  have h10 : (0:ℝ) ≤ 1/4 + u6 := by linear_combination g24 - ex50
  have h11 : (0:ℝ) ≤ 1/4 - u6 := by linear_combination g25 + ex51
  have h12 : x31 = s0*u4 + s4*u5 := by linear_combination ex31 + ex29 + ex30
  have h13 : x33 = s0*u4 + s3*u6 + s4*u5 := by linear_combination ex33 + h12 + ex32
  have h14 : (0:ℝ) ≤ 3 + s0*u4 + s3*u6 + s4*u5 := by linear_combination 1/2*(mul_nonneg h0 h6) + 1/2*(mul_nonneg h1 h7) + 1/2*(mul_nonneg h2 h10) + 1/2*(mul_nonneg h3 h11) + 1/2*(mul_nonneg h4 h8) + 1/2*(mul_nonneg h5 h9)
  have h15 : y0 ≤ x33 := by linear_combination h14 + ey0 - h13
  exact h15

/-- row 1 lower bound -/
def Fact3 (s u n : Nat → ℝ) : Prop := (-3:ℝ) ≤ (n 1)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 0) (g.valR s u 3) (g.valR s u 4) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (-3:ℝ) (Graph.row wf s u 7 29 (.bin .mul 0 10) rfl rfl) (Graph.row wf s u 8 30 (.bin .mul 4 11) rfl rfl) (Graph.row wf s u 9 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 10 32 (.bin .mul 3 12) rfl rfl) (Graph.row wf s u 11 33 (.bin .add 31 32) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 48⟩ rfl) (h.get 1 ⟨.le, 0, 49⟩ rfl) (h.get 6 ⟨.ge, 3, 48⟩ rfl) (h.get 7 ⟨.le, 3, 49⟩ rfl) (h.get 8 ⟨.ge, 4, 48⟩ rfl) (h.get 9 ⟨.le, 4, 49⟩ rfl) (h.get 20 ⟨.ge, 10, 50⟩ rfl) (h.get 21 ⟨.le, 10, 51⟩ rfl) (h.get 22 ⟨.ge, 11, 50⟩ rfl) (h.get 23 ⟨.le, 11, 51⟩ rfl) (h.get 24 ⟨.ge, 12, 50⟩ rfl) (h.get 25 ⟨.le, 12, 51⟩ rfl) (by norm_num)

theorem core4 (s0 s3 s4 u4 u5 u6 x29 x30 x31 x32 x33 x48 x49 x50 x51 y0 : ℝ)
    (ex29 : x29 = (s0 * u4))
    (ex30 : x30 = (s4 * u5))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (s3 * u6))
    (ex33 : x33 = (x31 + x32))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x48 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g6 : x48 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g8 : x48 ≤ s4 + ((0:ℕ):ℝ)/2^0)
    (g9 : s4 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g20 : x50 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g21 : u4 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g22 : x50 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g23 : u5 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g24 : x50 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g25 : u6 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    : x33 ≤ y0 := by
  have h0 : (0:ℝ) ≤ 4 + s0 := by linear_combination g0 - ex48
  have h1 : (0:ℝ) ≤ 4 - s0 := by linear_combination g1 + ex49
  have h2 : (0:ℝ) ≤ 4 + s3 := by linear_combination g6 - ex48
  have h3 : (0:ℝ) ≤ 4 - s3 := by linear_combination g7 + ex49
  have h4 : (0:ℝ) ≤ 4 + s4 := by linear_combination g8 - ex48
  have h5 : (0:ℝ) ≤ 4 - s4 := by linear_combination g9 + ex49
  have h6 : (0:ℝ) ≤ 1/4 + u4 := by linear_combination g20 - ex50
  have h7 : (0:ℝ) ≤ 1/4 - u4 := by linear_combination g21 + ex51
  have h8 : (0:ℝ) ≤ 1/4 + u5 := by linear_combination g22 - ex50
  have h9 : (0:ℝ) ≤ 1/4 - u5 := by linear_combination g23 + ex51
  have h10 : (0:ℝ) ≤ 1/4 + u6 := by linear_combination g24 - ex50
  have h11 : (0:ℝ) ≤ 1/4 - u6 := by linear_combination g25 + ex51
  have h12 : x31 = s0*u4 + s4*u5 := by linear_combination ex31 + ex29 + ex30
  have h13 : x33 = s0*u4 + s3*u6 + s4*u5 := by linear_combination ex33 + h12 + ex32
  have h14 : (0:ℝ) ≤ 3 - s0*u4 - s3*u6 - s4*u5 := by linear_combination 1/2*(mul_nonneg h0 h7) + 1/2*(mul_nonneg h1 h6) + 1/2*(mul_nonneg h2 h11) + 1/2*(mul_nonneg h3 h10) + 1/2*(mul_nonneg h4 h9) + 1/2*(mul_nonneg h5 h8)
  have h15 : x33 ≤ y0 := by linear_combination h14 + h13 - ey0
  exact h15

/-- row 1 upper bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (3:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 0) (g.valR s u 3) (g.valR s u 4) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (3:ℝ) (Graph.row wf s u 7 29 (.bin .mul 0 10) rfl rfl) (Graph.row wf s u 8 30 (.bin .mul 4 11) rfl rfl) (Graph.row wf s u 9 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 10 32 (.bin .mul 3 12) rfl rfl) (Graph.row wf s u 11 33 (.bin .add 31 32) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 48⟩ rfl) (h.get 1 ⟨.le, 0, 49⟩ rfl) (h.get 6 ⟨.ge, 3, 48⟩ rfl) (h.get 7 ⟨.le, 3, 49⟩ rfl) (h.get 8 ⟨.ge, 4, 48⟩ rfl) (h.get 9 ⟨.le, 4, 49⟩ rfl) (h.get 20 ⟨.ge, 10, 50⟩ rfl) (h.get 21 ⟨.le, 10, 51⟩ rfl) (h.get 22 ⟨.ge, 11, 50⟩ rfl) (h.get 23 ⟨.le, 11, 51⟩ rfl) (h.get 24 ⟨.ge, 12, 50⟩ rfl) (h.get 25 ⟨.le, 12, 51⟩ rfl) (by norm_num)

theorem core5 (s2 s5 u7 u8 x34 x35 x36 x48 x49 x50 x51 y0 : ℝ)
    (ex34 : x34 = (s5 * u7))
    (ex35 : x35 = (s2 * u8))
    (ex36 : x36 = (x34 + x35))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g4 : x48 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g10 : x48 ≤ s5 + ((0:ℕ):ℝ)/2^0)
    (g11 : s5 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g26 : x50 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g27 : u7 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g28 : x50 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g29 : u8 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x36 := by
  have h0 : (0:ℝ) ≤ 4 + s2 := by linear_combination g4 - ex48
  have h1 : (0:ℝ) ≤ 4 - s2 := by linear_combination g5 + ex49
  have h2 : (0:ℝ) ≤ 4 + s5 := by linear_combination g10 - ex48
  have h3 : (0:ℝ) ≤ 4 - s5 := by linear_combination g11 + ex49
  have h4 : (0:ℝ) ≤ 1/4 + u7 := by linear_combination g26 - ex50
  have h5 : (0:ℝ) ≤ 1/4 - u7 := by linear_combination g27 + ex51
  have h6 : (0:ℝ) ≤ 1/4 + u8 := by linear_combination g28 - ex50
  have h7 : (0:ℝ) ≤ 1/4 - u8 := by linear_combination g29 + ex51
  have h8 : x36 = s2*u8 + s5*u7 := by linear_combination ex36 + ex34 + ex35
  have h9 : (0:ℝ) ≤ 2 + s2*u8 + s5*u7 := by linear_combination 1/2*(mul_nonneg h0 h6) + 1/2*(mul_nonneg h1 h7) + 1/2*(mul_nonneg h2 h4) + 1/2*(mul_nonneg h3 h5)
  have h10 : y0 ≤ x36 := by linear_combination h9 + ey0 - h8
  exact h10

/-- row 2 lower bound -/
def Fact5 (s u n : Nat → ℝ) : Prop := (-2:ℝ) ≤ (n 2)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 2) (g.valR s u 5) (g.valR s u 13) (g.valR s u 14) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (-2:ℝ) (Graph.row wf s u 12 34 (.bin .mul 5 13) rfl rfl) (Graph.row wf s u 13 35 (.bin .mul 2 14) rfl rfl) (Graph.row wf s u 14 36 (.bin .add 34 35) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 4 ⟨.ge, 2, 48⟩ rfl) (h.get 5 ⟨.le, 2, 49⟩ rfl) (h.get 10 ⟨.ge, 5, 48⟩ rfl) (h.get 11 ⟨.le, 5, 49⟩ rfl) (h.get 26 ⟨.ge, 13, 50⟩ rfl) (h.get 27 ⟨.le, 13, 51⟩ rfl) (h.get 28 ⟨.ge, 14, 50⟩ rfl) (h.get 29 ⟨.le, 14, 51⟩ rfl) (by norm_num)

theorem core6 (s2 s5 u7 u8 x34 x35 x36 x48 x49 x50 x51 y0 : ℝ)
    (ex34 : x34 = (s5 * u7))
    (ex35 : x35 = (s2 * u8))
    (ex36 : x36 = (x34 + x35))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g4 : x48 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g10 : x48 ≤ s5 + ((0:ℕ):ℝ)/2^0)
    (g11 : s5 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g26 : x50 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g27 : u7 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g28 : x50 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g29 : u8 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    : x36 ≤ y0 := by
  have h0 : (0:ℝ) ≤ 4 + s2 := by linear_combination g4 - ex48
  have h1 : (0:ℝ) ≤ 4 - s2 := by linear_combination g5 + ex49
  have h2 : (0:ℝ) ≤ 4 + s5 := by linear_combination g10 - ex48
  have h3 : (0:ℝ) ≤ 4 - s5 := by linear_combination g11 + ex49
  have h4 : (0:ℝ) ≤ 1/4 + u7 := by linear_combination g26 - ex50
  have h5 : (0:ℝ) ≤ 1/4 - u7 := by linear_combination g27 + ex51
  have h6 : (0:ℝ) ≤ 1/4 + u8 := by linear_combination g28 - ex50
  have h7 : (0:ℝ) ≤ 1/4 - u8 := by linear_combination g29 + ex51
  have h8 : x36 = s2*u8 + s5*u7 := by linear_combination ex36 + ex34 + ex35
  have h9 : (0:ℝ) ≤ 2 - s2*u8 - s5*u7 := by linear_combination 1/2*(mul_nonneg h0 h7) + 1/2*(mul_nonneg h1 h6) + 1/2*(mul_nonneg h2 h5) + 1/2*(mul_nonneg h3 h4)
  have h10 : x36 ≤ y0 := by linear_combination h9 + h8 - ey0
  exact h10

/-- row 2 upper bound -/
def Fact6 (s u n : Nat → ℝ) : Prop := (n 2) ≤ (2:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 2) (g.valR s u 5) (g.valR s u 13) (g.valR s u 14) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (2:ℝ) (Graph.row wf s u 12 34 (.bin .mul 5 13) rfl rfl) (Graph.row wf s u 13 35 (.bin .mul 2 14) rfl rfl) (Graph.row wf s u 14 36 (.bin .add 34 35) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 4 ⟨.ge, 2, 48⟩ rfl) (h.get 5 ⟨.le, 2, 49⟩ rfl) (h.get 10 ⟨.ge, 5, 48⟩ rfl) (h.get 11 ⟨.le, 5, 49⟩ rfl) (h.get 26 ⟨.ge, 13, 50⟩ rfl) (h.get 27 ⟨.le, 13, 51⟩ rfl) (h.get 28 ⟨.ge, 14, 50⟩ rfl) (h.get 29 ⟨.le, 14, 51⟩ rfl) (by norm_num)

theorem core7 (s0 s3 s4 s5 u9 u10 u11 u12 x37 x38 x39 x40 x41 x42 x43 x48 x49 x50 x51 y0 : ℝ)
    (ex37 : x37 = (s4 * u9))
    (ex38 : x38 = (s0 * u10))
    (ex39 : x39 = (x37 + x38))
    (ex40 : x40 = (s3 * u11))
    (ex41 : x41 = (x39 + x40))
    (ex42 : x42 = (s5 * u12))
    (ex43 : x43 = (x41 + x42))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x48 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g6 : x48 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g8 : x48 ≤ s4 + ((0:ℕ):ℝ)/2^0)
    (g9 : s4 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g10 : x48 ≤ s5 + ((0:ℕ):ℝ)/2^0)
    (g11 : s5 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g30 : x50 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g31 : u9 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g32 : x50 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g33 : u10 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g34 : x50 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g35 : u11 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g36 : x50 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g37 : u12 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x43 := by
  have h0 : (0:ℝ) ≤ 4 + s0 := by linear_combination g0 - ex48
  have h1 : (0:ℝ) ≤ 4 - s0 := by linear_combination g1 + ex49
  have h2 : (0:ℝ) ≤ 4 + s3 := by linear_combination g6 - ex48
  have h3 : (0:ℝ) ≤ 4 - s3 := by linear_combination g7 + ex49
  have h4 : (0:ℝ) ≤ 4 + s4 := by linear_combination g8 - ex48
  have h5 : (0:ℝ) ≤ 4 - s4 := by linear_combination g9 + ex49
  have h6 : (0:ℝ) ≤ 4 + s5 := by linear_combination g10 - ex48
  have h7 : (0:ℝ) ≤ 4 - s5 := by linear_combination g11 + ex49
  have h8 : (0:ℝ) ≤ 1/4 + u9 := by linear_combination g30 - ex50
  have h9 : (0:ℝ) ≤ 1/4 - u9 := by linear_combination g31 + ex51
  have h10 : (0:ℝ) ≤ 1/4 + u10 := by linear_combination g32 - ex50
  have h11 : (0:ℝ) ≤ 1/4 - u10 := by linear_combination g33 + ex51
  have h12 : (0:ℝ) ≤ 1/4 + u11 := by linear_combination g34 - ex50
  have h13 : (0:ℝ) ≤ 1/4 - u11 := by linear_combination g35 + ex51
  have h14 : (0:ℝ) ≤ 1/4 + u12 := by linear_combination g36 - ex50
  have h15 : (0:ℝ) ≤ 1/4 - u12 := by linear_combination g37 + ex51
  have h16 : x39 = s0*u10 + s4*u9 := by linear_combination ex39 + ex37 + ex38
  have h17 : x41 = s0*u10 + s3*u11 + s4*u9 := by linear_combination ex41 + h16 + ex40
  have h18 : x43 = s0*u10 + s3*u11 + s4*u9 + s5*u12 := by linear_combination ex43 + h17 + ex42
  have h19 : (0:ℝ) ≤ 4 + s0*u10 + s3*u11 + s4*u9 + s5*u12 := by linear_combination 1/2*(mul_nonneg h0 h10) + 1/2*(mul_nonneg h1 h11) + 1/2*(mul_nonneg h2 h12) + 1/2*(mul_nonneg h3 h13) + 1/2*(mul_nonneg h4 h8) + 1/2*(mul_nonneg h5 h9) + 1/2*(mul_nonneg h6 h14) + 1/2*(mul_nonneg h7 h15)
  have h20 : y0 ≤ x43 := by linear_combination h19 + ey0 - h18
  exact h20

/-- row 3 lower bound -/
def Fact7 (s u n : Nat → ℝ) : Prop := (-4:ℝ) ≤ (n 3)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 0) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (-4:ℝ) (Graph.row wf s u 15 37 (.bin .mul 4 15) rfl rfl) (Graph.row wf s u 16 38 (.bin .mul 0 16) rfl rfl) (Graph.row wf s u 17 39 (.bin .add 37 38) rfl rfl) (Graph.row wf s u 18 40 (.bin .mul 3 17) rfl rfl) (Graph.row wf s u 19 41 (.bin .add 39 40) rfl rfl) (Graph.row wf s u 20 42 (.bin .mul 5 18) rfl rfl) (Graph.row wf s u 21 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 48⟩ rfl) (h.get 1 ⟨.le, 0, 49⟩ rfl) (h.get 6 ⟨.ge, 3, 48⟩ rfl) (h.get 7 ⟨.le, 3, 49⟩ rfl) (h.get 8 ⟨.ge, 4, 48⟩ rfl) (h.get 9 ⟨.le, 4, 49⟩ rfl) (h.get 10 ⟨.ge, 5, 48⟩ rfl) (h.get 11 ⟨.le, 5, 49⟩ rfl) (h.get 30 ⟨.ge, 15, 50⟩ rfl) (h.get 31 ⟨.le, 15, 51⟩ rfl) (h.get 32 ⟨.ge, 16, 50⟩ rfl) (h.get 33 ⟨.le, 16, 51⟩ rfl) (h.get 34 ⟨.ge, 17, 50⟩ rfl) (h.get 35 ⟨.le, 17, 51⟩ rfl) (h.get 36 ⟨.ge, 18, 50⟩ rfl) (h.get 37 ⟨.le, 18, 51⟩ rfl) (by norm_num)

theorem core8 (s0 s3 s4 s5 u9 u10 u11 u12 x37 x38 x39 x40 x41 x42 x43 x48 x49 x50 x51 y0 : ℝ)
    (ex37 : x37 = (s4 * u9))
    (ex38 : x38 = (s0 * u10))
    (ex39 : x39 = (x37 + x38))
    (ex40 : x40 = (s3 * u11))
    (ex41 : x41 = (x39 + x40))
    (ex42 : x42 = (s5 * u12))
    (ex43 : x43 = (x41 + x42))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x48 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g6 : x48 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g8 : x48 ≤ s4 + ((0:ℕ):ℝ)/2^0)
    (g9 : s4 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g10 : x48 ≤ s5 + ((0:ℕ):ℝ)/2^0)
    (g11 : s5 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g30 : x50 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g31 : u9 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g32 : x50 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g33 : u10 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g34 : x50 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g35 : u11 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g36 : x50 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g37 : u12 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    : x43 ≤ y0 := by
  have h0 : (0:ℝ) ≤ 4 + s0 := by linear_combination g0 - ex48
  have h1 : (0:ℝ) ≤ 4 - s0 := by linear_combination g1 + ex49
  have h2 : (0:ℝ) ≤ 4 + s3 := by linear_combination g6 - ex48
  have h3 : (0:ℝ) ≤ 4 - s3 := by linear_combination g7 + ex49
  have h4 : (0:ℝ) ≤ 4 + s4 := by linear_combination g8 - ex48
  have h5 : (0:ℝ) ≤ 4 - s4 := by linear_combination g9 + ex49
  have h6 : (0:ℝ) ≤ 4 + s5 := by linear_combination g10 - ex48
  have h7 : (0:ℝ) ≤ 4 - s5 := by linear_combination g11 + ex49
  have h8 : (0:ℝ) ≤ 1/4 + u9 := by linear_combination g30 - ex50
  have h9 : (0:ℝ) ≤ 1/4 - u9 := by linear_combination g31 + ex51
  have h10 : (0:ℝ) ≤ 1/4 + u10 := by linear_combination g32 - ex50
  have h11 : (0:ℝ) ≤ 1/4 - u10 := by linear_combination g33 + ex51
  have h12 : (0:ℝ) ≤ 1/4 + u11 := by linear_combination g34 - ex50
  have h13 : (0:ℝ) ≤ 1/4 - u11 := by linear_combination g35 + ex51
  have h14 : (0:ℝ) ≤ 1/4 + u12 := by linear_combination g36 - ex50
  have h15 : (0:ℝ) ≤ 1/4 - u12 := by linear_combination g37 + ex51
  have h16 : x39 = s0*u10 + s4*u9 := by linear_combination ex39 + ex37 + ex38
  have h17 : x41 = s0*u10 + s3*u11 + s4*u9 := by linear_combination ex41 + h16 + ex40
  have h18 : x43 = s0*u10 + s3*u11 + s4*u9 + s5*u12 := by linear_combination ex43 + h17 + ex42
  have h19 : (0:ℝ) ≤ 4 - s0*u10 - s3*u11 - s4*u9 - s5*u12 := by linear_combination 1/2*(mul_nonneg h0 h11) + 1/2*(mul_nonneg h1 h10) + 1/2*(mul_nonneg h2 h13) + 1/2*(mul_nonneg h3 h12) + 1/2*(mul_nonneg h4 h9) + 1/2*(mul_nonneg h5 h8) + 1/2*(mul_nonneg h6 h15) + 1/2*(mul_nonneg h7 h14)
  have h20 : x43 ≤ y0 := by linear_combination h19 + h18 - ey0
  exact h20

/-- row 3 upper bound -/
def Fact8 (s u n : Nat → ℝ) : Prop := (n 3) ≤ (4:ℝ)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  exact core8 (g.valR s u 0) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (4:ℝ) (Graph.row wf s u 15 37 (.bin .mul 4 15) rfl rfl) (Graph.row wf s u 16 38 (.bin .mul 0 16) rfl rfl) (Graph.row wf s u 17 39 (.bin .add 37 38) rfl rfl) (Graph.row wf s u 18 40 (.bin .mul 3 17) rfl rfl) (Graph.row wf s u 19 41 (.bin .add 39 40) rfl rfl) (Graph.row wf s u 20 42 (.bin .mul 5 18) rfl rfl) (Graph.row wf s u 21 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 48⟩ rfl) (h.get 1 ⟨.le, 0, 49⟩ rfl) (h.get 6 ⟨.ge, 3, 48⟩ rfl) (h.get 7 ⟨.le, 3, 49⟩ rfl) (h.get 8 ⟨.ge, 4, 48⟩ rfl) (h.get 9 ⟨.le, 4, 49⟩ rfl) (h.get 10 ⟨.ge, 5, 48⟩ rfl) (h.get 11 ⟨.le, 5, 49⟩ rfl) (h.get 30 ⟨.ge, 15, 50⟩ rfl) (h.get 31 ⟨.le, 15, 51⟩ rfl) (h.get 32 ⟨.ge, 16, 50⟩ rfl) (h.get 33 ⟨.le, 16, 51⟩ rfl) (h.get 34 ⟨.ge, 17, 50⟩ rfl) (h.get 35 ⟨.le, 17, 51⟩ rfl) (h.get 36 ⟨.ge, 18, 50⟩ rfl) (h.get 37 ⟨.le, 18, 51⟩ rfl) (by norm_num)

theorem core9 (s1 u13 x44 x48 x49 x50 x51 y0 : ℝ)
    (ex44 : x44 = (s1 * u13))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g2 : x48 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g3 : s1 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g38 : x50 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g39 : u13 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x44 := by
  have h0 : (0:ℝ) ≤ 4 + s1 := by linear_combination g2 - ex48
  have h1 : (0:ℝ) ≤ 4 - s1 := by linear_combination g3 + ex49
  have h2 : (0:ℝ) ≤ 1/4 + u13 := by linear_combination g38 - ex50
  have h3 : (0:ℝ) ≤ 1/4 - u13 := by linear_combination g39 + ex51
  have h4 : (0:ℝ) ≤ 1 + s1*u13 := by linear_combination 1/2*(mul_nonneg h0 h2) + 1/2*(mul_nonneg h1 h3)
  have h5 : y0 ≤ x44 := by linear_combination h4 + ey0 - ex44
  exact h5

/-- row 4 lower bound -/
def Fact9 (s u n : Nat → ℝ) : Prop := (-1:ℝ) ≤ (n 4)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  exact core9 (g.valR s u 1) (g.valR s u 19) (g.valR s u 44) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (-1:ℝ) (Graph.row wf s u 22 44 (.bin .mul 1 19) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 2 ⟨.ge, 1, 48⟩ rfl) (h.get 3 ⟨.le, 1, 49⟩ rfl) (h.get 38 ⟨.ge, 19, 50⟩ rfl) (h.get 39 ⟨.le, 19, 51⟩ rfl) (by norm_num)

theorem core10 (s1 u13 x44 x48 x49 x50 x51 y0 : ℝ)
    (ex44 : x44 = (s1 * u13))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g2 : x48 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g3 : s1 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g38 : x50 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g39 : u13 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x44 ≤ y0 := by
  have h0 : (0:ℝ) ≤ 4 + s1 := by linear_combination g2 - ex48
  have h1 : (0:ℝ) ≤ 4 - s1 := by linear_combination g3 + ex49
  have h2 : (0:ℝ) ≤ 1/4 + u13 := by linear_combination g38 - ex50
  have h3 : (0:ℝ) ≤ 1/4 - u13 := by linear_combination g39 + ex51
  have h4 : (0:ℝ) ≤ 1 - s1*u13 := by linear_combination 1/2*(mul_nonneg h0 h3) + 1/2*(mul_nonneg h1 h2)
  have h5 : x44 ≤ y0 := by linear_combination h4 + ex44 - ey0
  exact h5

/-- row 4 upper bound -/
def Fact10 (s u n : Nat → ℝ) : Prop := (n 4) ≤ (1:ℝ)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  exact core10 (g.valR s u 1) (g.valR s u 19) (g.valR s u 44) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (1:ℝ) (Graph.row wf s u 22 44 (.bin .mul 1 19) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 2 ⟨.ge, 1, 48⟩ rfl) (h.get 3 ⟨.le, 1, 49⟩ rfl) (h.get 38 ⟨.ge, 19, 50⟩ rfl) (h.get 39 ⟨.le, 19, 51⟩ rfl) (by norm_num)

theorem core11 (s2 s3 u14 u15 x45 x46 x47 x48 x49 x50 x51 y0 : ℝ)
    (ex45 : x45 = (s3 * u14))
    (ex46 : x46 = (s2 * u15))
    (ex47 : x47 = (x45 + x46))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g4 : x48 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g6 : x48 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g40 : x50 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g41 : u14 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g42 : x50 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g43 : u15 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x47 := by
  have h0 : (0:ℝ) ≤ 4 + s2 := by linear_combination g4 - ex48
  have h1 : (0:ℝ) ≤ 4 - s2 := by linear_combination g5 + ex49
  have h2 : (0:ℝ) ≤ 4 + s3 := by linear_combination g6 - ex48
  have h3 : (0:ℝ) ≤ 4 - s3 := by linear_combination g7 + ex49
  have h4 : (0:ℝ) ≤ 1/4 + u14 := by linear_combination g40 - ex50
  have h5 : (0:ℝ) ≤ 1/4 - u14 := by linear_combination g41 + ex51
  have h6 : (0:ℝ) ≤ 1/4 + u15 := by linear_combination g42 - ex50
  have h7 : (0:ℝ) ≤ 1/4 - u15 := by linear_combination g43 + ex51
  have h8 : x47 = s2*u15 + s3*u14 := by linear_combination ex47 + ex45 + ex46
  have h9 : (0:ℝ) ≤ 2 + s2*u15 + s3*u14 := by linear_combination 1/2*(mul_nonneg h0 h6) + 1/2*(mul_nonneg h1 h7) + 1/2*(mul_nonneg h2 h4) + 1/2*(mul_nonneg h3 h5)
  have h10 : y0 ≤ x47 := by linear_combination h9 + ey0 - h8
  exact h10

/-- row 5 lower bound -/
def Fact11 (s u n : Nat → ℝ) : Prop := (-2:ℝ) ≤ (n 5)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  exact core11 (g.valR s u 2) (g.valR s u 3) (g.valR s u 20) (g.valR s u 21) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (-2:ℝ) (Graph.row wf s u 23 45 (.bin .mul 3 20) rfl rfl) (Graph.row wf s u 24 46 (.bin .mul 2 21) rfl rfl) (Graph.row wf s u 25 47 (.bin .add 45 46) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 4 ⟨.ge, 2, 48⟩ rfl) (h.get 5 ⟨.le, 2, 49⟩ rfl) (h.get 6 ⟨.ge, 3, 48⟩ rfl) (h.get 7 ⟨.le, 3, 49⟩ rfl) (h.get 40 ⟨.ge, 20, 50⟩ rfl) (h.get 41 ⟨.le, 20, 51⟩ rfl) (h.get 42 ⟨.ge, 21, 50⟩ rfl) (h.get 43 ⟨.le, 21, 51⟩ rfl) (by norm_num)

theorem core12 (s2 s3 u14 u15 x45 x46 x47 x48 x49 x50 x51 y0 : ℝ)
    (ex45 : x45 = (s3 * u14))
    (ex46 : x46 = (s2 * u15))
    (ex47 : x47 = (x45 + x46))
    (ex48 : x48 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex51 : x51 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g4 : x48 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g6 : x48 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g40 : x50 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g41 : u14 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (g42 : x50 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g43 : u15 ≤ x51 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    : x47 ≤ y0 := by
  have h0 : (0:ℝ) ≤ 4 + s2 := by linear_combination g4 - ex48
  have h1 : (0:ℝ) ≤ 4 - s2 := by linear_combination g5 + ex49
  have h2 : (0:ℝ) ≤ 4 + s3 := by linear_combination g6 - ex48
  have h3 : (0:ℝ) ≤ 4 - s3 := by linear_combination g7 + ex49
  have h4 : (0:ℝ) ≤ 1/4 + u14 := by linear_combination g40 - ex50
  have h5 : (0:ℝ) ≤ 1/4 - u14 := by linear_combination g41 + ex51
  have h6 : (0:ℝ) ≤ 1/4 + u15 := by linear_combination g42 - ex50
  have h7 : (0:ℝ) ≤ 1/4 - u15 := by linear_combination g43 + ex51
  have h8 : x47 = s2*u15 + s3*u14 := by linear_combination ex47 + ex45 + ex46
  have h9 : (0:ℝ) ≤ 2 - s2*u15 - s3*u14 := by linear_combination 1/2*(mul_nonneg h0 h7) + 1/2*(mul_nonneg h1 h6) + 1/2*(mul_nonneg h2 h5) + 1/2*(mul_nonneg h3 h4)
  have h10 : x47 ≤ y0 := by linear_combination h9 + h8 - ey0
  exact h10

/-- row 5 upper bound -/
def Fact12 (s u n : Nat → ℝ) : Prop := (n 5) ≤ (2:ℝ)

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  exact core12 (g.valR s u 2) (g.valR s u 3) (g.valR s u 20) (g.valR s u 21) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (2:ℝ) (Graph.row wf s u 23 45 (.bin .mul 3 20) rfl rfl) (Graph.row wf s u 24 46 (.bin .mul 2 21) rfl rfl) (Graph.row wf s u 25 47 (.bin .add 45 46) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 29 51 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 4 ⟨.ge, 2, 48⟩ rfl) (h.get 5 ⟨.le, 2, 49⟩ rfl) (h.get 6 ⟨.ge, 3, 48⟩ rfl) (h.get 7 ⟨.le, 3, 49⟩ rfl) (h.get 40 ⟨.ge, 20, 50⟩ rfl) (h.get 41 ⟨.le, 20, 51⟩ rfl) (h.get 42 ⟨.ge, 21, 50⟩ rfl) (h.get 43 ⟨.le, 21, 51⟩ rfl) (by norm_num)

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
    Fact12 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 22 30])
def gStep : StepCert := ⟨100, gPlan, [(0, 851969, 69), (1, 524289, 69), (2, 524289, 70), (3, 851969, 69), (4, 524289, 72), (5, 524289, 70)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(851969, 69), (524289, 69), (524289, 70), (851969, 69), (524289, 72), (524289, 70)], [], 1, [(851969, 69), (524289, 69), (524289, 70), (851969, 69), (524289, 72), (524289, 70)], []⟩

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
def stepSource : Source := ⟨6, 16, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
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
    .inp 10,
    .inp 11,
    .inp 12,
    .inp 13,
    .inp 14,
    .inp 15,
    .bin .mul 0 6,
    .bin .mul 1 7,
    .bin .add 22 23,
    .bin .mul 2 8,
    .bin .add 24 25,
    .bin .mul 1 9,
    .bin .add 26 27,
    .bin .mul 0 10,
    .bin .mul 4 11,
    .bin .add 29 30,
    .bin .mul 3 12,
    .bin .add 31 32,
    .bin .mul 5 13,
    .bin .mul 2 14,
    .bin .add 34 35,
    .bin .mul 4 15,
    .bin .mul 0 16,
    .bin .add 37 38,
    .bin .mul 3 17,
    .bin .add 39 40,
    .bin .mul 5 18,
    .bin .add 41 42,
    .bin .mul 1 19,
    .bin .mul 3 20,
    .bin .mul 2 21,
    .bin .add 45 46,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4],
  [28, 33, 36, 43, 44, 47], [⟨.ge, 0, 48⟩, ⟨.le, 0, 49⟩, ⟨.ge, 1, 48⟩, ⟨.le, 1, 49⟩, ⟨.ge, 2, 48⟩, ⟨.le, 2, 49⟩, ⟨.ge, 3, 48⟩, ⟨.le, 3, 49⟩, ⟨.ge, 4, 48⟩, ⟨.le, 4, 49⟩, ⟨.ge, 5, 48⟩, ⟨.le, 5, 49⟩, ⟨.ge, 6, 50⟩, ⟨.le, 6, 51⟩, ⟨.ge, 7, 50⟩, ⟨.le, 7, 51⟩, ⟨.ge, 8, 50⟩, ⟨.le, 8, 51⟩, ⟨.ge, 9, 50⟩, ⟨.le, 9, 51⟩, ⟨.ge, 10, 50⟩, ⟨.le, 10, 51⟩, ⟨.ge, 11, 50⟩, ⟨.le, 11, 51⟩, ⟨.ge, 12, 50⟩, ⟨.le, 12, 51⟩, ⟨.ge, 13, 50⟩, ⟨.le, 13, 51⟩, ⟨.ge, 14, 50⟩, ⟨.le, 14, 51⟩, ⟨.ge, 15, 50⟩, ⟨.le, 15, 51⟩, ⟨.ge, 16, 50⟩, ⟨.le, 16, 51⟩, ⟨.ge, 17, 50⟩, ⟨.le, 17, 51⟩, ⟨.ge, 18, 50⟩, ⟨.le, 18, 51⟩, ⟨.ge, 19, 50⟩, ⟨.le, 19, 51⟩, ⟨.ge, 20, 50⟩, ⟨.le, 20, 51⟩, ⟨.ge, 21, 50⟩, ⟨.le, 21, 51⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
