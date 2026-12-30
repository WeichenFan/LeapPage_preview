import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 21, [
    .bin .sub 4 8,
    .bin .mul 20 25,
    .bin .add 0 26,
    .bin .mul 12 22,
    .bin .mul 16 23,
    .bin .sub 28 29,
    .bin .mul 21 30,
    .bin .add 27 31,
    .bin .sub 5 9,
    .bin .mul 20 33,
    .bin .add 1 34,
    .bin .mul 13 22,
    .bin .mul 17 23,
    .bin .sub 36 37,
    .bin .mul 21 38,
    .bin .add 35 39,
    .bin .sub 14 24,
    .bin .sub 18 24,
    .bin .sub 6 10,
    .bin .mul 20 43,
    .bin .add 2 44,
    .bin .mul 22 41,
    .bin .mul 23 42,
    .bin .sub 46 47,
    .bin .mul 21 48,
    .bin .add 45 49,
    .bin .sub 7 11,
    .bin .mul 20 51,
    .bin .add 3 52,
    .bin .mul 15 22,
    .bin .mul 19 23,
    .bin .sub 54 55,
    .bin .mul 21 56,
    .bin .add 53 57,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4008000000000000 (3) 1,
    .lit 0x3fd0000000000000 (1) 4],
  [32, 40, 50, 58], [⟨.ge, 0, 59⟩, ⟨.le, 0, 60⟩, ⟨.ge, 1, 59⟩, ⟨.le, 1, 60⟩, ⟨.ge, 2, 59⟩, ⟨.le, 2, 60⟩, ⟨.ge, 3, 59⟩, ⟨.le, 3, 60⟩, ⟨.ge, 4, 61⟩, ⟨.le, 4, 62⟩, ⟨.ge, 5, 61⟩, ⟨.le, 5, 62⟩, ⟨.ge, 6, 61⟩, ⟨.le, 6, 62⟩, ⟨.ge, 7, 61⟩, ⟨.le, 7, 62⟩, ⟨.ge, 8, 59⟩, ⟨.le, 8, 61⟩, ⟨.ge, 9, 59⟩, ⟨.le, 9, 61⟩, ⟨.ge, 10, 59⟩, ⟨.le, 10, 61⟩, ⟨.ge, 11, 59⟩, ⟨.le, 11, 61⟩, ⟨.ge, 12, 61⟩, ⟨.le, 12, 62⟩, ⟨.ge, 13, 61⟩, ⟨.le, 13, 62⟩, ⟨.ge, 14, 61⟩, ⟨.le, 14, 62⟩, ⟨.ge, 15, 61⟩, ⟨.le, 15, 62⟩, ⟨.ge, 16, 63⟩, ⟨.le, 16, 60⟩, ⟨.ge, 17, 63⟩, ⟨.le, 17, 60⟩, ⟨.ge, 18, 63⟩, ⟨.le, 18, 60⟩, ⟨.ge, 19, 63⟩, ⟨.le, 19, 60⟩, ⟨.ge, 20, 59⟩, ⟨.le, 20, 64⟩, ⟨.ge, 21, 59⟩, ⟨.le, 21, 64⟩, ⟨.ge, 22, 61⟩, ⟨.le, 22, 62⟩, ⟨.ge, 23, 62⟩, ⟨.le, 23, 60⟩, ⟨.ge, 24, 59⟩, ⟨.le, 24, 61⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 227, 264, 51, [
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
    .ldF 260 7 0,
    .ldF 261 7 8,
    .ldF 262 7 16,
    .ldF 263 7 24,
    .cvta 13 2,
    .madw 15 1 168 13,
    .ldF 29 15 0,
    .ldF 30 15 8,
    .ldF 31 15 16,
    .ldF 32 15 24,
    .ldF 33 15 32,
    .ldF 34 15 40,
    .ldF 35 15 48,
    .ldF 36 15 56,
    .ldF 37 15 64,
    .ldF 38 15 72,
    .ldF 39 15 80,
    .ldF 40 15 88,
    .ldF 41 15 96,
    .ldF 42 15 104,
    .ldF 43 15 112,
    .ldF 44 15 120,
    .ldF 45 15 128,
    .ldF 46 15 136,
    .ldF 47 15 144,
    .ldF 48 15 152,
    .ldF 49 15 160,
    .bin .sub 50 29 33,
    .bin .mul 53 45 50,
    .bin .mul 56 37 47,
    .bin .mul 59 41 48,
    .bin .sub 62 56 59,
    .bin .mul 65 46 62,
    .bin .sub 68 30 34,
    .bin .mul 71 45 68,
    .bin .mul 74 38 47,
    .bin .mul 77 42 48,
    .bin .sub 80 74 77,
    .bin .mul 83 46 80,
    .bin .sub 86 39 49,
    .bin .sub 89 43 49,
    .bin .sub 92 31 35,
    .bin .mul 95 45 92,
    .bin .mul 98 47 86,
    .bin .mul 101 48 89,
    .bin .sub 104 98 101,
    .bin .mul 107 46 104,
    .bin .sub 110 32 36,
    .bin .mul 113 45 110,
    .bin .mul 116 40 47,
    .bin .mul 119 44 48,
    .bin .sub 122 116 119,
    .bin .mul 125 46 122,
    .immF 211 4607182418800017408,
    .bit .ge 15 29 211,
    .imm32 226 1,
    .and32 16 226 15,
    .immF 205 4611686018427387904,
    .bit .le 19 29 205,
    .and32 20 16 19,
    .bit .ge 23 30 211,
    .and32 24 20 23,
    .bit .le 27 30 205,
    .and32 28 24 27,
    .bit .ge 31 31 211,
    .and32 32 28 31,
    .bit .le 35 31 205,
    .and32 36 32 35,
    .bit .ge 39 32 211,
    .and32 40 36 39,
    .bit .le 43 32 205,
    .and32 44 40 43,
    .immF 209 0,
    .bit .ge 47 33 209,
    .and32 48 44 47,
    .bit .le 51 33 211,
    .and32 52 48 51,
    .bit .ge 55 34 209,
    .and32 56 52 55,
    .bit .le 59 34 211,
    .and32 60 56 59,
    .bit .ge 63 35 209,
    .and32 64 60 63,
    .bit .le 67 35 211,
    .and32 68 64 67,
    .bit .ge 71 36 209,
    .and32 72 68 71,
    .bit .le 75 36 211,
    .and32 76 72 75,
    .bit .ge 79 37 211,
    .and32 80 76 79,
    .bit .le 83 37 205,
    .and32 84 80 83,
    .bit .ge 87 38 211,
    .and32 88 84 87,
    .bit .le 91 38 205,
    .and32 92 88 91,
    .bit .ge 95 39 211,
    .and32 96 92 95,
    .bit .le 99 39 205,
    .and32 100 96 99,
    .bit .ge 103 40 211,
    .and32 104 100 103,
    .bit .le 107 40 205,
    .and32 108 104 107,
    .immF 189 4613937818241073152,
    .bit .ge 111 41 189,
    .and32 112 108 111,
    .immF 207 4616189618054758400,
    .bit .le 115 41 207,
    .and32 116 112 115,
    .bit .ge 119 42 189,
    .and32 120 116 119,
    .bit .le 123 42 207,
    .and32 124 120 123,
    .bit .ge 127 43 189,
    .and32 128 124 127,
    .bit .le 131 43 207,
    .and32 132 128 131,
    .bit .ge 135 44 189,
    .and32 136 132 135,
    .bit .le 139 44 207,
    .and32 140 136 139,
    .bit .ge 143 45 209,
    .and32 144 140 143,
    .immF 199 4598175219545276416,
    .bit .le 147 45 199,
    .and32 148 144 147,
    .bit .ge 151 46 209,
    .and32 152 148 151,
    .bit .le 155 46 199,
    .and32 156 152 155,
    .bit .ge 159 47 211,
    .and32 160 156 159,
    .bit .le 163 47 205,
    .and32 164 160 163,
    .bit .ge 167 48 205,
    .and32 168 164 167,
    .bit .le 171 48 207,
    .and32 172 168 171,
    .bit .ge 175 49 209,
    .and32 176 172 175,
    .bit .le 179 49 211,
    .and32 180 176 179,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 226 1,
    .imm32 224 0,
    .movF 256 263,
    .movF 257 262,
    .movF 258 261,
    .movF 259 260], .next⟩,
  ⟨some 3, true, [
    .and32 186 226 180,
    .bin .add 212 259 53,
    .bin .add 260 212 65,
    .bin .add 218 258 71,
    .bin .add 261 218 83,
    .bin .add 224 257 95,
    .bin .add 262 224 107,
    .bin .add 230 256 113,
    .bin .add 263 230 125,
    .immF 249 0,
    .bit .ge 189 259 249,
    .and32 190 186 189,
    .immF 251 4616189618054758400,
    .bit .le 193 259 251,
    .and32 194 190 193,
    .bit .ge 197 258 249,
    .and32 198 194 197,
    .bit .le 201 258 251,
    .and32 202 198 201,
    .bit .ge 205 257 249,
    .and32 206 202 205,
    .bit .le 209 257 251,
    .and32 210 206 209,
    .bit .ge 213 256 249,
    .and32 214 210 213,
    .bit .le 217 256 251,
    .and32 226 214 217,
    .add32 224 224 1,
    .setpR .lt 3 224 8,
    .movF 256 263,
    .movF 257 262,
    .movF 258 261,
    .movF 259 260], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 38 3,
    .madw 40 1 32 38,
    .cvta 42 4,
    .madw 44 1 4 42,
    .stF 40 0 260,
    .stF 40 8 261,
    .stF 40 16 262,
    .stF 40 24 263,
    .st32 44 0 226], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 34, 36, 37, 38, 39, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 0, 8, 0, 0, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 0, 32, 0, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 0, 41, 0, 42, 0, 43, 0, 44, 0, 45, 0, 46, 0, 47, 0, 48, 0, 49, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 27, 32, 35, 40, 45, 50, 53, 58, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(259, (.val 0)), (53, (.val 26)), (65, (.val 31)), (258, (.val 1)), (71, (.val 34)), (83, (.val 39)), (257, (.val 2)), (95, (.val 44)), (107, (.val 49)), (256, (.val 3)), (113, (.val 52)), (125, (.val 57))], [(226, (.flg true 0)), (180, (.flg false 1125899906842368)), (224, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(260, (.val 0)), (261, (.val 1)), (262, (.val 2)), (263, (.val 3))], [(1, .env), (226, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 s3 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 : ℝ)
    (ex25 : x25 = (u0 - u4))
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (u8 * u18))
    (ex29 : x29 = (u12 * u19))
    (ex30 : x30 = (x28 - x29))
    (ex31 : x31 = (u17 * x30))
    (ex32 : x32 = (x27 + x31))
    (ex33 : x33 = (u1 - u5))
    (ex34 : x34 = (u16 * x33))
    (ex35 : x35 = (s1 + x34))
    (ex36 : x36 = (u9 * u18))
    (ex37 : x37 = (u13 * u19))
    (ex38 : x38 = (x36 - x37))
    (ex39 : x39 = (u17 * x38))
    (ex40 : x40 = (x35 + x39))
    (ex41 : x41 = (u10 - u20))
    (ex42 : x42 = (u14 - u20))
    (ex43 : x43 = (u2 - u6))
    (ex44 : x44 = (u16 * x43))
    (ex45 : x45 = (s2 + x44))
    (ex46 : x46 = (u18 * x41))
    (ex47 : x47 = (u19 * x42))
    (ex48 : x48 = (x46 - x47))
    (ex49 : x49 = (u17 * x48))
    (ex50 : x50 = (x45 + x49))
    (ex51 : x51 = (u3 - u7))
    (ex52 : x52 = (u16 * x51))
    (ex53 : x53 = (s3 + x52))
    (ex54 : x54 = (u11 * u18))
    (ex55 : x55 = (u15 * u19))
    (ex56 : x56 = (x54 - x55))
    (ex57 : x57 = (u17 * x56))
    (ex58 : x58 = (x53 + x57))
    (ey0 : y0 = (x32 + x40))
    (ey1 : y1 = (x50 + y0))
    (ey2 : y2 = (x58 + y1))
    (ey3 : y3 = (u0 - u4))
    (ey4 : y4 = (u8 * u18))
    (ey5 : y5 = (u12 * u19))
    (ey6 : y6 = (y4 - y5))
    (ey7 : y7 = (u1 - u5))
    (ey8 : y8 = (u9 * u18))
    (ey9 : y9 = (u13 * u19))
    (ey10 : y10 = (y8 - y9))
    (ey11 : y11 = (u10 - u20))
    (ey12 : y12 = (u14 - u20))
    (ey13 : y13 = (u2 - u6))
    (ey14 : y14 = (u18 * y11))
    (ey15 : y15 = (u19 * y12))
    (ey16 : y16 = (y14 - y15))
    (ey17 : y17 = (u3 - u7))
    (ey18 : y18 = (u11 * u18))
    (ey19 : y19 = (u15 * u19))
    (ey20 : y20 = (y18 - y19))
    (ey21 : y21 = (y3 + y7))
    (ey22 : y22 = (y13 + y21))
    (ey23 : y23 = (y17 + y22))
    (ey24 : y24 = (y6 + y10))
    (ey25 : y25 = (y16 + y24))
    (ey26 : y26 = (y20 + y25))
    (ey27 : y27 = (s0 + s1))
    (ey28 : y28 = (s2 + y27))
    (ey29 : y29 = (s3 + y28))
    (ey30 : y30 = (u16 * y23))
    (ey31 : y31 = (y29 + y30))
    (ey32 : y32 = (u17 * y26))
    (ey33 : y33 = (y31 + y32))
    : y2 = y33 := by
  have h50 : x26 = u0*u16 - u16*u4 := by linear_combination ex26 + (u16)*ex25
  have h51 : x27 = s0 + u0*u16 - u16*u4 := by linear_combination ex27 + h50
  have h52 : x30 = -u12*u19 + u18*u8 := by linear_combination ex30 + ex28 - ex29
  have h53 : x31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination ex31 + (u17)*h52
  have h54 : x32 = s0 + u0*u16 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination ex32 + h51 + h53
  have h55 : x34 = u1*u16 - u16*u5 := by linear_combination ex34 + (u16)*ex33
  have h56 : x35 = s1 + u1*u16 - u16*u5 := by linear_combination ex35 + h55
  have h57 : x38 = -u13*u19 + u18*u9 := by linear_combination ex38 + ex36 - ex37
  have h58 : x39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination ex39 + (u17)*h57
  have h59 : x40 = s1 + u1*u16 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination ex40 + h56 + h58
  have h60 : x44 = u16*u2 - u16*u6 := by linear_combination ex44 + (u16)*ex43
  have h61 : x45 = s2 + u16*u2 - u16*u6 := by linear_combination ex45 + h60
  have h62 : x46 = u10*u18 - u18*u20 := by linear_combination ex46 + (u18)*ex41
  have h63 : x47 = u14*u19 - u19*u20 := by linear_combination ex47 + (u19)*ex42
  have h64 : x48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination ex48 + h62 - h63
  have h65 : x49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex49 + (u17)*h64
  have h66 : x50 = s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex50 + h61 + h65
  have h67 : x52 = u16*u3 - u16*u7 := by linear_combination ex52 + (u16)*ex51
  have h68 : x53 = s3 + u16*u3 - u16*u7 := by linear_combination ex53 + h67
  have h69 : x56 = u11*u18 - u15*u19 := by linear_combination ex56 + ex54 - ex55
  have h70 : x57 = u11*u17*u18 - u15*u17*u19 := by linear_combination ex57 + (u17)*h69
  have h71 : x58 = s3 + u11*u17*u18 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination ex58 + h68 + h70
  have h72 : y0 = s0 + s1 + u0*u16 + u1*u16 - u12*u17*u19 - u13*u17*u19 - u16*u4 - u16*u5 + u17*u18*u8 + u17*u18*u9 := by linear_combination ey0 + h54 + h59
  have h73 : y1 = s0 + s1 + s2 + u0*u16 + u1*u16 + u10*u17*u18 - u12*u17*u19 - u13*u17*u19 - u14*u17*u19 + u16*u2 - u16*u4 - u16*u5 - u16*u6 - u17*u18*u20 + u17*u18*u8 + u17*u18*u9 + u17*u19*u20 := by linear_combination ey1 + h66 + h72
  have h74 : y21 = u0 + u1 - u4 - u5 := by linear_combination ey21 + ey3 + ey7
  have h75 : y22 = u0 + u1 + u2 - u4 - u5 - u6 := by linear_combination ey22 + ey13 + h74
  have h76 : y23 = u0 + u1 + u2 + u3 - u4 - u5 - u6 - u7 := by linear_combination ey23 + ey17 + h75
  have h77 : y6 = -u12*u19 + u18*u8 := by linear_combination ey6 + ey4 - ey5
  have h78 : y10 = -u13*u19 + u18*u9 := by linear_combination ey10 + ey8 - ey9
  have h79 : y24 = -u12*u19 - u13*u19 + u18*u8 + u18*u9 := by linear_combination ey24 + h77 + h78
  have h80 : y14 = u10*u18 - u18*u20 := by linear_combination ey14 + (u18)*ey11
  have h81 : y15 = u14*u19 - u19*u20 := by linear_combination ey15 + (u19)*ey12
  have h82 : y16 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination ey16 + h80 - h81
  have h83 : y25 = u10*u18 - u12*u19 - u13*u19 - u14*u19 - u18*u20 + u18*u8 + u18*u9 + u19*u20 := by linear_combination ey25 + h82 + h79
  have h84 : y20 = u11*u18 - u15*u19 := by linear_combination ey20 + ey18 - ey19
  have h85 : y26 = u10*u18 + u11*u18 - u12*u19 - u13*u19 - u14*u19 - u15*u19 - u18*u20 + u18*u8 + u18*u9 + u19*u20 := by linear_combination ey26 + h84 + h83
  have h86 : y28 = s0 + s1 + s2 := by linear_combination ey28 + ey27
  have h87 : y29 = s0 + s1 + s2 + s3 := by linear_combination ey29 + h86
  have h88 : y30 = u0*u16 + u1*u16 + u16*u2 + u16*u3 - u16*u4 - u16*u5 - u16*u6 - u16*u7 := by linear_combination ey30 + (u16)*h76
  have h89 : y31 = s0 + s1 + s2 + s3 + u0*u16 + u1*u16 + u16*u2 + u16*u3 - u16*u4 - u16*u5 - u16*u6 - u16*u7 := by linear_combination ey31 + h87 + h88
  have h90 : y32 = u10*u17*u18 + u11*u17*u18 - u12*u17*u19 - u13*u17*u19 - u14*u17*u19 - u15*u17*u19 - u17*u18*u20 + u17*u18*u8 + u17*u18*u9 + u17*u19*u20 := by linear_combination ey32 + (u17)*h85
  have h91 : y2 = s0 + s1 + s2 + s3 + u0*u16 + u1*u16 + u10*u17*u18 + u11*u17*u18 - u12*u17*u19 - u13*u17*u19 - u14*u17*u19 - u15*u17*u19 + u16*u2 + u16*u3 - u16*u4 - u16*u5 - u16*u6 - u16*u7 - u17*u18*u20 + u17*u18*u8 + u17*u18*u9 + u17*u19*u20 := by linear_combination ey2 + h71 + h73
  have h92 : y33 = s0 + s1 + s2 + s3 + u0*u16 + u1*u16 + u10*u17*u18 + u11*u17*u18 - u12*u17*u19 - u13*u17*u19 - u14*u17*u19 - u15*u17*u19 + u16*u2 + u16*u3 - u16*u4 - u16*u5 - u16*u6 - u16*u7 - u17*u18*u20 + u17*u18*u8 + u17*u18*u9 + u17*u19*u20 := by linear_combination ey33 + h89 + h90
  have h93 : y2 = y33 := by linear_combination h91 - h92
  exact h93

/-- annular component balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 3) + ((n 2) + ((n 0) + (n 1)))) = ((((s 3) + ((s 2) + ((s 0) + (s 1)))) + ((u 16) * (((u 3) - (u 7)) + (((u 2) - (u 6)) + (((u 0) - (u 4)) + ((u 1) - (u 5))))))) + ((u 17) * ((((u 11) * (u 18)) - ((u 15) * (u 19))) + ((((u 18) * ((u 10) - (u 20))) - ((u 19) * ((u 14) - (u 20)))) + ((((u 8) * (u 18)) - ((u 12) * (u 19))) + (((u 9) * (u 18)) - ((u 13) * (u 19))))))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.input wf s u 11 15 rfl rfl), ← (Graph.input wf s u 18 22 rfl rfl), ← (Graph.input wf s u 15 19 rfl rfl), ← (Graph.input wf s u 19 23 rfl rfl), ← (Graph.input wf s u 10 14 rfl rfl), ← (Graph.input wf s u 20 24 rfl rfl), ← (Graph.input wf s u 14 18 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.input wf s u 12 16 rfl rfl), ← (Graph.input wf s u 9 13 rfl rfl), ← (Graph.input wf s u 13 17 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s u 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 27 31) rfl rfl) (Graph.row wf s u 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s u 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 35 39) rfl rfl) (Graph.row wf s u 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s u 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s u 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s u 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s u 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s u 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s u 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s u 25 50 (.bin .add 45 49) rfl rfl) (Graph.row wf s u 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s u 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s u 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s u 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s u 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s u 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s u 33 58 (.bin .add 53 57) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 u0 u4 u8 u12 u16 u17 u18 u19 x25 x26 x27 x28 x29 x30 x31 x32 x59 x61 x62 x63 y0 y1 y2 y3 y4 : ℝ)
    (ex25 : x25 = (u0 - u4))
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (u8 * u18))
    (ex29 : x29 = (u12 * u19))
    (ex30 : x30 = (x28 - x29))
    (ex31 : x31 = (u17 * x30))
    (ex32 : x32 = (x27 + x31))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g24 : x61 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g32 : x63 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g45 : u18 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g46 : x62 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u4))
    (ey1 : y1 = (u16 * y0))
    (ey2 : y2 = (x32 - s0))
    (ey3 : y3 = (y2 - y1))
    (ey4 : y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y3 ≤ y4 := by
  have h6 : (0:ℝ) ≤ -1 + u8 := by linear_combination g24 - ex61
  have h7 : (0:ℝ) ≤ 2 - u8 := by linear_combination g25 + ex62
  have h8 : (0:ℝ) ≤ -3 + u12 := by linear_combination g32 - ex63
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h15 : (0:ℝ) ≤ 2 - u18 := by linear_combination g45 + ex62
  have h16 : (0:ℝ) ≤ -2 + u19 := by linear_combination g46 - ex62
  have h18 : x26 = u0*u16 - u16*u4 := by linear_combination ex26 + (u16)*ex25
  have h19 : x27 = s0 + u0*u16 - u16*u4 := by linear_combination ex27 + h18
  have h20 : x30 = -u12*u19 + u18*u8 := by linear_combination ex30 + ex28 - ex29
  have h21 : x31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination ex31 + (u17)*h20
  have h22 : x32 = s0 + u0*u16 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination ex32 + h19 + h21
  have h23 : y2 = u0*u16 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination ey2 + h22
  have h24 : y1 = u0*u16 - u16*u4 := by linear_combination ey1 + (u16)*ey0
  have h25 : y3 = -u12*u17*u19 + u17*u18*u8 := by linear_combination ey3 + h23 - h24
  have h27 : (0:ℝ) < u8 := by linear_combination h6
  have h28 : (0:ℝ) < u12 := by linear_combination h8
  have h29 : (0:ℝ) < u19 := by linear_combination h16
  have h30 : (0:ℝ) ≤ u12*u19 - u18*u8 := by linear_combination 2*h7 + 4/3*h8 + 1/3*(mul_pos h28 h29) + (mul_nonneg h27.le h15) + 2/3*(mul_nonneg h28.le h16)
  have h31 : (0:ℝ) ≤ u12*u17*u19 - u17*u18*u8 := by linear_combination (mul_nonneg h12 h30)
  have h32 : y3 ≤ y4 := by linear_combination h31 + h25 - ey4
  exact h32

/-- component 0 geometric residual is nonpositive -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((n 0) - (s 0)) - ((u 16) * ((u 0) - (u 4)))) ≤ (0:ℝ)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 59) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) _ _ _ _ (0:ℝ) (Graph.row wf s u 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s u 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 27 31) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 37 62 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 24 ⟨.ge, 12, 61⟩ rfl) (h.get 25 ⟨.le, 12, 62⟩ rfl) (h.get 32 ⟨.ge, 16, 63⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) (h.get 45 ⟨.le, 22, 62⟩ rfl) (h.get 46 ⟨.ge, 23, 62⟩ rfl) rfl rfl rfl rfl (by norm_num)

theorem core2 (s0 u0 u4 u8 u12 u16 u17 u18 u19 x25 x26 x27 x28 x29 x30 x31 x32 S0 U0 U4 U8 U12 U16 U17 U18 U19 X25 X26 X27 X28 X29 X30 X31 X32 : ℝ)
    (ex25 : x25 = (u0 - u4))
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (u8 * u18))
    (ex29 : x29 = (u12 * u19))
    (ex30 : x30 = (x28 - x29))
    (ex31 : x31 = (u17 * x30))
    (ex32 : x32 = (x27 + x31))
    (eU0 : U0 = u0)
    (eU4 : U4 = u4)
    (eU8 : U8 = u8)
    (eU12 : U12 = u12)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX25 : X25 = (U0 - U4))
    (eX26 : X26 = (U16 * X25))
    (eX27 : X27 = (S0 + X26))
    (eX28 : X28 = (U8 * U18))
    (eX29 : X29 = (U12 * U19))
    (eX30 : X30 = (X28 - X29))
    (eX31 : X31 = (U17 * X30))
    (eX32 : X32 = (X27 + X31))
    (hl : s0 ≤ S0)
    : x32 ≤ X32 := by
  have h20 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
  have h21 : x26 = u0*u16 - u16*u4 := by linear_combination ex26 + (u16)*ex25
  have h22 : x27 = s0 + u0*u16 - u16*u4 := by linear_combination ex27 + h21
  have h23 : x30 = -u12*u19 + u18*u8 := by linear_combination ex30 + ex28 - ex29
  have h24 : x31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination ex31 + (u17)*h23
  have h25 : x32 = s0 + u0*u16 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination ex32 + h22 + h24
  have h26 : X25 = u0 - u4 := by linear_combination eX25 + eU0 - eU4
  have h27 : X26 = u0*u16 - u16*u4 := by linear_combination eX26 + (X25)*eU16 + (u16)*h26
  have h28 : X27 = S0 + u0*u16 - u16*u4 := by linear_combination eX27 + h27
  have h29 : X28 = u18*u8 := by linear_combination eX28 + (U18)*eU8 + (u8)*eU18
  have h30 : X29 = u12*u19 := by linear_combination eX29 + (U19)*eU12 + (u12)*eU19
  have h31 : X30 = -u12*u19 + u18*u8 := by linear_combination eX30 + h29 - h30
  have h32 : X31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination eX31 + (X30)*eU17 + (u17)*h31
  have h33 : X32 = S0 + u0*u16 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination eX32 + h28 + h32
  have h34 : x32 ≤ X32 := by linear_combination h20 + h25 - h33
  exact h34

/-- component 0 grows with its old value -/
def Fact2 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 0) ≤ (n' 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact2 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact2
  intro hs hu le
  exact core2 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s' u' 0) (g.valR s' u' 4) (g.valR s' u' 8) (g.valR s' u' 12) (g.valR s' u' 16) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (Graph.row wf s u 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s u 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 27 31) rfl rfl) ((Graph.input wf s' u' 0 4 rfl rfl).trans ((hu 0).trans (Graph.input wf s u 0 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 8 rfl rfl).trans ((hu 4).trans (Graph.input wf s u 4 8 rfl rfl).symm)) ((Graph.input wf s' u' 8 12 rfl rfl).trans ((hu 8).trans (Graph.input wf s u 8 12 rfl rfl).symm)) ((Graph.input wf s' u' 12 16 rfl rfl).trans ((hu 12).trans (Graph.input wf s u 12 16 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s' u' 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s' u' 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s' u' 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s' u' 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s' u' 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s' u' 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s' u' 7 32 (.bin .add 27 31) rfl rfl) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

theorem core3 (s0 u0 u4 u8 u12 u16 u17 u18 u19 x25 x26 x27 x28 x29 x30 x31 x32 x59 S0 U0 U4 U8 U12 U16 U17 U18 U19 X25 X26 X27 X28 X29 X30 X31 X32 : ℝ)
    (ex25 : x25 = (u0 - u4))
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (u8 * u18))
    (ex29 : x29 = (u12 * u19))
    (ex30 : x30 = (x28 - x29))
    (ex31 : x31 = (u17 * x30))
    (ex32 : x32 = (x27 + x31))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g40 : x59 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU4 : U4 = u4)
    (eU8 : U8 = u8)
    (eU12 : U12 = u12)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX25 : X25 = (U0 - U4))
    (eX26 : X26 = (U16 * X25))
    (eX27 : X27 = (S0 + X26))
    (eX28 : X28 = (U8 * U18))
    (eX29 : X29 = (U12 * U19))
    (eX30 : X30 = (X28 - X29))
    (eX31 : X31 = (U17 * X30))
    (eX32 : X32 = (X27 + X31))
    (hl : u0 ≤ U0)
    : x32 ≤ X32 := by
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex59
  have h20 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
  have h21 : x26 = u0*u16 - u16*u4 := by linear_combination ex26 + (u16)*ex25
  have h22 : x27 = s0 + u0*u16 - u16*u4 := by linear_combination ex27 + h21
  have h23 : x30 = -u12*u19 + u18*u8 := by linear_combination ex30 + ex28 - ex29
  have h24 : x31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination ex31 + (u17)*h23
  have h25 : x32 = s0 + u0*u16 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination ex32 + h22 + h24
  have h26 : X25 = U0 - u4 := by linear_combination eX25 - eU4
  have h27 : X26 = U0*u16 - u16*u4 := by linear_combination eX26 + (X25)*eU16 + (u16)*h26
  have h28 : X27 = U0*u16 + s0 - u16*u4 := by linear_combination eX27 + eS0 + h27
  have h29 : X28 = u18*u8 := by linear_combination eX28 + (U18)*eU8 + (u8)*eU18
  have h30 : X29 = u12*u19 := by linear_combination eX29 + (U19)*eU12 + (u12)*eU19
  have h31 : X30 = -u12*u19 + u18*u8 := by linear_combination eX30 + h29 - h30
  have h32 : X31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination eX31 + (X30)*eU17 + (u17)*h31
  have h33 : X32 = U0*u16 + s0 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination eX32 + h28 + h32
  have h36 : (0:ℝ) ≤ U0*u16 - u0*u16 := by linear_combination (mul_nonneg h10 h20)
  have h37 : x32 ≤ X32 := by linear_combination h36 + h25 - h33
  exact h37

/-- component 0 grows with input a -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n 0) ≤ (n' 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 59) (g.valR s' u' 0) (g.valR s' u' 4) (g.valR s' u' 8) (g.valR s' u' 12) (g.valR s' u' 16) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (Graph.row wf s u 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s u 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 27 31) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 40 ⟨.ge, 20, 59⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 4 8 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 8 rfl rfl).symm)) ((Graph.input wf s' u' 8 12 rfl rfl).trans ((hu 8 (by decide)).trans (Graph.input wf s u 8 12 rfl rfl).symm)) ((Graph.input wf s' u' 12 16 rfl rfl).trans ((hu 12 (by decide)).trans (Graph.input wf s u 12 16 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s' u' 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s' u' 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s' u' 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s' u' 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s' u' 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s' u' 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s' u' 7 32 (.bin .add 27 31) rfl rfl) ((Graph.input wf s u 0 4 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 4 rfl rfl).symm))

theorem core4 (s0 u0 u4 u8 u12 u16 u17 u18 u19 x25 x26 x27 x28 x29 x30 x31 x32 x59 S0 U0 U4 U8 U12 U16 U17 U18 U19 X25 X26 X27 X28 X29 X30 X31 X32 : ℝ)
    (ex25 : x25 = (u0 - u4))
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (u8 * u18))
    (ex29 : x29 = (u12 * u19))
    (ex30 : x30 = (x28 - x29))
    (ex31 : x31 = (u17 * x30))
    (ex32 : x32 = (x27 + x31))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g40 : x59 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eU8 : U8 = u8)
    (eU12 : U12 = u12)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX25 : X25 = (U0 - U4))
    (eX26 : X26 = (U16 * X25))
    (eX27 : X27 = (S0 + X26))
    (eX28 : X28 = (U8 * U18))
    (eX29 : X29 = (U12 * U19))
    (eX30 : X30 = (X28 - X29))
    (eX31 : X31 = (U17 * X30))
    (eX32 : X32 = (X27 + X31))
    (hl : u4 ≤ U4)
    : X32 ≤ x32 := by
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex59
  have h20 : (0:ℝ) ≤ U4 - u4 := by linear_combination hl
  have h21 : X25 = -U4 + u0 := by linear_combination eX25 + eU0
  have h22 : X26 = -U4*u16 + u0*u16 := by linear_combination eX26 + (X25)*eU16 + (u16)*h21
  have h23 : X27 = -U4*u16 + s0 + u0*u16 := by linear_combination eX27 + eS0 + h22
  have h24 : X28 = u18*u8 := by linear_combination eX28 + (U18)*eU8 + (u8)*eU18
  have h25 : X29 = u12*u19 := by linear_combination eX29 + (U19)*eU12 + (u12)*eU19
  have h26 : X30 = -u12*u19 + u18*u8 := by linear_combination eX30 + h24 - h25
  have h27 : X31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination eX31 + (X30)*eU17 + (u17)*h26
  have h28 : X32 = -U4*u16 + s0 + u0*u16 - u12*u17*u19 + u17*u18*u8 := by linear_combination eX32 + h23 + h27
  have h29 : x26 = u0*u16 - u16*u4 := by linear_combination ex26 + (u16)*ex25
  have h30 : x27 = s0 + u0*u16 - u16*u4 := by linear_combination ex27 + h29
  have h31 : x30 = -u12*u19 + u18*u8 := by linear_combination ex30 + ex28 - ex29
  have h32 : x31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination ex31 + (u17)*h31
  have h33 : x32 = s0 + u0*u16 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination ex32 + h30 + h32
  have h34 : (0:ℝ) ≤ U4*u16 - u16*u4 := by linear_combination (mul_nonneg h10 h20)
  have h35 : X32 ≤ x32 := by linear_combination h34 + h28 - h33
  exact h35

/-- component 0 falls with input b -/
def Fact4 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 4 → u' i = u i) → u 4 ≤ u' 4 → (n' 0) ≤ (n 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact4 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact4
  intro hs hu le
  exact core4 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 59) (g.valR s' u' 0) (g.valR s' u' 4) (g.valR s' u' 8) (g.valR s' u' 12) (g.valR s' u' 16) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (Graph.row wf s u 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s u 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 27 31) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 40 ⟨.ge, 20, 59⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 4 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 4 rfl rfl).symm)) ((Graph.input wf s' u' 8 12 rfl rfl).trans ((hu 8 (by decide)).trans (Graph.input wf s u 8 12 rfl rfl).symm)) ((Graph.input wf s' u' 12 16 rfl rfl).trans ((hu 12 (by decide)).trans (Graph.input wf s u 12 16 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s' u' 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s' u' 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s' u' 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s' u' 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s' u' 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s' u' 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s' u' 7 32 (.bin .add 27 31) rfl rfl) ((Graph.input wf s u 4 8 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 4 8 rfl rfl).symm))

theorem core5 (s0 u0 u4 u8 u12 u16 u17 u18 u19 x25 x26 x27 x28 x29 x30 x31 x32 x59 x61 S0 U0 U4 U8 U12 U16 U17 U18 U19 X25 X26 X27 X28 X29 X30 X31 X32 : ℝ)
    (ex25 : x25 = (u0 - u4))
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (u8 * u18))
    (ex29 : x29 = (u12 * u19))
    (ex30 : x30 = (x28 - x29))
    (ex31 : x31 = (u17 * x30))
    (ex32 : x32 = (x27 + x31))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g8 : x61 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g16 : x59 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g17 : u4 ≤ x61 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eU4 : U4 = u4)
    (eU8 : U8 = u8)
    (eU12 : U12 = u12)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX25 : X25 = (U0 - U4))
    (eX26 : X26 = (U16 * X25))
    (eX27 : X27 = (S0 + X26))
    (eX28 : X28 = (U8 * U18))
    (eX29 : X29 = (U12 * U19))
    (eX30 : X30 = (X28 - X29))
    (eX31 : X31 = (U17 * X30))
    (eX32 : X32 = (X27 + X31))
    (hl : u16 ≤ U16)
    : x32 ≤ X32 := by
  have h2 : (0:ℝ) ≤ -1 + u0 := by linear_combination g8 - ex61
  have h4 : (0:ℝ) ≤ u4 := by linear_combination g16 - ex59
  have h5 : (0:ℝ) ≤ 1 - u4 := by linear_combination g17 + ex61
  have h20 : (0:ℝ) ≤ U16 - u16 := by linear_combination hl
  have h21 : x26 = u0*u16 - u16*u4 := by linear_combination ex26 + (u16)*ex25
  have h22 : x27 = s0 + u0*u16 - u16*u4 := by linear_combination ex27 + h21
  have h23 : x30 = -u12*u19 + u18*u8 := by linear_combination ex30 + ex28 - ex29
  have h24 : x31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination ex31 + (u17)*h23
  have h25 : x32 = s0 + u0*u16 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination ex32 + h22 + h24
  have h26 : X25 = u0 - u4 := by linear_combination eX25 + eU0 - eU4
  have h27 : X26 = U16*u0 - U16*u4 := by linear_combination eX26 + (U16)*h26
  have h28 : X27 = U16*u0 - U16*u4 + s0 := by linear_combination eX27 + eS0 + h27
  have h29 : X28 = u18*u8 := by linear_combination eX28 + (U18)*eU8 + (u8)*eU18
  have h30 : X29 = u12*u19 := by linear_combination eX29 + (U19)*eU12 + (u12)*eU19
  have h31 : X30 = -u12*u19 + u18*u8 := by linear_combination eX30 + h29 - h30
  have h32 : X31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination eX31 + (X30)*eU17 + (u17)*h31
  have h33 : X32 = U16*u0 - U16*u4 + s0 - u12*u17*u19 + u17*u18*u8 := by linear_combination eX32 + h28 + h32
  have h34 : (0:ℝ) < u0 := by linear_combination h2
  have h35 : (0:ℝ) ≤ u0 - u4 := by linear_combination (mul_nonneg h34.le h5) + (mul_nonneg h4 h2)
  have h36 : (0:ℝ) ≤ U16*u0 - U16*u4 - u0*u16 + u16*u4 := by linear_combination (mul_nonneg h20 h35)
  have h37 : x32 ≤ X32 := by linear_combination h36 + h25 - h33
  exact h37

/-- component 0 grows with tx -/
def Fact5 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 16 → u' i = u i) → u 16 ≤ u' 16 → (n 0) ≤ (n' 0)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact5 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact5
  intro hs hu le
  exact core5 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 59) (g.valR s u 61) (g.valR s' u' 0) (g.valR s' u' 4) (g.valR s' u' 8) (g.valR s' u' 12) (g.valR s' u' 16) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (Graph.row wf s u 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s u 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 27 31) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 8 ⟨.ge, 4, 61⟩ rfl) (h.get 16 ⟨.ge, 8, 59⟩ rfl) (h.get 17 ⟨.le, 8, 61⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 4 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 8 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 8 rfl rfl).symm)) ((Graph.input wf s' u' 8 12 rfl rfl).trans ((hu 8 (by decide)).trans (Graph.input wf s u 8 12 rfl rfl).symm)) ((Graph.input wf s' u' 12 16 rfl rfl).trans ((hu 12 (by decide)).trans (Graph.input wf s u 12 16 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s' u' 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s' u' 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s' u' 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s' u' 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s' u' 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s' u' 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s' u' 7 32 (.bin .add 27 31) rfl rfl) ((Graph.input wf s u 16 20 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 16 20 rfl rfl).symm))

theorem core6 (s0 u0 u4 u8 u12 u16 u17 u18 u19 x25 x26 x27 x28 x29 x30 x31 x32 x61 x62 x63 S0 U0 U4 U8 U12 U16 U17 U18 U19 X25 X26 X27 X28 X29 X30 X31 X32 : ℝ)
    (ex25 : x25 = (u0 - u4))
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (u8 * u18))
    (ex29 : x29 = (u12 * u19))
    (ex30 : x30 = (x28 - x29))
    (ex31 : x31 = (u17 * x30))
    (ex32 : x32 = (x27 + x31))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g24 : x61 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g32 : x63 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g45 : u18 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g46 : x62 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eU4 : U4 = u4)
    (eU8 : U8 = u8)
    (eU12 : U12 = u12)
    (eU16 : U16 = u16)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX25 : X25 = (U0 - U4))
    (eX26 : X26 = (U16 * X25))
    (eX27 : X27 = (S0 + X26))
    (eX28 : X28 = (U8 * U18))
    (eX29 : X29 = (U12 * U19))
    (eX30 : X30 = (X28 - X29))
    (eX31 : X31 = (U17 * X30))
    (eX32 : X32 = (X27 + X31))
    (hl : u17 ≤ U17)
    : X32 ≤ x32 := by
  have h6 : (0:ℝ) ≤ -1 + u8 := by linear_combination g24 - ex61
  have h7 : (0:ℝ) ≤ 2 - u8 := by linear_combination g25 + ex62
  have h8 : (0:ℝ) ≤ -3 + u12 := by linear_combination g32 - ex63
  have h15 : (0:ℝ) ≤ 2 - u18 := by linear_combination g45 + ex62
  have h16 : (0:ℝ) ≤ -2 + u19 := by linear_combination g46 - ex62
  have h20 : (0:ℝ) ≤ U17 - u17 := by linear_combination hl
  have h21 : X25 = u0 - u4 := by linear_combination eX25 + eU0 - eU4
  have h22 : X26 = u0*u16 - u16*u4 := by linear_combination eX26 + (X25)*eU16 + (u16)*h21
  have h23 : X27 = s0 + u0*u16 - u16*u4 := by linear_combination eX27 + eS0 + h22
  have h24 : X28 = u18*u8 := by linear_combination eX28 + (U18)*eU8 + (u8)*eU18
  have h25 : X29 = u12*u19 := by linear_combination eX29 + (U19)*eU12 + (u12)*eU19
  have h26 : X30 = -u12*u19 + u18*u8 := by linear_combination eX30 + h24 - h25
  have h27 : X31 = -U17*u12*u19 + U17*u18*u8 := by linear_combination eX31 + (U17)*h26
  have h28 : X32 = -U17*u12*u19 + U17*u18*u8 + s0 + u0*u16 - u16*u4 := by linear_combination eX32 + h23 + h27
  have h29 : x26 = u0*u16 - u16*u4 := by linear_combination ex26 + (u16)*ex25
  have h30 : x27 = s0 + u0*u16 - u16*u4 := by linear_combination ex27 + h29
  have h31 : x30 = -u12*u19 + u18*u8 := by linear_combination ex30 + ex28 - ex29
  have h32 : x31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination ex31 + (u17)*h31
  have h33 : x32 = s0 + u0*u16 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination ex32 + h30 + h32
  have h35 : (0:ℝ) < u8 := by linear_combination h6
  have h36 : (0:ℝ) < u12 := by linear_combination h8
  have h37 : (0:ℝ) < u19 := by linear_combination h16
  have h38 : (0:ℝ) ≤ u12*u19 - u18*u8 := by linear_combination 2*h7 + 4/3*h8 + 1/3*(mul_pos h36 h37) + 2/3*(mul_nonneg h36.le h16) + (mul_nonneg h35.le h15)
  have h39 : (0:ℝ) ≤ U17*u12*u19 - U17*u18*u8 - u12*u17*u19 + u17*u18*u8 := by linear_combination (mul_nonneg h20 h38)
  have h40 : X32 ≤ x32 := by linear_combination h39 + h28 - h33
  exact h40

/-- component 0 falls with tr -/
def Fact6 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 17 → u' i = u i) → u 17 ≤ u' 17 → (n' 0) ≤ (n 0)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact6 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact6
  intro hs hu le
  exact core6 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s' u' 0) (g.valR s' u' 4) (g.valR s' u' 8) (g.valR s' u' 12) (g.valR s' u' 16) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (Graph.row wf s u 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s u 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 27 31) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 37 62 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 24 ⟨.ge, 12, 61⟩ rfl) (h.get 25 ⟨.le, 12, 62⟩ rfl) (h.get 32 ⟨.ge, 16, 63⟩ rfl) (h.get 45 ⟨.le, 22, 62⟩ rfl) (h.get 46 ⟨.ge, 23, 62⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 4 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 8 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 8 rfl rfl).symm)) ((Graph.input wf s' u' 8 12 rfl rfl).trans ((hu 8 (by decide)).trans (Graph.input wf s u 8 12 rfl rfl).symm)) ((Graph.input wf s' u' 12 16 rfl rfl).trans ((hu 12 (by decide)).trans (Graph.input wf s u 12 16 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s' u' 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s' u' 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s' u' 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s' u' 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s' u' 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s' u' 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s' u' 7 32 (.bin .add 27 31) rfl rfl) ((Graph.input wf s u 17 21 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 17 21 rfl rfl).symm))

theorem core7 (s0 u0 u4 u8 u12 u16 u17 u18 u19 x25 x26 x27 x28 x29 x30 x31 x32 x59 x61 S0 U0 U4 U8 U12 U16 U17 U18 U19 X25 X26 X27 X28 X29 X30 X31 X32 : ℝ)
    (ex25 : x25 = (u0 - u4))
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (u8 * u18))
    (ex29 : x29 = (u12 * u19))
    (ex30 : x30 = (x28 - x29))
    (ex31 : x31 = (u17 * x30))
    (ex32 : x32 = (x27 + x31))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g24 : x61 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eU4 : U4 = u4)
    (eU8 : U8 = u8)
    (eU12 : U12 = u12)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU19 : U19 = u19)
    (eX25 : X25 = (U0 - U4))
    (eX26 : X26 = (U16 * X25))
    (eX27 : X27 = (S0 + X26))
    (eX28 : X28 = (U8 * U18))
    (eX29 : X29 = (U12 * U19))
    (eX30 : X30 = (X28 - X29))
    (eX31 : X31 = (U17 * X30))
    (eX32 : X32 = (X27 + X31))
    (hl : u18 ≤ U18)
    : x32 ≤ X32 := by
  have h6 : (0:ℝ) ≤ -1 + u8 := by linear_combination g24 - ex61
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h20 : (0:ℝ) ≤ U18 - u18 := by linear_combination hl
  have h21 : x26 = u0*u16 - u16*u4 := by linear_combination ex26 + (u16)*ex25
  have h22 : x27 = s0 + u0*u16 - u16*u4 := by linear_combination ex27 + h21
  have h23 : x30 = -u12*u19 + u18*u8 := by linear_combination ex30 + ex28 - ex29
  have h24 : x31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination ex31 + (u17)*h23
  have h25 : x32 = s0 + u0*u16 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination ex32 + h22 + h24
  have h26 : X25 = u0 - u4 := by linear_combination eX25 + eU0 - eU4
  have h27 : X26 = u0*u16 - u16*u4 := by linear_combination eX26 + (X25)*eU16 + (u16)*h26
  have h28 : X27 = s0 + u0*u16 - u16*u4 := by linear_combination eX27 + eS0 + h27
  have h29 : X28 = U18*u8 := by linear_combination eX28 + (U18)*eU8
  have h30 : X29 = u12*u19 := by linear_combination eX29 + (U19)*eU12 + (u12)*eU19
  have h31 : X30 = U18*u8 - u12*u19 := by linear_combination eX30 + h29 - h30
  have h32 : X31 = U18*u17*u8 - u12*u17*u19 := by linear_combination eX31 + (X30)*eU17 + (u17)*h31
  have h33 : X32 = U18*u17*u8 + s0 + u0*u16 - u12*u17*u19 - u16*u4 := by linear_combination eX32 + h28 + h32
  have h35 : (0:ℝ) < u8 := by linear_combination h6
  have h37 : (0:ℝ) ≤ U18*u17*u8 - u17*u18*u8 := by linear_combination (mul_nonneg (mul_nonneg h12 h35.le) h20)
  have h38 : x32 ≤ X32 := by linear_combination h37 + h25 - h33
  exact h38

/-- component 0 grows with inner weight -/
def Fact7 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 18 → u' i = u i) → u 18 ≤ u' 18 → (n 0) ≤ (n' 0)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact7 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact7
  intro hs hu le
  exact core7 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 59) (g.valR s u 61) (g.valR s' u' 0) (g.valR s' u' 4) (g.valR s' u' 8) (g.valR s' u' 12) (g.valR s' u' 16) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (Graph.row wf s u 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s u 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 27 31) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 24 ⟨.ge, 12, 61⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 4 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 8 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 8 rfl rfl).symm)) ((Graph.input wf s' u' 8 12 rfl rfl).trans ((hu 8 (by decide)).trans (Graph.input wf s u 8 12 rfl rfl).symm)) ((Graph.input wf s' u' 12 16 rfl rfl).trans ((hu 12 (by decide)).trans (Graph.input wf s u 12 16 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s' u' 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s' u' 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s' u' 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s' u' 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s' u' 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s' u' 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s' u' 7 32 (.bin .add 27 31) rfl rfl) ((Graph.input wf s u 18 22 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 18 22 rfl rfl).symm))

theorem core8 (s0 u0 u4 u8 u12 u16 u17 u18 u19 x25 x26 x27 x28 x29 x30 x31 x32 x59 x63 S0 U0 U4 U8 U12 U16 U17 U18 U19 X25 X26 X27 X28 X29 X30 X31 X32 : ℝ)
    (ex25 : x25 = (u0 - u4))
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (u8 * u18))
    (ex29 : x29 = (u12 * u19))
    (ex30 : x30 = (x28 - x29))
    (ex31 : x31 = (u17 * x30))
    (ex32 : x32 = (x27 + x31))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g32 : x63 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eU4 : U4 = u4)
    (eU8 : U8 = u8)
    (eU12 : U12 = u12)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eX25 : X25 = (U0 - U4))
    (eX26 : X26 = (U16 * X25))
    (eX27 : X27 = (S0 + X26))
    (eX28 : X28 = (U8 * U18))
    (eX29 : X29 = (U12 * U19))
    (eX30 : X30 = (X28 - X29))
    (eX31 : X31 = (U17 * X30))
    (eX32 : X32 = (X27 + X31))
    (hl : u19 ≤ U19)
    : X32 ≤ x32 := by
  have h8 : (0:ℝ) ≤ -3 + u12 := by linear_combination g32 - ex63
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h20 : (0:ℝ) ≤ U19 - u19 := by linear_combination hl
  have h21 : X25 = u0 - u4 := by linear_combination eX25 + eU0 - eU4
  have h22 : X26 = u0*u16 - u16*u4 := by linear_combination eX26 + (X25)*eU16 + (u16)*h21
  have h23 : X27 = s0 + u0*u16 - u16*u4 := by linear_combination eX27 + eS0 + h22
  have h24 : X28 = u18*u8 := by linear_combination eX28 + (U18)*eU8 + (u8)*eU18
  have h25 : X29 = U19*u12 := by linear_combination eX29 + (U19)*eU12
  have h26 : X30 = -U19*u12 + u18*u8 := by linear_combination eX30 + h24 - h25
  have h27 : X31 = -U19*u12*u17 + u17*u18*u8 := by linear_combination eX31 + (X30)*eU17 + (u17)*h26
  have h28 : X32 = -U19*u12*u17 + s0 + u0*u16 - u16*u4 + u17*u18*u8 := by linear_combination eX32 + h23 + h27
  have h29 : x26 = u0*u16 - u16*u4 := by linear_combination ex26 + (u16)*ex25
  have h30 : x27 = s0 + u0*u16 - u16*u4 := by linear_combination ex27 + h29
  have h31 : x30 = -u12*u19 + u18*u8 := by linear_combination ex30 + ex28 - ex29
  have h32 : x31 = -u12*u17*u19 + u17*u18*u8 := by linear_combination ex31 + (u17)*h31
  have h33 : x32 = s0 + u0*u16 - u12*u17*u19 - u16*u4 + u17*u18*u8 := by linear_combination ex32 + h30 + h32
  have h34 : (0:ℝ) < u12 := by linear_combination h8
  have h36 : (0:ℝ) ≤ U19*u12*u17 - u12*u17*u19 := by linear_combination (mul_nonneg (mul_nonneg h34.le h12) h20)
  have h37 : X32 ≤ x32 := by linear_combination h36 + h28 - h33
  exact h37

/-- component 0 falls with outer weight -/
def Fact8 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 19 → u' i = u i) → u 19 ≤ u' 19 → (n' 0) ≤ (n 0)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact8 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact8
  intro hs hu le
  exact core8 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 59) (g.valR s u 63) (g.valR s' u' 0) (g.valR s' u' 4) (g.valR s' u' 8) (g.valR s' u' 12) (g.valR s' u' 16) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (Graph.row wf s u 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s u 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 27 31) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 32 ⟨.ge, 16, 63⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 4 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 8 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 8 rfl rfl).symm)) ((Graph.input wf s' u' 8 12 rfl rfl).trans ((hu 8 (by decide)).trans (Graph.input wf s u 8 12 rfl rfl).symm)) ((Graph.input wf s' u' 12 16 rfl rfl).trans ((hu 12 (by decide)).trans (Graph.input wf s u 12 16 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) (Graph.row wf s' u' 0 25 (.bin .sub 4 8) rfl rfl) (Graph.row wf s' u' 1 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s' u' 2 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s' u' 3 28 (.bin .mul 12 22) rfl rfl) (Graph.row wf s' u' 4 29 (.bin .mul 16 23) rfl rfl) (Graph.row wf s' u' 5 30 (.bin .sub 28 29) rfl rfl) (Graph.row wf s' u' 6 31 (.bin .mul 21 30) rfl rfl) (Graph.row wf s' u' 7 32 (.bin .add 27 31) rfl rfl) ((Graph.input wf s u 19 23 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 19 23 rfl rfl).symm))

theorem core9 (s1 u1 u5 u9 u13 u16 u17 u18 u19 x33 x34 x35 x36 x37 x38 x39 x40 x59 x61 x62 x63 y0 y1 y2 y3 y4 : ℝ)
    (ex33 : x33 = (u1 - u5))
    (ex34 : x34 = (u16 * x33))
    (ex35 : x35 = (s1 + x34))
    (ex36 : x36 = (u9 * u18))
    (ex37 : x37 = (u13 * u19))
    (ex38 : x38 = (x36 - x37))
    (ex39 : x39 = (u17 * x38))
    (ex40 : x40 = (x35 + x39))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g26 : x61 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g27 : u9 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g34 : x63 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g45 : u18 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g46 : x62 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u1 - u5))
    (ey1 : y1 = (u16 * y0))
    (ey2 : y2 = (x40 - s1))
    (ey3 : y3 = (y2 - y1))
    (ey4 : y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y3 ≤ y4 := by
  have h6 : (0:ℝ) ≤ -1 + u9 := by linear_combination g26 - ex61
  have h7 : (0:ℝ) ≤ 2 - u9 := by linear_combination g27 + ex62
  have h8 : (0:ℝ) ≤ -3 + u13 := by linear_combination g34 - ex63
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h15 : (0:ℝ) ≤ 2 - u18 := by linear_combination g45 + ex62
  have h16 : (0:ℝ) ≤ -2 + u19 := by linear_combination g46 - ex62
  have h18 : x34 = u1*u16 - u16*u5 := by linear_combination ex34 + (u16)*ex33
  have h19 : x35 = s1 + u1*u16 - u16*u5 := by linear_combination ex35 + h18
  have h20 : x38 = -u13*u19 + u18*u9 := by linear_combination ex38 + ex36 - ex37
  have h21 : x39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination ex39 + (u17)*h20
  have h22 : x40 = s1 + u1*u16 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination ex40 + h19 + h21
  have h23 : y2 = u1*u16 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination ey2 + h22
  have h24 : y1 = u1*u16 - u16*u5 := by linear_combination ey1 + (u16)*ey0
  have h25 : y3 = -u13*u17*u19 + u17*u18*u9 := by linear_combination ey3 + h23 - h24
  have h27 : (0:ℝ) < u9 := by linear_combination h6
  have h28 : (0:ℝ) < u13 := by linear_combination h8
  have h29 : (0:ℝ) < u19 := by linear_combination h16
  have h30 : (0:ℝ) ≤ u13*u19 - u18*u9 := by linear_combination 2*h7 + 4/3*h8 + 1/3*(mul_pos h28 h29) + (mul_nonneg h27.le h15) + 2/3*(mul_nonneg h28.le h16)
  have h31 : (0:ℝ) ≤ u13*u17*u19 - u17*u18*u9 := by linear_combination (mul_nonneg h12 h30)
  have h32 : y3 ≤ y4 := by linear_combination h31 + h25 - ey4
  exact h32

/-- component 1 geometric residual is nonpositive -/
def Fact9 (s u n : Nat → ℝ) : Prop := (((n 1) - (s 1)) - ((u 16) * ((u 1) - (u 5)))) ≤ (0:ℝ)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl)]
  exact core9 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 59) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) _ _ _ _ (0:ℝ) (Graph.row wf s u 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s u 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 35 39) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 37 62 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 26 ⟨.ge, 13, 61⟩ rfl) (h.get 27 ⟨.le, 13, 62⟩ rfl) (h.get 34 ⟨.ge, 17, 63⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) (h.get 45 ⟨.le, 22, 62⟩ rfl) (h.get 46 ⟨.ge, 23, 62⟩ rfl) rfl rfl rfl rfl (by norm_num)

theorem core10 (s1 u1 u5 u9 u13 u16 u17 u18 u19 x33 x34 x35 x36 x37 x38 x39 x40 S1 U1 U5 U9 U13 U16 U17 U18 U19 X33 X34 X35 X36 X37 X38 X39 X40 : ℝ)
    (ex33 : x33 = (u1 - u5))
    (ex34 : x34 = (u16 * x33))
    (ex35 : x35 = (s1 + x34))
    (ex36 : x36 = (u9 * u18))
    (ex37 : x37 = (u13 * u19))
    (ex38 : x38 = (x36 - x37))
    (ex39 : x39 = (u17 * x38))
    (ex40 : x40 = (x35 + x39))
    (eU1 : U1 = u1)
    (eU5 : U5 = u5)
    (eU9 : U9 = u9)
    (eU13 : U13 = u13)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX33 : X33 = (U1 - U5))
    (eX34 : X34 = (U16 * X33))
    (eX35 : X35 = (S1 + X34))
    (eX36 : X36 = (U9 * U18))
    (eX37 : X37 = (U13 * U19))
    (eX38 : X38 = (X36 - X37))
    (eX39 : X39 = (U17 * X38))
    (eX40 : X40 = (X35 + X39))
    (hl : s1 ≤ S1)
    : x40 ≤ X40 := by
  have h20 : (0:ℝ) ≤ S1 - s1 := by linear_combination hl
  have h21 : x34 = u1*u16 - u16*u5 := by linear_combination ex34 + (u16)*ex33
  have h22 : x35 = s1 + u1*u16 - u16*u5 := by linear_combination ex35 + h21
  have h23 : x38 = -u13*u19 + u18*u9 := by linear_combination ex38 + ex36 - ex37
  have h24 : x39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination ex39 + (u17)*h23
  have h25 : x40 = s1 + u1*u16 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination ex40 + h22 + h24
  have h26 : X33 = u1 - u5 := by linear_combination eX33 + eU1 - eU5
  have h27 : X34 = u1*u16 - u16*u5 := by linear_combination eX34 + (X33)*eU16 + (u16)*h26
  have h28 : X35 = S1 + u1*u16 - u16*u5 := by linear_combination eX35 + h27
  have h29 : X36 = u18*u9 := by linear_combination eX36 + (U18)*eU9 + (u9)*eU18
  have h30 : X37 = u13*u19 := by linear_combination eX37 + (U19)*eU13 + (u13)*eU19
  have h31 : X38 = -u13*u19 + u18*u9 := by linear_combination eX38 + h29 - h30
  have h32 : X39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination eX39 + (X38)*eU17 + (u17)*h31
  have h33 : X40 = S1 + u1*u16 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination eX40 + h28 + h32
  have h34 : x40 ≤ X40 := by linear_combination h20 + h25 - h33
  exact h34

/-- component 1 grows with its old value -/
def Fact10 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 1 → s' i = s i) → (∀ i, u' i = u i) → s 1 ≤ s' 1 → (n 1) ≤ (n' 1)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact10 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact10
  intro hs hu le
  exact core10 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s' u' 1) (g.valR s' u' 5) (g.valR s' u' 9) (g.valR s' u' 13) (g.valR s' u' 17) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (Graph.row wf s u 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s u 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 35 39) rfl rfl) ((Graph.input wf s' u' 1 5 rfl rfl).trans ((hu 1).trans (Graph.input wf s u 1 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 9 rfl rfl).trans ((hu 5).trans (Graph.input wf s u 5 9 rfl rfl).symm)) ((Graph.input wf s' u' 9 13 rfl rfl).trans ((hu 9).trans (Graph.input wf s u 9 13 rfl rfl).symm)) ((Graph.input wf s' u' 13 17 rfl rfl).trans ((hu 13).trans (Graph.input wf s u 13 17 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s' u' 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s' u' 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s' u' 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s' u' 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s' u' 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s' u' 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s' u' 15 40 (.bin .add 35 39) rfl rfl) ((Graph.state wf s u 1 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 1 rfl).symm))

theorem core11 (s1 u1 u5 u9 u13 u16 u17 u18 u19 x33 x34 x35 x36 x37 x38 x39 x40 x59 S1 U1 U5 U9 U13 U16 U17 U18 U19 X33 X34 X35 X36 X37 X38 X39 X40 : ℝ)
    (ex33 : x33 = (u1 - u5))
    (ex34 : x34 = (u16 * x33))
    (ex35 : x35 = (s1 + x34))
    (ex36 : x36 = (u9 * u18))
    (ex37 : x37 = (u13 * u19))
    (ex38 : x38 = (x36 - x37))
    (ex39 : x39 = (u17 * x38))
    (ex40 : x40 = (x35 + x39))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g40 : x59 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (eS1 : S1 = s1)
    (eU5 : U5 = u5)
    (eU9 : U9 = u9)
    (eU13 : U13 = u13)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX33 : X33 = (U1 - U5))
    (eX34 : X34 = (U16 * X33))
    (eX35 : X35 = (S1 + X34))
    (eX36 : X36 = (U9 * U18))
    (eX37 : X37 = (U13 * U19))
    (eX38 : X38 = (X36 - X37))
    (eX39 : X39 = (U17 * X38))
    (eX40 : X40 = (X35 + X39))
    (hl : u1 ≤ U1)
    : x40 ≤ X40 := by
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex59
  have h20 : (0:ℝ) ≤ U1 - u1 := by linear_combination hl
  have h21 : x34 = u1*u16 - u16*u5 := by linear_combination ex34 + (u16)*ex33
  have h22 : x35 = s1 + u1*u16 - u16*u5 := by linear_combination ex35 + h21
  have h23 : x38 = -u13*u19 + u18*u9 := by linear_combination ex38 + ex36 - ex37
  have h24 : x39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination ex39 + (u17)*h23
  have h25 : x40 = s1 + u1*u16 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination ex40 + h22 + h24
  have h26 : X33 = U1 - u5 := by linear_combination eX33 - eU5
  have h27 : X34 = U1*u16 - u16*u5 := by linear_combination eX34 + (X33)*eU16 + (u16)*h26
  have h28 : X35 = U1*u16 + s1 - u16*u5 := by linear_combination eX35 + eS1 + h27
  have h29 : X36 = u18*u9 := by linear_combination eX36 + (U18)*eU9 + (u9)*eU18
  have h30 : X37 = u13*u19 := by linear_combination eX37 + (U19)*eU13 + (u13)*eU19
  have h31 : X38 = -u13*u19 + u18*u9 := by linear_combination eX38 + h29 - h30
  have h32 : X39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination eX39 + (X38)*eU17 + (u17)*h31
  have h33 : X40 = U1*u16 + s1 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination eX40 + h28 + h32
  have h36 : (0:ℝ) ≤ U1*u16 - u1*u16 := by linear_combination (mul_nonneg h10 h20)
  have h37 : x40 ≤ X40 := by linear_combination h36 + h25 - h33
  exact h37

/-- component 1 grows with input a -/
def Fact11 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 1 → u' i = u i) → u 1 ≤ u' 1 → (n 1) ≤ (n' 1)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact11 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact11
  intro hs hu le
  exact core11 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 59) (g.valR s' u' 1) (g.valR s' u' 5) (g.valR s' u' 9) (g.valR s' u' 13) (g.valR s' u' 17) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (Graph.row wf s u 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s u 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 35 39) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 40 ⟨.ge, 20, 59⟩ rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.input wf s' u' 5 9 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 9 rfl rfl).symm)) ((Graph.input wf s' u' 9 13 rfl rfl).trans ((hu 9 (by decide)).trans (Graph.input wf s u 9 13 rfl rfl).symm)) ((Graph.input wf s' u' 13 17 rfl rfl).trans ((hu 13 (by decide)).trans (Graph.input wf s u 13 17 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s' u' 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s' u' 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s' u' 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s' u' 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s' u' 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s' u' 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s' u' 15 40 (.bin .add 35 39) rfl rfl) ((Graph.input wf s u 1 5 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 1 5 rfl rfl).symm))

theorem core12 (s1 u1 u5 u9 u13 u16 u17 u18 u19 x33 x34 x35 x36 x37 x38 x39 x40 x59 S1 U1 U5 U9 U13 U16 U17 U18 U19 X33 X34 X35 X36 X37 X38 X39 X40 : ℝ)
    (ex33 : x33 = (u1 - u5))
    (ex34 : x34 = (u16 * x33))
    (ex35 : x35 = (s1 + x34))
    (ex36 : x36 = (u9 * u18))
    (ex37 : x37 = (u13 * u19))
    (ex38 : x38 = (x36 - x37))
    (ex39 : x39 = (u17 * x38))
    (ex40 : x40 = (x35 + x39))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g40 : x59 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (eS1 : S1 = s1)
    (eU1 : U1 = u1)
    (eU9 : U9 = u9)
    (eU13 : U13 = u13)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX33 : X33 = (U1 - U5))
    (eX34 : X34 = (U16 * X33))
    (eX35 : X35 = (S1 + X34))
    (eX36 : X36 = (U9 * U18))
    (eX37 : X37 = (U13 * U19))
    (eX38 : X38 = (X36 - X37))
    (eX39 : X39 = (U17 * X38))
    (eX40 : X40 = (X35 + X39))
    (hl : u5 ≤ U5)
    : X40 ≤ x40 := by
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex59
  have h20 : (0:ℝ) ≤ U5 - u5 := by linear_combination hl
  have h21 : X33 = -U5 + u1 := by linear_combination eX33 + eU1
  have h22 : X34 = -U5*u16 + u1*u16 := by linear_combination eX34 + (X33)*eU16 + (u16)*h21
  have h23 : X35 = -U5*u16 + s1 + u1*u16 := by linear_combination eX35 + eS1 + h22
  have h24 : X36 = u18*u9 := by linear_combination eX36 + (U18)*eU9 + (u9)*eU18
  have h25 : X37 = u13*u19 := by linear_combination eX37 + (U19)*eU13 + (u13)*eU19
  have h26 : X38 = -u13*u19 + u18*u9 := by linear_combination eX38 + h24 - h25
  have h27 : X39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination eX39 + (X38)*eU17 + (u17)*h26
  have h28 : X40 = -U5*u16 + s1 + u1*u16 - u13*u17*u19 + u17*u18*u9 := by linear_combination eX40 + h23 + h27
  have h29 : x34 = u1*u16 - u16*u5 := by linear_combination ex34 + (u16)*ex33
  have h30 : x35 = s1 + u1*u16 - u16*u5 := by linear_combination ex35 + h29
  have h31 : x38 = -u13*u19 + u18*u9 := by linear_combination ex38 + ex36 - ex37
  have h32 : x39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination ex39 + (u17)*h31
  have h33 : x40 = s1 + u1*u16 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination ex40 + h30 + h32
  have h34 : (0:ℝ) ≤ U5*u16 - u16*u5 := by linear_combination (mul_nonneg h10 h20)
  have h35 : X40 ≤ x40 := by linear_combination h34 + h28 - h33
  exact h35

/-- component 1 falls with input b -/
def Fact12 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 5 → u' i = u i) → u 5 ≤ u' 5 → (n' 1) ≤ (n 1)

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact12 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact12
  intro hs hu le
  exact core12 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 59) (g.valR s' u' 1) (g.valR s' u' 5) (g.valR s' u' 9) (g.valR s' u' 13) (g.valR s' u' 17) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (Graph.row wf s u 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s u 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 35 39) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 40 ⟨.ge, 20, 59⟩ rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.input wf s' u' 1 5 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 5 rfl rfl).symm)) ((Graph.input wf s' u' 9 13 rfl rfl).trans ((hu 9 (by decide)).trans (Graph.input wf s u 9 13 rfl rfl).symm)) ((Graph.input wf s' u' 13 17 rfl rfl).trans ((hu 13 (by decide)).trans (Graph.input wf s u 13 17 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s' u' 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s' u' 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s' u' 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s' u' 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s' u' 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s' u' 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s' u' 15 40 (.bin .add 35 39) rfl rfl) ((Graph.input wf s u 5 9 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 5 9 rfl rfl).symm))

theorem core13 (s1 u1 u5 u9 u13 u16 u17 u18 u19 x33 x34 x35 x36 x37 x38 x39 x40 x59 x61 S1 U1 U5 U9 U13 U16 U17 U18 U19 X33 X34 X35 X36 X37 X38 X39 X40 : ℝ)
    (ex33 : x33 = (u1 - u5))
    (ex34 : x34 = (u16 * x33))
    (ex35 : x35 = (s1 + x34))
    (ex36 : x36 = (u9 * u18))
    (ex37 : x37 = (u13 * u19))
    (ex38 : x38 = (x36 - x37))
    (ex39 : x39 = (u17 * x38))
    (ex40 : x40 = (x35 + x39))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g10 : x61 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g18 : x59 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g19 : u5 ≤ x61 + ((0:ℕ):ℝ)/2^0)
    (eS1 : S1 = s1)
    (eU1 : U1 = u1)
    (eU5 : U5 = u5)
    (eU9 : U9 = u9)
    (eU13 : U13 = u13)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX33 : X33 = (U1 - U5))
    (eX34 : X34 = (U16 * X33))
    (eX35 : X35 = (S1 + X34))
    (eX36 : X36 = (U9 * U18))
    (eX37 : X37 = (U13 * U19))
    (eX38 : X38 = (X36 - X37))
    (eX39 : X39 = (U17 * X38))
    (eX40 : X40 = (X35 + X39))
    (hl : u16 ≤ U16)
    : x40 ≤ X40 := by
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g10 - ex61
  have h4 : (0:ℝ) ≤ u5 := by linear_combination g18 - ex59
  have h5 : (0:ℝ) ≤ 1 - u5 := by linear_combination g19 + ex61
  have h20 : (0:ℝ) ≤ U16 - u16 := by linear_combination hl
  have h21 : x34 = u1*u16 - u16*u5 := by linear_combination ex34 + (u16)*ex33
  have h22 : x35 = s1 + u1*u16 - u16*u5 := by linear_combination ex35 + h21
  have h23 : x38 = -u13*u19 + u18*u9 := by linear_combination ex38 + ex36 - ex37
  have h24 : x39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination ex39 + (u17)*h23
  have h25 : x40 = s1 + u1*u16 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination ex40 + h22 + h24
  have h26 : X33 = u1 - u5 := by linear_combination eX33 + eU1 - eU5
  have h27 : X34 = U16*u1 - U16*u5 := by linear_combination eX34 + (U16)*h26
  have h28 : X35 = U16*u1 - U16*u5 + s1 := by linear_combination eX35 + eS1 + h27
  have h29 : X36 = u18*u9 := by linear_combination eX36 + (U18)*eU9 + (u9)*eU18
  have h30 : X37 = u13*u19 := by linear_combination eX37 + (U19)*eU13 + (u13)*eU19
  have h31 : X38 = -u13*u19 + u18*u9 := by linear_combination eX38 + h29 - h30
  have h32 : X39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination eX39 + (X38)*eU17 + (u17)*h31
  have h33 : X40 = U16*u1 - U16*u5 + s1 - u13*u17*u19 + u17*u18*u9 := by linear_combination eX40 + h28 + h32
  have h34 : (0:ℝ) < u1 := by linear_combination h2
  have h35 : (0:ℝ) ≤ u1 - u5 := by linear_combination (mul_nonneg h34.le h5) + (mul_nonneg h4 h2)
  have h36 : (0:ℝ) ≤ U16*u1 - U16*u5 - u1*u16 + u16*u5 := by linear_combination (mul_nonneg h20 h35)
  have h37 : x40 ≤ X40 := by linear_combination h36 + h25 - h33
  exact h37

/-- component 1 grows with tx -/
def Fact13 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 16 → u' i = u i) → u 16 ≤ u' 16 → (n 1) ≤ (n' 1)

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact13 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact13
  intro hs hu le
  exact core13 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 59) (g.valR s u 61) (g.valR s' u' 1) (g.valR s' u' 5) (g.valR s' u' 9) (g.valR s' u' 13) (g.valR s' u' 17) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (Graph.row wf s u 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s u 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 35 39) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 10 ⟨.ge, 5, 61⟩ rfl) (h.get 18 ⟨.ge, 9, 59⟩ rfl) (h.get 19 ⟨.le, 9, 61⟩ rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.input wf s' u' 1 5 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 9 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 9 rfl rfl).symm)) ((Graph.input wf s' u' 9 13 rfl rfl).trans ((hu 9 (by decide)).trans (Graph.input wf s u 9 13 rfl rfl).symm)) ((Graph.input wf s' u' 13 17 rfl rfl).trans ((hu 13 (by decide)).trans (Graph.input wf s u 13 17 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s' u' 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s' u' 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s' u' 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s' u' 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s' u' 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s' u' 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s' u' 15 40 (.bin .add 35 39) rfl rfl) ((Graph.input wf s u 16 20 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 16 20 rfl rfl).symm))

theorem core14 (s1 u1 u5 u9 u13 u16 u17 u18 u19 x33 x34 x35 x36 x37 x38 x39 x40 x61 x62 x63 S1 U1 U5 U9 U13 U16 U17 U18 U19 X33 X34 X35 X36 X37 X38 X39 X40 : ℝ)
    (ex33 : x33 = (u1 - u5))
    (ex34 : x34 = (u16 * x33))
    (ex35 : x35 = (s1 + x34))
    (ex36 : x36 = (u9 * u18))
    (ex37 : x37 = (u13 * u19))
    (ex38 : x38 = (x36 - x37))
    (ex39 : x39 = (u17 * x38))
    (ex40 : x40 = (x35 + x39))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g26 : x61 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g27 : u9 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g34 : x63 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g45 : u18 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g46 : x62 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (eS1 : S1 = s1)
    (eU1 : U1 = u1)
    (eU5 : U5 = u5)
    (eU9 : U9 = u9)
    (eU13 : U13 = u13)
    (eU16 : U16 = u16)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX33 : X33 = (U1 - U5))
    (eX34 : X34 = (U16 * X33))
    (eX35 : X35 = (S1 + X34))
    (eX36 : X36 = (U9 * U18))
    (eX37 : X37 = (U13 * U19))
    (eX38 : X38 = (X36 - X37))
    (eX39 : X39 = (U17 * X38))
    (eX40 : X40 = (X35 + X39))
    (hl : u17 ≤ U17)
    : X40 ≤ x40 := by
  have h6 : (0:ℝ) ≤ -1 + u9 := by linear_combination g26 - ex61
  have h7 : (0:ℝ) ≤ 2 - u9 := by linear_combination g27 + ex62
  have h8 : (0:ℝ) ≤ -3 + u13 := by linear_combination g34 - ex63
  have h15 : (0:ℝ) ≤ 2 - u18 := by linear_combination g45 + ex62
  have h16 : (0:ℝ) ≤ -2 + u19 := by linear_combination g46 - ex62
  have h20 : (0:ℝ) ≤ U17 - u17 := by linear_combination hl
  have h21 : X33 = u1 - u5 := by linear_combination eX33 + eU1 - eU5
  have h22 : X34 = u1*u16 - u16*u5 := by linear_combination eX34 + (X33)*eU16 + (u16)*h21
  have h23 : X35 = s1 + u1*u16 - u16*u5 := by linear_combination eX35 + eS1 + h22
  have h24 : X36 = u18*u9 := by linear_combination eX36 + (U18)*eU9 + (u9)*eU18
  have h25 : X37 = u13*u19 := by linear_combination eX37 + (U19)*eU13 + (u13)*eU19
  have h26 : X38 = -u13*u19 + u18*u9 := by linear_combination eX38 + h24 - h25
  have h27 : X39 = -U17*u13*u19 + U17*u18*u9 := by linear_combination eX39 + (U17)*h26
  have h28 : X40 = -U17*u13*u19 + U17*u18*u9 + s1 + u1*u16 - u16*u5 := by linear_combination eX40 + h23 + h27
  have h29 : x34 = u1*u16 - u16*u5 := by linear_combination ex34 + (u16)*ex33
  have h30 : x35 = s1 + u1*u16 - u16*u5 := by linear_combination ex35 + h29
  have h31 : x38 = -u13*u19 + u18*u9 := by linear_combination ex38 + ex36 - ex37
  have h32 : x39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination ex39 + (u17)*h31
  have h33 : x40 = s1 + u1*u16 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination ex40 + h30 + h32
  have h35 : (0:ℝ) < u9 := by linear_combination h6
  have h36 : (0:ℝ) < u13 := by linear_combination h8
  have h37 : (0:ℝ) < u19 := by linear_combination h16
  have h38 : (0:ℝ) ≤ u13*u19 - u18*u9 := by linear_combination 2*h7 + 4/3*h8 + 1/3*(mul_pos h36 h37) + 2/3*(mul_nonneg h36.le h16) + (mul_nonneg h35.le h15)
  have h39 : (0:ℝ) ≤ U17*u13*u19 - U17*u18*u9 - u13*u17*u19 + u17*u18*u9 := by linear_combination (mul_nonneg h20 h38)
  have h40 : X40 ≤ x40 := by linear_combination h39 + h28 - h33
  exact h40

/-- component 1 falls with tr -/
def Fact14 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 17 → u' i = u i) → u 17 ≤ u' 17 → (n' 1) ≤ (n 1)

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact14 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact14
  intro hs hu le
  exact core14 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s' u' 1) (g.valR s' u' 5) (g.valR s' u' 9) (g.valR s' u' 13) (g.valR s' u' 17) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (Graph.row wf s u 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s u 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 35 39) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 37 62 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 26 ⟨.ge, 13, 61⟩ rfl) (h.get 27 ⟨.le, 13, 62⟩ rfl) (h.get 34 ⟨.ge, 17, 63⟩ rfl) (h.get 45 ⟨.le, 22, 62⟩ rfl) (h.get 46 ⟨.ge, 23, 62⟩ rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.input wf s' u' 1 5 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 9 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 9 rfl rfl).symm)) ((Graph.input wf s' u' 9 13 rfl rfl).trans ((hu 9 (by decide)).trans (Graph.input wf s u 9 13 rfl rfl).symm)) ((Graph.input wf s' u' 13 17 rfl rfl).trans ((hu 13 (by decide)).trans (Graph.input wf s u 13 17 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s' u' 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s' u' 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s' u' 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s' u' 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s' u' 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s' u' 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s' u' 15 40 (.bin .add 35 39) rfl rfl) ((Graph.input wf s u 17 21 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 17 21 rfl rfl).symm))

theorem core15 (s1 u1 u5 u9 u13 u16 u17 u18 u19 x33 x34 x35 x36 x37 x38 x39 x40 x59 x61 S1 U1 U5 U9 U13 U16 U17 U18 U19 X33 X34 X35 X36 X37 X38 X39 X40 : ℝ)
    (ex33 : x33 = (u1 - u5))
    (ex34 : x34 = (u16 * x33))
    (ex35 : x35 = (s1 + x34))
    (ex36 : x36 = (u9 * u18))
    (ex37 : x37 = (u13 * u19))
    (ex38 : x38 = (x36 - x37))
    (ex39 : x39 = (u17 * x38))
    (ex40 : x40 = (x35 + x39))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g26 : x61 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (eS1 : S1 = s1)
    (eU1 : U1 = u1)
    (eU5 : U5 = u5)
    (eU9 : U9 = u9)
    (eU13 : U13 = u13)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU19 : U19 = u19)
    (eX33 : X33 = (U1 - U5))
    (eX34 : X34 = (U16 * X33))
    (eX35 : X35 = (S1 + X34))
    (eX36 : X36 = (U9 * U18))
    (eX37 : X37 = (U13 * U19))
    (eX38 : X38 = (X36 - X37))
    (eX39 : X39 = (U17 * X38))
    (eX40 : X40 = (X35 + X39))
    (hl : u18 ≤ U18)
    : x40 ≤ X40 := by
  have h6 : (0:ℝ) ≤ -1 + u9 := by linear_combination g26 - ex61
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h20 : (0:ℝ) ≤ U18 - u18 := by linear_combination hl
  have h21 : x34 = u1*u16 - u16*u5 := by linear_combination ex34 + (u16)*ex33
  have h22 : x35 = s1 + u1*u16 - u16*u5 := by linear_combination ex35 + h21
  have h23 : x38 = -u13*u19 + u18*u9 := by linear_combination ex38 + ex36 - ex37
  have h24 : x39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination ex39 + (u17)*h23
  have h25 : x40 = s1 + u1*u16 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination ex40 + h22 + h24
  have h26 : X33 = u1 - u5 := by linear_combination eX33 + eU1 - eU5
  have h27 : X34 = u1*u16 - u16*u5 := by linear_combination eX34 + (X33)*eU16 + (u16)*h26
  have h28 : X35 = s1 + u1*u16 - u16*u5 := by linear_combination eX35 + eS1 + h27
  have h29 : X36 = U18*u9 := by linear_combination eX36 + (U18)*eU9
  have h30 : X37 = u13*u19 := by linear_combination eX37 + (U19)*eU13 + (u13)*eU19
  have h31 : X38 = U18*u9 - u13*u19 := by linear_combination eX38 + h29 - h30
  have h32 : X39 = U18*u17*u9 - u13*u17*u19 := by linear_combination eX39 + (X38)*eU17 + (u17)*h31
  have h33 : X40 = U18*u17*u9 + s1 + u1*u16 - u13*u17*u19 - u16*u5 := by linear_combination eX40 + h28 + h32
  have h35 : (0:ℝ) < u9 := by linear_combination h6
  have h37 : (0:ℝ) ≤ U18*u17*u9 - u17*u18*u9 := by linear_combination (mul_nonneg (mul_nonneg h12 h35.le) h20)
  have h38 : x40 ≤ X40 := by linear_combination h37 + h25 - h33
  exact h38

/-- component 1 grows with inner weight -/
def Fact15 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 18 → u' i = u i) → u 18 ≤ u' 18 → (n 1) ≤ (n' 1)

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact15 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact15
  intro hs hu le
  exact core15 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 59) (g.valR s u 61) (g.valR s' u' 1) (g.valR s' u' 5) (g.valR s' u' 9) (g.valR s' u' 13) (g.valR s' u' 17) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (Graph.row wf s u 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s u 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 35 39) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 26 ⟨.ge, 13, 61⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.input wf s' u' 1 5 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 9 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 9 rfl rfl).symm)) ((Graph.input wf s' u' 9 13 rfl rfl).trans ((hu 9 (by decide)).trans (Graph.input wf s u 9 13 rfl rfl).symm)) ((Graph.input wf s' u' 13 17 rfl rfl).trans ((hu 13 (by decide)).trans (Graph.input wf s u 13 17 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s' u' 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s' u' 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s' u' 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s' u' 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s' u' 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s' u' 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s' u' 15 40 (.bin .add 35 39) rfl rfl) ((Graph.input wf s u 18 22 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 18 22 rfl rfl).symm))

theorem core16 (s1 u1 u5 u9 u13 u16 u17 u18 u19 x33 x34 x35 x36 x37 x38 x39 x40 x59 x63 S1 U1 U5 U9 U13 U16 U17 U18 U19 X33 X34 X35 X36 X37 X38 X39 X40 : ℝ)
    (ex33 : x33 = (u1 - u5))
    (ex34 : x34 = (u16 * x33))
    (ex35 : x35 = (s1 + x34))
    (ex36 : x36 = (u9 * u18))
    (ex37 : x37 = (u13 * u19))
    (ex38 : x38 = (x36 - x37))
    (ex39 : x39 = (u17 * x38))
    (ex40 : x40 = (x35 + x39))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g34 : x63 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (eS1 : S1 = s1)
    (eU1 : U1 = u1)
    (eU5 : U5 = u5)
    (eU9 : U9 = u9)
    (eU13 : U13 = u13)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eX33 : X33 = (U1 - U5))
    (eX34 : X34 = (U16 * X33))
    (eX35 : X35 = (S1 + X34))
    (eX36 : X36 = (U9 * U18))
    (eX37 : X37 = (U13 * U19))
    (eX38 : X38 = (X36 - X37))
    (eX39 : X39 = (U17 * X38))
    (eX40 : X40 = (X35 + X39))
    (hl : u19 ≤ U19)
    : X40 ≤ x40 := by
  have h8 : (0:ℝ) ≤ -3 + u13 := by linear_combination g34 - ex63
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h20 : (0:ℝ) ≤ U19 - u19 := by linear_combination hl
  have h21 : X33 = u1 - u5 := by linear_combination eX33 + eU1 - eU5
  have h22 : X34 = u1*u16 - u16*u5 := by linear_combination eX34 + (X33)*eU16 + (u16)*h21
  have h23 : X35 = s1 + u1*u16 - u16*u5 := by linear_combination eX35 + eS1 + h22
  have h24 : X36 = u18*u9 := by linear_combination eX36 + (U18)*eU9 + (u9)*eU18
  have h25 : X37 = U19*u13 := by linear_combination eX37 + (U19)*eU13
  have h26 : X38 = -U19*u13 + u18*u9 := by linear_combination eX38 + h24 - h25
  have h27 : X39 = -U19*u13*u17 + u17*u18*u9 := by linear_combination eX39 + (X38)*eU17 + (u17)*h26
  have h28 : X40 = -U19*u13*u17 + s1 + u1*u16 - u16*u5 + u17*u18*u9 := by linear_combination eX40 + h23 + h27
  have h29 : x34 = u1*u16 - u16*u5 := by linear_combination ex34 + (u16)*ex33
  have h30 : x35 = s1 + u1*u16 - u16*u5 := by linear_combination ex35 + h29
  have h31 : x38 = -u13*u19 + u18*u9 := by linear_combination ex38 + ex36 - ex37
  have h32 : x39 = -u13*u17*u19 + u17*u18*u9 := by linear_combination ex39 + (u17)*h31
  have h33 : x40 = s1 + u1*u16 - u13*u17*u19 - u16*u5 + u17*u18*u9 := by linear_combination ex40 + h30 + h32
  have h34 : (0:ℝ) < u13 := by linear_combination h8
  have h36 : (0:ℝ) ≤ U19*u13*u17 - u13*u17*u19 := by linear_combination (mul_nonneg (mul_nonneg h34.le h12) h20)
  have h37 : X40 ≤ x40 := by linear_combination h36 + h28 - h33
  exact h37

/-- component 1 falls with outer weight -/
def Fact16 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 19 → u' i = u i) → u 19 ≤ u' 19 → (n' 1) ≤ (n 1)

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact16 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact16
  intro hs hu le
  exact core16 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 59) (g.valR s u 63) (g.valR s' u' 1) (g.valR s' u' 5) (g.valR s' u' 9) (g.valR s' u' 13) (g.valR s' u' 17) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (Graph.row wf s u 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s u 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 35 39) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 34 ⟨.ge, 17, 63⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.input wf s' u' 1 5 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 9 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 9 rfl rfl).symm)) ((Graph.input wf s' u' 9 13 rfl rfl).trans ((hu 9 (by decide)).trans (Graph.input wf s u 9 13 rfl rfl).symm)) ((Graph.input wf s' u' 13 17 rfl rfl).trans ((hu 13 (by decide)).trans (Graph.input wf s u 13 17 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) (Graph.row wf s' u' 8 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s' u' 9 34 (.bin .mul 20 33) rfl rfl) (Graph.row wf s' u' 10 35 (.bin .add 1 34) rfl rfl) (Graph.row wf s' u' 11 36 (.bin .mul 13 22) rfl rfl) (Graph.row wf s' u' 12 37 (.bin .mul 17 23) rfl rfl) (Graph.row wf s' u' 13 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s' u' 14 39 (.bin .mul 21 38) rfl rfl) (Graph.row wf s' u' 15 40 (.bin .add 35 39) rfl rfl) ((Graph.input wf s u 19 23 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 19 23 rfl rfl).symm))

theorem core17 (s2 u2 u6 u10 u14 u16 u17 u18 u19 u20 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x59 x60 x61 x62 x63 y0 y1 y2 y3 y4 : ℝ)
    (ex41 : x41 = (u10 - u20))
    (ex42 : x42 = (u14 - u20))
    (ex43 : x43 = (u2 - u6))
    (ex44 : x44 = (u16 * x43))
    (ex45 : x45 = (s2 + x44))
    (ex46 : x46 = (u18 * x41))
    (ex47 : x47 = (u19 * x42))
    (ex48 : x48 = (x46 - x47))
    (ex49 : x49 = (u17 * x48))
    (ex50 : x50 = (x45 + x49))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex60 : x60 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g28 : x61 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g29 : u10 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g36 : x63 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g44 : x61 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g45 : u18 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g46 : x62 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (g47 : u19 ≤ x60 + ((0:ℕ):ℝ)/2^0)
    (g48 : x59 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (g49 : u20 ≤ x61 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u2 - u6))
    (ey1 : y1 = (u16 * y0))
    (ey2 : y2 = (x50 - s2))
    (ey3 : y3 = (y2 - y1))
    (ey4 : y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y3 ≤ y4 := by
  have h6 : (0:ℝ) ≤ -1 + u10 := by linear_combination g28 - ex61
  have h7 : (0:ℝ) ≤ 2 - u10 := by linear_combination g29 + ex62
  have h8 : (0:ℝ) ≤ -3 + u14 := by linear_combination g36 - ex63
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h14 : (0:ℝ) ≤ -1 + u18 := by linear_combination g44 - ex61
  have h15 : (0:ℝ) ≤ 2 - u18 := by linear_combination g45 + ex62
  have h16 : (0:ℝ) ≤ -2 + u19 := by linear_combination g46 - ex62
  have h17 : (0:ℝ) ≤ 4 - u19 := by linear_combination g47 + ex60
  have h18 : (0:ℝ) ≤ u20 := by linear_combination g48 - ex59
  have h19 : (0:ℝ) ≤ 1 - u20 := by linear_combination g49 + ex61
  have h20 : x44 = u16*u2 - u16*u6 := by linear_combination ex44 + (u16)*ex43
  have h21 : x45 = s2 + u16*u2 - u16*u6 := by linear_combination ex45 + h20
  have h22 : x46 = u10*u18 - u18*u20 := by linear_combination ex46 + (u18)*ex41
  have h23 : x47 = u14*u19 - u19*u20 := by linear_combination ex47 + (u19)*ex42
  have h24 : x48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination ex48 + h22 - h23
  have h25 : x49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex49 + (u17)*h24
  have h26 : x50 = s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex50 + h21 + h25
  have h27 : y2 = u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination ey2 + h26
  have h28 : y1 = u16*u2 - u16*u6 := by linear_combination ey1 + (u16)*ey0
  have h29 : y3 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination ey3 + h27 - h28
  have h30 : (0:ℝ) < u10 := by linear_combination h6
  have h31 : (0:ℝ) < u18 := by linear_combination h14
  have h32 : (0:ℝ) < u14 := by linear_combination h8
  have h33 : (0:ℝ) < u19 := by linear_combination h16
  have h34 : (0:ℝ) ≤ -u10*u18 + u14*u19 + u18*u20 - u19*u20 := by linear_combination 2*h7 + 4/3*h8 + 1/12*(mul_pos h32 h33) + (mul_nonneg h30.le h15) + 1/4*(mul_nonneg (mul_nonneg h31.le h18) h17) + 2/3*(mul_nonneg h32.le h16) + 1/4*(mul_nonneg (mul_pos h32 h33).le h19) + 1/4*(mul_nonneg (mul_nonneg h33.le h18) h8) + 1/4*(mul_nonneg (mul_nonneg h33.le h18) h14)
  have h35 : (0:ℝ) ≤ -u10*u17*u18 + u14*u17*u19 + u17*u18*u20 - u17*u19*u20 := by linear_combination (mul_nonneg h12 h34)
  have h36 : y3 ≤ y4 := by linear_combination h35 + h29 - ey4
  exact h36

/-- component 2 geometric residual is nonpositive -/
def Fact17 (s u n : Nat → ℝ) : Prop := (((n 2) - (s 2)) - ((u 16) * ((u 2) - (u 6)))) ≤ (0:ℝ)

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 6 10 rfl rfl)]
  exact core17 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) _ _ _ _ (0:ℝ) (Graph.row wf s u 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s u 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s u 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s u 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s u 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s u 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s u 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s u 25 50 (.bin .add 45 49) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 35 60 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 37 62 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 28 ⟨.ge, 14, 61⟩ rfl) (h.get 29 ⟨.le, 14, 62⟩ rfl) (h.get 36 ⟨.ge, 18, 63⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) (h.get 44 ⟨.ge, 22, 61⟩ rfl) (h.get 45 ⟨.le, 22, 62⟩ rfl) (h.get 46 ⟨.ge, 23, 62⟩ rfl) (h.get 47 ⟨.le, 23, 60⟩ rfl) (h.get 48 ⟨.ge, 24, 59⟩ rfl) (h.get 49 ⟨.le, 24, 61⟩ rfl) rfl rfl rfl rfl (by norm_num)

theorem core18 (s2 u2 u6 u10 u14 u16 u17 u18 u19 u20 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 S2 U2 U6 U10 U14 U16 U17 U18 U19 U20 X41 X42 X43 X44 X45 X46 X47 X48 X49 X50 : ℝ)
    (ex41 : x41 = (u10 - u20))
    (ex42 : x42 = (u14 - u20))
    (ex43 : x43 = (u2 - u6))
    (ex44 : x44 = (u16 * x43))
    (ex45 : x45 = (s2 + x44))
    (ex46 : x46 = (u18 * x41))
    (ex47 : x47 = (u19 * x42))
    (ex48 : x48 = (x46 - x47))
    (ex49 : x49 = (u17 * x48))
    (ex50 : x50 = (x45 + x49))
    (eU2 : U2 = u2)
    (eU6 : U6 = u6)
    (eU10 : U10 = u10)
    (eU14 : U14 = u14)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eU20 : U20 = u20)
    (eX41 : X41 = (U10 - U20))
    (eX42 : X42 = (U14 - U20))
    (eX43 : X43 = (U2 - U6))
    (eX44 : X44 = (U16 * X43))
    (eX45 : X45 = (S2 + X44))
    (eX46 : X46 = (U18 * X41))
    (eX47 : X47 = (U19 * X42))
    (eX48 : X48 = (X46 - X47))
    (eX49 : X49 = (U17 * X48))
    (eX50 : X50 = (X45 + X49))
    (hl : s2 ≤ S2)
    : x50 ≤ X50 := by
  have h22 : (0:ℝ) ≤ S2 - s2 := by linear_combination hl
  have h23 : x44 = u16*u2 - u16*u6 := by linear_combination ex44 + (u16)*ex43
  have h24 : x45 = s2 + u16*u2 - u16*u6 := by linear_combination ex45 + h23
  have h25 : x46 = u10*u18 - u18*u20 := by linear_combination ex46 + (u18)*ex41
  have h26 : x47 = u14*u19 - u19*u20 := by linear_combination ex47 + (u19)*ex42
  have h27 : x48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination ex48 + h25 - h26
  have h28 : x49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex49 + (u17)*h27
  have h29 : x50 = s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex50 + h24 + h28
  have h30 : X43 = u2 - u6 := by linear_combination eX43 + eU2 - eU6
  have h31 : X44 = u16*u2 - u16*u6 := by linear_combination eX44 + (X43)*eU16 + (u16)*h30
  have h32 : X45 = S2 + u16*u2 - u16*u6 := by linear_combination eX45 + h31
  have h33 : X41 = u10 - u20 := by linear_combination eX41 + eU10 - eU20
  have h34 : X46 = u10*u18 - u18*u20 := by linear_combination eX46 + (X41)*eU18 + (u18)*h33
  have h35 : X42 = u14 - u20 := by linear_combination eX42 + eU14 - eU20
  have h36 : X47 = u14*u19 - u19*u20 := by linear_combination eX47 + (X42)*eU19 + (u19)*h35
  have h37 : X48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination eX48 + h34 - h36
  have h38 : X49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination eX49 + (X48)*eU17 + (u17)*h37
  have h39 : X50 = S2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination eX50 + h32 + h38
  have h40 : x50 ≤ X50 := by linear_combination h22 + h29 - h39
  exact h40

/-- component 2 grows with its old value -/
def Fact18 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 2 → s' i = s i) → (∀ i, u' i = u i) → s 2 ≤ s' 2 → (n 2) ≤ (n' 2)

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact18 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact18
  intro hs hu le
  exact core18 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s' u' 2) (g.valR s' u' 6) (g.valR s' u' 10) (g.valR s' u' 14) (g.valR s' u' 18) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (g.valR s' u' 47) (g.valR s' u' 48) (g.valR s' u' 49) (g.valR s' u' 50) (Graph.row wf s u 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s u 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s u 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s u 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s u 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s u 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s u 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s u 25 50 (.bin .add 45 49) rfl rfl) ((Graph.input wf s' u' 2 6 rfl rfl).trans ((hu 2).trans (Graph.input wf s u 2 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 10 rfl rfl).trans ((hu 6).trans (Graph.input wf s u 6 10 rfl rfl).symm)) ((Graph.input wf s' u' 10 14 rfl rfl).trans ((hu 10).trans (Graph.input wf s u 10 14 rfl rfl).symm)) ((Graph.input wf s' u' 14 18 rfl rfl).trans ((hu 14).trans (Graph.input wf s u 14 18 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19).trans (Graph.input wf s u 19 23 rfl rfl).symm)) ((Graph.input wf s' u' 20 24 rfl rfl).trans ((hu 20).trans (Graph.input wf s u 20 24 rfl rfl).symm)) (Graph.row wf s' u' 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s' u' 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s' u' 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s' u' 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s' u' 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s' u' 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s' u' 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s' u' 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s' u' 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s' u' 25 50 (.bin .add 45 49) rfl rfl) ((Graph.state wf s u 2 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 2 rfl).symm))

theorem core19 (s2 u2 u6 u10 u14 u16 u17 u18 u19 u20 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x59 S2 U2 U6 U10 U14 U16 U17 U18 U19 U20 X41 X42 X43 X44 X45 X46 X47 X48 X49 X50 : ℝ)
    (ex41 : x41 = (u10 - u20))
    (ex42 : x42 = (u14 - u20))
    (ex43 : x43 = (u2 - u6))
    (ex44 : x44 = (u16 * x43))
    (ex45 : x45 = (s2 + x44))
    (ex46 : x46 = (u18 * x41))
    (ex47 : x47 = (u19 * x42))
    (ex48 : x48 = (x46 - x47))
    (ex49 : x49 = (u17 * x48))
    (ex50 : x50 = (x45 + x49))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g40 : x59 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (eS2 : S2 = s2)
    (eU6 : U6 = u6)
    (eU10 : U10 = u10)
    (eU14 : U14 = u14)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eU20 : U20 = u20)
    (eX41 : X41 = (U10 - U20))
    (eX42 : X42 = (U14 - U20))
    (eX43 : X43 = (U2 - U6))
    (eX44 : X44 = (U16 * X43))
    (eX45 : X45 = (S2 + X44))
    (eX46 : X46 = (U18 * X41))
    (eX47 : X47 = (U19 * X42))
    (eX48 : X48 = (X46 - X47))
    (eX49 : X49 = (U17 * X48))
    (eX50 : X50 = (X45 + X49))
    (hl : u2 ≤ U2)
    : x50 ≤ X50 := by
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex59
  have h22 : (0:ℝ) ≤ U2 - u2 := by linear_combination hl
  have h23 : x44 = u16*u2 - u16*u6 := by linear_combination ex44 + (u16)*ex43
  have h24 : x45 = s2 + u16*u2 - u16*u6 := by linear_combination ex45 + h23
  have h25 : x46 = u10*u18 - u18*u20 := by linear_combination ex46 + (u18)*ex41
  have h26 : x47 = u14*u19 - u19*u20 := by linear_combination ex47 + (u19)*ex42
  have h27 : x48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination ex48 + h25 - h26
  have h28 : x49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex49 + (u17)*h27
  have h29 : x50 = s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex50 + h24 + h28
  have h30 : X43 = U2 - u6 := by linear_combination eX43 - eU6
  have h31 : X44 = U2*u16 - u16*u6 := by linear_combination eX44 + (X43)*eU16 + (u16)*h30
  have h32 : X45 = U2*u16 + s2 - u16*u6 := by linear_combination eX45 + eS2 + h31
  have h33 : X41 = u10 - u20 := by linear_combination eX41 + eU10 - eU20
  have h34 : X46 = u10*u18 - u18*u20 := by linear_combination eX46 + (X41)*eU18 + (u18)*h33
  have h35 : X42 = u14 - u20 := by linear_combination eX42 + eU14 - eU20
  have h36 : X47 = u14*u19 - u19*u20 := by linear_combination eX47 + (X42)*eU19 + (u19)*h35
  have h37 : X48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination eX48 + h34 - h36
  have h38 : X49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination eX49 + (X48)*eU17 + (u17)*h37
  have h39 : X50 = U2*u16 + s2 + u10*u17*u18 - u14*u17*u19 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination eX50 + h32 + h38
  have h42 : (0:ℝ) ≤ U2*u16 - u16*u2 := by linear_combination (mul_nonneg h10 h22)
  have h43 : x50 ≤ X50 := by linear_combination h42 + h29 - h39
  exact h43

/-- component 2 grows with input a -/
def Fact19 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 2 → u' i = u i) → u 2 ≤ u' 2 → (n 2) ≤ (n' 2)

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact19 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact19
  intro hs hu le
  exact core19 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 59) (g.valR s' u' 2) (g.valR s' u' 6) (g.valR s' u' 10) (g.valR s' u' 14) (g.valR s' u' 18) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (g.valR s' u' 47) (g.valR s' u' 48) (g.valR s' u' 49) (g.valR s' u' 50) (Graph.row wf s u 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s u 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s u 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s u 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s u 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s u 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s u 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s u 25 50 (.bin .add 45 49) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 40 ⟨.ge, 20, 59⟩ rfl) ((Graph.state wf s' u' 2 rfl).trans ((hs 2).trans (Graph.state wf s u 2 rfl).symm)) ((Graph.input wf s' u' 6 10 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 10 rfl rfl).symm)) ((Graph.input wf s' u' 10 14 rfl rfl).trans ((hu 10 (by decide)).trans (Graph.input wf s u 10 14 rfl rfl).symm)) ((Graph.input wf s' u' 14 18 rfl rfl).trans ((hu 14 (by decide)).trans (Graph.input wf s u 14 18 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) ((Graph.input wf s' u' 20 24 rfl rfl).trans ((hu 20 (by decide)).trans (Graph.input wf s u 20 24 rfl rfl).symm)) (Graph.row wf s' u' 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s' u' 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s' u' 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s' u' 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s' u' 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s' u' 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s' u' 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s' u' 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s' u' 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s' u' 25 50 (.bin .add 45 49) rfl rfl) ((Graph.input wf s u 2 6 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 2 6 rfl rfl).symm))

theorem core20 (s2 u2 u6 u10 u14 u16 u17 u18 u19 u20 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x59 S2 U2 U6 U10 U14 U16 U17 U18 U19 U20 X41 X42 X43 X44 X45 X46 X47 X48 X49 X50 : ℝ)
    (ex41 : x41 = (u10 - u20))
    (ex42 : x42 = (u14 - u20))
    (ex43 : x43 = (u2 - u6))
    (ex44 : x44 = (u16 * x43))
    (ex45 : x45 = (s2 + x44))
    (ex46 : x46 = (u18 * x41))
    (ex47 : x47 = (u19 * x42))
    (ex48 : x48 = (x46 - x47))
    (ex49 : x49 = (u17 * x48))
    (ex50 : x50 = (x45 + x49))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g40 : x59 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (eS2 : S2 = s2)
    (eU2 : U2 = u2)
    (eU10 : U10 = u10)
    (eU14 : U14 = u14)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eU20 : U20 = u20)
    (eX41 : X41 = (U10 - U20))
    (eX42 : X42 = (U14 - U20))
    (eX43 : X43 = (U2 - U6))
    (eX44 : X44 = (U16 * X43))
    (eX45 : X45 = (S2 + X44))
    (eX46 : X46 = (U18 * X41))
    (eX47 : X47 = (U19 * X42))
    (eX48 : X48 = (X46 - X47))
    (eX49 : X49 = (U17 * X48))
    (eX50 : X50 = (X45 + X49))
    (hl : u6 ≤ U6)
    : X50 ≤ x50 := by
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex59
  have h22 : (0:ℝ) ≤ U6 - u6 := by linear_combination hl
  have h23 : X43 = -U6 + u2 := by linear_combination eX43 + eU2
  have h24 : X44 = -U6*u16 + u16*u2 := by linear_combination eX44 + (X43)*eU16 + (u16)*h23
  have h25 : X45 = -U6*u16 + s2 + u16*u2 := by linear_combination eX45 + eS2 + h24
  have h26 : X41 = u10 - u20 := by linear_combination eX41 + eU10 - eU20
  have h27 : X46 = u10*u18 - u18*u20 := by linear_combination eX46 + (X41)*eU18 + (u18)*h26
  have h28 : X42 = u14 - u20 := by linear_combination eX42 + eU14 - eU20
  have h29 : X47 = u14*u19 - u19*u20 := by linear_combination eX47 + (X42)*eU19 + (u19)*h28
  have h30 : X48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination eX48 + h27 - h29
  have h31 : X49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination eX49 + (X48)*eU17 + (u17)*h30
  have h32 : X50 = -U6*u16 + s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u17*u18*u20 + u17*u19*u20 := by linear_combination eX50 + h25 + h31
  have h33 : x44 = u16*u2 - u16*u6 := by linear_combination ex44 + (u16)*ex43
  have h34 : x45 = s2 + u16*u2 - u16*u6 := by linear_combination ex45 + h33
  have h35 : x46 = u10*u18 - u18*u20 := by linear_combination ex46 + (u18)*ex41
  have h36 : x47 = u14*u19 - u19*u20 := by linear_combination ex47 + (u19)*ex42
  have h37 : x48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination ex48 + h35 - h36
  have h38 : x49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex49 + (u17)*h37
  have h39 : x50 = s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex50 + h34 + h38
  have h40 : (0:ℝ) ≤ U6*u16 - u16*u6 := by linear_combination (mul_nonneg h10 h22)
  have h41 : X50 ≤ x50 := by linear_combination h40 + h32 - h39
  exact h41

/-- component 2 falls with input b -/
def Fact20 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 6 → u' i = u i) → u 6 ≤ u' 6 → (n' 2) ≤ (n 2)

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact20 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact20
  intro hs hu le
  exact core20 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 59) (g.valR s' u' 2) (g.valR s' u' 6) (g.valR s' u' 10) (g.valR s' u' 14) (g.valR s' u' 18) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (g.valR s' u' 47) (g.valR s' u' 48) (g.valR s' u' 49) (g.valR s' u' 50) (Graph.row wf s u 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s u 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s u 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s u 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s u 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s u 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s u 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s u 25 50 (.bin .add 45 49) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 40 ⟨.ge, 20, 59⟩ rfl) ((Graph.state wf s' u' 2 rfl).trans ((hs 2).trans (Graph.state wf s u 2 rfl).symm)) ((Graph.input wf s' u' 2 6 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 6 rfl rfl).symm)) ((Graph.input wf s' u' 10 14 rfl rfl).trans ((hu 10 (by decide)).trans (Graph.input wf s u 10 14 rfl rfl).symm)) ((Graph.input wf s' u' 14 18 rfl rfl).trans ((hu 14 (by decide)).trans (Graph.input wf s u 14 18 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) ((Graph.input wf s' u' 20 24 rfl rfl).trans ((hu 20 (by decide)).trans (Graph.input wf s u 20 24 rfl rfl).symm)) (Graph.row wf s' u' 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s' u' 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s' u' 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s' u' 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s' u' 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s' u' 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s' u' 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s' u' 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s' u' 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s' u' 25 50 (.bin .add 45 49) rfl rfl) ((Graph.input wf s u 6 10 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 6 10 rfl rfl).symm))

theorem core21 (s2 u2 u6 u10 u14 u16 u17 u18 u19 u20 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x59 x61 S2 U2 U6 U10 U14 U16 U17 U18 U19 U20 X41 X42 X43 X44 X45 X46 X47 X48 X49 X50 : ℝ)
    (ex41 : x41 = (u10 - u20))
    (ex42 : x42 = (u14 - u20))
    (ex43 : x43 = (u2 - u6))
    (ex44 : x44 = (u16 * x43))
    (ex45 : x45 = (s2 + x44))
    (ex46 : x46 = (u18 * x41))
    (ex47 : x47 = (u19 * x42))
    (ex48 : x48 = (x46 - x47))
    (ex49 : x49 = (u17 * x48))
    (ex50 : x50 = (x45 + x49))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g12 : x61 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g20 : x59 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g21 : u6 ≤ x61 + ((0:ℕ):ℝ)/2^0)
    (eS2 : S2 = s2)
    (eU2 : U2 = u2)
    (eU6 : U6 = u6)
    (eU10 : U10 = u10)
    (eU14 : U14 = u14)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eU20 : U20 = u20)
    (eX41 : X41 = (U10 - U20))
    (eX42 : X42 = (U14 - U20))
    (eX43 : X43 = (U2 - U6))
    (eX44 : X44 = (U16 * X43))
    (eX45 : X45 = (S2 + X44))
    (eX46 : X46 = (U18 * X41))
    (eX47 : X47 = (U19 * X42))
    (eX48 : X48 = (X46 - X47))
    (eX49 : X49 = (U17 * X48))
    (eX50 : X50 = (X45 + X49))
    (hl : u16 ≤ U16)
    : x50 ≤ X50 := by
  have h2 : (0:ℝ) ≤ -1 + u2 := by linear_combination g12 - ex61
  have h4 : (0:ℝ) ≤ u6 := by linear_combination g20 - ex59
  have h5 : (0:ℝ) ≤ 1 - u6 := by linear_combination g21 + ex61
  have h22 : (0:ℝ) ≤ U16 - u16 := by linear_combination hl
  have h23 : x44 = u16*u2 - u16*u6 := by linear_combination ex44 + (u16)*ex43
  have h24 : x45 = s2 + u16*u2 - u16*u6 := by linear_combination ex45 + h23
  have h25 : x46 = u10*u18 - u18*u20 := by linear_combination ex46 + (u18)*ex41
  have h26 : x47 = u14*u19 - u19*u20 := by linear_combination ex47 + (u19)*ex42
  have h27 : x48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination ex48 + h25 - h26
  have h28 : x49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex49 + (u17)*h27
  have h29 : x50 = s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex50 + h24 + h28
  have h30 : X43 = u2 - u6 := by linear_combination eX43 + eU2 - eU6
  have h31 : X44 = U16*u2 - U16*u6 := by linear_combination eX44 + (U16)*h30
  have h32 : X45 = U16*u2 - U16*u6 + s2 := by linear_combination eX45 + eS2 + h31
  have h33 : X41 = u10 - u20 := by linear_combination eX41 + eU10 - eU20
  have h34 : X46 = u10*u18 - u18*u20 := by linear_combination eX46 + (X41)*eU18 + (u18)*h33
  have h35 : X42 = u14 - u20 := by linear_combination eX42 + eU14 - eU20
  have h36 : X47 = u14*u19 - u19*u20 := by linear_combination eX47 + (X42)*eU19 + (u19)*h35
  have h37 : X48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination eX48 + h34 - h36
  have h38 : X49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination eX49 + (X48)*eU17 + (u17)*h37
  have h39 : X50 = U16*u2 - U16*u6 + s2 + u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination eX50 + h32 + h38
  have h40 : (0:ℝ) < u2 := by linear_combination h2
  have h41 : (0:ℝ) ≤ u2 - u6 := by linear_combination (mul_nonneg h40.le h5) + (mul_nonneg h4 h2)
  have h42 : (0:ℝ) ≤ U16*u2 - U16*u6 - u16*u2 + u16*u6 := by linear_combination (mul_nonneg h22 h41)
  have h43 : x50 ≤ X50 := by linear_combination h42 + h29 - h39
  exact h43

/-- component 2 grows with tx -/
def Fact21 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 16 → u' i = u i) → u 16 ≤ u' 16 → (n 2) ≤ (n' 2)

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact21 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact21
  intro hs hu le
  exact core21 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 59) (g.valR s u 61) (g.valR s' u' 2) (g.valR s' u' 6) (g.valR s' u' 10) (g.valR s' u' 14) (g.valR s' u' 18) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (g.valR s' u' 47) (g.valR s' u' 48) (g.valR s' u' 49) (g.valR s' u' 50) (Graph.row wf s u 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s u 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s u 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s u 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s u 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s u 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s u 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s u 25 50 (.bin .add 45 49) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 12 ⟨.ge, 6, 61⟩ rfl) (h.get 20 ⟨.ge, 10, 59⟩ rfl) (h.get 21 ⟨.le, 10, 61⟩ rfl) ((Graph.state wf s' u' 2 rfl).trans ((hs 2).trans (Graph.state wf s u 2 rfl).symm)) ((Graph.input wf s' u' 2 6 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 10 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 10 rfl rfl).symm)) ((Graph.input wf s' u' 10 14 rfl rfl).trans ((hu 10 (by decide)).trans (Graph.input wf s u 10 14 rfl rfl).symm)) ((Graph.input wf s' u' 14 18 rfl rfl).trans ((hu 14 (by decide)).trans (Graph.input wf s u 14 18 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) ((Graph.input wf s' u' 20 24 rfl rfl).trans ((hu 20 (by decide)).trans (Graph.input wf s u 20 24 rfl rfl).symm)) (Graph.row wf s' u' 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s' u' 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s' u' 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s' u' 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s' u' 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s' u' 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s' u' 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s' u' 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s' u' 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s' u' 25 50 (.bin .add 45 49) rfl rfl) ((Graph.input wf s u 16 20 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 16 20 rfl rfl).symm))

theorem core22 (s2 u2 u6 u10 u14 u16 u17 u18 u19 u20 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x59 x60 x61 x62 x63 S2 U2 U6 U10 U14 U16 U17 U18 U19 U20 X41 X42 X43 X44 X45 X46 X47 X48 X49 X50 : ℝ)
    (ex41 : x41 = (u10 - u20))
    (ex42 : x42 = (u14 - u20))
    (ex43 : x43 = (u2 - u6))
    (ex44 : x44 = (u16 * x43))
    (ex45 : x45 = (s2 + x44))
    (ex46 : x46 = (u18 * x41))
    (ex47 : x47 = (u19 * x42))
    (ex48 : x48 = (x46 - x47))
    (ex49 : x49 = (u17 * x48))
    (ex50 : x50 = (x45 + x49))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex60 : x60 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g28 : x61 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g29 : u10 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g36 : x63 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g44 : x61 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g45 : u18 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g46 : x62 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (g47 : u19 ≤ x60 + ((0:ℕ):ℝ)/2^0)
    (g48 : x59 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (g49 : u20 ≤ x61 + ((0:ℕ):ℝ)/2^0)
    (eS2 : S2 = s2)
    (eU2 : U2 = u2)
    (eU6 : U6 = u6)
    (eU10 : U10 = u10)
    (eU14 : U14 = u14)
    (eU16 : U16 = u16)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eU20 : U20 = u20)
    (eX41 : X41 = (U10 - U20))
    (eX42 : X42 = (U14 - U20))
    (eX43 : X43 = (U2 - U6))
    (eX44 : X44 = (U16 * X43))
    (eX45 : X45 = (S2 + X44))
    (eX46 : X46 = (U18 * X41))
    (eX47 : X47 = (U19 * X42))
    (eX48 : X48 = (X46 - X47))
    (eX49 : X49 = (U17 * X48))
    (eX50 : X50 = (X45 + X49))
    (hl : u17 ≤ U17)
    : X50 ≤ x50 := by
  have h6 : (0:ℝ) ≤ -1 + u10 := by linear_combination g28 - ex61
  have h7 : (0:ℝ) ≤ 2 - u10 := by linear_combination g29 + ex62
  have h8 : (0:ℝ) ≤ -3 + u14 := by linear_combination g36 - ex63
  have h14 : (0:ℝ) ≤ -1 + u18 := by linear_combination g44 - ex61
  have h15 : (0:ℝ) ≤ 2 - u18 := by linear_combination g45 + ex62
  have h16 : (0:ℝ) ≤ -2 + u19 := by linear_combination g46 - ex62
  have h17 : (0:ℝ) ≤ 4 - u19 := by linear_combination g47 + ex60
  have h18 : (0:ℝ) ≤ u20 := by linear_combination g48 - ex59
  have h19 : (0:ℝ) ≤ 1 - u20 := by linear_combination g49 + ex61
  have h22 : (0:ℝ) ≤ U17 - u17 := by linear_combination hl
  have h23 : X43 = u2 - u6 := by linear_combination eX43 + eU2 - eU6
  have h24 : X44 = u16*u2 - u16*u6 := by linear_combination eX44 + (X43)*eU16 + (u16)*h23
  have h25 : X45 = s2 + u16*u2 - u16*u6 := by linear_combination eX45 + eS2 + h24
  have h26 : X41 = u10 - u20 := by linear_combination eX41 + eU10 - eU20
  have h27 : X46 = u10*u18 - u18*u20 := by linear_combination eX46 + (X41)*eU18 + (u18)*h26
  have h28 : X42 = u14 - u20 := by linear_combination eX42 + eU14 - eU20
  have h29 : X47 = u14*u19 - u19*u20 := by linear_combination eX47 + (X42)*eU19 + (u19)*h28
  have h30 : X48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination eX48 + h27 - h29
  have h31 : X49 = U17*u10*u18 - U17*u14*u19 - U17*u18*u20 + U17*u19*u20 := by linear_combination eX49 + (U17)*h30
  have h32 : X50 = U17*u10*u18 - U17*u14*u19 - U17*u18*u20 + U17*u19*u20 + s2 + u16*u2 - u16*u6 := by linear_combination eX50 + h25 + h31
  have h33 : x44 = u16*u2 - u16*u6 := by linear_combination ex44 + (u16)*ex43
  have h34 : x45 = s2 + u16*u2 - u16*u6 := by linear_combination ex45 + h33
  have h35 : x46 = u10*u18 - u18*u20 := by linear_combination ex46 + (u18)*ex41
  have h36 : x47 = u14*u19 - u19*u20 := by linear_combination ex47 + (u19)*ex42
  have h37 : x48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination ex48 + h35 - h36
  have h38 : x49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex49 + (u17)*h37
  have h39 : x50 = s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex50 + h34 + h38
  have h40 : (0:ℝ) < u10 := by linear_combination h6
  have h41 : (0:ℝ) < u18 := by linear_combination h14
  have h42 : (0:ℝ) < u14 := by linear_combination h8
  have h43 : (0:ℝ) < u19 := by linear_combination h16
  have h44 : (0:ℝ) ≤ -u10*u18 + u14*u19 + u18*u20 - u19*u20 := by linear_combination 2*h7 + 4/3*h8 + 1/12*(mul_pos h42 h43) + (mul_nonneg h40.le h15) + 2/3*(mul_nonneg h42.le h16) + 1/4*(mul_nonneg (mul_pos h42 h43).le h19) + 1/4*(mul_nonneg (mul_nonneg h41.le h18) h17) + 1/4*(mul_nonneg (mul_nonneg h43.le h18) h8) + 1/4*(mul_nonneg (mul_nonneg h43.le h18) h14)
  have h45 : (0:ℝ) ≤ -U17*u10*u18 + U17*u14*u19 + U17*u18*u20 - U17*u19*u20 + u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination (mul_nonneg h22 h44)
  have h46 : X50 ≤ x50 := by linear_combination h45 + h32 - h39
  exact h46

/-- component 2 falls with tr -/
def Fact22 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 17 → u' i = u i) → u 17 ≤ u' 17 → (n' 2) ≤ (n 2)

theorem fact22 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact22 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact22
  intro hs hu le
  exact core22 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s' u' 2) (g.valR s' u' 6) (g.valR s' u' 10) (g.valR s' u' 14) (g.valR s' u' 18) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (g.valR s' u' 47) (g.valR s' u' 48) (g.valR s' u' 49) (g.valR s' u' 50) (Graph.row wf s u 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s u 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s u 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s u 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s u 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s u 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s u 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s u 25 50 (.bin .add 45 49) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 35 60 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 37 62 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 28 ⟨.ge, 14, 61⟩ rfl) (h.get 29 ⟨.le, 14, 62⟩ rfl) (h.get 36 ⟨.ge, 18, 63⟩ rfl) (h.get 44 ⟨.ge, 22, 61⟩ rfl) (h.get 45 ⟨.le, 22, 62⟩ rfl) (h.get 46 ⟨.ge, 23, 62⟩ rfl) (h.get 47 ⟨.le, 23, 60⟩ rfl) (h.get 48 ⟨.ge, 24, 59⟩ rfl) (h.get 49 ⟨.le, 24, 61⟩ rfl) ((Graph.state wf s' u' 2 rfl).trans ((hs 2).trans (Graph.state wf s u 2 rfl).symm)) ((Graph.input wf s' u' 2 6 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 10 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 10 rfl rfl).symm)) ((Graph.input wf s' u' 10 14 rfl rfl).trans ((hu 10 (by decide)).trans (Graph.input wf s u 10 14 rfl rfl).symm)) ((Graph.input wf s' u' 14 18 rfl rfl).trans ((hu 14 (by decide)).trans (Graph.input wf s u 14 18 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) ((Graph.input wf s' u' 20 24 rfl rfl).trans ((hu 20 (by decide)).trans (Graph.input wf s u 20 24 rfl rfl).symm)) (Graph.row wf s' u' 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s' u' 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s' u' 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s' u' 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s' u' 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s' u' 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s' u' 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s' u' 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s' u' 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s' u' 25 50 (.bin .add 45 49) rfl rfl) ((Graph.input wf s u 17 21 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 17 21 rfl rfl).symm))

theorem core23 (s2 u2 u6 u10 u14 u16 u17 u18 u19 u20 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x59 x61 S2 U2 U6 U10 U14 U16 U17 U18 U19 U20 X41 X42 X43 X44 X45 X46 X47 X48 X49 X50 : ℝ)
    (ex41 : x41 = (u10 - u20))
    (ex42 : x42 = (u14 - u20))
    (ex43 : x43 = (u2 - u6))
    (ex44 : x44 = (u16 * x43))
    (ex45 : x45 = (s2 + x44))
    (ex46 : x46 = (u18 * x41))
    (ex47 : x47 = (u19 * x42))
    (ex48 : x48 = (x46 - x47))
    (ex49 : x49 = (u17 * x48))
    (ex50 : x50 = (x45 + x49))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g28 : x61 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g48 : x59 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (g49 : u20 ≤ x61 + ((0:ℕ):ℝ)/2^0)
    (eS2 : S2 = s2)
    (eU2 : U2 = u2)
    (eU6 : U6 = u6)
    (eU10 : U10 = u10)
    (eU14 : U14 = u14)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU19 : U19 = u19)
    (eU20 : U20 = u20)
    (eX41 : X41 = (U10 - U20))
    (eX42 : X42 = (U14 - U20))
    (eX43 : X43 = (U2 - U6))
    (eX44 : X44 = (U16 * X43))
    (eX45 : X45 = (S2 + X44))
    (eX46 : X46 = (U18 * X41))
    (eX47 : X47 = (U19 * X42))
    (eX48 : X48 = (X46 - X47))
    (eX49 : X49 = (U17 * X48))
    (eX50 : X50 = (X45 + X49))
    (hl : u18 ≤ U18)
    : x50 ≤ X50 := by
  have h6 : (0:ℝ) ≤ -1 + u10 := by linear_combination g28 - ex61
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h18 : (0:ℝ) ≤ u20 := by linear_combination g48 - ex59
  have h19 : (0:ℝ) ≤ 1 - u20 := by linear_combination g49 + ex61
  have h22 : (0:ℝ) ≤ U18 - u18 := by linear_combination hl
  have h23 : x44 = u16*u2 - u16*u6 := by linear_combination ex44 + (u16)*ex43
  have h24 : x45 = s2 + u16*u2 - u16*u6 := by linear_combination ex45 + h23
  have h25 : x46 = u10*u18 - u18*u20 := by linear_combination ex46 + (u18)*ex41
  have h26 : x47 = u14*u19 - u19*u20 := by linear_combination ex47 + (u19)*ex42
  have h27 : x48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination ex48 + h25 - h26
  have h28 : x49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex49 + (u17)*h27
  have h29 : x50 = s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex50 + h24 + h28
  have h30 : X43 = u2 - u6 := by linear_combination eX43 + eU2 - eU6
  have h31 : X44 = u16*u2 - u16*u6 := by linear_combination eX44 + (X43)*eU16 + (u16)*h30
  have h32 : X45 = s2 + u16*u2 - u16*u6 := by linear_combination eX45 + eS2 + h31
  have h33 : X41 = u10 - u20 := by linear_combination eX41 + eU10 - eU20
  have h34 : X46 = U18*u10 - U18*u20 := by linear_combination eX46 + (U18)*h33
  have h35 : X42 = u14 - u20 := by linear_combination eX42 + eU14 - eU20
  have h36 : X47 = u14*u19 - u19*u20 := by linear_combination eX47 + (X42)*eU19 + (u19)*h35
  have h37 : X48 = U18*u10 - U18*u20 - u14*u19 + u19*u20 := by linear_combination eX48 + h34 - h36
  have h38 : X49 = U18*u10*u17 - U18*u17*u20 - u14*u17*u19 + u17*u19*u20 := by linear_combination eX49 + (X48)*eU17 + (u17)*h37
  have h39 : X50 = U18*u10*u17 - U18*u17*u20 + s2 - u14*u17*u19 + u16*u2 - u16*u6 + u17*u19*u20 := by linear_combination eX50 + h32 + h38
  have h41 : (0:ℝ) < u10 := by linear_combination h6
  have h42 : (0:ℝ) ≤ u10 - u20 := by linear_combination (mul_nonneg h41.le h19) + (mul_nonneg h18 h6)
  have h43 : (0:ℝ) ≤ U18*u10 - U18*u20 - u10*u18 + u18*u20 := by linear_combination (mul_nonneg h22 h42)
  have h44 : (0:ℝ) ≤ U18*u10*u17 - U18*u17*u20 - u10*u17*u18 + u17*u18*u20 := by linear_combination (mul_nonneg h12 h43)
  have h45 : x50 ≤ X50 := by linear_combination h44 + h29 - h39
  exact h45

/-- component 2 grows with inner weight -/
def Fact23 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 18 → u' i = u i) → u 18 ≤ u' 18 → (n 2) ≤ (n' 2)

theorem fact23 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact23 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact23
  intro hs hu le
  exact core23 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 59) (g.valR s u 61) (g.valR s' u' 2) (g.valR s' u' 6) (g.valR s' u' 10) (g.valR s' u' 14) (g.valR s' u' 18) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (g.valR s' u' 47) (g.valR s' u' 48) (g.valR s' u' 49) (g.valR s' u' 50) (Graph.row wf s u 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s u 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s u 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s u 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s u 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s u 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s u 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s u 25 50 (.bin .add 45 49) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 28 ⟨.ge, 14, 61⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) (h.get 48 ⟨.ge, 24, 59⟩ rfl) (h.get 49 ⟨.le, 24, 61⟩ rfl) ((Graph.state wf s' u' 2 rfl).trans ((hs 2).trans (Graph.state wf s u 2 rfl).symm)) ((Graph.input wf s' u' 2 6 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 10 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 10 rfl rfl).symm)) ((Graph.input wf s' u' 10 14 rfl rfl).trans ((hu 10 (by decide)).trans (Graph.input wf s u 10 14 rfl rfl).symm)) ((Graph.input wf s' u' 14 18 rfl rfl).trans ((hu 14 (by decide)).trans (Graph.input wf s u 14 18 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) ((Graph.input wf s' u' 20 24 rfl rfl).trans ((hu 20 (by decide)).trans (Graph.input wf s u 20 24 rfl rfl).symm)) (Graph.row wf s' u' 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s' u' 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s' u' 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s' u' 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s' u' 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s' u' 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s' u' 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s' u' 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s' u' 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s' u' 25 50 (.bin .add 45 49) rfl rfl) ((Graph.input wf s u 18 22 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 18 22 rfl rfl).symm))

theorem core24 (s2 u2 u6 u10 u14 u16 u17 u18 u19 u20 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x59 x61 x63 S2 U2 U6 U10 U14 U16 U17 U18 U19 U20 X41 X42 X43 X44 X45 X46 X47 X48 X49 X50 : ℝ)
    (ex41 : x41 = (u10 - u20))
    (ex42 : x42 = (u14 - u20))
    (ex43 : x43 = (u2 - u6))
    (ex44 : x44 = (u16 * x43))
    (ex45 : x45 = (s2 + x44))
    (ex46 : x46 = (u18 * x41))
    (ex47 : x47 = (u19 * x42))
    (ex48 : x48 = (x46 - x47))
    (ex49 : x49 = (u17 * x48))
    (ex50 : x50 = (x45 + x49))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g36 : x63 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g48 : x59 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (g49 : u20 ≤ x61 + ((0:ℕ):ℝ)/2^0)
    (eS2 : S2 = s2)
    (eU2 : U2 = u2)
    (eU6 : U6 = u6)
    (eU10 : U10 = u10)
    (eU14 : U14 = u14)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU20 : U20 = u20)
    (eX41 : X41 = (U10 - U20))
    (eX42 : X42 = (U14 - U20))
    (eX43 : X43 = (U2 - U6))
    (eX44 : X44 = (U16 * X43))
    (eX45 : X45 = (S2 + X44))
    (eX46 : X46 = (U18 * X41))
    (eX47 : X47 = (U19 * X42))
    (eX48 : X48 = (X46 - X47))
    (eX49 : X49 = (U17 * X48))
    (eX50 : X50 = (X45 + X49))
    (hl : u19 ≤ U19)
    : X50 ≤ x50 := by
  have h8 : (0:ℝ) ≤ -3 + u14 := by linear_combination g36 - ex63
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h18 : (0:ℝ) ≤ u20 := by linear_combination g48 - ex59
  have h19 : (0:ℝ) ≤ 1 - u20 := by linear_combination g49 + ex61
  have h22 : (0:ℝ) ≤ U19 - u19 := by linear_combination hl
  have h23 : X43 = u2 - u6 := by linear_combination eX43 + eU2 - eU6
  have h24 : X44 = u16*u2 - u16*u6 := by linear_combination eX44 + (X43)*eU16 + (u16)*h23
  have h25 : X45 = s2 + u16*u2 - u16*u6 := by linear_combination eX45 + eS2 + h24
  have h26 : X41 = u10 - u20 := by linear_combination eX41 + eU10 - eU20
  have h27 : X46 = u10*u18 - u18*u20 := by linear_combination eX46 + (X41)*eU18 + (u18)*h26
  have h28 : X42 = u14 - u20 := by linear_combination eX42 + eU14 - eU20
  have h29 : X47 = U19*u14 - U19*u20 := by linear_combination eX47 + (U19)*h28
  have h30 : X48 = -U19*u14 + U19*u20 + u10*u18 - u18*u20 := by linear_combination eX48 + h27 - h29
  have h31 : X49 = -U19*u14*u17 + U19*u17*u20 + u10*u17*u18 - u17*u18*u20 := by linear_combination eX49 + (X48)*eU17 + (u17)*h30
  have h32 : X50 = -U19*u14*u17 + U19*u17*u20 + s2 + u10*u17*u18 + u16*u2 - u16*u6 - u17*u18*u20 := by linear_combination eX50 + h25 + h31
  have h33 : x44 = u16*u2 - u16*u6 := by linear_combination ex44 + (u16)*ex43
  have h34 : x45 = s2 + u16*u2 - u16*u6 := by linear_combination ex45 + h33
  have h35 : x46 = u10*u18 - u18*u20 := by linear_combination ex46 + (u18)*ex41
  have h36 : x47 = u14*u19 - u19*u20 := by linear_combination ex47 + (u19)*ex42
  have h37 : x48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination ex48 + h35 - h36
  have h38 : x49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex49 + (u17)*h37
  have h39 : x50 = s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex50 + h34 + h38
  have h40 : (0:ℝ) < u14 := by linear_combination h8
  have h42 : (0:ℝ) ≤ u14 - u20 := by linear_combination 2/3*h40 + 1/3*(mul_nonneg h40.le h19) + 1/3*(mul_nonneg h18 h8)
  have h43 : (0:ℝ) ≤ U19*u14 - U19*u20 - u14*u19 + u19*u20 := by linear_combination (mul_nonneg h22 h42)
  have h44 : (0:ℝ) ≤ U19*u14*u17 - U19*u17*u20 - u14*u17*u19 + u17*u19*u20 := by linear_combination (mul_nonneg h12 h43)
  have h45 : X50 ≤ x50 := by linear_combination h44 + h32 - h39
  exact h45

/-- component 2 falls with outer weight -/
def Fact24 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 19 → u' i = u i) → u 19 ≤ u' 19 → (n' 2) ≤ (n 2)

theorem fact24 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact24 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact24
  intro hs hu le
  exact core24 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 59) (g.valR s u 61) (g.valR s u 63) (g.valR s' u' 2) (g.valR s' u' 6) (g.valR s' u' 10) (g.valR s' u' 14) (g.valR s' u' 18) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (g.valR s' u' 47) (g.valR s' u' 48) (g.valR s' u' 49) (g.valR s' u' 50) (Graph.row wf s u 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s u 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s u 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s u 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s u 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s u 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s u 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s u 25 50 (.bin .add 45 49) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 36 ⟨.ge, 18, 63⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) (h.get 48 ⟨.ge, 24, 59⟩ rfl) (h.get 49 ⟨.le, 24, 61⟩ rfl) ((Graph.state wf s' u' 2 rfl).trans ((hs 2).trans (Graph.state wf s u 2 rfl).symm)) ((Graph.input wf s' u' 2 6 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 10 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 10 rfl rfl).symm)) ((Graph.input wf s' u' 10 14 rfl rfl).trans ((hu 10 (by decide)).trans (Graph.input wf s u 10 14 rfl rfl).symm)) ((Graph.input wf s' u' 14 18 rfl rfl).trans ((hu 14 (by decide)).trans (Graph.input wf s u 14 18 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 20 24 rfl rfl).trans ((hu 20 (by decide)).trans (Graph.input wf s u 20 24 rfl rfl).symm)) (Graph.row wf s' u' 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s' u' 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s' u' 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s' u' 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s' u' 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s' u' 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s' u' 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s' u' 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s' u' 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s' u' 25 50 (.bin .add 45 49) rfl rfl) ((Graph.input wf s u 19 23 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 19 23 rfl rfl).symm))

theorem core25 (s3 u3 u7 u11 u15 u16 u17 u18 u19 x51 x52 x53 x54 x55 x56 x57 x58 x59 x61 x62 x63 y0 y1 y2 y3 y4 : ℝ)
    (ex51 : x51 = (u3 - u7))
    (ex52 : x52 = (u16 * x51))
    (ex53 : x53 = (s3 + x52))
    (ex54 : x54 = (u11 * u18))
    (ex55 : x55 = (u15 * u19))
    (ex56 : x56 = (x54 - x55))
    (ex57 : x57 = (u17 * x56))
    (ex58 : x58 = (x53 + x57))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g30 : x61 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g31 : u11 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g38 : x63 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g45 : u18 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g46 : x62 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u3 - u7))
    (ey1 : y1 = (u16 * y0))
    (ey2 : y2 = (x58 - s3))
    (ey3 : y3 = (y2 - y1))
    (ey4 : y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y3 ≤ y4 := by
  have h6 : (0:ℝ) ≤ -1 + u11 := by linear_combination g30 - ex61
  have h7 : (0:ℝ) ≤ 2 - u11 := by linear_combination g31 + ex62
  have h8 : (0:ℝ) ≤ -3 + u15 := by linear_combination g38 - ex63
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h15 : (0:ℝ) ≤ 2 - u18 := by linear_combination g45 + ex62
  have h16 : (0:ℝ) ≤ -2 + u19 := by linear_combination g46 - ex62
  have h18 : x52 = u16*u3 - u16*u7 := by linear_combination ex52 + (u16)*ex51
  have h19 : x53 = s3 + u16*u3 - u16*u7 := by linear_combination ex53 + h18
  have h20 : x56 = u11*u18 - u15*u19 := by linear_combination ex56 + ex54 - ex55
  have h21 : x57 = u11*u17*u18 - u15*u17*u19 := by linear_combination ex57 + (u17)*h20
  have h22 : x58 = s3 + u11*u17*u18 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination ex58 + h19 + h21
  have h23 : y2 = u11*u17*u18 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination ey2 + h22
  have h24 : y1 = u16*u3 - u16*u7 := by linear_combination ey1 + (u16)*ey0
  have h25 : y3 = u11*u17*u18 - u15*u17*u19 := by linear_combination ey3 + h23 - h24
  have h26 : (0:ℝ) < u11 := by linear_combination h6
  have h28 : (0:ℝ) < u15 := by linear_combination h8
  have h29 : (0:ℝ) < u19 := by linear_combination h16
  have h30 : (0:ℝ) ≤ -u11*u18 + u15*u19 := by linear_combination 2*h7 + 4/3*h8 + 1/3*(mul_pos h28 h29) + (mul_nonneg h26.le h15) + 2/3*(mul_nonneg h28.le h16)
  have h31 : (0:ℝ) ≤ -u11*u17*u18 + u15*u17*u19 := by linear_combination (mul_nonneg h12 h30)
  have h32 : y3 ≤ y4 := by linear_combination h31 + h25 - ey4
  exact h32

/-- component 3 geometric residual is nonpositive -/
def Fact25 (s u n : Nat → ℝ) : Prop := (((n 3) - (s 3)) - ((u 16) * ((u 3) - (u 7)))) ≤ (0:ℝ)

theorem fact25 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact25 s u (g.stepR u s) := by
  unfold Fact25
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl)]
  exact core25 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) _ _ _ _ (0:ℝ) (Graph.row wf s u 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s u 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s u 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s u 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s u 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s u 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s u 33 58 (.bin .add 53 57) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 37 62 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 30 ⟨.ge, 15, 61⟩ rfl) (h.get 31 ⟨.le, 15, 62⟩ rfl) (h.get 38 ⟨.ge, 19, 63⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) (h.get 45 ⟨.le, 22, 62⟩ rfl) (h.get 46 ⟨.ge, 23, 62⟩ rfl) rfl rfl rfl rfl (by norm_num)

theorem core26 (s3 u3 u7 u11 u15 u16 u17 u18 u19 x51 x52 x53 x54 x55 x56 x57 x58 S3 U3 U7 U11 U15 U16 U17 U18 U19 X51 X52 X53 X54 X55 X56 X57 X58 : ℝ)
    (ex51 : x51 = (u3 - u7))
    (ex52 : x52 = (u16 * x51))
    (ex53 : x53 = (s3 + x52))
    (ex54 : x54 = (u11 * u18))
    (ex55 : x55 = (u15 * u19))
    (ex56 : x56 = (x54 - x55))
    (ex57 : x57 = (u17 * x56))
    (ex58 : x58 = (x53 + x57))
    (eU3 : U3 = u3)
    (eU7 : U7 = u7)
    (eU11 : U11 = u11)
    (eU15 : U15 = u15)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX51 : X51 = (U3 - U7))
    (eX52 : X52 = (U16 * X51))
    (eX53 : X53 = (S3 + X52))
    (eX54 : X54 = (U11 * U18))
    (eX55 : X55 = (U15 * U19))
    (eX56 : X56 = (X54 - X55))
    (eX57 : X57 = (U17 * X56))
    (eX58 : X58 = (X53 + X57))
    (hl : s3 ≤ S3)
    : x58 ≤ X58 := by
  have h20 : (0:ℝ) ≤ S3 - s3 := by linear_combination hl
  have h21 : x52 = u16*u3 - u16*u7 := by linear_combination ex52 + (u16)*ex51
  have h22 : x53 = s3 + u16*u3 - u16*u7 := by linear_combination ex53 + h21
  have h23 : x56 = u11*u18 - u15*u19 := by linear_combination ex56 + ex54 - ex55
  have h24 : x57 = u11*u17*u18 - u15*u17*u19 := by linear_combination ex57 + (u17)*h23
  have h25 : x58 = s3 + u11*u17*u18 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination ex58 + h22 + h24
  have h26 : X51 = u3 - u7 := by linear_combination eX51 + eU3 - eU7
  have h27 : X52 = u16*u3 - u16*u7 := by linear_combination eX52 + (X51)*eU16 + (u16)*h26
  have h28 : X53 = S3 + u16*u3 - u16*u7 := by linear_combination eX53 + h27
  have h29 : X54 = u11*u18 := by linear_combination eX54 + (U18)*eU11 + (u11)*eU18
  have h30 : X55 = u15*u19 := by linear_combination eX55 + (U19)*eU15 + (u15)*eU19
  have h31 : X56 = u11*u18 - u15*u19 := by linear_combination eX56 + h29 - h30
  have h32 : X57 = u11*u17*u18 - u15*u17*u19 := by linear_combination eX57 + (X56)*eU17 + (u17)*h31
  have h33 : X58 = S3 + u11*u17*u18 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination eX58 + h28 + h32
  have h34 : x58 ≤ X58 := by linear_combination h20 + h25 - h33
  exact h34

/-- component 3 grows with its old value -/
def Fact26 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 3 → s' i = s i) → (∀ i, u' i = u i) → s 3 ≤ s' 3 → (n 3) ≤ (n' 3)

theorem fact26 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact26 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact26
  intro hs hu le
  exact core26 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s' u' 3) (g.valR s' u' 7) (g.valR s' u' 11) (g.valR s' u' 15) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 51) (g.valR s' u' 52) (g.valR s' u' 53) (g.valR s' u' 54) (g.valR s' u' 55) (g.valR s' u' 56) (g.valR s' u' 57) (g.valR s' u' 58) (Graph.row wf s u 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s u 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s u 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s u 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s u 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s u 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s u 33 58 (.bin .add 53 57) rfl rfl) ((Graph.input wf s' u' 3 7 rfl rfl).trans ((hu 3).trans (Graph.input wf s u 3 7 rfl rfl).symm)) ((Graph.input wf s' u' 7 11 rfl rfl).trans ((hu 7).trans (Graph.input wf s u 7 11 rfl rfl).symm)) ((Graph.input wf s' u' 11 15 rfl rfl).trans ((hu 11).trans (Graph.input wf s u 11 15 rfl rfl).symm)) ((Graph.input wf s' u' 15 19 rfl rfl).trans ((hu 15).trans (Graph.input wf s u 15 19 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s' u' 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s' u' 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s' u' 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s' u' 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s' u' 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s' u' 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s' u' 33 58 (.bin .add 53 57) rfl rfl) ((Graph.state wf s u 3 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 3 rfl).symm))

theorem core27 (s3 u3 u7 u11 u15 u16 u17 u18 u19 x51 x52 x53 x54 x55 x56 x57 x58 x59 S3 U3 U7 U11 U15 U16 U17 U18 U19 X51 X52 X53 X54 X55 X56 X57 X58 : ℝ)
    (ex51 : x51 = (u3 - u7))
    (ex52 : x52 = (u16 * x51))
    (ex53 : x53 = (s3 + x52))
    (ex54 : x54 = (u11 * u18))
    (ex55 : x55 = (u15 * u19))
    (ex56 : x56 = (x54 - x55))
    (ex57 : x57 = (u17 * x56))
    (ex58 : x58 = (x53 + x57))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g40 : x59 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (eS3 : S3 = s3)
    (eU7 : U7 = u7)
    (eU11 : U11 = u11)
    (eU15 : U15 = u15)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX51 : X51 = (U3 - U7))
    (eX52 : X52 = (U16 * X51))
    (eX53 : X53 = (S3 + X52))
    (eX54 : X54 = (U11 * U18))
    (eX55 : X55 = (U15 * U19))
    (eX56 : X56 = (X54 - X55))
    (eX57 : X57 = (U17 * X56))
    (eX58 : X58 = (X53 + X57))
    (hl : u3 ≤ U3)
    : x58 ≤ X58 := by
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex59
  have h20 : (0:ℝ) ≤ U3 - u3 := by linear_combination hl
  have h21 : x52 = u16*u3 - u16*u7 := by linear_combination ex52 + (u16)*ex51
  have h22 : x53 = s3 + u16*u3 - u16*u7 := by linear_combination ex53 + h21
  have h23 : x56 = u11*u18 - u15*u19 := by linear_combination ex56 + ex54 - ex55
  have h24 : x57 = u11*u17*u18 - u15*u17*u19 := by linear_combination ex57 + (u17)*h23
  have h25 : x58 = s3 + u11*u17*u18 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination ex58 + h22 + h24
  have h26 : X51 = U3 - u7 := by linear_combination eX51 - eU7
  have h27 : X52 = U3*u16 - u16*u7 := by linear_combination eX52 + (X51)*eU16 + (u16)*h26
  have h28 : X53 = U3*u16 + s3 - u16*u7 := by linear_combination eX53 + eS3 + h27
  have h29 : X54 = u11*u18 := by linear_combination eX54 + (U18)*eU11 + (u11)*eU18
  have h30 : X55 = u15*u19 := by linear_combination eX55 + (U19)*eU15 + (u15)*eU19
  have h31 : X56 = u11*u18 - u15*u19 := by linear_combination eX56 + h29 - h30
  have h32 : X57 = u11*u17*u18 - u15*u17*u19 := by linear_combination eX57 + (X56)*eU17 + (u17)*h31
  have h33 : X58 = U3*u16 + s3 + u11*u17*u18 - u15*u17*u19 - u16*u7 := by linear_combination eX58 + h28 + h32
  have h36 : (0:ℝ) ≤ U3*u16 - u16*u3 := by linear_combination (mul_nonneg h10 h20)
  have h37 : x58 ≤ X58 := by linear_combination h36 + h25 - h33
  exact h37

/-- component 3 grows with input a -/
def Fact27 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 3 → u' i = u i) → u 3 ≤ u' 3 → (n 3) ≤ (n' 3)

theorem fact27 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact27 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact27
  intro hs hu le
  exact core27 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s' u' 3) (g.valR s' u' 7) (g.valR s' u' 11) (g.valR s' u' 15) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 51) (g.valR s' u' 52) (g.valR s' u' 53) (g.valR s' u' 54) (g.valR s' u' 55) (g.valR s' u' 56) (g.valR s' u' 57) (g.valR s' u' 58) (Graph.row wf s u 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s u 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s u 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s u 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s u 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s u 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s u 33 58 (.bin .add 53 57) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 40 ⟨.ge, 20, 59⟩ rfl) ((Graph.state wf s' u' 3 rfl).trans ((hs 3).trans (Graph.state wf s u 3 rfl).symm)) ((Graph.input wf s' u' 7 11 rfl rfl).trans ((hu 7 (by decide)).trans (Graph.input wf s u 7 11 rfl rfl).symm)) ((Graph.input wf s' u' 11 15 rfl rfl).trans ((hu 11 (by decide)).trans (Graph.input wf s u 11 15 rfl rfl).symm)) ((Graph.input wf s' u' 15 19 rfl rfl).trans ((hu 15 (by decide)).trans (Graph.input wf s u 15 19 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s' u' 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s' u' 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s' u' 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s' u' 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s' u' 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s' u' 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s' u' 33 58 (.bin .add 53 57) rfl rfl) ((Graph.input wf s u 3 7 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 3 7 rfl rfl).symm))

theorem core28 (s3 u3 u7 u11 u15 u16 u17 u18 u19 x51 x52 x53 x54 x55 x56 x57 x58 x59 S3 U3 U7 U11 U15 U16 U17 U18 U19 X51 X52 X53 X54 X55 X56 X57 X58 : ℝ)
    (ex51 : x51 = (u3 - u7))
    (ex52 : x52 = (u16 * x51))
    (ex53 : x53 = (s3 + x52))
    (ex54 : x54 = (u11 * u18))
    (ex55 : x55 = (u15 * u19))
    (ex56 : x56 = (x54 - x55))
    (ex57 : x57 = (u17 * x56))
    (ex58 : x58 = (x53 + x57))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g40 : x59 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (eS3 : S3 = s3)
    (eU3 : U3 = u3)
    (eU11 : U11 = u11)
    (eU15 : U15 = u15)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX51 : X51 = (U3 - U7))
    (eX52 : X52 = (U16 * X51))
    (eX53 : X53 = (S3 + X52))
    (eX54 : X54 = (U11 * U18))
    (eX55 : X55 = (U15 * U19))
    (eX56 : X56 = (X54 - X55))
    (eX57 : X57 = (U17 * X56))
    (eX58 : X58 = (X53 + X57))
    (hl : u7 ≤ U7)
    : X58 ≤ x58 := by
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex59
  have h20 : (0:ℝ) ≤ U7 - u7 := by linear_combination hl
  have h21 : X51 = -U7 + u3 := by linear_combination eX51 + eU3
  have h22 : X52 = -U7*u16 + u16*u3 := by linear_combination eX52 + (X51)*eU16 + (u16)*h21
  have h23 : X53 = -U7*u16 + s3 + u16*u3 := by linear_combination eX53 + eS3 + h22
  have h24 : X54 = u11*u18 := by linear_combination eX54 + (U18)*eU11 + (u11)*eU18
  have h25 : X55 = u15*u19 := by linear_combination eX55 + (U19)*eU15 + (u15)*eU19
  have h26 : X56 = u11*u18 - u15*u19 := by linear_combination eX56 + h24 - h25
  have h27 : X57 = u11*u17*u18 - u15*u17*u19 := by linear_combination eX57 + (X56)*eU17 + (u17)*h26
  have h28 : X58 = -U7*u16 + s3 + u11*u17*u18 - u15*u17*u19 + u16*u3 := by linear_combination eX58 + h23 + h27
  have h29 : x52 = u16*u3 - u16*u7 := by linear_combination ex52 + (u16)*ex51
  have h30 : x53 = s3 + u16*u3 - u16*u7 := by linear_combination ex53 + h29
  have h31 : x56 = u11*u18 - u15*u19 := by linear_combination ex56 + ex54 - ex55
  have h32 : x57 = u11*u17*u18 - u15*u17*u19 := by linear_combination ex57 + (u17)*h31
  have h33 : x58 = s3 + u11*u17*u18 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination ex58 + h30 + h32
  have h34 : (0:ℝ) ≤ U7*u16 - u16*u7 := by linear_combination (mul_nonneg h10 h20)
  have h35 : X58 ≤ x58 := by linear_combination h34 + h28 - h33
  exact h35

/-- component 3 falls with input b -/
def Fact28 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 7 → u' i = u i) → u 7 ≤ u' 7 → (n' 3) ≤ (n 3)

theorem fact28 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact28 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact28
  intro hs hu le
  exact core28 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s' u' 3) (g.valR s' u' 7) (g.valR s' u' 11) (g.valR s' u' 15) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 51) (g.valR s' u' 52) (g.valR s' u' 53) (g.valR s' u' 54) (g.valR s' u' 55) (g.valR s' u' 56) (g.valR s' u' 57) (g.valR s' u' 58) (Graph.row wf s u 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s u 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s u 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s u 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s u 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s u 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s u 33 58 (.bin .add 53 57) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 40 ⟨.ge, 20, 59⟩ rfl) ((Graph.state wf s' u' 3 rfl).trans ((hs 3).trans (Graph.state wf s u 3 rfl).symm)) ((Graph.input wf s' u' 3 7 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 7 rfl rfl).symm)) ((Graph.input wf s' u' 11 15 rfl rfl).trans ((hu 11 (by decide)).trans (Graph.input wf s u 11 15 rfl rfl).symm)) ((Graph.input wf s' u' 15 19 rfl rfl).trans ((hu 15 (by decide)).trans (Graph.input wf s u 15 19 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s' u' 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s' u' 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s' u' 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s' u' 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s' u' 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s' u' 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s' u' 33 58 (.bin .add 53 57) rfl rfl) ((Graph.input wf s u 7 11 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 7 11 rfl rfl).symm))

theorem core29 (s3 u3 u7 u11 u15 u16 u17 u18 u19 x51 x52 x53 x54 x55 x56 x57 x58 x59 x61 S3 U3 U7 U11 U15 U16 U17 U18 U19 X51 X52 X53 X54 X55 X56 X57 X58 : ℝ)
    (ex51 : x51 = (u3 - u7))
    (ex52 : x52 = (u16 * x51))
    (ex53 : x53 = (s3 + x52))
    (ex54 : x54 = (u11 * u18))
    (ex55 : x55 = (u15 * u19))
    (ex56 : x56 = (x54 - x55))
    (ex57 : x57 = (u17 * x56))
    (ex58 : x58 = (x53 + x57))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g14 : x61 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g22 : x59 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g23 : u7 ≤ x61 + ((0:ℕ):ℝ)/2^0)
    (eS3 : S3 = s3)
    (eU3 : U3 = u3)
    (eU7 : U7 = u7)
    (eU11 : U11 = u11)
    (eU15 : U15 = u15)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX51 : X51 = (U3 - U7))
    (eX52 : X52 = (U16 * X51))
    (eX53 : X53 = (S3 + X52))
    (eX54 : X54 = (U11 * U18))
    (eX55 : X55 = (U15 * U19))
    (eX56 : X56 = (X54 - X55))
    (eX57 : X57 = (U17 * X56))
    (eX58 : X58 = (X53 + X57))
    (hl : u16 ≤ U16)
    : x58 ≤ X58 := by
  have h2 : (0:ℝ) ≤ -1 + u3 := by linear_combination g14 - ex61
  have h4 : (0:ℝ) ≤ u7 := by linear_combination g22 - ex59
  have h5 : (0:ℝ) ≤ 1 - u7 := by linear_combination g23 + ex61
  have h20 : (0:ℝ) ≤ U16 - u16 := by linear_combination hl
  have h21 : x52 = u16*u3 - u16*u7 := by linear_combination ex52 + (u16)*ex51
  have h22 : x53 = s3 + u16*u3 - u16*u7 := by linear_combination ex53 + h21
  have h23 : x56 = u11*u18 - u15*u19 := by linear_combination ex56 + ex54 - ex55
  have h24 : x57 = u11*u17*u18 - u15*u17*u19 := by linear_combination ex57 + (u17)*h23
  have h25 : x58 = s3 + u11*u17*u18 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination ex58 + h22 + h24
  have h26 : X51 = u3 - u7 := by linear_combination eX51 + eU3 - eU7
  have h27 : X52 = U16*u3 - U16*u7 := by linear_combination eX52 + (U16)*h26
  have h28 : X53 = U16*u3 - U16*u7 + s3 := by linear_combination eX53 + eS3 + h27
  have h29 : X54 = u11*u18 := by linear_combination eX54 + (U18)*eU11 + (u11)*eU18
  have h30 : X55 = u15*u19 := by linear_combination eX55 + (U19)*eU15 + (u15)*eU19
  have h31 : X56 = u11*u18 - u15*u19 := by linear_combination eX56 + h29 - h30
  have h32 : X57 = u11*u17*u18 - u15*u17*u19 := by linear_combination eX57 + (X56)*eU17 + (u17)*h31
  have h33 : X58 = U16*u3 - U16*u7 + s3 + u11*u17*u18 - u15*u17*u19 := by linear_combination eX58 + h28 + h32
  have h34 : (0:ℝ) < u3 := by linear_combination h2
  have h35 : (0:ℝ) ≤ u3 - u7 := by linear_combination (mul_nonneg h34.le h5) + (mul_nonneg h4 h2)
  have h36 : (0:ℝ) ≤ U16*u3 - U16*u7 - u16*u3 + u16*u7 := by linear_combination (mul_nonneg h20 h35)
  have h37 : x58 ≤ X58 := by linear_combination h36 + h25 - h33
  exact h37

/-- component 3 grows with tx -/
def Fact29 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 16 → u' i = u i) → u 16 ≤ u' 16 → (n 3) ≤ (n' 3)

theorem fact29 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact29 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact29
  intro hs hu le
  exact core29 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 61) (g.valR s' u' 3) (g.valR s' u' 7) (g.valR s' u' 11) (g.valR s' u' 15) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 51) (g.valR s' u' 52) (g.valR s' u' 53) (g.valR s' u' 54) (g.valR s' u' 55) (g.valR s' u' 56) (g.valR s' u' 57) (g.valR s' u' 58) (Graph.row wf s u 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s u 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s u 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s u 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s u 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s u 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s u 33 58 (.bin .add 53 57) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 14 ⟨.ge, 7, 61⟩ rfl) (h.get 22 ⟨.ge, 11, 59⟩ rfl) (h.get 23 ⟨.le, 11, 61⟩ rfl) ((Graph.state wf s' u' 3 rfl).trans ((hs 3).trans (Graph.state wf s u 3 rfl).symm)) ((Graph.input wf s' u' 3 7 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 7 rfl rfl).symm)) ((Graph.input wf s' u' 7 11 rfl rfl).trans ((hu 7 (by decide)).trans (Graph.input wf s u 7 11 rfl rfl).symm)) ((Graph.input wf s' u' 11 15 rfl rfl).trans ((hu 11 (by decide)).trans (Graph.input wf s u 11 15 rfl rfl).symm)) ((Graph.input wf s' u' 15 19 rfl rfl).trans ((hu 15 (by decide)).trans (Graph.input wf s u 15 19 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s' u' 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s' u' 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s' u' 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s' u' 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s' u' 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s' u' 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s' u' 33 58 (.bin .add 53 57) rfl rfl) ((Graph.input wf s u 16 20 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 16 20 rfl rfl).symm))

theorem core30 (s3 u3 u7 u11 u15 u16 u17 u18 u19 x51 x52 x53 x54 x55 x56 x57 x58 x61 x62 x63 S3 U3 U7 U11 U15 U16 U17 U18 U19 X51 X52 X53 X54 X55 X56 X57 X58 : ℝ)
    (ex51 : x51 = (u3 - u7))
    (ex52 : x52 = (u16 * x51))
    (ex53 : x53 = (s3 + x52))
    (ex54 : x54 = (u11 * u18))
    (ex55 : x55 = (u15 * u19))
    (ex56 : x56 = (x54 - x55))
    (ex57 : x57 = (u17 * x56))
    (ex58 : x58 = (x53 + x57))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g30 : x61 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g31 : u11 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g38 : x63 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g45 : u18 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g46 : x62 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (eS3 : S3 = s3)
    (eU3 : U3 = u3)
    (eU7 : U7 = u7)
    (eU11 : U11 = u11)
    (eU15 : U15 = u15)
    (eU16 : U16 = u16)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX51 : X51 = (U3 - U7))
    (eX52 : X52 = (U16 * X51))
    (eX53 : X53 = (S3 + X52))
    (eX54 : X54 = (U11 * U18))
    (eX55 : X55 = (U15 * U19))
    (eX56 : X56 = (X54 - X55))
    (eX57 : X57 = (U17 * X56))
    (eX58 : X58 = (X53 + X57))
    (hl : u17 ≤ U17)
    : X58 ≤ x58 := by
  have h6 : (0:ℝ) ≤ -1 + u11 := by linear_combination g30 - ex61
  have h7 : (0:ℝ) ≤ 2 - u11 := by linear_combination g31 + ex62
  have h8 : (0:ℝ) ≤ -3 + u15 := by linear_combination g38 - ex63
  have h15 : (0:ℝ) ≤ 2 - u18 := by linear_combination g45 + ex62
  have h16 : (0:ℝ) ≤ -2 + u19 := by linear_combination g46 - ex62
  have h20 : (0:ℝ) ≤ U17 - u17 := by linear_combination hl
  have h21 : X51 = u3 - u7 := by linear_combination eX51 + eU3 - eU7
  have h22 : X52 = u16*u3 - u16*u7 := by linear_combination eX52 + (X51)*eU16 + (u16)*h21
  have h23 : X53 = s3 + u16*u3 - u16*u7 := by linear_combination eX53 + eS3 + h22
  have h24 : X54 = u11*u18 := by linear_combination eX54 + (U18)*eU11 + (u11)*eU18
  have h25 : X55 = u15*u19 := by linear_combination eX55 + (U19)*eU15 + (u15)*eU19
  have h26 : X56 = u11*u18 - u15*u19 := by linear_combination eX56 + h24 - h25
  have h27 : X57 = U17*u11*u18 - U17*u15*u19 := by linear_combination eX57 + (U17)*h26
  have h28 : X58 = U17*u11*u18 - U17*u15*u19 + s3 + u16*u3 - u16*u7 := by linear_combination eX58 + h23 + h27
  have h29 : x52 = u16*u3 - u16*u7 := by linear_combination ex52 + (u16)*ex51
  have h30 : x53 = s3 + u16*u3 - u16*u7 := by linear_combination ex53 + h29
  have h31 : x56 = u11*u18 - u15*u19 := by linear_combination ex56 + ex54 - ex55
  have h32 : x57 = u11*u17*u18 - u15*u17*u19 := by linear_combination ex57 + (u17)*h31
  have h33 : x58 = s3 + u11*u17*u18 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination ex58 + h30 + h32
  have h34 : (0:ℝ) < u11 := by linear_combination h6
  have h36 : (0:ℝ) < u15 := by linear_combination h8
  have h37 : (0:ℝ) < u19 := by linear_combination h16
  have h38 : (0:ℝ) ≤ -u11*u18 + u15*u19 := by linear_combination 2*h7 + 4/3*h8 + 1/3*(mul_pos h36 h37) + (mul_nonneg h34.le h15) + 2/3*(mul_nonneg h36.le h16)
  have h39 : (0:ℝ) ≤ -U17*u11*u18 + U17*u15*u19 + u11*u17*u18 - u15*u17*u19 := by linear_combination (mul_nonneg h20 h38)
  have h40 : X58 ≤ x58 := by linear_combination h39 + h28 - h33
  exact h40

/-- component 3 falls with tr -/
def Fact30 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 17 → u' i = u i) → u 17 ≤ u' 17 → (n' 3) ≤ (n 3)

theorem fact30 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact30 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact30
  intro hs hu le
  exact core30 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s' u' 3) (g.valR s' u' 7) (g.valR s' u' 11) (g.valR s' u' 15) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 51) (g.valR s' u' 52) (g.valR s' u' 53) (g.valR s' u' 54) (g.valR s' u' 55) (g.valR s' u' 56) (g.valR s' u' 57) (g.valR s' u' 58) (Graph.row wf s u 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s u 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s u 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s u 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s u 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s u 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s u 33 58 (.bin .add 53 57) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 37 62 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 30 ⟨.ge, 15, 61⟩ rfl) (h.get 31 ⟨.le, 15, 62⟩ rfl) (h.get 38 ⟨.ge, 19, 63⟩ rfl) (h.get 45 ⟨.le, 22, 62⟩ rfl) (h.get 46 ⟨.ge, 23, 62⟩ rfl) ((Graph.state wf s' u' 3 rfl).trans ((hs 3).trans (Graph.state wf s u 3 rfl).symm)) ((Graph.input wf s' u' 3 7 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 7 rfl rfl).symm)) ((Graph.input wf s' u' 7 11 rfl rfl).trans ((hu 7 (by decide)).trans (Graph.input wf s u 7 11 rfl rfl).symm)) ((Graph.input wf s' u' 11 15 rfl rfl).trans ((hu 11 (by decide)).trans (Graph.input wf s u 11 15 rfl rfl).symm)) ((Graph.input wf s' u' 15 19 rfl rfl).trans ((hu 15 (by decide)).trans (Graph.input wf s u 15 19 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s' u' 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s' u' 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s' u' 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s' u' 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s' u' 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s' u' 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s' u' 33 58 (.bin .add 53 57) rfl rfl) ((Graph.input wf s u 17 21 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 17 21 rfl rfl).symm))

theorem core31 (s3 u3 u7 u11 u15 u16 u17 u18 u19 x51 x52 x53 x54 x55 x56 x57 x58 x59 x61 S3 U3 U7 U11 U15 U16 U17 U18 U19 X51 X52 X53 X54 X55 X56 X57 X58 : ℝ)
    (ex51 : x51 = (u3 - u7))
    (ex52 : x52 = (u16 * x51))
    (ex53 : x53 = (s3 + x52))
    (ex54 : x54 = (u11 * u18))
    (ex55 : x55 = (u15 * u19))
    (ex56 : x56 = (x54 - x55))
    (ex57 : x57 = (u17 * x56))
    (ex58 : x58 = (x53 + x57))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g30 : x61 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (eS3 : S3 = s3)
    (eU3 : U3 = u3)
    (eU7 : U7 = u7)
    (eU11 : U11 = u11)
    (eU15 : U15 = u15)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU19 : U19 = u19)
    (eX51 : X51 = (U3 - U7))
    (eX52 : X52 = (U16 * X51))
    (eX53 : X53 = (S3 + X52))
    (eX54 : X54 = (U11 * U18))
    (eX55 : X55 = (U15 * U19))
    (eX56 : X56 = (X54 - X55))
    (eX57 : X57 = (U17 * X56))
    (eX58 : X58 = (X53 + X57))
    (hl : u18 ≤ U18)
    : x58 ≤ X58 := by
  have h6 : (0:ℝ) ≤ -1 + u11 := by linear_combination g30 - ex61
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h20 : (0:ℝ) ≤ U18 - u18 := by linear_combination hl
  have h21 : x52 = u16*u3 - u16*u7 := by linear_combination ex52 + (u16)*ex51
  have h22 : x53 = s3 + u16*u3 - u16*u7 := by linear_combination ex53 + h21
  have h23 : x56 = u11*u18 - u15*u19 := by linear_combination ex56 + ex54 - ex55
  have h24 : x57 = u11*u17*u18 - u15*u17*u19 := by linear_combination ex57 + (u17)*h23
  have h25 : x58 = s3 + u11*u17*u18 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination ex58 + h22 + h24
  have h26 : X51 = u3 - u7 := by linear_combination eX51 + eU3 - eU7
  have h27 : X52 = u16*u3 - u16*u7 := by linear_combination eX52 + (X51)*eU16 + (u16)*h26
  have h28 : X53 = s3 + u16*u3 - u16*u7 := by linear_combination eX53 + eS3 + h27
  have h29 : X54 = U18*u11 := by linear_combination eX54 + (U18)*eU11
  have h30 : X55 = u15*u19 := by linear_combination eX55 + (U19)*eU15 + (u15)*eU19
  have h31 : X56 = U18*u11 - u15*u19 := by linear_combination eX56 + h29 - h30
  have h32 : X57 = U18*u11*u17 - u15*u17*u19 := by linear_combination eX57 + (X56)*eU17 + (u17)*h31
  have h33 : X58 = U18*u11*u17 + s3 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination eX58 + h28 + h32
  have h35 : (0:ℝ) < u11 := by linear_combination h6
  have h37 : (0:ℝ) ≤ U18*u11*u17 - u11*u17*u18 := by linear_combination (mul_nonneg (mul_nonneg h35.le h12) h20)
  have h38 : x58 ≤ X58 := by linear_combination h37 + h25 - h33
  exact h38

/-- component 3 grows with inner weight -/
def Fact31 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 18 → u' i = u i) → u 18 ≤ u' 18 → (n 3) ≤ (n' 3)

theorem fact31 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact31 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact31
  intro hs hu le
  exact core31 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 61) (g.valR s' u' 3) (g.valR s' u' 7) (g.valR s' u' 11) (g.valR s' u' 15) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 51) (g.valR s' u' 52) (g.valR s' u' 53) (g.valR s' u' 54) (g.valR s' u' 55) (g.valR s' u' 56) (g.valR s' u' 57) (g.valR s' u' 58) (Graph.row wf s u 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s u 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s u 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s u 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s u 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s u 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s u 33 58 (.bin .add 53 57) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 30 ⟨.ge, 15, 61⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) ((Graph.state wf s' u' 3 rfl).trans ((hs 3).trans (Graph.state wf s u 3 rfl).symm)) ((Graph.input wf s' u' 3 7 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 7 rfl rfl).symm)) ((Graph.input wf s' u' 7 11 rfl rfl).trans ((hu 7 (by decide)).trans (Graph.input wf s u 7 11 rfl rfl).symm)) ((Graph.input wf s' u' 11 15 rfl rfl).trans ((hu 11 (by decide)).trans (Graph.input wf s u 11 15 rfl rfl).symm)) ((Graph.input wf s' u' 15 19 rfl rfl).trans ((hu 15 (by decide)).trans (Graph.input wf s u 15 19 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s' u' 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s' u' 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s' u' 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s' u' 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s' u' 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s' u' 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s' u' 33 58 (.bin .add 53 57) rfl rfl) ((Graph.input wf s u 18 22 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 18 22 rfl rfl).symm))

theorem core32 (s3 u3 u7 u11 u15 u16 u17 u18 u19 x51 x52 x53 x54 x55 x56 x57 x58 x59 x63 S3 U3 U7 U11 U15 U16 U17 U18 U19 X51 X52 X53 X54 X55 X56 X57 X58 : ℝ)
    (ex51 : x51 = (u3 - u7))
    (ex52 : x52 = (u16 * x51))
    (ex53 : x53 = (s3 + x52))
    (ex54 : x54 = (u11 * u18))
    (ex55 : x55 = (u15 * u19))
    (ex56 : x56 = (x54 - x55))
    (ex57 : x57 = (u17 * x56))
    (ex58 : x58 = (x53 + x57))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g38 : x63 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (eS3 : S3 = s3)
    (eU3 : U3 = u3)
    (eU7 : U7 = u7)
    (eU11 : U11 = u11)
    (eU15 : U15 = u15)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eX51 : X51 = (U3 - U7))
    (eX52 : X52 = (U16 * X51))
    (eX53 : X53 = (S3 + X52))
    (eX54 : X54 = (U11 * U18))
    (eX55 : X55 = (U15 * U19))
    (eX56 : X56 = (X54 - X55))
    (eX57 : X57 = (U17 * X56))
    (eX58 : X58 = (X53 + X57))
    (hl : u19 ≤ U19)
    : X58 ≤ x58 := by
  have h8 : (0:ℝ) ≤ -3 + u15 := by linear_combination g38 - ex63
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h20 : (0:ℝ) ≤ U19 - u19 := by linear_combination hl
  have h21 : X51 = u3 - u7 := by linear_combination eX51 + eU3 - eU7
  have h22 : X52 = u16*u3 - u16*u7 := by linear_combination eX52 + (X51)*eU16 + (u16)*h21
  have h23 : X53 = s3 + u16*u3 - u16*u7 := by linear_combination eX53 + eS3 + h22
  have h24 : X54 = u11*u18 := by linear_combination eX54 + (U18)*eU11 + (u11)*eU18
  have h25 : X55 = U19*u15 := by linear_combination eX55 + (U19)*eU15
  have h26 : X56 = -U19*u15 + u11*u18 := by linear_combination eX56 + h24 - h25
  have h27 : X57 = -U19*u15*u17 + u11*u17*u18 := by linear_combination eX57 + (X56)*eU17 + (u17)*h26
  have h28 : X58 = -U19*u15*u17 + s3 + u11*u17*u18 + u16*u3 - u16*u7 := by linear_combination eX58 + h23 + h27
  have h29 : x52 = u16*u3 - u16*u7 := by linear_combination ex52 + (u16)*ex51
  have h30 : x53 = s3 + u16*u3 - u16*u7 := by linear_combination ex53 + h29
  have h31 : x56 = u11*u18 - u15*u19 := by linear_combination ex56 + ex54 - ex55
  have h32 : x57 = u11*u17*u18 - u15*u17*u19 := by linear_combination ex57 + (u17)*h31
  have h33 : x58 = s3 + u11*u17*u18 - u15*u17*u19 + u16*u3 - u16*u7 := by linear_combination ex58 + h30 + h32
  have h34 : (0:ℝ) < u15 := by linear_combination h8
  have h36 : (0:ℝ) ≤ U19*u15*u17 - u15*u17*u19 := by linear_combination (mul_nonneg (mul_nonneg h34.le h12) h20)
  have h37 : X58 ≤ x58 := by linear_combination h36 + h28 - h33
  exact h37

/-- component 3 falls with outer weight -/
def Fact32 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 19 → u' i = u i) → u 19 ≤ u' 19 → (n' 3) ≤ (n 3)

theorem fact32 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact32 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact32
  intro hs hu le
  exact core32 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 63) (g.valR s' u' 3) (g.valR s' u' 7) (g.valR s' u' 11) (g.valR s' u' 15) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 51) (g.valR s' u' 52) (g.valR s' u' 53) (g.valR s' u' 54) (g.valR s' u' 55) (g.valR s' u' 56) (g.valR s' u' 57) (g.valR s' u' 58) (Graph.row wf s u 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s u 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s u 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s u 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s u 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s u 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s u 33 58 (.bin .add 53 57) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 38 63 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 38 ⟨.ge, 19, 63⟩ rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) ((Graph.state wf s' u' 3 rfl).trans ((hs 3).trans (Graph.state wf s u 3 rfl).symm)) ((Graph.input wf s' u' 3 7 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 7 rfl rfl).symm)) ((Graph.input wf s' u' 7 11 rfl rfl).trans ((hu 7 (by decide)).trans (Graph.input wf s u 7 11 rfl rfl).symm)) ((Graph.input wf s' u' 11 15 rfl rfl).trans ((hu 11 (by decide)).trans (Graph.input wf s u 11 15 rfl rfl).symm)) ((Graph.input wf s' u' 15 19 rfl rfl).trans ((hu 15 (by decide)).trans (Graph.input wf s u 15 19 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) (Graph.row wf s' u' 26 51 (.bin .sub 7 11) rfl rfl) (Graph.row wf s' u' 27 52 (.bin .mul 20 51) rfl rfl) (Graph.row wf s' u' 28 53 (.bin .add 3 52) rfl rfl) (Graph.row wf s' u' 29 54 (.bin .mul 15 22) rfl rfl) (Graph.row wf s' u' 30 55 (.bin .mul 19 23) rfl rfl) (Graph.row wf s' u' 31 56 (.bin .sub 54 55) rfl rfl) (Graph.row wf s' u' 32 57 (.bin .mul 21 56) rfl rfl) (Graph.row wf s' u' 33 58 (.bin .add 53 57) rfl rfl) ((Graph.input wf s u 19 23 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 19 23 rfl rfl).symm))

theorem core33 (s2 u2 u6 u10 u14 u16 u17 u18 u19 u20 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x59 x61 x62 S2 U2 U6 U10 U14 U16 U17 U18 U19 U20 X41 X42 X43 X44 X45 X46 X47 X48 X49 X50 : ℝ)
    (ex41 : x41 = (u10 - u20))
    (ex42 : x42 = (u14 - u20))
    (ex43 : x43 = (u2 - u6))
    (ex44 : x44 = (u16 * x43))
    (ex45 : x45 = (s2 + x44))
    (ex46 : x46 = (u18 * x41))
    (ex47 : x47 = (u19 * x42))
    (ex48 : x48 = (x46 - x47))
    (ex49 : x49 = (u17 * x48))
    (ex50 : x50 = (x45 + x49))
    (ex59 : x59 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g42 : x59 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g44 : x61 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g45 : u18 ≤ x62 + ((0:ℕ):ℝ)/2^0)
    (g46 : x62 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (eS2 : S2 = s2)
    (eU2 : U2 = u2)
    (eU6 : U6 = u6)
    (eU10 : U10 = u10)
    (eU14 : U14 = u14)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eX41 : X41 = (U10 - U20))
    (eX42 : X42 = (U14 - U20))
    (eX43 : X43 = (U2 - U6))
    (eX44 : X44 = (U16 * X43))
    (eX45 : X45 = (S2 + X44))
    (eX46 : X46 = (U18 * X41))
    (eX47 : X47 = (U19 * X42))
    (eX48 : X48 = (X46 - X47))
    (eX49 : X49 = (U17 * X48))
    (eX50 : X50 = (X45 + X49))
    (hl : u20 ≤ U20)
    : x50 ≤ X50 := by
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex59
  have h14 : (0:ℝ) ≤ -1 + u18 := by linear_combination g44 - ex61
  have h15 : (0:ℝ) ≤ 2 - u18 := by linear_combination g45 + ex62
  have h16 : (0:ℝ) ≤ -2 + u19 := by linear_combination g46 - ex62
  have h22 : (0:ℝ) ≤ U20 - u20 := by linear_combination hl
  have h23 : x44 = u16*u2 - u16*u6 := by linear_combination ex44 + (u16)*ex43
  have h24 : x45 = s2 + u16*u2 - u16*u6 := by linear_combination ex45 + h23
  have h25 : x46 = u10*u18 - u18*u20 := by linear_combination ex46 + (u18)*ex41
  have h26 : x47 = u14*u19 - u19*u20 := by linear_combination ex47 + (u19)*ex42
  have h27 : x48 = u10*u18 - u14*u19 - u18*u20 + u19*u20 := by linear_combination ex48 + h25 - h26
  have h28 : x49 = u10*u17*u18 - u14*u17*u19 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex49 + (u17)*h27
  have h29 : x50 = s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 - u17*u18*u20 + u17*u19*u20 := by linear_combination ex50 + h24 + h28
  have h30 : X43 = u2 - u6 := by linear_combination eX43 + eU2 - eU6
  have h31 : X44 = u16*u2 - u16*u6 := by linear_combination eX44 + (X43)*eU16 + (u16)*h30
  have h32 : X45 = s2 + u16*u2 - u16*u6 := by linear_combination eX45 + eS2 + h31
  have h33 : X41 = -U20 + u10 := by linear_combination eX41 + eU10
  have h34 : X46 = -U20*u18 + u10*u18 := by linear_combination eX46 + (X41)*eU18 + (u18)*h33
  have h35 : X42 = -U20 + u14 := by linear_combination eX42 + eU14
  have h36 : X47 = -U20*u19 + u14*u19 := by linear_combination eX47 + (X42)*eU19 + (u19)*h35
  have h37 : X48 = -U20*u18 + U20*u19 + u10*u18 - u14*u19 := by linear_combination eX48 + h34 - h36
  have h38 : X49 = -U20*u17*u18 + U20*u17*u19 + u10*u17*u18 - u14*u17*u19 := by linear_combination eX49 + (X48)*eU17 + (u17)*h37
  have h39 : X50 = -U20*u17*u18 + U20*u17*u19 + s2 + u10*u17*u18 - u14*u17*u19 + u16*u2 - u16*u6 := by linear_combination eX50 + h32 + h38
  have h40 : (0:ℝ) < u18 := by linear_combination h14
  have h41 : (0:ℝ) < u19 := by linear_combination h16
  have h42 : (0:ℝ) ≤ -u18 + u19 := by linear_combination 1/2*(mul_nonneg h40.le h16) + 1/2*(mul_nonneg h41.le h15)
  have h43 : (0:ℝ) ≤ -U20*u18 + U20*u19 + u18*u20 - u19*u20 := by linear_combination (mul_nonneg h22 h42)
  have h44 : (0:ℝ) ≤ -U20*u17*u18 + U20*u17*u19 + u17*u18*u20 - u17*u19*u20 := by linear_combination (mul_nonneg h12 h43)
  have h45 : x50 ≤ X50 := by linear_combination h44 + h29 - h39
  exact h45

/-- component 2 grows with pressure -/
def Fact33 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 20 → u' i = u i) → u 20 ≤ u' 20 → (n 2) ≤ (n' 2)

theorem fact33 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact33 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact33
  intro hs hu le
  exact core33 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 59) (g.valR s u 61) (g.valR s u 62) (g.valR s' u' 2) (g.valR s' u' 6) (g.valR s' u' 10) (g.valR s' u' 14) (g.valR s' u' 18) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (g.valR s' u' 47) (g.valR s' u' 48) (g.valR s' u' 49) (g.valR s' u' 50) (Graph.row wf s u 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s u 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s u 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s u 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s u 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s u 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s u 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s u 25 50 (.bin .add 45 49) rfl rfl) (Graph.row wf s u 34 59 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 36 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 37 62 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 42 ⟨.ge, 21, 59⟩ rfl) (h.get 44 ⟨.ge, 22, 61⟩ rfl) (h.get 45 ⟨.le, 22, 62⟩ rfl) (h.get 46 ⟨.ge, 23, 62⟩ rfl) ((Graph.state wf s' u' 2 rfl).trans ((hs 2).trans (Graph.state wf s u 2 rfl).symm)) ((Graph.input wf s' u' 2 6 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 10 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 10 rfl rfl).symm)) ((Graph.input wf s' u' 10 14 rfl rfl).trans ((hu 10 (by decide)).trans (Graph.input wf s u 10 14 rfl rfl).symm)) ((Graph.input wf s' u' 14 18 rfl rfl).trans ((hu 14 (by decide)).trans (Graph.input wf s u 14 18 rfl rfl).symm)) ((Graph.input wf s' u' 16 20 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 20 rfl rfl).symm)) ((Graph.input wf s' u' 17 21 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 21 rfl rfl).symm)) ((Graph.input wf s' u' 18 22 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 22 rfl rfl).symm)) ((Graph.input wf s' u' 19 23 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 23 rfl rfl).symm)) (Graph.row wf s' u' 16 41 (.bin .sub 14 24) rfl rfl) (Graph.row wf s' u' 17 42 (.bin .sub 18 24) rfl rfl) (Graph.row wf s' u' 18 43 (.bin .sub 6 10) rfl rfl) (Graph.row wf s' u' 19 44 (.bin .mul 20 43) rfl rfl) (Graph.row wf s' u' 20 45 (.bin .add 2 44) rfl rfl) (Graph.row wf s' u' 21 46 (.bin .mul 22 41) rfl rfl) (Graph.row wf s' u' 22 47 (.bin .mul 23 42) rfl rfl) (Graph.row wf s' u' 23 48 (.bin .sub 46 47) rfl rfl) (Graph.row wf s' u' 24 49 (.bin .mul 21 48) rfl rfl) (Graph.row wf s' u' 25 50 (.bin .add 45 49) rfl rfl) ((Graph.input wf s u 20 24 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 20 24 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact2 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact4 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact5 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact6 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact7 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact8 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    Fact9 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact10 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact11 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact12 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact13 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact14 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact15 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact16 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    Fact17 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact18 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact19 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact20 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact21 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact22 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact23 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact24 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    Fact25 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact26 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact27 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact28 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact29 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact30 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact31 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact32 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact33 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fun _ _ h' => fact2 h h', fun _ _ h' => fact3 h h', fun _ _ h' => fact4 h h', fun _ _ h' => fact5 h h', fun _ _ h' => fact6 h h', fun _ _ h' => fact7 h h', fun _ _ h' => fact8 h h', fact9 h, fun _ _ h' => fact10 h h', fun _ _ h' => fact11 h h', fun _ _ h' => fact12 h h', fun _ _ h' => fact13 h h', fun _ _ h' => fact14 h h', fun _ _ h' => fact15 h h', fun _ _ h' => fact16 h h', fact17 h, fun _ _ h' => fact18 h h', fun _ _ h' => fact19 h h', fun _ _ h' => fact20 h h', fun _ _ h' => fact21 h h', fun _ _ h' => fact22 h h', fun _ _ h' => fact23 h h', fun _ _ h' => fact24 h h', fact25 h, fun _ _ h' => fact26 h h', fun _ _ h' => fact27 h h', fun _ _ h' => fact28 h h', fun _ _ h' => fact29 h h', fun _ _ h' => fact30 h h', fun _ _ h' => fact31 h h', fun _ _ h' => fact32 h h', fun _ _ h' => fact33 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 25 40])
def gStep : StepCert := ⟨100, gPlan, [(0, 737281, 68), (1, 737281, 68), (2, 917505, 68), (3, 737281, 68)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0), (44, 0, 0), (45, 0, 0), (46, 0, 0), (47, 0, 0), (48, 0, 0), (49, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(737281, 68), (737281, 68), (917505, 68), (737281, 68)], [], 1, [(737281, 68), (737281, 68), (917505, 68), (737281, 68)], []⟩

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
def stepSource : Source := ⟨4, 21, 0, [
    .inp 16,
    .inp 17,
    .inp 18,
    .inp 19,
    .inp 20,
    .inp 8,
    .inp 12,
    .state 0,
    .inp 0,
    .inp 4,
    .bin .sub 8 9,
    .bin .mul 0 10,
    .bin .add 7 11,
    .bin .mul 2 5,
    .bin .mul 3 6,
    .bin .sub 13 14,
    .bin .mul 1 15,
    .bin .add 12 16,
    .inp 9,
    .inp 13,
    .state 1,
    .inp 1,
    .inp 5,
    .bin .sub 21 22,
    .bin .mul 0 23,
    .bin .add 20 24,
    .bin .mul 2 18,
    .bin .mul 3 19,
    .bin .sub 26 27,
    .bin .mul 1 28,
    .bin .add 25 29,
    .inp 10,
    .inp 14,
    .bin .sub 31 4,
    .bin .sub 32 4,
    .state 2,
    .inp 2,
    .inp 6,
    .bin .sub 36 37,
    .bin .mul 0 38,
    .bin .add 35 39,
    .bin .mul 2 33,
    .bin .mul 3 34,
    .bin .sub 41 42,
    .bin .mul 1 43,
    .bin .add 40 44,
    .inp 11,
    .inp 15,
    .state 3,
    .inp 3,
    .inp 7,
    .bin .sub 49 50,
    .bin .mul 0 51,
    .bin .add 48 52,
    .bin .mul 2 46,
    .bin .mul 3 47,
    .bin .sub 54 55,
    .bin .mul 1 56,
    .bin .add 53 57,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4008000000000000 (3) 1,
    .lit 0x3fd0000000000000 (1) 4],
  [17, 30, 45, 58], [⟨.ge, 7, 59⟩, ⟨.le, 7, 60⟩, ⟨.ge, 20, 59⟩, ⟨.le, 20, 60⟩, ⟨.ge, 35, 59⟩, ⟨.le, 35, 60⟩, ⟨.ge, 48, 59⟩, ⟨.le, 48, 60⟩, ⟨.ge, 8, 61⟩, ⟨.le, 8, 62⟩, ⟨.ge, 21, 61⟩, ⟨.le, 21, 62⟩, ⟨.ge, 36, 61⟩, ⟨.le, 36, 62⟩, ⟨.ge, 49, 61⟩, ⟨.le, 49, 62⟩, ⟨.ge, 9, 59⟩, ⟨.le, 9, 61⟩, ⟨.ge, 22, 59⟩, ⟨.le, 22, 61⟩, ⟨.ge, 37, 59⟩, ⟨.le, 37, 61⟩, ⟨.ge, 50, 59⟩, ⟨.le, 50, 61⟩, ⟨.ge, 5, 61⟩, ⟨.le, 5, 62⟩, ⟨.ge, 18, 61⟩, ⟨.le, 18, 62⟩, ⟨.ge, 31, 61⟩, ⟨.le, 31, 62⟩, ⟨.ge, 46, 61⟩, ⟨.le, 46, 62⟩, ⟨.ge, 6, 63⟩, ⟨.le, 6, 60⟩, ⟨.ge, 19, 63⟩, ⟨.le, 19, 60⟩, ⟨.ge, 32, 63⟩, ⟨.le, 32, 60⟩, ⟨.ge, 47, 63⟩, ⟨.le, 47, 60⟩, ⟨.ge, 0, 59⟩, ⟨.le, 0, 64⟩, ⟨.ge, 1, 59⟩, ⟨.le, 1, 64⟩, ⟨.ge, 2, 61⟩, ⟨.le, 2, 62⟩, ⟨.ge, 3, 62⟩, ⟨.le, 3, 60⟩, ⟨.ge, 4, 59⟩, ⟨.le, 4, 61⟩]⟩
def stepIds : List Nat := [20, 21, 22, 23, 24, 12, 16, 0, 4, 8, 25, 26, 27, 28, 29, 30, 31, 32, 13, 17, 1, 5, 9, 33, 34, 35, 36, 37, 38, 39, 40, 14, 18, 41, 42, 2, 6, 10, 43, 44, 45, 46, 47, 48, 49, 50, 15, 19, 3, 7, 11, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
