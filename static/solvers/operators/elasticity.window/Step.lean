import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨10, 10, [
    .bin .sub 10 12,
    .bin .sub 11 13,
    .bin .mul 20 20,
    .bin .mul 21 21,
    .bin .add 22 23,
    .una .rcp 24,
    .una .neg 21,
    .bin .mul 20 25,
    .bin .mul 25 26,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 18 29,
    .bin .mul 10 30,
    .bin .mul 14 27,
    .bin .mul 15 28,
    .bin .sub 32 33,
    .bin .add 31 34,
    .bin .mul 11 30,
    .bin .mul 15 27,
    .bin .mul 14 28,
    .bin .add 37 38,
    .bin .add 36 39,
    .bin .mul 27 27,
    .bin .mul 28 28,
    .bin .sub 41 42,
    .bin .mul 27 28,
    .bin .add 44 44,
    .una .neg 43,
    .una .neg 45,
    .bin .mul 14 46,
    .bin .mul 15 47,
    .bin .sub 48 49,
    .bin .add 30 50,
    .bin .mul 15 46,
    .bin .mul 14 47,
    .bin .add 52 53,
    .lit 0xc000000000000000 (-2) 1,
    .bin .mul 46 55,
    .bin .mul 47 55,
    .bin .mul 27 56,
    .bin .mul 28 57,
    .bin .sub 58 59,
    .bin .mul 28 56,
    .bin .mul 27 57,
    .bin .add 61 62,
    .bin .mul 14 60,
    .bin .mul 15 63,
    .bin .sub 64 65,
    .bin .mul 15 60,
    .bin .mul 14 63,
    .bin .add 67 68,
    .una .neg 13,
    .bin .mul 12 14,
    .bin .mul 15 70,
    .bin .sub 71 72,
    .bin .mul 12 15,
    .bin .mul 14 70,
    .bin .add 74 75,
    .una .neg 19,
    .bin .mul 10 77,
    .bin .mul 16 27,
    .bin .mul 17 28,
    .bin .sub 79 80,
    .bin .add 78 81,
    .bin .mul 46 73,
    .bin .mul 47 76,
    .bin .sub 83 84,
    .bin .sub 82 85,
    .bin .mul 11 77,
    .bin .mul 17 27,
    .bin .mul 16 28,
    .bin .add 88 89,
    .bin .add 87 90,
    .bin .mul 46 76,
    .bin .mul 47 73,
    .bin .add 92 93,
    .bin .sub 91 94,
    .bin .mul 16 46,
    .bin .mul 17 47,
    .bin .sub 96 97,
    .bin .add 77 98,
    .bin .mul 60 73,
    .bin .mul 63 76,
    .bin .sub 100 101,
    .bin .sub 99 102,
    .bin .mul 17 46,
    .bin .mul 16 47,
    .bin .add 104 105,
    .bin .mul 60 76,
    .bin .mul 63 73,
    .bin .add 107 108,
    .bin .sub 106 109,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0xc022000000000000 (-9) 1,
    .lit 0x3fe4000000000000 (5) 8,
    .lit 0x4000000000000000 (2) 1],
  [35, 40, 51, 54, 66, 69, 86, 95, 103, 110], [⟨.ge, 10, 111⟩, ⟨.le, 10, 112⟩, ⟨.ge, 11, 113⟩, ⟨.le, 11, 114⟩, ⟨.ge, 12, 115⟩, ⟨.le, 12, 116⟩, ⟨.ge, 13, 55⟩, ⟨.le, 13, 117⟩, ⟨.ge, 14, 55⟩, ⟨.le, 14, 117⟩, ⟨.ge, 15, 55⟩, ⟨.le, 15, 117⟩, ⟨.ge, 16, 55⟩, ⟨.le, 16, 117⟩, ⟨.ge, 17, 55⟩, ⟨.le, 17, 117⟩, ⟨.ge, 18, 55⟩, ⟨.le, 18, 117⟩, ⟨.ge, 19, 55⟩, ⟨.le, 19, 117⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 107, 372, 52, [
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
    .madw 7 1 80 5,
    .ldF 362 7 0,
    .ldF 363 7 8,
    .ldF 364 7 16,
    .ldF 365 7 24,
    .ldF 366 7 32,
    .ldF 367 7 40,
    .ldF 368 7 48,
    .ldF 369 7 56,
    .ldF 370 7 64,
    .ldF 371 7 72,
    .cvta 19 2,
    .madw 21 1 80 19,
    .ldF 41 21 0,
    .ldF 42 21 8,
    .ldF 43 21 16,
    .ldF 44 21 24,
    .ldF 45 21 32,
    .ldF 46 21 40,
    .ldF 47 21 48,
    .ldF 48 21 56,
    .ldF 49 21 64,
    .ldF 50 21 72,
    .bin .sub 51 41 43,
    .bin .sub 54 42 44,
    .bin .mul 57 51 51,
    .bin .mul 60 54 54,
    .bin .add 63 57 60,
    .una .rcp 66 63,
    .una .neg 68 54,
    .bin .mul 70 51 66,
    .bin .mul 73 66 68,
    .immF 78 4602678819172646912,
    .bin .mul 76 49 78,
    .bin .mul 79 41 76,
    .bin .mul 82 45 70,
    .bin .mul 85 46 73,
    .bin .sub 88 82 85,
    .bin .add 91 79 88,
    .bin .mul 94 42 76,
    .bin .mul 97 46 70,
    .bin .mul 100 45 73,
    .bin .add 103 97 100,
    .bin .add 106 94 103,
    .bin .mul 109 70 70,
    .bin .mul 112 73 73,
    .bin .sub 115 109 112,
    .bin .mul 118 70 73,
    .bin .add 121 118 118,
    .una .neg 124 115,
    .una .neg 126 121,
    .bin .mul 128 45 124,
    .bin .mul 131 46 126,
    .bin .sub 134 128 131,
    .bin .add 137 76 134,
    .bin .mul 140 46 124,
    .bin .mul 143 45 126,
    .bin .add 146 140 143,
    .immF 349 13835058055282163712,
    .bin .mul 149 124 349,
    .bin .mul 152 126 349,
    .bin .mul 155 70 149,
    .bin .mul 158 73 152,
    .bin .sub 161 155 158,
    .bin .mul 164 73 149,
    .bin .mul 167 70 152,
    .bin .add 170 164 167,
    .bin .mul 173 45 161,
    .bin .mul 176 46 170,
    .bin .sub 179 173 176,
    .bin .mul 182 46 161,
    .bin .mul 185 45 170,
    .bin .add 188 182 185,
    .una .neg 191 44,
    .bin .mul 193 43 45,
    .bin .mul 196 46 191,
    .bin .sub 199 193 196,
    .bin .mul 202 43 46,
    .bin .mul 205 45 191,
    .bin .add 208 202 205,
    .una .neg 211 50,
    .bin .mul 213 41 211,
    .bin .mul 216 47 70,
    .bin .mul 219 48 73,
    .bin .sub 222 216 219,
    .bin .add 225 213 222,
    .bin .mul 228 124 199,
    .bin .mul 231 126 208,
    .bin .sub 234 228 231,
    .bin .sub 237 225 234,
    .bin .mul 240 42 211,
    .bin .mul 243 48 70,
    .bin .mul 246 47 73,
    .bin .add 249 243 246,
    .bin .add 252 240 249,
    .bin .mul 255 124 208,
    .bin .mul 258 126 199,
    .bin .add 261 255 258,
    .bin .sub 264 252 261,
    .bin .mul 267 47 124,
    .bin .mul 270 48 126,
    .bin .sub 273 267 270,
    .bin .add 276 211 273,
    .bin .mul 279 161 199,
    .bin .mul 282 170 208,
    .bin .sub 285 279 282,
    .bin .sub 288 276 285,
    .bin .mul 291 48 124,
    .bin .mul 294 47 126,
    .bin .add 297 291 294,
    .bin .mul 300 161 208,
    .bin .mul 303 170 199,
    .bin .add 306 300 303,
    .bin .sub 309 297 306,
    .immF 313 4604930618986332160,
    .bit .ge 15 41 313,
    .imm32 106 1,
    .and32 16 106 15,
    .immF 315 4620693217682128896,
    .bit .le 19 41 315,
    .and32 20 16 19,
    .immF 317 13830554455654793216,
    .bit .ge 23 42 317,
    .and32 24 20 23,
    .immF 319 4607182418800017408,
    .bit .le 27 42 319,
    .and32 28 24 27,
    .immF 321 13844628204490326016,
    .bit .ge 31 43 321,
    .and32 32 28 31,
    .immF 323 4603804719079489536,
    .bit .le 35 43 323,
    .and32 36 32 35,
    .bit .ge 39 44 349,
    .and32 40 36 39,
    .immF 351 4611686018427387904,
    .bit .le 43 44 351,
    .and32 44 40 43,
    .bit .ge 47 45 349,
    .and32 48 44 47,
    .bit .le 51 45 351,
    .and32 52 48 51,
    .bit .ge 55 46 349,
    .and32 56 52 55,
    .bit .le 59 46 351,
    .and32 60 56 59,
    .bit .ge 63 47 349,
    .and32 64 60 63,
    .bit .le 67 47 351,
    .and32 68 64 67,
    .bit .ge 71 48 349,
    .and32 72 68 71,
    .bit .le 75 48 351,
    .and32 76 72 75,
    .bit .ge 79 49 349,
    .and32 80 76 79,
    .bit .le 83 49 351,
    .and32 84 80 83,
    .bit .ge 87 50 349,
    .and32 88 84 87,
    .bit .le 91 50 351,
    .and32 92 88 91,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 106 1,
    .imm32 104 0], .next⟩,
  ⟨some 3, true, [
    .and32 106 106 92,
    .add32 104 104 1,
    .setpR .lt 3 104 8,
    .movF 362 91,
    .movF 363 106,
    .movF 364 137,
    .movF 365 146,
    .movF 366 179,
    .movF 367 188,
    .movF 368 237,
    .movF 369 264,
    .movF 370 288,
    .movF 371 309], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 33 3,
    .madw 35 1 80 33,
    .cvta 37 4,
    .madw 39 1 4 37,
    .stF 35 0 362,
    .stF 35 8 363,
    .stF 35 16 364,
    .stF 35 24 365,
    .stF 35 32 366,
    .stF 35 40 367,
    .stF 35 48 368,
    .stF 35 56 369,
    .stF 35 64 370,
    .stF 35 72 371,
    .st32 39 0 106], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 0, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 0, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 6, 0, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(91, (.val 35)), (106, (.val 40)), (137, (.val 51)), (146, (.val 54)), (179, (.val 66)), (188, (.val 69)), (237, (.val 86)), (264, (.val 95)), (288, (.val 103)), (309, (.val 110))], [(106, (.flg true 0)), (92, (.flg false 1048575)), (104, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(362, (.val 0)), (363, (.val 1)), (364, (.val 2)), (365, (.val 3)), (366, (.val 4)), (367, (.val 5)), (368, (.val 6)), (369, (.val 7)), (370, (.val 8)), (371, (.val 9))], [(1, .env), (106, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 u3 u4 u5 u8 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x111 x116 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex20 : x20 = (u0 - u2))
    (ex21 : x21 = (u1 - u3))
    (ex22 : x22 = (x20 * x20))
    (ex23 : x23 = (x21 * x21))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (-x21))
    (ex27 : x27 = (x20 * x25))
    (ex28 : x28 = (x25 * x26))
    (ex29 : x29 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex30 : x30 = (u8 * x29))
    (ex31 : x31 = (u0 * x30))
    (ex32 : x32 = (u4 * x27))
    (ex33 : x33 = (u5 * x28))
    (ex34 : x34 = (x32 - x33))
    (ex35 : x35 = (x31 + x34))
    (ex36 : x36 = (u1 * x30))
    (ex37 : x37 = (u5 * x27))
    (ex38 : x38 = (u4 * x28))
    (ex39 : x39 = (x37 + x38))
    (ex40 : x40 = (x36 + x39))
    (ex111 : x111 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex116 : x116 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x111 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x116 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u2))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey3 : y3 = (u0 * u8))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = (x35 - y4))
    (ey6 : y6 = (u1 * u8))
    (ey7 : y7 = (y2 * y6))
    (ey8 : y8 = (x40 - y7))
    (ey9 : y9 = (y0 * y5))
    (ey10 : y10 = (y1 * y8))
    (ey11 : y11 = (y9 - y10))
    : y11 = u4 := by
  have h0 : (0:ℝ) ≤ -3/4 + u0 := by linear_combination g0 - ex111
  have h5 : (0:ℝ) ≤ 5/8 - u2 := by linear_combination g5 + ex116
  have h14 : x22 = -2*u0*u2 + u0^(2:ℕ) + u2^(2:ℕ) := by linear_combination ex22 + (x20)*ex20 + (u0 - u2)*ex20
  have h15 : x23 = -2*u1*u3 + u1^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x21)*ex21 + (u1 - u3)*ex21
  have h16 : x24 = -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex24 + h14 + h15
  have h17 : x26 = -u1 + u3 := by linear_combination ex26 - ex21
  have h18 : x27 = u0*x25 - u2*x25 := by linear_combination ex27 + (x25)*ex20
  have h19 : x28 = -u1*x25 + u3*x25 := by linear_combination ex28 + (x25)*h17
  have h20 : x32 = u0*u4*x25 - u2*u4*x25 := by linear_combination ex32 + (u4)*h18
  have h21 : x33 = -u1*u5*x25 + u3*u5*x25 := by linear_combination ex33 + (u5)*h19
  have h22 : x34 = u0*u4*x25 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ex34 + h20 - h21
  have h23 : x30 = 1/2*u8 := by linear_combination ex30 + (u8)*ex29
  have h24 : x31 = 1/2*u0*u8 := by linear_combination ex31 + (u0)*h23
  have h25 : x35 = u0*u4*x25 + 1/2*u0*u8 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ex35 + h24 + h22
  have h26 : x37 = u0*u5*x25 - u2*u5*x25 := by linear_combination ex37 + (u5)*h18
  have h27 : x38 = -u1*u4*x25 + u3*u4*x25 := by linear_combination ex38 + (u4)*h19
  have h28 : x39 = u0*u5*x25 - u1*u4*x25 - u2*u5*x25 + u3*u4*x25 := by linear_combination ex39 + h26 + h27
  have h29 : x36 = 1/2*u1*u8 := by linear_combination ex36 + (u1)*h23
  have h30 : x40 = u0*u5*x25 - u1*u4*x25 + 1/2*u1*u8 - u2*u5*x25 + u3*u4*x25 := by linear_combination ex40 + h29 + h28
  have h31 : y4 = 1/2*u0*u8 := by linear_combination ey4 + (y3)*ey2 + (1/2)*ey3
  have h32 : y5 = u0*u4*x25 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ey5 + h25 - h31
  have h33 : y9 = u0*u1*u5*x25 - 2*u0*u2*u4*x25 - u0*u3*u5*x25 + u0^(2:ℕ)*u4*x25 - u1*u2*u5*x25 + u2*u3*u5*x25 + u2^(2:ℕ)*u4*x25 := by linear_combination ey9 + (y5)*ey0 + (u0 - u2)*h32
  have h34 : y7 = 1/2*u1*u8 := by linear_combination ey7 + (y6)*ey2 + (1/2)*ey6
  have h35 : y8 = u0*u5*x25 - u1*u4*x25 - u2*u5*x25 + u3*u4*x25 := by linear_combination ey8 + h30 - h34
  have h36 : y10 = u0*u1*u5*x25 - u0*u3*u5*x25 - u1*u2*u5*x25 + 2*u1*u3*u4*x25 - u1^(2:ℕ)*u4*x25 + u2*u3*u5*x25 - u3^(2:ℕ)*u4*x25 := by linear_combination ey10 + (y8)*ey1 + (u1 - u3)*h35
  have h37 : y11 = -2*u0*u2*u4*x25 + u0^(2:ℕ)*u4*x25 - 2*u1*u3*u4*x25 + u1^(2:ℕ)*u4*x25 + u2^(2:ℕ)*u4*x25 + u3^(2:ℕ)*u4*x25 := by linear_combination ey11 + h33 - h36
  have h38 : (0:ℝ) < u0 := by linear_combination h0
  have h39 : (0:ℝ) < u0 - u2 := by linear_combination 5/6*h0 + h5 + 1/6*h38
  have h40 : (0:ℝ) < x20 := by linear_combination h39 - ex20
  have h41 : (0:ℝ) < x22 := by linear_combination (mul_pos h40 h40) - ex22
  have h42 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x21) - ex23
  have h45 : (0:ℝ) < x24 := by linear_combination h41 + h42 - ex24
  have h46 : (0:ℝ) < -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination h45 + h16
  have h47 : (-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h45.ne') + (-x25)*h16
  have h48 : 1 + 2*u0*u2*x25 - u0^(2:ℕ)*x25 + 2*u1*u3*x25 - u1^(2:ℕ)*x25 - u2^(2:ℕ)*x25 - u3^(2:ℕ)*x25 = 0 := zero_of_mul (pow_pos h46 1).ne' (by linear_combination ((2*u0*u2 - u0^(2:ℕ) + 2*u1*u3 - u1^(2:ℕ) - u2^(2:ℕ) - u3^(2:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h47)
  have h49 : -2*u0*u2*u4*x25 + u0^(2:ℕ)*u4*x25 - 2*u1*u3*u4*x25 + u1^(2:ℕ)*u4*x25 + u2^(2:ℕ)*u4*x25 + u3^(2:ℕ)*u4*x25 - u4 = 0 := by linear_combination (-u4)*h48
  have h50 : y11 = u4 := by linear_combination h37 + h49
  exact h50

/-- phi residue real -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((((u 0) - (u 2)) * ((n 0) - ((1/2:ℝ) * ((u 0) * (u 8))))) - (((u 1) - (u 3)) * ((n 1) - ((1/2:ℝ) * ((u 1) * (u 8)))))) = (u 4)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 10 rfl rfl), ← (Graph.input wf s u 2 12 rfl rfl), ← (Graph.input wf s u 8 18 rfl rfl), ← (Graph.input wf s u 1 11 rfl rfl), ← (Graph.input wf s u 3 13 rfl rfl), ← (Graph.input wf s u 4 14 rfl rfl)]
  exact core0 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 111) (g.valR s u 116) _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 20 (.bin .sub 10 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .sub 11 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 4 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 5 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 6 26 (.una .neg 21) rfl rfl) (Graph.row wf s u 7 27 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 8 28 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 30 (.bin .mul 18 29) rfl rfl) (Graph.row wf s u 11 31 (.bin .mul 10 30) rfl rfl) (Graph.row wf s u 12 32 (.bin .mul 14 27) rfl rfl) (Graph.row wf s u 13 33 (.bin .mul 15 28) rfl rfl) (Graph.row wf s u 14 34 (.bin .sub 32 33) rfl rfl) (Graph.row wf s u 15 35 (.bin .add 31 34) rfl rfl) (Graph.row wf s u 16 36 (.bin .mul 11 30) rfl rfl) (Graph.row wf s u 17 37 (.bin .mul 15 27) rfl rfl) (Graph.row wf s u 18 38 (.bin .mul 14 28) rfl rfl) (Graph.row wf s u 19 39 (.bin .add 37 38) rfl rfl) (Graph.row wf s u 20 40 (.bin .add 36 39) rfl rfl) (Graph.row wf s u 91 111 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 96 116 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (h.get 0 ⟨.ge, 10, 111⟩ rfl) (h.get 5 ⟨.le, 12, 116⟩ rfl) rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (u0 u1 u2 u3 u4 u5 u8 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x111 x116 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex20 : x20 = (u0 - u2))
    (ex21 : x21 = (u1 - u3))
    (ex22 : x22 = (x20 * x20))
    (ex23 : x23 = (x21 * x21))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (-x21))
    (ex27 : x27 = (x20 * x25))
    (ex28 : x28 = (x25 * x26))
    (ex29 : x29 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex30 : x30 = (u8 * x29))
    (ex31 : x31 = (u0 * x30))
    (ex32 : x32 = (u4 * x27))
    (ex33 : x33 = (u5 * x28))
    (ex34 : x34 = (x32 - x33))
    (ex35 : x35 = (x31 + x34))
    (ex36 : x36 = (u1 * x30))
    (ex37 : x37 = (u5 * x27))
    (ex38 : x38 = (u4 * x28))
    (ex39 : x39 = (x37 + x38))
    (ex40 : x40 = (x36 + x39))
    (ex111 : x111 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex116 : x116 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x111 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x116 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u2))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey3 : y3 = (u0 * u8))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = (x35 - y4))
    (ey6 : y6 = (u1 * u8))
    (ey7 : y7 = (y2 * y6))
    (ey8 : y8 = (x40 - y7))
    (ey9 : y9 = (y0 * y8))
    (ey10 : y10 = (y1 * y5))
    (ey11 : y11 = (y9 + y10))
    : y11 = u5 := by
  have h0 : (0:ℝ) ≤ -3/4 + u0 := by linear_combination g0 - ex111
  have h5 : (0:ℝ) ≤ 5/8 - u2 := by linear_combination g5 + ex116
  have h14 : x22 = -2*u0*u2 + u0^(2:ℕ) + u2^(2:ℕ) := by linear_combination ex22 + (x20)*ex20 + (u0 - u2)*ex20
  have h15 : x23 = -2*u1*u3 + u1^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x21)*ex21 + (u1 - u3)*ex21
  have h16 : x24 = -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex24 + h14 + h15
  have h17 : x26 = -u1 + u3 := by linear_combination ex26 - ex21
  have h18 : x27 = u0*x25 - u2*x25 := by linear_combination ex27 + (x25)*ex20
  have h19 : x28 = -u1*x25 + u3*x25 := by linear_combination ex28 + (x25)*h17
  have h20 : x32 = u0*u4*x25 - u2*u4*x25 := by linear_combination ex32 + (u4)*h18
  have h21 : x33 = -u1*u5*x25 + u3*u5*x25 := by linear_combination ex33 + (u5)*h19
  have h22 : x34 = u0*u4*x25 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ex34 + h20 - h21
  have h23 : x30 = 1/2*u8 := by linear_combination ex30 + (u8)*ex29
  have h24 : x31 = 1/2*u0*u8 := by linear_combination ex31 + (u0)*h23
  have h25 : x35 = u0*u4*x25 + 1/2*u0*u8 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ex35 + h24 + h22
  have h26 : x37 = u0*u5*x25 - u2*u5*x25 := by linear_combination ex37 + (u5)*h18
  have h27 : x38 = -u1*u4*x25 + u3*u4*x25 := by linear_combination ex38 + (u4)*h19
  have h28 : x39 = u0*u5*x25 - u1*u4*x25 - u2*u5*x25 + u3*u4*x25 := by linear_combination ex39 + h26 + h27
  have h29 : x36 = 1/2*u1*u8 := by linear_combination ex36 + (u1)*h23
  have h30 : x40 = u0*u5*x25 - u1*u4*x25 + 1/2*u1*u8 - u2*u5*x25 + u3*u4*x25 := by linear_combination ex40 + h29 + h28
  have h31 : y7 = 1/2*u1*u8 := by linear_combination ey7 + (y6)*ey2 + (1/2)*ey6
  have h32 : y8 = u0*u5*x25 - u1*u4*x25 - u2*u5*x25 + u3*u4*x25 := by linear_combination ey8 + h30 - h31
  have h33 : y9 = -u0*u1*u4*x25 - 2*u0*u2*u5*x25 + u0*u3*u4*x25 + u0^(2:ℕ)*u5*x25 + u1*u2*u4*x25 - u2*u3*u4*x25 + u2^(2:ℕ)*u5*x25 := by linear_combination ey9 + (y8)*ey0 + (u0 - u2)*h32
  have h34 : y4 = 1/2*u0*u8 := by linear_combination ey4 + (y3)*ey2 + (1/2)*ey3
  have h35 : y5 = u0*u4*x25 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ey5 + h25 - h34
  have h36 : y10 = u0*u1*u4*x25 - u0*u3*u4*x25 - u1*u2*u4*x25 - 2*u1*u3*u5*x25 + u1^(2:ℕ)*u5*x25 + u2*u3*u4*x25 + u3^(2:ℕ)*u5*x25 := by linear_combination ey10 + (y5)*ey1 + (u1 - u3)*h35
  have h37 : y11 = -2*u0*u2*u5*x25 + u0^(2:ℕ)*u5*x25 - 2*u1*u3*u5*x25 + u1^(2:ℕ)*u5*x25 + u2^(2:ℕ)*u5*x25 + u3^(2:ℕ)*u5*x25 := by linear_combination ey11 + h33 + h36
  have h38 : (0:ℝ) < u0 := by linear_combination h0
  have h39 : (0:ℝ) < u0 - u2 := by linear_combination 5/6*h0 + h5 + 1/6*h38
  have h40 : (0:ℝ) < x20 := by linear_combination h39 - ex20
  have h41 : (0:ℝ) < x22 := by linear_combination (mul_pos h40 h40) - ex22
  have h42 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x21) - ex23
  have h45 : (0:ℝ) < x24 := by linear_combination h41 + h42 - ex24
  have h46 : (0:ℝ) < -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination h45 + h16
  have h47 : (-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h45.ne') + (-x25)*h16
  have h48 : 1 + 2*u0*u2*x25 - u0^(2:ℕ)*x25 + 2*u1*u3*x25 - u1^(2:ℕ)*x25 - u2^(2:ℕ)*x25 - u3^(2:ℕ)*x25 = 0 := zero_of_mul (pow_pos h46 1).ne' (by linear_combination ((2*u0*u2 - u0^(2:ℕ) + 2*u1*u3 - u1^(2:ℕ) - u2^(2:ℕ) - u3^(2:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h47)
  have h49 : -2*u0*u2*u5*x25 + u0^(2:ℕ)*u5*x25 - 2*u1*u3*u5*x25 + u1^(2:ℕ)*u5*x25 + u2^(2:ℕ)*u5*x25 + u3^(2:ℕ)*u5*x25 - u5 = 0 := by linear_combination (-u5)*h48
  have h50 : y11 = u5 := by linear_combination h37 + h49
  exact h50

/-- phi residue imaginary -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((((u 0) - (u 2)) * ((n 1) - ((1/2:ℝ) * ((u 1) * (u 8))))) + (((u 1) - (u 3)) * ((n 0) - ((1/2:ℝ) * ((u 0) * (u 8)))))) = (u 5)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 10 rfl rfl), ← (Graph.input wf s u 2 12 rfl rfl), ← (Graph.input wf s u 1 11 rfl rfl), ← (Graph.input wf s u 8 18 rfl rfl), ← (Graph.input wf s u 3 13 rfl rfl), ← (Graph.input wf s u 5 15 rfl rfl)]
  exact core1 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 111) (g.valR s u 116) _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 20 (.bin .sub 10 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .sub 11 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 4 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 5 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 6 26 (.una .neg 21) rfl rfl) (Graph.row wf s u 7 27 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 8 28 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 30 (.bin .mul 18 29) rfl rfl) (Graph.row wf s u 11 31 (.bin .mul 10 30) rfl rfl) (Graph.row wf s u 12 32 (.bin .mul 14 27) rfl rfl) (Graph.row wf s u 13 33 (.bin .mul 15 28) rfl rfl) (Graph.row wf s u 14 34 (.bin .sub 32 33) rfl rfl) (Graph.row wf s u 15 35 (.bin .add 31 34) rfl rfl) (Graph.row wf s u 16 36 (.bin .mul 11 30) rfl rfl) (Graph.row wf s u 17 37 (.bin .mul 15 27) rfl rfl) (Graph.row wf s u 18 38 (.bin .mul 14 28) rfl rfl) (Graph.row wf s u 19 39 (.bin .add 37 38) rfl rfl) (Graph.row wf s u 20 40 (.bin .add 36 39) rfl rfl) (Graph.row wf s u 91 111 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 96 116 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (h.get 0 ⟨.ge, 10, 111⟩ rfl) (h.get 5 ⟨.le, 12, 116⟩ rfl) rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (u0 u1 u2 u3 u4 u5 u8 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x111 x116 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex20 : x20 = (u0 - u2))
    (ex21 : x21 = (u1 - u3))
    (ex22 : x22 = (x20 * x20))
    (ex23 : x23 = (x21 * x21))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (-x21))
    (ex27 : x27 = (x20 * x25))
    (ex28 : x28 = (x25 * x26))
    (ex29 : x29 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex30 : x30 = (u8 * x29))
    (ex31 : x31 = (u0 * x30))
    (ex32 : x32 = (u4 * x27))
    (ex33 : x33 = (u5 * x28))
    (ex34 : x34 = (x32 - x33))
    (ex35 : x35 = (x31 + x34))
    (ex41 : x41 = (x27 * x27))
    (ex42 : x42 = (x28 * x28))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x27 * x28))
    (ex45 : x45 = (x44 + x44))
    (ex46 : x46 = (-x43))
    (ex47 : x47 = (-x45))
    (ex48 : x48 = (u4 * x46))
    (ex49 : x49 = (u5 * x47))
    (ex50 : x50 = (x48 - x49))
    (ex51 : x51 = (x30 + x50))
    (ex52 : x52 = (u5 * x46))
    (ex53 : x53 = (u4 * x47))
    (ex54 : x54 = (x52 + x53))
    (ex111 : x111 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex116 : x116 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x111 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x116 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u2))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey3 : y3 = (u8 * y2))
    (ey4 : y4 = (x51 - y3))
    (ey5 : y5 = (y0 * y4))
    (ey6 : y6 = (x54 * y1))
    (ey7 : y7 = (y5 - y6))
    (ey8 : y8 = (u0 * u8))
    (ey9 : y9 = (y2 * y8))
    (ey10 : y10 = (x35 - y9))
    (ey11 : y11 = (-y10))
    : y7 = y11 := by
  have h0 : (0:ℝ) ≤ -3/4 + u0 := by linear_combination g0 - ex111
  have h5 : (0:ℝ) ≤ 5/8 - u2 := by linear_combination g5 + ex116
  have h14 : x22 = -2*u0*u2 + u0^(2:ℕ) + u2^(2:ℕ) := by linear_combination ex22 + (x20)*ex20 + (u0 - u2)*ex20
  have h15 : x23 = -2*u1*u3 + u1^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x21)*ex21 + (u1 - u3)*ex21
  have h16 : x24 = -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex24 + h14 + h15
  have h17 : x26 = -u1 + u3 := by linear_combination ex26 - ex21
  have h18 : x27 = u0*x25 - u2*x25 := by linear_combination ex27 + (x25)*ex20
  have h19 : x28 = -u1*x25 + u3*x25 := by linear_combination ex28 + (x25)*h17
  have h20 : x32 = u0*u4*x25 - u2*u4*x25 := by linear_combination ex32 + (u4)*h18
  have h21 : x33 = -u1*u5*x25 + u3*u5*x25 := by linear_combination ex33 + (u5)*h19
  have h22 : x34 = u0*u4*x25 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ex34 + h20 - h21
  have h23 : x30 = 1/2*u8 := by linear_combination ex30 + (u8)*ex29
  have h24 : x31 = 1/2*u0*u8 := by linear_combination ex31 + (u0)*h23
  have h25 : x35 = u0*u4*x25 + 1/2*u0*u8 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ex35 + h24 + h22
  have h26 : x41 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex41 + (x27)*h18 + (u0*x25 - u2*x25)*h18
  have h27 : x42 = -2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex42 + (x28)*h19 + (-u1*x25 + u3*x25)*h19
  have h28 : x43 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + 2*u1*u3*x25^(2:ℕ) - u1^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) - u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex43 + h26 - h27
  have h29 : x44 = -u0*u1*x25^(2:ℕ) + u0*u3*x25^(2:ℕ) + u1*u2*x25^(2:ℕ) - u2*u3*x25^(2:ℕ) := by linear_combination ex44 + (x28)*h18 + (u0*x25 - u2*x25)*h19
  have h30 : x45 = -2*u0*u1*x25^(2:ℕ) + 2*u0*u3*x25^(2:ℕ) + 2*u1*u2*x25^(2:ℕ) - 2*u2*u3*x25^(2:ℕ) := by linear_combination ex45 + h29 + h29
  have h31 : x46 = 2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex46 - h28
  have h32 : x47 = 2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ) := by linear_combination ex47 - h30
  have h33 : x48 = 2*u0*u2*u4*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex48 + (u4)*h31
  have h34 : x49 = 2*u0*u1*u5*x25^(2:ℕ) - 2*u0*u3*u5*x25^(2:ℕ) - 2*u1*u2*u5*x25^(2:ℕ) + 2*u2*u3*u5*x25^(2:ℕ) := by linear_combination ex49 + (u5)*h32
  have h35 : x50 = -2*u0*u1*u5*x25^(2:ℕ) + 2*u0*u2*u4*x25^(2:ℕ) + 2*u0*u3*u5*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u5*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u2*u3*u5*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex50 + h33 - h34
  have h36 : x51 = -2*u0*u1*u5*x25^(2:ℕ) + 2*u0*u2*u4*x25^(2:ℕ) + 2*u0*u3*u5*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u5*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u2*u3*u5*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) + 1/2*u8 := by linear_combination ex51 + h23 + h35
  have h37 : x52 = 2*u0*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u3*u5*x25^(2:ℕ) + u1^(2:ℕ)*u5*x25^(2:ℕ) - u2^(2:ℕ)*u5*x25^(2:ℕ) + u3^(2:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex52 + (u5)*h31
  have h38 : x53 = 2*u0*u1*u4*x25^(2:ℕ) - 2*u0*u3*u4*x25^(2:ℕ) - 2*u1*u2*u4*x25^(2:ℕ) + 2*u2*u3*u4*x25^(2:ℕ) := by linear_combination ex53 + (u4)*h32
  have h39 : x54 = 2*u0*u1*u4*x25^(2:ℕ) + 2*u0*u2*u5*x25^(2:ℕ) - 2*u0*u3*u4*x25^(2:ℕ) - u0^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u2*u4*x25^(2:ℕ) - 2*u1*u3*u5*x25^(2:ℕ) + u1^(2:ℕ)*u5*x25^(2:ℕ) + 2*u2*u3*u4*x25^(2:ℕ) - u2^(2:ℕ)*u5*x25^(2:ℕ) + u3^(2:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex54 + h37 + h38
  have h40 : y3 = 1/2*u8 := by linear_combination ey3 + (u8)*ey2
  have h41 : y4 = -2*u0*u1*u5*x25^(2:ℕ) + 2*u0*u2*u4*x25^(2:ℕ) + 2*u0*u3*u5*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u5*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u2*u3*u5*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey4 + h36 - h40
  have h42 : y5 = 4*u0*u1*u2*u5*x25^(2:ℕ) - 2*u0*u1*u3*u4*x25^(2:ℕ) + u0*u1^(2:ℕ)*u4*x25^(2:ℕ) - 4*u0*u2*u3*u5*x25^(2:ℕ) - 3*u0*u2^(2:ℕ)*u4*x25^(2:ℕ) + u0*u3^(2:ℕ)*u4*x25^(2:ℕ) - 2*u0^(2:ℕ)*u1*u5*x25^(2:ℕ) + 3*u0^(2:ℕ)*u2*u4*x25^(2:ℕ) + 2*u0^(2:ℕ)*u3*u5*x25^(2:ℕ) - u0^(3:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u3*u4*x25^(2:ℕ) - 2*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) - u1^(2:ℕ)*u2*u4*x25^(2:ℕ) - u2*u3^(2:ℕ)*u4*x25^(2:ℕ) + 2*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) + u2^(3:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey5 + (y4)*ey0 + (u0 - u2)*h41
  have h43 : y6 = 2*u0*u1*u2*u5*x25^(2:ℕ) - 4*u0*u1*u3*u4*x25^(2:ℕ) + 2*u0*u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u0*u2*u3*u5*x25^(2:ℕ) + 2*u0*u3^(2:ℕ)*u4*x25^(2:ℕ) - u0^(2:ℕ)*u1*u5*x25^(2:ℕ) + u0^(2:ℕ)*u3*u5*x25^(2:ℕ) + 4*u1*u2*u3*u4*x25^(2:ℕ) - u1*u2^(2:ℕ)*u5*x25^(2:ℕ) + 3*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1^(2:ℕ)*u2*u4*x25^(2:ℕ) - 3*u1^(2:ℕ)*u3*u5*x25^(2:ℕ) + u1^(3:ℕ)*u5*x25^(2:ℕ) - 2*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) + u2^(2:ℕ)*u3*u5*x25^(2:ℕ) - u3^(3:ℕ)*u5*x25^(2:ℕ) := by linear_combination ey6 + (y1)*h39 + (2*u0*u1*u4*x25^(2:ℕ) + 2*u0*u2*u5*x25^(2:ℕ) - 2*u0*u3*u4*x25^(2:ℕ) - u0^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u2*u4*x25^(2:ℕ) - 2*u1*u3*u5*x25^(2:ℕ) + u1^(2:ℕ)*u5*x25^(2:ℕ) + 2*u2*u3*u4*x25^(2:ℕ) - u2^(2:ℕ)*u5*x25^(2:ℕ) + u3^(2:ℕ)*u5*x25^(2:ℕ))*ey1
  have h44 : y7 = 2*u0*u1*u2*u5*x25^(2:ℕ) + 2*u0*u1*u3*u4*x25^(2:ℕ) - u0*u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u0*u2*u3*u5*x25^(2:ℕ) - 3*u0*u2^(2:ℕ)*u4*x25^(2:ℕ) - u0*u3^(2:ℕ)*u4*x25^(2:ℕ) - u0^(2:ℕ)*u1*u5*x25^(2:ℕ) + 3*u0^(2:ℕ)*u2*u4*x25^(2:ℕ) + u0^(2:ℕ)*u3*u5*x25^(2:ℕ) - u0^(3:ℕ)*u4*x25^(2:ℕ) - 2*u1*u2*u3*u4*x25^(2:ℕ) - u1*u2^(2:ℕ)*u5*x25^(2:ℕ) - 3*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1^(2:ℕ)*u2*u4*x25^(2:ℕ) + 3*u1^(2:ℕ)*u3*u5*x25^(2:ℕ) - u1^(3:ℕ)*u5*x25^(2:ℕ) + u2*u3^(2:ℕ)*u4*x25^(2:ℕ) + u2^(2:ℕ)*u3*u5*x25^(2:ℕ) + u2^(3:ℕ)*u4*x25^(2:ℕ) + u3^(3:ℕ)*u5*x25^(2:ℕ) := by linear_combination ey7 + h42 - h43
  have h45 : y9 = 1/2*u0*u8 := by linear_combination ey9 + (y8)*ey2 + (1/2)*ey8
  have h46 : y10 = u0*u4*x25 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ey10 + h25 - h45
  have h47 : y11 = -u0*u4*x25 - u1*u5*x25 + u2*u4*x25 + u3*u5*x25 := by linear_combination ey11 - h46
  have h48 : (0:ℝ) < u0 := by linear_combination h0
  have h49 : (0:ℝ) < u0 - u2 := by linear_combination 5/6*h0 + h5 + 1/6*h48
  have h50 : (0:ℝ) < x20 := by linear_combination h49 - ex20
  have h51 : (0:ℝ) < x22 := by linear_combination (mul_pos h50 h50) - ex22
  have h52 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x21) - ex23
  have h55 : (0:ℝ) < x24 := by linear_combination h51 + h52 - ex24
  have h56 : (0:ℝ) < -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination h55 + h16
  have h57 : (-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h55.ne') + (-x25)*h16
  have h58 : u0*u1*u3*x25^(2:ℕ) - 1/2*u0*u1^(2:ℕ)*x25^(2:ℕ) - 3/2*u0*u2^(2:ℕ)*x25^(2:ℕ) - 1/2*u0*u3^(2:ℕ)*x25^(2:ℕ) + 1/2*u0*x25 + 3/2*u0^(2:ℕ)*u2*x25^(2:ℕ) - 1/2*u0^(3:ℕ)*x25^(2:ℕ) - u1*u2*u3*x25^(2:ℕ) + 1/2*u1^(2:ℕ)*u2*x25^(2:ℕ) + 1/2*u2*u3^(2:ℕ)*x25^(2:ℕ) - 1/2*u2*x25 + 1/2*u2^(3:ℕ)*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h56 2).ne' (by linear_combination ((u0*u1*u3 - 1/2*u0*u1^(2:ℕ) - 3/2*u0*u2^(2:ℕ) - 1/2*u0*u3^(2:ℕ) + 3/2*u0^(2:ℕ)*u2 - 1/2*u0^(3:ℕ) - u1*u2*u3 + 1/2*u1^(2:ℕ)*u2 + 1/2*u2*u3^(2:ℕ) + 1/2*u2^(3:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)) + (1/2*u0 - 1/2*u2)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h57)
  have h59 : u0*u1*u2*x25^(2:ℕ) - u0*u2*u3*x25^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*x25^(2:ℕ) + 1/2*u0^(2:ℕ)*u3*x25^(2:ℕ) - 1/2*u1*u2^(2:ℕ)*x25^(2:ℕ) - 3/2*u1*u3^(2:ℕ)*x25^(2:ℕ) + 1/2*u1*x25 + 3/2*u1^(2:ℕ)*u3*x25^(2:ℕ) - 1/2*u1^(3:ℕ)*x25^(2:ℕ) + 1/2*u2^(2:ℕ)*u3*x25^(2:ℕ) - 1/2*u3*x25 + 1/2*u3^(3:ℕ)*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h56 2).ne' (by linear_combination ((u0*u1*u2 - u0*u2*u3 - 1/2*u0^(2:ℕ)*u1 + 1/2*u0^(2:ℕ)*u3 - 1/2*u1*u2^(2:ℕ) - 3/2*u1*u3^(2:ℕ) + 3/2*u1^(2:ℕ)*u3 - 1/2*u1^(3:ℕ) + 1/2*u2^(2:ℕ)*u3 + 1/2*u3^(3:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)) + (1/2*u1 - 1/2*u3)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h57)
  have h60 : 2*u0*u1*u2*u5*x25^(2:ℕ) + 2*u0*u1*u3*u4*x25^(2:ℕ) - u0*u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u0*u2*u3*u5*x25^(2:ℕ) - 3*u0*u2^(2:ℕ)*u4*x25^(2:ℕ) - u0*u3^(2:ℕ)*u4*x25^(2:ℕ) + u0*u4*x25 - u0^(2:ℕ)*u1*u5*x25^(2:ℕ) + 3*u0^(2:ℕ)*u2*u4*x25^(2:ℕ) + u0^(2:ℕ)*u3*u5*x25^(2:ℕ) - u0^(3:ℕ)*u4*x25^(2:ℕ) - 2*u1*u2*u3*u4*x25^(2:ℕ) - u1*u2^(2:ℕ)*u5*x25^(2:ℕ) - 3*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1*u5*x25 + u1^(2:ℕ)*u2*u4*x25^(2:ℕ) + 3*u1^(2:ℕ)*u3*u5*x25^(2:ℕ) - u1^(3:ℕ)*u5*x25^(2:ℕ) + u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - u2*u4*x25 + u2^(2:ℕ)*u3*u5*x25^(2:ℕ) + u2^(3:ℕ)*u4*x25^(2:ℕ) - u3*u5*x25 + u3^(3:ℕ)*u5*x25^(2:ℕ) = 0 := by linear_combination (2*u4)*h58 + (2*u5)*h59
  have h61 : y7 = y11 := by linear_combination h44 - h47 + h60
  exact h61

/-- phi first derivative real -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((((u 0) - (u 2)) * ((n 2) - ((u 8) * (1/2:ℝ)))) - ((n 3) * ((u 1) - (u 3)))) = (-((n 0) - ((1/2:ℝ) * ((u 0) * (u 8)))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 10 rfl rfl), ← (Graph.input wf s u 2 12 rfl rfl), ← (Graph.input wf s u 8 18 rfl rfl), ← (Graph.input wf s u 1 11 rfl rfl), ← (Graph.input wf s u 3 13 rfl rfl)]
  exact core2 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 111) (g.valR s u 116) _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 20 (.bin .sub 10 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .sub 11 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 4 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 5 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 6 26 (.una .neg 21) rfl rfl) (Graph.row wf s u 7 27 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 8 28 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 30 (.bin .mul 18 29) rfl rfl) (Graph.row wf s u 11 31 (.bin .mul 10 30) rfl rfl) (Graph.row wf s u 12 32 (.bin .mul 14 27) rfl rfl) (Graph.row wf s u 13 33 (.bin .mul 15 28) rfl rfl) (Graph.row wf s u 14 34 (.bin .sub 32 33) rfl rfl) (Graph.row wf s u 15 35 (.bin .add 31 34) rfl rfl) (Graph.row wf s u 21 41 (.bin .mul 27 27) rfl rfl) (Graph.row wf s u 22 42 (.bin .mul 28 28) rfl rfl) (Graph.row wf s u 23 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 24 44 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 25 45 (.bin .add 44 44) rfl rfl) (Graph.row wf s u 26 46 (.una .neg 43) rfl rfl) (Graph.row wf s u 27 47 (.una .neg 45) rfl rfl) (Graph.row wf s u 28 48 (.bin .mul 14 46) rfl rfl) (Graph.row wf s u 29 49 (.bin .mul 15 47) rfl rfl) (Graph.row wf s u 30 50 (.bin .sub 48 49) rfl rfl) (Graph.row wf s u 31 51 (.bin .add 30 50) rfl rfl) (Graph.row wf s u 32 52 (.bin .mul 15 46) rfl rfl) (Graph.row wf s u 33 53 (.bin .mul 14 47) rfl rfl) (Graph.row wf s u 34 54 (.bin .add 52 53) rfl rfl) (Graph.row wf s u 91 111 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 96 116 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (h.get 0 ⟨.ge, 10, 111⟩ rfl) (h.get 5 ⟨.le, 12, 116⟩ rfl) rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (u0 u1 u2 u3 u4 u5 u8 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x111 x116 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex20 : x20 = (u0 - u2))
    (ex21 : x21 = (u1 - u3))
    (ex22 : x22 = (x20 * x20))
    (ex23 : x23 = (x21 * x21))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (-x21))
    (ex27 : x27 = (x20 * x25))
    (ex28 : x28 = (x25 * x26))
    (ex29 : x29 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex30 : x30 = (u8 * x29))
    (ex36 : x36 = (u1 * x30))
    (ex37 : x37 = (u5 * x27))
    (ex38 : x38 = (u4 * x28))
    (ex39 : x39 = (x37 + x38))
    (ex40 : x40 = (x36 + x39))
    (ex41 : x41 = (x27 * x27))
    (ex42 : x42 = (x28 * x28))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x27 * x28))
    (ex45 : x45 = (x44 + x44))
    (ex46 : x46 = (-x43))
    (ex47 : x47 = (-x45))
    (ex48 : x48 = (u4 * x46))
    (ex49 : x49 = (u5 * x47))
    (ex50 : x50 = (x48 - x49))
    (ex51 : x51 = (x30 + x50))
    (ex52 : x52 = (u5 * x46))
    (ex53 : x53 = (u4 * x47))
    (ex54 : x54 = (x52 + x53))
    (ex111 : x111 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex116 : x116 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x111 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x116 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u2))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey3 : y3 = (u8 * y2))
    (ey4 : y4 = (x51 - y3))
    (ey5 : y5 = (x54 * y0))
    (ey6 : y6 = (y1 * y4))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (u1 * u8))
    (ey9 : y9 = (y2 * y8))
    (ey10 : y10 = (x40 - y9))
    (ey11 : y11 = (-y10))
    : y7 = y11 := by
  have h0 : (0:ℝ) ≤ -3/4 + u0 := by linear_combination g0 - ex111
  have h5 : (0:ℝ) ≤ 5/8 - u2 := by linear_combination g5 + ex116
  have h14 : x22 = -2*u0*u2 + u0^(2:ℕ) + u2^(2:ℕ) := by linear_combination ex22 + (x20)*ex20 + (u0 - u2)*ex20
  have h15 : x23 = -2*u1*u3 + u1^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x21)*ex21 + (u1 - u3)*ex21
  have h16 : x24 = -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex24 + h14 + h15
  have h17 : x26 = -u1 + u3 := by linear_combination ex26 - ex21
  have h18 : x27 = u0*x25 - u2*x25 := by linear_combination ex27 + (x25)*ex20
  have h19 : x28 = -u1*x25 + u3*x25 := by linear_combination ex28 + (x25)*h17
  have h20 : x37 = u0*u5*x25 - u2*u5*x25 := by linear_combination ex37 + (u5)*h18
  have h21 : x38 = -u1*u4*x25 + u3*u4*x25 := by linear_combination ex38 + (u4)*h19
  have h22 : x39 = u0*u5*x25 - u1*u4*x25 - u2*u5*x25 + u3*u4*x25 := by linear_combination ex39 + h20 + h21
  have h23 : x30 = 1/2*u8 := by linear_combination ex30 + (u8)*ex29
  have h24 : x36 = 1/2*u1*u8 := by linear_combination ex36 + (u1)*h23
  have h25 : x40 = u0*u5*x25 - u1*u4*x25 + 1/2*u1*u8 - u2*u5*x25 + u3*u4*x25 := by linear_combination ex40 + h24 + h22
  have h26 : x41 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex41 + (x27)*h18 + (u0*x25 - u2*x25)*h18
  have h27 : x42 = -2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex42 + (x28)*h19 + (-u1*x25 + u3*x25)*h19
  have h28 : x43 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + 2*u1*u3*x25^(2:ℕ) - u1^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) - u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex43 + h26 - h27
  have h29 : x44 = -u0*u1*x25^(2:ℕ) + u0*u3*x25^(2:ℕ) + u1*u2*x25^(2:ℕ) - u2*u3*x25^(2:ℕ) := by linear_combination ex44 + (x28)*h18 + (u0*x25 - u2*x25)*h19
  have h30 : x45 = -2*u0*u1*x25^(2:ℕ) + 2*u0*u3*x25^(2:ℕ) + 2*u1*u2*x25^(2:ℕ) - 2*u2*u3*x25^(2:ℕ) := by linear_combination ex45 + h29 + h29
  have h31 : x46 = 2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex46 - h28
  have h32 : x47 = 2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ) := by linear_combination ex47 - h30
  have h33 : x48 = 2*u0*u2*u4*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex48 + (u4)*h31
  have h34 : x49 = 2*u0*u1*u5*x25^(2:ℕ) - 2*u0*u3*u5*x25^(2:ℕ) - 2*u1*u2*u5*x25^(2:ℕ) + 2*u2*u3*u5*x25^(2:ℕ) := by linear_combination ex49 + (u5)*h32
  have h35 : x50 = -2*u0*u1*u5*x25^(2:ℕ) + 2*u0*u2*u4*x25^(2:ℕ) + 2*u0*u3*u5*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u5*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u2*u3*u5*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex50 + h33 - h34
  have h36 : x51 = -2*u0*u1*u5*x25^(2:ℕ) + 2*u0*u2*u4*x25^(2:ℕ) + 2*u0*u3*u5*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u5*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u2*u3*u5*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) + 1/2*u8 := by linear_combination ex51 + h23 + h35
  have h37 : x52 = 2*u0*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u3*u5*x25^(2:ℕ) + u1^(2:ℕ)*u5*x25^(2:ℕ) - u2^(2:ℕ)*u5*x25^(2:ℕ) + u3^(2:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex52 + (u5)*h31
  have h38 : x53 = 2*u0*u1*u4*x25^(2:ℕ) - 2*u0*u3*u4*x25^(2:ℕ) - 2*u1*u2*u4*x25^(2:ℕ) + 2*u2*u3*u4*x25^(2:ℕ) := by linear_combination ex53 + (u4)*h32
  have h39 : x54 = 2*u0*u1*u4*x25^(2:ℕ) + 2*u0*u2*u5*x25^(2:ℕ) - 2*u0*u3*u4*x25^(2:ℕ) - u0^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u2*u4*x25^(2:ℕ) - 2*u1*u3*u5*x25^(2:ℕ) + u1^(2:ℕ)*u5*x25^(2:ℕ) + 2*u2*u3*u4*x25^(2:ℕ) - u2^(2:ℕ)*u5*x25^(2:ℕ) + u3^(2:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex54 + h37 + h38
  have h40 : y5 = -4*u0*u1*u2*u4*x25^(2:ℕ) - 2*u0*u1*u3*u5*x25^(2:ℕ) + u0*u1^(2:ℕ)*u5*x25^(2:ℕ) + 4*u0*u2*u3*u4*x25^(2:ℕ) - 3*u0*u2^(2:ℕ)*u5*x25^(2:ℕ) + u0*u3^(2:ℕ)*u5*x25^(2:ℕ) + 2*u0^(2:ℕ)*u1*u4*x25^(2:ℕ) + 3*u0^(2:ℕ)*u2*u5*x25^(2:ℕ) - 2*u0^(2:ℕ)*u3*u4*x25^(2:ℕ) - u0^(3:ℕ)*u5*x25^(2:ℕ) + 2*u1*u2*u3*u5*x25^(2:ℕ) + 2*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) - u1^(2:ℕ)*u2*u5*x25^(2:ℕ) - u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - 2*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + u2^(3:ℕ)*u5*x25^(2:ℕ) := by linear_combination ey5 + (y0)*h39 + (2*u0*u1*u4*x25^(2:ℕ) + 2*u0*u2*u5*x25^(2:ℕ) - 2*u0*u3*u4*x25^(2:ℕ) - u0^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u2*u4*x25^(2:ℕ) - 2*u1*u3*u5*x25^(2:ℕ) + u1^(2:ℕ)*u5*x25^(2:ℕ) + 2*u2*u3*u4*x25^(2:ℕ) - u2^(2:ℕ)*u5*x25^(2:ℕ) + u3^(2:ℕ)*u5*x25^(2:ℕ))*ey0
  have h41 : y3 = 1/2*u8 := by linear_combination ey3 + (u8)*ey2
  have h42 : y4 = -2*u0*u1*u5*x25^(2:ℕ) + 2*u0*u2*u4*x25^(2:ℕ) + 2*u0*u3*u5*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u5*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u2*u3*u5*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey4 + h36 - h41
  have h43 : y6 = 2*u0*u1*u2*u4*x25^(2:ℕ) + 4*u0*u1*u3*u5*x25^(2:ℕ) - 2*u0*u1^(2:ℕ)*u5*x25^(2:ℕ) - 2*u0*u2*u3*u4*x25^(2:ℕ) - 2*u0*u3^(2:ℕ)*u5*x25^(2:ℕ) - u0^(2:ℕ)*u1*u4*x25^(2:ℕ) + u0^(2:ℕ)*u3*u4*x25^(2:ℕ) - 4*u1*u2*u3*u5*x25^(2:ℕ) - u1*u2^(2:ℕ)*u4*x25^(2:ℕ) + 3*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1^(2:ℕ)*u2*u5*x25^(2:ℕ) - 3*u1^(2:ℕ)*u3*u4*x25^(2:ℕ) + u1^(3:ℕ)*u4*x25^(2:ℕ) + 2*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) + u2^(2:ℕ)*u3*u4*x25^(2:ℕ) - u3^(3:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey6 + (y4)*ey1 + (u1 - u3)*h42
  have h44 : y7 = -2*u0*u1*u2*u4*x25^(2:ℕ) + 2*u0*u1*u3*u5*x25^(2:ℕ) - u0*u1^(2:ℕ)*u5*x25^(2:ℕ) + 2*u0*u2*u3*u4*x25^(2:ℕ) - 3*u0*u2^(2:ℕ)*u5*x25^(2:ℕ) - u0*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0^(2:ℕ)*u1*u4*x25^(2:ℕ) + 3*u0^(2:ℕ)*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u3*u4*x25^(2:ℕ) - u0^(3:ℕ)*u5*x25^(2:ℕ) - 2*u1*u2*u3*u5*x25^(2:ℕ) + u1*u2^(2:ℕ)*u4*x25^(2:ℕ) + 3*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) + u1^(2:ℕ)*u2*u5*x25^(2:ℕ) - 3*u1^(2:ℕ)*u3*u4*x25^(2:ℕ) + u1^(3:ℕ)*u4*x25^(2:ℕ) + u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + u2^(3:ℕ)*u5*x25^(2:ℕ) - u3^(3:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey7 + h40 + h43
  have h45 : y9 = 1/2*u1*u8 := by linear_combination ey9 + (y8)*ey2 + (1/2)*ey8
  have h46 : y10 = u0*u5*x25 - u1*u4*x25 - u2*u5*x25 + u3*u4*x25 := by linear_combination ey10 + h25 - h45
  have h47 : y11 = -u0*u5*x25 + u1*u4*x25 + u2*u5*x25 - u3*u4*x25 := by linear_combination ey11 - h46
  have h48 : (0:ℝ) < u0 := by linear_combination h0
  have h49 : (0:ℝ) < u0 - u2 := by linear_combination 5/6*h0 + h5 + 1/6*h48
  have h50 : (0:ℝ) < x20 := by linear_combination h49 - ex20
  have h51 : (0:ℝ) < x22 := by linear_combination (mul_pos h50 h50) - ex22
  have h52 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x21) - ex23
  have h55 : (0:ℝ) < x24 := by linear_combination h51 + h52 - ex24
  have h56 : (0:ℝ) < -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination h55 + h16
  have h57 : (-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h55.ne') + (-x25)*h16
  have h58 : u0*u1*u3*x25^(2:ℕ) - 1/2*u0*u1^(2:ℕ)*x25^(2:ℕ) - 3/2*u0*u2^(2:ℕ)*x25^(2:ℕ) - 1/2*u0*u3^(2:ℕ)*x25^(2:ℕ) + 1/2*u0*x25 + 3/2*u0^(2:ℕ)*u2*x25^(2:ℕ) - 1/2*u0^(3:ℕ)*x25^(2:ℕ) - u1*u2*u3*x25^(2:ℕ) + 1/2*u1^(2:ℕ)*u2*x25^(2:ℕ) + 1/2*u2*u3^(2:ℕ)*x25^(2:ℕ) - 1/2*u2*x25 + 1/2*u2^(3:ℕ)*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h56 2).ne' (by linear_combination ((u0*u1*u3 - 1/2*u0*u1^(2:ℕ) - 3/2*u0*u2^(2:ℕ) - 1/2*u0*u3^(2:ℕ) + 3/2*u0^(2:ℕ)*u2 - 1/2*u0^(3:ℕ) - u1*u2*u3 + 1/2*u1^(2:ℕ)*u2 + 1/2*u2*u3^(2:ℕ) + 1/2*u2^(3:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)) + (1/2*u0 - 1/2*u2)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h57)
  have h59 : u0*u1*u2*x25^(2:ℕ) - u0*u2*u3*x25^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*x25^(2:ℕ) + 1/2*u0^(2:ℕ)*u3*x25^(2:ℕ) - 1/2*u1*u2^(2:ℕ)*x25^(2:ℕ) - 3/2*u1*u3^(2:ℕ)*x25^(2:ℕ) + 1/2*u1*x25 + 3/2*u1^(2:ℕ)*u3*x25^(2:ℕ) - 1/2*u1^(3:ℕ)*x25^(2:ℕ) + 1/2*u2^(2:ℕ)*u3*x25^(2:ℕ) - 1/2*u3*x25 + 1/2*u3^(3:ℕ)*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h56 2).ne' (by linear_combination ((u0*u1*u2 - u0*u2*u3 - 1/2*u0^(2:ℕ)*u1 + 1/2*u0^(2:ℕ)*u3 - 1/2*u1*u2^(2:ℕ) - 3/2*u1*u3^(2:ℕ) + 3/2*u1^(2:ℕ)*u3 - 1/2*u1^(3:ℕ) + 1/2*u2^(2:ℕ)*u3 + 1/2*u3^(3:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)) + (1/2*u1 - 1/2*u3)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h57)
  have h60 : -2*u0*u1*u2*u4*x25^(2:ℕ) + 2*u0*u1*u3*u5*x25^(2:ℕ) - u0*u1^(2:ℕ)*u5*x25^(2:ℕ) + 2*u0*u2*u3*u4*x25^(2:ℕ) - 3*u0*u2^(2:ℕ)*u5*x25^(2:ℕ) - u0*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0*u5*x25 + u0^(2:ℕ)*u1*u4*x25^(2:ℕ) + 3*u0^(2:ℕ)*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u3*u4*x25^(2:ℕ) - u0^(3:ℕ)*u5*x25^(2:ℕ) - 2*u1*u2*u3*u5*x25^(2:ℕ) + u1*u2^(2:ℕ)*u4*x25^(2:ℕ) + 3*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) - u1*u4*x25 + u1^(2:ℕ)*u2*u5*x25^(2:ℕ) - 3*u1^(2:ℕ)*u3*u4*x25^(2:ℕ) + u1^(3:ℕ)*u4*x25^(2:ℕ) + u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - u2*u5*x25 - u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + u2^(3:ℕ)*u5*x25^(2:ℕ) + u3*u4*x25 - u3^(3:ℕ)*u4*x25^(2:ℕ) = 0 := by linear_combination (2*u5)*h58 + (-2*u4)*h59
  have h61 : y7 = y11 := by linear_combination h44 - h47 + h60
  exact h61

/-- phi first derivative imaginary -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 3) * ((u 0) - (u 2))) + (((u 1) - (u 3)) * ((n 2) - ((u 8) * (1/2:ℝ))))) = (-((n 1) - ((1/2:ℝ) * ((u 1) * (u 8)))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 10 rfl rfl), ← (Graph.input wf s u 2 12 rfl rfl), ← (Graph.input wf s u 1 11 rfl rfl), ← (Graph.input wf s u 3 13 rfl rfl), ← (Graph.input wf s u 8 18 rfl rfl)]
  exact core3 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 111) (g.valR s u 116) _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 20 (.bin .sub 10 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .sub 11 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 4 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 5 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 6 26 (.una .neg 21) rfl rfl) (Graph.row wf s u 7 27 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 8 28 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 30 (.bin .mul 18 29) rfl rfl) (Graph.row wf s u 16 36 (.bin .mul 11 30) rfl rfl) (Graph.row wf s u 17 37 (.bin .mul 15 27) rfl rfl) (Graph.row wf s u 18 38 (.bin .mul 14 28) rfl rfl) (Graph.row wf s u 19 39 (.bin .add 37 38) rfl rfl) (Graph.row wf s u 20 40 (.bin .add 36 39) rfl rfl) (Graph.row wf s u 21 41 (.bin .mul 27 27) rfl rfl) (Graph.row wf s u 22 42 (.bin .mul 28 28) rfl rfl) (Graph.row wf s u 23 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 24 44 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 25 45 (.bin .add 44 44) rfl rfl) (Graph.row wf s u 26 46 (.una .neg 43) rfl rfl) (Graph.row wf s u 27 47 (.una .neg 45) rfl rfl) (Graph.row wf s u 28 48 (.bin .mul 14 46) rfl rfl) (Graph.row wf s u 29 49 (.bin .mul 15 47) rfl rfl) (Graph.row wf s u 30 50 (.bin .sub 48 49) rfl rfl) (Graph.row wf s u 31 51 (.bin .add 30 50) rfl rfl) (Graph.row wf s u 32 52 (.bin .mul 15 46) rfl rfl) (Graph.row wf s u 33 53 (.bin .mul 14 47) rfl rfl) (Graph.row wf s u 34 54 (.bin .add 52 53) rfl rfl) (Graph.row wf s u 91 111 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 96 116 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (h.get 0 ⟨.ge, 10, 111⟩ rfl) (h.get 5 ⟨.le, 12, 116⟩ rfl) rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (u0 u1 u2 u3 u4 u5 u8 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x111 x116 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex20 : x20 = (u0 - u2))
    (ex21 : x21 = (u1 - u3))
    (ex22 : x22 = (x20 * x20))
    (ex23 : x23 = (x21 * x21))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (-x21))
    (ex27 : x27 = (x20 * x25))
    (ex28 : x28 = (x25 * x26))
    (ex29 : x29 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex30 : x30 = (u8 * x29))
    (ex41 : x41 = (x27 * x27))
    (ex42 : x42 = (x28 * x28))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x27 * x28))
    (ex45 : x45 = (x44 + x44))
    (ex46 : x46 = (-x43))
    (ex47 : x47 = (-x45))
    (ex48 : x48 = (u4 * x46))
    (ex49 : x49 = (u5 * x47))
    (ex50 : x50 = (x48 - x49))
    (ex51 : x51 = (x30 + x50))
    (ex55 : x55 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex56 : x56 = (x46 * x55))
    (ex57 : x57 = (x47 * x55))
    (ex58 : x58 = (x27 * x56))
    (ex59 : x59 = (x28 * x57))
    (ex60 : x60 = (x58 - x59))
    (ex61 : x61 = (x28 * x56))
    (ex62 : x62 = (x27 * x57))
    (ex63 : x63 = (x61 + x62))
    (ex64 : x64 = (u4 * x60))
    (ex65 : x65 = (u5 * x63))
    (ex66 : x66 = (x64 - x65))
    (ex67 : x67 = (u5 * x60))
    (ex68 : x68 = (u4 * x63))
    (ex69 : x69 = (x67 + x68))
    (ex111 : x111 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex116 : x116 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x111 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x116 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u2))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = (x66 * y0))
    (ey3 : y3 = (x69 * y1))
    (ey4 : y4 = (y2 - y3))
    (ey5 : y5 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey7 : y7 = (u8 * y6))
    (ey8 : y8 = (x51 - y7))
    (ey9 : y9 = (y5 * y8))
    : y4 = y9 := by
  have h0 : (0:ℝ) ≤ -3/4 + u0 := by linear_combination g0 - ex111
  have h5 : (0:ℝ) ≤ 5/8 - u2 := by linear_combination g5 + ex116
  have h14 : x22 = -2*u0*u2 + u0^(2:ℕ) + u2^(2:ℕ) := by linear_combination ex22 + (x20)*ex20 + (u0 - u2)*ex20
  have h15 : x23 = -2*u1*u3 + u1^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x21)*ex21 + (u1 - u3)*ex21
  have h16 : x24 = -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex24 + h14 + h15
  have h17 : x26 = -u1 + u3 := by linear_combination ex26 - ex21
  have h18 : x27 = u0*x25 - u2*x25 := by linear_combination ex27 + (x25)*ex20
  have h19 : x28 = -u1*x25 + u3*x25 := by linear_combination ex28 + (x25)*h17
  have h20 : x41 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex41 + (x27)*h18 + (u0*x25 - u2*x25)*h18
  have h21 : x42 = -2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex42 + (x28)*h19 + (-u1*x25 + u3*x25)*h19
  have h22 : x43 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + 2*u1*u3*x25^(2:ℕ) - u1^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) - u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex43 + h20 - h21
  have h23 : x46 = 2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex46 - h22
  have h24 : x48 = 2*u0*u2*u4*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex48 + (u4)*h23
  have h25 : x44 = -u0*u1*x25^(2:ℕ) + u0*u3*x25^(2:ℕ) + u1*u2*x25^(2:ℕ) - u2*u3*x25^(2:ℕ) := by linear_combination ex44 + (x28)*h18 + (u0*x25 - u2*x25)*h19
  have h26 : x45 = -2*u0*u1*x25^(2:ℕ) + 2*u0*u3*x25^(2:ℕ) + 2*u1*u2*x25^(2:ℕ) - 2*u2*u3*x25^(2:ℕ) := by linear_combination ex45 + h25 + h25
  have h27 : x47 = 2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ) := by linear_combination ex47 - h26
  have h28 : x49 = 2*u0*u1*u5*x25^(2:ℕ) - 2*u0*u3*u5*x25^(2:ℕ) - 2*u1*u2*u5*x25^(2:ℕ) + 2*u2*u3*u5*x25^(2:ℕ) := by linear_combination ex49 + (u5)*h27
  have h29 : x50 = -2*u0*u1*u5*x25^(2:ℕ) + 2*u0*u2*u4*x25^(2:ℕ) + 2*u0*u3*u5*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u5*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u2*u3*u5*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex50 + h24 - h28
  have h30 : x30 = 1/2*u8 := by linear_combination ex30 + (u8)*ex29
  have h31 : x51 = -2*u0*u1*u5*x25^(2:ℕ) + 2*u0*u2*u4*x25^(2:ℕ) + 2*u0*u3*u5*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u5*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u2*u3*u5*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) + 1/2*u8 := by linear_combination ex51 + h30 + h29
  have h32 : x56 = -4*u0*u2*x25^(2:ℕ) + 2*u0^(2:ℕ)*x25^(2:ℕ) + 4*u1*u3*x25^(2:ℕ) - 2*u1^(2:ℕ)*x25^(2:ℕ) + 2*u2^(2:ℕ)*x25^(2:ℕ) - 2*u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex56 + (x55)*h23 + (2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ))*ex55
  have h33 : x57 = -4*u0*u1*x25^(2:ℕ) + 4*u0*u3*x25^(2:ℕ) + 4*u1*u2*x25^(2:ℕ) - 4*u2*u3*x25^(2:ℕ) := by linear_combination ex57 + (x55)*h27 + (2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ))*ex55
  have h34 : x58 = 4*u0*u1*u3*x25^(3:ℕ) - 2*u0*u1^(2:ℕ)*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*x25^(3:ℕ) - 2*u0*u3^(2:ℕ)*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*x25^(3:ℕ) + 2*u0^(3:ℕ)*x25^(3:ℕ) - 4*u1*u2*u3*x25^(3:ℕ) + 2*u1^(2:ℕ)*u2*x25^(3:ℕ) + 2*u2*u3^(2:ℕ)*x25^(3:ℕ) - 2*u2^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex58 + (x56)*h18 + (u0*x25 - u2*x25)*h32
  have h35 : x59 = -8*u0*u1*u3*x25^(3:ℕ) + 4*u0*u1^(2:ℕ)*x25^(3:ℕ) + 4*u0*u3^(2:ℕ)*x25^(3:ℕ) + 8*u1*u2*u3*x25^(3:ℕ) - 4*u1^(2:ℕ)*u2*x25^(3:ℕ) - 4*u2*u3^(2:ℕ)*x25^(3:ℕ) := by linear_combination ex59 + (x57)*h19 + (-u1*x25 + u3*x25)*h33
  have h36 : x60 = 12*u0*u1*u3*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*x25^(3:ℕ) + 2*u0^(3:ℕ)*x25^(3:ℕ) - 12*u1*u2*u3*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*x25^(3:ℕ) - 2*u2^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex60 + h34 - h35
  have h37 : x61 = 4*u0*u1*u2*x25^(3:ℕ) - 4*u0*u2*u3*x25^(3:ℕ) - 2*u0^(2:ℕ)*u1*x25^(3:ℕ) + 2*u0^(2:ℕ)*u3*x25^(3:ℕ) - 2*u1*u2^(2:ℕ)*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*x25^(3:ℕ) + 2*u1^(3:ℕ)*x25^(3:ℕ) + 2*u2^(2:ℕ)*u3*x25^(3:ℕ) - 2*u3^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex61 + (x56)*h19 + (-u1*x25 + u3*x25)*h32
  have h38 : x62 = 8*u0*u1*u2*x25^(3:ℕ) - 8*u0*u2*u3*x25^(3:ℕ) - 4*u0^(2:ℕ)*u1*x25^(3:ℕ) + 4*u0^(2:ℕ)*u3*x25^(3:ℕ) - 4*u1*u2^(2:ℕ)*x25^(3:ℕ) + 4*u2^(2:ℕ)*u3*x25^(3:ℕ) := by linear_combination ex62 + (x57)*h18 + (u0*x25 - u2*x25)*h33
  have h39 : x63 = 12*u0*u1*u2*x25^(3:ℕ) - 12*u0*u2*u3*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*x25^(3:ℕ) + 6*u0^(2:ℕ)*u3*x25^(3:ℕ) - 6*u1*u2^(2:ℕ)*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*x25^(3:ℕ) + 2*u1^(3:ℕ)*x25^(3:ℕ) + 6*u2^(2:ℕ)*u3*x25^(3:ℕ) - 2*u3^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex63 + h37 + h38
  have h40 : x64 = 12*u0*u1*u3*u4*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u4*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u4*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u4*x25^(3:ℕ) + 2*u0^(3:ℕ)*u4*x25^(3:ℕ) - 12*u1*u2*u3*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u4*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) - 2*u2^(3:ℕ)*u4*x25^(3:ℕ) := by linear_combination ex64 + (u4)*h36
  have h41 : x65 = 12*u0*u1*u2*u5*x25^(3:ℕ) - 12*u0*u2*u3*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*u5*x25^(3:ℕ) + 6*u0^(2:ℕ)*u3*u5*x25^(3:ℕ) - 6*u1*u2^(2:ℕ)*u5*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*u5*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*u5*x25^(3:ℕ) + 2*u1^(3:ℕ)*u5*x25^(3:ℕ) + 6*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u3^(3:ℕ)*u5*x25^(3:ℕ) := by linear_combination ex65 + (u5)*h39
  have h42 : x66 = -12*u0*u1*u2*u5*x25^(3:ℕ) + 12*u0*u1*u3*u4*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u4*x25^(3:ℕ) + 12*u0*u2*u3*u5*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u4*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u4*x25^(3:ℕ) + 6*u0^(2:ℕ)*u1*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u3*u5*x25^(3:ℕ) + 2*u0^(3:ℕ)*u4*x25^(3:ℕ) - 12*u1*u2*u3*u4*x25^(3:ℕ) + 6*u1*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u1*u3^(2:ℕ)*u5*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u1^(3:ℕ)*u5*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) - 6*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u2^(3:ℕ)*u4*x25^(3:ℕ) + 2*u3^(3:ℕ)*u5*x25^(3:ℕ) := by linear_combination ex66 + h40 - h41
  have h43 : x67 = 12*u0*u1*u3*u5*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u5*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u5*x25^(3:ℕ) + 2*u0^(3:ℕ)*u5*x25^(3:ℕ) - 12*u1*u2*u3*u5*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u5*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) - 2*u2^(3:ℕ)*u5*x25^(3:ℕ) := by linear_combination ex67 + (u5)*h36
  have h44 : x68 = 12*u0*u1*u2*u4*x25^(3:ℕ) - 12*u0*u2*u3*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*u4*x25^(3:ℕ) + 6*u0^(2:ℕ)*u3*u4*x25^(3:ℕ) - 6*u1*u2^(2:ℕ)*u4*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*u4*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*u4*x25^(3:ℕ) + 2*u1^(3:ℕ)*u4*x25^(3:ℕ) + 6*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) - 2*u3^(3:ℕ)*u4*x25^(3:ℕ) := by linear_combination ex68 + (u4)*h39
  have h45 : x69 = 12*u0*u1*u2*u4*x25^(3:ℕ) + 12*u0*u1*u3*u5*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u5*x25^(3:ℕ) - 12*u0*u2*u3*u4*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u5*x25^(3:ℕ) + 6*u0^(2:ℕ)*u3*u4*x25^(3:ℕ) + 2*u0^(3:ℕ)*u5*x25^(3:ℕ) - 12*u1*u2*u3*u5*x25^(3:ℕ) - 6*u1*u2^(2:ℕ)*u4*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u5*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*u4*x25^(3:ℕ) + 2*u1^(3:ℕ)*u4*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) + 6*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) - 2*u2^(3:ℕ)*u5*x25^(3:ℕ) - 2*u3^(3:ℕ)*u4*x25^(3:ℕ) := by linear_combination ex69 + h43 + h44
  have h46 : y2 = -24*u0*u1*u2*u3*u4*x25^(3:ℕ) + 18*u0*u1*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0*u1*u3^(2:ℕ)*u5*x25^(3:ℕ) + 12*u0*u1^(2:ℕ)*u2*u4*x25^(3:ℕ) + 6*u0*u1^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u0*u1^(3:ℕ)*u5*x25^(3:ℕ) + 12*u0*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) - 18*u0*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) - 8*u0*u2^(3:ℕ)*u4*x25^(3:ℕ) + 2*u0*u3^(3:ℕ)*u5*x25^(3:ℕ) - 18*u0^(2:ℕ)*u1*u2*u5*x25^(3:ℕ) + 12*u0^(2:ℕ)*u1*u3*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1^(2:ℕ)*u4*x25^(3:ℕ) + 18*u0^(2:ℕ)*u2*u3*u5*x25^(3:ℕ) + 12*u0^(2:ℕ)*u2^(2:ℕ)*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u3^(2:ℕ)*u4*x25^(3:ℕ) + 6*u0^(3:ℕ)*u1*u5*x25^(3:ℕ) - 8*u0^(3:ℕ)*u2*u4*x25^(3:ℕ) - 6*u0^(3:ℕ)*u3*u5*x25^(3:ℕ) + 2*u0^(4:ℕ)*u4*x25^(3:ℕ) + 6*u1*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) + 12*u1*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) - 6*u1*u2^(3:ℕ)*u5*x25^(3:ℕ) - 6*u1^(2:ℕ)*u2*u3*u5*x25^(3:ℕ) - 6*u1^(2:ℕ)*u2^(2:ℕ)*u4*x25^(3:ℕ) + 2*u1^(3:ℕ)*u2*u5*x25^(3:ℕ) - 2*u2*u3^(3:ℕ)*u5*x25^(3:ℕ) - 6*u2^(2:ℕ)*u3^(2:ℕ)*u4*x25^(3:ℕ) + 6*u2^(3:ℕ)*u3*u5*x25^(3:ℕ) + 2*u2^(4:ℕ)*u4*x25^(3:ℕ) := by linear_combination ey2 + (y0)*h42 + (-12*u0*u1*u2*u5*x25^(3:ℕ) + 12*u0*u1*u3*u4*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u4*x25^(3:ℕ) + 12*u0*u2*u3*u5*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u4*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u4*x25^(3:ℕ) + 6*u0^(2:ℕ)*u1*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u3*u5*x25^(3:ℕ) + 2*u0^(3:ℕ)*u4*x25^(3:ℕ) - 12*u1*u2*u3*u4*x25^(3:ℕ) + 6*u1*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u1*u3^(2:ℕ)*u5*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u1^(3:ℕ)*u5*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) - 6*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u2^(3:ℕ)*u4*x25^(3:ℕ) + 2*u3^(3:ℕ)*u5*x25^(3:ℕ))*ey0
  have h47 : y3 = -24*u0*u1*u2*u3*u4*x25^(3:ℕ) + 6*u0*u1*u2^(2:ℕ)*u5*x25^(3:ℕ) - 18*u0*u1*u3^(2:ℕ)*u5*x25^(3:ℕ) + 12*u0*u1^(2:ℕ)*u2*u4*x25^(3:ℕ) + 18*u0*u1^(2:ℕ)*u3*u5*x25^(3:ℕ) - 6*u0*u1^(3:ℕ)*u5*x25^(3:ℕ) + 12*u0*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) - 6*u0*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) + 6*u0*u3^(3:ℕ)*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*u2*u5*x25^(3:ℕ) + 12*u0^(2:ℕ)*u1*u3*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1^(2:ℕ)*u4*x25^(3:ℕ) + 6*u0^(2:ℕ)*u2*u3*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u3^(2:ℕ)*u4*x25^(3:ℕ) + 2*u0^(3:ℕ)*u1*u5*x25^(3:ℕ) - 2*u0^(3:ℕ)*u3*u5*x25^(3:ℕ) + 18*u1*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) + 12*u1*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) - 2*u1*u2^(3:ℕ)*u5*x25^(3:ℕ) - 8*u1*u3^(3:ℕ)*u4*x25^(3:ℕ) - 18*u1^(2:ℕ)*u2*u3*u5*x25^(3:ℕ) - 6*u1^(2:ℕ)*u2^(2:ℕ)*u4*x25^(3:ℕ) + 12*u1^(2:ℕ)*u3^(2:ℕ)*u4*x25^(3:ℕ) + 6*u1^(3:ℕ)*u2*u5*x25^(3:ℕ) - 8*u1^(3:ℕ)*u3*u4*x25^(3:ℕ) + 2*u1^(4:ℕ)*u4*x25^(3:ℕ) - 6*u2*u3^(3:ℕ)*u5*x25^(3:ℕ) - 6*u2^(2:ℕ)*u3^(2:ℕ)*u4*x25^(3:ℕ) + 2*u2^(3:ℕ)*u3*u5*x25^(3:ℕ) + 2*u3^(4:ℕ)*u4*x25^(3:ℕ) := by linear_combination ey3 + (y1)*h45 + (12*u0*u1*u2*u4*x25^(3:ℕ) + 12*u0*u1*u3*u5*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u5*x25^(3:ℕ) - 12*u0*u2*u3*u4*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u5*x25^(3:ℕ) + 6*u0^(2:ℕ)*u3*u4*x25^(3:ℕ) + 2*u0^(3:ℕ)*u5*x25^(3:ℕ) - 12*u1*u2*u3*u5*x25^(3:ℕ) - 6*u1*u2^(2:ℕ)*u4*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u5*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*u4*x25^(3:ℕ) + 2*u1^(3:ℕ)*u4*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) + 6*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) - 2*u2^(3:ℕ)*u5*x25^(3:ℕ) - 2*u3^(3:ℕ)*u4*x25^(3:ℕ))*ey1
  have h48 : y4 = 12*u0*u1*u2^(2:ℕ)*u5*x25^(3:ℕ) + 12*u0*u1*u3^(2:ℕ)*u5*x25^(3:ℕ) - 12*u0*u1^(2:ℕ)*u3*u5*x25^(3:ℕ) + 4*u0*u1^(3:ℕ)*u5*x25^(3:ℕ) - 12*u0*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) - 8*u0*u2^(3:ℕ)*u4*x25^(3:ℕ) - 4*u0*u3^(3:ℕ)*u5*x25^(3:ℕ) - 12*u0^(2:ℕ)*u1*u2*u5*x25^(3:ℕ) + 12*u0^(2:ℕ)*u2*u3*u5*x25^(3:ℕ) + 12*u0^(2:ℕ)*u2^(2:ℕ)*u4*x25^(3:ℕ) + 4*u0^(3:ℕ)*u1*u5*x25^(3:ℕ) - 8*u0^(3:ℕ)*u2*u4*x25^(3:ℕ) - 4*u0^(3:ℕ)*u3*u5*x25^(3:ℕ) + 2*u0^(4:ℕ)*u4*x25^(3:ℕ) - 12*u1*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) - 4*u1*u2^(3:ℕ)*u5*x25^(3:ℕ) + 8*u1*u3^(3:ℕ)*u4*x25^(3:ℕ) + 12*u1^(2:ℕ)*u2*u3*u5*x25^(3:ℕ) - 12*u1^(2:ℕ)*u3^(2:ℕ)*u4*x25^(3:ℕ) - 4*u1^(3:ℕ)*u2*u5*x25^(3:ℕ) + 8*u1^(3:ℕ)*u3*u4*x25^(3:ℕ) - 2*u1^(4:ℕ)*u4*x25^(3:ℕ) + 4*u2*u3^(3:ℕ)*u5*x25^(3:ℕ) + 4*u2^(3:ℕ)*u3*u5*x25^(3:ℕ) + 2*u2^(4:ℕ)*u4*x25^(3:ℕ) - 2*u3^(4:ℕ)*u4*x25^(3:ℕ) := by linear_combination ey4 + h46 - h47
  have h49 : y7 = 1/2*u8 := by linear_combination ey7 + (u8)*ey6
  have h50 : y8 = -2*u0*u1*u5*x25^(2:ℕ) + 2*u0*u2*u4*x25^(2:ℕ) + 2*u0*u3*u5*x25^(2:ℕ) - u0^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u5*x25^(2:ℕ) - 2*u1*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u4*x25^(2:ℕ) - 2*u2*u3*u5*x25^(2:ℕ) - u2^(2:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey8 + h31 - h49
  have h51 : y9 = 4*u0*u1*u5*x25^(2:ℕ) - 4*u0*u2*u4*x25^(2:ℕ) - 4*u0*u3*u5*x25^(2:ℕ) + 2*u0^(2:ℕ)*u4*x25^(2:ℕ) - 4*u1*u2*u5*x25^(2:ℕ) + 4*u1*u3*u4*x25^(2:ℕ) - 2*u1^(2:ℕ)*u4*x25^(2:ℕ) + 4*u2*u3*u5*x25^(2:ℕ) + 2*u2^(2:ℕ)*u4*x25^(2:ℕ) - 2*u3^(2:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey9 + (y8)*ey5 + (-2)*h50
  have h52 : (0:ℝ) < u0 := by linear_combination h0
  have h53 : (0:ℝ) < u0 - u2 := by linear_combination 5/6*h0 + h5 + 1/6*h52
  have h54 : (0:ℝ) < x20 := by linear_combination h53 - ex20
  have h55 : (0:ℝ) < x22 := by linear_combination (mul_pos h54 h54) - ex22
  have h56 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x21) - ex23
  have h59 : (0:ℝ) < x24 := by linear_combination h55 + h56 - ex24
  have h60 : (0:ℝ) < -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination h59 + h16
  have h61 : (-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h59.ne') + (-x25)*h16
  have h62 : u0*u2*x25^(2:ℕ) - 2*u0*u2^(3:ℕ)*x25^(3:ℕ) + 3*u0^(2:ℕ)*u2^(2:ℕ)*x25^(3:ℕ) - 1/2*u0^(2:ℕ)*x25^(2:ℕ) - 2*u0^(3:ℕ)*u2*x25^(3:ℕ) + 1/2*u0^(4:ℕ)*x25^(3:ℕ) - u1*u3*x25^(2:ℕ) + 2*u1*u3^(3:ℕ)*x25^(3:ℕ) - 3*u1^(2:ℕ)*u3^(2:ℕ)*x25^(3:ℕ) + 1/2*u1^(2:ℕ)*x25^(2:ℕ) + 2*u1^(3:ℕ)*u3*x25^(3:ℕ) - 1/2*u1^(4:ℕ)*x25^(3:ℕ) - 1/2*u2^(2:ℕ)*x25^(2:ℕ) + 1/2*u2^(4:ℕ)*x25^(3:ℕ) + 1/2*u3^(2:ℕ)*x25^(2:ℕ) - 1/2*u3^(4:ℕ)*x25^(3:ℕ) = 0 := zero_of_mul (pow_pos h60 3).ne' (by linear_combination ((-2*u0*u2^(3:ℕ) + 3*u0^(2:ℕ)*u2^(2:ℕ) - 2*u0^(3:ℕ)*u2 + 1/2*u0^(4:ℕ) + 2*u1*u3^(3:ℕ) - 3*u1^(2:ℕ)*u3^(2:ℕ) + 2*u1^(3:ℕ)*u3 - 1/2*u1^(4:ℕ) + 1/2*u2^(4:ℕ) - 1/2*u3^(4:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(2:ℕ)) + (u0*u2 - 1/2*u0^(2:ℕ) - u1*u3 + 1/2*u1^(2:ℕ) - 1/2*u2^(2:ℕ) + 1/2*u3^(2:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)))*h61)
  have h63 : u0*u1*u2^(2:ℕ)*x25^(3:ℕ) + u0*u1*u3^(2:ℕ)*x25^(3:ℕ) - 1/3*u0*u1*x25^(2:ℕ) - u0*u1^(2:ℕ)*u3*x25^(3:ℕ) + 1/3*u0*u1^(3:ℕ)*x25^(3:ℕ) - u0*u2^(2:ℕ)*u3*x25^(3:ℕ) + 1/3*u0*u3*x25^(2:ℕ) - 1/3*u0*u3^(3:ℕ)*x25^(3:ℕ) - u0^(2:ℕ)*u1*u2*x25^(3:ℕ) + u0^(2:ℕ)*u2*u3*x25^(3:ℕ) + 1/3*u0^(3:ℕ)*u1*x25^(3:ℕ) - 1/3*u0^(3:ℕ)*u3*x25^(3:ℕ) - u1*u2*u3^(2:ℕ)*x25^(3:ℕ) + 1/3*u1*u2*x25^(2:ℕ) - 1/3*u1*u2^(3:ℕ)*x25^(3:ℕ) + u1^(2:ℕ)*u2*u3*x25^(3:ℕ) - 1/3*u1^(3:ℕ)*u2*x25^(3:ℕ) - 1/3*u2*u3*x25^(2:ℕ) + 1/3*u2*u3^(3:ℕ)*x25^(3:ℕ) + 1/3*u2^(3:ℕ)*u3*x25^(3:ℕ) = 0 := zero_of_mul (pow_pos h60 3).ne' (by linear_combination ((u0*u1*u2^(2:ℕ) + u0*u1*u3^(2:ℕ) - u0*u1^(2:ℕ)*u3 + 1/3*u0*u1^(3:ℕ) - u0*u2^(2:ℕ)*u3 - 1/3*u0*u3^(3:ℕ) - u0^(2:ℕ)*u1*u2 + u0^(2:ℕ)*u2*u3 + 1/3*u0^(3:ℕ)*u1 - 1/3*u0^(3:ℕ)*u3 - u1*u2*u3^(2:ℕ) - 1/3*u1*u2^(3:ℕ) + u1^(2:ℕ)*u2*u3 - 1/3*u1^(3:ℕ)*u2 + 1/3*u2*u3^(3:ℕ) + 1/3*u2^(3:ℕ)*u3)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(2:ℕ)) + (-1/3*u0*u1 + 1/3*u0*u3 + 1/3*u1*u2 - 1/3*u2*u3)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)))*h61)
  have h64 : 12*u0*u1*u2^(2:ℕ)*u5*x25^(3:ℕ) + 12*u0*u1*u3^(2:ℕ)*u5*x25^(3:ℕ) - 4*u0*u1*u5*x25^(2:ℕ) - 12*u0*u1^(2:ℕ)*u3*u5*x25^(3:ℕ) + 4*u0*u1^(3:ℕ)*u5*x25^(3:ℕ) + 4*u0*u2*u4*x25^(2:ℕ) - 12*u0*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) - 8*u0*u2^(3:ℕ)*u4*x25^(3:ℕ) + 4*u0*u3*u5*x25^(2:ℕ) - 4*u0*u3^(3:ℕ)*u5*x25^(3:ℕ) - 12*u0^(2:ℕ)*u1*u2*u5*x25^(3:ℕ) + 12*u0^(2:ℕ)*u2*u3*u5*x25^(3:ℕ) + 12*u0^(2:ℕ)*u2^(2:ℕ)*u4*x25^(3:ℕ) - 2*u0^(2:ℕ)*u4*x25^(2:ℕ) + 4*u0^(3:ℕ)*u1*u5*x25^(3:ℕ) - 8*u0^(3:ℕ)*u2*u4*x25^(3:ℕ) - 4*u0^(3:ℕ)*u3*u5*x25^(3:ℕ) + 2*u0^(4:ℕ)*u4*x25^(3:ℕ) - 12*u1*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) + 4*u1*u2*u5*x25^(2:ℕ) - 4*u1*u2^(3:ℕ)*u5*x25^(3:ℕ) - 4*u1*u3*u4*x25^(2:ℕ) + 8*u1*u3^(3:ℕ)*u4*x25^(3:ℕ) + 12*u1^(2:ℕ)*u2*u3*u5*x25^(3:ℕ) - 12*u1^(2:ℕ)*u3^(2:ℕ)*u4*x25^(3:ℕ) + 2*u1^(2:ℕ)*u4*x25^(2:ℕ) - 4*u1^(3:ℕ)*u2*u5*x25^(3:ℕ) + 8*u1^(3:ℕ)*u3*u4*x25^(3:ℕ) - 2*u1^(4:ℕ)*u4*x25^(3:ℕ) - 4*u2*u3*u5*x25^(2:ℕ) + 4*u2*u3^(3:ℕ)*u5*x25^(3:ℕ) - 2*u2^(2:ℕ)*u4*x25^(2:ℕ) + 4*u2^(3:ℕ)*u3*u5*x25^(3:ℕ) + 2*u2^(4:ℕ)*u4*x25^(3:ℕ) + 2*u3^(2:ℕ)*u4*x25^(2:ℕ) - 2*u3^(4:ℕ)*u4*x25^(3:ℕ) = 0 := by linear_combination (4*u4)*h62 + (12*u5)*h63
  have h65 : y4 = y9 := by linear_combination h48 - h51 + h64
  exact h65

/-- phi second derivative real -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((n 4) * ((u 0) - (u 2))) - ((n 5) * ((u 1) - (u 3)))) = ((-2:ℝ) * ((n 2) - ((u 8) * (1/2:ℝ))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 0 10 rfl rfl), ← (Graph.input wf s u 2 12 rfl rfl), ← (Graph.input wf s u 1 11 rfl rfl), ← (Graph.input wf s u 3 13 rfl rfl), ← (Graph.input wf s u 8 18 rfl rfl)]
  exact core4 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 111) (g.valR s u 116) _ _ _ _ _ (-2:ℝ) (1/2:ℝ) _ _ _ (Graph.row wf s u 0 20 (.bin .sub 10 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .sub 11 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 4 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 5 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 6 26 (.una .neg 21) rfl rfl) (Graph.row wf s u 7 27 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 8 28 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 30 (.bin .mul 18 29) rfl rfl) (Graph.row wf s u 21 41 (.bin .mul 27 27) rfl rfl) (Graph.row wf s u 22 42 (.bin .mul 28 28) rfl rfl) (Graph.row wf s u 23 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 24 44 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 25 45 (.bin .add 44 44) rfl rfl) (Graph.row wf s u 26 46 (.una .neg 43) rfl rfl) (Graph.row wf s u 27 47 (.una .neg 45) rfl rfl) (Graph.row wf s u 28 48 (.bin .mul 14 46) rfl rfl) (Graph.row wf s u 29 49 (.bin .mul 15 47) rfl rfl) (Graph.row wf s u 30 50 (.bin .sub 48 49) rfl rfl) (Graph.row wf s u 31 51 (.bin .add 30 50) rfl rfl) (Graph.row wf s u 35 55 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 36 56 (.bin .mul 46 55) rfl rfl) (Graph.row wf s u 37 57 (.bin .mul 47 55) rfl rfl) (Graph.row wf s u 38 58 (.bin .mul 27 56) rfl rfl) (Graph.row wf s u 39 59 (.bin .mul 28 57) rfl rfl) (Graph.row wf s u 40 60 (.bin .sub 58 59) rfl rfl) (Graph.row wf s u 41 61 (.bin .mul 28 56) rfl rfl) (Graph.row wf s u 42 62 (.bin .mul 27 57) rfl rfl) (Graph.row wf s u 43 63 (.bin .add 61 62) rfl rfl) (Graph.row wf s u 44 64 (.bin .mul 14 60) rfl rfl) (Graph.row wf s u 45 65 (.bin .mul 15 63) rfl rfl) (Graph.row wf s u 46 66 (.bin .sub 64 65) rfl rfl) (Graph.row wf s u 47 67 (.bin .mul 15 60) rfl rfl) (Graph.row wf s u 48 68 (.bin .mul 14 63) rfl rfl) (Graph.row wf s u 49 69 (.bin .add 67 68) rfl rfl) (Graph.row wf s u 91 111 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 96 116 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (h.get 0 ⟨.ge, 10, 111⟩ rfl) (h.get 5 ⟨.le, 12, 116⟩ rfl) rfl rfl rfl rfl rfl (by norm_num) (by norm_num) rfl rfl rfl

theorem core5 (u0 u1 u2 u3 u4 u5 x20 x21 x22 x23 x24 x25 x26 x27 x28 x41 x42 x43 x44 x45 x46 x47 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x111 x116 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex20 : x20 = (u0 - u2))
    (ex21 : x21 = (u1 - u3))
    (ex22 : x22 = (x20 * x20))
    (ex23 : x23 = (x21 * x21))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (-x21))
    (ex27 : x27 = (x20 * x25))
    (ex28 : x28 = (x25 * x26))
    (ex41 : x41 = (x27 * x27))
    (ex42 : x42 = (x28 * x28))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x27 * x28))
    (ex45 : x45 = (x44 + x44))
    (ex46 : x46 = (-x43))
    (ex47 : x47 = (-x45))
    (ex52 : x52 = (u5 * x46))
    (ex53 : x53 = (u4 * x47))
    (ex54 : x54 = (x52 + x53))
    (ex55 : x55 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex56 : x56 = (x46 * x55))
    (ex57 : x57 = (x47 * x55))
    (ex58 : x58 = (x27 * x56))
    (ex59 : x59 = (x28 * x57))
    (ex60 : x60 = (x58 - x59))
    (ex61 : x61 = (x28 * x56))
    (ex62 : x62 = (x27 * x57))
    (ex63 : x63 = (x61 + x62))
    (ex64 : x64 = (u4 * x60))
    (ex65 : x65 = (u5 * x63))
    (ex66 : x66 = (x64 - x65))
    (ex67 : x67 = (u5 * x60))
    (ex68 : x68 = (u4 * x63))
    (ex69 : x69 = (x67 + x68))
    (ex111 : x111 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex116 : x116 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x111 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x116 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u2))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = (x69 * y0))
    (ey3 : y3 = (x66 * y1))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (x54 * y5))
    : y4 = y6 := by
  have h0 : (0:ℝ) ≤ -3/4 + u0 := by linear_combination g0 - ex111
  have h5 : (0:ℝ) ≤ 5/8 - u2 := by linear_combination g5 + ex116
  have h12 : x22 = -2*u0*u2 + u0^(2:ℕ) + u2^(2:ℕ) := by linear_combination ex22 + (x20)*ex20 + (u0 - u2)*ex20
  have h13 : x23 = -2*u1*u3 + u1^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x21)*ex21 + (u1 - u3)*ex21
  have h14 : x24 = -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex24 + h12 + h13
  have h15 : x26 = -u1 + u3 := by linear_combination ex26 - ex21
  have h16 : x27 = u0*x25 - u2*x25 := by linear_combination ex27 + (x25)*ex20
  have h17 : x28 = -u1*x25 + u3*x25 := by linear_combination ex28 + (x25)*h15
  have h18 : x41 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex41 + (x27)*h16 + (u0*x25 - u2*x25)*h16
  have h19 : x42 = -2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex42 + (x28)*h17 + (-u1*x25 + u3*x25)*h17
  have h20 : x43 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + 2*u1*u3*x25^(2:ℕ) - u1^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) - u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex43 + h18 - h19
  have h21 : x46 = 2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex46 - h20
  have h22 : x52 = 2*u0*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u3*u5*x25^(2:ℕ) + u1^(2:ℕ)*u5*x25^(2:ℕ) - u2^(2:ℕ)*u5*x25^(2:ℕ) + u3^(2:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex52 + (u5)*h21
  have h23 : x44 = -u0*u1*x25^(2:ℕ) + u0*u3*x25^(2:ℕ) + u1*u2*x25^(2:ℕ) - u2*u3*x25^(2:ℕ) := by linear_combination ex44 + (x28)*h16 + (u0*x25 - u2*x25)*h17
  have h24 : x45 = -2*u0*u1*x25^(2:ℕ) + 2*u0*u3*x25^(2:ℕ) + 2*u1*u2*x25^(2:ℕ) - 2*u2*u3*x25^(2:ℕ) := by linear_combination ex45 + h23 + h23
  have h25 : x47 = 2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ) := by linear_combination ex47 - h24
  have h26 : x53 = 2*u0*u1*u4*x25^(2:ℕ) - 2*u0*u3*u4*x25^(2:ℕ) - 2*u1*u2*u4*x25^(2:ℕ) + 2*u2*u3*u4*x25^(2:ℕ) := by linear_combination ex53 + (u4)*h25
  have h27 : x54 = 2*u0*u1*u4*x25^(2:ℕ) + 2*u0*u2*u5*x25^(2:ℕ) - 2*u0*u3*u4*x25^(2:ℕ) - u0^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u2*u4*x25^(2:ℕ) - 2*u1*u3*u5*x25^(2:ℕ) + u1^(2:ℕ)*u5*x25^(2:ℕ) + 2*u2*u3*u4*x25^(2:ℕ) - u2^(2:ℕ)*u5*x25^(2:ℕ) + u3^(2:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex54 + h22 + h26
  have h28 : x56 = -4*u0*u2*x25^(2:ℕ) + 2*u0^(2:ℕ)*x25^(2:ℕ) + 4*u1*u3*x25^(2:ℕ) - 2*u1^(2:ℕ)*x25^(2:ℕ) + 2*u2^(2:ℕ)*x25^(2:ℕ) - 2*u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex56 + (x55)*h21 + (2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ))*ex55
  have h29 : x57 = -4*u0*u1*x25^(2:ℕ) + 4*u0*u3*x25^(2:ℕ) + 4*u1*u2*x25^(2:ℕ) - 4*u2*u3*x25^(2:ℕ) := by linear_combination ex57 + (x55)*h25 + (2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ))*ex55
  have h30 : x58 = 4*u0*u1*u3*x25^(3:ℕ) - 2*u0*u1^(2:ℕ)*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*x25^(3:ℕ) - 2*u0*u3^(2:ℕ)*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*x25^(3:ℕ) + 2*u0^(3:ℕ)*x25^(3:ℕ) - 4*u1*u2*u3*x25^(3:ℕ) + 2*u1^(2:ℕ)*u2*x25^(3:ℕ) + 2*u2*u3^(2:ℕ)*x25^(3:ℕ) - 2*u2^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex58 + (x56)*h16 + (u0*x25 - u2*x25)*h28
  have h31 : x59 = -8*u0*u1*u3*x25^(3:ℕ) + 4*u0*u1^(2:ℕ)*x25^(3:ℕ) + 4*u0*u3^(2:ℕ)*x25^(3:ℕ) + 8*u1*u2*u3*x25^(3:ℕ) - 4*u1^(2:ℕ)*u2*x25^(3:ℕ) - 4*u2*u3^(2:ℕ)*x25^(3:ℕ) := by linear_combination ex59 + (x57)*h17 + (-u1*x25 + u3*x25)*h29
  have h32 : x60 = 12*u0*u1*u3*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*x25^(3:ℕ) + 2*u0^(3:ℕ)*x25^(3:ℕ) - 12*u1*u2*u3*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*x25^(3:ℕ) - 2*u2^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex60 + h30 - h31
  have h33 : x61 = 4*u0*u1*u2*x25^(3:ℕ) - 4*u0*u2*u3*x25^(3:ℕ) - 2*u0^(2:ℕ)*u1*x25^(3:ℕ) + 2*u0^(2:ℕ)*u3*x25^(3:ℕ) - 2*u1*u2^(2:ℕ)*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*x25^(3:ℕ) + 2*u1^(3:ℕ)*x25^(3:ℕ) + 2*u2^(2:ℕ)*u3*x25^(3:ℕ) - 2*u3^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex61 + (x56)*h17 + (-u1*x25 + u3*x25)*h28
  have h34 : x62 = 8*u0*u1*u2*x25^(3:ℕ) - 8*u0*u2*u3*x25^(3:ℕ) - 4*u0^(2:ℕ)*u1*x25^(3:ℕ) + 4*u0^(2:ℕ)*u3*x25^(3:ℕ) - 4*u1*u2^(2:ℕ)*x25^(3:ℕ) + 4*u2^(2:ℕ)*u3*x25^(3:ℕ) := by linear_combination ex62 + (x57)*h16 + (u0*x25 - u2*x25)*h29
  have h35 : x63 = 12*u0*u1*u2*x25^(3:ℕ) - 12*u0*u2*u3*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*x25^(3:ℕ) + 6*u0^(2:ℕ)*u3*x25^(3:ℕ) - 6*u1*u2^(2:ℕ)*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*x25^(3:ℕ) + 2*u1^(3:ℕ)*x25^(3:ℕ) + 6*u2^(2:ℕ)*u3*x25^(3:ℕ) - 2*u3^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex63 + h33 + h34
  have h36 : x64 = 12*u0*u1*u3*u4*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u4*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u4*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u4*x25^(3:ℕ) + 2*u0^(3:ℕ)*u4*x25^(3:ℕ) - 12*u1*u2*u3*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u4*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) - 2*u2^(3:ℕ)*u4*x25^(3:ℕ) := by linear_combination ex64 + (u4)*h32
  have h37 : x65 = 12*u0*u1*u2*u5*x25^(3:ℕ) - 12*u0*u2*u3*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*u5*x25^(3:ℕ) + 6*u0^(2:ℕ)*u3*u5*x25^(3:ℕ) - 6*u1*u2^(2:ℕ)*u5*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*u5*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*u5*x25^(3:ℕ) + 2*u1^(3:ℕ)*u5*x25^(3:ℕ) + 6*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u3^(3:ℕ)*u5*x25^(3:ℕ) := by linear_combination ex65 + (u5)*h35
  have h38 : x66 = -12*u0*u1*u2*u5*x25^(3:ℕ) + 12*u0*u1*u3*u4*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u4*x25^(3:ℕ) + 12*u0*u2*u3*u5*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u4*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u4*x25^(3:ℕ) + 6*u0^(2:ℕ)*u1*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u3*u5*x25^(3:ℕ) + 2*u0^(3:ℕ)*u4*x25^(3:ℕ) - 12*u1*u2*u3*u4*x25^(3:ℕ) + 6*u1*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u1*u3^(2:ℕ)*u5*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u1^(3:ℕ)*u5*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) - 6*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u2^(3:ℕ)*u4*x25^(3:ℕ) + 2*u3^(3:ℕ)*u5*x25^(3:ℕ) := by linear_combination ex66 + h36 - h37
  have h39 : x67 = 12*u0*u1*u3*u5*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u5*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u5*x25^(3:ℕ) + 2*u0^(3:ℕ)*u5*x25^(3:ℕ) - 12*u1*u2*u3*u5*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u5*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) - 2*u2^(3:ℕ)*u5*x25^(3:ℕ) := by linear_combination ex67 + (u5)*h32
  have h40 : x68 = 12*u0*u1*u2*u4*x25^(3:ℕ) - 12*u0*u2*u3*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*u4*x25^(3:ℕ) + 6*u0^(2:ℕ)*u3*u4*x25^(3:ℕ) - 6*u1*u2^(2:ℕ)*u4*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*u4*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*u4*x25^(3:ℕ) + 2*u1^(3:ℕ)*u4*x25^(3:ℕ) + 6*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) - 2*u3^(3:ℕ)*u4*x25^(3:ℕ) := by linear_combination ex68 + (u4)*h35
  have h41 : x69 = 12*u0*u1*u2*u4*x25^(3:ℕ) + 12*u0*u1*u3*u5*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u5*x25^(3:ℕ) - 12*u0*u2*u3*u4*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u5*x25^(3:ℕ) + 6*u0^(2:ℕ)*u3*u4*x25^(3:ℕ) + 2*u0^(3:ℕ)*u5*x25^(3:ℕ) - 12*u1*u2*u3*u5*x25^(3:ℕ) - 6*u1*u2^(2:ℕ)*u4*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u5*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*u4*x25^(3:ℕ) + 2*u1^(3:ℕ)*u4*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) + 6*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) - 2*u2^(3:ℕ)*u5*x25^(3:ℕ) - 2*u3^(3:ℕ)*u4*x25^(3:ℕ) := by linear_combination ex69 + h39 + h40
  have h42 : y2 = -24*u0*u1*u2*u3*u5*x25^(3:ℕ) - 18*u0*u1*u2^(2:ℕ)*u4*x25^(3:ℕ) + 6*u0*u1*u3^(2:ℕ)*u4*x25^(3:ℕ) + 12*u0*u1^(2:ℕ)*u2*u5*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u3*u4*x25^(3:ℕ) + 2*u0*u1^(3:ℕ)*u4*x25^(3:ℕ) + 12*u0*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) + 18*u0*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) - 8*u0*u2^(3:ℕ)*u5*x25^(3:ℕ) - 2*u0*u3^(3:ℕ)*u4*x25^(3:ℕ) + 18*u0^(2:ℕ)*u1*u2*u4*x25^(3:ℕ) + 12*u0^(2:ℕ)*u1*u3*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1^(2:ℕ)*u5*x25^(3:ℕ) - 18*u0^(2:ℕ)*u2*u3*u4*x25^(3:ℕ) + 12*u0^(2:ℕ)*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u3^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0^(3:ℕ)*u1*u4*x25^(3:ℕ) - 8*u0^(3:ℕ)*u2*u5*x25^(3:ℕ) + 6*u0^(3:ℕ)*u3*u4*x25^(3:ℕ) + 2*u0^(4:ℕ)*u5*x25^(3:ℕ) - 6*u1*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) + 12*u1*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) + 6*u1*u2^(3:ℕ)*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u3*u4*x25^(3:ℕ) - 6*u1^(2:ℕ)*u2^(2:ℕ)*u5*x25^(3:ℕ) - 2*u1^(3:ℕ)*u2*u4*x25^(3:ℕ) + 2*u2*u3^(3:ℕ)*u4*x25^(3:ℕ) - 6*u2^(2:ℕ)*u3^(2:ℕ)*u5*x25^(3:ℕ) - 6*u2^(3:ℕ)*u3*u4*x25^(3:ℕ) + 2*u2^(4:ℕ)*u5*x25^(3:ℕ) := by linear_combination ey2 + (y0)*h41 + (12*u0*u1*u2*u4*x25^(3:ℕ) + 12*u0*u1*u3*u5*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u5*x25^(3:ℕ) - 12*u0*u2*u3*u4*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u5*x25^(3:ℕ) + 6*u0^(2:ℕ)*u3*u4*x25^(3:ℕ) + 2*u0^(3:ℕ)*u5*x25^(3:ℕ) - 12*u1*u2*u3*u5*x25^(3:ℕ) - 6*u1*u2^(2:ℕ)*u4*x25^(3:ℕ) + 6*u1*u3^(2:ℕ)*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u5*x25^(3:ℕ) - 6*u1^(2:ℕ)*u3*u4*x25^(3:ℕ) + 2*u1^(3:ℕ)*u4*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) + 6*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) - 2*u2^(3:ℕ)*u5*x25^(3:ℕ) - 2*u3^(3:ℕ)*u4*x25^(3:ℕ))*ey0
  have h43 : y3 = 24*u0*u1*u2*u3*u5*x25^(3:ℕ) + 6*u0*u1*u2^(2:ℕ)*u4*x25^(3:ℕ) - 18*u0*u1*u3^(2:ℕ)*u4*x25^(3:ℕ) - 12*u0*u1^(2:ℕ)*u2*u5*x25^(3:ℕ) + 18*u0*u1^(2:ℕ)*u3*u4*x25^(3:ℕ) - 6*u0*u1^(3:ℕ)*u4*x25^(3:ℕ) - 12*u0*u2*u3^(2:ℕ)*u5*x25^(3:ℕ) - 6*u0*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) + 6*u0*u3^(3:ℕ)*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u1*u2*u4*x25^(3:ℕ) - 12*u0^(2:ℕ)*u1*u3*u5*x25^(3:ℕ) + 6*u0^(2:ℕ)*u1^(2:ℕ)*u5*x25^(3:ℕ) + 6*u0^(2:ℕ)*u2*u3*u4*x25^(3:ℕ) + 6*u0^(2:ℕ)*u3^(2:ℕ)*u5*x25^(3:ℕ) + 2*u0^(3:ℕ)*u1*u4*x25^(3:ℕ) - 2*u0^(3:ℕ)*u3*u4*x25^(3:ℕ) + 18*u1*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) - 12*u1*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u1*u2^(3:ℕ)*u4*x25^(3:ℕ) + 8*u1*u3^(3:ℕ)*u5*x25^(3:ℕ) - 18*u1^(2:ℕ)*u2*u3*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2^(2:ℕ)*u5*x25^(3:ℕ) - 12*u1^(2:ℕ)*u3^(2:ℕ)*u5*x25^(3:ℕ) + 6*u1^(3:ℕ)*u2*u4*x25^(3:ℕ) + 8*u1^(3:ℕ)*u3*u5*x25^(3:ℕ) - 2*u1^(4:ℕ)*u5*x25^(3:ℕ) - 6*u2*u3^(3:ℕ)*u4*x25^(3:ℕ) + 6*u2^(2:ℕ)*u3^(2:ℕ)*u5*x25^(3:ℕ) + 2*u2^(3:ℕ)*u3*u4*x25^(3:ℕ) - 2*u3^(4:ℕ)*u5*x25^(3:ℕ) := by linear_combination ey3 + (y1)*h38 + (-12*u0*u1*u2*u5*x25^(3:ℕ) + 12*u0*u1*u3*u4*x25^(3:ℕ) - 6*u0*u1^(2:ℕ)*u4*x25^(3:ℕ) + 12*u0*u2*u3*u5*x25^(3:ℕ) + 6*u0*u2^(2:ℕ)*u4*x25^(3:ℕ) - 6*u0*u3^(2:ℕ)*u4*x25^(3:ℕ) + 6*u0^(2:ℕ)*u1*u5*x25^(3:ℕ) - 6*u0^(2:ℕ)*u2*u4*x25^(3:ℕ) - 6*u0^(2:ℕ)*u3*u5*x25^(3:ℕ) + 2*u0^(3:ℕ)*u4*x25^(3:ℕ) - 12*u1*u2*u3*u4*x25^(3:ℕ) + 6*u1*u2^(2:ℕ)*u5*x25^(3:ℕ) - 6*u1*u3^(2:ℕ)*u5*x25^(3:ℕ) + 6*u1^(2:ℕ)*u2*u4*x25^(3:ℕ) + 6*u1^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u1^(3:ℕ)*u5*x25^(3:ℕ) + 6*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) - 6*u2^(2:ℕ)*u3*u5*x25^(3:ℕ) - 2*u2^(3:ℕ)*u4*x25^(3:ℕ) + 2*u3^(3:ℕ)*u5*x25^(3:ℕ))*ey1
  have h44 : y4 = -12*u0*u1*u2^(2:ℕ)*u4*x25^(3:ℕ) - 12*u0*u1*u3^(2:ℕ)*u4*x25^(3:ℕ) + 12*u0*u1^(2:ℕ)*u3*u4*x25^(3:ℕ) - 4*u0*u1^(3:ℕ)*u4*x25^(3:ℕ) + 12*u0*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) - 8*u0*u2^(3:ℕ)*u5*x25^(3:ℕ) + 4*u0*u3^(3:ℕ)*u4*x25^(3:ℕ) + 12*u0^(2:ℕ)*u1*u2*u4*x25^(3:ℕ) - 12*u0^(2:ℕ)*u2*u3*u4*x25^(3:ℕ) + 12*u0^(2:ℕ)*u2^(2:ℕ)*u5*x25^(3:ℕ) - 4*u0^(3:ℕ)*u1*u4*x25^(3:ℕ) - 8*u0^(3:ℕ)*u2*u5*x25^(3:ℕ) + 4*u0^(3:ℕ)*u3*u4*x25^(3:ℕ) + 2*u0^(4:ℕ)*u5*x25^(3:ℕ) + 12*u1*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) + 4*u1*u2^(3:ℕ)*u4*x25^(3:ℕ) + 8*u1*u3^(3:ℕ)*u5*x25^(3:ℕ) - 12*u1^(2:ℕ)*u2*u3*u4*x25^(3:ℕ) - 12*u1^(2:ℕ)*u3^(2:ℕ)*u5*x25^(3:ℕ) + 4*u1^(3:ℕ)*u2*u4*x25^(3:ℕ) + 8*u1^(3:ℕ)*u3*u5*x25^(3:ℕ) - 2*u1^(4:ℕ)*u5*x25^(3:ℕ) - 4*u2*u3^(3:ℕ)*u4*x25^(3:ℕ) - 4*u2^(3:ℕ)*u3*u4*x25^(3:ℕ) + 2*u2^(4:ℕ)*u5*x25^(3:ℕ) - 2*u3^(4:ℕ)*u5*x25^(3:ℕ) := by linear_combination ey4 + h42 + h43
  have h45 : y6 = -4*u0*u1*u4*x25^(2:ℕ) - 4*u0*u2*u5*x25^(2:ℕ) + 4*u0*u3*u4*x25^(2:ℕ) + 2*u0^(2:ℕ)*u5*x25^(2:ℕ) + 4*u1*u2*u4*x25^(2:ℕ) + 4*u1*u3*u5*x25^(2:ℕ) - 2*u1^(2:ℕ)*u5*x25^(2:ℕ) - 4*u2*u3*u4*x25^(2:ℕ) + 2*u2^(2:ℕ)*u5*x25^(2:ℕ) - 2*u3^(2:ℕ)*u5*x25^(2:ℕ) := by linear_combination ey6 + (y5)*h27 + (2*u0*u1*u4*x25^(2:ℕ) + 2*u0*u2*u5*x25^(2:ℕ) - 2*u0*u3*u4*x25^(2:ℕ) - u0^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u2*u4*x25^(2:ℕ) - 2*u1*u3*u5*x25^(2:ℕ) + u1^(2:ℕ)*u5*x25^(2:ℕ) + 2*u2*u3*u4*x25^(2:ℕ) - u2^(2:ℕ)*u5*x25^(2:ℕ) + u3^(2:ℕ)*u5*x25^(2:ℕ))*ey5
  have h46 : (0:ℝ) < u0 := by linear_combination h0
  have h47 : (0:ℝ) < u0 - u2 := by linear_combination 5/6*h0 + h5 + 1/6*h46
  have h48 : (0:ℝ) < x20 := by linear_combination h47 - ex20
  have h49 : (0:ℝ) < x22 := by linear_combination (mul_pos h48 h48) - ex22
  have h50 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x21) - ex23
  have h53 : (0:ℝ) < x24 := by linear_combination h49 + h50 - ex24
  have h54 : (0:ℝ) < -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination h53 + h14
  have h55 : (-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h53.ne') + (-x25)*h14
  have h56 : u0*u2*x25^(2:ℕ) - 2*u0*u2^(3:ℕ)*x25^(3:ℕ) + 3*u0^(2:ℕ)*u2^(2:ℕ)*x25^(3:ℕ) - 1/2*u0^(2:ℕ)*x25^(2:ℕ) - 2*u0^(3:ℕ)*u2*x25^(3:ℕ) + 1/2*u0^(4:ℕ)*x25^(3:ℕ) - u1*u3*x25^(2:ℕ) + 2*u1*u3^(3:ℕ)*x25^(3:ℕ) - 3*u1^(2:ℕ)*u3^(2:ℕ)*x25^(3:ℕ) + 1/2*u1^(2:ℕ)*x25^(2:ℕ) + 2*u1^(3:ℕ)*u3*x25^(3:ℕ) - 1/2*u1^(4:ℕ)*x25^(3:ℕ) - 1/2*u2^(2:ℕ)*x25^(2:ℕ) + 1/2*u2^(4:ℕ)*x25^(3:ℕ) + 1/2*u3^(2:ℕ)*x25^(2:ℕ) - 1/2*u3^(4:ℕ)*x25^(3:ℕ) = 0 := zero_of_mul (pow_pos h54 3).ne' (by linear_combination ((-2*u0*u2^(3:ℕ) + 3*u0^(2:ℕ)*u2^(2:ℕ) - 2*u0^(3:ℕ)*u2 + 1/2*u0^(4:ℕ) + 2*u1*u3^(3:ℕ) - 3*u1^(2:ℕ)*u3^(2:ℕ) + 2*u1^(3:ℕ)*u3 - 1/2*u1^(4:ℕ) + 1/2*u2^(4:ℕ) - 1/2*u3^(4:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(2:ℕ)) + (u0*u2 - 1/2*u0^(2:ℕ) - u1*u3 + 1/2*u1^(2:ℕ) - 1/2*u2^(2:ℕ) + 1/2*u3^(2:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)))*h55)
  have h57 : u0*u1*u2^(2:ℕ)*x25^(3:ℕ) + u0*u1*u3^(2:ℕ)*x25^(3:ℕ) - 1/3*u0*u1*x25^(2:ℕ) - u0*u1^(2:ℕ)*u3*x25^(3:ℕ) + 1/3*u0*u1^(3:ℕ)*x25^(3:ℕ) - u0*u2^(2:ℕ)*u3*x25^(3:ℕ) + 1/3*u0*u3*x25^(2:ℕ) - 1/3*u0*u3^(3:ℕ)*x25^(3:ℕ) - u0^(2:ℕ)*u1*u2*x25^(3:ℕ) + u0^(2:ℕ)*u2*u3*x25^(3:ℕ) + 1/3*u0^(3:ℕ)*u1*x25^(3:ℕ) - 1/3*u0^(3:ℕ)*u3*x25^(3:ℕ) - u1*u2*u3^(2:ℕ)*x25^(3:ℕ) + 1/3*u1*u2*x25^(2:ℕ) - 1/3*u1*u2^(3:ℕ)*x25^(3:ℕ) + u1^(2:ℕ)*u2*u3*x25^(3:ℕ) - 1/3*u1^(3:ℕ)*u2*x25^(3:ℕ) - 1/3*u2*u3*x25^(2:ℕ) + 1/3*u2*u3^(3:ℕ)*x25^(3:ℕ) + 1/3*u2^(3:ℕ)*u3*x25^(3:ℕ) = 0 := zero_of_mul (pow_pos h54 3).ne' (by linear_combination ((u0*u1*u2^(2:ℕ) + u0*u1*u3^(2:ℕ) - u0*u1^(2:ℕ)*u3 + 1/3*u0*u1^(3:ℕ) - u0*u2^(2:ℕ)*u3 - 1/3*u0*u3^(3:ℕ) - u0^(2:ℕ)*u1*u2 + u0^(2:ℕ)*u2*u3 + 1/3*u0^(3:ℕ)*u1 - 1/3*u0^(3:ℕ)*u3 - u1*u2*u3^(2:ℕ) - 1/3*u1*u2^(3:ℕ) + u1^(2:ℕ)*u2*u3 - 1/3*u1^(3:ℕ)*u2 + 1/3*u2*u3^(3:ℕ) + 1/3*u2^(3:ℕ)*u3)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(2:ℕ)) + (-1/3*u0*u1 + 1/3*u0*u3 + 1/3*u1*u2 - 1/3*u2*u3)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)))*h55)
  have h58 : -12*u0*u1*u2^(2:ℕ)*u4*x25^(3:ℕ) - 12*u0*u1*u3^(2:ℕ)*u4*x25^(3:ℕ) + 4*u0*u1*u4*x25^(2:ℕ) + 12*u0*u1^(2:ℕ)*u3*u4*x25^(3:ℕ) - 4*u0*u1^(3:ℕ)*u4*x25^(3:ℕ) + 4*u0*u2*u5*x25^(2:ℕ) + 12*u0*u2^(2:ℕ)*u3*u4*x25^(3:ℕ) - 8*u0*u2^(3:ℕ)*u5*x25^(3:ℕ) - 4*u0*u3*u4*x25^(2:ℕ) + 4*u0*u3^(3:ℕ)*u4*x25^(3:ℕ) + 12*u0^(2:ℕ)*u1*u2*u4*x25^(3:ℕ) - 12*u0^(2:ℕ)*u2*u3*u4*x25^(3:ℕ) + 12*u0^(2:ℕ)*u2^(2:ℕ)*u5*x25^(3:ℕ) - 2*u0^(2:ℕ)*u5*x25^(2:ℕ) - 4*u0^(3:ℕ)*u1*u4*x25^(3:ℕ) - 8*u0^(3:ℕ)*u2*u5*x25^(3:ℕ) + 4*u0^(3:ℕ)*u3*u4*x25^(3:ℕ) + 2*u0^(4:ℕ)*u5*x25^(3:ℕ) + 12*u1*u2*u3^(2:ℕ)*u4*x25^(3:ℕ) - 4*u1*u2*u4*x25^(2:ℕ) + 4*u1*u2^(3:ℕ)*u4*x25^(3:ℕ) - 4*u1*u3*u5*x25^(2:ℕ) + 8*u1*u3^(3:ℕ)*u5*x25^(3:ℕ) - 12*u1^(2:ℕ)*u2*u3*u4*x25^(3:ℕ) - 12*u1^(2:ℕ)*u3^(2:ℕ)*u5*x25^(3:ℕ) + 2*u1^(2:ℕ)*u5*x25^(2:ℕ) + 4*u1^(3:ℕ)*u2*u4*x25^(3:ℕ) + 8*u1^(3:ℕ)*u3*u5*x25^(3:ℕ) - 2*u1^(4:ℕ)*u5*x25^(3:ℕ) + 4*u2*u3*u4*x25^(2:ℕ) - 4*u2*u3^(3:ℕ)*u4*x25^(3:ℕ) - 2*u2^(2:ℕ)*u5*x25^(2:ℕ) - 4*u2^(3:ℕ)*u3*u4*x25^(3:ℕ) + 2*u2^(4:ℕ)*u5*x25^(3:ℕ) + 2*u3^(2:ℕ)*u5*x25^(2:ℕ) - 2*u3^(4:ℕ)*u5*x25^(3:ℕ) = 0 := by linear_combination (4*u5)*h56 + (-12*u4)*h57
  have h59 : y4 = y6 := by linear_combination h44 - h45 + h58
  exact h59

/-- phi second derivative imaginary -/
def Fact5 (s u n : Nat → ℝ) : Prop := (((n 5) * ((u 0) - (u 2))) + ((n 4) * ((u 1) - (u 3)))) = ((n 3) * (-2:ℝ))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 0 10 rfl rfl), ← (Graph.input wf s u 2 12 rfl rfl), ← (Graph.input wf s u 1 11 rfl rfl), ← (Graph.input wf s u 3 13 rfl rfl)]
  exact core5 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 111) (g.valR s u 116) _ _ _ _ _ (-2:ℝ) _ (Graph.row wf s u 0 20 (.bin .sub 10 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .sub 11 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 4 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 5 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 6 26 (.una .neg 21) rfl rfl) (Graph.row wf s u 7 27 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 8 28 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 21 41 (.bin .mul 27 27) rfl rfl) (Graph.row wf s u 22 42 (.bin .mul 28 28) rfl rfl) (Graph.row wf s u 23 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 24 44 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 25 45 (.bin .add 44 44) rfl rfl) (Graph.row wf s u 26 46 (.una .neg 43) rfl rfl) (Graph.row wf s u 27 47 (.una .neg 45) rfl rfl) (Graph.row wf s u 32 52 (.bin .mul 15 46) rfl rfl) (Graph.row wf s u 33 53 (.bin .mul 14 47) rfl rfl) (Graph.row wf s u 34 54 (.bin .add 52 53) rfl rfl) (Graph.row wf s u 35 55 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 36 56 (.bin .mul 46 55) rfl rfl) (Graph.row wf s u 37 57 (.bin .mul 47 55) rfl rfl) (Graph.row wf s u 38 58 (.bin .mul 27 56) rfl rfl) (Graph.row wf s u 39 59 (.bin .mul 28 57) rfl rfl) (Graph.row wf s u 40 60 (.bin .sub 58 59) rfl rfl) (Graph.row wf s u 41 61 (.bin .mul 28 56) rfl rfl) (Graph.row wf s u 42 62 (.bin .mul 27 57) rfl rfl) (Graph.row wf s u 43 63 (.bin .add 61 62) rfl rfl) (Graph.row wf s u 44 64 (.bin .mul 14 60) rfl rfl) (Graph.row wf s u 45 65 (.bin .mul 15 63) rfl rfl) (Graph.row wf s u 46 66 (.bin .sub 64 65) rfl rfl) (Graph.row wf s u 47 67 (.bin .mul 15 60) rfl rfl) (Graph.row wf s u 48 68 (.bin .mul 14 63) rfl rfl) (Graph.row wf s u 49 69 (.bin .add 67 68) rfl rfl) (Graph.row wf s u 91 111 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 96 116 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (h.get 0 ⟨.ge, 10, 111⟩ rfl) (h.get 5 ⟨.le, 12, 116⟩ rfl) rfl rfl rfl rfl rfl (by norm_num) rfl

theorem core6 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x111 x116 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex20 : x20 = (u0 - u2))
    (ex21 : x21 = (u1 - u3))
    (ex22 : x22 = (x20 * x20))
    (ex23 : x23 = (x21 * x21))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (-x21))
    (ex27 : x27 = (x20 * x25))
    (ex28 : x28 = (x25 * x26))
    (ex29 : x29 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex30 : x30 = (u8 * x29))
    (ex31 : x31 = (u0 * x30))
    (ex32 : x32 = (u4 * x27))
    (ex33 : x33 = (u5 * x28))
    (ex34 : x34 = (x32 - x33))
    (ex35 : x35 = (x31 + x34))
    (ex36 : x36 = (u1 * x30))
    (ex37 : x37 = (u5 * x27))
    (ex38 : x38 = (u4 * x28))
    (ex39 : x39 = (x37 + x38))
    (ex40 : x40 = (x36 + x39))
    (ex41 : x41 = (x27 * x27))
    (ex42 : x42 = (x28 * x28))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x27 * x28))
    (ex45 : x45 = (x44 + x44))
    (ex46 : x46 = (-x43))
    (ex47 : x47 = (-x45))
    (ex70 : x70 = (-u3))
    (ex71 : x71 = (u2 * u4))
    (ex72 : x72 = (u5 * x70))
    (ex73 : x73 = (x71 - x72))
    (ex74 : x74 = (u2 * u5))
    (ex75 : x75 = (u4 * x70))
    (ex76 : x76 = (x74 + x75))
    (ex77 : x77 = (-u9))
    (ex78 : x78 = (u0 * x77))
    (ex79 : x79 = (u6 * x27))
    (ex80 : x80 = (u7 * x28))
    (ex81 : x81 = (x79 - x80))
    (ex82 : x82 = (x78 + x81))
    (ex83 : x83 = (x46 * x73))
    (ex84 : x84 = (x47 * x76))
    (ex85 : x85 = (x83 - x84))
    (ex86 : x86 = (x82 - x85))
    (ex87 : x87 = (u1 * x77))
    (ex88 : x88 = (u7 * x27))
    (ex89 : x89 = (u6 * x28))
    (ex90 : x90 = (x88 + x89))
    (ex91 : x91 = (x87 + x90))
    (ex92 : x92 = (x46 * x76))
    (ex93 : x93 = (x47 * x73))
    (ex94 : x94 = (x92 + x93))
    (ex95 : x95 = (x91 - x94))
    (ex111 : x111 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex116 : x116 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x111 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x116 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u2))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = (u0 * u9))
    (ey3 : y3 = (x86 + y2))
    (ey4 : y4 = (u1 * u9))
    (ey5 : y5 = (x95 + y4))
    (ey6 : y6 = (y0 * y3))
    (ey7 : y7 = (y1 * y5))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey10 : y10 = (u0 * u8))
    (ey11 : y11 = (y9 * y10))
    (ey12 : y12 = (x35 - y11))
    (ey13 : y13 = (u1 * u8))
    (ey14 : y14 = (y9 * y13))
    (ey15 : y15 = (x40 - y14))
    (ey16 : y16 = (u2 * y12))
    (ey17 : y17 = (u6 + y16))
    (ey18 : y18 = (u3 * y15))
    (ey19 : y19 = (y17 + y18))
    : y8 = y19 := by
  have h0 : (0:ℝ) ≤ -3/4 + u0 := by linear_combination g0 - ex111
  have h5 : (0:ℝ) ≤ 5/8 - u2 := by linear_combination g5 + ex116
  have h20 : x22 = -2*u0*u2 + u0^(2:ℕ) + u2^(2:ℕ) := by linear_combination ex22 + (x20)*ex20 + (u0 - u2)*ex20
  have h21 : x23 = -2*u1*u3 + u1^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x21)*ex21 + (u1 - u3)*ex21
  have h22 : x24 = -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex24 + h20 + h21
  have h23 : x26 = -u1 + u3 := by linear_combination ex26 - ex21
  have h24 : x27 = u0*x25 - u2*x25 := by linear_combination ex27 + (x25)*ex20
  have h25 : x28 = -u1*x25 + u3*x25 := by linear_combination ex28 + (x25)*h23
  have h26 : x32 = u0*u4*x25 - u2*u4*x25 := by linear_combination ex32 + (u4)*h24
  have h27 : x33 = -u1*u5*x25 + u3*u5*x25 := by linear_combination ex33 + (u5)*h25
  have h28 : x34 = u0*u4*x25 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ex34 + h26 - h27
  have h29 : x30 = 1/2*u8 := by linear_combination ex30 + (u8)*ex29
  have h30 : x31 = 1/2*u0*u8 := by linear_combination ex31 + (u0)*h29
  have h31 : x35 = u0*u4*x25 + 1/2*u0*u8 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ex35 + h30 + h28
  have h32 : x37 = u0*u5*x25 - u2*u5*x25 := by linear_combination ex37 + (u5)*h24
  have h33 : x38 = -u1*u4*x25 + u3*u4*x25 := by linear_combination ex38 + (u4)*h25
  have h34 : x39 = u0*u5*x25 - u1*u4*x25 - u2*u5*x25 + u3*u4*x25 := by linear_combination ex39 + h32 + h33
  have h35 : x36 = 1/2*u1*u8 := by linear_combination ex36 + (u1)*h29
  have h36 : x40 = u0*u5*x25 - u1*u4*x25 + 1/2*u1*u8 - u2*u5*x25 + u3*u4*x25 := by linear_combination ex40 + h35 + h34
  have h37 : x41 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex41 + (x27)*h24 + (u0*x25 - u2*x25)*h24
  have h38 : x42 = -2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex42 + (x28)*h25 + (-u1*x25 + u3*x25)*h25
  have h39 : x43 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + 2*u1*u3*x25^(2:ℕ) - u1^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) - u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex43 + h37 - h38
  have h40 : x44 = -u0*u1*x25^(2:ℕ) + u0*u3*x25^(2:ℕ) + u1*u2*x25^(2:ℕ) - u2*u3*x25^(2:ℕ) := by linear_combination ex44 + (x28)*h24 + (u0*x25 - u2*x25)*h25
  have h41 : x45 = -2*u0*u1*x25^(2:ℕ) + 2*u0*u3*x25^(2:ℕ) + 2*u1*u2*x25^(2:ℕ) - 2*u2*u3*x25^(2:ℕ) := by linear_combination ex45 + h40 + h40
  have h42 : x46 = 2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex46 - h39
  have h43 : x47 = 2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ) := by linear_combination ex47 - h41
  have h44 : x72 = -u3*u5 := by linear_combination ex72 + (u5)*ex70
  have h45 : x73 = u2*u4 + u3*u5 := by linear_combination ex73 + ex71 - h44
  have h46 : x75 = -u3*u4 := by linear_combination ex75 + (u4)*ex70
  have h47 : x76 = u2*u5 - u3*u4 := by linear_combination ex76 + ex74 + h46
  have h48 : x78 = -u0*u9 := by linear_combination ex78 + (u0)*ex77
  have h49 : x79 = u0*u6*x25 - u2*u6*x25 := by linear_combination ex79 + (u6)*h24
  have h50 : x80 = -u1*u7*x25 + u3*u7*x25 := by linear_combination ex80 + (u7)*h25
  have h51 : x81 = u0*u6*x25 + u1*u7*x25 - u2*u6*x25 - u3*u7*x25 := by linear_combination ex81 + h49 - h50
  have h52 : x82 = u0*u6*x25 - u0*u9 + u1*u7*x25 - u2*u6*x25 - u3*u7*x25 := by linear_combination ex82 + h48 + h51
  have h53 : x83 = 2*u0*u2*u3*u5*x25^(2:ℕ) + 2*u0*u2^(2:ℕ)*u4*x25^(2:ℕ) - u0^(2:ℕ)*u2*u4*x25^(2:ℕ) - u0^(2:ℕ)*u3*u5*x25^(2:ℕ) - 2*u1*u2*u3*u4*x25^(2:ℕ) - 2*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1^(2:ℕ)*u2*u4*x25^(2:ℕ) + u1^(2:ℕ)*u3*u5*x25^(2:ℕ) + u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - u2^(2:ℕ)*u3*u5*x25^(2:ℕ) - u2^(3:ℕ)*u4*x25^(2:ℕ) + u3^(3:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex83 + (x73)*h42 + (2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ))*h45
  have h54 : x84 = 2*u0*u1*u2*u5*x25^(2:ℕ) - 2*u0*u1*u3*u4*x25^(2:ℕ) - 2*u0*u2*u3*u5*x25^(2:ℕ) + 2*u0*u3^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u3*u4*x25^(2:ℕ) - 2*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) - 2*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) + 2*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) := by linear_combination ex84 + (x76)*h43 + (2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ))*h47
  have h55 : x85 = -2*u0*u1*u2*u5*x25^(2:ℕ) + 2*u0*u1*u3*u4*x25^(2:ℕ) + 4*u0*u2*u3*u5*x25^(2:ℕ) + 2*u0*u2^(2:ℕ)*u4*x25^(2:ℕ) - 2*u0*u3^(2:ℕ)*u4*x25^(2:ℕ) - u0^(2:ℕ)*u2*u4*x25^(2:ℕ) - u0^(2:ℕ)*u3*u5*x25^(2:ℕ) - 4*u1*u2*u3*u4*x25^(2:ℕ) + 2*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1^(2:ℕ)*u2*u4*x25^(2:ℕ) + u1^(2:ℕ)*u3*u5*x25^(2:ℕ) + 3*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - 3*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) - u2^(3:ℕ)*u4*x25^(2:ℕ) + u3^(3:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex85 + h53 - h54
  have h56 : x86 = 2*u0*u1*u2*u5*x25^(2:ℕ) - 2*u0*u1*u3*u4*x25^(2:ℕ) - 4*u0*u2*u3*u5*x25^(2:ℕ) - 2*u0*u2^(2:ℕ)*u4*x25^(2:ℕ) + 2*u0*u3^(2:ℕ)*u4*x25^(2:ℕ) + u0*u6*x25 - u0*u9 + u0^(2:ℕ)*u2*u4*x25^(2:ℕ) + u0^(2:ℕ)*u3*u5*x25^(2:ℕ) + 4*u1*u2*u3*u4*x25^(2:ℕ) - 2*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) + 2*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1*u7*x25 - u1^(2:ℕ)*u2*u4*x25^(2:ℕ) - u1^(2:ℕ)*u3*u5*x25^(2:ℕ) - 3*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - u2*u6*x25 + 3*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) + u2^(3:ℕ)*u4*x25^(2:ℕ) - u3*u7*x25 - u3^(3:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex86 + h52 - h55
  have h57 : x87 = -u1*u9 := by linear_combination ex87 + (u1)*ex77
  have h58 : x88 = u0*u7*x25 - u2*u7*x25 := by linear_combination ex88 + (u7)*h24
  have h59 : x89 = -u1*u6*x25 + u3*u6*x25 := by linear_combination ex89 + (u6)*h25
  have h60 : x90 = u0*u7*x25 - u1*u6*x25 - u2*u7*x25 + u3*u6*x25 := by linear_combination ex90 + h58 + h59
  have h61 : x91 = u0*u7*x25 - u1*u6*x25 - u1*u9 - u2*u7*x25 + u3*u6*x25 := by linear_combination ex91 + h57 + h60
  have h62 : x92 = -2*u0*u2*u3*u4*x25^(2:ℕ) + 2*u0*u2^(2:ℕ)*u5*x25^(2:ℕ) - u0^(2:ℕ)*u2*u5*x25^(2:ℕ) + u0^(2:ℕ)*u3*u4*x25^(2:ℕ) - 2*u1*u2*u3*u5*x25^(2:ℕ) + 2*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) + u1^(2:ℕ)*u2*u5*x25^(2:ℕ) - u1^(2:ℕ)*u3*u4*x25^(2:ℕ) + u2*u3^(2:ℕ)*u5*x25^(2:ℕ) + u2^(2:ℕ)*u3*u4*x25^(2:ℕ) - u2^(3:ℕ)*u5*x25^(2:ℕ) - u3^(3:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex92 + (x76)*h42 + (2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ))*h47
  have h63 : x93 = 2*u0*u1*u2*u4*x25^(2:ℕ) + 2*u0*u1*u3*u5*x25^(2:ℕ) - 2*u0*u2*u3*u4*x25^(2:ℕ) - 2*u0*u3^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u2*u3*u5*x25^(2:ℕ) - 2*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) + 2*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) + 2*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) := by linear_combination ex93 + (x73)*h43 + (2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ))*h45
  have h64 : x94 = 2*u0*u1*u2*u4*x25^(2:ℕ) + 2*u0*u1*u3*u5*x25^(2:ℕ) - 4*u0*u2*u3*u4*x25^(2:ℕ) + 2*u0*u2^(2:ℕ)*u5*x25^(2:ℕ) - 2*u0*u3^(2:ℕ)*u5*x25^(2:ℕ) - u0^(2:ℕ)*u2*u5*x25^(2:ℕ) + u0^(2:ℕ)*u3*u4*x25^(2:ℕ) - 4*u1*u2*u3*u5*x25^(2:ℕ) - 2*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) + u1^(2:ℕ)*u2*u5*x25^(2:ℕ) - u1^(2:ℕ)*u3*u4*x25^(2:ℕ) + 3*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) + 3*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) - u2^(3:ℕ)*u5*x25^(2:ℕ) - u3^(3:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex94 + h62 + h63
  have h65 : x95 = -2*u0*u1*u2*u4*x25^(2:ℕ) - 2*u0*u1*u3*u5*x25^(2:ℕ) + 4*u0*u2*u3*u4*x25^(2:ℕ) - 2*u0*u2^(2:ℕ)*u5*x25^(2:ℕ) + 2*u0*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0*u7*x25 + u0^(2:ℕ)*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u3*u4*x25^(2:ℕ) + 4*u1*u2*u3*u5*x25^(2:ℕ) + 2*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) - 2*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) - u1*u6*x25 - u1*u9 - u1^(2:ℕ)*u2*u5*x25^(2:ℕ) + u1^(2:ℕ)*u3*u4*x25^(2:ℕ) - 3*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - u2*u7*x25 - 3*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + u2^(3:ℕ)*u5*x25^(2:ℕ) + u3*u6*x25 + u3^(3:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex95 + h61 - h64
  have h66 : y3 = 2*u0*u1*u2*u5*x25^(2:ℕ) - 2*u0*u1*u3*u4*x25^(2:ℕ) - 4*u0*u2*u3*u5*x25^(2:ℕ) - 2*u0*u2^(2:ℕ)*u4*x25^(2:ℕ) + 2*u0*u3^(2:ℕ)*u4*x25^(2:ℕ) + u0*u6*x25 + u0^(2:ℕ)*u2*u4*x25^(2:ℕ) + u0^(2:ℕ)*u3*u5*x25^(2:ℕ) + 4*u1*u2*u3*u4*x25^(2:ℕ) - 2*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) + 2*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1*u7*x25 - u1^(2:ℕ)*u2*u4*x25^(2:ℕ) - u1^(2:ℕ)*u3*u5*x25^(2:ℕ) - 3*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - u2*u6*x25 + 3*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) + u2^(3:ℕ)*u4*x25^(2:ℕ) - u3*u7*x25 - u3^(3:ℕ)*u5*x25^(2:ℕ) := by linear_combination ey3 + h56 + ey2
  have h67 : y5 = -2*u0*u1*u2*u4*x25^(2:ℕ) - 2*u0*u1*u3*u5*x25^(2:ℕ) + 4*u0*u2*u3*u4*x25^(2:ℕ) - 2*u0*u2^(2:ℕ)*u5*x25^(2:ℕ) + 2*u0*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0*u7*x25 + u0^(2:ℕ)*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u3*u4*x25^(2:ℕ) + 4*u1*u2*u3*u5*x25^(2:ℕ) + 2*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) - 2*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) - u1*u6*x25 - u1^(2:ℕ)*u2*u5*x25^(2:ℕ) + u1^(2:ℕ)*u3*u4*x25^(2:ℕ) - 3*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - u2*u7*x25 - 3*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + u2^(3:ℕ)*u5*x25^(2:ℕ) + u3*u6*x25 + u3^(3:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey5 + h65 + ey4
  have h68 : y6 = 6*u0*u1*u2*u3*u4*x25^(2:ℕ) - 4*u0*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) + 2*u0*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0*u1*u7*x25 - u0*u1^(2:ℕ)*u2*u4*x25^(2:ℕ) - u0*u1^(2:ℕ)*u3*u5*x25^(2:ℕ) - 5*u0*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - 2*u0*u2*u6*x25 + 7*u0*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) + 3*u0*u2^(3:ℕ)*u4*x25^(2:ℕ) - u0*u3*u7*x25 - u0*u3^(3:ℕ)*u5*x25^(2:ℕ) + 2*u0^(2:ℕ)*u1*u2*u5*x25^(2:ℕ) - 2*u0^(2:ℕ)*u1*u3*u4*x25^(2:ℕ) - 5*u0^(2:ℕ)*u2*u3*u5*x25^(2:ℕ) - 3*u0^(2:ℕ)*u2^(2:ℕ)*u4*x25^(2:ℕ) + 2*u0^(2:ℕ)*u3^(2:ℕ)*u4*x25^(2:ℕ) + u0^(2:ℕ)*u6*x25 + u0^(3:ℕ)*u2*u4*x25^(2:ℕ) + u0^(3:ℕ)*u3*u5*x25^(2:ℕ) - 2*u1*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - u1*u2*u7*x25 - 4*u1*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + 2*u1*u2^(3:ℕ)*u5*x25^(2:ℕ) + u1^(2:ℕ)*u2*u3*u5*x25^(2:ℕ) + u1^(2:ℕ)*u2^(2:ℕ)*u4*x25^(2:ℕ) + u2*u3*u7*x25 + u2*u3^(3:ℕ)*u5*x25^(2:ℕ) + 3*u2^(2:ℕ)*u3^(2:ℕ)*u4*x25^(2:ℕ) + u2^(2:ℕ)*u6*x25 - 3*u2^(3:ℕ)*u3*u5*x25^(2:ℕ) - u2^(4:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey6 + (y3)*ey0 + (u0 - u2)*h66
  have h69 : y7 = 6*u0*u1*u2*u3*u4*x25^(2:ℕ) - 2*u0*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) + 4*u0*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0*u1*u7*x25 - 2*u0*u1^(2:ℕ)*u2*u4*x25^(2:ℕ) - 2*u0*u1^(2:ℕ)*u3*u5*x25^(2:ℕ) - 4*u0*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) + 2*u0*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) - u0*u3*u7*x25 - 2*u0*u3^(3:ℕ)*u5*x25^(2:ℕ) + u0^(2:ℕ)*u1*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u1*u3*u4*x25^(2:ℕ) - u0^(2:ℕ)*u2*u3*u5*x25^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*u4*x25^(2:ℕ) - 7*u1*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - u1*u2*u7*x25 - 5*u1*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + u1*u2^(3:ℕ)*u5*x25^(2:ℕ) + 2*u1*u3*u6*x25 + 3*u1*u3^(3:ℕ)*u4*x25^(2:ℕ) + 5*u1^(2:ℕ)*u2*u3*u5*x25^(2:ℕ) + 2*u1^(2:ℕ)*u2^(2:ℕ)*u4*x25^(2:ℕ) - 3*u1^(2:ℕ)*u3^(2:ℕ)*u4*x25^(2:ℕ) - u1^(2:ℕ)*u6*x25 - u1^(3:ℕ)*u2*u5*x25^(2:ℕ) + u1^(3:ℕ)*u3*u4*x25^(2:ℕ) + u2*u3*u7*x25 + 3*u2*u3^(3:ℕ)*u5*x25^(2:ℕ) + 3*u2^(2:ℕ)*u3^(2:ℕ)*u4*x25^(2:ℕ) - u2^(3:ℕ)*u3*u5*x25^(2:ℕ) - u3^(2:ℕ)*u6*x25 - u3^(4:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey7 + (y5)*ey1 + (u1 - u3)*h67
  have h70 : y11 = 1/2*u0*u8 := by linear_combination ey11 + (y10)*ey9 + (1/2)*ey10
  have h71 : y12 = u0*u4*x25 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ey12 + h31 - h70
  have h72 : y16 = u0*u2*u4*x25 + u1*u2*u5*x25 - u2*u3*u5*x25 - u2^(2:ℕ)*u4*x25 := by linear_combination ey16 + (u2)*h71
  have h73 : y17 = u0*u2*u4*x25 + u1*u2*u5*x25 - u2*u3*u5*x25 - u2^(2:ℕ)*u4*x25 + u6 := by linear_combination ey17 + h72
  have h74 : y14 = 1/2*u1*u8 := by linear_combination ey14 + (y13)*ey9 + (1/2)*ey13
  have h75 : y15 = u0*u5*x25 - u1*u4*x25 - u2*u5*x25 + u3*u4*x25 := by linear_combination ey15 + h36 - h74
  have h76 : y18 = u0*u3*u5*x25 - u1*u3*u4*x25 - u2*u3*u5*x25 + u3^(2:ℕ)*u4*x25 := by linear_combination ey18 + (u3)*h75
  have h77 : y8 = -2*u0*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) - 2*u0*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0*u1^(2:ℕ)*u2*u4*x25^(2:ℕ) + u0*u1^(2:ℕ)*u3*u5*x25^(2:ℕ) - u0*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - 2*u0*u2*u6*x25 + 5*u0*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) + 3*u0*u2^(3:ℕ)*u4*x25^(2:ℕ) + u0*u3^(3:ℕ)*u5*x25^(2:ℕ) + u0^(2:ℕ)*u1*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u1*u3*u4*x25^(2:ℕ) - 4*u0^(2:ℕ)*u2*u3*u5*x25^(2:ℕ) - 3*u0^(2:ℕ)*u2^(2:ℕ)*u4*x25^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*u4*x25^(2:ℕ) + u0^(2:ℕ)*u6*x25 + u0^(3:ℕ)*u2*u4*x25^(2:ℕ) + u0^(3:ℕ)*u3*u5*x25^(2:ℕ) + 5*u1*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + u1*u2^(3:ℕ)*u5*x25^(2:ℕ) - 2*u1*u3*u6*x25 - 3*u1*u3^(3:ℕ)*u4*x25^(2:ℕ) - 4*u1^(2:ℕ)*u2*u3*u5*x25^(2:ℕ) - u1^(2:ℕ)*u2^(2:ℕ)*u4*x25^(2:ℕ) + 3*u1^(2:ℕ)*u3^(2:ℕ)*u4*x25^(2:ℕ) + u1^(2:ℕ)*u6*x25 + u1^(3:ℕ)*u2*u5*x25^(2:ℕ) - u1^(3:ℕ)*u3*u4*x25^(2:ℕ) - 2*u2*u3^(3:ℕ)*u5*x25^(2:ℕ) + u2^(2:ℕ)*u6*x25 - 2*u2^(3:ℕ)*u3*u5*x25^(2:ℕ) - u2^(4:ℕ)*u4*x25^(2:ℕ) + u3^(2:ℕ)*u6*x25 + u3^(4:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey8 + h68 - h69
  have h78 : y19 = u0*u2*u4*x25 + u0*u3*u5*x25 + u1*u2*u5*x25 - u1*u3*u4*x25 - 2*u2*u3*u5*x25 - u2^(2:ℕ)*u4*x25 + u3^(2:ℕ)*u4*x25 + u6 := by linear_combination ey19 + h73 + h76
  have h79 : (0:ℝ) < u0 := by linear_combination h0
  have h80 : (0:ℝ) < u0 - u2 := by linear_combination 5/6*h0 + h5 + 1/6*h79
  have h81 : (0:ℝ) < x20 := by linear_combination h80 - ex20
  have h82 : (0:ℝ) < x22 := by linear_combination (mul_pos h81 h81) - ex22
  have h83 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x21) - ex23
  have h86 : (0:ℝ) < x24 := by linear_combination h82 + h83 - ex24
  have h87 : (0:ℝ) < -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination h86 + h22
  have h88 : (-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h86.ne') + (-x25)*h22
  have h89 : 1 + 2*u0*u2*x25 - u0^(2:ℕ)*x25 + 2*u1*u3*x25 - u1^(2:ℕ)*x25 - u2^(2:ℕ)*x25 - u3^(2:ℕ)*x25 = 0 := zero_of_mul (pow_pos h87 1).ne' (by linear_combination ((2*u0*u2 - u0^(2:ℕ) + 2*u1*u3 - u1^(2:ℕ) - u2^(2:ℕ) - u3^(2:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h88)
  have h90 : u0*u1^(2:ℕ)*u2*x25^(2:ℕ) - u0*u2*u3^(2:ℕ)*x25^(2:ℕ) - u0*u2*x25 + 3*u0*u2^(3:ℕ)*x25^(2:ℕ) - u0^(2:ℕ)*u1*u3*x25^(2:ℕ) - 3*u0^(2:ℕ)*u2^(2:ℕ)*x25^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u0^(3:ℕ)*u2*x25^(2:ℕ) + u1*u2^(2:ℕ)*u3*x25^(2:ℕ) + u1*u3*x25 - 3*u1*u3^(3:ℕ)*x25^(2:ℕ) - u1^(2:ℕ)*u2^(2:ℕ)*x25^(2:ℕ) + 3*u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - u1^(3:ℕ)*u3*x25^(2:ℕ) + u2^(2:ℕ)*x25 - u2^(4:ℕ)*x25^(2:ℕ) - u3^(2:ℕ)*x25 + u3^(4:ℕ)*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h87 2).ne' (by linear_combination ((u0*u1^(2:ℕ)*u2 - u0*u2*u3^(2:ℕ) + 3*u0*u2^(3:ℕ) - u0^(2:ℕ)*u1*u3 - 3*u0^(2:ℕ)*u2^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ) + u0^(3:ℕ)*u2 + u1*u2^(2:ℕ)*u3 - 3*u1*u3^(3:ℕ) - u1^(2:ℕ)*u2^(2:ℕ) + 3*u1^(2:ℕ)*u3^(2:ℕ) - u1^(3:ℕ)*u3 - u2^(4:ℕ) + u3^(4:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)) + (-u0*u2 + u1*u3 + u2^(2:ℕ) - u3^(2:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h88)
  have h91 : u0*u1*u2^(2:ℕ)*x25^(2:ℕ) + u0*u1*u3^(2:ℕ)*x25^(2:ℕ) - 1/2*u0*u1^(2:ℕ)*u3*x25^(2:ℕ) - 5/2*u0*u2^(2:ℕ)*u3*x25^(2:ℕ) + 1/2*u0*u3*x25 - 1/2*u0*u3^(3:ℕ)*x25^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*u2*x25^(2:ℕ) + 2*u0^(2:ℕ)*u2*u3*x25^(2:ℕ) - 1/2*u0^(3:ℕ)*u3*x25^(2:ℕ) - 5/2*u1*u2*u3^(2:ℕ)*x25^(2:ℕ) + 1/2*u1*u2*x25 - 1/2*u1*u2^(3:ℕ)*x25^(2:ℕ) + 2*u1^(2:ℕ)*u2*u3*x25^(2:ℕ) - 1/2*u1^(3:ℕ)*u2*x25^(2:ℕ) - u2*u3*x25 + u2*u3^(3:ℕ)*x25^(2:ℕ) + u2^(3:ℕ)*u3*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h87 2).ne' (by linear_combination ((u0*u1*u2^(2:ℕ) + u0*u1*u3^(2:ℕ) - 1/2*u0*u1^(2:ℕ)*u3 - 5/2*u0*u2^(2:ℕ)*u3 - 1/2*u0*u3^(3:ℕ) - 1/2*u0^(2:ℕ)*u1*u2 + 2*u0^(2:ℕ)*u2*u3 - 1/2*u0^(3:ℕ)*u3 - 5/2*u1*u2*u3^(2:ℕ) - 1/2*u1*u2^(3:ℕ) + 2*u1^(2:ℕ)*u2*u3 - 1/2*u1^(3:ℕ)*u2 + u2*u3^(3:ℕ) + u2^(3:ℕ)*u3)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)) + (1/2*u0*u3 + 1/2*u1*u2 - u2*u3)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h88)
  have h92 : -2*u0*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) - 2*u0*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0*u1^(2:ℕ)*u2*u4*x25^(2:ℕ) + u0*u1^(2:ℕ)*u3*u5*x25^(2:ℕ) - u0*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - u0*u2*u4*x25 - 2*u0*u2*u6*x25 + 5*u0*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) + 3*u0*u2^(3:ℕ)*u4*x25^(2:ℕ) - u0*u3*u5*x25 + u0*u3^(3:ℕ)*u5*x25^(2:ℕ) + u0^(2:ℕ)*u1*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u1*u3*u4*x25^(2:ℕ) - 4*u0^(2:ℕ)*u2*u3*u5*x25^(2:ℕ) - 3*u0^(2:ℕ)*u2^(2:ℕ)*u4*x25^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*u4*x25^(2:ℕ) + u0^(2:ℕ)*u6*x25 + u0^(3:ℕ)*u2*u4*x25^(2:ℕ) + u0^(3:ℕ)*u3*u5*x25^(2:ℕ) + 5*u1*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - u1*u2*u5*x25 + u1*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + u1*u2^(3:ℕ)*u5*x25^(2:ℕ) + u1*u3*u4*x25 - 2*u1*u3*u6*x25 - 3*u1*u3^(3:ℕ)*u4*x25^(2:ℕ) - 4*u1^(2:ℕ)*u2*u3*u5*x25^(2:ℕ) - u1^(2:ℕ)*u2^(2:ℕ)*u4*x25^(2:ℕ) + 3*u1^(2:ℕ)*u3^(2:ℕ)*u4*x25^(2:ℕ) + u1^(2:ℕ)*u6*x25 + u1^(3:ℕ)*u2*u5*x25^(2:ℕ) - u1^(3:ℕ)*u3*u4*x25^(2:ℕ) + 2*u2*u3*u5*x25 - 2*u2*u3^(3:ℕ)*u5*x25^(2:ℕ) + u2^(2:ℕ)*u4*x25 + u2^(2:ℕ)*u6*x25 - 2*u2^(3:ℕ)*u3*u5*x25^(2:ℕ) - u2^(4:ℕ)*u4*x25^(2:ℕ) - u3^(2:ℕ)*u4*x25 + u3^(2:ℕ)*u6*x25 + u3^(4:ℕ)*u4*x25^(2:ℕ) - u6 = 0 := by linear_combination (-u6)*h89 + (u4)*h90 + (-2*u5)*h91
  have h93 : y8 = y19 := by linear_combination h77 - h78 + h92
  exact h93

/-- psi residue real -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((((u 0) - (u 2)) * ((n 6) + ((u 0) * (u 9)))) - (((u 1) - (u 3)) * ((n 7) + ((u 1) * (u 9))))) = (((u 6) + ((u 2) * ((n 0) - ((1/2:ℝ) * ((u 0) * (u 8)))))) + ((u 3) * ((n 1) - ((1/2:ℝ) * ((u 1) * (u 8))))))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 0 10 rfl rfl), ← (Graph.input wf s u 2 12 rfl rfl), ← (Graph.input wf s u 9 19 rfl rfl), ← (Graph.input wf s u 1 11 rfl rfl), ← (Graph.input wf s u 3 13 rfl rfl), ← (Graph.input wf s u 6 16 rfl rfl), ← (Graph.input wf s u 8 18 rfl rfl)]
  exact core6 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 111) (g.valR s u 116) _ _ _ _ _ _ _ _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 20 (.bin .sub 10 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .sub 11 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 4 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 5 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 6 26 (.una .neg 21) rfl rfl) (Graph.row wf s u 7 27 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 8 28 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 30 (.bin .mul 18 29) rfl rfl) (Graph.row wf s u 11 31 (.bin .mul 10 30) rfl rfl) (Graph.row wf s u 12 32 (.bin .mul 14 27) rfl rfl) (Graph.row wf s u 13 33 (.bin .mul 15 28) rfl rfl) (Graph.row wf s u 14 34 (.bin .sub 32 33) rfl rfl) (Graph.row wf s u 15 35 (.bin .add 31 34) rfl rfl) (Graph.row wf s u 16 36 (.bin .mul 11 30) rfl rfl) (Graph.row wf s u 17 37 (.bin .mul 15 27) rfl rfl) (Graph.row wf s u 18 38 (.bin .mul 14 28) rfl rfl) (Graph.row wf s u 19 39 (.bin .add 37 38) rfl rfl) (Graph.row wf s u 20 40 (.bin .add 36 39) rfl rfl) (Graph.row wf s u 21 41 (.bin .mul 27 27) rfl rfl) (Graph.row wf s u 22 42 (.bin .mul 28 28) rfl rfl) (Graph.row wf s u 23 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 24 44 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 25 45 (.bin .add 44 44) rfl rfl) (Graph.row wf s u 26 46 (.una .neg 43) rfl rfl) (Graph.row wf s u 27 47 (.una .neg 45) rfl rfl) (Graph.row wf s u 50 70 (.una .neg 13) rfl rfl) (Graph.row wf s u 51 71 (.bin .mul 12 14) rfl rfl) (Graph.row wf s u 52 72 (.bin .mul 15 70) rfl rfl) (Graph.row wf s u 53 73 (.bin .sub 71 72) rfl rfl) (Graph.row wf s u 54 74 (.bin .mul 12 15) rfl rfl) (Graph.row wf s u 55 75 (.bin .mul 14 70) rfl rfl) (Graph.row wf s u 56 76 (.bin .add 74 75) rfl rfl) (Graph.row wf s u 57 77 (.una .neg 19) rfl rfl) (Graph.row wf s u 58 78 (.bin .mul 10 77) rfl rfl) (Graph.row wf s u 59 79 (.bin .mul 16 27) rfl rfl) (Graph.row wf s u 60 80 (.bin .mul 17 28) rfl rfl) (Graph.row wf s u 61 81 (.bin .sub 79 80) rfl rfl) (Graph.row wf s u 62 82 (.bin .add 78 81) rfl rfl) (Graph.row wf s u 63 83 (.bin .mul 46 73) rfl rfl) (Graph.row wf s u 64 84 (.bin .mul 47 76) rfl rfl) (Graph.row wf s u 65 85 (.bin .sub 83 84) rfl rfl) (Graph.row wf s u 66 86 (.bin .sub 82 85) rfl rfl) (Graph.row wf s u 67 87 (.bin .mul 11 77) rfl rfl) (Graph.row wf s u 68 88 (.bin .mul 17 27) rfl rfl) (Graph.row wf s u 69 89 (.bin .mul 16 28) rfl rfl) (Graph.row wf s u 70 90 (.bin .add 88 89) rfl rfl) (Graph.row wf s u 71 91 (.bin .add 87 90) rfl rfl) (Graph.row wf s u 72 92 (.bin .mul 46 76) rfl rfl) (Graph.row wf s u 73 93 (.bin .mul 47 73) rfl rfl) (Graph.row wf s u 74 94 (.bin .add 92 93) rfl rfl) (Graph.row wf s u 75 95 (.bin .sub 91 94) rfl rfl) (Graph.row wf s u 91 111 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 96 116 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (h.get 0 ⟨.ge, 10, 111⟩ rfl) (h.get 5 ⟨.le, 12, 116⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core7 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x111 x116 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex20 : x20 = (u0 - u2))
    (ex21 : x21 = (u1 - u3))
    (ex22 : x22 = (x20 * x20))
    (ex23 : x23 = (x21 * x21))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (-x21))
    (ex27 : x27 = (x20 * x25))
    (ex28 : x28 = (x25 * x26))
    (ex29 : x29 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex30 : x30 = (u8 * x29))
    (ex31 : x31 = (u0 * x30))
    (ex32 : x32 = (u4 * x27))
    (ex33 : x33 = (u5 * x28))
    (ex34 : x34 = (x32 - x33))
    (ex35 : x35 = (x31 + x34))
    (ex36 : x36 = (u1 * x30))
    (ex37 : x37 = (u5 * x27))
    (ex38 : x38 = (u4 * x28))
    (ex39 : x39 = (x37 + x38))
    (ex40 : x40 = (x36 + x39))
    (ex41 : x41 = (x27 * x27))
    (ex42 : x42 = (x28 * x28))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x27 * x28))
    (ex45 : x45 = (x44 + x44))
    (ex46 : x46 = (-x43))
    (ex47 : x47 = (-x45))
    (ex70 : x70 = (-u3))
    (ex71 : x71 = (u2 * u4))
    (ex72 : x72 = (u5 * x70))
    (ex73 : x73 = (x71 - x72))
    (ex74 : x74 = (u2 * u5))
    (ex75 : x75 = (u4 * x70))
    (ex76 : x76 = (x74 + x75))
    (ex77 : x77 = (-u9))
    (ex78 : x78 = (u0 * x77))
    (ex79 : x79 = (u6 * x27))
    (ex80 : x80 = (u7 * x28))
    (ex81 : x81 = (x79 - x80))
    (ex82 : x82 = (x78 + x81))
    (ex83 : x83 = (x46 * x73))
    (ex84 : x84 = (x47 * x76))
    (ex85 : x85 = (x83 - x84))
    (ex86 : x86 = (x82 - x85))
    (ex87 : x87 = (u1 * x77))
    (ex88 : x88 = (u7 * x27))
    (ex89 : x89 = (u6 * x28))
    (ex90 : x90 = (x88 + x89))
    (ex91 : x91 = (x87 + x90))
    (ex92 : x92 = (x46 * x76))
    (ex93 : x93 = (x47 * x73))
    (ex94 : x94 = (x92 + x93))
    (ex95 : x95 = (x91 - x94))
    (ex111 : x111 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex116 : x116 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x111 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x116 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u2))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = (u0 * u9))
    (ey3 : y3 = (x86 + y2))
    (ey4 : y4 = (u1 * u9))
    (ey5 : y5 = (x95 + y4))
    (ey6 : y6 = (y0 * y5))
    (ey7 : y7 = (y1 * y3))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey10 : y10 = (u0 * u8))
    (ey11 : y11 = (y9 * y10))
    (ey12 : y12 = (x35 - y11))
    (ey13 : y13 = (u1 * u8))
    (ey14 : y14 = (y9 * y13))
    (ey15 : y15 = (x40 - y14))
    (ey16 : y16 = (u2 * y15))
    (ey17 : y17 = (u7 + y16))
    (ey18 : y18 = (u3 * y12))
    (ey19 : y19 = (y17 - y18))
    : y8 = y19 := by
  have h0 : (0:ℝ) ≤ -3/4 + u0 := by linear_combination g0 - ex111
  have h5 : (0:ℝ) ≤ 5/8 - u2 := by linear_combination g5 + ex116
  have h20 : x22 = -2*u0*u2 + u0^(2:ℕ) + u2^(2:ℕ) := by linear_combination ex22 + (x20)*ex20 + (u0 - u2)*ex20
  have h21 : x23 = -2*u1*u3 + u1^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x21)*ex21 + (u1 - u3)*ex21
  have h22 : x24 = -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex24 + h20 + h21
  have h23 : x26 = -u1 + u3 := by linear_combination ex26 - ex21
  have h24 : x27 = u0*x25 - u2*x25 := by linear_combination ex27 + (x25)*ex20
  have h25 : x28 = -u1*x25 + u3*x25 := by linear_combination ex28 + (x25)*h23
  have h26 : x32 = u0*u4*x25 - u2*u4*x25 := by linear_combination ex32 + (u4)*h24
  have h27 : x33 = -u1*u5*x25 + u3*u5*x25 := by linear_combination ex33 + (u5)*h25
  have h28 : x34 = u0*u4*x25 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ex34 + h26 - h27
  have h29 : x30 = 1/2*u8 := by linear_combination ex30 + (u8)*ex29
  have h30 : x31 = 1/2*u0*u8 := by linear_combination ex31 + (u0)*h29
  have h31 : x35 = u0*u4*x25 + 1/2*u0*u8 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ex35 + h30 + h28
  have h32 : x37 = u0*u5*x25 - u2*u5*x25 := by linear_combination ex37 + (u5)*h24
  have h33 : x38 = -u1*u4*x25 + u3*u4*x25 := by linear_combination ex38 + (u4)*h25
  have h34 : x39 = u0*u5*x25 - u1*u4*x25 - u2*u5*x25 + u3*u4*x25 := by linear_combination ex39 + h32 + h33
  have h35 : x36 = 1/2*u1*u8 := by linear_combination ex36 + (u1)*h29
  have h36 : x40 = u0*u5*x25 - u1*u4*x25 + 1/2*u1*u8 - u2*u5*x25 + u3*u4*x25 := by linear_combination ex40 + h35 + h34
  have h37 : x41 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex41 + (x27)*h24 + (u0*x25 - u2*x25)*h24
  have h38 : x42 = -2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex42 + (x28)*h25 + (-u1*x25 + u3*x25)*h25
  have h39 : x43 = -2*u0*u2*x25^(2:ℕ) + u0^(2:ℕ)*x25^(2:ℕ) + 2*u1*u3*x25^(2:ℕ) - u1^(2:ℕ)*x25^(2:ℕ) + u2^(2:ℕ)*x25^(2:ℕ) - u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex43 + h37 - h38
  have h40 : x44 = -u0*u1*x25^(2:ℕ) + u0*u3*x25^(2:ℕ) + u1*u2*x25^(2:ℕ) - u2*u3*x25^(2:ℕ) := by linear_combination ex44 + (x28)*h24 + (u0*x25 - u2*x25)*h25
  have h41 : x45 = -2*u0*u1*x25^(2:ℕ) + 2*u0*u3*x25^(2:ℕ) + 2*u1*u2*x25^(2:ℕ) - 2*u2*u3*x25^(2:ℕ) := by linear_combination ex45 + h40 + h40
  have h42 : x46 = 2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex46 - h39
  have h43 : x47 = 2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ) := by linear_combination ex47 - h41
  have h44 : x72 = -u3*u5 := by linear_combination ex72 + (u5)*ex70
  have h45 : x73 = u2*u4 + u3*u5 := by linear_combination ex73 + ex71 - h44
  have h46 : x75 = -u3*u4 := by linear_combination ex75 + (u4)*ex70
  have h47 : x76 = u2*u5 - u3*u4 := by linear_combination ex76 + ex74 + h46
  have h48 : x78 = -u0*u9 := by linear_combination ex78 + (u0)*ex77
  have h49 : x79 = u0*u6*x25 - u2*u6*x25 := by linear_combination ex79 + (u6)*h24
  have h50 : x80 = -u1*u7*x25 + u3*u7*x25 := by linear_combination ex80 + (u7)*h25
  have h51 : x81 = u0*u6*x25 + u1*u7*x25 - u2*u6*x25 - u3*u7*x25 := by linear_combination ex81 + h49 - h50
  have h52 : x82 = u0*u6*x25 - u0*u9 + u1*u7*x25 - u2*u6*x25 - u3*u7*x25 := by linear_combination ex82 + h48 + h51
  have h53 : x83 = 2*u0*u2*u3*u5*x25^(2:ℕ) + 2*u0*u2^(2:ℕ)*u4*x25^(2:ℕ) - u0^(2:ℕ)*u2*u4*x25^(2:ℕ) - u0^(2:ℕ)*u3*u5*x25^(2:ℕ) - 2*u1*u2*u3*u4*x25^(2:ℕ) - 2*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1^(2:ℕ)*u2*u4*x25^(2:ℕ) + u1^(2:ℕ)*u3*u5*x25^(2:ℕ) + u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - u2^(2:ℕ)*u3*u5*x25^(2:ℕ) - u2^(3:ℕ)*u4*x25^(2:ℕ) + u3^(3:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex83 + (x73)*h42 + (2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ))*h45
  have h54 : x84 = 2*u0*u1*u2*u5*x25^(2:ℕ) - 2*u0*u1*u3*u4*x25^(2:ℕ) - 2*u0*u2*u3*u5*x25^(2:ℕ) + 2*u0*u3^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u2*u3*u4*x25^(2:ℕ) - 2*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) - 2*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) + 2*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) := by linear_combination ex84 + (x76)*h43 + (2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ))*h47
  have h55 : x85 = -2*u0*u1*u2*u5*x25^(2:ℕ) + 2*u0*u1*u3*u4*x25^(2:ℕ) + 4*u0*u2*u3*u5*x25^(2:ℕ) + 2*u0*u2^(2:ℕ)*u4*x25^(2:ℕ) - 2*u0*u3^(2:ℕ)*u4*x25^(2:ℕ) - u0^(2:ℕ)*u2*u4*x25^(2:ℕ) - u0^(2:ℕ)*u3*u5*x25^(2:ℕ) - 4*u1*u2*u3*u4*x25^(2:ℕ) + 2*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1^(2:ℕ)*u2*u4*x25^(2:ℕ) + u1^(2:ℕ)*u3*u5*x25^(2:ℕ) + 3*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - 3*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) - u2^(3:ℕ)*u4*x25^(2:ℕ) + u3^(3:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex85 + h53 - h54
  have h56 : x86 = 2*u0*u1*u2*u5*x25^(2:ℕ) - 2*u0*u1*u3*u4*x25^(2:ℕ) - 4*u0*u2*u3*u5*x25^(2:ℕ) - 2*u0*u2^(2:ℕ)*u4*x25^(2:ℕ) + 2*u0*u3^(2:ℕ)*u4*x25^(2:ℕ) + u0*u6*x25 - u0*u9 + u0^(2:ℕ)*u2*u4*x25^(2:ℕ) + u0^(2:ℕ)*u3*u5*x25^(2:ℕ) + 4*u1*u2*u3*u4*x25^(2:ℕ) - 2*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) + 2*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1*u7*x25 - u1^(2:ℕ)*u2*u4*x25^(2:ℕ) - u1^(2:ℕ)*u3*u5*x25^(2:ℕ) - 3*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - u2*u6*x25 + 3*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) + u2^(3:ℕ)*u4*x25^(2:ℕ) - u3*u7*x25 - u3^(3:ℕ)*u5*x25^(2:ℕ) := by linear_combination ex86 + h52 - h55
  have h57 : x87 = -u1*u9 := by linear_combination ex87 + (u1)*ex77
  have h58 : x88 = u0*u7*x25 - u2*u7*x25 := by linear_combination ex88 + (u7)*h24
  have h59 : x89 = -u1*u6*x25 + u3*u6*x25 := by linear_combination ex89 + (u6)*h25
  have h60 : x90 = u0*u7*x25 - u1*u6*x25 - u2*u7*x25 + u3*u6*x25 := by linear_combination ex90 + h58 + h59
  have h61 : x91 = u0*u7*x25 - u1*u6*x25 - u1*u9 - u2*u7*x25 + u3*u6*x25 := by linear_combination ex91 + h57 + h60
  have h62 : x92 = -2*u0*u2*u3*u4*x25^(2:ℕ) + 2*u0*u2^(2:ℕ)*u5*x25^(2:ℕ) - u0^(2:ℕ)*u2*u5*x25^(2:ℕ) + u0^(2:ℕ)*u3*u4*x25^(2:ℕ) - 2*u1*u2*u3*u5*x25^(2:ℕ) + 2*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) + u1^(2:ℕ)*u2*u5*x25^(2:ℕ) - u1^(2:ℕ)*u3*u4*x25^(2:ℕ) + u2*u3^(2:ℕ)*u5*x25^(2:ℕ) + u2^(2:ℕ)*u3*u4*x25^(2:ℕ) - u2^(3:ℕ)*u5*x25^(2:ℕ) - u3^(3:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex92 + (x76)*h42 + (2*u0*u2*x25^(2:ℕ) - u0^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*x25^(2:ℕ) + u1^(2:ℕ)*x25^(2:ℕ) - u2^(2:ℕ)*x25^(2:ℕ) + u3^(2:ℕ)*x25^(2:ℕ))*h47
  have h63 : x93 = 2*u0*u1*u2*u4*x25^(2:ℕ) + 2*u0*u1*u3*u5*x25^(2:ℕ) - 2*u0*u2*u3*u4*x25^(2:ℕ) - 2*u0*u3^(2:ℕ)*u5*x25^(2:ℕ) - 2*u1*u2*u3*u5*x25^(2:ℕ) - 2*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) + 2*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) + 2*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) := by linear_combination ex93 + (x73)*h43 + (2*u0*u1*x25^(2:ℕ) - 2*u0*u3*x25^(2:ℕ) - 2*u1*u2*x25^(2:ℕ) + 2*u2*u3*x25^(2:ℕ))*h45
  have h64 : x94 = 2*u0*u1*u2*u4*x25^(2:ℕ) + 2*u0*u1*u3*u5*x25^(2:ℕ) - 4*u0*u2*u3*u4*x25^(2:ℕ) + 2*u0*u2^(2:ℕ)*u5*x25^(2:ℕ) - 2*u0*u3^(2:ℕ)*u5*x25^(2:ℕ) - u0^(2:ℕ)*u2*u5*x25^(2:ℕ) + u0^(2:ℕ)*u3*u4*x25^(2:ℕ) - 4*u1*u2*u3*u5*x25^(2:ℕ) - 2*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) + 2*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) + u1^(2:ℕ)*u2*u5*x25^(2:ℕ) - u1^(2:ℕ)*u3*u4*x25^(2:ℕ) + 3*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) + 3*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) - u2^(3:ℕ)*u5*x25^(2:ℕ) - u3^(3:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex94 + h62 + h63
  have h65 : x95 = -2*u0*u1*u2*u4*x25^(2:ℕ) - 2*u0*u1*u3*u5*x25^(2:ℕ) + 4*u0*u2*u3*u4*x25^(2:ℕ) - 2*u0*u2^(2:ℕ)*u5*x25^(2:ℕ) + 2*u0*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0*u7*x25 + u0^(2:ℕ)*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u3*u4*x25^(2:ℕ) + 4*u1*u2*u3*u5*x25^(2:ℕ) + 2*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) - 2*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) - u1*u6*x25 - u1*u9 - u1^(2:ℕ)*u2*u5*x25^(2:ℕ) + u1^(2:ℕ)*u3*u4*x25^(2:ℕ) - 3*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - u2*u7*x25 - 3*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + u2^(3:ℕ)*u5*x25^(2:ℕ) + u3*u6*x25 + u3^(3:ℕ)*u4*x25^(2:ℕ) := by linear_combination ex95 + h61 - h64
  have h66 : y3 = 2*u0*u1*u2*u5*x25^(2:ℕ) - 2*u0*u1*u3*u4*x25^(2:ℕ) - 4*u0*u2*u3*u5*x25^(2:ℕ) - 2*u0*u2^(2:ℕ)*u4*x25^(2:ℕ) + 2*u0*u3^(2:ℕ)*u4*x25^(2:ℕ) + u0*u6*x25 + u0^(2:ℕ)*u2*u4*x25^(2:ℕ) + u0^(2:ℕ)*u3*u5*x25^(2:ℕ) + 4*u1*u2*u3*u4*x25^(2:ℕ) - 2*u1*u2^(2:ℕ)*u5*x25^(2:ℕ) + 2*u1*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1*u7*x25 - u1^(2:ℕ)*u2*u4*x25^(2:ℕ) - u1^(2:ℕ)*u3*u5*x25^(2:ℕ) - 3*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - u2*u6*x25 + 3*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) + u2^(3:ℕ)*u4*x25^(2:ℕ) - u3*u7*x25 - u3^(3:ℕ)*u5*x25^(2:ℕ) := by linear_combination ey3 + h56 + ey2
  have h67 : y5 = -2*u0*u1*u2*u4*x25^(2:ℕ) - 2*u0*u1*u3*u5*x25^(2:ℕ) + 4*u0*u2*u3*u4*x25^(2:ℕ) - 2*u0*u2^(2:ℕ)*u5*x25^(2:ℕ) + 2*u0*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0*u7*x25 + u0^(2:ℕ)*u2*u5*x25^(2:ℕ) - u0^(2:ℕ)*u3*u4*x25^(2:ℕ) + 4*u1*u2*u3*u5*x25^(2:ℕ) + 2*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) - 2*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) - u1*u6*x25 - u1^(2:ℕ)*u2*u5*x25^(2:ℕ) + u1^(2:ℕ)*u3*u4*x25^(2:ℕ) - 3*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - u2*u7*x25 - 3*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + u2^(3:ℕ)*u5*x25^(2:ℕ) + u3*u6*x25 + u3^(3:ℕ)*u4*x25^(2:ℕ) := by linear_combination ey5 + h65 + ey4
  have h68 : y6 = 6*u0*u1*u2*u3*u5*x25^(2:ℕ) + 4*u0*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) - 2*u0*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) - u0*u1*u6*x25 - u0*u1^(2:ℕ)*u2*u5*x25^(2:ℕ) + u0*u1^(2:ℕ)*u3*u4*x25^(2:ℕ) - 5*u0*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - 2*u0*u2*u7*x25 - 7*u0*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + 3*u0*u2^(3:ℕ)*u5*x25^(2:ℕ) + u0*u3*u6*x25 + u0*u3^(3:ℕ)*u4*x25^(2:ℕ) - 2*u0^(2:ℕ)*u1*u2*u4*x25^(2:ℕ) - 2*u0^(2:ℕ)*u1*u3*u5*x25^(2:ℕ) + 5*u0^(2:ℕ)*u2*u3*u4*x25^(2:ℕ) - 3*u0^(2:ℕ)*u2^(2:ℕ)*u5*x25^(2:ℕ) + 2*u0^(2:ℕ)*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0^(2:ℕ)*u7*x25 + u0^(3:ℕ)*u2*u5*x25^(2:ℕ) - u0^(3:ℕ)*u3*u4*x25^(2:ℕ) + 2*u1*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) + u1*u2*u6*x25 - 4*u1*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) - 2*u1*u2^(3:ℕ)*u4*x25^(2:ℕ) - u1^(2:ℕ)*u2*u3*u4*x25^(2:ℕ) + u1^(2:ℕ)*u2^(2:ℕ)*u5*x25^(2:ℕ) - u2*u3*u6*x25 - u2*u3^(3:ℕ)*u4*x25^(2:ℕ) + 3*u2^(2:ℕ)*u3^(2:ℕ)*u5*x25^(2:ℕ) + u2^(2:ℕ)*u7*x25 + 3*u2^(3:ℕ)*u3*u4*x25^(2:ℕ) - u2^(4:ℕ)*u5*x25^(2:ℕ) := by linear_combination ey6 + (y5)*ey0 + (u0 - u2)*h67
  have h69 : y7 = -6*u0*u1*u2*u3*u5*x25^(2:ℕ) - 2*u0*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) + 4*u0*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) + u0*u1*u6*x25 + 2*u0*u1^(2:ℕ)*u2*u5*x25^(2:ℕ) - 2*u0*u1^(2:ℕ)*u3*u4*x25^(2:ℕ) + 4*u0*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) + 2*u0*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) - u0*u3*u6*x25 - 2*u0*u3^(3:ℕ)*u4*x25^(2:ℕ) + u0^(2:ℕ)*u1*u2*u4*x25^(2:ℕ) + u0^(2:ℕ)*u1*u3*u5*x25^(2:ℕ) - u0^(2:ℕ)*u2*u3*u4*x25^(2:ℕ) - u0^(2:ℕ)*u3^(2:ℕ)*u5*x25^(2:ℕ) - 7*u1*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) - u1*u2*u6*x25 + 5*u1*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) + u1*u2^(3:ℕ)*u4*x25^(2:ℕ) - 2*u1*u3*u7*x25 - 3*u1*u3^(3:ℕ)*u5*x25^(2:ℕ) + 5*u1^(2:ℕ)*u2*u3*u4*x25^(2:ℕ) - 2*u1^(2:ℕ)*u2^(2:ℕ)*u5*x25^(2:ℕ) + 3*u1^(2:ℕ)*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1^(2:ℕ)*u7*x25 - u1^(3:ℕ)*u2*u4*x25^(2:ℕ) - u1^(3:ℕ)*u3*u5*x25^(2:ℕ) + u2*u3*u6*x25 + 3*u2*u3^(3:ℕ)*u4*x25^(2:ℕ) - 3*u2^(2:ℕ)*u3^(2:ℕ)*u5*x25^(2:ℕ) - u2^(3:ℕ)*u3*u4*x25^(2:ℕ) + u3^(2:ℕ)*u7*x25 + u3^(4:ℕ)*u5*x25^(2:ℕ) := by linear_combination ey7 + (y3)*ey1 + (u1 - u3)*h66
  have h70 : y14 = 1/2*u1*u8 := by linear_combination ey14 + (y13)*ey9 + (1/2)*ey13
  have h71 : y15 = u0*u5*x25 - u1*u4*x25 - u2*u5*x25 + u3*u4*x25 := by linear_combination ey15 + h36 - h70
  have h72 : y16 = u0*u2*u5*x25 - u1*u2*u4*x25 + u2*u3*u4*x25 - u2^(2:ℕ)*u5*x25 := by linear_combination ey16 + (u2)*h71
  have h73 : y17 = u0*u2*u5*x25 - u1*u2*u4*x25 + u2*u3*u4*x25 - u2^(2:ℕ)*u5*x25 + u7 := by linear_combination ey17 + h72
  have h74 : y11 = 1/2*u0*u8 := by linear_combination ey11 + (y10)*ey9 + (1/2)*ey10
  have h75 : y12 = u0*u4*x25 + u1*u5*x25 - u2*u4*x25 - u3*u5*x25 := by linear_combination ey12 + h31 - h74
  have h76 : y18 = u0*u3*u4*x25 + u1*u3*u5*x25 - u2*u3*u4*x25 - u3^(2:ℕ)*u5*x25 := by linear_combination ey18 + (u3)*h75
  have h77 : y8 = 2*u0*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) + 2*u0*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) + u0*u1^(2:ℕ)*u2*u5*x25^(2:ℕ) - u0*u1^(2:ℕ)*u3*u4*x25^(2:ℕ) - u0*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - 2*u0*u2*u7*x25 - 5*u0*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + 3*u0*u2^(3:ℕ)*u5*x25^(2:ℕ) - u0*u3^(3:ℕ)*u4*x25^(2:ℕ) - u0^(2:ℕ)*u1*u2*u4*x25^(2:ℕ) - u0^(2:ℕ)*u1*u3*u5*x25^(2:ℕ) + 4*u0^(2:ℕ)*u2*u3*u4*x25^(2:ℕ) - 3*u0^(2:ℕ)*u2^(2:ℕ)*u5*x25^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0^(2:ℕ)*u7*x25 + u0^(3:ℕ)*u2*u5*x25^(2:ℕ) - u0^(3:ℕ)*u3*u4*x25^(2:ℕ) - 5*u1*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) + u1*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) - u1*u2^(3:ℕ)*u4*x25^(2:ℕ) - 2*u1*u3*u7*x25 - 3*u1*u3^(3:ℕ)*u5*x25^(2:ℕ) + 4*u1^(2:ℕ)*u2*u3*u4*x25^(2:ℕ) - u1^(2:ℕ)*u2^(2:ℕ)*u5*x25^(2:ℕ) + 3*u1^(2:ℕ)*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1^(2:ℕ)*u7*x25 - u1^(3:ℕ)*u2*u4*x25^(2:ℕ) - u1^(3:ℕ)*u3*u5*x25^(2:ℕ) + 2*u2*u3^(3:ℕ)*u4*x25^(2:ℕ) + u2^(2:ℕ)*u7*x25 + 2*u2^(3:ℕ)*u3*u4*x25^(2:ℕ) - u2^(4:ℕ)*u5*x25^(2:ℕ) + u3^(2:ℕ)*u7*x25 + u3^(4:ℕ)*u5*x25^(2:ℕ) := by linear_combination ey8 + h68 + h69
  have h78 : y19 = u0*u2*u5*x25 - u0*u3*u4*x25 - u1*u2*u4*x25 - u1*u3*u5*x25 + 2*u2*u3*u4*x25 - u2^(2:ℕ)*u5*x25 + u3^(2:ℕ)*u5*x25 + u7 := by linear_combination ey19 + h73 - h76
  have h79 : (0:ℝ) < u0 := by linear_combination h0
  have h80 : (0:ℝ) < u0 - u2 := by linear_combination 5/6*h0 + h5 + 1/6*h79
  have h81 : (0:ℝ) < x20 := by linear_combination h80 - ex20
  have h82 : (0:ℝ) < x22 := by linear_combination (mul_pos h81 h81) - ex22
  have h83 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x21) - ex23
  have h86 : (0:ℝ) < x24 := by linear_combination h82 + h83 - ex24
  have h87 : (0:ℝ) < -2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ) := by linear_combination h86 + h22
  have h88 : (-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h86.ne') + (-x25)*h22
  have h89 : 1 + 2*u0*u2*x25 - u0^(2:ℕ)*x25 + 2*u1*u3*x25 - u1^(2:ℕ)*x25 - u2^(2:ℕ)*x25 - u3^(2:ℕ)*x25 = 0 := zero_of_mul (pow_pos h87 1).ne' (by linear_combination ((2*u0*u2 - u0^(2:ℕ) + 2*u1*u3 - u1^(2:ℕ) - u2^(2:ℕ) - u3^(2:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h88)
  have h90 : u0*u1^(2:ℕ)*u2*x25^(2:ℕ) - u0*u2*u3^(2:ℕ)*x25^(2:ℕ) - u0*u2*x25 + 3*u0*u2^(3:ℕ)*x25^(2:ℕ) - u0^(2:ℕ)*u1*u3*x25^(2:ℕ) - 3*u0^(2:ℕ)*u2^(2:ℕ)*x25^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u0^(3:ℕ)*u2*x25^(2:ℕ) + u1*u2^(2:ℕ)*u3*x25^(2:ℕ) + u1*u3*x25 - 3*u1*u3^(3:ℕ)*x25^(2:ℕ) - u1^(2:ℕ)*u2^(2:ℕ)*x25^(2:ℕ) + 3*u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - u1^(3:ℕ)*u3*x25^(2:ℕ) + u2^(2:ℕ)*x25 - u2^(4:ℕ)*x25^(2:ℕ) - u3^(2:ℕ)*x25 + u3^(4:ℕ)*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h87 2).ne' (by linear_combination ((u0*u1^(2:ℕ)*u2 - u0*u2*u3^(2:ℕ) + 3*u0*u2^(3:ℕ) - u0^(2:ℕ)*u1*u3 - 3*u0^(2:ℕ)*u2^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ) + u0^(3:ℕ)*u2 + u1*u2^(2:ℕ)*u3 - 3*u1*u3^(3:ℕ) - u1^(2:ℕ)*u2^(2:ℕ) + 3*u1^(2:ℕ)*u3^(2:ℕ) - u1^(3:ℕ)*u3 - u2^(4:ℕ) + u3^(4:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)) + (-u0*u2 + u1*u3 + u2^(2:ℕ) - u3^(2:ℕ))*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h88)
  have h91 : u0*u1*u2^(2:ℕ)*x25^(2:ℕ) + u0*u1*u3^(2:ℕ)*x25^(2:ℕ) - 1/2*u0*u1^(2:ℕ)*u3*x25^(2:ℕ) - 5/2*u0*u2^(2:ℕ)*u3*x25^(2:ℕ) + 1/2*u0*u3*x25 - 1/2*u0*u3^(3:ℕ)*x25^(2:ℕ) - 1/2*u0^(2:ℕ)*u1*u2*x25^(2:ℕ) + 2*u0^(2:ℕ)*u2*u3*x25^(2:ℕ) - 1/2*u0^(3:ℕ)*u3*x25^(2:ℕ) - 5/2*u1*u2*u3^(2:ℕ)*x25^(2:ℕ) + 1/2*u1*u2*x25 - 1/2*u1*u2^(3:ℕ)*x25^(2:ℕ) + 2*u1^(2:ℕ)*u2*u3*x25^(2:ℕ) - 1/2*u1^(3:ℕ)*u2*x25^(2:ℕ) - u2*u3*x25 + u2*u3^(3:ℕ)*x25^(2:ℕ) + u2^(3:ℕ)*u3*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h87 2).ne' (by linear_combination ((u0*u1*u2^(2:ℕ) + u0*u1*u3^(2:ℕ) - 1/2*u0*u1^(2:ℕ)*u3 - 5/2*u0*u2^(2:ℕ)*u3 - 1/2*u0*u3^(3:ℕ) - 1/2*u0^(2:ℕ)*u1*u2 + 2*u0^(2:ℕ)*u2*u3 - 1/2*u0^(3:ℕ)*u3 - 5/2*u1*u2*u3^(2:ℕ) - 1/2*u1*u2^(3:ℕ) + 2*u1^(2:ℕ)*u2*u3 - 1/2*u1^(3:ℕ)*u2 + u2*u3^(3:ℕ) + u2^(3:ℕ)*u3)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(0:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ) + ((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(1:ℕ)) + (1/2*u0*u3 + 1/2*u1*u2 - u2*u3)*(-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))^(1:ℕ)*(((-2*u0*u2 + u0^(2:ℕ) - 2*u1*u3 + u1^(2:ℕ) + u2^(2:ℕ) + u3^(2:ℕ))*x25)^(0:ℕ)))*h88)
  have h92 : 2*u0*u1*u2^(2:ℕ)*u4*x25^(2:ℕ) + 2*u0*u1*u3^(2:ℕ)*u4*x25^(2:ℕ) + u0*u1^(2:ℕ)*u2*u5*x25^(2:ℕ) - u0*u1^(2:ℕ)*u3*u4*x25^(2:ℕ) - u0*u2*u3^(2:ℕ)*u5*x25^(2:ℕ) - u0*u2*u5*x25 - 2*u0*u2*u7*x25 - 5*u0*u2^(2:ℕ)*u3*u4*x25^(2:ℕ) + 3*u0*u2^(3:ℕ)*u5*x25^(2:ℕ) + u0*u3*u4*x25 - u0*u3^(3:ℕ)*u4*x25^(2:ℕ) - u0^(2:ℕ)*u1*u2*u4*x25^(2:ℕ) - u0^(2:ℕ)*u1*u3*u5*x25^(2:ℕ) + 4*u0^(2:ℕ)*u2*u3*u4*x25^(2:ℕ) - 3*u0^(2:ℕ)*u2^(2:ℕ)*u5*x25^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*u5*x25^(2:ℕ) + u0^(2:ℕ)*u7*x25 + u0^(3:ℕ)*u2*u5*x25^(2:ℕ) - u0^(3:ℕ)*u3*u4*x25^(2:ℕ) - 5*u1*u2*u3^(2:ℕ)*u4*x25^(2:ℕ) + u1*u2*u4*x25 + u1*u2^(2:ℕ)*u3*u5*x25^(2:ℕ) - u1*u2^(3:ℕ)*u4*x25^(2:ℕ) + u1*u3*u5*x25 - 2*u1*u3*u7*x25 - 3*u1*u3^(3:ℕ)*u5*x25^(2:ℕ) + 4*u1^(2:ℕ)*u2*u3*u4*x25^(2:ℕ) - u1^(2:ℕ)*u2^(2:ℕ)*u5*x25^(2:ℕ) + 3*u1^(2:ℕ)*u3^(2:ℕ)*u5*x25^(2:ℕ) + u1^(2:ℕ)*u7*x25 - u1^(3:ℕ)*u2*u4*x25^(2:ℕ) - u1^(3:ℕ)*u3*u5*x25^(2:ℕ) - 2*u2*u3*u4*x25 + 2*u2*u3^(3:ℕ)*u4*x25^(2:ℕ) + u2^(2:ℕ)*u5*x25 + u2^(2:ℕ)*u7*x25 + 2*u2^(3:ℕ)*u3*u4*x25^(2:ℕ) - u2^(4:ℕ)*u5*x25^(2:ℕ) - u3^(2:ℕ)*u5*x25 + u3^(2:ℕ)*u7*x25 + u3^(4:ℕ)*u5*x25^(2:ℕ) - u7 = 0 := by linear_combination (-u7)*h89 + (u5)*h90 + (2*u4)*h91
  have h93 : y8 = y19 := by linear_combination h77 - h78 + h92
  exact h93

/-- psi residue imaginary -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((((u 0) - (u 2)) * ((n 7) + ((u 1) * (u 9)))) + (((u 1) - (u 3)) * ((n 6) + ((u 0) * (u 9))))) = (((u 7) + ((u 2) * ((n 1) - ((1/2:ℝ) * ((u 1) * (u 8)))))) - ((u 3) * ((n 0) - ((1/2:ℝ) * ((u 0) * (u 8))))))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 0 10 rfl rfl), ← (Graph.input wf s u 2 12 rfl rfl), ← (Graph.input wf s u 1 11 rfl rfl), ← (Graph.input wf s u 9 19 rfl rfl), ← (Graph.input wf s u 3 13 rfl rfl), ← (Graph.input wf s u 7 17 rfl rfl), ← (Graph.input wf s u 8 18 rfl rfl)]
  exact core7 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 111) (g.valR s u 116) _ _ _ _ _ _ _ _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 20 (.bin .sub 10 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .sub 11 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 4 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 5 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 6 26 (.una .neg 21) rfl rfl) (Graph.row wf s u 7 27 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 8 28 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 30 (.bin .mul 18 29) rfl rfl) (Graph.row wf s u 11 31 (.bin .mul 10 30) rfl rfl) (Graph.row wf s u 12 32 (.bin .mul 14 27) rfl rfl) (Graph.row wf s u 13 33 (.bin .mul 15 28) rfl rfl) (Graph.row wf s u 14 34 (.bin .sub 32 33) rfl rfl) (Graph.row wf s u 15 35 (.bin .add 31 34) rfl rfl) (Graph.row wf s u 16 36 (.bin .mul 11 30) rfl rfl) (Graph.row wf s u 17 37 (.bin .mul 15 27) rfl rfl) (Graph.row wf s u 18 38 (.bin .mul 14 28) rfl rfl) (Graph.row wf s u 19 39 (.bin .add 37 38) rfl rfl) (Graph.row wf s u 20 40 (.bin .add 36 39) rfl rfl) (Graph.row wf s u 21 41 (.bin .mul 27 27) rfl rfl) (Graph.row wf s u 22 42 (.bin .mul 28 28) rfl rfl) (Graph.row wf s u 23 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 24 44 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 25 45 (.bin .add 44 44) rfl rfl) (Graph.row wf s u 26 46 (.una .neg 43) rfl rfl) (Graph.row wf s u 27 47 (.una .neg 45) rfl rfl) (Graph.row wf s u 50 70 (.una .neg 13) rfl rfl) (Graph.row wf s u 51 71 (.bin .mul 12 14) rfl rfl) (Graph.row wf s u 52 72 (.bin .mul 15 70) rfl rfl) (Graph.row wf s u 53 73 (.bin .sub 71 72) rfl rfl) (Graph.row wf s u 54 74 (.bin .mul 12 15) rfl rfl) (Graph.row wf s u 55 75 (.bin .mul 14 70) rfl rfl) (Graph.row wf s u 56 76 (.bin .add 74 75) rfl rfl) (Graph.row wf s u 57 77 (.una .neg 19) rfl rfl) (Graph.row wf s u 58 78 (.bin .mul 10 77) rfl rfl) (Graph.row wf s u 59 79 (.bin .mul 16 27) rfl rfl) (Graph.row wf s u 60 80 (.bin .mul 17 28) rfl rfl) (Graph.row wf s u 61 81 (.bin .sub 79 80) rfl rfl) (Graph.row wf s u 62 82 (.bin .add 78 81) rfl rfl) (Graph.row wf s u 63 83 (.bin .mul 46 73) rfl rfl) (Graph.row wf s u 64 84 (.bin .mul 47 76) rfl rfl) (Graph.row wf s u 65 85 (.bin .sub 83 84) rfl rfl) (Graph.row wf s u 66 86 (.bin .sub 82 85) rfl rfl) (Graph.row wf s u 67 87 (.bin .mul 11 77) rfl rfl) (Graph.row wf s u 68 88 (.bin .mul 17 27) rfl rfl) (Graph.row wf s u 69 89 (.bin .mul 16 28) rfl rfl) (Graph.row wf s u 70 90 (.bin .add 88 89) rfl rfl) (Graph.row wf s u 71 91 (.bin .add 87 90) rfl rfl) (Graph.row wf s u 72 92 (.bin .mul 46 76) rfl rfl) (Graph.row wf s u 73 93 (.bin .mul 47 73) rfl rfl) (Graph.row wf s u 74 94 (.bin .add 92 93) rfl rfl) (Graph.row wf s u 75 95 (.bin .sub 91 94) rfl rfl) (Graph.row wf s u 91 111 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 96 116 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (h.get 0 ⟨.ge, 10, 111⟩ rfl) (h.get 5 ⟨.le, 12, 116⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core8 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x116 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : ℝ)
    (ex20 : x20 = (u0 - u2))
    (ex21 : x21 = (u1 - u3))
    (ex22 : x22 = (x20 * x20))
    (ex23 : x23 = (x21 * x21))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (-x21))
    (ex27 : x27 = (x20 * x25))
    (ex28 : x28 = (x25 * x26))
    (ex29 : x29 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex30 : x30 = (u8 * x29))
    (ex41 : x41 = (x27 * x27))
    (ex42 : x42 = (x28 * x28))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x27 * x28))
    (ex45 : x45 = (x44 + x44))
    (ex46 : x46 = (-x43))
    (ex47 : x47 = (-x45))
    (ex48 : x48 = (u4 * x46))
    (ex49 : x49 = (u5 * x47))
    (ex50 : x50 = (x48 - x49))
    (ex51 : x51 = (x30 + x50))
    (ex52 : x52 = (u5 * x46))
    (ex53 : x53 = (u4 * x47))
    (ex54 : x54 = (x52 + x53))
    (ex55 : x55 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex56 : x56 = (x46 * x55))
    (ex57 : x57 = (x47 * x55))
    (ex58 : x58 = (x27 * x56))
    (ex59 : x59 = (x28 * x57))
    (ex60 : x60 = (x58 - x59))
    (ex61 : x61 = (x28 * x56))
    (ex62 : x62 = (x27 * x57))
    (ex63 : x63 = (x61 + x62))
    (ex70 : x70 = (-u3))
    (ex71 : x71 = (u2 * u4))
    (ex72 : x72 = (u5 * x70))
    (ex73 : x73 = (x71 - x72))
    (ex74 : x74 = (u2 * u5))
    (ex75 : x75 = (u4 * x70))
    (ex76 : x76 = (x74 + x75))
    (ex77 : x77 = (-u9))
    (ex78 : x78 = (u0 * x77))
    (ex79 : x79 = (u6 * x27))
    (ex80 : x80 = (u7 * x28))
    (ex81 : x81 = (x79 - x80))
    (ex82 : x82 = (x78 + x81))
    (ex83 : x83 = (x46 * x73))
    (ex84 : x84 = (x47 * x76))
    (ex85 : x85 = (x83 - x84))
    (ex86 : x86 = (x82 - x85))
    (ex96 : x96 = (u6 * x46))
    (ex97 : x97 = (u7 * x47))
    (ex98 : x98 = (x96 - x97))
    (ex99 : x99 = (x77 + x98))
    (ex100 : x100 = (x60 * x73))
    (ex101 : x101 = (x63 * x76))
    (ex102 : x102 = (x100 - x101))
    (ex103 : x103 = (x99 - x102))
    (ex104 : x104 = (u7 * x46))
    (ex105 : x105 = (u6 * x47))
    (ex106 : x106 = (x104 + x105))
    (ex107 : x107 = (x60 * x76))
    (ex108 : x108 = (x63 * x73))
    (ex109 : x109 = (x107 + x108))
    (ex110 : x110 = (x106 - x109))
    (ex111 : x111 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex116 : x116 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x111 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x116 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u2))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = (x103 + u9))
    (ey3 : y3 = (y0 * y2))
    (ey4 : y4 = (x110 * y1))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey7 : y7 = (u8 * y6))
    (ey8 : y8 = (x51 - y7))
    (ey9 : y9 = (u0 * u9))
    (ey10 : y10 = (x86 + y9))
    (ey11 : y11 = (u2 * y8))
    (ey12 : y12 = (x54 * u3))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (y13 - y10))
    : y5 = y14 := by
  have h0 : (0:ℝ) ≤ -3/4 + u0 := by linear_combination g0 - ex111
  have h5 : (0:ℝ) ≤ 5/8 - u2 := by linear_combination g5 + ex116
  have h36 : x30 = 1/2*u8 := by linear_combination ex30 + (u8)*ex29
  have h49 : x72 = -u3*u5 := by linear_combination ex72 + (u5)*ex70
  have h50 : x73 = u2*u4 + u3*u5 := by linear_combination ex73 + ex71 - h49
  have h51 : x75 = -u3*u4 := by linear_combination ex75 + (u4)*ex70
  have h52 : x76 = u2*u5 - u3*u4 := by linear_combination ex76 + ex74 + h51
  have h53 : x78 = -u0*u9 := by linear_combination ex78 + (u0)*ex77
  have h81 : y7 = 1/2*u8 := by linear_combination ey7 + (u8)*ey6
  have h88 : x24 = x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination ex24 + ex22 + ex23
  have h89 : x28 = -x21*x25 := by linear_combination ex28 + (x25)*ex26
  have h90 : x41 = x20^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex41 + (x27)*ex27 + (x20*x25)*ex27
  have h91 : x42 = x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex42 + (x28)*h89 + (-x21*x25)*h89
  have h92 : x43 = x20^(2:ℕ)*x25^(2:ℕ) - x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex43 + h90 - h91
  have h93 : x44 = -x20*x21*x25^(2:ℕ) := by linear_combination ex44 + (x28)*ex27 + (x20*x25)*h89
  have h94 : x45 = -2*x20*x21*x25^(2:ℕ) := by linear_combination ex45 + h93 + h93
  have h95 : x46 = -x20^(2:ℕ)*x25^(2:ℕ) + x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex46 - h92
  have h96 : x47 = 2*x20*x21*x25^(2:ℕ) := by linear_combination ex47 - h94
  have h97 : x48 = -u4*x20^(2:ℕ)*x25^(2:ℕ) + u4*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex48 + (u4)*h95
  have h98 : x49 = 2*u5*x20*x21*x25^(2:ℕ) := by linear_combination ex49 + (u5)*h96
  have h99 : x50 = -u4*x20^(2:ℕ)*x25^(2:ℕ) + u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u5*x20*x21*x25^(2:ℕ) := by linear_combination ex50 + h97 - h98
  have h100 : x51 = -u4*x20^(2:ℕ)*x25^(2:ℕ) + u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u5*x20*x21*x25^(2:ℕ) + x30 := by linear_combination ex51 + h99
  have h101 : x52 = -u5*x20^(2:ℕ)*x25^(2:ℕ) + u5*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex52 + (u5)*h95
  have h102 : x53 = 2*u4*x20*x21*x25^(2:ℕ) := by linear_combination ex53 + (u4)*h96
  have h103 : x54 = 2*u4*x20*x21*x25^(2:ℕ) - u5*x20^(2:ℕ)*x25^(2:ℕ) + u5*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex54 + h101 + h102
  have h104 : x56 = 2*x20^(2:ℕ)*x25^(2:ℕ) - 2*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex56 + (x55)*h95 + (-x20^(2:ℕ)*x25^(2:ℕ) + x21^(2:ℕ)*x25^(2:ℕ))*ex55
  have h105 : x57 = -4*x20*x21*x25^(2:ℕ) := by linear_combination ex57 + (x55)*h96 + (2*x20*x21*x25^(2:ℕ))*ex55
  have h106 : x58 = -2*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*x20^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex58 + (x56)*ex27 + (x20*x25)*h104
  have h107 : x59 = 4*x20*x21^(2:ℕ)*x25^(3:ℕ) := by linear_combination ex59 + (x57)*h89 + (-x21*x25)*h105
  have h108 : x60 = -6*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*x20^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex60 + h106 - h107
  have h109 : x61 = -2*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*x21^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex61 + (x56)*h89 + (-x21*x25)*h104
  have h110 : x62 = -4*x20^(2:ℕ)*x21*x25^(3:ℕ) := by linear_combination ex62 + (x57)*ex27 + (x20*x25)*h105
  have h111 : x63 = -6*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*x21^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex63 + h109 + h110
  have h112 : x79 = u6*x20*x25 := by linear_combination ex79 + (u6)*ex27
  have h113 : x80 = -u7*x21*x25 := by linear_combination ex80 + (u7)*h89
  have h114 : x81 = u6*x20*x25 + u7*x21*x25 := by linear_combination ex81 + h112 - h113
  have h115 : x82 = -u0*u9 + u6*x20*x25 + u7*x21*x25 := by linear_combination ex82 + h53 + h114
  have h116 : x83 = -u2*u4*x20^(2:ℕ)*x25^(2:ℕ) + u2*u4*x21^(2:ℕ)*x25^(2:ℕ) - u3*u5*x20^(2:ℕ)*x25^(2:ℕ) + u3*u5*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex83 + (x73)*h95 + (-x20^(2:ℕ)*x25^(2:ℕ) + x21^(2:ℕ)*x25^(2:ℕ))*h50
  have h117 : x84 = 2*u2*u5*x20*x21*x25^(2:ℕ) - 2*u3*u4*x20*x21*x25^(2:ℕ) := by linear_combination ex84 + (x76)*h96 + (2*x20*x21*x25^(2:ℕ))*h52
  have h118 : x85 = -u2*u4*x20^(2:ℕ)*x25^(2:ℕ) + u2*u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u2*u5*x20*x21*x25^(2:ℕ) + 2*u3*u4*x20*x21*x25^(2:ℕ) - u3*u5*x20^(2:ℕ)*x25^(2:ℕ) + u3*u5*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex85 + h116 - h117
  have h119 : x86 = -u0*u9 + u2*u4*x20^(2:ℕ)*x25^(2:ℕ) - u2*u4*x21^(2:ℕ)*x25^(2:ℕ) + 2*u2*u5*x20*x21*x25^(2:ℕ) - 2*u3*u4*x20*x21*x25^(2:ℕ) + u3*u5*x20^(2:ℕ)*x25^(2:ℕ) - u3*u5*x21^(2:ℕ)*x25^(2:ℕ) + u6*x20*x25 + u7*x21*x25 := by linear_combination ex86 + h115 - h118
  have h120 : x96 = -u6*x20^(2:ℕ)*x25^(2:ℕ) + u6*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex96 + (u6)*h95
  have h121 : x97 = 2*u7*x20*x21*x25^(2:ℕ) := by linear_combination ex97 + (u7)*h96
  have h122 : x98 = -u6*x20^(2:ℕ)*x25^(2:ℕ) + u6*x21^(2:ℕ)*x25^(2:ℕ) - 2*u7*x20*x21*x25^(2:ℕ) := by linear_combination ex98 + h120 - h121
  have h123 : x99 = -u6*x20^(2:ℕ)*x25^(2:ℕ) + u6*x21^(2:ℕ)*x25^(2:ℕ) - 2*u7*x20*x21*x25^(2:ℕ) - u9 := by linear_combination ex99 + ex77 + h122
  have h124 : x100 = -6*u2*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u2*u4*x20^(3:ℕ)*x25^(3:ℕ) - 6*u3*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u3*u5*x20^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex100 + (x73)*h108 + (-6*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*x20^(3:ℕ)*x25^(3:ℕ))*h50
  have h125 : x101 = -6*u2*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u2*u5*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u3*u4*x21^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex101 + (x76)*h111 + (-6*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*x21^(3:ℕ)*x25^(3:ℕ))*h52
  have h126 : x102 = -6*u2*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u2*u4*x20^(3:ℕ)*x25^(3:ℕ) + 6*u2*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u2*u5*x21^(3:ℕ)*x25^(3:ℕ) - 6*u3*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u3*u4*x21^(3:ℕ)*x25^(3:ℕ) - 6*u3*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u3*u5*x20^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex102 + h124 - h125
  have h127 : x103 = 6*u2*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u2*u4*x20^(3:ℕ)*x25^(3:ℕ) - 6*u2*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u2*u5*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u3*u4*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u3*u5*x20^(3:ℕ)*x25^(3:ℕ) - u6*x20^(2:ℕ)*x25^(2:ℕ) + u6*x21^(2:ℕ)*x25^(2:ℕ) - 2*u7*x20*x21*x25^(2:ℕ) - u9 := by linear_combination ex103 + h123 - h126
  have h128 : x104 = -u7*x20^(2:ℕ)*x25^(2:ℕ) + u7*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex104 + (u7)*h95
  have h129 : x105 = 2*u6*x20*x21*x25^(2:ℕ) := by linear_combination ex105 + (u6)*h96
  have h130 : x106 = 2*u6*x20*x21*x25^(2:ℕ) - u7*x20^(2:ℕ)*x25^(2:ℕ) + u7*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex106 + h128 + h129
  have h131 : x107 = -6*u2*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u2*u5*x20^(3:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u3*u4*x20^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex107 + (x76)*h108 + (-6*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*x20^(3:ℕ)*x25^(3:ℕ))*h52
  have h132 : x108 = -6*u2*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u2*u4*x21^(3:ℕ)*x25^(3:ℕ) - 6*u3*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u3*u5*x21^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex108 + (x73)*h111 + (-6*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*x21^(3:ℕ)*x25^(3:ℕ))*h50
  have h133 : x109 = -6*u2*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u2*u4*x21^(3:ℕ)*x25^(3:ℕ) - 6*u2*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u2*u5*x20^(3:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u3*u4*x20^(3:ℕ)*x25^(3:ℕ) - 6*u3*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u3*u5*x21^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex109 + h131 + h132
  have h134 : x110 = 6*u2*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u2*u4*x21^(3:ℕ)*x25^(3:ℕ) + 6*u2*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u2*u5*x20^(3:ℕ)*x25^(3:ℕ) - 6*u3*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u3*u4*x20^(3:ℕ)*x25^(3:ℕ) + 6*u3*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u3*u5*x21^(3:ℕ)*x25^(3:ℕ) + 2*u6*x20*x21*x25^(2:ℕ) - u7*x20^(2:ℕ)*x25^(2:ℕ) + u7*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex110 + h130 - h133
  have h135 : y0 = x20 := by linear_combination ey0 - ex20
  have h136 : y1 = x21 := by linear_combination ey1 - ex21
  have h137 : y2 = 6*u2*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u2*u4*x20^(3:ℕ)*x25^(3:ℕ) - 6*u2*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u2*u5*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u3*u4*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u3*u5*x20^(3:ℕ)*x25^(3:ℕ) - u6*x20^(2:ℕ)*x25^(2:ℕ) + u6*x21^(2:ℕ)*x25^(2:ℕ) - 2*u7*x20*x21*x25^(2:ℕ) := by linear_combination ey2 + h127
  have h138 : y3 = 6*u2*u4*x20^(2:ℕ)*x21^(2:ℕ)*x25^(3:ℕ) - 2*u2*u4*x20^(4:ℕ)*x25^(3:ℕ) + 2*u2*u5*x20*x21^(3:ℕ)*x25^(3:ℕ) - 6*u2*u5*x20^(3:ℕ)*x21*x25^(3:ℕ) - 2*u3*u4*x20*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20^(3:ℕ)*x21*x25^(3:ℕ) + 6*u3*u5*x20^(2:ℕ)*x21^(2:ℕ)*x25^(3:ℕ) - 2*u3*u5*x20^(4:ℕ)*x25^(3:ℕ) + u6*x20*x21^(2:ℕ)*x25^(2:ℕ) - u6*x20^(3:ℕ)*x25^(2:ℕ) - 2*u7*x20^(2:ℕ)*x21*x25^(2:ℕ) := by linear_combination ey3 + (y2)*h135 + (x20)*h137
  have h139 : y4 = 6*u2*u4*x20^(2:ℕ)*x21^(2:ℕ)*x25^(3:ℕ) - 2*u2*u4*x21^(4:ℕ)*x25^(3:ℕ) + 6*u2*u5*x20*x21^(3:ℕ)*x25^(3:ℕ) - 2*u2*u5*x20^(3:ℕ)*x21*x25^(3:ℕ) - 6*u3*u4*x20*x21^(3:ℕ)*x25^(3:ℕ) + 2*u3*u4*x20^(3:ℕ)*x21*x25^(3:ℕ) + 6*u3*u5*x20^(2:ℕ)*x21^(2:ℕ)*x25^(3:ℕ) - 2*u3*u5*x21^(4:ℕ)*x25^(3:ℕ) + 2*u6*x20*x21^(2:ℕ)*x25^(2:ℕ) - u7*x20^(2:ℕ)*x21*x25^(2:ℕ) + u7*x21^(3:ℕ)*x25^(2:ℕ) := by linear_combination ey4 + (y1)*h134 + (6*u2*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u2*u4*x21^(3:ℕ)*x25^(3:ℕ) + 6*u2*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u2*u5*x20^(3:ℕ)*x25^(3:ℕ) - 6*u3*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u3*u4*x20^(3:ℕ)*x25^(3:ℕ) + 6*u3*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u3*u5*x21^(3:ℕ)*x25^(3:ℕ) + 2*u6*x20*x21*x25^(2:ℕ) - u7*x20^(2:ℕ)*x25^(2:ℕ) + u7*x21^(2:ℕ)*x25^(2:ℕ))*h136
  have h140 : y5 = -2*u2*u4*x20^(4:ℕ)*x25^(3:ℕ) + 2*u2*u4*x21^(4:ℕ)*x25^(3:ℕ) - 4*u2*u5*x20*x21^(3:ℕ)*x25^(3:ℕ) - 4*u2*u5*x20^(3:ℕ)*x21*x25^(3:ℕ) + 4*u3*u4*x20*x21^(3:ℕ)*x25^(3:ℕ) + 4*u3*u4*x20^(3:ℕ)*x21*x25^(3:ℕ) - 2*u3*u5*x20^(4:ℕ)*x25^(3:ℕ) + 2*u3*u5*x21^(4:ℕ)*x25^(3:ℕ) - u6*x20*x21^(2:ℕ)*x25^(2:ℕ) - u6*x20^(3:ℕ)*x25^(2:ℕ) - u7*x20^(2:ℕ)*x21*x25^(2:ℕ) - u7*x21^(3:ℕ)*x25^(2:ℕ) := by linear_combination ey5 + h138 - h139
  have h141 : y7 = x30 := by linear_combination h81 - h36
  have h142 : y8 = -u4*x20^(2:ℕ)*x25^(2:ℕ) + u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u5*x20*x21*x25^(2:ℕ) := by linear_combination ey8 + h100 - h141
  have h143 : y10 = u2*u4*x20^(2:ℕ)*x25^(2:ℕ) - u2*u4*x21^(2:ℕ)*x25^(2:ℕ) + 2*u2*u5*x20*x21*x25^(2:ℕ) - 2*u3*u4*x20*x21*x25^(2:ℕ) + u3*u5*x20^(2:ℕ)*x25^(2:ℕ) - u3*u5*x21^(2:ℕ)*x25^(2:ℕ) + u6*x20*x25 + u7*x21*x25 := by linear_combination ey10 + h119 + ey9
  have h144 : y11 = -u2*u4*x20^(2:ℕ)*x25^(2:ℕ) + u2*u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u2*u5*x20*x21*x25^(2:ℕ) := by linear_combination ey11 + (u2)*h142
  have h145 : y12 = 2*u3*u4*x20*x21*x25^(2:ℕ) - u3*u5*x20^(2:ℕ)*x25^(2:ℕ) + u3*u5*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ey12 + (u3)*h103
  have h146 : y13 = -u2*u4*x20^(2:ℕ)*x25^(2:ℕ) + u2*u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u2*u5*x20*x21*x25^(2:ℕ) + 2*u3*u4*x20*x21*x25^(2:ℕ) - u3*u5*x20^(2:ℕ)*x25^(2:ℕ) + u3*u5*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ey13 + h144 + h145
  have h147 : y14 = -2*u2*u4*x20^(2:ℕ)*x25^(2:ℕ) + 2*u2*u4*x21^(2:ℕ)*x25^(2:ℕ) - 4*u2*u5*x20*x21*x25^(2:ℕ) + 4*u3*u4*x20*x21*x25^(2:ℕ) - 2*u3*u5*x20^(2:ℕ)*x25^(2:ℕ) + 2*u3*u5*x21^(2:ℕ)*x25^(2:ℕ) - u6*x20*x25 - u7*x21*x25 := by linear_combination ey14 + h146 - h143
  have h148 : (0:ℝ) < u0 := by linear_combination h0
  have h149 : (0:ℝ) < u0 - u2 := by linear_combination 5/6*h0 + h5 + 1/6*h148
  have h150 : (0:ℝ) < x20 := by linear_combination h149 - ex20
  have h151 : (0:ℝ) < x22 := by linear_combination (mul_pos h150 h150) - ex22
  have h152 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x21) - ex23
  have h155 : (0:ℝ) < x24 := by linear_combination h151 + h152 - ex24
  have h156 : (0:ℝ) < x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination h155 + h88
  have h157 : (x20^(2:ℕ) + x21^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h155.ne') + (-x25)*h88
  have h158 : x20*x21^(2:ℕ)*x25^(2:ℕ) - x20*x25 + x20^(3:ℕ)*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h156 2).ne' (by linear_combination ((x20*x21^(2:ℕ) + x20^(3:ℕ))*(x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ)) + (-x20)*(x20^(2:ℕ) + x21^(2:ℕ))^(1:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ)))*h157)
  have h159 : x20^(2:ℕ)*x21*x25^(2:ℕ) - x21*x25 + x21^(3:ℕ)*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h156 2).ne' (by linear_combination ((x20^(2:ℕ)*x21 + x21^(3:ℕ))*(x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ)) + (-x21)*(x20^(2:ℕ) + x21^(2:ℕ))^(1:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ)))*h157)
  have h160 : x20^(2:ℕ)*x25^(2:ℕ) - x20^(4:ℕ)*x25^(3:ℕ) - x21^(2:ℕ)*x25^(2:ℕ) + x21^(4:ℕ)*x25^(3:ℕ) = 0 := zero_of_mul (pow_pos h156 3).ne' (by linear_combination ((-x20^(4:ℕ) + x21^(4:ℕ))*(x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(2:ℕ)) + (x20^(2:ℕ) - x21^(2:ℕ))*(x20^(2:ℕ) + x21^(2:ℕ))^(1:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ)))*h157)
  have h161 : x20*x21*x25^(2:ℕ) - x20*x21^(3:ℕ)*x25^(3:ℕ) - x20^(3:ℕ)*x21*x25^(3:ℕ) = 0 := zero_of_mul (pow_pos h156 3).ne' (by linear_combination ((-x20*x21^(3:ℕ) - x20^(3:ℕ)*x21)*(x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(2:ℕ)) + (x20*x21)*(x20^(2:ℕ) + x21^(2:ℕ))^(1:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ)))*h157)
  have h162 : 2*u2*u4*x20^(2:ℕ)*x25^(2:ℕ) - 2*u2*u4*x20^(4:ℕ)*x25^(3:ℕ) - 2*u2*u4*x21^(2:ℕ)*x25^(2:ℕ) + 2*u2*u4*x21^(4:ℕ)*x25^(3:ℕ) + 4*u2*u5*x20*x21*x25^(2:ℕ) - 4*u2*u5*x20*x21^(3:ℕ)*x25^(3:ℕ) - 4*u2*u5*x20^(3:ℕ)*x21*x25^(3:ℕ) - 4*u3*u4*x20*x21*x25^(2:ℕ) + 4*u3*u4*x20*x21^(3:ℕ)*x25^(3:ℕ) + 4*u3*u4*x20^(3:ℕ)*x21*x25^(3:ℕ) + 2*u3*u5*x20^(2:ℕ)*x25^(2:ℕ) - 2*u3*u5*x20^(4:ℕ)*x25^(3:ℕ) - 2*u3*u5*x21^(2:ℕ)*x25^(2:ℕ) + 2*u3*u5*x21^(4:ℕ)*x25^(3:ℕ) - u6*x20*x21^(2:ℕ)*x25^(2:ℕ) + u6*x20*x25 - u6*x20^(3:ℕ)*x25^(2:ℕ) - u7*x20^(2:ℕ)*x21*x25^(2:ℕ) + u7*x21*x25 - u7*x21^(3:ℕ)*x25^(2:ℕ) = 0 := by linear_combination (-u6)*h158 + (-u7)*h159 + (2*u2*u4 + 2*u3*u5)*h160 + (4*u2*u5 - 4*u3*u4)*h161
  have h163 : y5 = y14 := by linear_combination h140 - h147 + h162
  exact h163

/-- psi first derivative real -/
def Fact8 (s u n : Nat → ℝ) : Prop := ((((u 0) - (u 2)) * ((n 8) + (u 9))) - ((n 9) * ((u 1) - (u 3)))) = ((((u 2) * ((n 2) - ((u 8) * (1/2:ℝ)))) + ((n 3) * (u 3))) - ((n 6) + ((u 0) * (u 9))))

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.input wf s u 0 10 rfl rfl), ← (Graph.input wf s u 2 12 rfl rfl), ← (Graph.input wf s u 9 19 rfl rfl), ← (Graph.input wf s u 1 11 rfl rfl), ← (Graph.input wf s u 3 13 rfl rfl), ← (Graph.input wf s u 8 18 rfl rfl)]
  exact core8 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 116) _ _ _ _ _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 20 (.bin .sub 10 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .sub 11 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 4 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 5 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 6 26 (.una .neg 21) rfl rfl) (Graph.row wf s u 7 27 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 8 28 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 30 (.bin .mul 18 29) rfl rfl) (Graph.row wf s u 21 41 (.bin .mul 27 27) rfl rfl) (Graph.row wf s u 22 42 (.bin .mul 28 28) rfl rfl) (Graph.row wf s u 23 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 24 44 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 25 45 (.bin .add 44 44) rfl rfl) (Graph.row wf s u 26 46 (.una .neg 43) rfl rfl) (Graph.row wf s u 27 47 (.una .neg 45) rfl rfl) (Graph.row wf s u 28 48 (.bin .mul 14 46) rfl rfl) (Graph.row wf s u 29 49 (.bin .mul 15 47) rfl rfl) (Graph.row wf s u 30 50 (.bin .sub 48 49) rfl rfl) (Graph.row wf s u 31 51 (.bin .add 30 50) rfl rfl) (Graph.row wf s u 32 52 (.bin .mul 15 46) rfl rfl) (Graph.row wf s u 33 53 (.bin .mul 14 47) rfl rfl) (Graph.row wf s u 34 54 (.bin .add 52 53) rfl rfl) (Graph.row wf s u 35 55 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 36 56 (.bin .mul 46 55) rfl rfl) (Graph.row wf s u 37 57 (.bin .mul 47 55) rfl rfl) (Graph.row wf s u 38 58 (.bin .mul 27 56) rfl rfl) (Graph.row wf s u 39 59 (.bin .mul 28 57) rfl rfl) (Graph.row wf s u 40 60 (.bin .sub 58 59) rfl rfl) (Graph.row wf s u 41 61 (.bin .mul 28 56) rfl rfl) (Graph.row wf s u 42 62 (.bin .mul 27 57) rfl rfl) (Graph.row wf s u 43 63 (.bin .add 61 62) rfl rfl) (Graph.row wf s u 50 70 (.una .neg 13) rfl rfl) (Graph.row wf s u 51 71 (.bin .mul 12 14) rfl rfl) (Graph.row wf s u 52 72 (.bin .mul 15 70) rfl rfl) (Graph.row wf s u 53 73 (.bin .sub 71 72) rfl rfl) (Graph.row wf s u 54 74 (.bin .mul 12 15) rfl rfl) (Graph.row wf s u 55 75 (.bin .mul 14 70) rfl rfl) (Graph.row wf s u 56 76 (.bin .add 74 75) rfl rfl) (Graph.row wf s u 57 77 (.una .neg 19) rfl rfl) (Graph.row wf s u 58 78 (.bin .mul 10 77) rfl rfl) (Graph.row wf s u 59 79 (.bin .mul 16 27) rfl rfl) (Graph.row wf s u 60 80 (.bin .mul 17 28) rfl rfl) (Graph.row wf s u 61 81 (.bin .sub 79 80) rfl rfl) (Graph.row wf s u 62 82 (.bin .add 78 81) rfl rfl) (Graph.row wf s u 63 83 (.bin .mul 46 73) rfl rfl) (Graph.row wf s u 64 84 (.bin .mul 47 76) rfl rfl) (Graph.row wf s u 65 85 (.bin .sub 83 84) rfl rfl) (Graph.row wf s u 66 86 (.bin .sub 82 85) rfl rfl) (Graph.row wf s u 76 96 (.bin .mul 16 46) rfl rfl) (Graph.row wf s u 77 97 (.bin .mul 17 47) rfl rfl) (Graph.row wf s u 78 98 (.bin .sub 96 97) rfl rfl) (Graph.row wf s u 79 99 (.bin .add 77 98) rfl rfl) (Graph.row wf s u 80 100 (.bin .mul 60 73) rfl rfl) (Graph.row wf s u 81 101 (.bin .mul 63 76) rfl rfl) (Graph.row wf s u 82 102 (.bin .sub 100 101) rfl rfl) (Graph.row wf s u 83 103 (.bin .sub 99 102) rfl rfl) (Graph.row wf s u 84 104 (.bin .mul 17 46) rfl rfl) (Graph.row wf s u 85 105 (.bin .mul 16 47) rfl rfl) (Graph.row wf s u 86 106 (.bin .add 104 105) rfl rfl) (Graph.row wf s u 87 107 (.bin .mul 60 76) rfl rfl) (Graph.row wf s u 88 108 (.bin .mul 63 73) rfl rfl) (Graph.row wf s u 89 109 (.bin .add 107 108) rfl rfl) (Graph.row wf s u 90 110 (.bin .sub 106 109) rfl rfl) (Graph.row wf s u 91 111 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 96 116 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (h.get 0 ⟨.ge, 10, 111⟩ rfl) (h.get 5 ⟨.le, 12, 116⟩ rfl) rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core9 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x70 x71 x72 x73 x74 x75 x76 x77 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x116 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : ℝ)
    (ex20 : x20 = (u0 - u2))
    (ex21 : x21 = (u1 - u3))
    (ex22 : x22 = (x20 * x20))
    (ex23 : x23 = (x21 * x21))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (-x21))
    (ex27 : x27 = (x20 * x25))
    (ex28 : x28 = (x25 * x26))
    (ex29 : x29 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex30 : x30 = (u8 * x29))
    (ex41 : x41 = (x27 * x27))
    (ex42 : x42 = (x28 * x28))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x27 * x28))
    (ex45 : x45 = (x44 + x44))
    (ex46 : x46 = (-x43))
    (ex47 : x47 = (-x45))
    (ex48 : x48 = (u4 * x46))
    (ex49 : x49 = (u5 * x47))
    (ex50 : x50 = (x48 - x49))
    (ex51 : x51 = (x30 + x50))
    (ex52 : x52 = (u5 * x46))
    (ex53 : x53 = (u4 * x47))
    (ex54 : x54 = (x52 + x53))
    (ex55 : x55 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex56 : x56 = (x46 * x55))
    (ex57 : x57 = (x47 * x55))
    (ex58 : x58 = (x27 * x56))
    (ex59 : x59 = (x28 * x57))
    (ex60 : x60 = (x58 - x59))
    (ex61 : x61 = (x28 * x56))
    (ex62 : x62 = (x27 * x57))
    (ex63 : x63 = (x61 + x62))
    (ex70 : x70 = (-u3))
    (ex71 : x71 = (u2 * u4))
    (ex72 : x72 = (u5 * x70))
    (ex73 : x73 = (x71 - x72))
    (ex74 : x74 = (u2 * u5))
    (ex75 : x75 = (u4 * x70))
    (ex76 : x76 = (x74 + x75))
    (ex77 : x77 = (-u9))
    (ex87 : x87 = (u1 * x77))
    (ex88 : x88 = (u7 * x27))
    (ex89 : x89 = (u6 * x28))
    (ex90 : x90 = (x88 + x89))
    (ex91 : x91 = (x87 + x90))
    (ex92 : x92 = (x46 * x76))
    (ex93 : x93 = (x47 * x73))
    (ex94 : x94 = (x92 + x93))
    (ex95 : x95 = (x91 - x94))
    (ex96 : x96 = (u6 * x46))
    (ex97 : x97 = (u7 * x47))
    (ex98 : x98 = (x96 - x97))
    (ex99 : x99 = (x77 + x98))
    (ex100 : x100 = (x60 * x73))
    (ex101 : x101 = (x63 * x76))
    (ex102 : x102 = (x100 - x101))
    (ex103 : x103 = (x99 - x102))
    (ex104 : x104 = (u7 * x46))
    (ex105 : x105 = (u6 * x47))
    (ex106 : x106 = (x104 + x105))
    (ex107 : x107 = (x60 * x76))
    (ex108 : x108 = (x63 * x73))
    (ex109 : x109 = (x107 + x108))
    (ex110 : x110 = (x106 - x109))
    (ex111 : x111 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex116 : x116 = ((5:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x111 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x116 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u2))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = (x103 + u9))
    (ey3 : y3 = (x110 * y0))
    (ey4 : y4 = (y1 * y2))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey7 : y7 = (u8 * y6))
    (ey8 : y8 = (x51 - y7))
    (ey9 : y9 = (u1 * u9))
    (ey10 : y10 = (x95 + y9))
    (ey11 : y11 = (x54 * u2))
    (ey12 : y12 = (u3 * y8))
    (ey13 : y13 = (y11 - y12))
    (ey14 : y14 = (y13 - y10))
    : y5 = y14 := by
  have h0 : (0:ℝ) ≤ -3/4 + u0 := by linear_combination g0 - ex111
  have h5 : (0:ℝ) ≤ 5/8 - u2 := by linear_combination g5 + ex116
  have h36 : x30 = 1/2*u8 := by linear_combination ex30 + (u8)*ex29
  have h49 : x72 = -u3*u5 := by linear_combination ex72 + (u5)*ex70
  have h50 : x73 = u2*u4 + u3*u5 := by linear_combination ex73 + ex71 - h49
  have h51 : x75 = -u3*u4 := by linear_combination ex75 + (u4)*ex70
  have h52 : x76 = u2*u5 - u3*u4 := by linear_combination ex76 + ex74 + h51
  have h53 : x87 = -u1*u9 := by linear_combination ex87 + (u1)*ex77
  have h82 : y7 = 1/2*u8 := by linear_combination ey7 + (u8)*ey6
  have h88 : x24 = x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination ex24 + ex22 + ex23
  have h89 : x28 = -x21*x25 := by linear_combination ex28 + (x25)*ex26
  have h90 : x41 = x20^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex41 + (x27)*ex27 + (x20*x25)*ex27
  have h91 : x42 = x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex42 + (x28)*h89 + (-x21*x25)*h89
  have h92 : x43 = x20^(2:ℕ)*x25^(2:ℕ) - x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex43 + h90 - h91
  have h93 : x44 = -x20*x21*x25^(2:ℕ) := by linear_combination ex44 + (x28)*ex27 + (x20*x25)*h89
  have h94 : x45 = -2*x20*x21*x25^(2:ℕ) := by linear_combination ex45 + h93 + h93
  have h95 : x46 = -x20^(2:ℕ)*x25^(2:ℕ) + x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex46 - h92
  have h96 : x47 = 2*x20*x21*x25^(2:ℕ) := by linear_combination ex47 - h94
  have h97 : x48 = -u4*x20^(2:ℕ)*x25^(2:ℕ) + u4*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex48 + (u4)*h95
  have h98 : x49 = 2*u5*x20*x21*x25^(2:ℕ) := by linear_combination ex49 + (u5)*h96
  have h99 : x50 = -u4*x20^(2:ℕ)*x25^(2:ℕ) + u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u5*x20*x21*x25^(2:ℕ) := by linear_combination ex50 + h97 - h98
  have h100 : x51 = -u4*x20^(2:ℕ)*x25^(2:ℕ) + u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u5*x20*x21*x25^(2:ℕ) + x30 := by linear_combination ex51 + h99
  have h101 : x52 = -u5*x20^(2:ℕ)*x25^(2:ℕ) + u5*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex52 + (u5)*h95
  have h102 : x53 = 2*u4*x20*x21*x25^(2:ℕ) := by linear_combination ex53 + (u4)*h96
  have h103 : x54 = 2*u4*x20*x21*x25^(2:ℕ) - u5*x20^(2:ℕ)*x25^(2:ℕ) + u5*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex54 + h101 + h102
  have h104 : x56 = 2*x20^(2:ℕ)*x25^(2:ℕ) - 2*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex56 + (x55)*h95 + (-x20^(2:ℕ)*x25^(2:ℕ) + x21^(2:ℕ)*x25^(2:ℕ))*ex55
  have h105 : x57 = -4*x20*x21*x25^(2:ℕ) := by linear_combination ex57 + (x55)*h96 + (2*x20*x21*x25^(2:ℕ))*ex55
  have h106 : x58 = -2*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*x20^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex58 + (x56)*ex27 + (x20*x25)*h104
  have h107 : x59 = 4*x20*x21^(2:ℕ)*x25^(3:ℕ) := by linear_combination ex59 + (x57)*h89 + (-x21*x25)*h105
  have h108 : x60 = -6*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*x20^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex60 + h106 - h107
  have h109 : x61 = -2*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*x21^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex61 + (x56)*h89 + (-x21*x25)*h104
  have h110 : x62 = -4*x20^(2:ℕ)*x21*x25^(3:ℕ) := by linear_combination ex62 + (x57)*ex27 + (x20*x25)*h105
  have h111 : x63 = -6*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*x21^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex63 + h109 + h110
  have h112 : x88 = u7*x20*x25 := by linear_combination ex88 + (u7)*ex27
  have h113 : x89 = -u6*x21*x25 := by linear_combination ex89 + (u6)*h89
  have h114 : x90 = -u6*x21*x25 + u7*x20*x25 := by linear_combination ex90 + h112 + h113
  have h115 : x91 = -u1*u9 - u6*x21*x25 + u7*x20*x25 := by linear_combination ex91 + h53 + h114
  have h116 : x92 = -u2*u5*x20^(2:ℕ)*x25^(2:ℕ) + u2*u5*x21^(2:ℕ)*x25^(2:ℕ) + u3*u4*x20^(2:ℕ)*x25^(2:ℕ) - u3*u4*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex92 + (x76)*h95 + (-x20^(2:ℕ)*x25^(2:ℕ) + x21^(2:ℕ)*x25^(2:ℕ))*h52
  have h117 : x93 = 2*u2*u4*x20*x21*x25^(2:ℕ) + 2*u3*u5*x20*x21*x25^(2:ℕ) := by linear_combination ex93 + (x73)*h96 + (2*x20*x21*x25^(2:ℕ))*h50
  have h118 : x94 = 2*u2*u4*x20*x21*x25^(2:ℕ) - u2*u5*x20^(2:ℕ)*x25^(2:ℕ) + u2*u5*x21^(2:ℕ)*x25^(2:ℕ) + u3*u4*x20^(2:ℕ)*x25^(2:ℕ) - u3*u4*x21^(2:ℕ)*x25^(2:ℕ) + 2*u3*u5*x20*x21*x25^(2:ℕ) := by linear_combination ex94 + h116 + h117
  have h119 : x95 = -u1*u9 - 2*u2*u4*x20*x21*x25^(2:ℕ) + u2*u5*x20^(2:ℕ)*x25^(2:ℕ) - u2*u5*x21^(2:ℕ)*x25^(2:ℕ) - u3*u4*x20^(2:ℕ)*x25^(2:ℕ) + u3*u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u3*u5*x20*x21*x25^(2:ℕ) - u6*x21*x25 + u7*x20*x25 := by linear_combination ex95 + h115 - h118
  have h120 : x96 = -u6*x20^(2:ℕ)*x25^(2:ℕ) + u6*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex96 + (u6)*h95
  have h121 : x97 = 2*u7*x20*x21*x25^(2:ℕ) := by linear_combination ex97 + (u7)*h96
  have h122 : x98 = -u6*x20^(2:ℕ)*x25^(2:ℕ) + u6*x21^(2:ℕ)*x25^(2:ℕ) - 2*u7*x20*x21*x25^(2:ℕ) := by linear_combination ex98 + h120 - h121
  have h123 : x99 = -u6*x20^(2:ℕ)*x25^(2:ℕ) + u6*x21^(2:ℕ)*x25^(2:ℕ) - 2*u7*x20*x21*x25^(2:ℕ) - u9 := by linear_combination ex99 + ex77 + h122
  have h124 : x100 = -6*u2*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u2*u4*x20^(3:ℕ)*x25^(3:ℕ) - 6*u3*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u3*u5*x20^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex100 + (x73)*h108 + (-6*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*x20^(3:ℕ)*x25^(3:ℕ))*h50
  have h125 : x101 = -6*u2*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u2*u5*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u3*u4*x21^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex101 + (x76)*h111 + (-6*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*x21^(3:ℕ)*x25^(3:ℕ))*h52
  have h126 : x102 = -6*u2*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u2*u4*x20^(3:ℕ)*x25^(3:ℕ) + 6*u2*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u2*u5*x21^(3:ℕ)*x25^(3:ℕ) - 6*u3*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u3*u4*x21^(3:ℕ)*x25^(3:ℕ) - 6*u3*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u3*u5*x20^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex102 + h124 - h125
  have h127 : x103 = 6*u2*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u2*u4*x20^(3:ℕ)*x25^(3:ℕ) - 6*u2*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u2*u5*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u3*u4*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u3*u5*x20^(3:ℕ)*x25^(3:ℕ) - u6*x20^(2:ℕ)*x25^(2:ℕ) + u6*x21^(2:ℕ)*x25^(2:ℕ) - 2*u7*x20*x21*x25^(2:ℕ) - u9 := by linear_combination ex103 + h123 - h126
  have h128 : x104 = -u7*x20^(2:ℕ)*x25^(2:ℕ) + u7*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex104 + (u7)*h95
  have h129 : x105 = 2*u6*x20*x21*x25^(2:ℕ) := by linear_combination ex105 + (u6)*h96
  have h130 : x106 = 2*u6*x20*x21*x25^(2:ℕ) - u7*x20^(2:ℕ)*x25^(2:ℕ) + u7*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex106 + h128 + h129
  have h131 : x107 = -6*u2*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u2*u5*x20^(3:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u3*u4*x20^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex107 + (x76)*h108 + (-6*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*x20^(3:ℕ)*x25^(3:ℕ))*h52
  have h132 : x108 = -6*u2*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u2*u4*x21^(3:ℕ)*x25^(3:ℕ) - 6*u3*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u3*u5*x21^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex108 + (x73)*h111 + (-6*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*x21^(3:ℕ)*x25^(3:ℕ))*h50
  have h133 : x109 = -6*u2*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u2*u4*x21^(3:ℕ)*x25^(3:ℕ) - 6*u2*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u2*u5*x20^(3:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u3*u4*x20^(3:ℕ)*x25^(3:ℕ) - 6*u3*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u3*u5*x21^(3:ℕ)*x25^(3:ℕ) := by linear_combination ex109 + h131 + h132
  have h134 : x110 = 6*u2*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u2*u4*x21^(3:ℕ)*x25^(3:ℕ) + 6*u2*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u2*u5*x20^(3:ℕ)*x25^(3:ℕ) - 6*u3*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u3*u4*x20^(3:ℕ)*x25^(3:ℕ) + 6*u3*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u3*u5*x21^(3:ℕ)*x25^(3:ℕ) + 2*u6*x20*x21*x25^(2:ℕ) - u7*x20^(2:ℕ)*x25^(2:ℕ) + u7*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ex110 + h130 - h133
  have h135 : y0 = x20 := by linear_combination ey0 - ex20
  have h136 : y1 = x21 := by linear_combination ey1 - ex21
  have h137 : y2 = 6*u2*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u2*u4*x20^(3:ℕ)*x25^(3:ℕ) - 6*u2*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) + 2*u2*u5*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u3*u4*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u3*u5*x20^(3:ℕ)*x25^(3:ℕ) - u6*x20^(2:ℕ)*x25^(2:ℕ) + u6*x21^(2:ℕ)*x25^(2:ℕ) - 2*u7*x20*x21*x25^(2:ℕ) := by linear_combination ey2 + h127
  have h138 : y3 = -2*u2*u4*x20*x21^(3:ℕ)*x25^(3:ℕ) + 6*u2*u4*x20^(3:ℕ)*x21*x25^(3:ℕ) + 6*u2*u5*x20^(2:ℕ)*x21^(2:ℕ)*x25^(3:ℕ) - 2*u2*u5*x20^(4:ℕ)*x25^(3:ℕ) - 6*u3*u4*x20^(2:ℕ)*x21^(2:ℕ)*x25^(3:ℕ) + 2*u3*u4*x20^(4:ℕ)*x25^(3:ℕ) - 2*u3*u5*x20*x21^(3:ℕ)*x25^(3:ℕ) + 6*u3*u5*x20^(3:ℕ)*x21*x25^(3:ℕ) + 2*u6*x20^(2:ℕ)*x21*x25^(2:ℕ) + u7*x20*x21^(2:ℕ)*x25^(2:ℕ) - u7*x20^(3:ℕ)*x25^(2:ℕ) := by linear_combination ey3 + (y0)*h134 + (6*u2*u4*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u2*u4*x21^(3:ℕ)*x25^(3:ℕ) + 6*u2*u5*x20*x21^(2:ℕ)*x25^(3:ℕ) - 2*u2*u5*x20^(3:ℕ)*x25^(3:ℕ) - 6*u3*u4*x20*x21^(2:ℕ)*x25^(3:ℕ) + 2*u3*u4*x20^(3:ℕ)*x25^(3:ℕ) + 6*u3*u5*x20^(2:ℕ)*x21*x25^(3:ℕ) - 2*u3*u5*x21^(3:ℕ)*x25^(3:ℕ) + 2*u6*x20*x21*x25^(2:ℕ) - u7*x20^(2:ℕ)*x25^(2:ℕ) + u7*x21^(2:ℕ)*x25^(2:ℕ))*h135
  have h139 : y4 = 6*u2*u4*x20*x21^(3:ℕ)*x25^(3:ℕ) - 2*u2*u4*x20^(3:ℕ)*x21*x25^(3:ℕ) - 6*u2*u5*x20^(2:ℕ)*x21^(2:ℕ)*x25^(3:ℕ) + 2*u2*u5*x21^(4:ℕ)*x25^(3:ℕ) + 6*u3*u4*x20^(2:ℕ)*x21^(2:ℕ)*x25^(3:ℕ) - 2*u3*u4*x21^(4:ℕ)*x25^(3:ℕ) + 6*u3*u5*x20*x21^(3:ℕ)*x25^(3:ℕ) - 2*u3*u5*x20^(3:ℕ)*x21*x25^(3:ℕ) - u6*x20^(2:ℕ)*x21*x25^(2:ℕ) + u6*x21^(3:ℕ)*x25^(2:ℕ) - 2*u7*x20*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ey4 + (y2)*h136 + (x21)*h137
  have h140 : y5 = 4*u2*u4*x20*x21^(3:ℕ)*x25^(3:ℕ) + 4*u2*u4*x20^(3:ℕ)*x21*x25^(3:ℕ) - 2*u2*u5*x20^(4:ℕ)*x25^(3:ℕ) + 2*u2*u5*x21^(4:ℕ)*x25^(3:ℕ) + 2*u3*u4*x20^(4:ℕ)*x25^(3:ℕ) - 2*u3*u4*x21^(4:ℕ)*x25^(3:ℕ) + 4*u3*u5*x20*x21^(3:ℕ)*x25^(3:ℕ) + 4*u3*u5*x20^(3:ℕ)*x21*x25^(3:ℕ) + u6*x20^(2:ℕ)*x21*x25^(2:ℕ) + u6*x21^(3:ℕ)*x25^(2:ℕ) - u7*x20*x21^(2:ℕ)*x25^(2:ℕ) - u7*x20^(3:ℕ)*x25^(2:ℕ) := by linear_combination ey5 + h138 + h139
  have h141 : y7 = x30 := by linear_combination h82 - h36
  have h142 : y8 = -u4*x20^(2:ℕ)*x25^(2:ℕ) + u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u5*x20*x21*x25^(2:ℕ) := by linear_combination ey8 + h100 - h141
  have h143 : y10 = -2*u2*u4*x20*x21*x25^(2:ℕ) + u2*u5*x20^(2:ℕ)*x25^(2:ℕ) - u2*u5*x21^(2:ℕ)*x25^(2:ℕ) - u3*u4*x20^(2:ℕ)*x25^(2:ℕ) + u3*u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u3*u5*x20*x21*x25^(2:ℕ) - u6*x21*x25 + u7*x20*x25 := by linear_combination ey10 + h119 + ey9
  have h144 : y11 = 2*u2*u4*x20*x21*x25^(2:ℕ) - u2*u5*x20^(2:ℕ)*x25^(2:ℕ) + u2*u5*x21^(2:ℕ)*x25^(2:ℕ) := by linear_combination ey11 + (u2)*h103
  have h145 : y12 = -u3*u4*x20^(2:ℕ)*x25^(2:ℕ) + u3*u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u3*u5*x20*x21*x25^(2:ℕ) := by linear_combination ey12 + (u3)*h142
  have h146 : y13 = 2*u2*u4*x20*x21*x25^(2:ℕ) - u2*u5*x20^(2:ℕ)*x25^(2:ℕ) + u2*u5*x21^(2:ℕ)*x25^(2:ℕ) + u3*u4*x20^(2:ℕ)*x25^(2:ℕ) - u3*u4*x21^(2:ℕ)*x25^(2:ℕ) + 2*u3*u5*x20*x21*x25^(2:ℕ) := by linear_combination ey13 + h144 - h145
  have h147 : y14 = 4*u2*u4*x20*x21*x25^(2:ℕ) - 2*u2*u5*x20^(2:ℕ)*x25^(2:ℕ) + 2*u2*u5*x21^(2:ℕ)*x25^(2:ℕ) + 2*u3*u4*x20^(2:ℕ)*x25^(2:ℕ) - 2*u3*u4*x21^(2:ℕ)*x25^(2:ℕ) + 4*u3*u5*x20*x21*x25^(2:ℕ) + u6*x21*x25 - u7*x20*x25 := by linear_combination ey14 + h146 - h143
  have h148 : (0:ℝ) < u0 := by linear_combination h0
  have h149 : (0:ℝ) < u0 - u2 := by linear_combination 5/6*h0 + h5 + 1/6*h148
  have h150 : (0:ℝ) < x20 := by linear_combination h149 - ex20
  have h151 : (0:ℝ) < x22 := by linear_combination (mul_pos h150 h150) - ex22
  have h152 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x21) - ex23
  have h155 : (0:ℝ) < x24 := by linear_combination h151 + h152 - ex24
  have h156 : (0:ℝ) < x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination h155 + h88
  have h157 : (x20^(2:ℕ) + x21^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h155.ne') + (-x25)*h88
  have h158 : x20*x21^(2:ℕ)*x25^(2:ℕ) - x20*x25 + x20^(3:ℕ)*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h156 2).ne' (by linear_combination ((x20*x21^(2:ℕ) + x20^(3:ℕ))*(x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ)) + (-x20)*(x20^(2:ℕ) + x21^(2:ℕ))^(1:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ)))*h157)
  have h159 : x20^(2:ℕ)*x21*x25^(2:ℕ) - x21*x25 + x21^(3:ℕ)*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h156 2).ne' (by linear_combination ((x20^(2:ℕ)*x21 + x21^(3:ℕ))*(x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ)) + (-x21)*(x20^(2:ℕ) + x21^(2:ℕ))^(1:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ)))*h157)
  have h160 : x20^(2:ℕ)*x25^(2:ℕ) - x20^(4:ℕ)*x25^(3:ℕ) - x21^(2:ℕ)*x25^(2:ℕ) + x21^(4:ℕ)*x25^(3:ℕ) = 0 := zero_of_mul (pow_pos h156 3).ne' (by linear_combination ((-x20^(4:ℕ) + x21^(4:ℕ))*(x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(2:ℕ)) + (x20^(2:ℕ) - x21^(2:ℕ))*(x20^(2:ℕ) + x21^(2:ℕ))^(1:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ)))*h157)
  have h161 : x20*x21*x25^(2:ℕ) - x20*x21^(3:ℕ)*x25^(3:ℕ) - x20^(3:ℕ)*x21*x25^(3:ℕ) = 0 := zero_of_mul (pow_pos h156 3).ne' (by linear_combination ((-x20*x21^(3:ℕ) - x20^(3:ℕ)*x21)*(x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(2:ℕ)) + (x20*x21)*(x20^(2:ℕ) + x21^(2:ℕ))^(1:ℕ)*(((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(0:ℕ) + ((x20^(2:ℕ) + x21^(2:ℕ))*x25)^(1:ℕ)))*h157)
  have h162 : -4*u2*u4*x20*x21*x25^(2:ℕ) + 4*u2*u4*x20*x21^(3:ℕ)*x25^(3:ℕ) + 4*u2*u4*x20^(3:ℕ)*x21*x25^(3:ℕ) + 2*u2*u5*x20^(2:ℕ)*x25^(2:ℕ) - 2*u2*u5*x20^(4:ℕ)*x25^(3:ℕ) - 2*u2*u5*x21^(2:ℕ)*x25^(2:ℕ) + 2*u2*u5*x21^(4:ℕ)*x25^(3:ℕ) - 2*u3*u4*x20^(2:ℕ)*x25^(2:ℕ) + 2*u3*u4*x20^(4:ℕ)*x25^(3:ℕ) + 2*u3*u4*x21^(2:ℕ)*x25^(2:ℕ) - 2*u3*u4*x21^(4:ℕ)*x25^(3:ℕ) - 4*u3*u5*x20*x21*x25^(2:ℕ) + 4*u3*u5*x20*x21^(3:ℕ)*x25^(3:ℕ) + 4*u3*u5*x20^(3:ℕ)*x21*x25^(3:ℕ) + u6*x20^(2:ℕ)*x21*x25^(2:ℕ) - u6*x21*x25 + u6*x21^(3:ℕ)*x25^(2:ℕ) - u7*x20*x21^(2:ℕ)*x25^(2:ℕ) + u7*x20*x25 - u7*x20^(3:ℕ)*x25^(2:ℕ) = 0 := by linear_combination (-u7)*h158 + (u6)*h159 + (2*u2*u5 - 2*u3*u4)*h160 + (-4*u2*u4 - 4*u3*u5)*h161
  have h163 : y5 = y14 := by linear_combination h140 - h147 + h162
  exact h163

/-- psi first derivative imaginary -/
def Fact9 (s u n : Nat → ℝ) : Prop := (((n 9) * ((u 0) - (u 2))) + (((u 1) - (u 3)) * ((n 8) + (u 9)))) = ((((n 3) * (u 2)) - ((u 3) * ((n 2) - ((u 8) * (1/2:ℝ))))) - ((n 7) + ((u 1) * (u 9))))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 0 10 rfl rfl), ← (Graph.input wf s u 2 12 rfl rfl), ← (Graph.input wf s u 1 11 rfl rfl), ← (Graph.input wf s u 3 13 rfl rfl), ← (Graph.input wf s u 9 19 rfl rfl), ← (Graph.input wf s u 8 18 rfl rfl)]
  exact core9 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 116) _ _ _ _ _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 20 (.bin .sub 10 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .sub 11 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 4 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 5 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 6 26 (.una .neg 21) rfl rfl) (Graph.row wf s u 7 27 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 8 28 (.bin .mul 25 26) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 30 (.bin .mul 18 29) rfl rfl) (Graph.row wf s u 21 41 (.bin .mul 27 27) rfl rfl) (Graph.row wf s u 22 42 (.bin .mul 28 28) rfl rfl) (Graph.row wf s u 23 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 24 44 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 25 45 (.bin .add 44 44) rfl rfl) (Graph.row wf s u 26 46 (.una .neg 43) rfl rfl) (Graph.row wf s u 27 47 (.una .neg 45) rfl rfl) (Graph.row wf s u 28 48 (.bin .mul 14 46) rfl rfl) (Graph.row wf s u 29 49 (.bin .mul 15 47) rfl rfl) (Graph.row wf s u 30 50 (.bin .sub 48 49) rfl rfl) (Graph.row wf s u 31 51 (.bin .add 30 50) rfl rfl) (Graph.row wf s u 32 52 (.bin .mul 15 46) rfl rfl) (Graph.row wf s u 33 53 (.bin .mul 14 47) rfl rfl) (Graph.row wf s u 34 54 (.bin .add 52 53) rfl rfl) (Graph.row wf s u 35 55 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 36 56 (.bin .mul 46 55) rfl rfl) (Graph.row wf s u 37 57 (.bin .mul 47 55) rfl rfl) (Graph.row wf s u 38 58 (.bin .mul 27 56) rfl rfl) (Graph.row wf s u 39 59 (.bin .mul 28 57) rfl rfl) (Graph.row wf s u 40 60 (.bin .sub 58 59) rfl rfl) (Graph.row wf s u 41 61 (.bin .mul 28 56) rfl rfl) (Graph.row wf s u 42 62 (.bin .mul 27 57) rfl rfl) (Graph.row wf s u 43 63 (.bin .add 61 62) rfl rfl) (Graph.row wf s u 50 70 (.una .neg 13) rfl rfl) (Graph.row wf s u 51 71 (.bin .mul 12 14) rfl rfl) (Graph.row wf s u 52 72 (.bin .mul 15 70) rfl rfl) (Graph.row wf s u 53 73 (.bin .sub 71 72) rfl rfl) (Graph.row wf s u 54 74 (.bin .mul 12 15) rfl rfl) (Graph.row wf s u 55 75 (.bin .mul 14 70) rfl rfl) (Graph.row wf s u 56 76 (.bin .add 74 75) rfl rfl) (Graph.row wf s u 57 77 (.una .neg 19) rfl rfl) (Graph.row wf s u 67 87 (.bin .mul 11 77) rfl rfl) (Graph.row wf s u 68 88 (.bin .mul 17 27) rfl rfl) (Graph.row wf s u 69 89 (.bin .mul 16 28) rfl rfl) (Graph.row wf s u 70 90 (.bin .add 88 89) rfl rfl) (Graph.row wf s u 71 91 (.bin .add 87 90) rfl rfl) (Graph.row wf s u 72 92 (.bin .mul 46 76) rfl rfl) (Graph.row wf s u 73 93 (.bin .mul 47 73) rfl rfl) (Graph.row wf s u 74 94 (.bin .add 92 93) rfl rfl) (Graph.row wf s u 75 95 (.bin .sub 91 94) rfl rfl) (Graph.row wf s u 76 96 (.bin .mul 16 46) rfl rfl) (Graph.row wf s u 77 97 (.bin .mul 17 47) rfl rfl) (Graph.row wf s u 78 98 (.bin .sub 96 97) rfl rfl) (Graph.row wf s u 79 99 (.bin .add 77 98) rfl rfl) (Graph.row wf s u 80 100 (.bin .mul 60 73) rfl rfl) (Graph.row wf s u 81 101 (.bin .mul 63 76) rfl rfl) (Graph.row wf s u 82 102 (.bin .sub 100 101) rfl rfl) (Graph.row wf s u 83 103 (.bin .sub 99 102) rfl rfl) (Graph.row wf s u 84 104 (.bin .mul 17 46) rfl rfl) (Graph.row wf s u 85 105 (.bin .mul 16 47) rfl rfl) (Graph.row wf s u 86 106 (.bin .add 104 105) rfl rfl) (Graph.row wf s u 87 107 (.bin .mul 60 76) rfl rfl) (Graph.row wf s u 88 108 (.bin .mul 63 73) rfl rfl) (Graph.row wf s u 89 109 (.bin .add 107 108) rfl rfl) (Graph.row wf s u 90 110 (.bin .sub 106 109) rfl rfl) (Graph.row wf s u 91 111 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 96 116 (.lit 0x3fe4000000000000 (5) 8) rfl rfl) (h.get 0 ⟨.ge, 10, 111⟩ rfl) (h.get 5 ⟨.le, 12, 116⟩ rfl) rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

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
    Fact9 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h⟩

def gPlan : Near.Plan := (.cut [.fwd 20 98] (20) (633825300114114700748351602688) (.leaf [.back 20, .fwd 22 1, .fwd 24 2, .fwd 27 1, .fwd 31 2, .fwd 34 2, .fwd 37 1, .fwd 39 3, .fwd 43 12, .fwd 56 14, .fwd 71 1, .fwd 73 2, .fwd 76 1, .fwd 78 2, .fwd 81 6, .fwd 88 1, .fwd 90 21]) (.leaf [.fwd 22 1, .fwd 24 2, .fwd 27 2, .fwd 32 4, .fwd 37 18, .fwd 56 14, .fwd 79 8, .fwd 88 23]))
def gStep : StepCert := ⟨100, gPlan, [(0, 573873, 60), (1, 573825, 60), (2, 949249, 52), (3, 879, 42), (4, 9513, 36), (5, 9513, 36), (6, 688073, 50), (7, 688073, 50), (8, 221063, 39), (9, 221057, 39)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(573873, 60), (573825, 60), (949249, 52), (879, 42), (9513, 36), (9513, 36), (688073, 50), (688073, 50), (221063, 39), (221057, 39)], [], 1, [(573873, 60), (573825, 60), (949249, 52), (879, 42), (9513, 36), (9513, 36), (688073, 50), (688073, 50), (221063, 39), (221057, 39)], []⟩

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
def stepSource : Source := ⟨10, 10, 0, [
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
    .bin .sub 0 2,
    .bin .sub 1 3,
    .bin .mul 10 10,
    .bin .mul 11 11,
    .bin .add 12 13,
    .una .rcp 14,
    .una .neg 11,
    .bin .mul 10 15,
    .bin .mul 15 16,
    .bin .mul 17 17,
    .bin .mul 18 18,
    .bin .sub 19 20,
    .bin .mul 17 18,
    .bin .add 22 22,
    .una .neg 21,
    .una .neg 23,
    .lit 0xc000000000000000 (-2) 1,
    .bin .mul 24 26,
    .bin .mul 25 26,
    .bin .mul 17 27,
    .bin .mul 18 28,
    .bin .sub 29 30,
    .bin .mul 18 27,
    .bin .mul 17 28,
    .bin .add 32 33,
    .una .neg 3,
    .bin .mul 2 4,
    .bin .mul 5 35,
    .bin .sub 36 37,
    .bin .mul 2 5,
    .bin .mul 4 35,
    .bin .add 39 40,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 8 42,
    .bin .mul 0 43,
    .bin .mul 1 43,
    .bin .mul 4 17,
    .bin .mul 5 18,
    .bin .sub 46 47,
    .bin .mul 5 17,
    .bin .mul 4 18,
    .bin .add 49 50,
    .bin .add 44 48,
    .bin .add 45 51,
    .bin .mul 4 24,
    .bin .mul 5 25,
    .bin .sub 54 55,
    .bin .mul 5 24,
    .bin .mul 4 25,
    .bin .add 57 58,
    .bin .add 43 56,
    .bin .mul 4 31,
    .bin .mul 5 34,
    .bin .sub 61 62,
    .bin .mul 5 31,
    .bin .mul 4 34,
    .bin .add 64 65,
    .una .neg 9,
    .bin .mul 0 67,
    .bin .mul 1 67,
    .bin .mul 6 17,
    .bin .mul 7 18,
    .bin .sub 70 71,
    .bin .mul 7 17,
    .bin .mul 6 18,
    .bin .add 73 74,
    .bin .add 68 72,
    .bin .add 69 75,
    .bin .mul 24 38,
    .bin .mul 25 41,
    .bin .sub 78 79,
    .bin .mul 24 41,
    .bin .mul 25 38,
    .bin .add 81 82,
    .bin .sub 76 80,
    .bin .sub 77 83,
    .bin .mul 6 24,
    .bin .mul 7 25,
    .bin .sub 86 87,
    .bin .mul 7 24,
    .bin .mul 6 25,
    .bin .add 89 90,
    .bin .add 67 88,
    .bin .mul 31 38,
    .bin .mul 34 41,
    .bin .sub 93 94,
    .bin .mul 31 41,
    .bin .mul 34 38,
    .bin .add 96 97,
    .bin .sub 92 95,
    .bin .sub 91 98,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0xc022000000000000 (-9) 1,
    .lit 0x3fe4000000000000 (5) 8,
    .lit 0x4000000000000000 (2) 1],
  [52, 53, 60, 59, 63, 66, 84, 85, 99, 100], [⟨.ge, 0, 101⟩, ⟨.le, 0, 102⟩, ⟨.ge, 1, 103⟩, ⟨.le, 1, 104⟩, ⟨.ge, 2, 105⟩, ⟨.le, 2, 106⟩, ⟨.ge, 3, 26⟩, ⟨.le, 3, 107⟩, ⟨.ge, 4, 26⟩, ⟨.le, 4, 107⟩, ⟨.ge, 5, 26⟩, ⟨.le, 5, 107⟩, ⟨.ge, 6, 26⟩, ⟨.le, 6, 107⟩, ⟨.ge, 7, 26⟩, ⟨.le, 7, 107⟩, ⟨.ge, 8, 26⟩, ⟨.le, 8, 107⟩, ⟨.ge, 9, 26⟩, ⟨.le, 9, 107⟩]⟩
def stepIds : List Nat := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 41, 42, 43, 44, 45, 46, 47, 55, 56, 57, 58, 59, 60, 61, 62, 63, 70, 71, 72, 73, 74, 75, 76, 29, 30, 31, 36, 32, 33, 34, 37, 38, 39, 35, 40, 48, 49, 50, 52, 53, 54, 51, 64, 65, 66, 67, 68, 69, 77, 78, 87, 79, 80, 81, 88, 89, 90, 82, 91, 83, 84, 85, 92, 93, 94, 86, 95, 96, 97, 98, 104, 105, 106, 99, 100, 101, 102, 107, 108, 109, 103, 110, 111, 112, 113, 114, 115, 116, 117]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
