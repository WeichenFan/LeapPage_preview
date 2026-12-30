import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨12, 12, [
    .bin .mul 0 12,
    .bin .mul 1 15,
    .bin .add 24 25,
    .bin .mul 2 18,
    .bin .add 26 27,
    .bin .mul 0 13,
    .bin .mul 1 16,
    .bin .add 29 30,
    .bin .mul 2 19,
    .bin .add 31 32,
    .bin .mul 0 14,
    .bin .mul 1 17,
    .bin .add 34 35,
    .bin .mul 2 20,
    .bin .add 36 37,
    .bin .mul 3 12,
    .bin .mul 4 15,
    .bin .add 39 40,
    .bin .mul 5 18,
    .bin .add 41 42,
    .bin .mul 3 13,
    .bin .mul 4 16,
    .bin .add 44 45,
    .bin .mul 5 19,
    .bin .add 46 47,
    .bin .mul 3 14,
    .bin .mul 4 17,
    .bin .add 49 50,
    .bin .mul 5 20,
    .bin .add 51 52,
    .bin .mul 6 12,
    .bin .mul 7 15,
    .bin .add 54 55,
    .bin .mul 8 18,
    .bin .add 56 57,
    .bin .mul 6 13,
    .bin .mul 7 16,
    .bin .add 59 60,
    .bin .mul 8 19,
    .bin .add 61 62,
    .bin .mul 6 14,
    .bin .mul 7 17,
    .bin .add 64 65,
    .bin .mul 8 20,
    .bin .add 66 67,
    .bin .mul 0 21,
    .bin .mul 1 22,
    .bin .add 69 70,
    .bin .mul 2 23,
    .bin .add 71 72,
    .bin .add 9 73,
    .bin .mul 3 21,
    .bin .mul 4 22,
    .bin .add 75 76,
    .bin .mul 5 23,
    .bin .add 77 78,
    .bin .add 10 79,
    .bin .mul 6 21,
    .bin .mul 7 22,
    .bin .add 81 82,
    .bin .mul 8 23,
    .bin .add 83 84,
    .bin .add 11 85,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1],
  [28, 33, 38, 43, 48, 53, 58, 63, 68, 74, 80, 86], [⟨.ge, 0, 87⟩, ⟨.le, 0, 88⟩, ⟨.ge, 1, 87⟩, ⟨.le, 1, 88⟩, ⟨.ge, 2, 87⟩, ⟨.le, 2, 88⟩, ⟨.ge, 3, 87⟩, ⟨.le, 3, 88⟩, ⟨.ge, 4, 87⟩, ⟨.le, 4, 88⟩, ⟨.ge, 5, 87⟩, ⟨.le, 5, 88⟩, ⟨.ge, 6, 87⟩, ⟨.le, 6, 88⟩, ⟨.ge, 7, 87⟩, ⟨.le, 7, 88⟩, ⟨.ge, 8, 87⟩, ⟨.le, 8, 88⟩, ⟨.ge, 9, 89⟩, ⟨.le, 9, 90⟩, ⟨.ge, 10, 89⟩, ⟨.le, 10, 90⟩, ⟨.ge, 11, 89⟩, ⟨.le, 11, 90⟩, ⟨.ge, 12, 87⟩, ⟨.le, 12, 88⟩, ⟨.ge, 13, 87⟩, ⟨.le, 13, 88⟩, ⟨.ge, 14, 87⟩, ⟨.le, 14, 88⟩, ⟨.ge, 15, 87⟩, ⟨.le, 15, 88⟩, ⟨.ge, 16, 87⟩, ⟨.le, 16, 88⟩, ⟨.ge, 17, 87⟩, ⟨.le, 17, 88⟩, ⟨.ge, 18, 87⟩, ⟨.le, 18, 88⟩, ⟨.ge, 19, 87⟩, ⟨.le, 19, 88⟩, ⟨.ge, 20, 87⟩, ⟨.le, 20, 88⟩, ⟨.ge, 21, 89⟩, ⟨.le, 21, 90⟩, ⟨.ge, 22, 89⟩, ⟨.le, 22, 90⟩, ⟨.ge, 23, 89⟩, ⟨.le, 23, 90⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 219, 406, 58, [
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
    .madw 7 1 96 5,
    .ldF 395 7 0,
    .ldF 394 7 8,
    .ldF 396 7 16,
    .ldF 397 7 24,
    .ldF 398 7 32,
    .ldF 399 7 40,
    .ldF 400 7 48,
    .ldF 401 7 56,
    .ldF 402 7 64,
    .ldF 403 7 72,
    .ldF 404 7 80,
    .ldF 405 7 88,
    .cvta 21 2,
    .madw 23 1 96 21,
    .ldF 73 23 0,
    .ldF 74 23 8,
    .ldF 75 23 16,
    .ldF 76 23 24,
    .ldF 77 23 32,
    .ldF 78 23 40,
    .ldF 79 23 48,
    .ldF 80 23 56,
    .ldF 81 23 64,
    .ldF 82 23 72,
    .ldF 83 23 80,
    .ldF 84 23 88,
    .immF 118 13830554455654793216,
    .bit .ge 15 73 118,
    .imm32 218 1,
    .and32 16 218 15,
    .immF 120 4607182418800017408,
    .bit .le 19 73 120,
    .and32 20 16 19,
    .bit .ge 23 74 118,
    .and32 24 20 23,
    .bit .le 27 74 120,
    .and32 28 24 27,
    .bit .ge 31 75 118,
    .and32 32 28 31,
    .bit .le 35 75 120,
    .and32 36 32 35,
    .bit .ge 39 76 118,
    .and32 40 36 39,
    .bit .le 43 76 120,
    .and32 44 40 43,
    .bit .ge 47 77 118,
    .and32 48 44 47,
    .bit .le 51 77 120,
    .and32 52 48 51,
    .bit .ge 55 78 118,
    .and32 56 52 55,
    .bit .le 59 78 120,
    .and32 60 56 59,
    .bit .ge 63 79 118,
    .and32 64 60 63,
    .bit .le 67 79 120,
    .and32 68 64 67,
    .bit .ge 71 80 118,
    .and32 72 68 71,
    .bit .le 75 80 120,
    .and32 76 72 75,
    .bit .ge 79 81 118,
    .and32 80 76 79,
    .bit .le 83 81 120,
    .and32 84 80 83,
    .immF 130 13844065254536904704,
    .bit .ge 87 82 130,
    .and32 88 84 87,
    .immF 132 4620693217682128896,
    .bit .le 91 82 132,
    .and32 92 88 91,
    .bit .ge 95 83 130,
    .and32 96 92 95,
    .bit .le 99 83 132,
    .and32 100 96 99,
    .bit .ge 103 84 130,
    .and32 104 100 103,
    .bit .le 107 84 132,
    .and32 108 104 107,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 218 1,
    .imm32 216 0,
    .movF 382 405,
    .movF 383 404,
    .movF 384 403,
    .movF 385 402,
    .movF 386 401,
    .movF 387 400,
    .movF 388 399,
    .movF 389 398,
    .movF 390 397,
    .movF 391 396,
    .movF 392 395,
    .movF 393 394], .next⟩,
  ⟨some 3, true, [
    .and32 114 218 108,
    .bin .mul 133 392 73,
    .bin .mul 136 393 76,
    .bin .add 139 133 136,
    .bin .mul 142 391 79,
    .bin .add 395 139 142,
    .bin .mul 148 392 74,
    .bin .mul 151 393 77,
    .bin .add 154 148 151,
    .bin .mul 157 391 80,
    .bin .add 394 154 157,
    .bin .mul 163 392 75,
    .bin .mul 166 393 78,
    .bin .add 169 163 166,
    .bin .mul 172 391 81,
    .bin .add 396 169 172,
    .bin .mul 178 390 73,
    .bin .mul 181 389 76,
    .bin .add 184 178 181,
    .bin .mul 187 388 79,
    .bin .add 397 184 187,
    .bin .mul 193 390 74,
    .bin .mul 196 389 77,
    .bin .add 199 193 196,
    .bin .mul 202 388 80,
    .bin .add 398 199 202,
    .bin .mul 208 390 75,
    .bin .mul 211 389 78,
    .bin .add 214 208 211,
    .bin .mul 217 388 81,
    .bin .add 399 214 217,
    .bin .mul 223 387 73,
    .bin .mul 226 386 76,
    .bin .add 229 223 226,
    .bin .mul 232 385 79,
    .bin .add 400 229 232,
    .bin .mul 238 387 74,
    .bin .mul 241 386 77,
    .bin .add 244 238 241,
    .bin .mul 247 385 80,
    .bin .add 401 244 247,
    .bin .mul 253 387 75,
    .bin .mul 256 386 78,
    .bin .add 259 253 256,
    .bin .mul 262 385 81,
    .bin .add 402 259 262,
    .bin .mul 268 392 82,
    .bin .mul 271 393 83,
    .bin .add 274 268 271,
    .bin .mul 277 391 84,
    .bin .add 280 274 277,
    .bin .add 403 384 280,
    .bin .mul 286 390 82,
    .bin .mul 289 389 83,
    .bin .add 292 286 289,
    .bin .mul 295 388 84,
    .bin .add 298 292 295,
    .bin .add 404 383 298,
    .bin .mul 304 387 82,
    .bin .mul 307 386 83,
    .bin .add 310 304 307,
    .bin .mul 313 385 84,
    .bin .add 316 310 313,
    .bin .add 405 382 316,
    .immF 355 13830554455654793216,
    .bit .ge 117 392 355,
    .and32 118 114 117,
    .immF 357 4607182418800017408,
    .bit .le 121 392 357,
    .and32 122 118 121,
    .bit .ge 125 393 355,
    .and32 126 122 125,
    .bit .le 129 393 357,
    .and32 130 126 129,
    .bit .ge 133 391 355,
    .and32 134 130 133,
    .bit .le 137 391 357,
    .and32 138 134 137,
    .bit .ge 141 390 355,
    .and32 142 138 141,
    .bit .le 145 390 357,
    .and32 146 142 145,
    .bit .ge 149 389 355,
    .and32 150 146 149,
    .bit .le 153 389 357,
    .and32 154 150 153,
    .bit .ge 157 388 355,
    .and32 158 154 157,
    .bit .le 161 388 357,
    .and32 162 158 161,
    .bit .ge 165 387 355,
    .and32 166 162 165,
    .bit .le 169 387 357,
    .and32 170 166 169,
    .bit .ge 173 386 355,
    .and32 174 170 173,
    .bit .le 177 386 357,
    .and32 178 174 177,
    .bit .ge 181 385 355,
    .and32 182 178 181,
    .bit .le 185 385 357,
    .and32 186 182 185,
    .immF 367 13844065254536904704,
    .bit .ge 189 384 367,
    .and32 190 186 189,
    .immF 369 4620693217682128896,
    .bit .le 193 384 369,
    .and32 194 190 193,
    .bit .ge 197 383 367,
    .and32 198 194 197,
    .bit .le 201 383 369,
    .and32 202 198 201,
    .bit .ge 205 382 367,
    .and32 206 202 205,
    .bit .le 209 382 369,
    .and32 218 206 209,
    .add32 216 216 1,
    .setpR .lt 3 216 8,
    .movF 382 405,
    .movF 383 404,
    .movF 384 403,
    .movF 385 402,
    .movF 386 401,
    .movF 387 400,
    .movF 388 399,
    .movF 389 398,
    .movF 390 397,
    .movF 391 396,
    .movF 392 395,
    .movF 393 394], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 37 3,
    .madw 39 1 96 37,
    .cvta 41 4,
    .madw 43 1 4 41,
    .stF 39 0 395,
    .stF 39 8 394,
    .stF 39 16 396,
    .stF 39 24 397,
    .stF 39 32 398,
    .stF 39 40 399,
    .stF 39 48 400,
    .stF 39 56 401,
    .stF 39 64 402,
    .stF 39 72 403,
    .stF 39 80 404,
    .stF 39 88 405,
    .st32 43 0 218], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 87, 88, 89, 90],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 0, 24, 0, 0, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 0, 42, 0, 0, 43, 0, 44, 0, 45, 0, 46, 0, 47, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 0, 18, 0, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(392, (.val 0)), (73, (.val 12)), (393, (.val 1)), (76, (.val 15)), (391, (.val 2)), (79, (.val 18)), (74, (.val 13)), (77, (.val 16)), (80, (.val 19)), (75, (.val 14)), (78, (.val 17)), (81, (.val 20)), (390, (.val 3)), (389, (.val 4)), (388, (.val 5)), (387, (.val 6)), (386, (.val 7)), (385, (.val 8)), (82, (.val 21)), (83, (.val 22)), (84, (.val 23)), (384, (.val 9)), (383, (.val 10)), (382, (.val 11))], [(218, (.flg true 0)), (108, (.flg false 281474959933440)), (216, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(395, (.val 0)), (394, (.val 1)), (396, (.val 2)), (397, (.val 3)), (398, (.val 4)), (399, (.val 5)), (400, (.val 6)), (401, (.val 7)), (402, (.val 8)), (403, (.val 9)), (404, (.val 10)), (405, (.val 11))], [(1, .env), (218, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 u0 u3 u6 x24 x25 x26 x27 x28 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 : ℝ)
    (ex24 : x24 = (s0 * u0))
    (ex25 : x25 = (s1 * u3))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (s2 * u6))
    (ex28 : x28 = (x26 + x27))
    (ey0 : y0 = (s1 * u6))
    (ey1 : y1 = (s2 * u3))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s2 * u0))
    (ey4 : y4 = (s0 * u6))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s0 * u3))
    (ey7 : y7 = (s1 * u0))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x28 * x28))
    (ey10 : y10 = (y2 * y2))
    (ey11 : y11 = (y5 * y5))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y8 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y9 + y14))
    (ey16 : y16 = (s0 * s0))
    (ey17 : y17 = (s1 * s1))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (s2 * s2))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (u0 * u0))
    (ey22 : y22 = (u3 * u3))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (u6 * u6))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (y20 * y25))
    : y15 = y26 := by
  have h12 : x26 = s0*u0 + s1*u3 := by linear_combination ex26 + ex24 + ex25
  have h13 : x28 = s0*u0 + s1*u3 + s2*u6 := by linear_combination ex28 + h12 + ex27
  have h14 : y2 = s1*u6 - s2*u3 := by linear_combination ey2 + ey0 - ey1
  have h15 : y5 = -s0*u6 + s2*u0 := by linear_combination ey5 + ey3 - ey4
  have h16 : y8 = s0*u3 - s1*u0 := by linear_combination ey8 + ey6 - ey7
  have h17 : y9 = 2*s0*s1*u0*u3 + 2*s0*s2*u0*u6 + s0^(2:ℕ)*u0^(2:ℕ) + 2*s1*s2*u3*u6 + s1^(2:ℕ)*u3^(2:ℕ) + s2^(2:ℕ)*u6^(2:ℕ) := by linear_combination ey9 + (x28)*h13 + (s0*u0 + s1*u3 + s2*u6)*h13
  have h18 : y10 = -2*s1*s2*u3*u6 + s1^(2:ℕ)*u6^(2:ℕ) + s2^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey10 + (y2)*h14 + (s1*u6 - s2*u3)*h14
  have h19 : y11 = -2*s0*s2*u0*u6 + s0^(2:ℕ)*u6^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey11 + (y5)*h15 + (-s0*u6 + s2*u0)*h15
  have h20 : y12 = -2*s0*s2*u0*u6 + s0^(2:ℕ)*u6^(2:ℕ) - 2*s1*s2*u3*u6 + s1^(2:ℕ)*u6^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey12 + h18 + h19
  have h21 : y13 = -2*s0*s1*u0*u3 + s0^(2:ℕ)*u3^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey13 + (y8)*h16 + (s0*u3 - s1*u0)*h16
  have h22 : y14 = -2*s0*s1*u0*u3 - 2*s0*s2*u0*u6 + s0^(2:ℕ)*u3^(2:ℕ) + s0^(2:ℕ)*u6^(2:ℕ) - 2*s1*s2*u3*u6 + s1^(2:ℕ)*u0^(2:ℕ) + s1^(2:ℕ)*u6^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey14 + h20 + h21
  have h23 : y18 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ey18 + ey16 + ey17
  have h24 : y20 = s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey20 + h23 + ey19
  have h25 : y23 = u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey23 + ey21 + ey22
  have h26 : y25 = u0^(2:ℕ) + u3^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey25 + h25 + ey24
  have h27 : y15 = s0^(2:ℕ)*u0^(2:ℕ) + s0^(2:ℕ)*u3^(2:ℕ) + s0^(2:ℕ)*u6^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ) + s1^(2:ℕ)*u3^(2:ℕ) + s1^(2:ℕ)*u6^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u3^(2:ℕ) + s2^(2:ℕ)*u6^(2:ℕ) := by linear_combination ey15 + h17 + h22
  have h28 : y26 = s0^(2:ℕ)*u0^(2:ℕ) + s0^(2:ℕ)*u3^(2:ℕ) + s0^(2:ℕ)*u6^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ) + s1^(2:ℕ)*u3^(2:ℕ) + s1^(2:ℕ)*u6^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u3^(2:ℕ) + s2^(2:ℕ)*u6^(2:ℕ) := by linear_combination ey26 + (y25)*h24 + (s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ))*h26
  have h29 : y15 = y26 := by linear_combination h27 - h28
  exact h29

/-- axis 0 projection balance 0 -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 0) * (n 0)) + ((((((s 1) * (u 6)) - ((s 2) * (u 3))) * (((s 1) * (u 6)) - ((s 2) * (u 3)))) + ((((s 2) * (u 0)) - ((s 0) * (u 6))) * (((s 2) * (u 0)) - ((s 0) * (u 6))))) + ((((s 0) * (u 3)) - ((s 1) * (u 0))) * (((s 0) * (u 3)) - ((s 1) * (u 0)))))) = (((((s 0) * (s 0)) + ((s 1) * (s 1))) + ((s 2) * (s 2))) * ((((u 0) * (u 0)) + ((u 3) * (u 3))) + ((u 6) * (u 6))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 6 18 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 12) (g.valR s u 15) (g.valR s u 18) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 24 (.bin .mul 0 12) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 1 15) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 2 18) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 u0 u3 u6 x24 x25 x26 x27 x28 x39 x40 x41 x42 x43 x54 x55 x56 x57 x58 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex24 : x24 = (s0 * u0))
    (ex25 : x25 = (s1 * u3))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (s2 * u6))
    (ex28 : x28 = (x26 + x27))
    (ex39 : x39 = (s3 * u0))
    (ex40 : x40 = (s4 * u3))
    (ex41 : x41 = (x39 + x40))
    (ex42 : x42 = (s5 * u6))
    (ex43 : x43 = (x41 + x42))
    (ex54 : x54 = (s6 * u0))
    (ex55 : x55 = (s7 * u3))
    (ex56 : x56 = (x54 + x55))
    (ex57 : x57 = (s8 * u6))
    (ex58 : x58 = (x56 + x57))
    (ey0 : y0 = (s4 * s8))
    (ey1 : y1 = (s5 * s7))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s2 * s7))
    (ey4 : y4 = (s1 * s8))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s1 * s5))
    (ey7 : y7 = (s2 * s4))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x28 * y2))
    (ey10 : y10 = (x43 * y5))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x58 * y8))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (s0 * y2))
    (ey15 : y15 = (s3 * y5))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (s6 * y8))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (u0 * y18))
    : y13 = y19 := by
  have h24 : x26 = s0*u0 + s1*u3 := by linear_combination ex26 + ex24 + ex25
  have h25 : x28 = s0*u0 + s1*u3 + s2*u6 := by linear_combination ex28 + h24 + ex27
  have h26 : x41 = s3*u0 + s4*u3 := by linear_combination ex41 + ex39 + ex40
  have h27 : x43 = s3*u0 + s4*u3 + s5*u6 := by linear_combination ex43 + h26 + ex42
  have h28 : x56 = s6*u0 + s7*u3 := by linear_combination ex56 + ex54 + ex55
  have h29 : x58 = s6*u0 + s7*u3 + s8*u6 := by linear_combination ex58 + h28 + ex57
  have h30 : y2 = s4*s8 - s5*s7 := by linear_combination ey2 + ey0 - ey1
  have h31 : y5 = -s1*s8 + s2*s7 := by linear_combination ey5 + ey3 - ey4
  have h32 : y8 = s1*s5 - s2*s4 := by linear_combination ey8 + ey6 - ey7
  have h33 : y9 = s0*s4*s8*u0 - s0*s5*s7*u0 + s1*s4*s8*u3 - s1*s5*s7*u3 + s2*s4*s8*u6 - s2*s5*s7*u6 := by linear_combination ey9 + (y2)*h25 + (s0*u0 + s1*u3 + s2*u6)*h30
  have h34 : y10 = -s1*s3*s8*u0 - s1*s4*s8*u3 - s1*s5*s8*u6 + s2*s3*s7*u0 + s2*s4*s7*u3 + s2*s5*s7*u6 := by linear_combination ey10 + (y5)*h27 + (s3*u0 + s4*u3 + s5*u6)*h31
  have h35 : y11 = s0*s4*s8*u0 - s0*s5*s7*u0 - s1*s3*s8*u0 - s1*s5*s7*u3 - s1*s5*s8*u6 + s2*s3*s7*u0 + s2*s4*s7*u3 + s2*s4*s8*u6 := by linear_combination ey11 + h33 + h34
  have h36 : y12 = s1*s5*s6*u0 + s1*s5*s7*u3 + s1*s5*s8*u6 - s2*s4*s6*u0 - s2*s4*s7*u3 - s2*s4*s8*u6 := by linear_combination ey12 + (y8)*h29 + (s6*u0 + s7*u3 + s8*u6)*h32
  have h37 : y14 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey14 + (s0)*h30
  have h38 : y15 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey15 + (s3)*h31
  have h39 : y16 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey16 + h37 + h38
  have h40 : y17 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey17 + (s6)*h32
  have h41 : y18 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey18 + h39 + h40
  have h42 : y13 = s0*s4*s8*u0 - s0*s5*s7*u0 - s1*s3*s8*u0 + s1*s5*s6*u0 + s2*s3*s7*u0 - s2*s4*s6*u0 := by linear_combination ey13 + h35 + h36
  have h43 : y19 = s0*s4*s8*u0 - s0*s5*s7*u0 - s1*s3*s8*u0 + s1*s5*s6*u0 + s2*s3*s7*u0 - s2*s4*s6*u0 := by linear_combination ey19 + (u0)*h41
  have h44 : y13 = y19 := by linear_combination h42 - h43
  exact h44

/-- axis 0 adjugate coordinate 0 -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((((n 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((n 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((n 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))) = ((u 0) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 6 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 12) (g.valR s u 15) (g.valR s u 18) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 24 (.bin .mul 0 12) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 1 15) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 2 18) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 15 39 (.bin .mul 3 12) rfl rfl) (Graph.row wf s u 16 40 (.bin .mul 4 15) rfl rfl) (Graph.row wf s u 17 41 (.bin .add 39 40) rfl rfl) (Graph.row wf s u 18 42 (.bin .mul 5 18) rfl rfl) (Graph.row wf s u 19 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 30 54 (.bin .mul 6 12) rfl rfl) (Graph.row wf s u 31 55 (.bin .mul 7 15) rfl rfl) (Graph.row wf s u 32 56 (.bin .add 54 55) rfl rfl) (Graph.row wf s u 33 57 (.bin .mul 8 18) rfl rfl) (Graph.row wf s u 34 58 (.bin .add 56 57) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s3 s4 s5 u0 u3 u6 x39 x40 x41 x42 x43 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 : ℝ)
    (ex39 : x39 = (s3 * u0))
    (ex40 : x40 = (s4 * u3))
    (ex41 : x41 = (x39 + x40))
    (ex42 : x42 = (s5 * u6))
    (ex43 : x43 = (x41 + x42))
    (ey0 : y0 = (s4 * u6))
    (ey1 : y1 = (s5 * u3))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s5 * u0))
    (ey4 : y4 = (s3 * u6))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s3 * u3))
    (ey7 : y7 = (s4 * u0))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x43 * x43))
    (ey10 : y10 = (y2 * y2))
    (ey11 : y11 = (y5 * y5))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y8 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y9 + y14))
    (ey16 : y16 = (u0 * u0))
    (ey17 : y17 = (u3 * u3))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (u6 * u6))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (s3 * s3))
    (ey22 : y22 = (s4 * s4))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (s5 * s5))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (y20 * y25))
    : y15 = y26 := by
  have h12 : x41 = s3*u0 + s4*u3 := by linear_combination ex41 + ex39 + ex40
  have h13 : x43 = s3*u0 + s4*u3 + s5*u6 := by linear_combination ex43 + h12 + ex42
  have h14 : y2 = s4*u6 - s5*u3 := by linear_combination ey2 + ey0 - ey1
  have h15 : y5 = -s3*u6 + s5*u0 := by linear_combination ey5 + ey3 - ey4
  have h16 : y8 = s3*u3 - s4*u0 := by linear_combination ey8 + ey6 - ey7
  have h17 : y9 = 2*s3*s4*u0*u3 + 2*s3*s5*u0*u6 + s3^(2:ℕ)*u0^(2:ℕ) + 2*s4*s5*u3*u6 + s4^(2:ℕ)*u3^(2:ℕ) + s5^(2:ℕ)*u6^(2:ℕ) := by linear_combination ey9 + (x43)*h13 + (s3*u0 + s4*u3 + s5*u6)*h13
  have h18 : y10 = -2*s4*s5*u3*u6 + s4^(2:ℕ)*u6^(2:ℕ) + s5^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey10 + (y2)*h14 + (s4*u6 - s5*u3)*h14
  have h19 : y11 = -2*s3*s5*u0*u6 + s3^(2:ℕ)*u6^(2:ℕ) + s5^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey11 + (y5)*h15 + (-s3*u6 + s5*u0)*h15
  have h20 : y12 = -2*s3*s5*u0*u6 + s3^(2:ℕ)*u6^(2:ℕ) - 2*s4*s5*u3*u6 + s4^(2:ℕ)*u6^(2:ℕ) + s5^(2:ℕ)*u0^(2:ℕ) + s5^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey12 + h18 + h19
  have h21 : y13 = -2*s3*s4*u0*u3 + s3^(2:ℕ)*u3^(2:ℕ) + s4^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey13 + (y8)*h16 + (s3*u3 - s4*u0)*h16
  have h22 : y14 = -2*s3*s4*u0*u3 - 2*s3*s5*u0*u6 + s3^(2:ℕ)*u3^(2:ℕ) + s3^(2:ℕ)*u6^(2:ℕ) - 2*s4*s5*u3*u6 + s4^(2:ℕ)*u0^(2:ℕ) + s4^(2:ℕ)*u6^(2:ℕ) + s5^(2:ℕ)*u0^(2:ℕ) + s5^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey14 + h20 + h21
  have h23 : y18 = u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey18 + ey16 + ey17
  have h24 : y20 = u0^(2:ℕ) + u3^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey20 + h23 + ey19
  have h25 : y23 = s3^(2:ℕ) + s4^(2:ℕ) := by linear_combination ey23 + ey21 + ey22
  have h26 : y25 = s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey25 + h25 + ey24
  have h27 : y15 = s3^(2:ℕ)*u0^(2:ℕ) + s3^(2:ℕ)*u3^(2:ℕ) + s3^(2:ℕ)*u6^(2:ℕ) + s4^(2:ℕ)*u0^(2:ℕ) + s4^(2:ℕ)*u3^(2:ℕ) + s4^(2:ℕ)*u6^(2:ℕ) + s5^(2:ℕ)*u0^(2:ℕ) + s5^(2:ℕ)*u3^(2:ℕ) + s5^(2:ℕ)*u6^(2:ℕ) := by linear_combination ey15 + h17 + h22
  have h28 : y26 = s3^(2:ℕ)*u0^(2:ℕ) + s3^(2:ℕ)*u3^(2:ℕ) + s3^(2:ℕ)*u6^(2:ℕ) + s4^(2:ℕ)*u0^(2:ℕ) + s4^(2:ℕ)*u3^(2:ℕ) + s4^(2:ℕ)*u6^(2:ℕ) + s5^(2:ℕ)*u0^(2:ℕ) + s5^(2:ℕ)*u3^(2:ℕ) + s5^(2:ℕ)*u6^(2:ℕ) := by linear_combination ey26 + (y25)*h24 + (u0^(2:ℕ) + u3^(2:ℕ) + u6^(2:ℕ))*h26
  have h29 : y15 = y26 := by linear_combination h27 - h28
  exact h29

/-- axis 0 projection balance 1 -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 3) * (n 3)) + ((((((s 4) * (u 6)) - ((s 5) * (u 3))) * (((s 4) * (u 6)) - ((s 5) * (u 3)))) + ((((s 5) * (u 0)) - ((s 3) * (u 6))) * (((s 5) * (u 0)) - ((s 3) * (u 6))))) + ((((s 3) * (u 3)) - ((s 4) * (u 0))) * (((s 3) * (u 3)) - ((s 4) * (u 0)))))) = (((((u 0) * (u 0)) + ((u 3) * (u 3))) + ((u 6) * (u 6))) * ((((s 3) * (s 3)) + ((s 4) * (s 4))) + ((s 5) * (s 5))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 6 18 rfl rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.state wf s u 3 rfl)]
  exact core2 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 12) (g.valR s u 15) (g.valR s u 18) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 15 39 (.bin .mul 3 12) rfl rfl) (Graph.row wf s u 16 40 (.bin .mul 4 15) rfl rfl) (Graph.row wf s u 17 41 (.bin .add 39 40) rfl rfl) (Graph.row wf s u 18 42 (.bin .mul 5 18) rfl rfl) (Graph.row wf s u 19 43 (.bin .add 41 42) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s0 s1 s2 s3 s4 s5 s6 s7 s8 u0 u3 u6 x24 x25 x26 x27 x28 x39 x40 x41 x42 x43 x54 x55 x56 x57 x58 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 : ℝ)
    (ex24 : x24 = (s0 * u0))
    (ex25 : x25 = (s1 * u3))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (s2 * u6))
    (ex28 : x28 = (x26 + x27))
    (ex39 : x39 = (s3 * u0))
    (ex40 : x40 = (s4 * u3))
    (ex41 : x41 = (x39 + x40))
    (ex42 : x42 = (s5 * u6))
    (ex43 : x43 = (x41 + x42))
    (ex54 : x54 = (s6 * u0))
    (ex55 : x55 = (s7 * u3))
    (ex56 : x56 = (x54 + x55))
    (ex57 : x57 = (s8 * u6))
    (ex58 : x58 = (x56 + x57))
    (ey0 : y0 = (s5 * s6))
    (ey1 : y1 = (s3 * s8))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s0 * s8))
    (ey4 : y4 = (s2 * s6))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s2 * s3))
    (ey7 : y7 = (s0 * s5))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x28 * y2))
    (ey10 : y10 = (x43 * y5))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x58 * y8))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (s4 * s8))
    (ey15 : y15 = (s5 * s7))
    (ey16 : y16 = (y14 - y15))
    (ey17 : y17 = (s2 * s7))
    (ey18 : y18 = (s1 * s8))
    (ey19 : y19 = (y17 - y18))
    (ey20 : y20 = (s1 * s5))
    (ey21 : y21 = (s2 * s4))
    (ey22 : y22 = (y20 - y21))
    (ey23 : y23 = (s0 * y16))
    (ey24 : y24 = (s3 * y19))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (s6 * y22))
    (ey27 : y27 = (y25 + y26))
    (ey28 : y28 = (u3 * y27))
    : y13 = y28 := by
  have h24 : x26 = s0*u0 + s1*u3 := by linear_combination ex26 + ex24 + ex25
  have h25 : x28 = s0*u0 + s1*u3 + s2*u6 := by linear_combination ex28 + h24 + ex27
  have h26 : x41 = s3*u0 + s4*u3 := by linear_combination ex41 + ex39 + ex40
  have h27 : x43 = s3*u0 + s4*u3 + s5*u6 := by linear_combination ex43 + h26 + ex42
  have h28 : x56 = s6*u0 + s7*u3 := by linear_combination ex56 + ex54 + ex55
  have h29 : x58 = s6*u0 + s7*u3 + s8*u6 := by linear_combination ex58 + h28 + ex57
  have h30 : y2 = -s3*s8 + s5*s6 := by linear_combination ey2 + ey0 - ey1
  have h31 : y5 = s0*s8 - s2*s6 := by linear_combination ey5 + ey3 - ey4
  have h32 : y8 = -s0*s5 + s2*s3 := by linear_combination ey8 + ey6 - ey7
  have h33 : y9 = -s0*s3*s8*u0 + s0*s5*s6*u0 - s1*s3*s8*u3 + s1*s5*s6*u3 - s2*s3*s8*u6 + s2*s5*s6*u6 := by linear_combination ey9 + (y2)*h25 + (s0*u0 + s1*u3 + s2*u6)*h30
  have h34 : y10 = s0*s3*s8*u0 + s0*s4*s8*u3 + s0*s5*s8*u6 - s2*s3*s6*u0 - s2*s4*s6*u3 - s2*s5*s6*u6 := by linear_combination ey10 + (y5)*h27 + (s3*u0 + s4*u3 + s5*u6)*h31
  have h35 : y11 = s0*s4*s8*u3 + s0*s5*s6*u0 + s0*s5*s8*u6 - s1*s3*s8*u3 + s1*s5*s6*u3 - s2*s3*s6*u0 - s2*s3*s8*u6 - s2*s4*s6*u3 := by linear_combination ey11 + h33 + h34
  have h36 : y12 = -s0*s5*s6*u0 - s0*s5*s7*u3 - s0*s5*s8*u6 + s2*s3*s6*u0 + s2*s3*s7*u3 + s2*s3*s8*u6 := by linear_combination ey12 + (y8)*h29 + (s6*u0 + s7*u3 + s8*u6)*h32
  have h37 : y16 = s4*s8 - s5*s7 := by linear_combination ey16 + ey14 - ey15
  have h38 : y19 = -s1*s8 + s2*s7 := by linear_combination ey19 + ey17 - ey18
  have h39 : y22 = s1*s5 - s2*s4 := by linear_combination ey22 + ey20 - ey21
  have h40 : y23 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey23 + (s0)*h37
  have h41 : y24 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey24 + (s3)*h38
  have h42 : y25 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey25 + h40 + h41
  have h43 : y26 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey26 + (s6)*h39
  have h44 : y27 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey27 + h42 + h43
  have h45 : y13 = s0*s4*s8*u3 - s0*s5*s7*u3 - s1*s3*s8*u3 + s1*s5*s6*u3 + s2*s3*s7*u3 - s2*s4*s6*u3 := by linear_combination ey13 + h35 + h36
  have h46 : y28 = s0*s4*s8*u3 - s0*s5*s7*u3 - s1*s3*s8*u3 + s1*s5*s6*u3 + s2*s3*s7*u3 - s2*s4*s6*u3 := by linear_combination ey28 + (u3)*h44
  have h47 : y13 = y28 := by linear_combination h45 - h46
  exact h47

/-- axis 0 adjugate coordinate 1 -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((((n 0) * (((s 5) * (s 6)) - ((s 3) * (s 8)))) + ((n 3) * (((s 0) * (s 8)) - ((s 2) * (s 6))))) + ((n 6) * (((s 2) * (s 3)) - ((s 0) * (s 5))))) = ((u 3) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 12) (g.valR s u 15) (g.valR s u 18) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 24 (.bin .mul 0 12) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 1 15) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 2 18) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 15 39 (.bin .mul 3 12) rfl rfl) (Graph.row wf s u 16 40 (.bin .mul 4 15) rfl rfl) (Graph.row wf s u 17 41 (.bin .add 39 40) rfl rfl) (Graph.row wf s u 18 42 (.bin .mul 5 18) rfl rfl) (Graph.row wf s u 19 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 30 54 (.bin .mul 6 12) rfl rfl) (Graph.row wf s u 31 55 (.bin .mul 7 15) rfl rfl) (Graph.row wf s u 32 56 (.bin .add 54 55) rfl rfl) (Graph.row wf s u 33 57 (.bin .mul 8 18) rfl rfl) (Graph.row wf s u 34 58 (.bin .add 56 57) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s6 s7 s8 u0 u3 u6 x54 x55 x56 x57 x58 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 : ℝ)
    (ex54 : x54 = (s6 * u0))
    (ex55 : x55 = (s7 * u3))
    (ex56 : x56 = (x54 + x55))
    (ex57 : x57 = (s8 * u6))
    (ex58 : x58 = (x56 + x57))
    (ey0 : y0 = (s7 * u6))
    (ey1 : y1 = (s8 * u3))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s8 * u0))
    (ey4 : y4 = (s6 * u6))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s6 * u3))
    (ey7 : y7 = (s7 * u0))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x58 * x58))
    (ey10 : y10 = (y2 * y2))
    (ey11 : y11 = (y5 * y5))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y8 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y9 + y14))
    (ey16 : y16 = (u0 * u0))
    (ey17 : y17 = (u3 * u3))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (u6 * u6))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (s6 * s6))
    (ey22 : y22 = (s7 * s7))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (s8 * s8))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (y20 * y25))
    : y15 = y26 := by
  have h12 : x56 = s6*u0 + s7*u3 := by linear_combination ex56 + ex54 + ex55
  have h13 : x58 = s6*u0 + s7*u3 + s8*u6 := by linear_combination ex58 + h12 + ex57
  have h14 : y2 = s7*u6 - s8*u3 := by linear_combination ey2 + ey0 - ey1
  have h15 : y5 = -s6*u6 + s8*u0 := by linear_combination ey5 + ey3 - ey4
  have h16 : y8 = s6*u3 - s7*u0 := by linear_combination ey8 + ey6 - ey7
  have h17 : y9 = 2*s6*s7*u0*u3 + 2*s6*s8*u0*u6 + s6^(2:ℕ)*u0^(2:ℕ) + 2*s7*s8*u3*u6 + s7^(2:ℕ)*u3^(2:ℕ) + s8^(2:ℕ)*u6^(2:ℕ) := by linear_combination ey9 + (x58)*h13 + (s6*u0 + s7*u3 + s8*u6)*h13
  have h18 : y10 = -2*s7*s8*u3*u6 + s7^(2:ℕ)*u6^(2:ℕ) + s8^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey10 + (y2)*h14 + (s7*u6 - s8*u3)*h14
  have h19 : y11 = -2*s6*s8*u0*u6 + s6^(2:ℕ)*u6^(2:ℕ) + s8^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey11 + (y5)*h15 + (-s6*u6 + s8*u0)*h15
  have h20 : y12 = -2*s6*s8*u0*u6 + s6^(2:ℕ)*u6^(2:ℕ) - 2*s7*s8*u3*u6 + s7^(2:ℕ)*u6^(2:ℕ) + s8^(2:ℕ)*u0^(2:ℕ) + s8^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey12 + h18 + h19
  have h21 : y13 = -2*s6*s7*u0*u3 + s6^(2:ℕ)*u3^(2:ℕ) + s7^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey13 + (y8)*h16 + (s6*u3 - s7*u0)*h16
  have h22 : y14 = -2*s6*s7*u0*u3 - 2*s6*s8*u0*u6 + s6^(2:ℕ)*u3^(2:ℕ) + s6^(2:ℕ)*u6^(2:ℕ) - 2*s7*s8*u3*u6 + s7^(2:ℕ)*u0^(2:ℕ) + s7^(2:ℕ)*u6^(2:ℕ) + s8^(2:ℕ)*u0^(2:ℕ) + s8^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey14 + h20 + h21
  have h23 : y18 = u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey18 + ey16 + ey17
  have h24 : y20 = u0^(2:ℕ) + u3^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey20 + h23 + ey19
  have h25 : y23 = s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey23 + ey21 + ey22
  have h26 : y25 = s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) := by linear_combination ey25 + h25 + ey24
  have h27 : y15 = s6^(2:ℕ)*u0^(2:ℕ) + s6^(2:ℕ)*u3^(2:ℕ) + s6^(2:ℕ)*u6^(2:ℕ) + s7^(2:ℕ)*u0^(2:ℕ) + s7^(2:ℕ)*u3^(2:ℕ) + s7^(2:ℕ)*u6^(2:ℕ) + s8^(2:ℕ)*u0^(2:ℕ) + s8^(2:ℕ)*u3^(2:ℕ) + s8^(2:ℕ)*u6^(2:ℕ) := by linear_combination ey15 + h17 + h22
  have h28 : y26 = s6^(2:ℕ)*u0^(2:ℕ) + s6^(2:ℕ)*u3^(2:ℕ) + s6^(2:ℕ)*u6^(2:ℕ) + s7^(2:ℕ)*u0^(2:ℕ) + s7^(2:ℕ)*u3^(2:ℕ) + s7^(2:ℕ)*u6^(2:ℕ) + s8^(2:ℕ)*u0^(2:ℕ) + s8^(2:ℕ)*u3^(2:ℕ) + s8^(2:ℕ)*u6^(2:ℕ) := by linear_combination ey26 + (y25)*h24 + (u0^(2:ℕ) + u3^(2:ℕ) + u6^(2:ℕ))*h26
  have h29 : y15 = y26 := by linear_combination h27 - h28
  exact h29

/-- axis 0 projection balance 2 -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((n 6) * (n 6)) + ((((((s 7) * (u 6)) - ((s 8) * (u 3))) * (((s 7) * (u 6)) - ((s 8) * (u 3)))) + ((((s 8) * (u 0)) - ((s 6) * (u 6))) * (((s 8) * (u 0)) - ((s 6) * (u 6))))) + ((((s 6) * (u 3)) - ((s 7) * (u 0))) * (((s 6) * (u 3)) - ((s 7) * (u 0)))))) = (((((u 0) * (u 0)) + ((u 3) * (u 3))) + ((u 6) * (u 6))) * ((((s 6) * (s 6)) + ((s 7) * (s 7))) + ((s 8) * (s 8))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 7 rfl), ← (Graph.input wf s u 6 18 rfl rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.state wf s u 6 rfl)]
  exact core4 (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 12) (g.valR s u 15) (g.valR s u 18) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 30 54 (.bin .mul 6 12) rfl rfl) (Graph.row wf s u 31 55 (.bin .mul 7 15) rfl rfl) (Graph.row wf s u 32 56 (.bin .add 54 55) rfl rfl) (Graph.row wf s u 33 57 (.bin .mul 8 18) rfl rfl) (Graph.row wf s u 34 58 (.bin .add 56 57) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (s0 s1 s2 s3 s4 s5 s6 s7 s8 u0 u3 u6 x24 x25 x26 x27 x28 x39 x40 x41 x42 x43 x54 x55 x56 x57 x58 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 : ℝ)
    (ex24 : x24 = (s0 * u0))
    (ex25 : x25 = (s1 * u3))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (s2 * u6))
    (ex28 : x28 = (x26 + x27))
    (ex39 : x39 = (s3 * u0))
    (ex40 : x40 = (s4 * u3))
    (ex41 : x41 = (x39 + x40))
    (ex42 : x42 = (s5 * u6))
    (ex43 : x43 = (x41 + x42))
    (ex54 : x54 = (s6 * u0))
    (ex55 : x55 = (s7 * u3))
    (ex56 : x56 = (x54 + x55))
    (ex57 : x57 = (s8 * u6))
    (ex58 : x58 = (x56 + x57))
    (ey0 : y0 = (s3 * s7))
    (ey1 : y1 = (s4 * s6))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s1 * s6))
    (ey4 : y4 = (s0 * s7))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s0 * s4))
    (ey7 : y7 = (s1 * s3))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x28 * y2))
    (ey10 : y10 = (x43 * y5))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x58 * y8))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (s4 * s8))
    (ey15 : y15 = (s5 * s7))
    (ey16 : y16 = (y14 - y15))
    (ey17 : y17 = (s2 * s7))
    (ey18 : y18 = (s1 * s8))
    (ey19 : y19 = (y17 - y18))
    (ey20 : y20 = (s1 * s5))
    (ey21 : y21 = (s2 * s4))
    (ey22 : y22 = (y20 - y21))
    (ey23 : y23 = (s0 * y16))
    (ey24 : y24 = (s3 * y19))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (s6 * y22))
    (ey27 : y27 = (y25 + y26))
    (ey28 : y28 = (u6 * y27))
    : y13 = y28 := by
  have h24 : x26 = s0*u0 + s1*u3 := by linear_combination ex26 + ex24 + ex25
  have h25 : x28 = s0*u0 + s1*u3 + s2*u6 := by linear_combination ex28 + h24 + ex27
  have h26 : x41 = s3*u0 + s4*u3 := by linear_combination ex41 + ex39 + ex40
  have h27 : x43 = s3*u0 + s4*u3 + s5*u6 := by linear_combination ex43 + h26 + ex42
  have h28 : x56 = s6*u0 + s7*u3 := by linear_combination ex56 + ex54 + ex55
  have h29 : x58 = s6*u0 + s7*u3 + s8*u6 := by linear_combination ex58 + h28 + ex57
  have h30 : y2 = s3*s7 - s4*s6 := by linear_combination ey2 + ey0 - ey1
  have h31 : y5 = -s0*s7 + s1*s6 := by linear_combination ey5 + ey3 - ey4
  have h32 : y8 = s0*s4 - s1*s3 := by linear_combination ey8 + ey6 - ey7
  have h33 : y9 = s0*s3*s7*u0 - s0*s4*s6*u0 + s1*s3*s7*u3 - s1*s4*s6*u3 + s2*s3*s7*u6 - s2*s4*s6*u6 := by linear_combination ey9 + (y2)*h25 + (s0*u0 + s1*u3 + s2*u6)*h30
  have h34 : y10 = -s0*s3*s7*u0 - s0*s4*s7*u3 - s0*s5*s7*u6 + s1*s3*s6*u0 + s1*s4*s6*u3 + s1*s5*s6*u6 := by linear_combination ey10 + (y5)*h27 + (s3*u0 + s4*u3 + s5*u6)*h31
  have h35 : y11 = -s0*s4*s6*u0 - s0*s4*s7*u3 - s0*s5*s7*u6 + s1*s3*s6*u0 + s1*s3*s7*u3 + s1*s5*s6*u6 + s2*s3*s7*u6 - s2*s4*s6*u6 := by linear_combination ey11 + h33 + h34
  have h36 : y12 = s0*s4*s6*u0 + s0*s4*s7*u3 + s0*s4*s8*u6 - s1*s3*s6*u0 - s1*s3*s7*u3 - s1*s3*s8*u6 := by linear_combination ey12 + (y8)*h29 + (s6*u0 + s7*u3 + s8*u6)*h32
  have h37 : y16 = s4*s8 - s5*s7 := by linear_combination ey16 + ey14 - ey15
  have h38 : y19 = -s1*s8 + s2*s7 := by linear_combination ey19 + ey17 - ey18
  have h39 : y22 = s1*s5 - s2*s4 := by linear_combination ey22 + ey20 - ey21
  have h40 : y23 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey23 + (s0)*h37
  have h41 : y24 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey24 + (s3)*h38
  have h42 : y25 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey25 + h40 + h41
  have h43 : y26 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey26 + (s6)*h39
  have h44 : y27 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey27 + h42 + h43
  have h45 : y13 = s0*s4*s8*u6 - s0*s5*s7*u6 - s1*s3*s8*u6 + s1*s5*s6*u6 + s2*s3*s7*u6 - s2*s4*s6*u6 := by linear_combination ey13 + h35 + h36
  have h46 : y28 = s0*s4*s8*u6 - s0*s5*s7*u6 - s1*s3*s8*u6 + s1*s5*s6*u6 + s2*s3*s7*u6 - s2*s4*s6*u6 := by linear_combination ey28 + (u6)*h44
  have h47 : y13 = y28 := by linear_combination h45 - h46
  exact h47

/-- axis 0 adjugate coordinate 2 -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((((n 0) * (((s 3) * (s 7)) - ((s 4) * (s 6)))) + ((n 3) * (((s 1) * (s 6)) - ((s 0) * (s 7))))) + ((n 6) * (((s 0) * (s 4)) - ((s 1) * (s 3))))) = ((u 6) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 6 18 rfl rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 12) (g.valR s u 15) (g.valR s u 18) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 24 (.bin .mul 0 12) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 1 15) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 2 18) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 15 39 (.bin .mul 3 12) rfl rfl) (Graph.row wf s u 16 40 (.bin .mul 4 15) rfl rfl) (Graph.row wf s u 17 41 (.bin .add 39 40) rfl rfl) (Graph.row wf s u 18 42 (.bin .mul 5 18) rfl rfl) (Graph.row wf s u 19 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 30 54 (.bin .mul 6 12) rfl rfl) (Graph.row wf s u 31 55 (.bin .mul 7 15) rfl rfl) (Graph.row wf s u 32 56 (.bin .add 54 55) rfl rfl) (Graph.row wf s u 33 57 (.bin .mul 8 18) rfl rfl) (Graph.row wf s u 34 58 (.bin .add 56 57) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core6 (s0 s1 s2 u1 u4 u7 x29 x30 x31 x32 x33 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 : ℝ)
    (ex29 : x29 = (s0 * u1))
    (ex30 : x30 = (s1 * u4))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (s2 * u7))
    (ex33 : x33 = (x31 + x32))
    (ey0 : y0 = (s1 * u7))
    (ey1 : y1 = (s2 * u4))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s2 * u1))
    (ey4 : y4 = (s0 * u7))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s0 * u4))
    (ey7 : y7 = (s1 * u1))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x33 * x33))
    (ey10 : y10 = (y2 * y2))
    (ey11 : y11 = (y5 * y5))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y8 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y9 + y14))
    (ey16 : y16 = (s0 * s0))
    (ey17 : y17 = (s1 * s1))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (s2 * s2))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (u1 * u1))
    (ey22 : y22 = (u4 * u4))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (u7 * u7))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (y20 * y25))
    : y15 = y26 := by
  have h12 : x31 = s0*u1 + s1*u4 := by linear_combination ex31 + ex29 + ex30
  have h13 : x33 = s0*u1 + s1*u4 + s2*u7 := by linear_combination ex33 + h12 + ex32
  have h14 : y2 = s1*u7 - s2*u4 := by linear_combination ey2 + ey0 - ey1
  have h15 : y5 = -s0*u7 + s2*u1 := by linear_combination ey5 + ey3 - ey4
  have h16 : y8 = s0*u4 - s1*u1 := by linear_combination ey8 + ey6 - ey7
  have h17 : y9 = 2*s0*s1*u1*u4 + 2*s0*s2*u1*u7 + s0^(2:ℕ)*u1^(2:ℕ) + 2*s1*s2*u4*u7 + s1^(2:ℕ)*u4^(2:ℕ) + s2^(2:ℕ)*u7^(2:ℕ) := by linear_combination ey9 + (x33)*h13 + (s0*u1 + s1*u4 + s2*u7)*h13
  have h18 : y10 = -2*s1*s2*u4*u7 + s1^(2:ℕ)*u7^(2:ℕ) + s2^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey10 + (y2)*h14 + (s1*u7 - s2*u4)*h14
  have h19 : y11 = -2*s0*s2*u1*u7 + s0^(2:ℕ)*u7^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey11 + (y5)*h15 + (-s0*u7 + s2*u1)*h15
  have h20 : y12 = -2*s0*s2*u1*u7 + s0^(2:ℕ)*u7^(2:ℕ) - 2*s1*s2*u4*u7 + s1^(2:ℕ)*u7^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) + s2^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey12 + h18 + h19
  have h21 : y13 = -2*s0*s1*u1*u4 + s0^(2:ℕ)*u4^(2:ℕ) + s1^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey13 + (y8)*h16 + (s0*u4 - s1*u1)*h16
  have h22 : y14 = -2*s0*s1*u1*u4 - 2*s0*s2*u1*u7 + s0^(2:ℕ)*u4^(2:ℕ) + s0^(2:ℕ)*u7^(2:ℕ) - 2*s1*s2*u4*u7 + s1^(2:ℕ)*u1^(2:ℕ) + s1^(2:ℕ)*u7^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) + s2^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey14 + h20 + h21
  have h23 : y18 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ey18 + ey16 + ey17
  have h24 : y20 = s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey20 + h23 + ey19
  have h25 : y23 = u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey23 + ey21 + ey22
  have h26 : y25 = u1^(2:ℕ) + u4^(2:ℕ) + u7^(2:ℕ) := by linear_combination ey25 + h25 + ey24
  have h27 : y15 = s0^(2:ℕ)*u1^(2:ℕ) + s0^(2:ℕ)*u4^(2:ℕ) + s0^(2:ℕ)*u7^(2:ℕ) + s1^(2:ℕ)*u1^(2:ℕ) + s1^(2:ℕ)*u4^(2:ℕ) + s1^(2:ℕ)*u7^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) + s2^(2:ℕ)*u4^(2:ℕ) + s2^(2:ℕ)*u7^(2:ℕ) := by linear_combination ey15 + h17 + h22
  have h28 : y26 = s0^(2:ℕ)*u1^(2:ℕ) + s0^(2:ℕ)*u4^(2:ℕ) + s0^(2:ℕ)*u7^(2:ℕ) + s1^(2:ℕ)*u1^(2:ℕ) + s1^(2:ℕ)*u4^(2:ℕ) + s1^(2:ℕ)*u7^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) + s2^(2:ℕ)*u4^(2:ℕ) + s2^(2:ℕ)*u7^(2:ℕ) := by linear_combination ey26 + (y25)*h24 + (s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ))*h26
  have h29 : y15 = y26 := by linear_combination h27 - h28
  exact h29

/-- axis 1 projection balance 0 -/
def Fact6 (s u n : Nat → ℝ) : Prop := (((n 1) * (n 1)) + ((((((s 1) * (u 7)) - ((s 2) * (u 4))) * (((s 1) * (u 7)) - ((s 2) * (u 4)))) + ((((s 2) * (u 1)) - ((s 0) * (u 7))) * (((s 2) * (u 1)) - ((s 0) * (u 7))))) + ((((s 0) * (u 4)) - ((s 1) * (u 1))) * (((s 0) * (u 4)) - ((s 1) * (u 1)))))) = (((((s 0) * (s 0)) + ((s 1) * (s 1))) + ((s 2) * (s 2))) * ((((u 1) * (u 1)) + ((u 4) * (u 4))) + ((u 7) * (u 7))))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 7 19 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 4 16 rfl rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 13) (g.valR s u 16) (g.valR s u 19) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 5 29 (.bin .mul 0 13) rfl rfl) (Graph.row wf s u 6 30 (.bin .mul 1 16) rfl rfl) (Graph.row wf s u 7 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 8 32 (.bin .mul 2 19) rfl rfl) (Graph.row wf s u 9 33 (.bin .add 31 32) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core7 (s0 s1 s2 s3 s4 s5 s6 s7 s8 u1 u4 u7 x29 x30 x31 x32 x33 x44 x45 x46 x47 x48 x59 x60 x61 x62 x63 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex29 : x29 = (s0 * u1))
    (ex30 : x30 = (s1 * u4))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (s2 * u7))
    (ex33 : x33 = (x31 + x32))
    (ex44 : x44 = (s3 * u1))
    (ex45 : x45 = (s4 * u4))
    (ex46 : x46 = (x44 + x45))
    (ex47 : x47 = (s5 * u7))
    (ex48 : x48 = (x46 + x47))
    (ex59 : x59 = (s6 * u1))
    (ex60 : x60 = (s7 * u4))
    (ex61 : x61 = (x59 + x60))
    (ex62 : x62 = (s8 * u7))
    (ex63 : x63 = (x61 + x62))
    (ey0 : y0 = (s4 * s8))
    (ey1 : y1 = (s5 * s7))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s2 * s7))
    (ey4 : y4 = (s1 * s8))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s1 * s5))
    (ey7 : y7 = (s2 * s4))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x33 * y2))
    (ey10 : y10 = (x48 * y5))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x63 * y8))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (s0 * y2))
    (ey15 : y15 = (s3 * y5))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (s6 * y8))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (u1 * y18))
    : y13 = y19 := by
  have h24 : x31 = s0*u1 + s1*u4 := by linear_combination ex31 + ex29 + ex30
  have h25 : x33 = s0*u1 + s1*u4 + s2*u7 := by linear_combination ex33 + h24 + ex32
  have h26 : x46 = s3*u1 + s4*u4 := by linear_combination ex46 + ex44 + ex45
  have h27 : x48 = s3*u1 + s4*u4 + s5*u7 := by linear_combination ex48 + h26 + ex47
  have h28 : x61 = s6*u1 + s7*u4 := by linear_combination ex61 + ex59 + ex60
  have h29 : x63 = s6*u1 + s7*u4 + s8*u7 := by linear_combination ex63 + h28 + ex62
  have h30 : y2 = s4*s8 - s5*s7 := by linear_combination ey2 + ey0 - ey1
  have h31 : y5 = -s1*s8 + s2*s7 := by linear_combination ey5 + ey3 - ey4
  have h32 : y8 = s1*s5 - s2*s4 := by linear_combination ey8 + ey6 - ey7
  have h33 : y9 = s0*s4*s8*u1 - s0*s5*s7*u1 + s1*s4*s8*u4 - s1*s5*s7*u4 + s2*s4*s8*u7 - s2*s5*s7*u7 := by linear_combination ey9 + (y2)*h25 + (s0*u1 + s1*u4 + s2*u7)*h30
  have h34 : y10 = -s1*s3*s8*u1 - s1*s4*s8*u4 - s1*s5*s8*u7 + s2*s3*s7*u1 + s2*s4*s7*u4 + s2*s5*s7*u7 := by linear_combination ey10 + (y5)*h27 + (s3*u1 + s4*u4 + s5*u7)*h31
  have h35 : y11 = s0*s4*s8*u1 - s0*s5*s7*u1 - s1*s3*s8*u1 - s1*s5*s7*u4 - s1*s5*s8*u7 + s2*s3*s7*u1 + s2*s4*s7*u4 + s2*s4*s8*u7 := by linear_combination ey11 + h33 + h34
  have h36 : y12 = s1*s5*s6*u1 + s1*s5*s7*u4 + s1*s5*s8*u7 - s2*s4*s6*u1 - s2*s4*s7*u4 - s2*s4*s8*u7 := by linear_combination ey12 + (y8)*h29 + (s6*u1 + s7*u4 + s8*u7)*h32
  have h37 : y14 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey14 + (s0)*h30
  have h38 : y15 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey15 + (s3)*h31
  have h39 : y16 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey16 + h37 + h38
  have h40 : y17 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey17 + (s6)*h32
  have h41 : y18 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey18 + h39 + h40
  have h42 : y13 = s0*s4*s8*u1 - s0*s5*s7*u1 - s1*s3*s8*u1 + s1*s5*s6*u1 + s2*s3*s7*u1 - s2*s4*s6*u1 := by linear_combination ey13 + h35 + h36
  have h43 : y19 = s0*s4*s8*u1 - s0*s5*s7*u1 - s1*s3*s8*u1 + s1*s5*s6*u1 + s2*s3*s7*u1 - s2*s4*s6*u1 := by linear_combination ey19 + (u1)*h41
  have h44 : y13 = y19 := by linear_combination h42 - h43
  exact h44

/-- axis 1 adjugate coordinate 0 -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((((n 1) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((n 4) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((n 7) * (((s 1) * (s 5)) - ((s 2) * (s 4))))) = ((u 1) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 6 rfl)]
  exact core7 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 13) (g.valR s u 16) (g.valR s u 19) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 5 29 (.bin .mul 0 13) rfl rfl) (Graph.row wf s u 6 30 (.bin .mul 1 16) rfl rfl) (Graph.row wf s u 7 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 8 32 (.bin .mul 2 19) rfl rfl) (Graph.row wf s u 9 33 (.bin .add 31 32) rfl rfl) (Graph.row wf s u 20 44 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 21 45 (.bin .mul 4 16) rfl rfl) (Graph.row wf s u 22 46 (.bin .add 44 45) rfl rfl) (Graph.row wf s u 23 47 (.bin .mul 5 19) rfl rfl) (Graph.row wf s u 24 48 (.bin .add 46 47) rfl rfl) (Graph.row wf s u 35 59 (.bin .mul 6 13) rfl rfl) (Graph.row wf s u 36 60 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 37 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s u 38 62 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 39 63 (.bin .add 61 62) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core8 (s3 s4 s5 u1 u4 u7 x44 x45 x46 x47 x48 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 : ℝ)
    (ex44 : x44 = (s3 * u1))
    (ex45 : x45 = (s4 * u4))
    (ex46 : x46 = (x44 + x45))
    (ex47 : x47 = (s5 * u7))
    (ex48 : x48 = (x46 + x47))
    (ey0 : y0 = (s4 * u7))
    (ey1 : y1 = (s5 * u4))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s5 * u1))
    (ey4 : y4 = (s3 * u7))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s3 * u4))
    (ey7 : y7 = (s4 * u1))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x48 * x48))
    (ey10 : y10 = (y2 * y2))
    (ey11 : y11 = (y5 * y5))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y8 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y9 + y14))
    (ey16 : y16 = (s3 * s3))
    (ey17 : y17 = (s4 * s4))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (s5 * s5))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (u1 * u1))
    (ey22 : y22 = (u4 * u4))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (u7 * u7))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (y20 * y25))
    : y15 = y26 := by
  have h12 : x46 = s3*u1 + s4*u4 := by linear_combination ex46 + ex44 + ex45
  have h13 : x48 = s3*u1 + s4*u4 + s5*u7 := by linear_combination ex48 + h12 + ex47
  have h14 : y2 = s4*u7 - s5*u4 := by linear_combination ey2 + ey0 - ey1
  have h15 : y5 = -s3*u7 + s5*u1 := by linear_combination ey5 + ey3 - ey4
  have h16 : y8 = s3*u4 - s4*u1 := by linear_combination ey8 + ey6 - ey7
  have h17 : y9 = 2*s3*s4*u1*u4 + 2*s3*s5*u1*u7 + s3^(2:ℕ)*u1^(2:ℕ) + 2*s4*s5*u4*u7 + s4^(2:ℕ)*u4^(2:ℕ) + s5^(2:ℕ)*u7^(2:ℕ) := by linear_combination ey9 + (x48)*h13 + (s3*u1 + s4*u4 + s5*u7)*h13
  have h18 : y10 = -2*s4*s5*u4*u7 + s4^(2:ℕ)*u7^(2:ℕ) + s5^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey10 + (y2)*h14 + (s4*u7 - s5*u4)*h14
  have h19 : y11 = -2*s3*s5*u1*u7 + s3^(2:ℕ)*u7^(2:ℕ) + s5^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey11 + (y5)*h15 + (-s3*u7 + s5*u1)*h15
  have h20 : y12 = -2*s3*s5*u1*u7 + s3^(2:ℕ)*u7^(2:ℕ) - 2*s4*s5*u4*u7 + s4^(2:ℕ)*u7^(2:ℕ) + s5^(2:ℕ)*u1^(2:ℕ) + s5^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey12 + h18 + h19
  have h21 : y13 = -2*s3*s4*u1*u4 + s3^(2:ℕ)*u4^(2:ℕ) + s4^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey13 + (y8)*h16 + (s3*u4 - s4*u1)*h16
  have h22 : y14 = -2*s3*s4*u1*u4 - 2*s3*s5*u1*u7 + s3^(2:ℕ)*u4^(2:ℕ) + s3^(2:ℕ)*u7^(2:ℕ) - 2*s4*s5*u4*u7 + s4^(2:ℕ)*u1^(2:ℕ) + s4^(2:ℕ)*u7^(2:ℕ) + s5^(2:ℕ)*u1^(2:ℕ) + s5^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey14 + h20 + h21
  have h23 : y18 = s3^(2:ℕ) + s4^(2:ℕ) := by linear_combination ey18 + ey16 + ey17
  have h24 : y20 = s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey20 + h23 + ey19
  have h25 : y23 = u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey23 + ey21 + ey22
  have h26 : y25 = u1^(2:ℕ) + u4^(2:ℕ) + u7^(2:ℕ) := by linear_combination ey25 + h25 + ey24
  have h27 : y15 = s3^(2:ℕ)*u1^(2:ℕ) + s3^(2:ℕ)*u4^(2:ℕ) + s3^(2:ℕ)*u7^(2:ℕ) + s4^(2:ℕ)*u1^(2:ℕ) + s4^(2:ℕ)*u4^(2:ℕ) + s4^(2:ℕ)*u7^(2:ℕ) + s5^(2:ℕ)*u1^(2:ℕ) + s5^(2:ℕ)*u4^(2:ℕ) + s5^(2:ℕ)*u7^(2:ℕ) := by linear_combination ey15 + h17 + h22
  have h28 : y26 = s3^(2:ℕ)*u1^(2:ℕ) + s3^(2:ℕ)*u4^(2:ℕ) + s3^(2:ℕ)*u7^(2:ℕ) + s4^(2:ℕ)*u1^(2:ℕ) + s4^(2:ℕ)*u4^(2:ℕ) + s4^(2:ℕ)*u7^(2:ℕ) + s5^(2:ℕ)*u1^(2:ℕ) + s5^(2:ℕ)*u4^(2:ℕ) + s5^(2:ℕ)*u7^(2:ℕ) := by linear_combination ey26 + (y25)*h24 + (s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ))*h26
  have h29 : y15 = y26 := by linear_combination h27 - h28
  exact h29

/-- axis 1 projection balance 1 -/
def Fact8 (s u n : Nat → ℝ) : Prop := (((n 4) * (n 4)) + ((((((s 4) * (u 7)) - ((s 5) * (u 4))) * (((s 4) * (u 7)) - ((s 5) * (u 4)))) + ((((s 5) * (u 1)) - ((s 3) * (u 7))) * (((s 5) * (u 1)) - ((s 3) * (u 7))))) + ((((s 3) * (u 4)) - ((s 4) * (u 1))) * (((s 3) * (u 4)) - ((s 4) * (u 1)))))) = (((((s 3) * (s 3)) + ((s 4) * (s 4))) + ((s 5) * (s 5))) * ((((u 1) * (u 1)) + ((u 4) * (u 4))) + ((u 7) * (u 7))))

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 7 19 rfl rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 4 16 rfl rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.state wf s u 3 rfl)]
  exact core8 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 13) (g.valR s u 16) (g.valR s u 19) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 20 44 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 21 45 (.bin .mul 4 16) rfl rfl) (Graph.row wf s u 22 46 (.bin .add 44 45) rfl rfl) (Graph.row wf s u 23 47 (.bin .mul 5 19) rfl rfl) (Graph.row wf s u 24 48 (.bin .add 46 47) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core9 (s0 s1 s2 s3 s4 s5 s6 s7 s8 u1 u4 u7 x29 x30 x31 x32 x33 x44 x45 x46 x47 x48 x59 x60 x61 x62 x63 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 : ℝ)
    (ex29 : x29 = (s0 * u1))
    (ex30 : x30 = (s1 * u4))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (s2 * u7))
    (ex33 : x33 = (x31 + x32))
    (ex44 : x44 = (s3 * u1))
    (ex45 : x45 = (s4 * u4))
    (ex46 : x46 = (x44 + x45))
    (ex47 : x47 = (s5 * u7))
    (ex48 : x48 = (x46 + x47))
    (ex59 : x59 = (s6 * u1))
    (ex60 : x60 = (s7 * u4))
    (ex61 : x61 = (x59 + x60))
    (ex62 : x62 = (s8 * u7))
    (ex63 : x63 = (x61 + x62))
    (ey0 : y0 = (s5 * s6))
    (ey1 : y1 = (s3 * s8))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s0 * s8))
    (ey4 : y4 = (s2 * s6))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s2 * s3))
    (ey7 : y7 = (s0 * s5))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x33 * y2))
    (ey10 : y10 = (x48 * y5))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x63 * y8))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (s4 * s8))
    (ey15 : y15 = (s5 * s7))
    (ey16 : y16 = (y14 - y15))
    (ey17 : y17 = (s2 * s7))
    (ey18 : y18 = (s1 * s8))
    (ey19 : y19 = (y17 - y18))
    (ey20 : y20 = (s1 * s5))
    (ey21 : y21 = (s2 * s4))
    (ey22 : y22 = (y20 - y21))
    (ey23 : y23 = (s0 * y16))
    (ey24 : y24 = (s3 * y19))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (s6 * y22))
    (ey27 : y27 = (y25 + y26))
    (ey28 : y28 = (u4 * y27))
    : y13 = y28 := by
  have h24 : x31 = s0*u1 + s1*u4 := by linear_combination ex31 + ex29 + ex30
  have h25 : x33 = s0*u1 + s1*u4 + s2*u7 := by linear_combination ex33 + h24 + ex32
  have h26 : x46 = s3*u1 + s4*u4 := by linear_combination ex46 + ex44 + ex45
  have h27 : x48 = s3*u1 + s4*u4 + s5*u7 := by linear_combination ex48 + h26 + ex47
  have h28 : x61 = s6*u1 + s7*u4 := by linear_combination ex61 + ex59 + ex60
  have h29 : x63 = s6*u1 + s7*u4 + s8*u7 := by linear_combination ex63 + h28 + ex62
  have h30 : y2 = -s3*s8 + s5*s6 := by linear_combination ey2 + ey0 - ey1
  have h31 : y5 = s0*s8 - s2*s6 := by linear_combination ey5 + ey3 - ey4
  have h32 : y8 = -s0*s5 + s2*s3 := by linear_combination ey8 + ey6 - ey7
  have h33 : y9 = -s0*s3*s8*u1 + s0*s5*s6*u1 - s1*s3*s8*u4 + s1*s5*s6*u4 - s2*s3*s8*u7 + s2*s5*s6*u7 := by linear_combination ey9 + (y2)*h25 + (s0*u1 + s1*u4 + s2*u7)*h30
  have h34 : y10 = s0*s3*s8*u1 + s0*s4*s8*u4 + s0*s5*s8*u7 - s2*s3*s6*u1 - s2*s4*s6*u4 - s2*s5*s6*u7 := by linear_combination ey10 + (y5)*h27 + (s3*u1 + s4*u4 + s5*u7)*h31
  have h35 : y11 = s0*s4*s8*u4 + s0*s5*s6*u1 + s0*s5*s8*u7 - s1*s3*s8*u4 + s1*s5*s6*u4 - s2*s3*s6*u1 - s2*s3*s8*u7 - s2*s4*s6*u4 := by linear_combination ey11 + h33 + h34
  have h36 : y12 = -s0*s5*s6*u1 - s0*s5*s7*u4 - s0*s5*s8*u7 + s2*s3*s6*u1 + s2*s3*s7*u4 + s2*s3*s8*u7 := by linear_combination ey12 + (y8)*h29 + (s6*u1 + s7*u4 + s8*u7)*h32
  have h37 : y16 = s4*s8 - s5*s7 := by linear_combination ey16 + ey14 - ey15
  have h38 : y19 = -s1*s8 + s2*s7 := by linear_combination ey19 + ey17 - ey18
  have h39 : y22 = s1*s5 - s2*s4 := by linear_combination ey22 + ey20 - ey21
  have h40 : y23 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey23 + (s0)*h37
  have h41 : y24 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey24 + (s3)*h38
  have h42 : y25 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey25 + h40 + h41
  have h43 : y26 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey26 + (s6)*h39
  have h44 : y27 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey27 + h42 + h43
  have h45 : y13 = s0*s4*s8*u4 - s0*s5*s7*u4 - s1*s3*s8*u4 + s1*s5*s6*u4 + s2*s3*s7*u4 - s2*s4*s6*u4 := by linear_combination ey13 + h35 + h36
  have h46 : y28 = s0*s4*s8*u4 - s0*s5*s7*u4 - s1*s3*s8*u4 + s1*s5*s6*u4 + s2*s3*s7*u4 - s2*s4*s6*u4 := by linear_combination ey28 + (u4)*h44
  have h47 : y13 = y28 := by linear_combination h45 - h46
  exact h47

/-- axis 1 adjugate coordinate 1 -/
def Fact9 (s u n : Nat → ℝ) : Prop := ((((n 1) * (((s 5) * (s 6)) - ((s 3) * (s 8)))) + ((n 4) * (((s 0) * (s 8)) - ((s 2) * (s 6))))) + ((n 7) * (((s 2) * (s 3)) - ((s 0) * (s 5))))) = ((u 4) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 4 16 rfl rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core9 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 13) (g.valR s u 16) (g.valR s u 19) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 5 29 (.bin .mul 0 13) rfl rfl) (Graph.row wf s u 6 30 (.bin .mul 1 16) rfl rfl) (Graph.row wf s u 7 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 8 32 (.bin .mul 2 19) rfl rfl) (Graph.row wf s u 9 33 (.bin .add 31 32) rfl rfl) (Graph.row wf s u 20 44 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 21 45 (.bin .mul 4 16) rfl rfl) (Graph.row wf s u 22 46 (.bin .add 44 45) rfl rfl) (Graph.row wf s u 23 47 (.bin .mul 5 19) rfl rfl) (Graph.row wf s u 24 48 (.bin .add 46 47) rfl rfl) (Graph.row wf s u 35 59 (.bin .mul 6 13) rfl rfl) (Graph.row wf s u 36 60 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 37 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s u 38 62 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 39 63 (.bin .add 61 62) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core10 (s6 s7 s8 u1 u4 u7 x59 x60 x61 x62 x63 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 : ℝ)
    (ex59 : x59 = (s6 * u1))
    (ex60 : x60 = (s7 * u4))
    (ex61 : x61 = (x59 + x60))
    (ex62 : x62 = (s8 * u7))
    (ex63 : x63 = (x61 + x62))
    (ey0 : y0 = (s7 * u7))
    (ey1 : y1 = (s8 * u4))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s8 * u1))
    (ey4 : y4 = (s6 * u7))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s6 * u4))
    (ey7 : y7 = (s7 * u1))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x63 * x63))
    (ey10 : y10 = (y2 * y2))
    (ey11 : y11 = (y5 * y5))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y8 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y9 + y14))
    (ey16 : y16 = (s6 * s6))
    (ey17 : y17 = (s7 * s7))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (s8 * s8))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (u1 * u1))
    (ey22 : y22 = (u4 * u4))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (u7 * u7))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (y20 * y25))
    : y15 = y26 := by
  have h12 : x61 = s6*u1 + s7*u4 := by linear_combination ex61 + ex59 + ex60
  have h13 : x63 = s6*u1 + s7*u4 + s8*u7 := by linear_combination ex63 + h12 + ex62
  have h14 : y2 = s7*u7 - s8*u4 := by linear_combination ey2 + ey0 - ey1
  have h15 : y5 = -s6*u7 + s8*u1 := by linear_combination ey5 + ey3 - ey4
  have h16 : y8 = s6*u4 - s7*u1 := by linear_combination ey8 + ey6 - ey7
  have h17 : y9 = 2*s6*s7*u1*u4 + 2*s6*s8*u1*u7 + s6^(2:ℕ)*u1^(2:ℕ) + 2*s7*s8*u4*u7 + s7^(2:ℕ)*u4^(2:ℕ) + s8^(2:ℕ)*u7^(2:ℕ) := by linear_combination ey9 + (x63)*h13 + (s6*u1 + s7*u4 + s8*u7)*h13
  have h18 : y10 = -2*s7*s8*u4*u7 + s7^(2:ℕ)*u7^(2:ℕ) + s8^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey10 + (y2)*h14 + (s7*u7 - s8*u4)*h14
  have h19 : y11 = -2*s6*s8*u1*u7 + s6^(2:ℕ)*u7^(2:ℕ) + s8^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey11 + (y5)*h15 + (-s6*u7 + s8*u1)*h15
  have h20 : y12 = -2*s6*s8*u1*u7 + s6^(2:ℕ)*u7^(2:ℕ) - 2*s7*s8*u4*u7 + s7^(2:ℕ)*u7^(2:ℕ) + s8^(2:ℕ)*u1^(2:ℕ) + s8^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey12 + h18 + h19
  have h21 : y13 = -2*s6*s7*u1*u4 + s6^(2:ℕ)*u4^(2:ℕ) + s7^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey13 + (y8)*h16 + (s6*u4 - s7*u1)*h16
  have h22 : y14 = -2*s6*s7*u1*u4 - 2*s6*s8*u1*u7 + s6^(2:ℕ)*u4^(2:ℕ) + s6^(2:ℕ)*u7^(2:ℕ) - 2*s7*s8*u4*u7 + s7^(2:ℕ)*u1^(2:ℕ) + s7^(2:ℕ)*u7^(2:ℕ) + s8^(2:ℕ)*u1^(2:ℕ) + s8^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey14 + h20 + h21
  have h23 : y18 = s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey18 + ey16 + ey17
  have h24 : y20 = s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) := by linear_combination ey20 + h23 + ey19
  have h25 : y23 = u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey23 + ey21 + ey22
  have h26 : y25 = u1^(2:ℕ) + u4^(2:ℕ) + u7^(2:ℕ) := by linear_combination ey25 + h25 + ey24
  have h27 : y15 = s6^(2:ℕ)*u1^(2:ℕ) + s6^(2:ℕ)*u4^(2:ℕ) + s6^(2:ℕ)*u7^(2:ℕ) + s7^(2:ℕ)*u1^(2:ℕ) + s7^(2:ℕ)*u4^(2:ℕ) + s7^(2:ℕ)*u7^(2:ℕ) + s8^(2:ℕ)*u1^(2:ℕ) + s8^(2:ℕ)*u4^(2:ℕ) + s8^(2:ℕ)*u7^(2:ℕ) := by linear_combination ey15 + h17 + h22
  have h28 : y26 = s6^(2:ℕ)*u1^(2:ℕ) + s6^(2:ℕ)*u4^(2:ℕ) + s6^(2:ℕ)*u7^(2:ℕ) + s7^(2:ℕ)*u1^(2:ℕ) + s7^(2:ℕ)*u4^(2:ℕ) + s7^(2:ℕ)*u7^(2:ℕ) + s8^(2:ℕ)*u1^(2:ℕ) + s8^(2:ℕ)*u4^(2:ℕ) + s8^(2:ℕ)*u7^(2:ℕ) := by linear_combination ey26 + (y25)*h24 + (s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ))*h26
  have h29 : y15 = y26 := by linear_combination h27 - h28
  exact h29

/-- axis 1 projection balance 2 -/
def Fact10 (s u n : Nat → ℝ) : Prop := (((n 7) * (n 7)) + ((((((s 7) * (u 7)) - ((s 8) * (u 4))) * (((s 7) * (u 7)) - ((s 8) * (u 4)))) + ((((s 8) * (u 1)) - ((s 6) * (u 7))) * (((s 8) * (u 1)) - ((s 6) * (u 7))))) + ((((s 6) * (u 4)) - ((s 7) * (u 1))) * (((s 6) * (u 4)) - ((s 7) * (u 1)))))) = (((((s 6) * (s 6)) + ((s 7) * (s 7))) + ((s 8) * (s 8))) * ((((u 1) * (u 1)) + ((u 4) * (u 4))) + ((u 7) * (u 7))))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.state wf s u 7 rfl), ← (Graph.input wf s u 7 19 rfl rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.input wf s u 4 16 rfl rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.state wf s u 6 rfl)]
  exact core10 (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 13) (g.valR s u 16) (g.valR s u 19) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 35 59 (.bin .mul 6 13) rfl rfl) (Graph.row wf s u 36 60 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 37 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s u 38 62 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 39 63 (.bin .add 61 62) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core11 (s0 s1 s2 s3 s4 s5 s6 s7 s8 u1 u4 u7 x29 x30 x31 x32 x33 x44 x45 x46 x47 x48 x59 x60 x61 x62 x63 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 : ℝ)
    (ex29 : x29 = (s0 * u1))
    (ex30 : x30 = (s1 * u4))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (s2 * u7))
    (ex33 : x33 = (x31 + x32))
    (ex44 : x44 = (s3 * u1))
    (ex45 : x45 = (s4 * u4))
    (ex46 : x46 = (x44 + x45))
    (ex47 : x47 = (s5 * u7))
    (ex48 : x48 = (x46 + x47))
    (ex59 : x59 = (s6 * u1))
    (ex60 : x60 = (s7 * u4))
    (ex61 : x61 = (x59 + x60))
    (ex62 : x62 = (s8 * u7))
    (ex63 : x63 = (x61 + x62))
    (ey0 : y0 = (s3 * s7))
    (ey1 : y1 = (s4 * s6))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s1 * s6))
    (ey4 : y4 = (s0 * s7))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s0 * s4))
    (ey7 : y7 = (s1 * s3))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x33 * y2))
    (ey10 : y10 = (x48 * y5))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x63 * y8))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (s4 * s8))
    (ey15 : y15 = (s5 * s7))
    (ey16 : y16 = (y14 - y15))
    (ey17 : y17 = (s2 * s7))
    (ey18 : y18 = (s1 * s8))
    (ey19 : y19 = (y17 - y18))
    (ey20 : y20 = (s1 * s5))
    (ey21 : y21 = (s2 * s4))
    (ey22 : y22 = (y20 - y21))
    (ey23 : y23 = (s0 * y16))
    (ey24 : y24 = (s3 * y19))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (s6 * y22))
    (ey27 : y27 = (y25 + y26))
    (ey28 : y28 = (u7 * y27))
    : y13 = y28 := by
  have h24 : x31 = s0*u1 + s1*u4 := by linear_combination ex31 + ex29 + ex30
  have h25 : x33 = s0*u1 + s1*u4 + s2*u7 := by linear_combination ex33 + h24 + ex32
  have h26 : x46 = s3*u1 + s4*u4 := by linear_combination ex46 + ex44 + ex45
  have h27 : x48 = s3*u1 + s4*u4 + s5*u7 := by linear_combination ex48 + h26 + ex47
  have h28 : x61 = s6*u1 + s7*u4 := by linear_combination ex61 + ex59 + ex60
  have h29 : x63 = s6*u1 + s7*u4 + s8*u7 := by linear_combination ex63 + h28 + ex62
  have h30 : y2 = s3*s7 - s4*s6 := by linear_combination ey2 + ey0 - ey1
  have h31 : y5 = -s0*s7 + s1*s6 := by linear_combination ey5 + ey3 - ey4
  have h32 : y8 = s0*s4 - s1*s3 := by linear_combination ey8 + ey6 - ey7
  have h33 : y9 = s0*s3*s7*u1 - s0*s4*s6*u1 + s1*s3*s7*u4 - s1*s4*s6*u4 + s2*s3*s7*u7 - s2*s4*s6*u7 := by linear_combination ey9 + (y2)*h25 + (s0*u1 + s1*u4 + s2*u7)*h30
  have h34 : y10 = -s0*s3*s7*u1 - s0*s4*s7*u4 - s0*s5*s7*u7 + s1*s3*s6*u1 + s1*s4*s6*u4 + s1*s5*s6*u7 := by linear_combination ey10 + (y5)*h27 + (s3*u1 + s4*u4 + s5*u7)*h31
  have h35 : y11 = -s0*s4*s6*u1 - s0*s4*s7*u4 - s0*s5*s7*u7 + s1*s3*s6*u1 + s1*s3*s7*u4 + s1*s5*s6*u7 + s2*s3*s7*u7 - s2*s4*s6*u7 := by linear_combination ey11 + h33 + h34
  have h36 : y12 = s0*s4*s6*u1 + s0*s4*s7*u4 + s0*s4*s8*u7 - s1*s3*s6*u1 - s1*s3*s7*u4 - s1*s3*s8*u7 := by linear_combination ey12 + (y8)*h29 + (s6*u1 + s7*u4 + s8*u7)*h32
  have h37 : y16 = s4*s8 - s5*s7 := by linear_combination ey16 + ey14 - ey15
  have h38 : y19 = -s1*s8 + s2*s7 := by linear_combination ey19 + ey17 - ey18
  have h39 : y22 = s1*s5 - s2*s4 := by linear_combination ey22 + ey20 - ey21
  have h40 : y23 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey23 + (s0)*h37
  have h41 : y24 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey24 + (s3)*h38
  have h42 : y25 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey25 + h40 + h41
  have h43 : y26 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey26 + (s6)*h39
  have h44 : y27 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey27 + h42 + h43
  have h45 : y13 = s0*s4*s8*u7 - s0*s5*s7*u7 - s1*s3*s8*u7 + s1*s5*s6*u7 + s2*s3*s7*u7 - s2*s4*s6*u7 := by linear_combination ey13 + h35 + h36
  have h46 : y28 = s0*s4*s8*u7 - s0*s5*s7*u7 - s1*s3*s8*u7 + s1*s5*s6*u7 + s2*s3*s7*u7 - s2*s4*s6*u7 := by linear_combination ey28 + (u7)*h44
  have h47 : y13 = y28 := by linear_combination h45 - h46
  exact h47

/-- axis 1 adjugate coordinate 2 -/
def Fact11 (s u n : Nat → ℝ) : Prop := ((((n 1) * (((s 3) * (s 7)) - ((s 4) * (s 6)))) + ((n 4) * (((s 1) * (s 6)) - ((s 0) * (s 7))))) + ((n 7) * (((s 0) * (s 4)) - ((s 1) * (s 3))))) = ((u 7) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 7 19 rfl rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core11 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 13) (g.valR s u 16) (g.valR s u 19) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 5 29 (.bin .mul 0 13) rfl rfl) (Graph.row wf s u 6 30 (.bin .mul 1 16) rfl rfl) (Graph.row wf s u 7 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 8 32 (.bin .mul 2 19) rfl rfl) (Graph.row wf s u 9 33 (.bin .add 31 32) rfl rfl) (Graph.row wf s u 20 44 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 21 45 (.bin .mul 4 16) rfl rfl) (Graph.row wf s u 22 46 (.bin .add 44 45) rfl rfl) (Graph.row wf s u 23 47 (.bin .mul 5 19) rfl rfl) (Graph.row wf s u 24 48 (.bin .add 46 47) rfl rfl) (Graph.row wf s u 35 59 (.bin .mul 6 13) rfl rfl) (Graph.row wf s u 36 60 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 37 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s u 38 62 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 39 63 (.bin .add 61 62) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core12 (s0 s1 s2 u2 u5 u8 x34 x35 x36 x37 x38 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 : ℝ)
    (ex34 : x34 = (s0 * u2))
    (ex35 : x35 = (s1 * u5))
    (ex36 : x36 = (x34 + x35))
    (ex37 : x37 = (s2 * u8))
    (ex38 : x38 = (x36 + x37))
    (ey0 : y0 = (s1 * u8))
    (ey1 : y1 = (s2 * u5))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s2 * u2))
    (ey4 : y4 = (s0 * u8))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s0 * u5))
    (ey7 : y7 = (s1 * u2))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x38 * x38))
    (ey10 : y10 = (y2 * y2))
    (ey11 : y11 = (y5 * y5))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y8 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y9 + y14))
    (ey16 : y16 = (s0 * s0))
    (ey17 : y17 = (s1 * s1))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (s2 * s2))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (u2 * u2))
    (ey22 : y22 = (u5 * u5))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (u8 * u8))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (y20 * y25))
    : y15 = y26 := by
  have h12 : x36 = s0*u2 + s1*u5 := by linear_combination ex36 + ex34 + ex35
  have h13 : x38 = s0*u2 + s1*u5 + s2*u8 := by linear_combination ex38 + h12 + ex37
  have h14 : y2 = s1*u8 - s2*u5 := by linear_combination ey2 + ey0 - ey1
  have h15 : y5 = -s0*u8 + s2*u2 := by linear_combination ey5 + ey3 - ey4
  have h16 : y8 = s0*u5 - s1*u2 := by linear_combination ey8 + ey6 - ey7
  have h17 : y9 = 2*s0*s1*u2*u5 + 2*s0*s2*u2*u8 + s0^(2:ℕ)*u2^(2:ℕ) + 2*s1*s2*u5*u8 + s1^(2:ℕ)*u5^(2:ℕ) + s2^(2:ℕ)*u8^(2:ℕ) := by linear_combination ey9 + (x38)*h13 + (s0*u2 + s1*u5 + s2*u8)*h13
  have h18 : y10 = -2*s1*s2*u5*u8 + s1^(2:ℕ)*u8^(2:ℕ) + s2^(2:ℕ)*u5^(2:ℕ) := by linear_combination ey10 + (y2)*h14 + (s1*u8 - s2*u5)*h14
  have h19 : y11 = -2*s0*s2*u2*u8 + s0^(2:ℕ)*u8^(2:ℕ) + s2^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey11 + (y5)*h15 + (-s0*u8 + s2*u2)*h15
  have h20 : y12 = -2*s0*s2*u2*u8 + s0^(2:ℕ)*u8^(2:ℕ) - 2*s1*s2*u5*u8 + s1^(2:ℕ)*u8^(2:ℕ) + s2^(2:ℕ)*u2^(2:ℕ) + s2^(2:ℕ)*u5^(2:ℕ) := by linear_combination ey12 + h18 + h19
  have h21 : y13 = -2*s0*s1*u2*u5 + s0^(2:ℕ)*u5^(2:ℕ) + s1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey13 + (y8)*h16 + (s0*u5 - s1*u2)*h16
  have h22 : y14 = -2*s0*s1*u2*u5 - 2*s0*s2*u2*u8 + s0^(2:ℕ)*u5^(2:ℕ) + s0^(2:ℕ)*u8^(2:ℕ) - 2*s1*s2*u5*u8 + s1^(2:ℕ)*u2^(2:ℕ) + s1^(2:ℕ)*u8^(2:ℕ) + s2^(2:ℕ)*u2^(2:ℕ) + s2^(2:ℕ)*u5^(2:ℕ) := by linear_combination ey14 + h20 + h21
  have h23 : y18 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ey18 + ey16 + ey17
  have h24 : y20 = s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey20 + h23 + ey19
  have h25 : y23 = u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey23 + ey21 + ey22
  have h26 : y25 = u2^(2:ℕ) + u5^(2:ℕ) + u8^(2:ℕ) := by linear_combination ey25 + h25 + ey24
  have h27 : y15 = s0^(2:ℕ)*u2^(2:ℕ) + s0^(2:ℕ)*u5^(2:ℕ) + s0^(2:ℕ)*u8^(2:ℕ) + s1^(2:ℕ)*u2^(2:ℕ) + s1^(2:ℕ)*u5^(2:ℕ) + s1^(2:ℕ)*u8^(2:ℕ) + s2^(2:ℕ)*u2^(2:ℕ) + s2^(2:ℕ)*u5^(2:ℕ) + s2^(2:ℕ)*u8^(2:ℕ) := by linear_combination ey15 + h17 + h22
  have h28 : y26 = s0^(2:ℕ)*u2^(2:ℕ) + s0^(2:ℕ)*u5^(2:ℕ) + s0^(2:ℕ)*u8^(2:ℕ) + s1^(2:ℕ)*u2^(2:ℕ) + s1^(2:ℕ)*u5^(2:ℕ) + s1^(2:ℕ)*u8^(2:ℕ) + s2^(2:ℕ)*u2^(2:ℕ) + s2^(2:ℕ)*u5^(2:ℕ) + s2^(2:ℕ)*u8^(2:ℕ) := by linear_combination ey26 + (y25)*h24 + (s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ))*h26
  have h29 : y15 = y26 := by linear_combination h27 - h28
  exact h29

/-- axis 2 projection balance 0 -/
def Fact12 (s u n : Nat → ℝ) : Prop := (((n 2) * (n 2)) + ((((((s 1) * (u 8)) - ((s 2) * (u 5))) * (((s 1) * (u 8)) - ((s 2) * (u 5)))) + ((((s 2) * (u 2)) - ((s 0) * (u 8))) * (((s 2) * (u 2)) - ((s 0) * (u 8))))) + ((((s 0) * (u 5)) - ((s 1) * (u 2))) * (((s 0) * (u 5)) - ((s 1) * (u 2)))))) = (((((s 0) * (s 0)) + ((s 1) * (s 1))) + ((s 2) * (s 2))) * ((((u 2) * (u 2)) + ((u 5) * (u 5))) + ((u 8) * (u 8))))

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 8 20 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 5 17 rfl rfl), ← (Graph.input wf s u 2 14 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core12 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 14) (g.valR s u 17) (g.valR s u 20) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 10 34 (.bin .mul 0 14) rfl rfl) (Graph.row wf s u 11 35 (.bin .mul 1 17) rfl rfl) (Graph.row wf s u 12 36 (.bin .add 34 35) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 2 20) rfl rfl) (Graph.row wf s u 14 38 (.bin .add 36 37) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core13 (s0 s1 s2 s3 s4 s5 s6 s7 s8 u2 u5 u8 x34 x35 x36 x37 x38 x49 x50 x51 x52 x53 x64 x65 x66 x67 x68 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex34 : x34 = (s0 * u2))
    (ex35 : x35 = (s1 * u5))
    (ex36 : x36 = (x34 + x35))
    (ex37 : x37 = (s2 * u8))
    (ex38 : x38 = (x36 + x37))
    (ex49 : x49 = (s3 * u2))
    (ex50 : x50 = (s4 * u5))
    (ex51 : x51 = (x49 + x50))
    (ex52 : x52 = (s5 * u8))
    (ex53 : x53 = (x51 + x52))
    (ex64 : x64 = (s6 * u2))
    (ex65 : x65 = (s7 * u5))
    (ex66 : x66 = (x64 + x65))
    (ex67 : x67 = (s8 * u8))
    (ex68 : x68 = (x66 + x67))
    (ey0 : y0 = (s4 * s8))
    (ey1 : y1 = (s5 * s7))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s2 * s7))
    (ey4 : y4 = (s1 * s8))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s1 * s5))
    (ey7 : y7 = (s2 * s4))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x38 * y2))
    (ey10 : y10 = (x53 * y5))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x68 * y8))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (s0 * y2))
    (ey15 : y15 = (s3 * y5))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (s6 * y8))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (u2 * y18))
    : y13 = y19 := by
  have h24 : x36 = s0*u2 + s1*u5 := by linear_combination ex36 + ex34 + ex35
  have h25 : x38 = s0*u2 + s1*u5 + s2*u8 := by linear_combination ex38 + h24 + ex37
  have h26 : x51 = s3*u2 + s4*u5 := by linear_combination ex51 + ex49 + ex50
  have h27 : x53 = s3*u2 + s4*u5 + s5*u8 := by linear_combination ex53 + h26 + ex52
  have h28 : x66 = s6*u2 + s7*u5 := by linear_combination ex66 + ex64 + ex65
  have h29 : x68 = s6*u2 + s7*u5 + s8*u8 := by linear_combination ex68 + h28 + ex67
  have h30 : y2 = s4*s8 - s5*s7 := by linear_combination ey2 + ey0 - ey1
  have h31 : y5 = -s1*s8 + s2*s7 := by linear_combination ey5 + ey3 - ey4
  have h32 : y8 = s1*s5 - s2*s4 := by linear_combination ey8 + ey6 - ey7
  have h33 : y9 = s0*s4*s8*u2 - s0*s5*s7*u2 + s1*s4*s8*u5 - s1*s5*s7*u5 + s2*s4*s8*u8 - s2*s5*s7*u8 := by linear_combination ey9 + (y2)*h25 + (s0*u2 + s1*u5 + s2*u8)*h30
  have h34 : y10 = -s1*s3*s8*u2 - s1*s4*s8*u5 - s1*s5*s8*u8 + s2*s3*s7*u2 + s2*s4*s7*u5 + s2*s5*s7*u8 := by linear_combination ey10 + (y5)*h27 + (s3*u2 + s4*u5 + s5*u8)*h31
  have h35 : y11 = s0*s4*s8*u2 - s0*s5*s7*u2 - s1*s3*s8*u2 - s1*s5*s7*u5 - s1*s5*s8*u8 + s2*s3*s7*u2 + s2*s4*s7*u5 + s2*s4*s8*u8 := by linear_combination ey11 + h33 + h34
  have h36 : y12 = s1*s5*s6*u2 + s1*s5*s7*u5 + s1*s5*s8*u8 - s2*s4*s6*u2 - s2*s4*s7*u5 - s2*s4*s8*u8 := by linear_combination ey12 + (y8)*h29 + (s6*u2 + s7*u5 + s8*u8)*h32
  have h37 : y14 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey14 + (s0)*h30
  have h38 : y15 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey15 + (s3)*h31
  have h39 : y16 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey16 + h37 + h38
  have h40 : y17 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey17 + (s6)*h32
  have h41 : y18 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey18 + h39 + h40
  have h42 : y13 = s0*s4*s8*u2 - s0*s5*s7*u2 - s1*s3*s8*u2 + s1*s5*s6*u2 + s2*s3*s7*u2 - s2*s4*s6*u2 := by linear_combination ey13 + h35 + h36
  have h43 : y19 = s0*s4*s8*u2 - s0*s5*s7*u2 - s1*s3*s8*u2 + s1*s5*s6*u2 + s2*s3*s7*u2 - s2*s4*s6*u2 := by linear_combination ey19 + (u2)*h41
  have h44 : y13 = y19 := by linear_combination h42 - h43
  exact h44

/-- axis 2 adjugate coordinate 0 -/
def Fact13 (s u n : Nat → ℝ) : Prop := ((((n 2) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((n 5) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((n 8) * (((s 1) * (s 5)) - ((s 2) * (s 4))))) = ((u 2) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 2 14 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 6 rfl)]
  exact core13 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 14) (g.valR s u 17) (g.valR s u 20) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 10 34 (.bin .mul 0 14) rfl rfl) (Graph.row wf s u 11 35 (.bin .mul 1 17) rfl rfl) (Graph.row wf s u 12 36 (.bin .add 34 35) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 2 20) rfl rfl) (Graph.row wf s u 14 38 (.bin .add 36 37) rfl rfl) (Graph.row wf s u 25 49 (.bin .mul 3 14) rfl rfl) (Graph.row wf s u 26 50 (.bin .mul 4 17) rfl rfl) (Graph.row wf s u 27 51 (.bin .add 49 50) rfl rfl) (Graph.row wf s u 28 52 (.bin .mul 5 20) rfl rfl) (Graph.row wf s u 29 53 (.bin .add 51 52) rfl rfl) (Graph.row wf s u 40 64 (.bin .mul 6 14) rfl rfl) (Graph.row wf s u 41 65 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 42 66 (.bin .add 64 65) rfl rfl) (Graph.row wf s u 43 67 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 44 68 (.bin .add 66 67) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core14 (s3 s4 s5 u2 u5 u8 x49 x50 x51 x52 x53 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 : ℝ)
    (ex49 : x49 = (s3 * u2))
    (ex50 : x50 = (s4 * u5))
    (ex51 : x51 = (x49 + x50))
    (ex52 : x52 = (s5 * u8))
    (ex53 : x53 = (x51 + x52))
    (ey0 : y0 = (s4 * u8))
    (ey1 : y1 = (s5 * u5))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s5 * u2))
    (ey4 : y4 = (s3 * u8))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s3 * u5))
    (ey7 : y7 = (s4 * u2))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x53 * x53))
    (ey10 : y10 = (y2 * y2))
    (ey11 : y11 = (y5 * y5))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y8 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y9 + y14))
    (ey16 : y16 = (s3 * s3))
    (ey17 : y17 = (s4 * s4))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (s5 * s5))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (u2 * u2))
    (ey22 : y22 = (u5 * u5))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (u8 * u8))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (y20 * y25))
    : y15 = y26 := by
  have h12 : x51 = s3*u2 + s4*u5 := by linear_combination ex51 + ex49 + ex50
  have h13 : x53 = s3*u2 + s4*u5 + s5*u8 := by linear_combination ex53 + h12 + ex52
  have h14 : y2 = s4*u8 - s5*u5 := by linear_combination ey2 + ey0 - ey1
  have h15 : y5 = -s3*u8 + s5*u2 := by linear_combination ey5 + ey3 - ey4
  have h16 : y8 = s3*u5 - s4*u2 := by linear_combination ey8 + ey6 - ey7
  have h17 : y9 = 2*s3*s4*u2*u5 + 2*s3*s5*u2*u8 + s3^(2:ℕ)*u2^(2:ℕ) + 2*s4*s5*u5*u8 + s4^(2:ℕ)*u5^(2:ℕ) + s5^(2:ℕ)*u8^(2:ℕ) := by linear_combination ey9 + (x53)*h13 + (s3*u2 + s4*u5 + s5*u8)*h13
  have h18 : y10 = -2*s4*s5*u5*u8 + s4^(2:ℕ)*u8^(2:ℕ) + s5^(2:ℕ)*u5^(2:ℕ) := by linear_combination ey10 + (y2)*h14 + (s4*u8 - s5*u5)*h14
  have h19 : y11 = -2*s3*s5*u2*u8 + s3^(2:ℕ)*u8^(2:ℕ) + s5^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey11 + (y5)*h15 + (-s3*u8 + s5*u2)*h15
  have h20 : y12 = -2*s3*s5*u2*u8 + s3^(2:ℕ)*u8^(2:ℕ) - 2*s4*s5*u5*u8 + s4^(2:ℕ)*u8^(2:ℕ) + s5^(2:ℕ)*u2^(2:ℕ) + s5^(2:ℕ)*u5^(2:ℕ) := by linear_combination ey12 + h18 + h19
  have h21 : y13 = -2*s3*s4*u2*u5 + s3^(2:ℕ)*u5^(2:ℕ) + s4^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey13 + (y8)*h16 + (s3*u5 - s4*u2)*h16
  have h22 : y14 = -2*s3*s4*u2*u5 - 2*s3*s5*u2*u8 + s3^(2:ℕ)*u5^(2:ℕ) + s3^(2:ℕ)*u8^(2:ℕ) - 2*s4*s5*u5*u8 + s4^(2:ℕ)*u2^(2:ℕ) + s4^(2:ℕ)*u8^(2:ℕ) + s5^(2:ℕ)*u2^(2:ℕ) + s5^(2:ℕ)*u5^(2:ℕ) := by linear_combination ey14 + h20 + h21
  have h23 : y18 = s3^(2:ℕ) + s4^(2:ℕ) := by linear_combination ey18 + ey16 + ey17
  have h24 : y20 = s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey20 + h23 + ey19
  have h25 : y23 = u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey23 + ey21 + ey22
  have h26 : y25 = u2^(2:ℕ) + u5^(2:ℕ) + u8^(2:ℕ) := by linear_combination ey25 + h25 + ey24
  have h27 : y15 = s3^(2:ℕ)*u2^(2:ℕ) + s3^(2:ℕ)*u5^(2:ℕ) + s3^(2:ℕ)*u8^(2:ℕ) + s4^(2:ℕ)*u2^(2:ℕ) + s4^(2:ℕ)*u5^(2:ℕ) + s4^(2:ℕ)*u8^(2:ℕ) + s5^(2:ℕ)*u2^(2:ℕ) + s5^(2:ℕ)*u5^(2:ℕ) + s5^(2:ℕ)*u8^(2:ℕ) := by linear_combination ey15 + h17 + h22
  have h28 : y26 = s3^(2:ℕ)*u2^(2:ℕ) + s3^(2:ℕ)*u5^(2:ℕ) + s3^(2:ℕ)*u8^(2:ℕ) + s4^(2:ℕ)*u2^(2:ℕ) + s4^(2:ℕ)*u5^(2:ℕ) + s4^(2:ℕ)*u8^(2:ℕ) + s5^(2:ℕ)*u2^(2:ℕ) + s5^(2:ℕ)*u5^(2:ℕ) + s5^(2:ℕ)*u8^(2:ℕ) := by linear_combination ey26 + (y25)*h24 + (s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ))*h26
  have h29 : y15 = y26 := by linear_combination h27 - h28
  exact h29

/-- axis 2 projection balance 1 -/
def Fact14 (s u n : Nat → ℝ) : Prop := (((n 5) * (n 5)) + ((((((s 4) * (u 8)) - ((s 5) * (u 5))) * (((s 4) * (u 8)) - ((s 5) * (u 5)))) + ((((s 5) * (u 2)) - ((s 3) * (u 8))) * (((s 5) * (u 2)) - ((s 3) * (u 8))))) + ((((s 3) * (u 5)) - ((s 4) * (u 2))) * (((s 3) * (u 5)) - ((s 4) * (u 2)))))) = (((((s 3) * (s 3)) + ((s 4) * (s 4))) + ((s 5) * (s 5))) * ((((u 2) * (u 2)) + ((u 5) * (u 5))) + ((u 8) * (u 8))))

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 8 20 rfl rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 5 17 rfl rfl), ← (Graph.input wf s u 2 14 rfl rfl), ← (Graph.state wf s u 3 rfl)]
  exact core14 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 14) (g.valR s u 17) (g.valR s u 20) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 25 49 (.bin .mul 3 14) rfl rfl) (Graph.row wf s u 26 50 (.bin .mul 4 17) rfl rfl) (Graph.row wf s u 27 51 (.bin .add 49 50) rfl rfl) (Graph.row wf s u 28 52 (.bin .mul 5 20) rfl rfl) (Graph.row wf s u 29 53 (.bin .add 51 52) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core15 (s0 s1 s2 s3 s4 s5 s6 s7 s8 u2 u5 u8 x34 x35 x36 x37 x38 x49 x50 x51 x52 x53 x64 x65 x66 x67 x68 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 : ℝ)
    (ex34 : x34 = (s0 * u2))
    (ex35 : x35 = (s1 * u5))
    (ex36 : x36 = (x34 + x35))
    (ex37 : x37 = (s2 * u8))
    (ex38 : x38 = (x36 + x37))
    (ex49 : x49 = (s3 * u2))
    (ex50 : x50 = (s4 * u5))
    (ex51 : x51 = (x49 + x50))
    (ex52 : x52 = (s5 * u8))
    (ex53 : x53 = (x51 + x52))
    (ex64 : x64 = (s6 * u2))
    (ex65 : x65 = (s7 * u5))
    (ex66 : x66 = (x64 + x65))
    (ex67 : x67 = (s8 * u8))
    (ex68 : x68 = (x66 + x67))
    (ey0 : y0 = (s5 * s6))
    (ey1 : y1 = (s3 * s8))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s0 * s8))
    (ey4 : y4 = (s2 * s6))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s2 * s3))
    (ey7 : y7 = (s0 * s5))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x38 * y2))
    (ey10 : y10 = (x53 * y5))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x68 * y8))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (s4 * s8))
    (ey15 : y15 = (s5 * s7))
    (ey16 : y16 = (y14 - y15))
    (ey17 : y17 = (s2 * s7))
    (ey18 : y18 = (s1 * s8))
    (ey19 : y19 = (y17 - y18))
    (ey20 : y20 = (s1 * s5))
    (ey21 : y21 = (s2 * s4))
    (ey22 : y22 = (y20 - y21))
    (ey23 : y23 = (s0 * y16))
    (ey24 : y24 = (s3 * y19))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (s6 * y22))
    (ey27 : y27 = (y25 + y26))
    (ey28 : y28 = (u5 * y27))
    : y13 = y28 := by
  have h24 : x36 = s0*u2 + s1*u5 := by linear_combination ex36 + ex34 + ex35
  have h25 : x38 = s0*u2 + s1*u5 + s2*u8 := by linear_combination ex38 + h24 + ex37
  have h26 : x51 = s3*u2 + s4*u5 := by linear_combination ex51 + ex49 + ex50
  have h27 : x53 = s3*u2 + s4*u5 + s5*u8 := by linear_combination ex53 + h26 + ex52
  have h28 : x66 = s6*u2 + s7*u5 := by linear_combination ex66 + ex64 + ex65
  have h29 : x68 = s6*u2 + s7*u5 + s8*u8 := by linear_combination ex68 + h28 + ex67
  have h30 : y2 = -s3*s8 + s5*s6 := by linear_combination ey2 + ey0 - ey1
  have h31 : y5 = s0*s8 - s2*s6 := by linear_combination ey5 + ey3 - ey4
  have h32 : y8 = -s0*s5 + s2*s3 := by linear_combination ey8 + ey6 - ey7
  have h33 : y9 = -s0*s3*s8*u2 + s0*s5*s6*u2 - s1*s3*s8*u5 + s1*s5*s6*u5 - s2*s3*s8*u8 + s2*s5*s6*u8 := by linear_combination ey9 + (y2)*h25 + (s0*u2 + s1*u5 + s2*u8)*h30
  have h34 : y10 = s0*s3*s8*u2 + s0*s4*s8*u5 + s0*s5*s8*u8 - s2*s3*s6*u2 - s2*s4*s6*u5 - s2*s5*s6*u8 := by linear_combination ey10 + (y5)*h27 + (s3*u2 + s4*u5 + s5*u8)*h31
  have h35 : y11 = s0*s4*s8*u5 + s0*s5*s6*u2 + s0*s5*s8*u8 - s1*s3*s8*u5 + s1*s5*s6*u5 - s2*s3*s6*u2 - s2*s3*s8*u8 - s2*s4*s6*u5 := by linear_combination ey11 + h33 + h34
  have h36 : y12 = -s0*s5*s6*u2 - s0*s5*s7*u5 - s0*s5*s8*u8 + s2*s3*s6*u2 + s2*s3*s7*u5 + s2*s3*s8*u8 := by linear_combination ey12 + (y8)*h29 + (s6*u2 + s7*u5 + s8*u8)*h32
  have h37 : y16 = s4*s8 - s5*s7 := by linear_combination ey16 + ey14 - ey15
  have h38 : y19 = -s1*s8 + s2*s7 := by linear_combination ey19 + ey17 - ey18
  have h39 : y22 = s1*s5 - s2*s4 := by linear_combination ey22 + ey20 - ey21
  have h40 : y23 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey23 + (s0)*h37
  have h41 : y24 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey24 + (s3)*h38
  have h42 : y25 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey25 + h40 + h41
  have h43 : y26 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey26 + (s6)*h39
  have h44 : y27 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey27 + h42 + h43
  have h45 : y13 = s0*s4*s8*u5 - s0*s5*s7*u5 - s1*s3*s8*u5 + s1*s5*s6*u5 + s2*s3*s7*u5 - s2*s4*s6*u5 := by linear_combination ey13 + h35 + h36
  have h46 : y28 = s0*s4*s8*u5 - s0*s5*s7*u5 - s1*s3*s8*u5 + s1*s5*s6*u5 + s2*s3*s7*u5 - s2*s4*s6*u5 := by linear_combination ey28 + (u5)*h44
  have h47 : y13 = y28 := by linear_combination h45 - h46
  exact h47

/-- axis 2 adjugate coordinate 1 -/
def Fact15 (s u n : Nat → ℝ) : Prop := ((((n 2) * (((s 5) * (s 6)) - ((s 3) * (s 8)))) + ((n 5) * (((s 0) * (s 8)) - ((s 2) * (s 6))))) + ((n 8) * (((s 2) * (s 3)) - ((s 0) * (s 5))))) = ((u 5) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 5 17 rfl rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core15 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 14) (g.valR s u 17) (g.valR s u 20) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 10 34 (.bin .mul 0 14) rfl rfl) (Graph.row wf s u 11 35 (.bin .mul 1 17) rfl rfl) (Graph.row wf s u 12 36 (.bin .add 34 35) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 2 20) rfl rfl) (Graph.row wf s u 14 38 (.bin .add 36 37) rfl rfl) (Graph.row wf s u 25 49 (.bin .mul 3 14) rfl rfl) (Graph.row wf s u 26 50 (.bin .mul 4 17) rfl rfl) (Graph.row wf s u 27 51 (.bin .add 49 50) rfl rfl) (Graph.row wf s u 28 52 (.bin .mul 5 20) rfl rfl) (Graph.row wf s u 29 53 (.bin .add 51 52) rfl rfl) (Graph.row wf s u 40 64 (.bin .mul 6 14) rfl rfl) (Graph.row wf s u 41 65 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 42 66 (.bin .add 64 65) rfl rfl) (Graph.row wf s u 43 67 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 44 68 (.bin .add 66 67) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core16 (s6 s7 s8 u2 u5 u8 x64 x65 x66 x67 x68 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 : ℝ)
    (ex64 : x64 = (s6 * u2))
    (ex65 : x65 = (s7 * u5))
    (ex66 : x66 = (x64 + x65))
    (ex67 : x67 = (s8 * u8))
    (ex68 : x68 = (x66 + x67))
    (ey0 : y0 = (s7 * u8))
    (ey1 : y1 = (s8 * u5))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s8 * u2))
    (ey4 : y4 = (s6 * u8))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s6 * u5))
    (ey7 : y7 = (s7 * u2))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x68 * x68))
    (ey10 : y10 = (y2 * y2))
    (ey11 : y11 = (y5 * y5))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y8 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y9 + y14))
    (ey16 : y16 = (s6 * s6))
    (ey17 : y17 = (s7 * s7))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (s8 * s8))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (u2 * u2))
    (ey22 : y22 = (u5 * u5))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (u8 * u8))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (y20 * y25))
    : y15 = y26 := by
  have h12 : x66 = s6*u2 + s7*u5 := by linear_combination ex66 + ex64 + ex65
  have h13 : x68 = s6*u2 + s7*u5 + s8*u8 := by linear_combination ex68 + h12 + ex67
  have h14 : y2 = s7*u8 - s8*u5 := by linear_combination ey2 + ey0 - ey1
  have h15 : y5 = -s6*u8 + s8*u2 := by linear_combination ey5 + ey3 - ey4
  have h16 : y8 = s6*u5 - s7*u2 := by linear_combination ey8 + ey6 - ey7
  have h17 : y9 = 2*s6*s7*u2*u5 + 2*s6*s8*u2*u8 + s6^(2:ℕ)*u2^(2:ℕ) + 2*s7*s8*u5*u8 + s7^(2:ℕ)*u5^(2:ℕ) + s8^(2:ℕ)*u8^(2:ℕ) := by linear_combination ey9 + (x68)*h13 + (s6*u2 + s7*u5 + s8*u8)*h13
  have h18 : y10 = -2*s7*s8*u5*u8 + s7^(2:ℕ)*u8^(2:ℕ) + s8^(2:ℕ)*u5^(2:ℕ) := by linear_combination ey10 + (y2)*h14 + (s7*u8 - s8*u5)*h14
  have h19 : y11 = -2*s6*s8*u2*u8 + s6^(2:ℕ)*u8^(2:ℕ) + s8^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey11 + (y5)*h15 + (-s6*u8 + s8*u2)*h15
  have h20 : y12 = -2*s6*s8*u2*u8 + s6^(2:ℕ)*u8^(2:ℕ) - 2*s7*s8*u5*u8 + s7^(2:ℕ)*u8^(2:ℕ) + s8^(2:ℕ)*u2^(2:ℕ) + s8^(2:ℕ)*u5^(2:ℕ) := by linear_combination ey12 + h18 + h19
  have h21 : y13 = -2*s6*s7*u2*u5 + s6^(2:ℕ)*u5^(2:ℕ) + s7^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey13 + (y8)*h16 + (s6*u5 - s7*u2)*h16
  have h22 : y14 = -2*s6*s7*u2*u5 - 2*s6*s8*u2*u8 + s6^(2:ℕ)*u5^(2:ℕ) + s6^(2:ℕ)*u8^(2:ℕ) - 2*s7*s8*u5*u8 + s7^(2:ℕ)*u2^(2:ℕ) + s7^(2:ℕ)*u8^(2:ℕ) + s8^(2:ℕ)*u2^(2:ℕ) + s8^(2:ℕ)*u5^(2:ℕ) := by linear_combination ey14 + h20 + h21
  have h23 : y18 = s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey18 + ey16 + ey17
  have h24 : y20 = s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) := by linear_combination ey20 + h23 + ey19
  have h25 : y23 = u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey23 + ey21 + ey22
  have h26 : y25 = u2^(2:ℕ) + u5^(2:ℕ) + u8^(2:ℕ) := by linear_combination ey25 + h25 + ey24
  have h27 : y15 = s6^(2:ℕ)*u2^(2:ℕ) + s6^(2:ℕ)*u5^(2:ℕ) + s6^(2:ℕ)*u8^(2:ℕ) + s7^(2:ℕ)*u2^(2:ℕ) + s7^(2:ℕ)*u5^(2:ℕ) + s7^(2:ℕ)*u8^(2:ℕ) + s8^(2:ℕ)*u2^(2:ℕ) + s8^(2:ℕ)*u5^(2:ℕ) + s8^(2:ℕ)*u8^(2:ℕ) := by linear_combination ey15 + h17 + h22
  have h28 : y26 = s6^(2:ℕ)*u2^(2:ℕ) + s6^(2:ℕ)*u5^(2:ℕ) + s6^(2:ℕ)*u8^(2:ℕ) + s7^(2:ℕ)*u2^(2:ℕ) + s7^(2:ℕ)*u5^(2:ℕ) + s7^(2:ℕ)*u8^(2:ℕ) + s8^(2:ℕ)*u2^(2:ℕ) + s8^(2:ℕ)*u5^(2:ℕ) + s8^(2:ℕ)*u8^(2:ℕ) := by linear_combination ey26 + (y25)*h24 + (s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ))*h26
  have h29 : y15 = y26 := by linear_combination h27 - h28
  exact h29

/-- axis 2 projection balance 2 -/
def Fact16 (s u n : Nat → ℝ) : Prop := (((n 8) * (n 8)) + ((((((s 7) * (u 8)) - ((s 8) * (u 5))) * (((s 7) * (u 8)) - ((s 8) * (u 5)))) + ((((s 8) * (u 2)) - ((s 6) * (u 8))) * (((s 8) * (u 2)) - ((s 6) * (u 8))))) + ((((s 6) * (u 5)) - ((s 7) * (u 2))) * (((s 6) * (u 5)) - ((s 7) * (u 2)))))) = (((((s 6) * (s 6)) + ((s 7) * (s 7))) + ((s 8) * (s 8))) * ((((u 2) * (u 2)) + ((u 5) * (u 5))) + ((u 8) * (u 8))))

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  rw [← (Graph.state wf s u 7 rfl), ← (Graph.input wf s u 8 20 rfl rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.input wf s u 5 17 rfl rfl), ← (Graph.input wf s u 2 14 rfl rfl), ← (Graph.state wf s u 6 rfl)]
  exact core16 (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 14) (g.valR s u 17) (g.valR s u 20) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 40 64 (.bin .mul 6 14) rfl rfl) (Graph.row wf s u 41 65 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 42 66 (.bin .add 64 65) rfl rfl) (Graph.row wf s u 43 67 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 44 68 (.bin .add 66 67) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core17 (s0 s1 s2 s3 s4 s5 s6 s7 s8 u2 u5 u8 x34 x35 x36 x37 x38 x49 x50 x51 x52 x53 x64 x65 x66 x67 x68 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 : ℝ)
    (ex34 : x34 = (s0 * u2))
    (ex35 : x35 = (s1 * u5))
    (ex36 : x36 = (x34 + x35))
    (ex37 : x37 = (s2 * u8))
    (ex38 : x38 = (x36 + x37))
    (ex49 : x49 = (s3 * u2))
    (ex50 : x50 = (s4 * u5))
    (ex51 : x51 = (x49 + x50))
    (ex52 : x52 = (s5 * u8))
    (ex53 : x53 = (x51 + x52))
    (ex64 : x64 = (s6 * u2))
    (ex65 : x65 = (s7 * u5))
    (ex66 : x66 = (x64 + x65))
    (ex67 : x67 = (s8 * u8))
    (ex68 : x68 = (x66 + x67))
    (ey0 : y0 = (s3 * s7))
    (ey1 : y1 = (s4 * s6))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s1 * s6))
    (ey4 : y4 = (s0 * s7))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s0 * s4))
    (ey7 : y7 = (s1 * s3))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (x38 * y2))
    (ey10 : y10 = (x53 * y5))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x68 * y8))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (s4 * s8))
    (ey15 : y15 = (s5 * s7))
    (ey16 : y16 = (y14 - y15))
    (ey17 : y17 = (s2 * s7))
    (ey18 : y18 = (s1 * s8))
    (ey19 : y19 = (y17 - y18))
    (ey20 : y20 = (s1 * s5))
    (ey21 : y21 = (s2 * s4))
    (ey22 : y22 = (y20 - y21))
    (ey23 : y23 = (s0 * y16))
    (ey24 : y24 = (s3 * y19))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (s6 * y22))
    (ey27 : y27 = (y25 + y26))
    (ey28 : y28 = (u8 * y27))
    : y13 = y28 := by
  have h24 : x36 = s0*u2 + s1*u5 := by linear_combination ex36 + ex34 + ex35
  have h25 : x38 = s0*u2 + s1*u5 + s2*u8 := by linear_combination ex38 + h24 + ex37
  have h26 : x51 = s3*u2 + s4*u5 := by linear_combination ex51 + ex49 + ex50
  have h27 : x53 = s3*u2 + s4*u5 + s5*u8 := by linear_combination ex53 + h26 + ex52
  have h28 : x66 = s6*u2 + s7*u5 := by linear_combination ex66 + ex64 + ex65
  have h29 : x68 = s6*u2 + s7*u5 + s8*u8 := by linear_combination ex68 + h28 + ex67
  have h30 : y2 = s3*s7 - s4*s6 := by linear_combination ey2 + ey0 - ey1
  have h31 : y5 = -s0*s7 + s1*s6 := by linear_combination ey5 + ey3 - ey4
  have h32 : y8 = s0*s4 - s1*s3 := by linear_combination ey8 + ey6 - ey7
  have h33 : y9 = s0*s3*s7*u2 - s0*s4*s6*u2 + s1*s3*s7*u5 - s1*s4*s6*u5 + s2*s3*s7*u8 - s2*s4*s6*u8 := by linear_combination ey9 + (y2)*h25 + (s0*u2 + s1*u5 + s2*u8)*h30
  have h34 : y10 = -s0*s3*s7*u2 - s0*s4*s7*u5 - s0*s5*s7*u8 + s1*s3*s6*u2 + s1*s4*s6*u5 + s1*s5*s6*u8 := by linear_combination ey10 + (y5)*h27 + (s3*u2 + s4*u5 + s5*u8)*h31
  have h35 : y11 = -s0*s4*s6*u2 - s0*s4*s7*u5 - s0*s5*s7*u8 + s1*s3*s6*u2 + s1*s3*s7*u5 + s1*s5*s6*u8 + s2*s3*s7*u8 - s2*s4*s6*u8 := by linear_combination ey11 + h33 + h34
  have h36 : y12 = s0*s4*s6*u2 + s0*s4*s7*u5 + s0*s4*s8*u8 - s1*s3*s6*u2 - s1*s3*s7*u5 - s1*s3*s8*u8 := by linear_combination ey12 + (y8)*h29 + (s6*u2 + s7*u5 + s8*u8)*h32
  have h37 : y16 = s4*s8 - s5*s7 := by linear_combination ey16 + ey14 - ey15
  have h38 : y19 = -s1*s8 + s2*s7 := by linear_combination ey19 + ey17 - ey18
  have h39 : y22 = s1*s5 - s2*s4 := by linear_combination ey22 + ey20 - ey21
  have h40 : y23 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey23 + (s0)*h37
  have h41 : y24 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey24 + (s3)*h38
  have h42 : y25 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey25 + h40 + h41
  have h43 : y26 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey26 + (s6)*h39
  have h44 : y27 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey27 + h42 + h43
  have h45 : y13 = s0*s4*s8*u8 - s0*s5*s7*u8 - s1*s3*s8*u8 + s1*s5*s6*u8 + s2*s3*s7*u8 - s2*s4*s6*u8 := by linear_combination ey13 + h35 + h36
  have h46 : y28 = s0*s4*s8*u8 - s0*s5*s7*u8 - s1*s3*s8*u8 + s1*s5*s6*u8 + s2*s3*s7*u8 - s2*s4*s6*u8 := by linear_combination ey28 + (u8)*h44
  have h47 : y13 = y28 := by linear_combination h45 - h46
  exact h47

/-- axis 2 adjugate coordinate 2 -/
def Fact17 (s u n : Nat → ℝ) : Prop := ((((n 2) * (((s 3) * (s 7)) - ((s 4) * (s 6)))) + ((n 5) * (((s 1) * (s 6)) - ((s 0) * (s 7))))) + ((n 8) * (((s 0) * (s 4)) - ((s 1) * (s 3))))) = ((u 8) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 8 20 rfl rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core17 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 14) (g.valR s u 17) (g.valR s u 20) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 10 34 (.bin .mul 0 14) rfl rfl) (Graph.row wf s u 11 35 (.bin .mul 1 17) rfl rfl) (Graph.row wf s u 12 36 (.bin .add 34 35) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 2 20) rfl rfl) (Graph.row wf s u 14 38 (.bin .add 36 37) rfl rfl) (Graph.row wf s u 25 49 (.bin .mul 3 14) rfl rfl) (Graph.row wf s u 26 50 (.bin .mul 4 17) rfl rfl) (Graph.row wf s u 27 51 (.bin .add 49 50) rfl rfl) (Graph.row wf s u 28 52 (.bin .mul 5 20) rfl rfl) (Graph.row wf s u 29 53 (.bin .add 51 52) rfl rfl) (Graph.row wf s u 40 64 (.bin .mul 6 14) rfl rfl) (Graph.row wf s u 41 65 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 42 66 (.bin .add 64 65) rfl rfl) (Graph.row wf s u 43 67 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 44 68 (.bin .add 66 67) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core18 (s0 s1 s2 s9 u9 u10 u11 x69 x70 x71 x72 x73 x74 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 : ℝ)
    (ex69 : x69 = (s0 * u9))
    (ex70 : x70 = (s1 * u10))
    (ex71 : x71 = (x69 + x70))
    (ex72 : x72 = (s2 * u11))
    (ex73 : x73 = (x71 + x72))
    (ex74 : x74 = (s9 + x73))
    (ey0 : y0 = (x74 - s9))
    (ey1 : y1 = (s1 * u11))
    (ey2 : y2 = (s2 * u10))
    (ey3 : y3 = (y1 - y2))
    (ey4 : y4 = (s2 * u9))
    (ey5 : y5 = (s0 * u11))
    (ey6 : y6 = (y4 - y5))
    (ey7 : y7 = (s0 * u10))
    (ey8 : y8 = (s1 * u9))
    (ey9 : y9 = (y7 - y8))
    (ey10 : y10 = (y0 * y0))
    (ey11 : y11 = (y3 * y3))
    (ey12 : y12 = (y6 * y6))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (y9 * y9))
    (ey15 : y15 = (y13 + y14))
    (ey16 : y16 = (y10 + y15))
    (ey17 : y17 = (s0 * s0))
    (ey18 : y18 = (s1 * s1))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (s2 * s2))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (u9 * u9))
    (ey23 : y23 = (u10 * u10))
    (ey24 : y24 = (y22 + y23))
    (ey25 : y25 = (u11 * u11))
    (ey26 : y26 = (y24 + y25))
    (ey27 : y27 = (y21 * y26))
    : y16 = y27 := by
  have h14 : x71 = s0*u9 + s1*u10 := by linear_combination ex71 + ex69 + ex70
  have h15 : x73 = s0*u9 + s1*u10 + s2*u11 := by linear_combination ex73 + h14 + ex72
  have h16 : x74 = s0*u9 + s1*u10 + s2*u11 + s9 := by linear_combination ex74 + h15
  have h17 : y3 = s1*u11 - s2*u10 := by linear_combination ey3 + ey1 - ey2
  have h18 : y6 = -s0*u11 + s2*u9 := by linear_combination ey6 + ey4 - ey5
  have h19 : y9 = s0*u10 - s1*u9 := by linear_combination ey9 + ey7 - ey8
  have h20 : y0 = s0*u9 + s1*u10 + s2*u11 := by linear_combination ey0 + h16
  have h21 : y10 = 2*s0*s1*u10*u9 + 2*s0*s2*u11*u9 + s0^(2:ℕ)*u9^(2:ℕ) + 2*s1*s2*u10*u11 + s1^(2:ℕ)*u10^(2:ℕ) + s2^(2:ℕ)*u11^(2:ℕ) := by linear_combination ey10 + (y0)*h20 + (s0*u9 + s1*u10 + s2*u11)*h20
  have h22 : y11 = -2*s1*s2*u10*u11 + s1^(2:ℕ)*u11^(2:ℕ) + s2^(2:ℕ)*u10^(2:ℕ) := by linear_combination ey11 + (y3)*h17 + (s1*u11 - s2*u10)*h17
  have h23 : y12 = -2*s0*s2*u11*u9 + s0^(2:ℕ)*u11^(2:ℕ) + s2^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey12 + (y6)*h18 + (-s0*u11 + s2*u9)*h18
  have h24 : y13 = -2*s0*s2*u11*u9 + s0^(2:ℕ)*u11^(2:ℕ) - 2*s1*s2*u10*u11 + s1^(2:ℕ)*u11^(2:ℕ) + s2^(2:ℕ)*u10^(2:ℕ) + s2^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey13 + h22 + h23
  have h25 : y14 = -2*s0*s1*u10*u9 + s0^(2:ℕ)*u10^(2:ℕ) + s1^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey14 + (y9)*h19 + (s0*u10 - s1*u9)*h19
  have h26 : y15 = -2*s0*s1*u10*u9 - 2*s0*s2*u11*u9 + s0^(2:ℕ)*u10^(2:ℕ) + s0^(2:ℕ)*u11^(2:ℕ) - 2*s1*s2*u10*u11 + s1^(2:ℕ)*u11^(2:ℕ) + s1^(2:ℕ)*u9^(2:ℕ) + s2^(2:ℕ)*u10^(2:ℕ) + s2^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey15 + h24 + h25
  have h27 : y19 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ey19 + ey17 + ey18
  have h28 : y21 = s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey21 + h27 + ey20
  have h29 : y24 = u10^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey24 + ey22 + ey23
  have h30 : y26 = u10^(2:ℕ) + u11^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey26 + h29 + ey25
  have h31 : y16 = s0^(2:ℕ)*u10^(2:ℕ) + s0^(2:ℕ)*u11^(2:ℕ) + s0^(2:ℕ)*u9^(2:ℕ) + s1^(2:ℕ)*u10^(2:ℕ) + s1^(2:ℕ)*u11^(2:ℕ) + s1^(2:ℕ)*u9^(2:ℕ) + s2^(2:ℕ)*u10^(2:ℕ) + s2^(2:ℕ)*u11^(2:ℕ) + s2^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey16 + h21 + h26
  have h32 : y27 = s0^(2:ℕ)*u10^(2:ℕ) + s0^(2:ℕ)*u11^(2:ℕ) + s0^(2:ℕ)*u9^(2:ℕ) + s1^(2:ℕ)*u10^(2:ℕ) + s1^(2:ℕ)*u11^(2:ℕ) + s1^(2:ℕ)*u9^(2:ℕ) + s2^(2:ℕ)*u10^(2:ℕ) + s2^(2:ℕ)*u11^(2:ℕ) + s2^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey27 + (y26)*h28 + (s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ))*h30
  have h33 : y16 = y27 := by linear_combination h31 - h32
  exact h33

/-- offset projection balance 0 -/
def Fact18 (s u n : Nat → ℝ) : Prop := ((((n 9) - (s 9)) * ((n 9) - (s 9))) + ((((((s 1) * (u 11)) - ((s 2) * (u 10))) * (((s 1) * (u 11)) - ((s 2) * (u 10)))) + ((((s 2) * (u 9)) - ((s 0) * (u 11))) * (((s 2) * (u 9)) - ((s 0) * (u 11))))) + ((((s 0) * (u 10)) - ((s 1) * (u 9))) * (((s 0) * (u 10)) - ((s 1) * (u 9)))))) = (((((s 0) * (s 0)) + ((s 1) * (s 1))) + ((s 2) * (s 2))) * ((((u 9) * (u 9)) + ((u 10) * (u 10))) + ((u 11) * (u 11))))

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 11 23 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 10 22 rfl rfl), ← (Graph.input wf s u 9 21 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core18 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 9) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 45 69 (.bin .mul 0 21) rfl rfl) (Graph.row wf s u 46 70 (.bin .mul 1 22) rfl rfl) (Graph.row wf s u 47 71 (.bin .add 69 70) rfl rfl) (Graph.row wf s u 48 72 (.bin .mul 2 23) rfl rfl) (Graph.row wf s u 49 73 (.bin .add 71 72) rfl rfl) (Graph.row wf s u 50 74 (.bin .add 9 73) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core19 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u9 u10 u11 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (ex69 : x69 = (s0 * u9))
    (ex70 : x70 = (s1 * u10))
    (ex71 : x71 = (x69 + x70))
    (ex72 : x72 = (s2 * u11))
    (ex73 : x73 = (x71 + x72))
    (ex74 : x74 = (s9 + x73))
    (ex75 : x75 = (s3 * u9))
    (ex76 : x76 = (s4 * u10))
    (ex77 : x77 = (x75 + x76))
    (ex78 : x78 = (s5 * u11))
    (ex79 : x79 = (x77 + x78))
    (ex80 : x80 = (s10 + x79))
    (ex81 : x81 = (s6 * u9))
    (ex82 : x82 = (s7 * u10))
    (ex83 : x83 = (x81 + x82))
    (ex84 : x84 = (s8 * u11))
    (ex85 : x85 = (x83 + x84))
    (ex86 : x86 = (s11 + x85))
    (ey0 : y0 = (x74 - s9))
    (ey1 : y1 = (x80 - s10))
    (ey2 : y2 = (x86 - s11))
    (ey3 : y3 = (s4 * s8))
    (ey4 : y4 = (s5 * s7))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s2 * s7))
    (ey7 : y7 = (s1 * s8))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (s1 * s5))
    (ey10 : y10 = (s2 * s4))
    (ey11 : y11 = (y9 - y10))
    (ey12 : y12 = (y0 * y5))
    (ey13 : y13 = (y1 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y2 * y11))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (s0 * y5))
    (ey18 : y18 = (s3 * y8))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (s6 * y11))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (u9 * y21))
    : y16 = y22 := by
  have h30 : x71 = s0*u9 + s1*u10 := by linear_combination ex71 + ex69 + ex70
  have h31 : x73 = s0*u9 + s1*u10 + s2*u11 := by linear_combination ex73 + h30 + ex72
  have h32 : x74 = s0*u9 + s1*u10 + s2*u11 + s9 := by linear_combination ex74 + h31
  have h33 : x77 = s3*u9 + s4*u10 := by linear_combination ex77 + ex75 + ex76
  have h34 : x79 = s3*u9 + s4*u10 + s5*u11 := by linear_combination ex79 + h33 + ex78
  have h35 : x80 = s10 + s3*u9 + s4*u10 + s5*u11 := by linear_combination ex80 + h34
  have h36 : x83 = s6*u9 + s7*u10 := by linear_combination ex83 + ex81 + ex82
  have h37 : x85 = s6*u9 + s7*u10 + s8*u11 := by linear_combination ex85 + h36 + ex84
  have h38 : x86 = s11 + s6*u9 + s7*u10 + s8*u11 := by linear_combination ex86 + h37
  have h39 : y5 = s4*s8 - s5*s7 := by linear_combination ey5 + ey3 - ey4
  have h40 : y8 = -s1*s8 + s2*s7 := by linear_combination ey8 + ey6 - ey7
  have h41 : y11 = s1*s5 - s2*s4 := by linear_combination ey11 + ey9 - ey10
  have h42 : y0 = s0*u9 + s1*u10 + s2*u11 := by linear_combination ey0 + h32
  have h43 : y12 = s0*s4*s8*u9 - s0*s5*s7*u9 + s1*s4*s8*u10 - s1*s5*s7*u10 + s2*s4*s8*u11 - s2*s5*s7*u11 := by linear_combination ey12 + (y5)*h42 + (s0*u9 + s1*u10 + s2*u11)*h39
  have h44 : y1 = s3*u9 + s4*u10 + s5*u11 := by linear_combination ey1 + h35
  have h45 : y13 = -s1*s3*s8*u9 - s1*s4*s8*u10 - s1*s5*s8*u11 + s2*s3*s7*u9 + s2*s4*s7*u10 + s2*s5*s7*u11 := by linear_combination ey13 + (y8)*h44 + (s3*u9 + s4*u10 + s5*u11)*h40
  have h46 : y14 = s0*s4*s8*u9 - s0*s5*s7*u9 - s1*s3*s8*u9 - s1*s5*s7*u10 - s1*s5*s8*u11 + s2*s3*s7*u9 + s2*s4*s7*u10 + s2*s4*s8*u11 := by linear_combination ey14 + h43 + h45
  have h47 : y2 = s6*u9 + s7*u10 + s8*u11 := by linear_combination ey2 + h38
  have h48 : y15 = s1*s5*s6*u9 + s1*s5*s7*u10 + s1*s5*s8*u11 - s2*s4*s6*u9 - s2*s4*s7*u10 - s2*s4*s8*u11 := by linear_combination ey15 + (y11)*h47 + (s6*u9 + s7*u10 + s8*u11)*h41
  have h49 : y17 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey17 + (s0)*h39
  have h50 : y18 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey18 + (s3)*h40
  have h51 : y19 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey19 + h49 + h50
  have h52 : y20 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey20 + (s6)*h41
  have h53 : y21 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey21 + h51 + h52
  have h54 : y16 = s0*s4*s8*u9 - s0*s5*s7*u9 - s1*s3*s8*u9 + s1*s5*s6*u9 + s2*s3*s7*u9 - s2*s4*s6*u9 := by linear_combination ey16 + h46 + h48
  have h55 : y22 = s0*s4*s8*u9 - s0*s5*s7*u9 - s1*s3*s8*u9 + s1*s5*s6*u9 + s2*s3*s7*u9 - s2*s4*s6*u9 := by linear_combination ey22 + (u9)*h53
  have h56 : y16 = y22 := by linear_combination h54 - h55
  exact h56

/-- offset adjugate coordinate 0 -/
def Fact19 (s u n : Nat → ℝ) : Prop := (((((n 9) - (s 9)) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + (((n 10) - (s 10)) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + (((n 11) - (s 11)) * (((s 1) * (s 5)) - ((s 2) * (s 4))))) = ((u 9) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  rw [← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.input wf s u 9 21 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 6 rfl)]
  exact core19 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 45 69 (.bin .mul 0 21) rfl rfl) (Graph.row wf s u 46 70 (.bin .mul 1 22) rfl rfl) (Graph.row wf s u 47 71 (.bin .add 69 70) rfl rfl) (Graph.row wf s u 48 72 (.bin .mul 2 23) rfl rfl) (Graph.row wf s u 49 73 (.bin .add 71 72) rfl rfl) (Graph.row wf s u 50 74 (.bin .add 9 73) rfl rfl) (Graph.row wf s u 51 75 (.bin .mul 3 21) rfl rfl) (Graph.row wf s u 52 76 (.bin .mul 4 22) rfl rfl) (Graph.row wf s u 53 77 (.bin .add 75 76) rfl rfl) (Graph.row wf s u 54 78 (.bin .mul 5 23) rfl rfl) (Graph.row wf s u 55 79 (.bin .add 77 78) rfl rfl) (Graph.row wf s u 56 80 (.bin .add 10 79) rfl rfl) (Graph.row wf s u 57 81 (.bin .mul 6 21) rfl rfl) (Graph.row wf s u 58 82 (.bin .mul 7 22) rfl rfl) (Graph.row wf s u 59 83 (.bin .add 81 82) rfl rfl) (Graph.row wf s u 60 84 (.bin .mul 8 23) rfl rfl) (Graph.row wf s u 61 85 (.bin .add 83 84) rfl rfl) (Graph.row wf s u 62 86 (.bin .add 11 85) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core20 (s3 s4 s5 s10 u9 u10 u11 x75 x76 x77 x78 x79 x80 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 : ℝ)
    (ex75 : x75 = (s3 * u9))
    (ex76 : x76 = (s4 * u10))
    (ex77 : x77 = (x75 + x76))
    (ex78 : x78 = (s5 * u11))
    (ex79 : x79 = (x77 + x78))
    (ex80 : x80 = (s10 + x79))
    (ey0 : y0 = (x80 - s10))
    (ey1 : y1 = (s4 * u11))
    (ey2 : y2 = (s5 * u10))
    (ey3 : y3 = (y1 - y2))
    (ey4 : y4 = (s5 * u9))
    (ey5 : y5 = (s3 * u11))
    (ey6 : y6 = (y4 - y5))
    (ey7 : y7 = (s3 * u10))
    (ey8 : y8 = (s4 * u9))
    (ey9 : y9 = (y7 - y8))
    (ey10 : y10 = (y0 * y0))
    (ey11 : y11 = (y3 * y3))
    (ey12 : y12 = (y6 * y6))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (y9 * y9))
    (ey15 : y15 = (y13 + y14))
    (ey16 : y16 = (y10 + y15))
    (ey17 : y17 = (s3 * s3))
    (ey18 : y18 = (s4 * s4))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (s5 * s5))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (u9 * u9))
    (ey23 : y23 = (u10 * u10))
    (ey24 : y24 = (y22 + y23))
    (ey25 : y25 = (u11 * u11))
    (ey26 : y26 = (y24 + y25))
    (ey27 : y27 = (y21 * y26))
    : y16 = y27 := by
  have h14 : x77 = s3*u9 + s4*u10 := by linear_combination ex77 + ex75 + ex76
  have h15 : x79 = s3*u9 + s4*u10 + s5*u11 := by linear_combination ex79 + h14 + ex78
  have h16 : x80 = s10 + s3*u9 + s4*u10 + s5*u11 := by linear_combination ex80 + h15
  have h17 : y3 = s4*u11 - s5*u10 := by linear_combination ey3 + ey1 - ey2
  have h18 : y6 = -s3*u11 + s5*u9 := by linear_combination ey6 + ey4 - ey5
  have h19 : y9 = s3*u10 - s4*u9 := by linear_combination ey9 + ey7 - ey8
  have h20 : y0 = s3*u9 + s4*u10 + s5*u11 := by linear_combination ey0 + h16
  have h21 : y10 = 2*s3*s4*u10*u9 + 2*s3*s5*u11*u9 + s3^(2:ℕ)*u9^(2:ℕ) + 2*s4*s5*u10*u11 + s4^(2:ℕ)*u10^(2:ℕ) + s5^(2:ℕ)*u11^(2:ℕ) := by linear_combination ey10 + (y0)*h20 + (s3*u9 + s4*u10 + s5*u11)*h20
  have h22 : y11 = -2*s4*s5*u10*u11 + s4^(2:ℕ)*u11^(2:ℕ) + s5^(2:ℕ)*u10^(2:ℕ) := by linear_combination ey11 + (y3)*h17 + (s4*u11 - s5*u10)*h17
  have h23 : y12 = -2*s3*s5*u11*u9 + s3^(2:ℕ)*u11^(2:ℕ) + s5^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey12 + (y6)*h18 + (-s3*u11 + s5*u9)*h18
  have h24 : y13 = -2*s3*s5*u11*u9 + s3^(2:ℕ)*u11^(2:ℕ) - 2*s4*s5*u10*u11 + s4^(2:ℕ)*u11^(2:ℕ) + s5^(2:ℕ)*u10^(2:ℕ) + s5^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey13 + h22 + h23
  have h25 : y14 = -2*s3*s4*u10*u9 + s3^(2:ℕ)*u10^(2:ℕ) + s4^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey14 + (y9)*h19 + (s3*u10 - s4*u9)*h19
  have h26 : y15 = -2*s3*s4*u10*u9 - 2*s3*s5*u11*u9 + s3^(2:ℕ)*u10^(2:ℕ) + s3^(2:ℕ)*u11^(2:ℕ) - 2*s4*s5*u10*u11 + s4^(2:ℕ)*u11^(2:ℕ) + s4^(2:ℕ)*u9^(2:ℕ) + s5^(2:ℕ)*u10^(2:ℕ) + s5^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey15 + h24 + h25
  have h27 : y19 = s3^(2:ℕ) + s4^(2:ℕ) := by linear_combination ey19 + ey17 + ey18
  have h28 : y21 = s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey21 + h27 + ey20
  have h29 : y24 = u10^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey24 + ey22 + ey23
  have h30 : y26 = u10^(2:ℕ) + u11^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey26 + h29 + ey25
  have h31 : y16 = s3^(2:ℕ)*u10^(2:ℕ) + s3^(2:ℕ)*u11^(2:ℕ) + s3^(2:ℕ)*u9^(2:ℕ) + s4^(2:ℕ)*u10^(2:ℕ) + s4^(2:ℕ)*u11^(2:ℕ) + s4^(2:ℕ)*u9^(2:ℕ) + s5^(2:ℕ)*u10^(2:ℕ) + s5^(2:ℕ)*u11^(2:ℕ) + s5^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey16 + h21 + h26
  have h32 : y27 = s3^(2:ℕ)*u10^(2:ℕ) + s3^(2:ℕ)*u11^(2:ℕ) + s3^(2:ℕ)*u9^(2:ℕ) + s4^(2:ℕ)*u10^(2:ℕ) + s4^(2:ℕ)*u11^(2:ℕ) + s4^(2:ℕ)*u9^(2:ℕ) + s5^(2:ℕ)*u10^(2:ℕ) + s5^(2:ℕ)*u11^(2:ℕ) + s5^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey27 + (y26)*h28 + (s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ))*h30
  have h33 : y16 = y27 := by linear_combination h31 - h32
  exact h33

/-- offset projection balance 1 -/
def Fact20 (s u n : Nat → ℝ) : Prop := ((((n 10) - (s 10)) * ((n 10) - (s 10))) + ((((((s 4) * (u 11)) - ((s 5) * (u 10))) * (((s 4) * (u 11)) - ((s 5) * (u 10)))) + ((((s 5) * (u 9)) - ((s 3) * (u 11))) * (((s 5) * (u 9)) - ((s 3) * (u 11))))) + ((((s 3) * (u 10)) - ((s 4) * (u 9))) * (((s 3) * (u 10)) - ((s 4) * (u 9)))))) = (((((s 3) * (s 3)) + ((s 4) * (s 4))) + ((s 5) * (s 5))) * ((((u 9) * (u 9)) + ((u 10) * (u 10))) + ((u 11) * (u 11))))

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  rw [← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 11 23 rfl rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 10 22 rfl rfl), ← (Graph.input wf s u 9 21 rfl rfl), ← (Graph.state wf s u 3 rfl)]
  exact core20 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 10) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 51 75 (.bin .mul 3 21) rfl rfl) (Graph.row wf s u 52 76 (.bin .mul 4 22) rfl rfl) (Graph.row wf s u 53 77 (.bin .add 75 76) rfl rfl) (Graph.row wf s u 54 78 (.bin .mul 5 23) rfl rfl) (Graph.row wf s u 55 79 (.bin .add 77 78) rfl rfl) (Graph.row wf s u 56 80 (.bin .add 10 79) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core21 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u9 u10 u11 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : ℝ)
    (ex69 : x69 = (s0 * u9))
    (ex70 : x70 = (s1 * u10))
    (ex71 : x71 = (x69 + x70))
    (ex72 : x72 = (s2 * u11))
    (ex73 : x73 = (x71 + x72))
    (ex74 : x74 = (s9 + x73))
    (ex75 : x75 = (s3 * u9))
    (ex76 : x76 = (s4 * u10))
    (ex77 : x77 = (x75 + x76))
    (ex78 : x78 = (s5 * u11))
    (ex79 : x79 = (x77 + x78))
    (ex80 : x80 = (s10 + x79))
    (ex81 : x81 = (s6 * u9))
    (ex82 : x82 = (s7 * u10))
    (ex83 : x83 = (x81 + x82))
    (ex84 : x84 = (s8 * u11))
    (ex85 : x85 = (x83 + x84))
    (ex86 : x86 = (s11 + x85))
    (ey0 : y0 = (x74 - s9))
    (ey1 : y1 = (x80 - s10))
    (ey2 : y2 = (x86 - s11))
    (ey3 : y3 = (s5 * s6))
    (ey4 : y4 = (s3 * s8))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s0 * s8))
    (ey7 : y7 = (s2 * s6))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (s2 * s3))
    (ey10 : y10 = (s0 * s5))
    (ey11 : y11 = (y9 - y10))
    (ey12 : y12 = (y0 * y5))
    (ey13 : y13 = (y1 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y2 * y11))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (s4 * s8))
    (ey18 : y18 = (s5 * s7))
    (ey19 : y19 = (y17 - y18))
    (ey20 : y20 = (s2 * s7))
    (ey21 : y21 = (s1 * s8))
    (ey22 : y22 = (y20 - y21))
    (ey23 : y23 = (s1 * s5))
    (ey24 : y24 = (s2 * s4))
    (ey25 : y25 = (y23 - y24))
    (ey26 : y26 = (s0 * y19))
    (ey27 : y27 = (s3 * y22))
    (ey28 : y28 = (y26 + y27))
    (ey29 : y29 = (s6 * y25))
    (ey30 : y30 = (y28 + y29))
    (ey31 : y31 = (u10 * y30))
    : y16 = y31 := by
  have h30 : x71 = s0*u9 + s1*u10 := by linear_combination ex71 + ex69 + ex70
  have h31 : x73 = s0*u9 + s1*u10 + s2*u11 := by linear_combination ex73 + h30 + ex72
  have h32 : x74 = s0*u9 + s1*u10 + s2*u11 + s9 := by linear_combination ex74 + h31
  have h33 : x77 = s3*u9 + s4*u10 := by linear_combination ex77 + ex75 + ex76
  have h34 : x79 = s3*u9 + s4*u10 + s5*u11 := by linear_combination ex79 + h33 + ex78
  have h35 : x80 = s10 + s3*u9 + s4*u10 + s5*u11 := by linear_combination ex80 + h34
  have h36 : x83 = s6*u9 + s7*u10 := by linear_combination ex83 + ex81 + ex82
  have h37 : x85 = s6*u9 + s7*u10 + s8*u11 := by linear_combination ex85 + h36 + ex84
  have h38 : x86 = s11 + s6*u9 + s7*u10 + s8*u11 := by linear_combination ex86 + h37
  have h39 : y5 = -s3*s8 + s5*s6 := by linear_combination ey5 + ey3 - ey4
  have h40 : y8 = s0*s8 - s2*s6 := by linear_combination ey8 + ey6 - ey7
  have h41 : y11 = -s0*s5 + s2*s3 := by linear_combination ey11 + ey9 - ey10
  have h42 : y0 = s0*u9 + s1*u10 + s2*u11 := by linear_combination ey0 + h32
  have h43 : y12 = -s0*s3*s8*u9 + s0*s5*s6*u9 - s1*s3*s8*u10 + s1*s5*s6*u10 - s2*s3*s8*u11 + s2*s5*s6*u11 := by linear_combination ey12 + (y5)*h42 + (s0*u9 + s1*u10 + s2*u11)*h39
  have h44 : y1 = s3*u9 + s4*u10 + s5*u11 := by linear_combination ey1 + h35
  have h45 : y13 = s0*s3*s8*u9 + s0*s4*s8*u10 + s0*s5*s8*u11 - s2*s3*s6*u9 - s2*s4*s6*u10 - s2*s5*s6*u11 := by linear_combination ey13 + (y8)*h44 + (s3*u9 + s4*u10 + s5*u11)*h40
  have h46 : y14 = s0*s4*s8*u10 + s0*s5*s6*u9 + s0*s5*s8*u11 - s1*s3*s8*u10 + s1*s5*s6*u10 - s2*s3*s6*u9 - s2*s3*s8*u11 - s2*s4*s6*u10 := by linear_combination ey14 + h43 + h45
  have h47 : y2 = s6*u9 + s7*u10 + s8*u11 := by linear_combination ey2 + h38
  have h48 : y15 = -s0*s5*s6*u9 - s0*s5*s7*u10 - s0*s5*s8*u11 + s2*s3*s6*u9 + s2*s3*s7*u10 + s2*s3*s8*u11 := by linear_combination ey15 + (y11)*h47 + (s6*u9 + s7*u10 + s8*u11)*h41
  have h49 : y19 = s4*s8 - s5*s7 := by linear_combination ey19 + ey17 - ey18
  have h50 : y22 = -s1*s8 + s2*s7 := by linear_combination ey22 + ey20 - ey21
  have h51 : y25 = s1*s5 - s2*s4 := by linear_combination ey25 + ey23 - ey24
  have h52 : y26 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey26 + (s0)*h49
  have h53 : y27 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey27 + (s3)*h50
  have h54 : y28 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey28 + h52 + h53
  have h55 : y29 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey29 + (s6)*h51
  have h56 : y30 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey30 + h54 + h55
  have h57 : y16 = s0*s4*s8*u10 - s0*s5*s7*u10 - s1*s3*s8*u10 + s1*s5*s6*u10 + s2*s3*s7*u10 - s2*s4*s6*u10 := by linear_combination ey16 + h46 + h48
  have h58 : y31 = s0*s4*s8*u10 - s0*s5*s7*u10 - s1*s3*s8*u10 + s1*s5*s6*u10 + s2*s3*s7*u10 - s2*s4*s6*u10 := by linear_combination ey31 + (u10)*h56
  have h59 : y16 = y31 := by linear_combination h57 - h58
  exact h59

/-- offset adjugate coordinate 1 -/
def Fact21 (s u n : Nat → ℝ) : Prop := (((((n 9) - (s 9)) * (((s 5) * (s 6)) - ((s 3) * (s 8)))) + (((n 10) - (s 10)) * (((s 0) * (s 8)) - ((s 2) * (s 6))))) + (((n 11) - (s 11)) * (((s 2) * (s 3)) - ((s 0) * (s 5))))) = ((u 10) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  rw [← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.input wf s u 10 22 rfl rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core21 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 45 69 (.bin .mul 0 21) rfl rfl) (Graph.row wf s u 46 70 (.bin .mul 1 22) rfl rfl) (Graph.row wf s u 47 71 (.bin .add 69 70) rfl rfl) (Graph.row wf s u 48 72 (.bin .mul 2 23) rfl rfl) (Graph.row wf s u 49 73 (.bin .add 71 72) rfl rfl) (Graph.row wf s u 50 74 (.bin .add 9 73) rfl rfl) (Graph.row wf s u 51 75 (.bin .mul 3 21) rfl rfl) (Graph.row wf s u 52 76 (.bin .mul 4 22) rfl rfl) (Graph.row wf s u 53 77 (.bin .add 75 76) rfl rfl) (Graph.row wf s u 54 78 (.bin .mul 5 23) rfl rfl) (Graph.row wf s u 55 79 (.bin .add 77 78) rfl rfl) (Graph.row wf s u 56 80 (.bin .add 10 79) rfl rfl) (Graph.row wf s u 57 81 (.bin .mul 6 21) rfl rfl) (Graph.row wf s u 58 82 (.bin .mul 7 22) rfl rfl) (Graph.row wf s u 59 83 (.bin .add 81 82) rfl rfl) (Graph.row wf s u 60 84 (.bin .mul 8 23) rfl rfl) (Graph.row wf s u 61 85 (.bin .add 83 84) rfl rfl) (Graph.row wf s u 62 86 (.bin .add 11 85) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core22 (s6 s7 s8 s11 u9 u10 u11 x81 x82 x83 x84 x85 x86 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 : ℝ)
    (ex81 : x81 = (s6 * u9))
    (ex82 : x82 = (s7 * u10))
    (ex83 : x83 = (x81 + x82))
    (ex84 : x84 = (s8 * u11))
    (ex85 : x85 = (x83 + x84))
    (ex86 : x86 = (s11 + x85))
    (ey0 : y0 = (x86 - s11))
    (ey1 : y1 = (s7 * u11))
    (ey2 : y2 = (s8 * u10))
    (ey3 : y3 = (y1 - y2))
    (ey4 : y4 = (s8 * u9))
    (ey5 : y5 = (s6 * u11))
    (ey6 : y6 = (y4 - y5))
    (ey7 : y7 = (s6 * u10))
    (ey8 : y8 = (s7 * u9))
    (ey9 : y9 = (y7 - y8))
    (ey10 : y10 = (y0 * y0))
    (ey11 : y11 = (y3 * y3))
    (ey12 : y12 = (y6 * y6))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (y9 * y9))
    (ey15 : y15 = (y13 + y14))
    (ey16 : y16 = (y10 + y15))
    (ey17 : y17 = (s6 * s6))
    (ey18 : y18 = (s7 * s7))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (s8 * s8))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (u9 * u9))
    (ey23 : y23 = (u10 * u10))
    (ey24 : y24 = (y22 + y23))
    (ey25 : y25 = (u11 * u11))
    (ey26 : y26 = (y24 + y25))
    (ey27 : y27 = (y21 * y26))
    : y16 = y27 := by
  have h14 : x83 = s6*u9 + s7*u10 := by linear_combination ex83 + ex81 + ex82
  have h15 : x85 = s6*u9 + s7*u10 + s8*u11 := by linear_combination ex85 + h14 + ex84
  have h16 : x86 = s11 + s6*u9 + s7*u10 + s8*u11 := by linear_combination ex86 + h15
  have h17 : y3 = s7*u11 - s8*u10 := by linear_combination ey3 + ey1 - ey2
  have h18 : y6 = -s6*u11 + s8*u9 := by linear_combination ey6 + ey4 - ey5
  have h19 : y9 = s6*u10 - s7*u9 := by linear_combination ey9 + ey7 - ey8
  have h20 : y0 = s6*u9 + s7*u10 + s8*u11 := by linear_combination ey0 + h16
  have h21 : y10 = 2*s6*s7*u10*u9 + 2*s6*s8*u11*u9 + s6^(2:ℕ)*u9^(2:ℕ) + 2*s7*s8*u10*u11 + s7^(2:ℕ)*u10^(2:ℕ) + s8^(2:ℕ)*u11^(2:ℕ) := by linear_combination ey10 + (y0)*h20 + (s6*u9 + s7*u10 + s8*u11)*h20
  have h22 : y11 = -2*s7*s8*u10*u11 + s7^(2:ℕ)*u11^(2:ℕ) + s8^(2:ℕ)*u10^(2:ℕ) := by linear_combination ey11 + (y3)*h17 + (s7*u11 - s8*u10)*h17
  have h23 : y12 = -2*s6*s8*u11*u9 + s6^(2:ℕ)*u11^(2:ℕ) + s8^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey12 + (y6)*h18 + (-s6*u11 + s8*u9)*h18
  have h24 : y13 = -2*s6*s8*u11*u9 + s6^(2:ℕ)*u11^(2:ℕ) - 2*s7*s8*u10*u11 + s7^(2:ℕ)*u11^(2:ℕ) + s8^(2:ℕ)*u10^(2:ℕ) + s8^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey13 + h22 + h23
  have h25 : y14 = -2*s6*s7*u10*u9 + s6^(2:ℕ)*u10^(2:ℕ) + s7^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey14 + (y9)*h19 + (s6*u10 - s7*u9)*h19
  have h26 : y15 = -2*s6*s7*u10*u9 - 2*s6*s8*u11*u9 + s6^(2:ℕ)*u10^(2:ℕ) + s6^(2:ℕ)*u11^(2:ℕ) - 2*s7*s8*u10*u11 + s7^(2:ℕ)*u11^(2:ℕ) + s7^(2:ℕ)*u9^(2:ℕ) + s8^(2:ℕ)*u10^(2:ℕ) + s8^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey15 + h24 + h25
  have h27 : y19 = s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey19 + ey17 + ey18
  have h28 : y21 = s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) := by linear_combination ey21 + h27 + ey20
  have h29 : y24 = u10^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey24 + ey22 + ey23
  have h30 : y26 = u10^(2:ℕ) + u11^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey26 + h29 + ey25
  have h31 : y16 = s6^(2:ℕ)*u10^(2:ℕ) + s6^(2:ℕ)*u11^(2:ℕ) + s6^(2:ℕ)*u9^(2:ℕ) + s7^(2:ℕ)*u10^(2:ℕ) + s7^(2:ℕ)*u11^(2:ℕ) + s7^(2:ℕ)*u9^(2:ℕ) + s8^(2:ℕ)*u10^(2:ℕ) + s8^(2:ℕ)*u11^(2:ℕ) + s8^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey16 + h21 + h26
  have h32 : y27 = s6^(2:ℕ)*u10^(2:ℕ) + s6^(2:ℕ)*u11^(2:ℕ) + s6^(2:ℕ)*u9^(2:ℕ) + s7^(2:ℕ)*u10^(2:ℕ) + s7^(2:ℕ)*u11^(2:ℕ) + s7^(2:ℕ)*u9^(2:ℕ) + s8^(2:ℕ)*u10^(2:ℕ) + s8^(2:ℕ)*u11^(2:ℕ) + s8^(2:ℕ)*u9^(2:ℕ) := by linear_combination ey27 + (y26)*h28 + (s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ))*h30
  have h33 : y16 = y27 := by linear_combination h31 - h32
  exact h33

/-- offset projection balance 2 -/
def Fact22 (s u n : Nat → ℝ) : Prop := ((((n 11) - (s 11)) * ((n 11) - (s 11))) + ((((((s 7) * (u 11)) - ((s 8) * (u 10))) * (((s 7) * (u 11)) - ((s 8) * (u 10)))) + ((((s 8) * (u 9)) - ((s 6) * (u 11))) * (((s 8) * (u 9)) - ((s 6) * (u 11))))) + ((((s 6) * (u 10)) - ((s 7) * (u 9))) * (((s 6) * (u 10)) - ((s 7) * (u 9)))))) = (((((s 6) * (s 6)) + ((s 7) * (s 7))) + ((s 8) * (s 8))) * ((((u 9) * (u 9)) + ((u 10) * (u 10))) + ((u 11) * (u 11))))

theorem fact22 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact22 s u (g.stepR u s) := by
  unfold Fact22
  rw [← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.input wf s u 11 23 rfl rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.input wf s u 10 22 rfl rfl), ← (Graph.input wf s u 9 21 rfl rfl), ← (Graph.state wf s u 6 rfl)]
  exact core22 (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 11) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 57 81 (.bin .mul 6 21) rfl rfl) (Graph.row wf s u 58 82 (.bin .mul 7 22) rfl rfl) (Graph.row wf s u 59 83 (.bin .add 81 82) rfl rfl) (Graph.row wf s u 60 84 (.bin .mul 8 23) rfl rfl) (Graph.row wf s u 61 85 (.bin .add 83 84) rfl rfl) (Graph.row wf s u 62 86 (.bin .add 11 85) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core23 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u9 u10 u11 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : ℝ)
    (ex69 : x69 = (s0 * u9))
    (ex70 : x70 = (s1 * u10))
    (ex71 : x71 = (x69 + x70))
    (ex72 : x72 = (s2 * u11))
    (ex73 : x73 = (x71 + x72))
    (ex74 : x74 = (s9 + x73))
    (ex75 : x75 = (s3 * u9))
    (ex76 : x76 = (s4 * u10))
    (ex77 : x77 = (x75 + x76))
    (ex78 : x78 = (s5 * u11))
    (ex79 : x79 = (x77 + x78))
    (ex80 : x80 = (s10 + x79))
    (ex81 : x81 = (s6 * u9))
    (ex82 : x82 = (s7 * u10))
    (ex83 : x83 = (x81 + x82))
    (ex84 : x84 = (s8 * u11))
    (ex85 : x85 = (x83 + x84))
    (ex86 : x86 = (s11 + x85))
    (ey0 : y0 = (x74 - s9))
    (ey1 : y1 = (x80 - s10))
    (ey2 : y2 = (x86 - s11))
    (ey3 : y3 = (s3 * s7))
    (ey4 : y4 = (s4 * s6))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (s1 * s6))
    (ey7 : y7 = (s0 * s7))
    (ey8 : y8 = (y6 - y7))
    (ey9 : y9 = (s0 * s4))
    (ey10 : y10 = (s1 * s3))
    (ey11 : y11 = (y9 - y10))
    (ey12 : y12 = (y0 * y5))
    (ey13 : y13 = (y1 * y8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y2 * y11))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (s4 * s8))
    (ey18 : y18 = (s5 * s7))
    (ey19 : y19 = (y17 - y18))
    (ey20 : y20 = (s2 * s7))
    (ey21 : y21 = (s1 * s8))
    (ey22 : y22 = (y20 - y21))
    (ey23 : y23 = (s1 * s5))
    (ey24 : y24 = (s2 * s4))
    (ey25 : y25 = (y23 - y24))
    (ey26 : y26 = (s0 * y19))
    (ey27 : y27 = (s3 * y22))
    (ey28 : y28 = (y26 + y27))
    (ey29 : y29 = (s6 * y25))
    (ey30 : y30 = (y28 + y29))
    (ey31 : y31 = (u11 * y30))
    : y16 = y31 := by
  have h30 : x71 = s0*u9 + s1*u10 := by linear_combination ex71 + ex69 + ex70
  have h31 : x73 = s0*u9 + s1*u10 + s2*u11 := by linear_combination ex73 + h30 + ex72
  have h32 : x74 = s0*u9 + s1*u10 + s2*u11 + s9 := by linear_combination ex74 + h31
  have h33 : x77 = s3*u9 + s4*u10 := by linear_combination ex77 + ex75 + ex76
  have h34 : x79 = s3*u9 + s4*u10 + s5*u11 := by linear_combination ex79 + h33 + ex78
  have h35 : x80 = s10 + s3*u9 + s4*u10 + s5*u11 := by linear_combination ex80 + h34
  have h36 : x83 = s6*u9 + s7*u10 := by linear_combination ex83 + ex81 + ex82
  have h37 : x85 = s6*u9 + s7*u10 + s8*u11 := by linear_combination ex85 + h36 + ex84
  have h38 : x86 = s11 + s6*u9 + s7*u10 + s8*u11 := by linear_combination ex86 + h37
  have h39 : y5 = s3*s7 - s4*s6 := by linear_combination ey5 + ey3 - ey4
  have h40 : y8 = -s0*s7 + s1*s6 := by linear_combination ey8 + ey6 - ey7
  have h41 : y11 = s0*s4 - s1*s3 := by linear_combination ey11 + ey9 - ey10
  have h42 : y0 = s0*u9 + s1*u10 + s2*u11 := by linear_combination ey0 + h32
  have h43 : y12 = s0*s3*s7*u9 - s0*s4*s6*u9 + s1*s3*s7*u10 - s1*s4*s6*u10 + s2*s3*s7*u11 - s2*s4*s6*u11 := by linear_combination ey12 + (y5)*h42 + (s0*u9 + s1*u10 + s2*u11)*h39
  have h44 : y1 = s3*u9 + s4*u10 + s5*u11 := by linear_combination ey1 + h35
  have h45 : y13 = -s0*s3*s7*u9 - s0*s4*s7*u10 - s0*s5*s7*u11 + s1*s3*s6*u9 + s1*s4*s6*u10 + s1*s5*s6*u11 := by linear_combination ey13 + (y8)*h44 + (s3*u9 + s4*u10 + s5*u11)*h40
  have h46 : y14 = -s0*s4*s6*u9 - s0*s4*s7*u10 - s0*s5*s7*u11 + s1*s3*s6*u9 + s1*s3*s7*u10 + s1*s5*s6*u11 + s2*s3*s7*u11 - s2*s4*s6*u11 := by linear_combination ey14 + h43 + h45
  have h47 : y2 = s6*u9 + s7*u10 + s8*u11 := by linear_combination ey2 + h38
  have h48 : y15 = s0*s4*s6*u9 + s0*s4*s7*u10 + s0*s4*s8*u11 - s1*s3*s6*u9 - s1*s3*s7*u10 - s1*s3*s8*u11 := by linear_combination ey15 + (y11)*h47 + (s6*u9 + s7*u10 + s8*u11)*h41
  have h49 : y19 = s4*s8 - s5*s7 := by linear_combination ey19 + ey17 - ey18
  have h50 : y22 = -s1*s8 + s2*s7 := by linear_combination ey22 + ey20 - ey21
  have h51 : y25 = s1*s5 - s2*s4 := by linear_combination ey25 + ey23 - ey24
  have h52 : y26 = s0*s4*s8 - s0*s5*s7 := by linear_combination ey26 + (s0)*h49
  have h53 : y27 = -s1*s3*s8 + s2*s3*s7 := by linear_combination ey27 + (s3)*h50
  have h54 : y28 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s2*s3*s7 := by linear_combination ey28 + h52 + h53
  have h55 : y29 = s1*s5*s6 - s2*s4*s6 := by linear_combination ey29 + (s6)*h51
  have h56 : y30 = s0*s4*s8 - s0*s5*s7 - s1*s3*s8 + s1*s5*s6 + s2*s3*s7 - s2*s4*s6 := by linear_combination ey30 + h54 + h55
  have h57 : y16 = s0*s4*s8*u11 - s0*s5*s7*u11 - s1*s3*s8*u11 + s1*s5*s6*u11 + s2*s3*s7*u11 - s2*s4*s6*u11 := by linear_combination ey16 + h46 + h48
  have h58 : y31 = s0*s4*s8*u11 - s0*s5*s7*u11 - s1*s3*s8*u11 + s1*s5*s6*u11 + s2*s3*s7*u11 - s2*s4*s6*u11 := by linear_combination ey31 + (u11)*h56
  have h59 : y16 = y31 := by linear_combination h57 - h58
  exact h59

/-- offset adjugate coordinate 2 -/
def Fact23 (s u n : Nat → ℝ) : Prop := (((((n 9) - (s 9)) * (((s 3) * (s 7)) - ((s 4) * (s 6)))) + (((n 10) - (s 10)) * (((s 1) * (s 6)) - ((s 0) * (s 7))))) + (((n 11) - (s 11)) * (((s 0) * (s 4)) - ((s 1) * (s 3))))) = ((u 11) * ((((s 0) * (((s 4) * (s 8)) - ((s 5) * (s 7)))) + ((s 3) * (((s 2) * (s 7)) - ((s 1) * (s 8))))) + ((s 6) * (((s 1) * (s 5)) - ((s 2) * (s 4))))))

theorem fact23 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact23 s u (g.stepR u s) := by
  unfold Fact23
  rw [← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.input wf s u 11 23 rfl rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core23 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 45 69 (.bin .mul 0 21) rfl rfl) (Graph.row wf s u 46 70 (.bin .mul 1 22) rfl rfl) (Graph.row wf s u 47 71 (.bin .add 69 70) rfl rfl) (Graph.row wf s u 48 72 (.bin .mul 2 23) rfl rfl) (Graph.row wf s u 49 73 (.bin .add 71 72) rfl rfl) (Graph.row wf s u 50 74 (.bin .add 9 73) rfl rfl) (Graph.row wf s u 51 75 (.bin .mul 3 21) rfl rfl) (Graph.row wf s u 52 76 (.bin .mul 4 22) rfl rfl) (Graph.row wf s u 53 77 (.bin .add 75 76) rfl rfl) (Graph.row wf s u 54 78 (.bin .mul 5 23) rfl rfl) (Graph.row wf s u 55 79 (.bin .add 77 78) rfl rfl) (Graph.row wf s u 56 80 (.bin .add 10 79) rfl rfl) (Graph.row wf s u 57 81 (.bin .mul 6 21) rfl rfl) (Graph.row wf s u 58 82 (.bin .mul 7 22) rfl rfl) (Graph.row wf s u 59 83 (.bin .add 81 82) rfl rfl) (Graph.row wf s u 60 84 (.bin .mul 8 23) rfl rfl) (Graph.row wf s u 61 85 (.bin .add 83 84) rfl rfl) (Graph.row wf s u 62 86 (.bin .add 11 85) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core24 (s0 s1 s2 s9 u9 u10 u11 x69 x70 x71 x72 x73 x74 S0 S1 S2 S9 U9 U10 U11 X69 X70 X71 X72 X73 X74 : ℝ)
    (ex69 : x69 = (s0 * u9))
    (ex70 : x70 = (s1 * u10))
    (ex71 : x71 = (x69 + x70))
    (ex72 : x72 = (s2 * u11))
    (ex73 : x73 = (x71 + x72))
    (ex74 : x74 = (s9 + x73))
    (eS0 : S0 = s0)
    (eS1 : S1 = s1)
    (eS2 : S2 = s2)
    (eU9 : U9 = u9)
    (eU10 : U10 = u10)
    (eU11 : U11 = u11)
    (eX69 : X69 = (S0 * U9))
    (eX70 : X70 = (S1 * U10))
    (eX71 : X71 = (X69 + X70))
    (eX72 : X72 = (S2 * U11))
    (eX73 : X73 = (X71 + X72))
    (eX74 : X74 = (S9 + X73))
    (hl : s9 ≤ S9)
    : x74 ≤ X74 := by
  have h16 : (0:ℝ) ≤ S9 - s9 := by linear_combination hl
  have h17 : x71 = s0*u9 + s1*u10 := by linear_combination ex71 + ex69 + ex70
  have h18 : x73 = s0*u9 + s1*u10 + s2*u11 := by linear_combination ex73 + h17 + ex72
  have h19 : x74 = s0*u9 + s1*u10 + s2*u11 + s9 := by linear_combination ex74 + h18
  have h20 : X69 = s0*u9 := by linear_combination eX69 + (U9)*eS0 + (s0)*eU9
  have h21 : X70 = s1*u10 := by linear_combination eX70 + (U10)*eS1 + (s1)*eU10
  have h22 : X71 = s0*u9 + s1*u10 := by linear_combination eX71 + h20 + h21
  have h23 : X72 = s2*u11 := by linear_combination eX72 + (U11)*eS2 + (s2)*eU11
  have h24 : X73 = s0*u9 + s1*u10 + s2*u11 := by linear_combination eX73 + h22 + h23
  have h25 : X74 = S9 + s0*u9 + s1*u10 + s2*u11 := by linear_combination eX74 + h24
  have h26 : x74 ≤ X74 := by linear_combination h16 + h19 - h25
  exact h26

/-- origin x with independent px -/
def Fact24 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 9 → s' i = s i) → (∀ i, u' i = u i) → s 9 ≤ s' 9 → (n 9) ≤ (n' 9)

theorem fact24 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact24 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact24
  intro hs hu le
  exact core24 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 9) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 9) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 69) (g.valR s' u' 70) (g.valR s' u' 71) (g.valR s' u' 72) (g.valR s' u' 73) (g.valR s' u' 74) (Graph.row wf s u 45 69 (.bin .mul 0 21) rfl rfl) (Graph.row wf s u 46 70 (.bin .mul 1 22) rfl rfl) (Graph.row wf s u 47 71 (.bin .add 69 70) rfl rfl) (Graph.row wf s u 48 72 (.bin .mul 2 23) rfl rfl) (Graph.row wf s u 49 73 (.bin .add 71 72) rfl rfl) (Graph.row wf s u 50 74 (.bin .add 9 73) rfl rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0 (by decide)).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.state wf s' u' 1 rfl).trans ((hs 1 (by decide)).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.state wf s' u' 2 rfl).trans ((hs 2 (by decide)).trans (Graph.state wf s u 2 rfl).symm)) ((Graph.input wf s' u' 9 21 rfl rfl).trans ((hu 9).trans (Graph.input wf s u 9 21 rfl rfl).symm)) ((Graph.input wf s' u' 10 22 rfl rfl).trans ((hu 10).trans (Graph.input wf s u 10 22 rfl rfl).symm)) ((Graph.input wf s' u' 11 23 rfl rfl).trans ((hu 11).trans (Graph.input wf s u 11 23 rfl rfl).symm)) (Graph.row wf s' u' 45 69 (.bin .mul 0 21) rfl rfl) (Graph.row wf s' u' 46 70 (.bin .mul 1 22) rfl rfl) (Graph.row wf s' u' 47 71 (.bin .add 69 70) rfl rfl) (Graph.row wf s' u' 48 72 (.bin .mul 2 23) rfl rfl) (Graph.row wf s' u' 49 73 (.bin .add 71 72) rfl rfl) (Graph.row wf s' u' 50 74 (.bin .add 9 73) rfl rfl) ((Graph.state wf s u 9 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 9 rfl).symm))

theorem core25 (s3 s4 s5 s10 u9 u10 u11 x75 x76 x77 x78 x79 x80 S3 S4 S5 S10 U9 U10 U11 X75 X76 X77 X78 X79 X80 : ℝ)
    (ex75 : x75 = (s3 * u9))
    (ex76 : x76 = (s4 * u10))
    (ex77 : x77 = (x75 + x76))
    (ex78 : x78 = (s5 * u11))
    (ex79 : x79 = (x77 + x78))
    (ex80 : x80 = (s10 + x79))
    (eS3 : S3 = s3)
    (eS4 : S4 = s4)
    (eS5 : S5 = s5)
    (eU9 : U9 = u9)
    (eU10 : U10 = u10)
    (eU11 : U11 = u11)
    (eX75 : X75 = (S3 * U9))
    (eX76 : X76 = (S4 * U10))
    (eX77 : X77 = (X75 + X76))
    (eX78 : X78 = (S5 * U11))
    (eX79 : X79 = (X77 + X78))
    (eX80 : X80 = (S10 + X79))
    (hl : s10 ≤ S10)
    : x80 ≤ X80 := by
  have h16 : (0:ℝ) ≤ S10 - s10 := by linear_combination hl
  have h17 : x77 = s3*u9 + s4*u10 := by linear_combination ex77 + ex75 + ex76
  have h18 : x79 = s3*u9 + s4*u10 + s5*u11 := by linear_combination ex79 + h17 + ex78
  have h19 : x80 = s10 + s3*u9 + s4*u10 + s5*u11 := by linear_combination ex80 + h18
  have h20 : X75 = s3*u9 := by linear_combination eX75 + (U9)*eS3 + (s3)*eU9
  have h21 : X76 = s4*u10 := by linear_combination eX76 + (U10)*eS4 + (s4)*eU10
  have h22 : X77 = s3*u9 + s4*u10 := by linear_combination eX77 + h20 + h21
  have h23 : X78 = s5*u11 := by linear_combination eX78 + (U11)*eS5 + (s5)*eU11
  have h24 : X79 = s3*u9 + s4*u10 + s5*u11 := by linear_combination eX79 + h22 + h23
  have h25 : X80 = S10 + s3*u9 + s4*u10 + s5*u11 := by linear_combination eX80 + h24
  have h26 : x80 ≤ X80 := by linear_combination h16 + h19 - h25
  exact h26

/-- origin y with independent py -/
def Fact25 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 10 → s' i = s i) → (∀ i, u' i = u i) → s 10 ≤ s' 10 → (n 10) ≤ (n' 10)

theorem fact25 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact25 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact25
  intro hs hu le
  exact core25 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 10) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 10) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 75) (g.valR s' u' 76) (g.valR s' u' 77) (g.valR s' u' 78) (g.valR s' u' 79) (g.valR s' u' 80) (Graph.row wf s u 51 75 (.bin .mul 3 21) rfl rfl) (Graph.row wf s u 52 76 (.bin .mul 4 22) rfl rfl) (Graph.row wf s u 53 77 (.bin .add 75 76) rfl rfl) (Graph.row wf s u 54 78 (.bin .mul 5 23) rfl rfl) (Graph.row wf s u 55 79 (.bin .add 77 78) rfl rfl) (Graph.row wf s u 56 80 (.bin .add 10 79) rfl rfl) ((Graph.state wf s' u' 3 rfl).trans ((hs 3 (by decide)).trans (Graph.state wf s u 3 rfl).symm)) ((Graph.state wf s' u' 4 rfl).trans ((hs 4 (by decide)).trans (Graph.state wf s u 4 rfl).symm)) ((Graph.state wf s' u' 5 rfl).trans ((hs 5 (by decide)).trans (Graph.state wf s u 5 rfl).symm)) ((Graph.input wf s' u' 9 21 rfl rfl).trans ((hu 9).trans (Graph.input wf s u 9 21 rfl rfl).symm)) ((Graph.input wf s' u' 10 22 rfl rfl).trans ((hu 10).trans (Graph.input wf s u 10 22 rfl rfl).symm)) ((Graph.input wf s' u' 11 23 rfl rfl).trans ((hu 11).trans (Graph.input wf s u 11 23 rfl rfl).symm)) (Graph.row wf s' u' 51 75 (.bin .mul 3 21) rfl rfl) (Graph.row wf s' u' 52 76 (.bin .mul 4 22) rfl rfl) (Graph.row wf s' u' 53 77 (.bin .add 75 76) rfl rfl) (Graph.row wf s' u' 54 78 (.bin .mul 5 23) rfl rfl) (Graph.row wf s' u' 55 79 (.bin .add 77 78) rfl rfl) (Graph.row wf s' u' 56 80 (.bin .add 10 79) rfl rfl) ((Graph.state wf s u 10 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 10 rfl).symm))

theorem core26 (s6 s7 s8 s11 u9 u10 u11 x81 x82 x83 x84 x85 x86 S6 S7 S8 S11 U9 U10 U11 X81 X82 X83 X84 X85 X86 : ℝ)
    (ex81 : x81 = (s6 * u9))
    (ex82 : x82 = (s7 * u10))
    (ex83 : x83 = (x81 + x82))
    (ex84 : x84 = (s8 * u11))
    (ex85 : x85 = (x83 + x84))
    (ex86 : x86 = (s11 + x85))
    (eS6 : S6 = s6)
    (eS7 : S7 = s7)
    (eS8 : S8 = s8)
    (eU9 : U9 = u9)
    (eU10 : U10 = u10)
    (eU11 : U11 = u11)
    (eX81 : X81 = (S6 * U9))
    (eX82 : X82 = (S7 * U10))
    (eX83 : X83 = (X81 + X82))
    (eX84 : X84 = (S8 * U11))
    (eX85 : X85 = (X83 + X84))
    (eX86 : X86 = (S11 + X85))
    (hl : s11 ≤ S11)
    : x86 ≤ X86 := by
  have h16 : (0:ℝ) ≤ S11 - s11 := by linear_combination hl
  have h17 : x83 = s6*u9 + s7*u10 := by linear_combination ex83 + ex81 + ex82
  have h18 : x85 = s6*u9 + s7*u10 + s8*u11 := by linear_combination ex85 + h17 + ex84
  have h19 : x86 = s11 + s6*u9 + s7*u10 + s8*u11 := by linear_combination ex86 + h18
  have h20 : X81 = s6*u9 := by linear_combination eX81 + (U9)*eS6 + (s6)*eU9
  have h21 : X82 = s7*u10 := by linear_combination eX82 + (U10)*eS7 + (s7)*eU10
  have h22 : X83 = s6*u9 + s7*u10 := by linear_combination eX83 + h20 + h21
  have h23 : X84 = s8*u11 := by linear_combination eX84 + (U11)*eS8 + (s8)*eU11
  have h24 : X85 = s6*u9 + s7*u10 + s8*u11 := by linear_combination eX85 + h22 + h23
  have h25 : X86 = S11 + s6*u9 + s7*u10 + s8*u11 := by linear_combination eX86 + h24
  have h26 : x86 ≤ X86 := by linear_combination h16 + h19 - h25
  exact h26

/-- origin z with independent pz -/
def Fact26 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 11 → s' i = s i) → (∀ i, u' i = u i) → s 11 ≤ s' 11 → (n 11) ≤ (n' 11)

theorem fact26 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact26 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact26
  intro hs hu le
  exact core26 (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 11) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 11) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 81) (g.valR s' u' 82) (g.valR s' u' 83) (g.valR s' u' 84) (g.valR s' u' 85) (g.valR s' u' 86) (Graph.row wf s u 57 81 (.bin .mul 6 21) rfl rfl) (Graph.row wf s u 58 82 (.bin .mul 7 22) rfl rfl) (Graph.row wf s u 59 83 (.bin .add 81 82) rfl rfl) (Graph.row wf s u 60 84 (.bin .mul 8 23) rfl rfl) (Graph.row wf s u 61 85 (.bin .add 83 84) rfl rfl) (Graph.row wf s u 62 86 (.bin .add 11 85) rfl rfl) ((Graph.state wf s' u' 6 rfl).trans ((hs 6 (by decide)).trans (Graph.state wf s u 6 rfl).symm)) ((Graph.state wf s' u' 7 rfl).trans ((hs 7 (by decide)).trans (Graph.state wf s u 7 rfl).symm)) ((Graph.state wf s' u' 8 rfl).trans ((hs 8 (by decide)).trans (Graph.state wf s u 8 rfl).symm)) ((Graph.input wf s' u' 9 21 rfl rfl).trans ((hu 9).trans (Graph.input wf s u 9 21 rfl rfl).symm)) ((Graph.input wf s' u' 10 22 rfl rfl).trans ((hu 10).trans (Graph.input wf s u 10 22 rfl rfl).symm)) ((Graph.input wf s' u' 11 23 rfl rfl).trans ((hu 11).trans (Graph.input wf s u 11 23 rfl rfl).symm)) (Graph.row wf s' u' 57 81 (.bin .mul 6 21) rfl rfl) (Graph.row wf s' u' 58 82 (.bin .mul 7 22) rfl rfl) (Graph.row wf s' u' 59 83 (.bin .add 81 82) rfl rfl) (Graph.row wf s' u' 60 84 (.bin .mul 8 23) rfl rfl) (Graph.row wf s' u' 61 85 (.bin .add 83 84) rfl rfl) (Graph.row wf s' u' 62 86 (.bin .add 11 85) rfl rfl) ((Graph.state wf s u 11 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 11 rfl).symm))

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
    Fact23 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact24 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact25 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact26 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h, fact14 h, fact15 h, fact16 h, fact17 h, fact18 h, fact19 h, fact20 h, fact21 h, fact22 h, fact23 h, fun _ _ h' => fact24 h h', fun _ _ h' => fact25 h h', fun _ _ h' => fact26 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 24 67])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 69), (1, 524289, 69), (2, 524289, 69), (3, 524289, 69), (4, 524289, 69), (5, 524289, 69), (6, 524289, 69), (7, 524289, 69), (8, 524289, 69), (9, 786433, 66), (10, 786433, 66), (11, 786433, 66)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0), (44, 0, 0), (45, 0, 0), (46, 0, 0), (47, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(524289, 69), (524289, 69), (524289, 69), (524289, 69), (524289, 69), (524289, 69), (524289, 69), (524289, 69), (524289, 69), (786433, 66), (786433, 66), (786433, 66)], [], 1, [(524289, 69), (524289, 69), (524289, 69), (524289, 69), (524289, 69), (524289, 69), (524289, 69), (524289, 69), (524289, 69), (786433, 66), (786433, 66), (786433, 66)], []⟩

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
def stepSource : Source := ⟨12, 12, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .state 8,
    .state 9,
    .state 10,
    .state 11,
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
    .bin .mul 0 12,
    .bin .mul 1 15,
    .bin .add 24 25,
    .bin .mul 2 18,
    .bin .add 26 27,
    .bin .mul 0 13,
    .bin .mul 1 16,
    .bin .add 29 30,
    .bin .mul 2 19,
    .bin .add 31 32,
    .bin .mul 0 14,
    .bin .mul 1 17,
    .bin .add 34 35,
    .bin .mul 2 20,
    .bin .add 36 37,
    .bin .mul 3 12,
    .bin .mul 4 15,
    .bin .add 39 40,
    .bin .mul 5 18,
    .bin .add 41 42,
    .bin .mul 3 13,
    .bin .mul 4 16,
    .bin .add 44 45,
    .bin .mul 5 19,
    .bin .add 46 47,
    .bin .mul 3 14,
    .bin .mul 4 17,
    .bin .add 49 50,
    .bin .mul 5 20,
    .bin .add 51 52,
    .bin .mul 6 12,
    .bin .mul 7 15,
    .bin .add 54 55,
    .bin .mul 8 18,
    .bin .add 56 57,
    .bin .mul 6 13,
    .bin .mul 7 16,
    .bin .add 59 60,
    .bin .mul 8 19,
    .bin .add 61 62,
    .bin .mul 6 14,
    .bin .mul 7 17,
    .bin .add 64 65,
    .bin .mul 8 20,
    .bin .add 66 67,
    .bin .mul 0 21,
    .bin .mul 1 22,
    .bin .add 69 70,
    .bin .mul 2 23,
    .bin .add 71 72,
    .bin .add 9 73,
    .bin .mul 3 21,
    .bin .mul 4 22,
    .bin .add 75 76,
    .bin .mul 5 23,
    .bin .add 77 78,
    .bin .add 10 79,
    .bin .mul 6 21,
    .bin .mul 7 22,
    .bin .add 81 82,
    .bin .mul 8 23,
    .bin .add 83 84,
    .bin .add 11 85,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1],
  [28, 33, 38, 43, 48, 53, 58, 63, 68, 74, 80, 86], [⟨.ge, 0, 87⟩, ⟨.le, 0, 88⟩, ⟨.ge, 1, 87⟩, ⟨.le, 1, 88⟩, ⟨.ge, 2, 87⟩, ⟨.le, 2, 88⟩, ⟨.ge, 3, 87⟩, ⟨.le, 3, 88⟩, ⟨.ge, 4, 87⟩, ⟨.le, 4, 88⟩, ⟨.ge, 5, 87⟩, ⟨.le, 5, 88⟩, ⟨.ge, 6, 87⟩, ⟨.le, 6, 88⟩, ⟨.ge, 7, 87⟩, ⟨.le, 7, 88⟩, ⟨.ge, 8, 87⟩, ⟨.le, 8, 88⟩, ⟨.ge, 9, 89⟩, ⟨.le, 9, 90⟩, ⟨.ge, 10, 89⟩, ⟨.le, 10, 90⟩, ⟨.ge, 11, 89⟩, ⟨.le, 11, 90⟩, ⟨.ge, 12, 87⟩, ⟨.le, 12, 88⟩, ⟨.ge, 13, 87⟩, ⟨.le, 13, 88⟩, ⟨.ge, 14, 87⟩, ⟨.le, 14, 88⟩, ⟨.ge, 15, 87⟩, ⟨.le, 15, 88⟩, ⟨.ge, 16, 87⟩, ⟨.le, 16, 88⟩, ⟨.ge, 17, 87⟩, ⟨.le, 17, 88⟩, ⟨.ge, 18, 87⟩, ⟨.le, 18, 88⟩, ⟨.ge, 19, 87⟩, ⟨.le, 19, 88⟩, ⟨.ge, 20, 87⟩, ⟨.le, 20, 88⟩, ⟨.ge, 21, 89⟩, ⟨.le, 21, 90⟩, ⟨.ge, 22, 89⟩, ⟨.le, 22, 90⟩, ⟨.ge, 23, 89⟩, ⟨.le, 23, 90⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
