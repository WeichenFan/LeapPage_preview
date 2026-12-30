import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨9, 15, [
    .bin .mul 9 15,
    .bin .mul 10 16,
    .bin .add 24 25,
    .bin .mul 11 17,
    .bin .add 26 27,
    .bin .mul 12 18,
    .bin .add 28 29,
    .bin .mul 13 19,
    .bin .add 30 31,
    .bin .mul 14 20,
    .bin .add 21 33,
    .bin .add 32 34,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 35 36,
    .una .rcp 9,
    .bin .mul 37 38,
    .bin .mul 0 39,
    .una .rcp 40,
    .una .rcp 10,
    .bin .mul 37 42,
    .bin .mul 1 43,
    .una .rcp 44,
    .una .rcp 11,
    .bin .mul 37 46,
    .bin .mul 2 47,
    .una .rcp 48,
    .una .rcp 12,
    .bin .mul 37 50,
    .bin .mul 3 51,
    .una .rcp 52,
    .una .rcp 13,
    .bin .mul 37 54,
    .bin .mul 4 55,
    .una .rcp 56,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 35 58,
    .una .rcp 14,
    .bin .mul 59 60,
    .bin .mul 5 61,
    .una .rcp 62,
    .bin .sub 21 37,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 64 65,
    .bin .add 37 66,
    .bin .mul 6 67,
    .una .rcp 68,
    .bin .add 22 23,
    .bin .mul 36 70,
    .bin .sub 22 71,
    .bin .max 72 65,
    .bin .add 71 73,
    .bin .mul 7 74,
    .una .rcp 75,
    .bin .sub 23 71,
    .bin .max 77 65,
    .bin .add 71 78,
    .bin .mul 8 79,
    .una .rcp 80,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4010000000000000 (4) 1],
  [41, 45, 49, 53, 57, 63, 69, 76, 81], [⟨.ge, 0, 82⟩, ⟨.le, 0, 83⟩, ⟨.ge, 1, 82⟩, ⟨.le, 1, 83⟩, ⟨.ge, 2, 82⟩, ⟨.le, 2, 83⟩, ⟨.ge, 3, 82⟩, ⟨.le, 3, 83⟩, ⟨.ge, 4, 82⟩, ⟨.le, 4, 83⟩, ⟨.ge, 5, 82⟩, ⟨.le, 5, 83⟩, ⟨.ge, 6, 82⟩, ⟨.le, 6, 83⟩, ⟨.ge, 7, 82⟩, ⟨.le, 7, 83⟩, ⟨.ge, 8, 82⟩, ⟨.le, 8, 83⟩, ⟨.ge, 9, 36⟩, ⟨.le, 9, 84⟩, ⟨.ge, 10, 36⟩, ⟨.le, 10, 84⟩, ⟨.ge, 11, 36⟩, ⟨.le, 11, 84⟩, ⟨.ge, 12, 36⟩, ⟨.le, 12, 84⟩, ⟨.ge, 13, 36⟩, ⟨.le, 13, 84⟩, ⟨.ge, 14, 36⟩, ⟨.le, 14, 84⟩, ⟨.ge, 15, 36⟩, ⟨.le, 15, 85⟩, ⟨.ge, 16, 36⟩, ⟨.le, 16, 85⟩, ⟨.ge, 17, 36⟩, ⟨.le, 17, 85⟩, ⟨.ge, 18, 36⟩, ⟨.le, 18, 85⟩, ⟨.ge, 19, 36⟩, ⟨.le, 19, 85⟩, ⟨.ge, 20, 36⟩, ⟨.le, 20, 85⟩, ⟨.ge, 21, 36⟩, ⟨.le, 21, 85⟩, ⟨.ge, 22, 36⟩, ⟨.le, 22, 85⟩, ⟨.ge, 23, 36⟩, ⟨.le, 23, 85⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 219, 343, 56, [
  ⟨none, false, [
    .param32 9 0,
    .param32 8 1,
    .param64 1 2,
    .param64 2 3,
    .param64 4 5,
    .special 10 .ctaid,
    .special 11 .ntid,
    .special 12 .tid,
    .mad32 1 10 11 12,
    .setpR .ge 1 1 9], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 5 1,
    .madw 7 1 72 5,
    .ldF 334 7 0,
    .ldF 335 7 8,
    .ldF 336 7 16,
    .ldF 337 7 24,
    .ldF 338 7 32,
    .ldF 339 7 40,
    .ldF 340 7 48,
    .ldF 341 7 56,
    .ldF 342 7 64,
    .cvta 18 2,
    .madw 20 1 120 18,
    .ldF 55 20 0,
    .ldF 56 20 8,
    .ldF 57 20 16,
    .ldF 58 20 24,
    .ldF 59 20 32,
    .ldF 60 20 40,
    .ldF 61 20 48,
    .ldF 62 20 56,
    .ldF 63 20 64,
    .ldF 64 20 72,
    .ldF 65 20 80,
    .ldF 66 20 88,
    .ldF 67 20 96,
    .ldF 68 20 104,
    .ldF 69 20 112,
    .bin .mul 70 55 61,
    .bin .mul 73 56 62,
    .bin .add 76 70 73,
    .bin .mul 79 57 63,
    .bin .add 82 76 79,
    .bin .mul 85 58 64,
    .bin .add 88 82 85,
    .bin .mul 91 59 65,
    .bin .add 94 88 91,
    .bin .mul 97 60 66,
    .bin .add 100 67 97,
    .bin .add 103 94 100,
    .immF 232 4598175219545276416,
    .bin .mul 106 103 232,
    .una .rcp 109 55,
    .bin .mul 111 106 109,
    .una .rcp 114 56,
    .bin .mul 116 106 114,
    .una .rcp 119 57,
    .bin .mul 121 106 119,
    .una .rcp 124 58,
    .bin .mul 126 106 124,
    .una .rcp 129 59,
    .bin .mul 131 106 129,
    .immF 136 4602678819172646912,
    .bin .mul 134 103 136,
    .una .rcp 137 60,
    .bin .mul 139 134 137,
    .bin .sub 142 67 106,
    .immF 171 0,
    .bin .max 145 142 171,
    .bin .add 148 106 145,
    .bin .add 151 68 69,
    .bin .mul 154 232 151,
    .bin .sub 157 68 154,
    .bin .max 160 157 171,
    .bin .add 163 154 160,
    .bin .sub 166 69 154,
    .bin .max 169 166 171,
    .bin .add 172 154 169,
    .bit .ge 15 55 232,
    .imm32 218 1,
    .and32 16 218 15,
    .immF 198 4607182418800017408,
    .bit .le 19 55 198,
    .and32 20 16 19,
    .bit .ge 23 56 232,
    .and32 24 20 23,
    .bit .le 27 56 198,
    .and32 28 24 27,
    .bit .ge 31 57 232,
    .and32 32 28 31,
    .bit .le 35 57 198,
    .and32 36 32 35,
    .bit .ge 39 58 232,
    .and32 40 36 39,
    .bit .le 43 58 198,
    .and32 44 40 43,
    .bit .ge 47 59 232,
    .and32 48 44 47,
    .bit .le 51 59 198,
    .and32 52 48 51,
    .bit .ge 55 60 232,
    .and32 56 52 55,
    .bit .le 59 60 198,
    .and32 60 56 59,
    .bit .ge 63 61 232,
    .and32 64 60 63,
    .immF 234 4616189618054758400,
    .bit .le 67 61 234,
    .and32 68 64 67,
    .bit .ge 71 62 232,
    .and32 72 68 71,
    .bit .le 75 62 234,
    .and32 76 72 75,
    .bit .ge 79 63 232,
    .and32 80 76 79,
    .bit .le 83 63 234,
    .and32 84 80 83,
    .bit .ge 87 64 232,
    .and32 88 84 87,
    .bit .le 91 64 234,
    .and32 92 88 91,
    .bit .ge 95 65 232,
    .and32 96 92 95,
    .bit .le 99 65 234,
    .and32 100 96 99,
    .bit .ge 103 66 232,
    .and32 104 100 103,
    .bit .le 107 66 234,
    .and32 108 104 107,
    .bit .ge 111 67 232,
    .and32 112 108 111,
    .bit .le 115 67 234,
    .and32 116 112 115,
    .bit .ge 119 68 232,
    .and32 120 116 119,
    .bit .le 123 68 234,
    .and32 124 120 123,
    .bit .ge 127 69 232,
    .and32 128 124 127,
    .bit .le 131 69 234,
    .and32 132 128 131,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 218 1,
    .imm32 216 0,
    .movF 325 342,
    .movF 326 341,
    .movF 327 340,
    .movF 328 339,
    .movF 329 338,
    .movF 330 337,
    .movF 331 336,
    .movF 332 335,
    .movF 333 334], .next⟩,
  ⟨some 3, true, [
    .and32 138 218 132,
    .bin .mul 235 333 111,
    .una .rcp 334 235,
    .bin .mul 240 332 116,
    .una .rcp 335 240,
    .bin .mul 245 331 121,
    .una .rcp 336 245,
    .bin .mul 250 330 126,
    .una .rcp 337 250,
    .bin .mul 255 329 131,
    .una .rcp 338 255,
    .bin .mul 260 328 139,
    .una .rcp 339 260,
    .bin .mul 265 327 148,
    .una .rcp 340 265,
    .bin .mul 270 326 163,
    .una .rcp 341 270,
    .bin .mul 275 325 172,
    .una .rcp 342 275,
    .immF 313 4593671619917905920,
    .bit .ge 141 333 313,
    .and32 142 138 141,
    .immF 315 4611686018427387904,
    .bit .le 145 333 315,
    .and32 146 142 145,
    .bit .ge 149 332 313,
    .and32 150 146 149,
    .bit .le 153 332 315,
    .and32 154 150 153,
    .bit .ge 157 331 313,
    .and32 158 154 157,
    .bit .le 161 331 315,
    .and32 162 158 161,
    .bit .ge 165 330 313,
    .and32 166 162 165,
    .bit .le 169 330 315,
    .and32 170 166 169,
    .bit .ge 173 329 313,
    .and32 174 170 173,
    .bit .le 177 329 315,
    .and32 178 174 177,
    .bit .ge 181 328 313,
    .and32 182 178 181,
    .bit .le 185 328 315,
    .and32 186 182 185,
    .bit .ge 189 327 313,
    .and32 190 186 189,
    .bit .le 193 327 315,
    .and32 194 190 193,
    .bit .ge 197 326 313,
    .and32 198 194 197,
    .bit .le 201 326 315,
    .and32 202 198 201,
    .bit .ge 205 325 313,
    .and32 206 202 205,
    .bit .le 209 325 315,
    .and32 218 206 209,
    .add32 216 216 1,
    .setpR .lt 3 216 8,
    .movF 325 342,
    .movF 326 341,
    .movF 327 340,
    .movF 328 339,
    .movF 329 338,
    .movF 330 337,
    .movF 331 336,
    .movF 332 335,
    .movF 333 334], .bra 3 3⟩,
  ⟨some 4, false, [
    .param64 55 4,
    .cvta 37 55,
    .madw 39 1 72 37,
    .cvta 41 4,
    .madw 43 1 4 41,
    .stF 39 0 334,
    .stF 39 8 335,
    .stF 39 16 336,
    .stF 39 24 337,
    .stF 39 32 338,
    .stF 39 40 339,
    .stF 39 48 340,
    .stF 39 56 341,
    .stF 39 64 342,
    .st32 43 0 218], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 46, 47, 50, 51, 54, 55, 58, 59, 60, 61, 64, 65, 66, 67, 70, 71, 72, 73, 74, 77, 78, 79, 82, 83, 84, 85],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 0, 37, 38, 39, 42, 43, 46, 47, 50, 51, 54, 55, 0, 59, 60, 61, 64, 0, 66, 67, 70, 71, 72, 73, 74, 77, 78, 79, 18, 0, 0, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 42, 0, 43, 0, 44, 0, 45, 0, 46, 0, 47, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 40, 41, 44, 45, 48, 49, 52, 53, 56, 57, 62, 63, 68, 69, 75, 76, 80, 81, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(333, (.val 0)), (111, (.val 39)), (332, (.val 1)), (116, (.val 43)), (331, (.val 2)), (121, (.val 47)), (330, (.val 3)), (126, (.val 51)), (329, (.val 4)), (131, (.val 55)), (328, (.val 5)), (139, (.val 61)), (327, (.val 6)), (148, (.val 67)), (326, (.val 7)), (163, (.val 74)), (325, (.val 8)), (172, (.val 79))], [(218, (.flg true 0)), (132, (.flg false 281474976448512)), (216, (.ctr 0)), (8, .TT), (1, .env)], [(4, .flag, 0)]⟩,
  ⟨[(334, (.val 0)), (335, (.val 1)), (336, (.val 2)), (337, (.val 3)), (338, (.val 4)), (339, (.val 5)), (340, (.val 6)), (341, (.val 7)), (342, (.val 8))], [(1, .env), (218, (.flg true 0))], [(4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x82 y0 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex38 : x38 = u0⁻¹)
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s0 * x39))
    (ex41 : x41 = x40⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x82 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x41 := by
  have h0 : (0:ℝ) ≤ -1/8 + s0 := by linear_combination g0 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h37 : (0:ℝ) < s0 := by linear_combination h0
  have h38 : (0:ℝ) < u0 := by linear_combination h2
  have h39 : (0:ℝ) < u6 := by linear_combination h14
  have h40 : (0:ℝ) < x24 := by linear_combination (mul_pos h38 h39) - ex24
  have h41 : (0:ℝ) < u1 := by linear_combination h4
  have h42 : (0:ℝ) < u7 := by linear_combination h16
  have h43 : (0:ℝ) < x25 := by linear_combination (mul_pos h41 h42) - ex25
  have h44 : (0:ℝ) < x26 := by linear_combination h40 + h43 - ex26
  have h45 : (0:ℝ) < u2 := by linear_combination h6
  have h46 : (0:ℝ) < u8 := by linear_combination h18
  have h47 : (0:ℝ) < x27 := by linear_combination (mul_pos h45 h46) - ex27
  have h48 : (0:ℝ) < x28 := by linear_combination h44 + h47 - ex28
  have h49 : (0:ℝ) < u3 := by linear_combination h8
  have h50 : (0:ℝ) < u9 := by linear_combination h20
  have h51 : (0:ℝ) < x29 := by linear_combination (mul_pos h49 h50) - ex29
  have h52 : (0:ℝ) < x30 := by linear_combination h48 + h51 - ex30
  have h53 : (0:ℝ) < u4 := by linear_combination h10
  have h54 : (0:ℝ) < u10 := by linear_combination h22
  have h55 : (0:ℝ) < x31 := by linear_combination (mul_pos h53 h54) - ex31
  have h56 : (0:ℝ) < x32 := by linear_combination h52 + h55 - ex32
  have h57 : (0:ℝ) < u12 := by linear_combination h26
  have h58 : (0:ℝ) < u5 := by linear_combination h12
  have h59 : (0:ℝ) < u11 := by linear_combination h24
  have h60 : (0:ℝ) < x33 := by linear_combination (mul_pos h58 h59) - ex33
  have h61 : (0:ℝ) < x34 := by linear_combination h57 + h60 - ex34
  have h62 : (0:ℝ) < x35 := by linear_combination h56 + h61 - ex35
  have h63 : (0:ℝ) < x36 := by linear_combination -ex36
  have h64 : (0:ℝ) < x37 := by linear_combination (mul_pos h62 h63) - ex37
  have h65 : (0:ℝ) < x38 := rcp_pos ex38 h38
  have h66 : (0:ℝ) < x39 := by linear_combination (mul_pos h64 h65) - ex39
  have h67 : (0:ℝ) < x40 := by linear_combination (mul_pos h37 h66) - ex40
  have h68 : (0:ℝ) < x41 := rcp_pos ex41 h67
  have h69 : y0 < x41 := by linear_combination h68 + ey0
  exact h69

/-- positive stiffness 0 -/
def Fact0 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 0) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 82) (0:ℝ) (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 14 38 (.una .rcp 9) rfl rfl) (Graph.row wf s u 15 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 16 40 (.bin .mul 0 39) rfl rfl) (Graph.row wf s u 17 41 (.una .rcp 40) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 0 ⟨.ge, 0, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) (by norm_num)

theorem core1 (s1 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x42 x43 x44 x45 x82 y0 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex42 : x42 = u1⁻¹)
    (ex43 : x43 = (x37 * x42))
    (ex44 : x44 = (s1 * x43))
    (ex45 : x45 = x44⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g2 : x82 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x45 := by
  have h0 : (0:ℝ) ≤ -1/8 + s1 := by linear_combination g2 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h37 : (0:ℝ) < s1 := by linear_combination h0
  have h38 : (0:ℝ) < u0 := by linear_combination h2
  have h39 : (0:ℝ) < u6 := by linear_combination h14
  have h40 : (0:ℝ) < x24 := by linear_combination (mul_pos h38 h39) - ex24
  have h41 : (0:ℝ) < u1 := by linear_combination h4
  have h42 : (0:ℝ) < u7 := by linear_combination h16
  have h43 : (0:ℝ) < x25 := by linear_combination (mul_pos h41 h42) - ex25
  have h44 : (0:ℝ) < x26 := by linear_combination h40 + h43 - ex26
  have h45 : (0:ℝ) < u2 := by linear_combination h6
  have h46 : (0:ℝ) < u8 := by linear_combination h18
  have h47 : (0:ℝ) < x27 := by linear_combination (mul_pos h45 h46) - ex27
  have h48 : (0:ℝ) < x28 := by linear_combination h44 + h47 - ex28
  have h49 : (0:ℝ) < u3 := by linear_combination h8
  have h50 : (0:ℝ) < u9 := by linear_combination h20
  have h51 : (0:ℝ) < x29 := by linear_combination (mul_pos h49 h50) - ex29
  have h52 : (0:ℝ) < x30 := by linear_combination h48 + h51 - ex30
  have h53 : (0:ℝ) < u4 := by linear_combination h10
  have h54 : (0:ℝ) < u10 := by linear_combination h22
  have h55 : (0:ℝ) < x31 := by linear_combination (mul_pos h53 h54) - ex31
  have h56 : (0:ℝ) < x32 := by linear_combination h52 + h55 - ex32
  have h57 : (0:ℝ) < u12 := by linear_combination h26
  have h58 : (0:ℝ) < u5 := by linear_combination h12
  have h59 : (0:ℝ) < u11 := by linear_combination h24
  have h60 : (0:ℝ) < x33 := by linear_combination (mul_pos h58 h59) - ex33
  have h61 : (0:ℝ) < x34 := by linear_combination h57 + h60 - ex34
  have h62 : (0:ℝ) < x35 := by linear_combination h56 + h61 - ex35
  have h63 : (0:ℝ) < x36 := by linear_combination -ex36
  have h64 : (0:ℝ) < x37 := by linear_combination (mul_pos h62 h63) - ex37
  have h65 : (0:ℝ) < x42 := rcp_pos ex42 h41
  have h66 : (0:ℝ) < x43 := by linear_combination (mul_pos h64 h65) - ex43
  have h67 : (0:ℝ) < x44 := by linear_combination (mul_pos h37 h66) - ex44
  have h68 : (0:ℝ) < x45 := rcp_pos ex45 h67
  have h69 : y0 < x45 := by linear_combination h68 + ey0
  exact h69

/-- positive stiffness 1 -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 1)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 1) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 82) (0:ℝ) (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 18 42 (.una .rcp 10) rfl rfl) (Graph.row wf s u 19 43 (.bin .mul 37 42) rfl rfl) (Graph.row wf s u 20 44 (.bin .mul 1 43) rfl rfl) (Graph.row wf s u 21 45 (.una .rcp 44) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 2 ⟨.ge, 1, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) (by norm_num)

theorem core2 (s2 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x46 x47 x48 x49 x82 y0 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex46 : x46 = u2⁻¹)
    (ex47 : x47 = (x37 * x46))
    (ex48 : x48 = (s2 * x47))
    (ex49 : x49 = x48⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g4 : x82 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x49 := by
  have h0 : (0:ℝ) ≤ -1/8 + s2 := by linear_combination g4 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h37 : (0:ℝ) < s2 := by linear_combination h0
  have h38 : (0:ℝ) < u0 := by linear_combination h2
  have h39 : (0:ℝ) < u6 := by linear_combination h14
  have h40 : (0:ℝ) < x24 := by linear_combination (mul_pos h38 h39) - ex24
  have h41 : (0:ℝ) < u1 := by linear_combination h4
  have h42 : (0:ℝ) < u7 := by linear_combination h16
  have h43 : (0:ℝ) < x25 := by linear_combination (mul_pos h41 h42) - ex25
  have h44 : (0:ℝ) < x26 := by linear_combination h40 + h43 - ex26
  have h45 : (0:ℝ) < u2 := by linear_combination h6
  have h46 : (0:ℝ) < u8 := by linear_combination h18
  have h47 : (0:ℝ) < x27 := by linear_combination (mul_pos h45 h46) - ex27
  have h48 : (0:ℝ) < x28 := by linear_combination h44 + h47 - ex28
  have h49 : (0:ℝ) < u3 := by linear_combination h8
  have h50 : (0:ℝ) < u9 := by linear_combination h20
  have h51 : (0:ℝ) < x29 := by linear_combination (mul_pos h49 h50) - ex29
  have h52 : (0:ℝ) < x30 := by linear_combination h48 + h51 - ex30
  have h53 : (0:ℝ) < u4 := by linear_combination h10
  have h54 : (0:ℝ) < u10 := by linear_combination h22
  have h55 : (0:ℝ) < x31 := by linear_combination (mul_pos h53 h54) - ex31
  have h56 : (0:ℝ) < x32 := by linear_combination h52 + h55 - ex32
  have h57 : (0:ℝ) < u12 := by linear_combination h26
  have h58 : (0:ℝ) < u5 := by linear_combination h12
  have h59 : (0:ℝ) < u11 := by linear_combination h24
  have h60 : (0:ℝ) < x33 := by linear_combination (mul_pos h58 h59) - ex33
  have h61 : (0:ℝ) < x34 := by linear_combination h57 + h60 - ex34
  have h62 : (0:ℝ) < x35 := by linear_combination h56 + h61 - ex35
  have h63 : (0:ℝ) < x36 := by linear_combination -ex36
  have h64 : (0:ℝ) < x37 := by linear_combination (mul_pos h62 h63) - ex37
  have h65 : (0:ℝ) < x46 := rcp_pos ex46 h45
  have h66 : (0:ℝ) < x47 := by linear_combination (mul_pos h64 h65) - ex47
  have h67 : (0:ℝ) < x48 := by linear_combination (mul_pos h37 h66) - ex48
  have h68 : (0:ℝ) < x49 := rcp_pos ex49 h67
  have h69 : y0 < x49 := by linear_combination h68 + ey0
  exact h69

/-- positive stiffness 2 -/
def Fact2 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 2)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 2) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 82) (0:ℝ) (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 22 46 (.una .rcp 11) rfl rfl) (Graph.row wf s u 23 47 (.bin .mul 37 46) rfl rfl) (Graph.row wf s u 24 48 (.bin .mul 2 47) rfl rfl) (Graph.row wf s u 25 49 (.una .rcp 48) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 4 ⟨.ge, 2, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) (by norm_num)

theorem core3 (s3 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x50 x51 x52 x53 x82 y0 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex50 : x50 = u3⁻¹)
    (ex51 : x51 = (x37 * x50))
    (ex52 : x52 = (s3 * x51))
    (ex53 : x53 = x52⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g6 : x82 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x53 := by
  have h0 : (0:ℝ) ≤ -1/8 + s3 := by linear_combination g6 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h37 : (0:ℝ) < s3 := by linear_combination h0
  have h38 : (0:ℝ) < u0 := by linear_combination h2
  have h39 : (0:ℝ) < u6 := by linear_combination h14
  have h40 : (0:ℝ) < x24 := by linear_combination (mul_pos h38 h39) - ex24
  have h41 : (0:ℝ) < u1 := by linear_combination h4
  have h42 : (0:ℝ) < u7 := by linear_combination h16
  have h43 : (0:ℝ) < x25 := by linear_combination (mul_pos h41 h42) - ex25
  have h44 : (0:ℝ) < x26 := by linear_combination h40 + h43 - ex26
  have h45 : (0:ℝ) < u2 := by linear_combination h6
  have h46 : (0:ℝ) < u8 := by linear_combination h18
  have h47 : (0:ℝ) < x27 := by linear_combination (mul_pos h45 h46) - ex27
  have h48 : (0:ℝ) < x28 := by linear_combination h44 + h47 - ex28
  have h49 : (0:ℝ) < u3 := by linear_combination h8
  have h50 : (0:ℝ) < u9 := by linear_combination h20
  have h51 : (0:ℝ) < x29 := by linear_combination (mul_pos h49 h50) - ex29
  have h52 : (0:ℝ) < x30 := by linear_combination h48 + h51 - ex30
  have h53 : (0:ℝ) < u4 := by linear_combination h10
  have h54 : (0:ℝ) < u10 := by linear_combination h22
  have h55 : (0:ℝ) < x31 := by linear_combination (mul_pos h53 h54) - ex31
  have h56 : (0:ℝ) < x32 := by linear_combination h52 + h55 - ex32
  have h57 : (0:ℝ) < u12 := by linear_combination h26
  have h58 : (0:ℝ) < u5 := by linear_combination h12
  have h59 : (0:ℝ) < u11 := by linear_combination h24
  have h60 : (0:ℝ) < x33 := by linear_combination (mul_pos h58 h59) - ex33
  have h61 : (0:ℝ) < x34 := by linear_combination h57 + h60 - ex34
  have h62 : (0:ℝ) < x35 := by linear_combination h56 + h61 - ex35
  have h63 : (0:ℝ) < x36 := by linear_combination -ex36
  have h64 : (0:ℝ) < x37 := by linear_combination (mul_pos h62 h63) - ex37
  have h65 : (0:ℝ) < x50 := rcp_pos ex50 h49
  have h66 : (0:ℝ) < x51 := by linear_combination (mul_pos h64 h65) - ex51
  have h67 : (0:ℝ) < x52 := by linear_combination (mul_pos h37 h66) - ex52
  have h68 : (0:ℝ) < x53 := rcp_pos ex53 h67
  have h69 : y0 < x53 := by linear_combination h68 + ey0
  exact h69

/-- positive stiffness 3 -/
def Fact3 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 3)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 3) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 82) (0:ℝ) (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 26 50 (.una .rcp 12) rfl rfl) (Graph.row wf s u 27 51 (.bin .mul 37 50) rfl rfl) (Graph.row wf s u 28 52 (.bin .mul 3 51) rfl rfl) (Graph.row wf s u 29 53 (.una .rcp 52) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 6 ⟨.ge, 3, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) (by norm_num)

theorem core4 (s4 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x54 x55 x56 x57 x82 y0 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex54 : x54 = u4⁻¹)
    (ex55 : x55 = (x37 * x54))
    (ex56 : x56 = (s4 * x55))
    (ex57 : x57 = x56⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g8 : x82 ≤ s4 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x57 := by
  have h0 : (0:ℝ) ≤ -1/8 + s4 := by linear_combination g8 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h37 : (0:ℝ) < s4 := by linear_combination h0
  have h38 : (0:ℝ) < u0 := by linear_combination h2
  have h39 : (0:ℝ) < u6 := by linear_combination h14
  have h40 : (0:ℝ) < x24 := by linear_combination (mul_pos h38 h39) - ex24
  have h41 : (0:ℝ) < u1 := by linear_combination h4
  have h42 : (0:ℝ) < u7 := by linear_combination h16
  have h43 : (0:ℝ) < x25 := by linear_combination (mul_pos h41 h42) - ex25
  have h44 : (0:ℝ) < x26 := by linear_combination h40 + h43 - ex26
  have h45 : (0:ℝ) < u2 := by linear_combination h6
  have h46 : (0:ℝ) < u8 := by linear_combination h18
  have h47 : (0:ℝ) < x27 := by linear_combination (mul_pos h45 h46) - ex27
  have h48 : (0:ℝ) < x28 := by linear_combination h44 + h47 - ex28
  have h49 : (0:ℝ) < u3 := by linear_combination h8
  have h50 : (0:ℝ) < u9 := by linear_combination h20
  have h51 : (0:ℝ) < x29 := by linear_combination (mul_pos h49 h50) - ex29
  have h52 : (0:ℝ) < x30 := by linear_combination h48 + h51 - ex30
  have h53 : (0:ℝ) < u4 := by linear_combination h10
  have h54 : (0:ℝ) < u10 := by linear_combination h22
  have h55 : (0:ℝ) < x31 := by linear_combination (mul_pos h53 h54) - ex31
  have h56 : (0:ℝ) < x32 := by linear_combination h52 + h55 - ex32
  have h57 : (0:ℝ) < u12 := by linear_combination h26
  have h58 : (0:ℝ) < u5 := by linear_combination h12
  have h59 : (0:ℝ) < u11 := by linear_combination h24
  have h60 : (0:ℝ) < x33 := by linear_combination (mul_pos h58 h59) - ex33
  have h61 : (0:ℝ) < x34 := by linear_combination h57 + h60 - ex34
  have h62 : (0:ℝ) < x35 := by linear_combination h56 + h61 - ex35
  have h63 : (0:ℝ) < x36 := by linear_combination -ex36
  have h64 : (0:ℝ) < x37 := by linear_combination (mul_pos h62 h63) - ex37
  have h65 : (0:ℝ) < x54 := rcp_pos ex54 h53
  have h66 : (0:ℝ) < x55 := by linear_combination (mul_pos h64 h65) - ex55
  have h67 : (0:ℝ) < x56 := by linear_combination (mul_pos h37 h66) - ex56
  have h68 : (0:ℝ) < x57 := rcp_pos ex57 h67
  have h69 : y0 < x57 := by linear_combination h68 + ey0
  exact h69

/-- positive stiffness 4 -/
def Fact4 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 4)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 4) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 82) (0:ℝ) (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 30 54 (.una .rcp 13) rfl rfl) (Graph.row wf s u 31 55 (.bin .mul 37 54) rfl rfl) (Graph.row wf s u 32 56 (.bin .mul 4 55) rfl rfl) (Graph.row wf s u 33 57 (.una .rcp 56) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 8 ⟨.ge, 4, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) (by norm_num)

theorem core5 (s5 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x58 x59 x60 x61 x62 x63 x82 y0 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex58 : x58 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex59 : x59 = (x35 * x58))
    (ex60 : x60 = u5⁻¹)
    (ex61 : x61 = (x59 * x60))
    (ex62 : x62 = (s5 * x61))
    (ex63 : x63 = x62⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g10 : x82 ≤ s5 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x63 := by
  have h0 : (0:ℝ) ≤ -1/8 + s5 := by linear_combination g10 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h37 : (0:ℝ) < s5 := by linear_combination h0
  have h38 : (0:ℝ) < u0 := by linear_combination h2
  have h39 : (0:ℝ) < u6 := by linear_combination h14
  have h40 : (0:ℝ) < x24 := by linear_combination (mul_pos h38 h39) - ex24
  have h41 : (0:ℝ) < u1 := by linear_combination h4
  have h42 : (0:ℝ) < u7 := by linear_combination h16
  have h43 : (0:ℝ) < x25 := by linear_combination (mul_pos h41 h42) - ex25
  have h44 : (0:ℝ) < x26 := by linear_combination h40 + h43 - ex26
  have h45 : (0:ℝ) < u2 := by linear_combination h6
  have h46 : (0:ℝ) < u8 := by linear_combination h18
  have h47 : (0:ℝ) < x27 := by linear_combination (mul_pos h45 h46) - ex27
  have h48 : (0:ℝ) < x28 := by linear_combination h44 + h47 - ex28
  have h49 : (0:ℝ) < u3 := by linear_combination h8
  have h50 : (0:ℝ) < u9 := by linear_combination h20
  have h51 : (0:ℝ) < x29 := by linear_combination (mul_pos h49 h50) - ex29
  have h52 : (0:ℝ) < x30 := by linear_combination h48 + h51 - ex30
  have h53 : (0:ℝ) < u4 := by linear_combination h10
  have h54 : (0:ℝ) < u10 := by linear_combination h22
  have h55 : (0:ℝ) < x31 := by linear_combination (mul_pos h53 h54) - ex31
  have h56 : (0:ℝ) < x32 := by linear_combination h52 + h55 - ex32
  have h57 : (0:ℝ) < u12 := by linear_combination h26
  have h58 : (0:ℝ) < u5 := by linear_combination h12
  have h59 : (0:ℝ) < u11 := by linear_combination h24
  have h60 : (0:ℝ) < x33 := by linear_combination (mul_pos h58 h59) - ex33
  have h61 : (0:ℝ) < x34 := by linear_combination h57 + h60 - ex34
  have h62 : (0:ℝ) < x35 := by linear_combination h56 + h61 - ex35
  have h63 : (0:ℝ) < x58 := by linear_combination -ex58
  have h64 : (0:ℝ) < x59 := by linear_combination (mul_pos h62 h63) - ex59
  have h65 : (0:ℝ) < x60 := rcp_pos ex60 h58
  have h66 : (0:ℝ) < x61 := by linear_combination (mul_pos h64 h65) - ex61
  have h67 : (0:ℝ) < x62 := by linear_combination (mul_pos h37 h66) - ex62
  have h68 : (0:ℝ) < x63 := rcp_pos ex63 h67
  have h69 : y0 < x63 := by linear_combination h68 + ey0
  exact h69

/-- positive stiffness 5 -/
def Fact5 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 5)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 5) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 82) (0:ℝ) (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 34 58 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 59 (.bin .mul 35 58) rfl rfl) (Graph.row wf s u 36 60 (.una .rcp 14) rfl rfl) (Graph.row wf s u 37 61 (.bin .mul 59 60) rfl rfl) (Graph.row wf s u 38 62 (.bin .mul 5 61) rfl rfl) (Graph.row wf s u 39 63 (.una .rcp 62) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 10 ⟨.ge, 5, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) (by norm_num)

theorem core6 (s6 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x64 x65 x66 x67 x68 x69 x82 y0 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex66 : x66 = (max x64 x65))
    (ex67 : x67 = (x37 + x66))
    (ex68 : x68 = (s6 * x67))
    (ex69 : x69 = x68⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g12 : x82 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x69 := by
  have h0 : (0:ℝ) ≤ -1/8 + s6 := by linear_combination g12 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h37 : (0:ℝ) ≤ x66 := by linear_combination ((le_max_right _ _).trans_eq ex66.symm) - ex65
  have h40 : (0:ℝ) < s6 := by linear_combination h0
  have h41 : (0:ℝ) < u0 := by linear_combination h2
  have h42 : (0:ℝ) < u6 := by linear_combination h14
  have h43 : (0:ℝ) < x24 := by linear_combination (mul_pos h41 h42) - ex24
  have h44 : (0:ℝ) < u1 := by linear_combination h4
  have h45 : (0:ℝ) < u7 := by linear_combination h16
  have h46 : (0:ℝ) < x25 := by linear_combination (mul_pos h44 h45) - ex25
  have h47 : (0:ℝ) < x26 := by linear_combination h43 + h46 - ex26
  have h48 : (0:ℝ) < u2 := by linear_combination h6
  have h49 : (0:ℝ) < u8 := by linear_combination h18
  have h50 : (0:ℝ) < x27 := by linear_combination (mul_pos h48 h49) - ex27
  have h51 : (0:ℝ) < x28 := by linear_combination h47 + h50 - ex28
  have h52 : (0:ℝ) < u3 := by linear_combination h8
  have h53 : (0:ℝ) < u9 := by linear_combination h20
  have h54 : (0:ℝ) < x29 := by linear_combination (mul_pos h52 h53) - ex29
  have h55 : (0:ℝ) < x30 := by linear_combination h51 + h54 - ex30
  have h56 : (0:ℝ) < u4 := by linear_combination h10
  have h57 : (0:ℝ) < u10 := by linear_combination h22
  have h58 : (0:ℝ) < x31 := by linear_combination (mul_pos h56 h57) - ex31
  have h59 : (0:ℝ) < x32 := by linear_combination h55 + h58 - ex32
  have h60 : (0:ℝ) < u12 := by linear_combination h26
  have h61 : (0:ℝ) < u5 := by linear_combination h12
  have h62 : (0:ℝ) < u11 := by linear_combination h24
  have h63 : (0:ℝ) < x33 := by linear_combination (mul_pos h61 h62) - ex33
  have h64 : (0:ℝ) < x34 := by linear_combination h60 + h63 - ex34
  have h65 : (0:ℝ) < x35 := by linear_combination h59 + h64 - ex35
  have h66 : (0:ℝ) < x36 := by linear_combination -ex36
  have h67 : (0:ℝ) < x37 := by linear_combination (mul_pos h65 h66) - ex37
  have h70 : (0:ℝ) < x67 := by linear_combination h67 + h37 - ex67
  have h71 : (0:ℝ) < x68 := by linear_combination (mul_pos h40 h70) - ex68
  have h72 : (0:ℝ) < x69 := rcp_pos ex69 h71
  have h73 : y0 < x69 := by linear_combination h72 + ey0
  exact h73

/-- positive stiffness 6 -/
def Fact6 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 6)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 82) (0:ℝ) (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 42 66 (.bin .max 64 65) rfl rfl) (Graph.row wf s u 43 67 (.bin .add 37 66) rfl rfl) (Graph.row wf s u 44 68 (.bin .mul 6 67) rfl rfl) (Graph.row wf s u 45 69 (.una .rcp 68) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 12 ⟨.ge, 6, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) (by norm_num)

theorem core7 (s7 u13 u14 x36 x65 x70 x71 x72 x73 x74 x75 x76 x82 y0 : ℝ)
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (u13 + u14))
    (ex71 : x71 = (x36 * x70))
    (ex73 : x73 = (max x72 x65))
    (ex74 : x74 = (x71 + x73))
    (ex75 : x75 = (s7 * x74))
    (ex76 : x76 = x75⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g14 : x82 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (g44 : x36 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g46 : x36 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x76 := by
  have h0 : (0:ℝ) ≤ -1/8 + s7 := by linear_combination g14 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u13 := by linear_combination g44 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u14 := by linear_combination g46 - ex36
  have h9 : (0:ℝ) ≤ x73 := by linear_combination ((le_max_right _ _).trans_eq ex73.symm) - ex65
  have h12 : (0:ℝ) < s7 := by linear_combination h0
  have h13 : (0:ℝ) < x36 := by linear_combination -ex36
  have h14 : (0:ℝ) < u13 := by linear_combination h2
  have h15 : (0:ℝ) < u14 := by linear_combination h4
  have h16 : (0:ℝ) < x70 := by linear_combination h14 + h15 - ex70
  have h17 : (0:ℝ) < x71 := by linear_combination (mul_pos h13 h16) - ex71
  have h20 : (0:ℝ) < x74 := by linear_combination h17 + h9 - ex74
  have h21 : (0:ℝ) < x75 := by linear_combination (mul_pos h12 h20) - ex75
  have h22 : (0:ℝ) < x76 := rcp_pos ex76 h21
  have h23 : y0 < x76 := by linear_combination h22 + ey0
  exact h23

/-- positive stiffness 7 -/
def Fact7 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 7)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 7) (g.valR s u 22) (g.valR s u 23) (g.valR s u 36) (g.valR s u 65) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 82) (0:ℝ) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 46 70 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 47 71 (.bin .mul 36 70) rfl rfl) (Graph.row wf s u 49 73 (.bin .max 72 65) rfl rfl) (Graph.row wf s u 50 74 (.bin .add 71 73) rfl rfl) (Graph.row wf s u 51 75 (.bin .mul 7 74) rfl rfl) (Graph.row wf s u 52 76 (.una .rcp 75) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 14 ⟨.ge, 7, 82⟩ rfl) (h.get 44 ⟨.ge, 22, 36⟩ rfl) (h.get 46 ⟨.ge, 23, 36⟩ rfl) (by norm_num)

theorem core8 (s8 u13 u14 x36 x65 x70 x71 x77 x78 x79 x80 x81 x82 y0 : ℝ)
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (u13 + u14))
    (ex71 : x71 = (x36 * x70))
    (ex78 : x78 = (max x77 x65))
    (ex79 : x79 = (x71 + x78))
    (ex80 : x80 = (s8 * x79))
    (ex81 : x81 = x80⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g16 : x82 ≤ s8 + ((0:ℕ):ℝ)/2^0)
    (g44 : x36 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g46 : x36 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x81 := by
  have h0 : (0:ℝ) ≤ -1/8 + s8 := by linear_combination g16 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u13 := by linear_combination g44 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u14 := by linear_combination g46 - ex36
  have h9 : (0:ℝ) ≤ x78 := by linear_combination ((le_max_right _ _).trans_eq ex78.symm) - ex65
  have h12 : (0:ℝ) < s8 := by linear_combination h0
  have h13 : (0:ℝ) < x36 := by linear_combination -ex36
  have h14 : (0:ℝ) < u13 := by linear_combination h2
  have h15 : (0:ℝ) < u14 := by linear_combination h4
  have h16 : (0:ℝ) < x70 := by linear_combination h14 + h15 - ex70
  have h17 : (0:ℝ) < x71 := by linear_combination (mul_pos h13 h16) - ex71
  have h20 : (0:ℝ) < x79 := by linear_combination h17 + h9 - ex79
  have h21 : (0:ℝ) < x80 := by linear_combination (mul_pos h12 h20) - ex80
  have h22 : (0:ℝ) < x81 := rcp_pos ex81 h21
  have h23 : y0 < x81 := by linear_combination h22 + ey0
  exact h23

/-- positive stiffness 8 -/
def Fact8 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 8)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  exact core8 (g.valR s u 8) (g.valR s u 22) (g.valR s u 23) (g.valR s u 36) (g.valR s u 65) (g.valR s u 70) (g.valR s u 71) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (0:ℝ) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 46 70 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 47 71 (.bin .mul 36 70) rfl rfl) (Graph.row wf s u 54 78 (.bin .max 77 65) rfl rfl) (Graph.row wf s u 55 79 (.bin .add 71 78) rfl rfl) (Graph.row wf s u 56 80 (.bin .mul 8 79) rfl rfl) (Graph.row wf s u 57 81 (.una .rcp 80) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 16 ⟨.ge, 8, 82⟩ rfl) (h.get 44 ⟨.ge, 22, 36⟩ rfl) (h.get 46 ⟨.ge, 23, 36⟩ rfl) (by norm_num)

theorem core9 (s0 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x82 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex38 : x38 = u0⁻¹)
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s0 * x39))
    (ex41 : x41 = x40⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x82 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u6))
    (ey1 : y1 = (u1 * u7))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u2 * u8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u3 * u9))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (u4 * u10))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (u5 * u11))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (u12 + y10))
    (ey12 : y12 = (s0 * x41))
    (ey13 : y13 = (y11 * y12))
    (ey14 : y14 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey15 : y15 = (u0 * y14))
    : y13 = y15 := by
  have h0 : (0:ℝ) ≤ -1/8 + s0 := by linear_combination g0 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h28 : x26 = u0*u6 + u1*u7 := by linear_combination ex26 + ex24 + ex25
  have h29 : x28 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ex28 + h28 + ex27
  have h30 : x30 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ex30 + h29 + ex29
  have h31 : x32 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ex32 + h30 + ex31
  have h32 : x34 = u11*u5 + u12 := by linear_combination ex34 + ex33
  have h33 : x35 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ex35 + h31 + h32
  have h34 : x37 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 := by linear_combination ex37 + (x36)*h33 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ex36
  have h35 : x39 = 1/4*u0*u6*x38 + 1/4*u1*u7*x38 + 1/4*u10*u4*x38 + 1/4*u11*u5*x38 + 1/4*u12*x38 + 1/4*u2*u8*x38 + 1/4*u3*u9*x38 := by linear_combination ex39 + (x38)*h34
  have h36 : x40 = 1/4*s0*u0*u6*x38 + 1/4*s0*u1*u7*x38 + 1/4*s0*u10*u4*x38 + 1/4*s0*u11*u5*x38 + 1/4*s0*u12*x38 + 1/4*s0*u2*u8*x38 + 1/4*s0*u3*u9*x38 := by linear_combination ex40 + (s0)*h35
  have h37 : y2 = u0*u6 + u1*u7 := by linear_combination ey2 + ey0 + ey1
  have h38 : y4 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ey4 + h37 + ey3
  have h39 : y6 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ey6 + h38 + ey5
  have h40 : y8 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ey8 + h39 + ey7
  have h41 : y10 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u2*u8 + u3*u9 := by linear_combination ey10 + h40 + ey9
  have h42 : y11 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ey11 + h41
  have h43 : y13 = s0*u0*u6*x41 + s0*u1*u7*x41 + s0*u10*u4*x41 + s0*u11*u5*x41 + s0*u12*x41 + s0*u2*u8*x41 + s0*u3*u9*x41 := by linear_combination ey13 + (y12)*h42 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ey12
  have h44 : y15 = 4*u0 := by linear_combination ey15 + (u0)*ey14
  have h45 : (0:ℝ) < s0 := by linear_combination h0
  have h46 : (0:ℝ) < u0 := by linear_combination h2
  have h47 : (0:ℝ) < u6 := by linear_combination h14
  have h48 : (0:ℝ) < x24 := by linear_combination (mul_pos h46 h47) - ex24
  have h49 : (0:ℝ) < u1 := by linear_combination h4
  have h50 : (0:ℝ) < u7 := by linear_combination h16
  have h51 : (0:ℝ) < x25 := by linear_combination (mul_pos h49 h50) - ex25
  have h52 : (0:ℝ) < x26 := by linear_combination h48 + h51 - ex26
  have h53 : (0:ℝ) < u2 := by linear_combination h6
  have h54 : (0:ℝ) < u8 := by linear_combination h18
  have h55 : (0:ℝ) < x27 := by linear_combination (mul_pos h53 h54) - ex27
  have h56 : (0:ℝ) < x28 := by linear_combination h52 + h55 - ex28
  have h57 : (0:ℝ) < u3 := by linear_combination h8
  have h58 : (0:ℝ) < u9 := by linear_combination h20
  have h59 : (0:ℝ) < x29 := by linear_combination (mul_pos h57 h58) - ex29
  have h60 : (0:ℝ) < x30 := by linear_combination h56 + h59 - ex30
  have h61 : (0:ℝ) < u4 := by linear_combination h10
  have h62 : (0:ℝ) < u10 := by linear_combination h22
  have h63 : (0:ℝ) < x31 := by linear_combination (mul_pos h61 h62) - ex31
  have h64 : (0:ℝ) < x32 := by linear_combination h60 + h63 - ex32
  have h65 : (0:ℝ) < u12 := by linear_combination h26
  have h66 : (0:ℝ) < u5 := by linear_combination h12
  have h67 : (0:ℝ) < u11 := by linear_combination h24
  have h68 : (0:ℝ) < x33 := by linear_combination (mul_pos h66 h67) - ex33
  have h69 : (0:ℝ) < x34 := by linear_combination h65 + h68 - ex34
  have h70 : (0:ℝ) < x35 := by linear_combination h64 + h69 - ex35
  have h71 : (0:ℝ) < x36 := by linear_combination -ex36
  have h72 : (0:ℝ) < x37 := by linear_combination (mul_pos h70 h71) - ex37
  have h73 : (0:ℝ) < x38 := rcp_pos ex38 h46
  have h74 : (0:ℝ) < x39 := by linear_combination (mul_pos h72 h73) - ex39
  have h75 : (0:ℝ) < x40 := by linear_combination (mul_pos h45 h74) - ex40
  have h76 : (0:ℝ) < 1/4*s0*u0*u6*x38 + 1/4*s0*u1*u7*x38 + 1/4*s0*u10*u4*x38 + 1/4*s0*u11*u5*x38 + 1/4*s0*u12*x38 + 1/4*s0*u2*u8*x38 + 1/4*s0*u3*u9*x38 := by linear_combination h75 + h36
  have h77 : (1/4*s0*u0*u6*x38 + 1/4*s0*u1*u7*x38 + 1/4*s0*u10*u4*x38 + 1/4*s0*u11*u5*x38 + 1/4*s0*u12*x38 + 1/4*s0*u2*u8*x38 + 1/4*s0*u3*u9*x38)*x41 = 1 := by linear_combination (rcp_rel ex41 h75.ne') + (-x41)*h36
  have h78 : (u0)*x38 = 1 := by linear_combination (rcp_rel ex38 h46.ne')
  have h79 : 1 - u0*x38 = 0 := zero_of_mul (pow_pos h46 1).ne' (by linear_combination ((-u0)*(u0)^(0:ℕ)*(((u0)*x38)^(0:ℕ)))*h78)
  have h80 : u0 - u0^(2:ℕ)*x38 = 0 := zero_of_mul (pow_pos h46 1).ne' (by linear_combination ((-u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x38)^(0:ℕ)))*h78)
  have h81 : -s0*u0*u1*u7*x38 - s0*u0*u10*u4*x38 - s0*u0*u11*u5*x38 - s0*u0*u12*x38 - s0*u0*u2*u8*x38 - s0*u0*u3*u9*x38 + s0*u0*u6 - s0*u0^(2:ℕ)*u6*x38 + s0*u1*u7 + s0*u10*u4 + s0*u11*u5 + s0*u12 + s0*u2*u8 + s0*u3*u9 = 0 := by linear_combination (s0*u1*u7 + s0*u10*u4 + s0*u11*u5 + s0*u12 + s0*u2*u8 + s0*u3*u9)*h79 + (s0*u6)*h80
  have h82 : s0*u0*u6*x41 + s0*u1*u7*x41 + s0*u10*u4*x41 + s0*u11*u5*x41 + s0*u12*x41 + s0*u2*u8*x41 + s0*u3*u9*x41 - 4*u0 = 0 := zero_of_mul (pow_pos h76 1).ne' (by linear_combination h81 + ((s0*u0*u6 + s0*u1*u7 + s0*u10*u4 + s0*u11*u5 + s0*u12 + s0*u2*u8 + s0*u3*u9)*(1/4*s0*u0*u6*x38 + 1/4*s0*u1*u7*x38 + 1/4*s0*u10*u4*x38 + 1/4*s0*u11*u5*x38 + 1/4*s0*u12*x38 + 1/4*s0*u2*u8*x38 + 1/4*s0*u3*u9*x38)^(0:ℕ)*(((1/4*s0*u0*u6*x38 + 1/4*s0*u1*u7*x38 + 1/4*s0*u10*u4*x38 + 1/4*s0*u11*u5*x38 + 1/4*s0*u12*x38 + 1/4*s0*u2*u8*x38 + 1/4*s0*u3*u9*x38)*x41)^(0:ℕ)))*h77)
  have h83 : y13 = y15 := by linear_combination h43 - h44 + h82
  exact h83

/-- weighted balance 0 -/
def Fact9 (s u n : Nat → ℝ) : Prop := (((u 12) + (((((((u 0) * (u 6)) + ((u 1) * (u 7))) + ((u 2) * (u 8))) + ((u 3) * (u 9))) + ((u 4) * (u 10))) + ((u 5) * (u 11)))) * ((s 0) * (n 0))) = ((u 0) * (4:ℝ))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 12 21 rfl rfl), ← (Graph.input wf s u 0 9 rfl rfl), ← (Graph.input wf s u 6 15 rfl rfl), ← (Graph.input wf s u 1 10 rfl rfl), ← (Graph.input wf s u 7 16 rfl rfl), ← (Graph.input wf s u 2 11 rfl rfl), ← (Graph.input wf s u 8 17 rfl rfl), ← (Graph.input wf s u 3 12 rfl rfl), ← (Graph.input wf s u 9 18 rfl rfl), ← (Graph.input wf s u 4 13 rfl rfl), ← (Graph.input wf s u 10 19 rfl rfl), ← (Graph.input wf s u 5 14 rfl rfl), ← (Graph.input wf s u 11 20 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core9 (g.valR s u 0) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 82) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (4:ℝ) _ (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 14 38 (.una .rcp 9) rfl rfl) (Graph.row wf s u 15 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 16 40 (.bin .mul 0 39) rfl rfl) (Graph.row wf s u 17 41 (.una .rcp 40) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 0 ⟨.ge, 0, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl

theorem core10 (s1 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x42 x43 x44 x45 x82 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex42 : x42 = u1⁻¹)
    (ex43 : x43 = (x37 * x42))
    (ex44 : x44 = (s1 * x43))
    (ex45 : x45 = x44⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g2 : x82 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u6))
    (ey1 : y1 = (u1 * u7))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u2 * u8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u3 * u9))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (u4 * u10))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (u5 * u11))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (u12 + y10))
    (ey12 : y12 = (s1 * x45))
    (ey13 : y13 = (y11 * y12))
    (ey14 : y14 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey15 : y15 = (u1 * y14))
    : y13 = y15 := by
  have h0 : (0:ℝ) ≤ -1/8 + s1 := by linear_combination g2 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h28 : x26 = u0*u6 + u1*u7 := by linear_combination ex26 + ex24 + ex25
  have h29 : x28 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ex28 + h28 + ex27
  have h30 : x30 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ex30 + h29 + ex29
  have h31 : x32 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ex32 + h30 + ex31
  have h32 : x34 = u11*u5 + u12 := by linear_combination ex34 + ex33
  have h33 : x35 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ex35 + h31 + h32
  have h34 : x37 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 := by linear_combination ex37 + (x36)*h33 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ex36
  have h35 : x43 = 1/4*u0*u6*x42 + 1/4*u1*u7*x42 + 1/4*u10*u4*x42 + 1/4*u11*u5*x42 + 1/4*u12*x42 + 1/4*u2*u8*x42 + 1/4*u3*u9*x42 := by linear_combination ex43 + (x42)*h34
  have h36 : x44 = 1/4*s1*u0*u6*x42 + 1/4*s1*u1*u7*x42 + 1/4*s1*u10*u4*x42 + 1/4*s1*u11*u5*x42 + 1/4*s1*u12*x42 + 1/4*s1*u2*u8*x42 + 1/4*s1*u3*u9*x42 := by linear_combination ex44 + (s1)*h35
  have h37 : y2 = u0*u6 + u1*u7 := by linear_combination ey2 + ey0 + ey1
  have h38 : y4 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ey4 + h37 + ey3
  have h39 : y6 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ey6 + h38 + ey5
  have h40 : y8 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ey8 + h39 + ey7
  have h41 : y10 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u2*u8 + u3*u9 := by linear_combination ey10 + h40 + ey9
  have h42 : y11 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ey11 + h41
  have h43 : y13 = s1*u0*u6*x45 + s1*u1*u7*x45 + s1*u10*u4*x45 + s1*u11*u5*x45 + s1*u12*x45 + s1*u2*u8*x45 + s1*u3*u9*x45 := by linear_combination ey13 + (y12)*h42 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ey12
  have h44 : y15 = 4*u1 := by linear_combination ey15 + (u1)*ey14
  have h45 : (0:ℝ) < s1 := by linear_combination h0
  have h46 : (0:ℝ) < u0 := by linear_combination h2
  have h47 : (0:ℝ) < u6 := by linear_combination h14
  have h48 : (0:ℝ) < x24 := by linear_combination (mul_pos h46 h47) - ex24
  have h49 : (0:ℝ) < u1 := by linear_combination h4
  have h50 : (0:ℝ) < u7 := by linear_combination h16
  have h51 : (0:ℝ) < x25 := by linear_combination (mul_pos h49 h50) - ex25
  have h52 : (0:ℝ) < x26 := by linear_combination h48 + h51 - ex26
  have h53 : (0:ℝ) < u2 := by linear_combination h6
  have h54 : (0:ℝ) < u8 := by linear_combination h18
  have h55 : (0:ℝ) < x27 := by linear_combination (mul_pos h53 h54) - ex27
  have h56 : (0:ℝ) < x28 := by linear_combination h52 + h55 - ex28
  have h57 : (0:ℝ) < u3 := by linear_combination h8
  have h58 : (0:ℝ) < u9 := by linear_combination h20
  have h59 : (0:ℝ) < x29 := by linear_combination (mul_pos h57 h58) - ex29
  have h60 : (0:ℝ) < x30 := by linear_combination h56 + h59 - ex30
  have h61 : (0:ℝ) < u4 := by linear_combination h10
  have h62 : (0:ℝ) < u10 := by linear_combination h22
  have h63 : (0:ℝ) < x31 := by linear_combination (mul_pos h61 h62) - ex31
  have h64 : (0:ℝ) < x32 := by linear_combination h60 + h63 - ex32
  have h65 : (0:ℝ) < u12 := by linear_combination h26
  have h66 : (0:ℝ) < u5 := by linear_combination h12
  have h67 : (0:ℝ) < u11 := by linear_combination h24
  have h68 : (0:ℝ) < x33 := by linear_combination (mul_pos h66 h67) - ex33
  have h69 : (0:ℝ) < x34 := by linear_combination h65 + h68 - ex34
  have h70 : (0:ℝ) < x35 := by linear_combination h64 + h69 - ex35
  have h71 : (0:ℝ) < x36 := by linear_combination -ex36
  have h72 : (0:ℝ) < x37 := by linear_combination (mul_pos h70 h71) - ex37
  have h73 : (0:ℝ) < x42 := rcp_pos ex42 h49
  have h74 : (0:ℝ) < x43 := by linear_combination (mul_pos h72 h73) - ex43
  have h75 : (0:ℝ) < x44 := by linear_combination (mul_pos h45 h74) - ex44
  have h76 : (0:ℝ) < 1/4*s1*u0*u6*x42 + 1/4*s1*u1*u7*x42 + 1/4*s1*u10*u4*x42 + 1/4*s1*u11*u5*x42 + 1/4*s1*u12*x42 + 1/4*s1*u2*u8*x42 + 1/4*s1*u3*u9*x42 := by linear_combination h75 + h36
  have h77 : (1/4*s1*u0*u6*x42 + 1/4*s1*u1*u7*x42 + 1/4*s1*u10*u4*x42 + 1/4*s1*u11*u5*x42 + 1/4*s1*u12*x42 + 1/4*s1*u2*u8*x42 + 1/4*s1*u3*u9*x42)*x45 = 1 := by linear_combination (rcp_rel ex45 h75.ne') + (-x45)*h36
  have h78 : (u1)*x42 = 1 := by linear_combination (rcp_rel ex42 h49.ne')
  have h79 : 1 - u1*x42 = 0 := zero_of_mul (pow_pos h49 1).ne' (by linear_combination ((-u1)*(u1)^(0:ℕ)*(((u1)*x42)^(0:ℕ)))*h78)
  have h80 : u1 - u1^(2:ℕ)*x42 = 0 := zero_of_mul (pow_pos h49 1).ne' (by linear_combination ((-u1^(2:ℕ))*(u1)^(0:ℕ)*(((u1)*x42)^(0:ℕ)))*h78)
  have h81 : -s1*u0*u1*u6*x42 + s1*u0*u6 - s1*u1*u10*u4*x42 - s1*u1*u11*u5*x42 - s1*u1*u12*x42 - s1*u1*u2*u8*x42 - s1*u1*u3*u9*x42 + s1*u1*u7 - s1*u1^(2:ℕ)*u7*x42 + s1*u10*u4 + s1*u11*u5 + s1*u12 + s1*u2*u8 + s1*u3*u9 = 0 := by linear_combination (s1*u0*u6 + s1*u10*u4 + s1*u11*u5 + s1*u12 + s1*u2*u8 + s1*u3*u9)*h79 + (s1*u7)*h80
  have h82 : s1*u0*u6*x45 + s1*u1*u7*x45 + s1*u10*u4*x45 + s1*u11*u5*x45 + s1*u12*x45 + s1*u2*u8*x45 + s1*u3*u9*x45 - 4*u1 = 0 := zero_of_mul (pow_pos h76 1).ne' (by linear_combination h81 + ((s1*u0*u6 + s1*u1*u7 + s1*u10*u4 + s1*u11*u5 + s1*u12 + s1*u2*u8 + s1*u3*u9)*(1/4*s1*u0*u6*x42 + 1/4*s1*u1*u7*x42 + 1/4*s1*u10*u4*x42 + 1/4*s1*u11*u5*x42 + 1/4*s1*u12*x42 + 1/4*s1*u2*u8*x42 + 1/4*s1*u3*u9*x42)^(0:ℕ)*(((1/4*s1*u0*u6*x42 + 1/4*s1*u1*u7*x42 + 1/4*s1*u10*u4*x42 + 1/4*s1*u11*u5*x42 + 1/4*s1*u12*x42 + 1/4*s1*u2*u8*x42 + 1/4*s1*u3*u9*x42)*x45)^(0:ℕ)))*h77)
  have h83 : y13 = y15 := by linear_combination h43 - h44 + h82
  exact h83

/-- weighted balance 1 -/
def Fact10 (s u n : Nat → ℝ) : Prop := (((u 12) + (((((((u 0) * (u 6)) + ((u 1) * (u 7))) + ((u 2) * (u 8))) + ((u 3) * (u 9))) + ((u 4) * (u 10))) + ((u 5) * (u 11)))) * ((s 1) * (n 1))) = ((u 1) * (4:ℝ))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.input wf s u 12 21 rfl rfl), ← (Graph.input wf s u 0 9 rfl rfl), ← (Graph.input wf s u 6 15 rfl rfl), ← (Graph.input wf s u 1 10 rfl rfl), ← (Graph.input wf s u 7 16 rfl rfl), ← (Graph.input wf s u 2 11 rfl rfl), ← (Graph.input wf s u 8 17 rfl rfl), ← (Graph.input wf s u 3 12 rfl rfl), ← (Graph.input wf s u 9 18 rfl rfl), ← (Graph.input wf s u 4 13 rfl rfl), ← (Graph.input wf s u 10 19 rfl rfl), ← (Graph.input wf s u 5 14 rfl rfl), ← (Graph.input wf s u 11 20 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core10 (g.valR s u 1) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 82) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (4:ℝ) _ (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 18 42 (.una .rcp 10) rfl rfl) (Graph.row wf s u 19 43 (.bin .mul 37 42) rfl rfl) (Graph.row wf s u 20 44 (.bin .mul 1 43) rfl rfl) (Graph.row wf s u 21 45 (.una .rcp 44) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 2 ⟨.ge, 1, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl

theorem core11 (s2 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x46 x47 x48 x49 x82 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex46 : x46 = u2⁻¹)
    (ex47 : x47 = (x37 * x46))
    (ex48 : x48 = (s2 * x47))
    (ex49 : x49 = x48⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g4 : x82 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u6))
    (ey1 : y1 = (u1 * u7))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u2 * u8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u3 * u9))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (u4 * u10))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (u5 * u11))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (u12 + y10))
    (ey12 : y12 = (s2 * x49))
    (ey13 : y13 = (y11 * y12))
    (ey14 : y14 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey15 : y15 = (u2 * y14))
    : y13 = y15 := by
  have h0 : (0:ℝ) ≤ -1/8 + s2 := by linear_combination g4 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h28 : x26 = u0*u6 + u1*u7 := by linear_combination ex26 + ex24 + ex25
  have h29 : x28 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ex28 + h28 + ex27
  have h30 : x30 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ex30 + h29 + ex29
  have h31 : x32 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ex32 + h30 + ex31
  have h32 : x34 = u11*u5 + u12 := by linear_combination ex34 + ex33
  have h33 : x35 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ex35 + h31 + h32
  have h34 : x37 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 := by linear_combination ex37 + (x36)*h33 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ex36
  have h35 : x47 = 1/4*u0*u6*x46 + 1/4*u1*u7*x46 + 1/4*u10*u4*x46 + 1/4*u11*u5*x46 + 1/4*u12*x46 + 1/4*u2*u8*x46 + 1/4*u3*u9*x46 := by linear_combination ex47 + (x46)*h34
  have h36 : x48 = 1/4*s2*u0*u6*x46 + 1/4*s2*u1*u7*x46 + 1/4*s2*u10*u4*x46 + 1/4*s2*u11*u5*x46 + 1/4*s2*u12*x46 + 1/4*s2*u2*u8*x46 + 1/4*s2*u3*u9*x46 := by linear_combination ex48 + (s2)*h35
  have h37 : y2 = u0*u6 + u1*u7 := by linear_combination ey2 + ey0 + ey1
  have h38 : y4 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ey4 + h37 + ey3
  have h39 : y6 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ey6 + h38 + ey5
  have h40 : y8 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ey8 + h39 + ey7
  have h41 : y10 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u2*u8 + u3*u9 := by linear_combination ey10 + h40 + ey9
  have h42 : y11 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ey11 + h41
  have h43 : y13 = s2*u0*u6*x49 + s2*u1*u7*x49 + s2*u10*u4*x49 + s2*u11*u5*x49 + s2*u12*x49 + s2*u2*u8*x49 + s2*u3*u9*x49 := by linear_combination ey13 + (y12)*h42 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ey12
  have h44 : y15 = 4*u2 := by linear_combination ey15 + (u2)*ey14
  have h45 : (0:ℝ) < s2 := by linear_combination h0
  have h46 : (0:ℝ) < u0 := by linear_combination h2
  have h47 : (0:ℝ) < u6 := by linear_combination h14
  have h48 : (0:ℝ) < x24 := by linear_combination (mul_pos h46 h47) - ex24
  have h49 : (0:ℝ) < u1 := by linear_combination h4
  have h50 : (0:ℝ) < u7 := by linear_combination h16
  have h51 : (0:ℝ) < x25 := by linear_combination (mul_pos h49 h50) - ex25
  have h52 : (0:ℝ) < x26 := by linear_combination h48 + h51 - ex26
  have h53 : (0:ℝ) < u2 := by linear_combination h6
  have h54 : (0:ℝ) < u8 := by linear_combination h18
  have h55 : (0:ℝ) < x27 := by linear_combination (mul_pos h53 h54) - ex27
  have h56 : (0:ℝ) < x28 := by linear_combination h52 + h55 - ex28
  have h57 : (0:ℝ) < u3 := by linear_combination h8
  have h58 : (0:ℝ) < u9 := by linear_combination h20
  have h59 : (0:ℝ) < x29 := by linear_combination (mul_pos h57 h58) - ex29
  have h60 : (0:ℝ) < x30 := by linear_combination h56 + h59 - ex30
  have h61 : (0:ℝ) < u4 := by linear_combination h10
  have h62 : (0:ℝ) < u10 := by linear_combination h22
  have h63 : (0:ℝ) < x31 := by linear_combination (mul_pos h61 h62) - ex31
  have h64 : (0:ℝ) < x32 := by linear_combination h60 + h63 - ex32
  have h65 : (0:ℝ) < u12 := by linear_combination h26
  have h66 : (0:ℝ) < u5 := by linear_combination h12
  have h67 : (0:ℝ) < u11 := by linear_combination h24
  have h68 : (0:ℝ) < x33 := by linear_combination (mul_pos h66 h67) - ex33
  have h69 : (0:ℝ) < x34 := by linear_combination h65 + h68 - ex34
  have h70 : (0:ℝ) < x35 := by linear_combination h64 + h69 - ex35
  have h71 : (0:ℝ) < x36 := by linear_combination -ex36
  have h72 : (0:ℝ) < x37 := by linear_combination (mul_pos h70 h71) - ex37
  have h73 : (0:ℝ) < x46 := rcp_pos ex46 h53
  have h74 : (0:ℝ) < x47 := by linear_combination (mul_pos h72 h73) - ex47
  have h75 : (0:ℝ) < x48 := by linear_combination (mul_pos h45 h74) - ex48
  have h76 : (0:ℝ) < 1/4*s2*u0*u6*x46 + 1/4*s2*u1*u7*x46 + 1/4*s2*u10*u4*x46 + 1/4*s2*u11*u5*x46 + 1/4*s2*u12*x46 + 1/4*s2*u2*u8*x46 + 1/4*s2*u3*u9*x46 := by linear_combination h75 + h36
  have h77 : (1/4*s2*u0*u6*x46 + 1/4*s2*u1*u7*x46 + 1/4*s2*u10*u4*x46 + 1/4*s2*u11*u5*x46 + 1/4*s2*u12*x46 + 1/4*s2*u2*u8*x46 + 1/4*s2*u3*u9*x46)*x49 = 1 := by linear_combination (rcp_rel ex49 h75.ne') + (-x49)*h36
  have h78 : (u2)*x46 = 1 := by linear_combination (rcp_rel ex46 h53.ne')
  have h79 : 1 - u2*x46 = 0 := zero_of_mul (pow_pos h53 1).ne' (by linear_combination ((-u2)*(u2)^(0:ℕ)*(((u2)*x46)^(0:ℕ)))*h78)
  have h80 : u2 - u2^(2:ℕ)*x46 = 0 := zero_of_mul (pow_pos h53 1).ne' (by linear_combination ((-u2^(2:ℕ))*(u2)^(0:ℕ)*(((u2)*x46)^(0:ℕ)))*h78)
  have h81 : -s2*u0*u2*u6*x46 + s2*u0*u6 - s2*u1*u2*u7*x46 + s2*u1*u7 - s2*u10*u2*u4*x46 + s2*u10*u4 - s2*u11*u2*u5*x46 + s2*u11*u5 + s2*u12 - s2*u12*u2*x46 - s2*u2*u3*u9*x46 + s2*u2*u8 - s2*u2^(2:ℕ)*u8*x46 + s2*u3*u9 = 0 := by linear_combination (s2*u0*u6 + s2*u1*u7 + s2*u10*u4 + s2*u11*u5 + s2*u12 + s2*u3*u9)*h79 + (s2*u8)*h80
  have h82 : s2*u0*u6*x49 + s2*u1*u7*x49 + s2*u10*u4*x49 + s2*u11*u5*x49 + s2*u12*x49 + s2*u2*u8*x49 + s2*u3*u9*x49 - 4*u2 = 0 := zero_of_mul (pow_pos h76 1).ne' (by linear_combination h81 + ((s2*u0*u6 + s2*u1*u7 + s2*u10*u4 + s2*u11*u5 + s2*u12 + s2*u2*u8 + s2*u3*u9)*(1/4*s2*u0*u6*x46 + 1/4*s2*u1*u7*x46 + 1/4*s2*u10*u4*x46 + 1/4*s2*u11*u5*x46 + 1/4*s2*u12*x46 + 1/4*s2*u2*u8*x46 + 1/4*s2*u3*u9*x46)^(0:ℕ)*(((1/4*s2*u0*u6*x46 + 1/4*s2*u1*u7*x46 + 1/4*s2*u10*u4*x46 + 1/4*s2*u11*u5*x46 + 1/4*s2*u12*x46 + 1/4*s2*u2*u8*x46 + 1/4*s2*u3*u9*x46)*x49)^(0:ℕ)))*h77)
  have h83 : y13 = y15 := by linear_combination h43 - h44 + h82
  exact h83

/-- weighted balance 2 -/
def Fact11 (s u n : Nat → ℝ) : Prop := (((u 12) + (((((((u 0) * (u 6)) + ((u 1) * (u 7))) + ((u 2) * (u 8))) + ((u 3) * (u 9))) + ((u 4) * (u 10))) + ((u 5) * (u 11)))) * ((s 2) * (n 2))) = ((u 2) * (4:ℝ))

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.input wf s u 12 21 rfl rfl), ← (Graph.input wf s u 0 9 rfl rfl), ← (Graph.input wf s u 6 15 rfl rfl), ← (Graph.input wf s u 1 10 rfl rfl), ← (Graph.input wf s u 7 16 rfl rfl), ← (Graph.input wf s u 2 11 rfl rfl), ← (Graph.input wf s u 8 17 rfl rfl), ← (Graph.input wf s u 3 12 rfl rfl), ← (Graph.input wf s u 9 18 rfl rfl), ← (Graph.input wf s u 4 13 rfl rfl), ← (Graph.input wf s u 10 19 rfl rfl), ← (Graph.input wf s u 5 14 rfl rfl), ← (Graph.input wf s u 11 20 rfl rfl), ← (Graph.state wf s u 2 rfl)]
  exact core11 (g.valR s u 2) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 82) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (4:ℝ) _ (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 22 46 (.una .rcp 11) rfl rfl) (Graph.row wf s u 23 47 (.bin .mul 37 46) rfl rfl) (Graph.row wf s u 24 48 (.bin .mul 2 47) rfl rfl) (Graph.row wf s u 25 49 (.una .rcp 48) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 4 ⟨.ge, 2, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl

theorem core12 (s3 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x50 x51 x52 x53 x82 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex50 : x50 = u3⁻¹)
    (ex51 : x51 = (x37 * x50))
    (ex52 : x52 = (s3 * x51))
    (ex53 : x53 = x52⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g6 : x82 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u6))
    (ey1 : y1 = (u1 * u7))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u2 * u8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u3 * u9))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (u4 * u10))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (u5 * u11))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (u12 + y10))
    (ey12 : y12 = (s3 * x53))
    (ey13 : y13 = (y11 * y12))
    (ey14 : y14 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey15 : y15 = (u3 * y14))
    : y13 = y15 := by
  have h0 : (0:ℝ) ≤ -1/8 + s3 := by linear_combination g6 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h28 : x26 = u0*u6 + u1*u7 := by linear_combination ex26 + ex24 + ex25
  have h29 : x28 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ex28 + h28 + ex27
  have h30 : x30 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ex30 + h29 + ex29
  have h31 : x32 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ex32 + h30 + ex31
  have h32 : x34 = u11*u5 + u12 := by linear_combination ex34 + ex33
  have h33 : x35 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ex35 + h31 + h32
  have h34 : x37 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 := by linear_combination ex37 + (x36)*h33 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ex36
  have h35 : x51 = 1/4*u0*u6*x50 + 1/4*u1*u7*x50 + 1/4*u10*u4*x50 + 1/4*u11*u5*x50 + 1/4*u12*x50 + 1/4*u2*u8*x50 + 1/4*u3*u9*x50 := by linear_combination ex51 + (x50)*h34
  have h36 : x52 = 1/4*s3*u0*u6*x50 + 1/4*s3*u1*u7*x50 + 1/4*s3*u10*u4*x50 + 1/4*s3*u11*u5*x50 + 1/4*s3*u12*x50 + 1/4*s3*u2*u8*x50 + 1/4*s3*u3*u9*x50 := by linear_combination ex52 + (s3)*h35
  have h37 : y2 = u0*u6 + u1*u7 := by linear_combination ey2 + ey0 + ey1
  have h38 : y4 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ey4 + h37 + ey3
  have h39 : y6 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ey6 + h38 + ey5
  have h40 : y8 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ey8 + h39 + ey7
  have h41 : y10 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u2*u8 + u3*u9 := by linear_combination ey10 + h40 + ey9
  have h42 : y11 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ey11 + h41
  have h43 : y13 = s3*u0*u6*x53 + s3*u1*u7*x53 + s3*u10*u4*x53 + s3*u11*u5*x53 + s3*u12*x53 + s3*u2*u8*x53 + s3*u3*u9*x53 := by linear_combination ey13 + (y12)*h42 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ey12
  have h44 : y15 = 4*u3 := by linear_combination ey15 + (u3)*ey14
  have h45 : (0:ℝ) < s3 := by linear_combination h0
  have h46 : (0:ℝ) < u0 := by linear_combination h2
  have h47 : (0:ℝ) < u6 := by linear_combination h14
  have h48 : (0:ℝ) < x24 := by linear_combination (mul_pos h46 h47) - ex24
  have h49 : (0:ℝ) < u1 := by linear_combination h4
  have h50 : (0:ℝ) < u7 := by linear_combination h16
  have h51 : (0:ℝ) < x25 := by linear_combination (mul_pos h49 h50) - ex25
  have h52 : (0:ℝ) < x26 := by linear_combination h48 + h51 - ex26
  have h53 : (0:ℝ) < u2 := by linear_combination h6
  have h54 : (0:ℝ) < u8 := by linear_combination h18
  have h55 : (0:ℝ) < x27 := by linear_combination (mul_pos h53 h54) - ex27
  have h56 : (0:ℝ) < x28 := by linear_combination h52 + h55 - ex28
  have h57 : (0:ℝ) < u3 := by linear_combination h8
  have h58 : (0:ℝ) < u9 := by linear_combination h20
  have h59 : (0:ℝ) < x29 := by linear_combination (mul_pos h57 h58) - ex29
  have h60 : (0:ℝ) < x30 := by linear_combination h56 + h59 - ex30
  have h61 : (0:ℝ) < u4 := by linear_combination h10
  have h62 : (0:ℝ) < u10 := by linear_combination h22
  have h63 : (0:ℝ) < x31 := by linear_combination (mul_pos h61 h62) - ex31
  have h64 : (0:ℝ) < x32 := by linear_combination h60 + h63 - ex32
  have h65 : (0:ℝ) < u12 := by linear_combination h26
  have h66 : (0:ℝ) < u5 := by linear_combination h12
  have h67 : (0:ℝ) < u11 := by linear_combination h24
  have h68 : (0:ℝ) < x33 := by linear_combination (mul_pos h66 h67) - ex33
  have h69 : (0:ℝ) < x34 := by linear_combination h65 + h68 - ex34
  have h70 : (0:ℝ) < x35 := by linear_combination h64 + h69 - ex35
  have h71 : (0:ℝ) < x36 := by linear_combination -ex36
  have h72 : (0:ℝ) < x37 := by linear_combination (mul_pos h70 h71) - ex37
  have h73 : (0:ℝ) < x50 := rcp_pos ex50 h57
  have h74 : (0:ℝ) < x51 := by linear_combination (mul_pos h72 h73) - ex51
  have h75 : (0:ℝ) < x52 := by linear_combination (mul_pos h45 h74) - ex52
  have h76 : (0:ℝ) < 1/4*s3*u0*u6*x50 + 1/4*s3*u1*u7*x50 + 1/4*s3*u10*u4*x50 + 1/4*s3*u11*u5*x50 + 1/4*s3*u12*x50 + 1/4*s3*u2*u8*x50 + 1/4*s3*u3*u9*x50 := by linear_combination h75 + h36
  have h77 : (1/4*s3*u0*u6*x50 + 1/4*s3*u1*u7*x50 + 1/4*s3*u10*u4*x50 + 1/4*s3*u11*u5*x50 + 1/4*s3*u12*x50 + 1/4*s3*u2*u8*x50 + 1/4*s3*u3*u9*x50)*x53 = 1 := by linear_combination (rcp_rel ex53 h75.ne') + (-x53)*h36
  have h78 : (u3)*x50 = 1 := by linear_combination (rcp_rel ex50 h57.ne')
  have h79 : 1 - u3*x50 = 0 := zero_of_mul (pow_pos h57 1).ne' (by linear_combination ((-u3)*(u3)^(0:ℕ)*(((u3)*x50)^(0:ℕ)))*h78)
  have h80 : u3 - u3^(2:ℕ)*x50 = 0 := zero_of_mul (pow_pos h57 1).ne' (by linear_combination ((-u3^(2:ℕ))*(u3)^(0:ℕ)*(((u3)*x50)^(0:ℕ)))*h78)
  have h81 : -s3*u0*u3*u6*x50 + s3*u0*u6 - s3*u1*u3*u7*x50 + s3*u1*u7 - s3*u10*u3*u4*x50 + s3*u10*u4 - s3*u11*u3*u5*x50 + s3*u11*u5 + s3*u12 - s3*u12*u3*x50 - s3*u2*u3*u8*x50 + s3*u2*u8 + s3*u3*u9 - s3*u3^(2:ℕ)*u9*x50 = 0 := by linear_combination (s3*u0*u6 + s3*u1*u7 + s3*u10*u4 + s3*u11*u5 + s3*u12 + s3*u2*u8)*h79 + (s3*u9)*h80
  have h82 : s3*u0*u6*x53 + s3*u1*u7*x53 + s3*u10*u4*x53 + s3*u11*u5*x53 + s3*u12*x53 + s3*u2*u8*x53 + s3*u3*u9*x53 - 4*u3 = 0 := zero_of_mul (pow_pos h76 1).ne' (by linear_combination h81 + ((s3*u0*u6 + s3*u1*u7 + s3*u10*u4 + s3*u11*u5 + s3*u12 + s3*u2*u8 + s3*u3*u9)*(1/4*s3*u0*u6*x50 + 1/4*s3*u1*u7*x50 + 1/4*s3*u10*u4*x50 + 1/4*s3*u11*u5*x50 + 1/4*s3*u12*x50 + 1/4*s3*u2*u8*x50 + 1/4*s3*u3*u9*x50)^(0:ℕ)*(((1/4*s3*u0*u6*x50 + 1/4*s3*u1*u7*x50 + 1/4*s3*u10*u4*x50 + 1/4*s3*u11*u5*x50 + 1/4*s3*u12*x50 + 1/4*s3*u2*u8*x50 + 1/4*s3*u3*u9*x50)*x53)^(0:ℕ)))*h77)
  have h83 : y13 = y15 := by linear_combination h43 - h44 + h82
  exact h83

/-- weighted balance 3 -/
def Fact12 (s u n : Nat → ℝ) : Prop := (((u 12) + (((((((u 0) * (u 6)) + ((u 1) * (u 7))) + ((u 2) * (u 8))) + ((u 3) * (u 9))) + ((u 4) * (u 10))) + ((u 5) * (u 11)))) * ((s 3) * (n 3))) = ((u 3) * (4:ℝ))

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.input wf s u 12 21 rfl rfl), ← (Graph.input wf s u 0 9 rfl rfl), ← (Graph.input wf s u 6 15 rfl rfl), ← (Graph.input wf s u 1 10 rfl rfl), ← (Graph.input wf s u 7 16 rfl rfl), ← (Graph.input wf s u 2 11 rfl rfl), ← (Graph.input wf s u 8 17 rfl rfl), ← (Graph.input wf s u 3 12 rfl rfl), ← (Graph.input wf s u 9 18 rfl rfl), ← (Graph.input wf s u 4 13 rfl rfl), ← (Graph.input wf s u 10 19 rfl rfl), ← (Graph.input wf s u 5 14 rfl rfl), ← (Graph.input wf s u 11 20 rfl rfl), ← (Graph.state wf s u 3 rfl)]
  exact core12 (g.valR s u 3) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 82) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (4:ℝ) _ (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 26 50 (.una .rcp 12) rfl rfl) (Graph.row wf s u 27 51 (.bin .mul 37 50) rfl rfl) (Graph.row wf s u 28 52 (.bin .mul 3 51) rfl rfl) (Graph.row wf s u 29 53 (.una .rcp 52) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 6 ⟨.ge, 3, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl

theorem core13 (s4 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x54 x55 x56 x57 x82 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex54 : x54 = u4⁻¹)
    (ex55 : x55 = (x37 * x54))
    (ex56 : x56 = (s4 * x55))
    (ex57 : x57 = x56⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g8 : x82 ≤ s4 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u6))
    (ey1 : y1 = (u1 * u7))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u2 * u8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u3 * u9))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (u4 * u10))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (u5 * u11))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (u12 + y10))
    (ey12 : y12 = (s4 * x57))
    (ey13 : y13 = (y11 * y12))
    (ey14 : y14 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey15 : y15 = (u4 * y14))
    : y13 = y15 := by
  have h0 : (0:ℝ) ≤ -1/8 + s4 := by linear_combination g8 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h28 : x26 = u0*u6 + u1*u7 := by linear_combination ex26 + ex24 + ex25
  have h29 : x28 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ex28 + h28 + ex27
  have h30 : x30 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ex30 + h29 + ex29
  have h31 : x32 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ex32 + h30 + ex31
  have h32 : x34 = u11*u5 + u12 := by linear_combination ex34 + ex33
  have h33 : x35 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ex35 + h31 + h32
  have h34 : x37 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 := by linear_combination ex37 + (x36)*h33 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ex36
  have h35 : x55 = 1/4*u0*u6*x54 + 1/4*u1*u7*x54 + 1/4*u10*u4*x54 + 1/4*u11*u5*x54 + 1/4*u12*x54 + 1/4*u2*u8*x54 + 1/4*u3*u9*x54 := by linear_combination ex55 + (x54)*h34
  have h36 : x56 = 1/4*s4*u0*u6*x54 + 1/4*s4*u1*u7*x54 + 1/4*s4*u10*u4*x54 + 1/4*s4*u11*u5*x54 + 1/4*s4*u12*x54 + 1/4*s4*u2*u8*x54 + 1/4*s4*u3*u9*x54 := by linear_combination ex56 + (s4)*h35
  have h37 : y2 = u0*u6 + u1*u7 := by linear_combination ey2 + ey0 + ey1
  have h38 : y4 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ey4 + h37 + ey3
  have h39 : y6 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ey6 + h38 + ey5
  have h40 : y8 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ey8 + h39 + ey7
  have h41 : y10 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u2*u8 + u3*u9 := by linear_combination ey10 + h40 + ey9
  have h42 : y11 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ey11 + h41
  have h43 : y13 = s4*u0*u6*x57 + s4*u1*u7*x57 + s4*u10*u4*x57 + s4*u11*u5*x57 + s4*u12*x57 + s4*u2*u8*x57 + s4*u3*u9*x57 := by linear_combination ey13 + (y12)*h42 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ey12
  have h44 : y15 = 4*u4 := by linear_combination ey15 + (u4)*ey14
  have h45 : (0:ℝ) < s4 := by linear_combination h0
  have h46 : (0:ℝ) < u0 := by linear_combination h2
  have h47 : (0:ℝ) < u6 := by linear_combination h14
  have h48 : (0:ℝ) < x24 := by linear_combination (mul_pos h46 h47) - ex24
  have h49 : (0:ℝ) < u1 := by linear_combination h4
  have h50 : (0:ℝ) < u7 := by linear_combination h16
  have h51 : (0:ℝ) < x25 := by linear_combination (mul_pos h49 h50) - ex25
  have h52 : (0:ℝ) < x26 := by linear_combination h48 + h51 - ex26
  have h53 : (0:ℝ) < u2 := by linear_combination h6
  have h54 : (0:ℝ) < u8 := by linear_combination h18
  have h55 : (0:ℝ) < x27 := by linear_combination (mul_pos h53 h54) - ex27
  have h56 : (0:ℝ) < x28 := by linear_combination h52 + h55 - ex28
  have h57 : (0:ℝ) < u3 := by linear_combination h8
  have h58 : (0:ℝ) < u9 := by linear_combination h20
  have h59 : (0:ℝ) < x29 := by linear_combination (mul_pos h57 h58) - ex29
  have h60 : (0:ℝ) < x30 := by linear_combination h56 + h59 - ex30
  have h61 : (0:ℝ) < u4 := by linear_combination h10
  have h62 : (0:ℝ) < u10 := by linear_combination h22
  have h63 : (0:ℝ) < x31 := by linear_combination (mul_pos h61 h62) - ex31
  have h64 : (0:ℝ) < x32 := by linear_combination h60 + h63 - ex32
  have h65 : (0:ℝ) < u12 := by linear_combination h26
  have h66 : (0:ℝ) < u5 := by linear_combination h12
  have h67 : (0:ℝ) < u11 := by linear_combination h24
  have h68 : (0:ℝ) < x33 := by linear_combination (mul_pos h66 h67) - ex33
  have h69 : (0:ℝ) < x34 := by linear_combination h65 + h68 - ex34
  have h70 : (0:ℝ) < x35 := by linear_combination h64 + h69 - ex35
  have h71 : (0:ℝ) < x36 := by linear_combination -ex36
  have h72 : (0:ℝ) < x37 := by linear_combination (mul_pos h70 h71) - ex37
  have h73 : (0:ℝ) < x54 := rcp_pos ex54 h61
  have h74 : (0:ℝ) < x55 := by linear_combination (mul_pos h72 h73) - ex55
  have h75 : (0:ℝ) < x56 := by linear_combination (mul_pos h45 h74) - ex56
  have h76 : (0:ℝ) < 1/4*s4*u0*u6*x54 + 1/4*s4*u1*u7*x54 + 1/4*s4*u10*u4*x54 + 1/4*s4*u11*u5*x54 + 1/4*s4*u12*x54 + 1/4*s4*u2*u8*x54 + 1/4*s4*u3*u9*x54 := by linear_combination h75 + h36
  have h77 : (1/4*s4*u0*u6*x54 + 1/4*s4*u1*u7*x54 + 1/4*s4*u10*u4*x54 + 1/4*s4*u11*u5*x54 + 1/4*s4*u12*x54 + 1/4*s4*u2*u8*x54 + 1/4*s4*u3*u9*x54)*x57 = 1 := by linear_combination (rcp_rel ex57 h75.ne') + (-x57)*h36
  have h78 : (u4)*x54 = 1 := by linear_combination (rcp_rel ex54 h61.ne')
  have h79 : 1 - u4*x54 = 0 := zero_of_mul (pow_pos h61 1).ne' (by linear_combination ((-u4)*(u4)^(0:ℕ)*(((u4)*x54)^(0:ℕ)))*h78)
  have h80 : u4 - u4^(2:ℕ)*x54 = 0 := zero_of_mul (pow_pos h61 1).ne' (by linear_combination ((-u4^(2:ℕ))*(u4)^(0:ℕ)*(((u4)*x54)^(0:ℕ)))*h78)
  have h81 : -s4*u0*u4*u6*x54 + s4*u0*u6 - s4*u1*u4*u7*x54 + s4*u1*u7 + s4*u10*u4 - s4*u10*u4^(2:ℕ)*x54 - s4*u11*u4*u5*x54 + s4*u11*u5 + s4*u12 - s4*u12*u4*x54 - s4*u2*u4*u8*x54 + s4*u2*u8 - s4*u3*u4*u9*x54 + s4*u3*u9 = 0 := by linear_combination (s4*u0*u6 + s4*u1*u7 + s4*u11*u5 + s4*u12 + s4*u2*u8 + s4*u3*u9)*h79 + (s4*u10)*h80
  have h82 : s4*u0*u6*x57 + s4*u1*u7*x57 + s4*u10*u4*x57 + s4*u11*u5*x57 + s4*u12*x57 + s4*u2*u8*x57 + s4*u3*u9*x57 - 4*u4 = 0 := zero_of_mul (pow_pos h76 1).ne' (by linear_combination h81 + ((s4*u0*u6 + s4*u1*u7 + s4*u10*u4 + s4*u11*u5 + s4*u12 + s4*u2*u8 + s4*u3*u9)*(1/4*s4*u0*u6*x54 + 1/4*s4*u1*u7*x54 + 1/4*s4*u10*u4*x54 + 1/4*s4*u11*u5*x54 + 1/4*s4*u12*x54 + 1/4*s4*u2*u8*x54 + 1/4*s4*u3*u9*x54)^(0:ℕ)*(((1/4*s4*u0*u6*x54 + 1/4*s4*u1*u7*x54 + 1/4*s4*u10*u4*x54 + 1/4*s4*u11*u5*x54 + 1/4*s4*u12*x54 + 1/4*s4*u2*u8*x54 + 1/4*s4*u3*u9*x54)*x57)^(0:ℕ)))*h77)
  have h83 : y13 = y15 := by linear_combination h43 - h44 + h82
  exact h83

/-- weighted balance 4 -/
def Fact13 (s u n : Nat → ℝ) : Prop := (((u 12) + (((((((u 0) * (u 6)) + ((u 1) * (u 7))) + ((u 2) * (u 8))) + ((u 3) * (u 9))) + ((u 4) * (u 10))) + ((u 5) * (u 11)))) * ((s 4) * (n 4))) = ((u 4) * (4:ℝ))

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  rw [← (Graph.input wf s u 12 21 rfl rfl), ← (Graph.input wf s u 0 9 rfl rfl), ← (Graph.input wf s u 6 15 rfl rfl), ← (Graph.input wf s u 1 10 rfl rfl), ← (Graph.input wf s u 7 16 rfl rfl), ← (Graph.input wf s u 2 11 rfl rfl), ← (Graph.input wf s u 8 17 rfl rfl), ← (Graph.input wf s u 3 12 rfl rfl), ← (Graph.input wf s u 9 18 rfl rfl), ← (Graph.input wf s u 4 13 rfl rfl), ← (Graph.input wf s u 10 19 rfl rfl), ← (Graph.input wf s u 5 14 rfl rfl), ← (Graph.input wf s u 11 20 rfl rfl), ← (Graph.state wf s u 4 rfl)]
  exact core13 (g.valR s u 4) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 82) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (4:ℝ) _ (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 30 54 (.una .rcp 13) rfl rfl) (Graph.row wf s u 31 55 (.bin .mul 37 54) rfl rfl) (Graph.row wf s u 32 56 (.bin .mul 4 55) rfl rfl) (Graph.row wf s u 33 57 (.una .rcp 56) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 8 ⟨.ge, 4, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl

theorem core14 (s5 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x58 x59 x60 x61 x62 x63 x82 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex58 : x58 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex59 : x59 = (x35 * x58))
    (ex60 : x60 = u5⁻¹)
    (ex61 : x61 = (x59 * x60))
    (ex62 : x62 = (s5 * x61))
    (ex63 : x63 = x62⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g10 : x82 ≤ s5 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u6))
    (ey1 : y1 = (u1 * u7))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u2 * u8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u3 * u9))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (u4 * u10))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (u5 * u11))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (u12 + y10))
    (ey12 : y12 = (s5 * x63))
    (ey13 : y13 = (y11 * y12))
    (ey14 : y14 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey15 : y15 = (u5 * y14))
    : y13 = y15 := by
  have h0 : (0:ℝ) ≤ -1/8 + s5 := by linear_combination g10 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h28 : x26 = u0*u6 + u1*u7 := by linear_combination ex26 + ex24 + ex25
  have h29 : x28 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ex28 + h28 + ex27
  have h30 : x30 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ex30 + h29 + ex29
  have h31 : x32 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ex32 + h30 + ex31
  have h32 : x34 = u11*u5 + u12 := by linear_combination ex34 + ex33
  have h33 : x35 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ex35 + h31 + h32
  have h34 : x59 = 1/2*u0*u6 + 1/2*u1*u7 + 1/2*u10*u4 + 1/2*u11*u5 + 1/2*u12 + 1/2*u2*u8 + 1/2*u3*u9 := by linear_combination ex59 + (x58)*h33 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ex58
  have h35 : x61 = 1/2*u0*u6*x60 + 1/2*u1*u7*x60 + 1/2*u10*u4*x60 + 1/2*u11*u5*x60 + 1/2*u12*x60 + 1/2*u2*u8*x60 + 1/2*u3*u9*x60 := by linear_combination ex61 + (x60)*h34
  have h36 : x62 = 1/2*s5*u0*u6*x60 + 1/2*s5*u1*u7*x60 + 1/2*s5*u10*u4*x60 + 1/2*s5*u11*u5*x60 + 1/2*s5*u12*x60 + 1/2*s5*u2*u8*x60 + 1/2*s5*u3*u9*x60 := by linear_combination ex62 + (s5)*h35
  have h37 : y2 = u0*u6 + u1*u7 := by linear_combination ey2 + ey0 + ey1
  have h38 : y4 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ey4 + h37 + ey3
  have h39 : y6 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ey6 + h38 + ey5
  have h40 : y8 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ey8 + h39 + ey7
  have h41 : y10 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u2*u8 + u3*u9 := by linear_combination ey10 + h40 + ey9
  have h42 : y11 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ey11 + h41
  have h43 : y13 = s5*u0*u6*x63 + s5*u1*u7*x63 + s5*u10*u4*x63 + s5*u11*u5*x63 + s5*u12*x63 + s5*u2*u8*x63 + s5*u3*u9*x63 := by linear_combination ey13 + (y12)*h42 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ey12
  have h44 : y15 = 2*u5 := by linear_combination ey15 + (u5)*ey14
  have h45 : (0:ℝ) < s5 := by linear_combination h0
  have h46 : (0:ℝ) < u0 := by linear_combination h2
  have h47 : (0:ℝ) < u6 := by linear_combination h14
  have h48 : (0:ℝ) < x24 := by linear_combination (mul_pos h46 h47) - ex24
  have h49 : (0:ℝ) < u1 := by linear_combination h4
  have h50 : (0:ℝ) < u7 := by linear_combination h16
  have h51 : (0:ℝ) < x25 := by linear_combination (mul_pos h49 h50) - ex25
  have h52 : (0:ℝ) < x26 := by linear_combination h48 + h51 - ex26
  have h53 : (0:ℝ) < u2 := by linear_combination h6
  have h54 : (0:ℝ) < u8 := by linear_combination h18
  have h55 : (0:ℝ) < x27 := by linear_combination (mul_pos h53 h54) - ex27
  have h56 : (0:ℝ) < x28 := by linear_combination h52 + h55 - ex28
  have h57 : (0:ℝ) < u3 := by linear_combination h8
  have h58 : (0:ℝ) < u9 := by linear_combination h20
  have h59 : (0:ℝ) < x29 := by linear_combination (mul_pos h57 h58) - ex29
  have h60 : (0:ℝ) < x30 := by linear_combination h56 + h59 - ex30
  have h61 : (0:ℝ) < u4 := by linear_combination h10
  have h62 : (0:ℝ) < u10 := by linear_combination h22
  have h63 : (0:ℝ) < x31 := by linear_combination (mul_pos h61 h62) - ex31
  have h64 : (0:ℝ) < x32 := by linear_combination h60 + h63 - ex32
  have h65 : (0:ℝ) < u12 := by linear_combination h26
  have h66 : (0:ℝ) < u5 := by linear_combination h12
  have h67 : (0:ℝ) < u11 := by linear_combination h24
  have h68 : (0:ℝ) < x33 := by linear_combination (mul_pos h66 h67) - ex33
  have h69 : (0:ℝ) < x34 := by linear_combination h65 + h68 - ex34
  have h70 : (0:ℝ) < x35 := by linear_combination h64 + h69 - ex35
  have h71 : (0:ℝ) < x58 := by linear_combination -ex58
  have h72 : (0:ℝ) < x59 := by linear_combination (mul_pos h70 h71) - ex59
  have h73 : (0:ℝ) < x60 := rcp_pos ex60 h66
  have h74 : (0:ℝ) < x61 := by linear_combination (mul_pos h72 h73) - ex61
  have h75 : (0:ℝ) < x62 := by linear_combination (mul_pos h45 h74) - ex62
  have h76 : (0:ℝ) < 1/2*s5*u0*u6*x60 + 1/2*s5*u1*u7*x60 + 1/2*s5*u10*u4*x60 + 1/2*s5*u11*u5*x60 + 1/2*s5*u12*x60 + 1/2*s5*u2*u8*x60 + 1/2*s5*u3*u9*x60 := by linear_combination h75 + h36
  have h77 : (1/2*s5*u0*u6*x60 + 1/2*s5*u1*u7*x60 + 1/2*s5*u10*u4*x60 + 1/2*s5*u11*u5*x60 + 1/2*s5*u12*x60 + 1/2*s5*u2*u8*x60 + 1/2*s5*u3*u9*x60)*x63 = 1 := by linear_combination (rcp_rel ex63 h75.ne') + (-x63)*h36
  have h78 : (u5)*x60 = 1 := by linear_combination (rcp_rel ex60 h66.ne')
  have h79 : 1 - u5*x60 = 0 := zero_of_mul (pow_pos h66 1).ne' (by linear_combination ((-u5)*(u5)^(0:ℕ)*(((u5)*x60)^(0:ℕ)))*h78)
  have h80 : u5 - u5^(2:ℕ)*x60 = 0 := zero_of_mul (pow_pos h66 1).ne' (by linear_combination ((-u5^(2:ℕ))*(u5)^(0:ℕ)*(((u5)*x60)^(0:ℕ)))*h78)
  have h81 : -s5*u0*u5*u6*x60 + s5*u0*u6 - s5*u1*u5*u7*x60 + s5*u1*u7 + s5*u10*u4 - s5*u10*u4*u5*x60 + s5*u11*u5 - s5*u11*u5^(2:ℕ)*x60 + s5*u12 - s5*u12*u5*x60 - s5*u2*u5*u8*x60 + s5*u2*u8 - s5*u3*u5*u9*x60 + s5*u3*u9 = 0 := by linear_combination (s5*u0*u6 + s5*u1*u7 + s5*u10*u4 + s5*u12 + s5*u2*u8 + s5*u3*u9)*h79 + (s5*u11)*h80
  have h82 : s5*u0*u6*x63 + s5*u1*u7*x63 + s5*u10*u4*x63 + s5*u11*u5*x63 + s5*u12*x63 + s5*u2*u8*x63 + s5*u3*u9*x63 - 2*u5 = 0 := zero_of_mul (pow_pos h76 1).ne' (by linear_combination h81 + ((s5*u0*u6 + s5*u1*u7 + s5*u10*u4 + s5*u11*u5 + s5*u12 + s5*u2*u8 + s5*u3*u9)*(1/2*s5*u0*u6*x60 + 1/2*s5*u1*u7*x60 + 1/2*s5*u10*u4*x60 + 1/2*s5*u11*u5*x60 + 1/2*s5*u12*x60 + 1/2*s5*u2*u8*x60 + 1/2*s5*u3*u9*x60)^(0:ℕ)*(((1/2*s5*u0*u6*x60 + 1/2*s5*u1*u7*x60 + 1/2*s5*u10*u4*x60 + 1/2*s5*u11*u5*x60 + 1/2*s5*u12*x60 + 1/2*s5*u2*u8*x60 + 1/2*s5*u3*u9*x60)*x63)^(0:ℕ)))*h77)
  have h83 : y13 = y15 := by linear_combination h43 - h44 + h82
  exact h83

/-- weighted balance 5 -/
def Fact14 (s u n : Nat → ℝ) : Prop := (((u 12) + (((((((u 0) * (u 6)) + ((u 1) * (u 7))) + ((u 2) * (u 8))) + ((u 3) * (u 9))) + ((u 4) * (u 10))) + ((u 5) * (u 11)))) * ((s 5) * (n 5))) = ((u 5) * (2:ℝ))

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  rw [← (Graph.input wf s u 12 21 rfl rfl), ← (Graph.input wf s u 0 9 rfl rfl), ← (Graph.input wf s u 6 15 rfl rfl), ← (Graph.input wf s u 1 10 rfl rfl), ← (Graph.input wf s u 7 16 rfl rfl), ← (Graph.input wf s u 2 11 rfl rfl), ← (Graph.input wf s u 8 17 rfl rfl), ← (Graph.input wf s u 3 12 rfl rfl), ← (Graph.input wf s u 9 18 rfl rfl), ← (Graph.input wf s u 4 13 rfl rfl), ← (Graph.input wf s u 10 19 rfl rfl), ← (Graph.input wf s u 5 14 rfl rfl), ← (Graph.input wf s u 11 20 rfl rfl), ← (Graph.state wf s u 5 rfl)]
  exact core14 (g.valR s u 5) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 82) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 34 58 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 59 (.bin .mul 35 58) rfl rfl) (Graph.row wf s u 36 60 (.una .rcp 14) rfl rfl) (Graph.row wf s u 37 61 (.bin .mul 59 60) rfl rfl) (Graph.row wf s u 38 62 (.bin .mul 5 61) rfl rfl) (Graph.row wf s u 39 63 (.una .rcp 62) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 10 ⟨.ge, 5, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl

theorem core15 (s6 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x64 x65 x66 x67 x68 x69 x82 y0 y1 y2 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex64 : x64 = (u12 - x37))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex66 : x66 = (max x64 x65))
    (ex67 : x67 = (x37 + x66))
    (ex68 : x68 = (s6 * x67))
    (ex69 : x69 = x68⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g12 : x82 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s6 * x69))
    (ey1 : y1 = (u12 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  have h0 : (0:ℝ) ≤ -1/8 + s6 := by linear_combination g12 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h28 : x26 = u0*u6 + u1*u7 := by linear_combination ex26 + ex24 + ex25
  have h29 : x28 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ex28 + h28 + ex27
  have h30 : x30 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ex30 + h29 + ex29
  have h31 : x32 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ex32 + h30 + ex31
  have h32 : x34 = u11*u5 + u12 := by linear_combination ex34 + ex33
  have h33 : x35 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ex35 + h31 + h32
  have h34 : x37 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 := by linear_combination ex37 + (x36)*h33 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ex36
  have h35 : x64 = -1/4*u0*u6 - 1/4*u1*u7 - 1/4*u10*u4 - 1/4*u11*u5 + 3/4*u12 - 1/4*u2*u8 - 1/4*u3*u9 := by linear_combination ex64 - h34
  have h36 : (0:ℝ) ≤ 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 - 3/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 + x66 := by linear_combination ((le_max_left _ _).trans_eq ex66.symm) - h35
  have h37 : (0:ℝ) ≤ x66 := by linear_combination ((le_max_right _ _).trans_eq ex66.symm) - ex65
  have h38 : x67 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 + x66 := by linear_combination ex67 + h34
  have h39 : x68 = 1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 + s6*x66 := by linear_combination ex68 + (s6)*h38
  have h40 : y1 = s6*u12*x69 := by linear_combination ey1 + (u12)*ey0
  have h41 : (0:ℝ) < s6 := by linear_combination h0
  have h42 : (0:ℝ) < u12 := by linear_combination h26
  have h43 : (0:ℝ) < u0 := by linear_combination h2
  have h44 : (0:ℝ) < u6 := by linear_combination h14
  have h45 : (0:ℝ) < x24 := by linear_combination (mul_pos h43 h44) - ex24
  have h46 : (0:ℝ) < u1 := by linear_combination h4
  have h47 : (0:ℝ) < u7 := by linear_combination h16
  have h48 : (0:ℝ) < x25 := by linear_combination (mul_pos h46 h47) - ex25
  have h49 : (0:ℝ) < x26 := by linear_combination h45 + h48 - ex26
  have h50 : (0:ℝ) < u2 := by linear_combination h6
  have h51 : (0:ℝ) < u8 := by linear_combination h18
  have h52 : (0:ℝ) < x27 := by linear_combination (mul_pos h50 h51) - ex27
  have h53 : (0:ℝ) < x28 := by linear_combination h49 + h52 - ex28
  have h54 : (0:ℝ) < u3 := by linear_combination h8
  have h55 : (0:ℝ) < u9 := by linear_combination h20
  have h56 : (0:ℝ) < x29 := by linear_combination (mul_pos h54 h55) - ex29
  have h57 : (0:ℝ) < x30 := by linear_combination h53 + h56 - ex30
  have h58 : (0:ℝ) < u4 := by linear_combination h10
  have h59 : (0:ℝ) < u10 := by linear_combination h22
  have h60 : (0:ℝ) < x31 := by linear_combination (mul_pos h58 h59) - ex31
  have h61 : (0:ℝ) < x32 := by linear_combination h57 + h60 - ex32
  have h62 : (0:ℝ) < u5 := by linear_combination h12
  have h63 : (0:ℝ) < u11 := by linear_combination h24
  have h64 : (0:ℝ) < x33 := by linear_combination (mul_pos h62 h63) - ex33
  have h65 : (0:ℝ) < x34 := by linear_combination h42 + h64 - ex34
  have h66 : (0:ℝ) < x35 := by linear_combination h61 + h65 - ex35
  have h67 : (0:ℝ) < x36 := by linear_combination -ex36
  have h68 : (0:ℝ) < x37 := by linear_combination (mul_pos h66 h67) - ex37
  have h71 : (0:ℝ) < x67 := by linear_combination h68 + h37 - ex67
  have h72 : (0:ℝ) < x68 := by linear_combination (mul_pos h41 h71) - ex68
  have h74 : (0:ℝ) < 1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 + s6*x66 := by linear_combination h72 + h39
  have h75 : (1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 + s6*x66)*x69 = 1 := by linear_combination (rcp_rel ex69 h72.ne') + (-x69)*h39
  have h76 : (0:ℝ) ≤ 1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 - 3/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 + s6*x66 := by linear_combination (mul_nonneg h41.le h36)
  have h77 : (0:ℝ) ≤ 1 - s6*u12*x69 := nonneg_of_mul (pow_pos h74 1) (by linear_combination h76 + (-((-s6*u12)*(1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 + s6*x66)^(0:ℕ)*(((1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 + s6*x66)*x69)^(0:ℕ))))*h75)
  have h78 : y1 ≤ y2 := by linear_combination h77 + h40 - ey2
  exact h78

/-- local normal bound 6 -/
def Fact15 (s u n : Nat → ℝ) : Prop := ((u 12) * ((s 6) * (n 6))) ≤ (1:ℝ)

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  rw [← (Graph.input wf s u 12 21 rfl rfl), ← (Graph.state wf s u 6 rfl)]
  exact core15 (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 82) _ _ (1:ℝ) (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 40 64 (.bin .sub 21 37) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 42 66 (.bin .max 64 65) rfl rfl) (Graph.row wf s u 43 67 (.bin .add 37 66) rfl rfl) (Graph.row wf s u 44 68 (.bin .mul 6 67) rfl rfl) (Graph.row wf s u 45 69 (.una .rcp 68) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 12 ⟨.ge, 6, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) rfl rfl (by norm_num)

theorem core16 (s6 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x64 x65 x66 x67 x68 x69 x82 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex66 : x66 = (max x64 x65))
    (ex67 : x67 = (x37 + x66))
    (ex68 : x68 = (s6 * x67))
    (ex69 : x69 = x68⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g12 : x82 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u6))
    (ey1 : y1 = (u1 * u7))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u2 * u8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u3 * u9))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (u4 * u10))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (u5 * u11))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (u12 + y10))
    (ey12 : y12 = (s6 * x69))
    (ey13 : y13 = (y11 * y12))
    (ey14 : y14 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    : y13 ≤ y14 := by
  have h0 : (0:ℝ) ≤ -1/8 + s6 := by linear_combination g12 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
  have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
  have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
  have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
  have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
  have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
  have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
  have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
  have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
  have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
  have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
  have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
  have h28 : y2 = u0*u6 + u1*u7 := by linear_combination ey2 + ey0 + ey1
  have h29 : y4 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ey4 + h28 + ey3
  have h30 : y6 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ey6 + h29 + ey5
  have h31 : y8 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ey8 + h30 + ey7
  have h32 : y10 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u2*u8 + u3*u9 := by linear_combination ey10 + h31 + ey9
  have h33 : y11 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ey11 + h32
  have h34 : x26 = u0*u6 + u1*u7 := by linear_combination ex26 + ex24 + ex25
  have h35 : x28 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ex28 + h34 + ex27
  have h36 : x30 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ex30 + h35 + ex29
  have h37 : x32 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ex32 + h36 + ex31
  have h38 : x34 = u11*u5 + u12 := by linear_combination ex34 + ex33
  have h39 : x35 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ex35 + h37 + h38
  have h40 : x37 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 := by linear_combination ex37 + (x36)*h39 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ex36
  have h43 : (0:ℝ) ≤ x66 := by linear_combination ((le_max_right _ _).trans_eq ex66.symm) - ex65
  have h44 : x67 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 + x66 := by linear_combination ex67 + h40
  have h45 : x68 = 1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 + s6*x66 := by linear_combination ex68 + (s6)*h44
  have h46 : y13 = s6*u0*u6*x69 + s6*u1*u7*x69 + s6*u10*u4*x69 + s6*u11*u5*x69 + s6*u12*x69 + s6*u2*u8*x69 + s6*u3*u9*x69 := by linear_combination ey13 + (y12)*h33 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ey12
  have h47 : (0:ℝ) < s6 := by linear_combination h0
  have h48 : (0:ℝ) < u12 := by linear_combination h26
  have h49 : (0:ℝ) < u0 := by linear_combination h2
  have h50 : (0:ℝ) < u6 := by linear_combination h14
  have h51 : (0:ℝ) < x24 := by linear_combination (mul_pos h49 h50) - ex24
  have h52 : (0:ℝ) < u1 := by linear_combination h4
  have h53 : (0:ℝ) < u7 := by linear_combination h16
  have h54 : (0:ℝ) < x25 := by linear_combination (mul_pos h52 h53) - ex25
  have h55 : (0:ℝ) < x26 := by linear_combination h51 + h54 - ex26
  have h56 : (0:ℝ) < u2 := by linear_combination h6
  have h57 : (0:ℝ) < u8 := by linear_combination h18
  have h58 : (0:ℝ) < x27 := by linear_combination (mul_pos h56 h57) - ex27
  have h59 : (0:ℝ) < x28 := by linear_combination h55 + h58 - ex28
  have h60 : (0:ℝ) < u3 := by linear_combination h8
  have h61 : (0:ℝ) < u9 := by linear_combination h20
  have h62 : (0:ℝ) < x29 := by linear_combination (mul_pos h60 h61) - ex29
  have h63 : (0:ℝ) < x30 := by linear_combination h59 + h62 - ex30
  have h64 : (0:ℝ) < u4 := by linear_combination h10
  have h65 : (0:ℝ) < u10 := by linear_combination h22
  have h66 : (0:ℝ) < x31 := by linear_combination (mul_pos h64 h65) - ex31
  have h67 : (0:ℝ) < x32 := by linear_combination h63 + h66 - ex32
  have h68 : (0:ℝ) < u5 := by linear_combination h12
  have h69 : (0:ℝ) < u11 := by linear_combination h24
  have h70 : (0:ℝ) < x33 := by linear_combination (mul_pos h68 h69) - ex33
  have h71 : (0:ℝ) < x34 := by linear_combination h48 + h70 - ex34
  have h72 : (0:ℝ) < x35 := by linear_combination h67 + h71 - ex35
  have h73 : (0:ℝ) < x36 := by linear_combination -ex36
  have h74 : (0:ℝ) < x37 := by linear_combination (mul_pos h72 h73) - ex37
  have h77 : (0:ℝ) < x67 := by linear_combination h74 + h43 - ex67
  have h78 : (0:ℝ) < x68 := by linear_combination (mul_pos h47 h77) - ex68
  have h80 : (0:ℝ) < 1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 + s6*x66 := by linear_combination h78 + h45
  have h81 : (1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 + s6*x66)*x69 = 1 := by linear_combination (rcp_rel ex69 h78.ne') + (-x69)*h45
  have h82 : (0:ℝ) ≤ 4*s6*x66 := by linear_combination 4*(mul_nonneg h47.le h43)
  have h83 : (0:ℝ) ≤ 4 - s6*u0*u6*x69 - s6*u1*u7*x69 - s6*u10*u4*x69 - s6*u11*u5*x69 - s6*u12*x69 - s6*u2*u8*x69 - s6*u3*u9*x69 := nonneg_of_mul (pow_pos h80 1) (by linear_combination h82 + (-((-s6*u0*u6 - s6*u1*u7 - s6*u10*u4 - s6*u11*u5 - s6*u12 - s6*u2*u8 - s6*u3*u9)*(1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 + s6*x66)^(0:ℕ)*(((1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 + s6*x66)*x69)^(0:ℕ))))*h81)
  have h84 : y13 ≤ y14 := by linear_combination h83 + h46 - ey14
  exact h84

/-- pooled normal bound 6 -/
def Fact16 (s u n : Nat → ℝ) : Prop := (((u 12) + (((((((u 0) * (u 6)) + ((u 1) * (u 7))) + ((u 2) * (u 8))) + ((u 3) * (u 9))) + ((u 4) * (u 10))) + ((u 5) * (u 11)))) * ((s 6) * (n 6))) ≤ (4:ℝ)

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  rw [← (Graph.input wf s u 12 21 rfl rfl), ← (Graph.input wf s u 0 9 rfl rfl), ← (Graph.input wf s u 6 15 rfl rfl), ← (Graph.input wf s u 1 10 rfl rfl), ← (Graph.input wf s u 7 16 rfl rfl), ← (Graph.input wf s u 2 11 rfl rfl), ← (Graph.input wf s u 8 17 rfl rfl), ← (Graph.input wf s u 3 12 rfl rfl), ← (Graph.input wf s u 9 18 rfl rfl), ← (Graph.input wf s u 4 13 rfl rfl), ← (Graph.input wf s u 10 19 rfl rfl), ← (Graph.input wf s u 5 14 rfl rfl), ← (Graph.input wf s u 11 20 rfl rfl), ← (Graph.state wf s u 6 rfl)]
  exact core16 (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 82) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (4:ℝ) (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 42 66 (.bin .max 64 65) rfl rfl) (Graph.row wf s u 43 67 (.bin .add 37 66) rfl rfl) (Graph.row wf s u 44 68 (.bin .mul 6 67) rfl rfl) (Graph.row wf s u 45 69 (.una .rcp 68) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 12 ⟨.ge, 6, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core17 (s6 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x64 x65 x66 x67 x68 x69 x82 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 : ℝ)
    (ex24 : x24 = (u0 * u6))
    (ex25 : x25 = (u1 * u7))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = (u2 * u8))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (u3 * u9))
    (ex30 : x30 = (x28 + x29))
    (ex31 : x31 = (u4 * u10))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (u5 * u11))
    (ex34 : x34 = (u12 + x33))
    (ex35 : x35 = (x32 + x34))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = (x35 * x36))
    (ex64 : x64 = (u12 - x37))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex66 : x66 = (max x64 x65))
    (ex67 : x67 = (x37 + x66))
    (ex68 : x68 = (s6 * x67))
    (ex69 : x69 = x68⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g12 : x82 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g18 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g20 : x36 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x36 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g26 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g28 : x36 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g30 : x36 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g32 : x36 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g34 : x36 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g36 : x36 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g38 : x36 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g40 : x36 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g42 : x36 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u6))
    (ey1 : y1 = (u1 * u7))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u2 * u8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u3 * u9))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (u4 * u10))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (u5 * u11))
    (ey10 : y10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey11 : y11 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (y8 + y9))
    (ey13 : y13 = (u12 + y12))
    (ey14 : y14 = (s6 * x69))
    (ey15 : y15 = (u12 * y14))
    (ey16 : y16 = (y13 * y14))
    (ey17 : y17 = (y10 - y15))
    (ey18 : y18 = (y11 - y16))
    (ey19 : y19 = (y17 * y18))
    (ey20 : y20 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y19 = y20 := by
  rcases lt_or_ge x64 x65 with c0 | c0
  · have h0 : (0:ℝ) ≤ -1/8 + s6 := by linear_combination g12 - ex82
    have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
    have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
    have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
    have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
    have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
    have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
    have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
    have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
    have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
    have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
    have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
    have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
    have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
    have h28 : x26 = u0*u6 + u1*u7 := by linear_combination ex26 + ex24 + ex25
    have h29 : x28 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ex28 + h28 + ex27
    have h30 : x30 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ex30 + h29 + ex29
    have h31 : x32 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ex32 + h30 + ex31
    have h32 : x34 = u11*u5 + u12 := by linear_combination ex34 + ex33
    have h33 : x35 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ex35 + h31 + h32
    have h34 : x37 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 := by linear_combination ex37 + (x36)*h33 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ex36
    have h37 : x66 = 0 := by linear_combination (max_no ex66 c0.le) + ex65
    have h38 : x67 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 := by linear_combination ex67 + h34 + h37
    have h39 : x68 = 1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 := by linear_combination ex68 + (s6)*h38
    have h40 : y2 = u0*u6 + u1*u7 := by linear_combination ey2 + ey0 + ey1
    have h41 : y4 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ey4 + h40 + ey3
    have h42 : y6 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ey6 + h41 + ey5
    have h43 : y8 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ey8 + h42 + ey7
    have h44 : y12 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u2*u8 + u3*u9 := by linear_combination ey12 + h43 + ey9
    have h45 : y13 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ey13 + h44
    have h46 : y15 = s6*u12*x69 := by linear_combination ey15 + (u12)*ey14
    have h47 : y16 = s6*u0*u6*x69 + s6*u1*u7*x69 + s6*u10*u4*x69 + s6*u11*u5*x69 + s6*u12*x69 + s6*u2*u8*x69 + s6*u3*u9*x69 := by linear_combination ey16 + (y14)*h45 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ey14
    have h48 : y17 = 1 - s6*u12*x69 := by linear_combination ey17 + ey10 - h46
    have h49 : y18 = 4 - s6*u0*u6*x69 - s6*u1*u7*x69 - s6*u10*u4*x69 - s6*u11*u5*x69 - s6*u12*x69 - s6*u2*u8*x69 - s6*u3*u9*x69 := by linear_combination ey18 + ey11 - h47
    have h50 : y19 = 4 - s6*u0*u6*x69 - s6*u1*u7*x69 - s6*u10*u4*x69 - s6*u11*u5*x69 - 5*s6*u12*x69 - s6*u2*u8*x69 - s6*u3*u9*x69 + s6^(2:ℕ)*u0*u12*u6*x69^(2:ℕ) + s6^(2:ℕ)*u1*u12*u7*x69^(2:ℕ) + s6^(2:ℕ)*u10*u12*u4*x69^(2:ℕ) + s6^(2:ℕ)*u11*u12*u5*x69^(2:ℕ) + s6^(2:ℕ)*u12*u2*u8*x69^(2:ℕ) + s6^(2:ℕ)*u12*u3*u9*x69^(2:ℕ) + s6^(2:ℕ)*u12^(2:ℕ)*x69^(2:ℕ) := by linear_combination ey19 + (y18)*h48 + (1 - s6*u12*x69)*h49
    have h51 : (0:ℝ) < s6 := by linear_combination h0
    have h52 : (0:ℝ) < u0 := by linear_combination h2
    have h53 : (0:ℝ) < u6 := by linear_combination h14
    have h54 : (0:ℝ) < x24 := by linear_combination (mul_pos h52 h53) - ex24
    have h55 : (0:ℝ) < u1 := by linear_combination h4
    have h56 : (0:ℝ) < u7 := by linear_combination h16
    have h57 : (0:ℝ) < x25 := by linear_combination (mul_pos h55 h56) - ex25
    have h58 : (0:ℝ) < x26 := by linear_combination h54 + h57 - ex26
    have h59 : (0:ℝ) < u2 := by linear_combination h6
    have h60 : (0:ℝ) < u8 := by linear_combination h18
    have h61 : (0:ℝ) < x27 := by linear_combination (mul_pos h59 h60) - ex27
    have h62 : (0:ℝ) < x28 := by linear_combination h58 + h61 - ex28
    have h63 : (0:ℝ) < u3 := by linear_combination h8
    have h64 : (0:ℝ) < u9 := by linear_combination h20
    have h65 : (0:ℝ) < x29 := by linear_combination (mul_pos h63 h64) - ex29
    have h66 : (0:ℝ) < x30 := by linear_combination h62 + h65 - ex30
    have h67 : (0:ℝ) < u4 := by linear_combination h10
    have h68 : (0:ℝ) < u10 := by linear_combination h22
    have h69 : (0:ℝ) < x31 := by linear_combination (mul_pos h67 h68) - ex31
    have h70 : (0:ℝ) < x32 := by linear_combination h66 + h69 - ex32
    have h71 : (0:ℝ) < u12 := by linear_combination h26
    have h72 : (0:ℝ) < u5 := by linear_combination h12
    have h73 : (0:ℝ) < u11 := by linear_combination h24
    have h74 : (0:ℝ) < x33 := by linear_combination (mul_pos h72 h73) - ex33
    have h75 : (0:ℝ) < x34 := by linear_combination h71 + h74 - ex34
    have h76 : (0:ℝ) < x35 := by linear_combination h70 + h75 - ex35
    have h77 : (0:ℝ) < x36 := by linear_combination -ex36
    have h78 : (0:ℝ) < x37 := by linear_combination (mul_pos h76 h77) - ex37
    have h79 : (0:ℝ) ≤ x65 := by linear_combination -ex65
    have h81 : (0:ℝ) ≤ x66 := by linear_combination h79 - (max_no ex66 c0.le)
    have h82 : (0:ℝ) < x67 := by linear_combination h78 + h81 - ex67
    have h83 : (0:ℝ) < x68 := by linear_combination (mul_pos h51 h82) - ex68
    have h84 : (0:ℝ) < 1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9 := by linear_combination h83 + h39
    have h85 : (1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9)*x69 = 1 := by linear_combination (rcp_rel ex69 h83.ne') + (-x69)*h39
    have h86 : 4 - s6*u0*u6*x69 - s6*u1*u7*x69 - s6*u10*u4*x69 - s6*u11*u5*x69 - 5*s6*u12*x69 - s6*u2*u8*x69 - s6*u3*u9*x69 + s6^(2:ℕ)*u0*u12*u6*x69^(2:ℕ) + s6^(2:ℕ)*u1*u12*u7*x69^(2:ℕ) + s6^(2:ℕ)*u10*u12*u4*x69^(2:ℕ) + s6^(2:ℕ)*u11*u12*u5*x69^(2:ℕ) + s6^(2:ℕ)*u12*u2*u8*x69^(2:ℕ) + s6^(2:ℕ)*u12*u3*u9*x69^(2:ℕ) + s6^(2:ℕ)*u12^(2:ℕ)*x69^(2:ℕ) = 0 := zero_of_mul (pow_pos h84 2).ne' (by linear_combination ((-s6*u0*u6 - s6*u1*u7 - s6*u10*u4 - s6*u11*u5 - 5*s6*u12 - s6*u2*u8 - s6*u3*u9)*(1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9)^(1:ℕ)*(((1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9)*x69)^(0:ℕ)) + (s6^(2:ℕ)*u0*u12*u6 + s6^(2:ℕ)*u1*u12*u7 + s6^(2:ℕ)*u10*u12*u4 + s6^(2:ℕ)*u11*u12*u5 + s6^(2:ℕ)*u12*u2*u8 + s6^(2:ℕ)*u12*u3*u9 + s6^(2:ℕ)*u12^(2:ℕ))*(1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9)^(0:ℕ)*(((1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9)*x69)^(0:ℕ) + ((1/4*s6*u0*u6 + 1/4*s6*u1*u7 + 1/4*s6*u10*u4 + 1/4*s6*u11*u5 + 1/4*s6*u12 + 1/4*s6*u2*u8 + 1/4*s6*u3*u9)*x69)^(1:ℕ)))*h85)
    have h87 : y19 = y20 := by linear_combination h50 - ey20 + h86
    exact h87
  · have h0 : (0:ℝ) ≤ -1/8 + s6 := by linear_combination g12 - ex82
    have h2 : (0:ℝ) ≤ -1/4 + u0 := by linear_combination g18 - ex36
    have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex36
    have h6 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g22 - ex36
    have h8 : (0:ℝ) ≤ -1/4 + u3 := by linear_combination g24 - ex36
    have h10 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g26 - ex36
    have h12 : (0:ℝ) ≤ -1/4 + u5 := by linear_combination g28 - ex36
    have h14 : (0:ℝ) ≤ -1/4 + u6 := by linear_combination g30 - ex36
    have h16 : (0:ℝ) ≤ -1/4 + u7 := by linear_combination g32 - ex36
    have h18 : (0:ℝ) ≤ -1/4 + u8 := by linear_combination g34 - ex36
    have h20 : (0:ℝ) ≤ -1/4 + u9 := by linear_combination g36 - ex36
    have h22 : (0:ℝ) ≤ -1/4 + u10 := by linear_combination g38 - ex36
    have h24 : (0:ℝ) ≤ -1/4 + u11 := by linear_combination g40 - ex36
    have h26 : (0:ℝ) ≤ -1/4 + u12 := by linear_combination g42 - ex36
    have h28 : x26 = u0*u6 + u1*u7 := by linear_combination ex26 + ex24 + ex25
    have h29 : x28 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ex28 + h28 + ex27
    have h30 : x30 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ex30 + h29 + ex29
    have h31 : x32 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ex32 + h30 + ex31
    have h32 : x34 = u11*u5 + u12 := by linear_combination ex34 + ex33
    have h33 : x35 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ex35 + h31 + h32
    have h34 : x37 = 1/4*u0*u6 + 1/4*u1*u7 + 1/4*u10*u4 + 1/4*u11*u5 + 1/4*u12 + 1/4*u2*u8 + 1/4*u3*u9 := by linear_combination ex37 + (x36)*h33 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ex36
    have h35 : x64 = -1/4*u0*u6 - 1/4*u1*u7 - 1/4*u10*u4 - 1/4*u11*u5 + 3/4*u12 - 1/4*u2*u8 - 1/4*u3*u9 := by linear_combination ex64 - h34
    have h36 : (0:ℝ) ≤ -1/4*u0*u6 - 1/4*u1*u7 - 1/4*u10*u4 - 1/4*u11*u5 + 3/4*u12 - 1/4*u2*u8 - 1/4*u3*u9 := by linear_combination c0 - ex65 + h35
    have h37 : x66 = -1/4*u0*u6 - 1/4*u1*u7 - 1/4*u10*u4 - 1/4*u11*u5 + 3/4*u12 - 1/4*u2*u8 - 1/4*u3*u9 := by linear_combination (max_yes ex66 c0) + h35
    have h38 : x67 = u12 := by linear_combination ex67 + h34 + h37
    have h39 : x68 = s6*u12 := by linear_combination ex68 + (s6)*h38
    have h40 : y2 = u0*u6 + u1*u7 := by linear_combination ey2 + ey0 + ey1
    have h41 : y4 = u0*u6 + u1*u7 + u2*u8 := by linear_combination ey4 + h40 + ey3
    have h42 : y6 = u0*u6 + u1*u7 + u2*u8 + u3*u9 := by linear_combination ey6 + h41 + ey5
    have h43 : y8 = u0*u6 + u1*u7 + u10*u4 + u2*u8 + u3*u9 := by linear_combination ey8 + h42 + ey7
    have h44 : y12 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u2*u8 + u3*u9 := by linear_combination ey12 + h43 + ey9
    have h45 : y13 = u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9 := by linear_combination ey13 + h44
    have h46 : y15 = s6*u12*x69 := by linear_combination ey15 + (u12)*ey14
    have h47 : y16 = s6*u0*u6*x69 + s6*u1*u7*x69 + s6*u10*u4*x69 + s6*u11*u5*x69 + s6*u12*x69 + s6*u2*u8*x69 + s6*u3*u9*x69 := by linear_combination ey16 + (y14)*h45 + (u0*u6 + u1*u7 + u10*u4 + u11*u5 + u12 + u2*u8 + u3*u9)*ey14
    have h48 : y17 = 1 - s6*u12*x69 := by linear_combination ey17 + ey10 - h46
    have h49 : y18 = 4 - s6*u0*u6*x69 - s6*u1*u7*x69 - s6*u10*u4*x69 - s6*u11*u5*x69 - s6*u12*x69 - s6*u2*u8*x69 - s6*u3*u9*x69 := by linear_combination ey18 + ey11 - h47
    have h50 : y19 = 4 - s6*u0*u6*x69 - s6*u1*u7*x69 - s6*u10*u4*x69 - s6*u11*u5*x69 - 5*s6*u12*x69 - s6*u2*u8*x69 - s6*u3*u9*x69 + s6^(2:ℕ)*u0*u12*u6*x69^(2:ℕ) + s6^(2:ℕ)*u1*u12*u7*x69^(2:ℕ) + s6^(2:ℕ)*u10*u12*u4*x69^(2:ℕ) + s6^(2:ℕ)*u11*u12*u5*x69^(2:ℕ) + s6^(2:ℕ)*u12*u2*u8*x69^(2:ℕ) + s6^(2:ℕ)*u12*u3*u9*x69^(2:ℕ) + s6^(2:ℕ)*u12^(2:ℕ)*x69^(2:ℕ) := by linear_combination ey19 + (y18)*h48 + (1 - s6*u12*x69)*h49
    have h51 : (0:ℝ) < s6 := by linear_combination h0
    have h52 : (0:ℝ) < u0 := by linear_combination h2
    have h53 : (0:ℝ) < u6 := by linear_combination h14
    have h54 : (0:ℝ) < x24 := by linear_combination (mul_pos h52 h53) - ex24
    have h55 : (0:ℝ) < u1 := by linear_combination h4
    have h56 : (0:ℝ) < u7 := by linear_combination h16
    have h57 : (0:ℝ) < x25 := by linear_combination (mul_pos h55 h56) - ex25
    have h58 : (0:ℝ) < x26 := by linear_combination h54 + h57 - ex26
    have h59 : (0:ℝ) < u2 := by linear_combination h6
    have h60 : (0:ℝ) < u8 := by linear_combination h18
    have h61 : (0:ℝ) < x27 := by linear_combination (mul_pos h59 h60) - ex27
    have h62 : (0:ℝ) < x28 := by linear_combination h58 + h61 - ex28
    have h63 : (0:ℝ) < u3 := by linear_combination h8
    have h64 : (0:ℝ) < u9 := by linear_combination h20
    have h65 : (0:ℝ) < x29 := by linear_combination (mul_pos h63 h64) - ex29
    have h66 : (0:ℝ) < x30 := by linear_combination h62 + h65 - ex30
    have h67 : (0:ℝ) < u4 := by linear_combination h10
    have h68 : (0:ℝ) < u10 := by linear_combination h22
    have h69 : (0:ℝ) < x31 := by linear_combination (mul_pos h67 h68) - ex31
    have h70 : (0:ℝ) < x32 := by linear_combination h66 + h69 - ex32
    have h71 : (0:ℝ) < u12 := by linear_combination h26
    have h72 : (0:ℝ) < u5 := by linear_combination h12
    have h73 : (0:ℝ) < u11 := by linear_combination h24
    have h74 : (0:ℝ) < x33 := by linear_combination (mul_pos h72 h73) - ex33
    have h75 : (0:ℝ) < x34 := by linear_combination h71 + h74 - ex34
    have h76 : (0:ℝ) < x35 := by linear_combination h70 + h75 - ex35
    have h77 : (0:ℝ) < x36 := by linear_combination -ex36
    have h78 : (0:ℝ) < x37 := by linear_combination (mul_pos h76 h77) - ex37
    have h79 : (0:ℝ) ≤ x64 := by linear_combination h36 - h35
    have h80 : (0:ℝ) ≤ x66 := by linear_combination h79 - (max_yes ex66 c0)
    have h81 : (0:ℝ) < x67 := by linear_combination h78 + h80 - ex67
    have h82 : (0:ℝ) < x68 := by linear_combination (mul_pos h51 h81) - ex68
    have h83 : (0:ℝ) < s6*u12 := by linear_combination h82 + h39
    have h84 : (s6*u12)*x69 = 1 := by linear_combination (rcp_rel ex69 h82.ne') + (-x69)*h39
    have h85 : 1 - 5/4*s6*u12*x69 + 1/4*s6^(2:ℕ)*u12^(2:ℕ)*x69^(2:ℕ) = 0 := zero_of_mul (pow_pos h83 2).ne' (by linear_combination ((-5/4*s6*u12)*(s6*u12)^(1:ℕ)*(((s6*u12)*x69)^(0:ℕ)) + (1/4*s6^(2:ℕ)*u12^(2:ℕ))*(s6*u12)^(0:ℕ)*(((s6*u12)*x69)^(0:ℕ) + ((s6*u12)*x69)^(1:ℕ)))*h84)
    have h86 : s6*x69 - s6^(2:ℕ)*u12*x69^(2:ℕ) = 0 := zero_of_mul (pow_pos h83 2).ne' (by linear_combination ((s6)*(s6*u12)^(1:ℕ)*(((s6*u12)*x69)^(0:ℕ)) + (-s6^(2:ℕ)*u12)*(s6*u12)^(0:ℕ)*(((s6*u12)*x69)^(0:ℕ) + ((s6*u12)*x69)^(1:ℕ)))*h84)
    have h87 : 4 - s6*u0*u6*x69 - s6*u1*u7*x69 - s6*u10*u4*x69 - s6*u11*u5*x69 - 5*s6*u12*x69 - s6*u2*u8*x69 - s6*u3*u9*x69 + s6^(2:ℕ)*u0*u12*u6*x69^(2:ℕ) + s6^(2:ℕ)*u1*u12*u7*x69^(2:ℕ) + s6^(2:ℕ)*u10*u12*u4*x69^(2:ℕ) + s6^(2:ℕ)*u11*u12*u5*x69^(2:ℕ) + s6^(2:ℕ)*u12*u2*u8*x69^(2:ℕ) + s6^(2:ℕ)*u12*u3*u9*x69^(2:ℕ) + s6^(2:ℕ)*u12^(2:ℕ)*x69^(2:ℕ) = 0 := by linear_combination (4)*h85 + (-u0*u6 - u1*u7 - u10*u4 - u11*u5 - u2*u8 - u3*u9)*h86
    have h88 : y19 = y20 := by linear_combination h50 - ey20 + h87
    exact h88

/-- one bound is tight 6 -/
def Fact17 (s u n : Nat → ℝ) : Prop := (((1:ℝ) - ((u 12) * ((s 6) * (n 6)))) * ((4:ℝ) - (((u 12) + (((((((u 0) * (u 6)) + ((u 1) * (u 7))) + ((u 2) * (u 8))) + ((u 3) * (u 9))) + ((u 4) * (u 10))) + ((u 5) * (u 11)))) * ((s 6) * (n 6))))) = (0:ℝ)

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  rw [← (Graph.input wf s u 12 21 rfl rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.input wf s u 0 9 rfl rfl), ← (Graph.input wf s u 6 15 rfl rfl), ← (Graph.input wf s u 1 10 rfl rfl), ← (Graph.input wf s u 7 16 rfl rfl), ← (Graph.input wf s u 2 11 rfl rfl), ← (Graph.input wf s u 8 17 rfl rfl), ← (Graph.input wf s u 3 12 rfl rfl), ← (Graph.input wf s u 9 18 rfl rfl), ← (Graph.input wf s u 4 13 rfl rfl), ← (Graph.input wf s u 10 19 rfl rfl), ← (Graph.input wf s u 5 14 rfl rfl), ← (Graph.input wf s u 11 20 rfl rfl)]
  exact core17 (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 82) _ _ _ _ _ _ _ _ _ _ (1:ℝ) (4:ℝ) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 24 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 1 25 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 2 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 4 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 5 29 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 6 30 (.bin .add 28 29) rfl rfl) (Graph.row wf s u 7 31 (.bin .mul 13 19) rfl rfl) (Graph.row wf s u 8 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 14 20) rfl rfl) (Graph.row wf s u 10 34 (.bin .add 21 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .add 32 34) rfl rfl) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 13 37 (.bin .mul 35 36) rfl rfl) (Graph.row wf s u 40 64 (.bin .sub 21 37) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 42 66 (.bin .max 64 65) rfl rfl) (Graph.row wf s u 43 67 (.bin .add 37 66) rfl rfl) (Graph.row wf s u 44 68 (.bin .mul 6 67) rfl rfl) (Graph.row wf s u 45 69 (.una .rcp 68) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 12 ⟨.ge, 6, 82⟩ rfl) (h.get 18 ⟨.ge, 9, 36⟩ rfl) (h.get 20 ⟨.ge, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 36⟩ rfl) (h.get 24 ⟨.ge, 12, 36⟩ rfl) (h.get 26 ⟨.ge, 13, 36⟩ rfl) (h.get 28 ⟨.ge, 14, 36⟩ rfl) (h.get 30 ⟨.ge, 15, 36⟩ rfl) (h.get 32 ⟨.ge, 16, 36⟩ rfl) (h.get 34 ⟨.ge, 17, 36⟩ rfl) (h.get 36 ⟨.ge, 18, 36⟩ rfl) (h.get 38 ⟨.ge, 19, 36⟩ rfl) (h.get 40 ⟨.ge, 20, 36⟩ rfl) (h.get 42 ⟨.ge, 21, 36⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core18 (s7 u13 u14 x36 x65 x70 x71 x72 x73 x74 x75 x76 x82 y0 y1 y2 : ℝ)
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (u13 + u14))
    (ex71 : x71 = (x36 * x70))
    (ex72 : x72 = (u13 - x71))
    (ex73 : x73 = (max x72 x65))
    (ex74 : x74 = (x71 + x73))
    (ex75 : x75 = (s7 * x74))
    (ex76 : x76 = x75⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g14 : x82 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (g44 : x36 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g46 : x36 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s7 * x76))
    (ey1 : y1 = (u13 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  have h0 : (0:ℝ) ≤ -1/8 + s7 := by linear_combination g14 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u13 := by linear_combination g44 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u14 := by linear_combination g46 - ex36
  have h6 : x71 = 1/4*u13 + 1/4*u14 := by linear_combination ex71 + (x70)*ex36 + (1/4)*ex70
  have h7 : x72 = 3/4*u13 - 1/4*u14 := by linear_combination ex72 - h6
  have h8 : (0:ℝ) ≤ -3/4*u13 + 1/4*u14 + x73 := by linear_combination ((le_max_left _ _).trans_eq ex73.symm) - h7
  have h9 : (0:ℝ) ≤ x73 := by linear_combination ((le_max_right _ _).trans_eq ex73.symm) - ex65
  have h10 : x74 = 1/4*u13 + 1/4*u14 + x73 := by linear_combination ex74 + h6
  have h11 : x75 = 1/4*s7*u13 + 1/4*s7*u14 + s7*x73 := by linear_combination ex75 + (s7)*h10
  have h12 : y1 = s7*u13*x76 := by linear_combination ey1 + (u13)*ey0
  have h13 : (0:ℝ) < s7 := by linear_combination h0
  have h14 : (0:ℝ) < u13 := by linear_combination h2
  have h15 : (0:ℝ) < x36 := by linear_combination -ex36
  have h16 : (0:ℝ) < u14 := by linear_combination h4
  have h17 : (0:ℝ) < x70 := by linear_combination h14 + h16 - ex70
  have h18 : (0:ℝ) < x71 := by linear_combination (mul_pos h15 h17) - ex71
  have h21 : (0:ℝ) < x74 := by linear_combination h18 + h9 - ex74
  have h22 : (0:ℝ) < x75 := by linear_combination (mul_pos h13 h21) - ex75
  have h24 : (0:ℝ) < 1/4*s7*u13 + 1/4*s7*u14 + s7*x73 := by linear_combination h22 + h11
  have h25 : (1/4*s7*u13 + 1/4*s7*u14 + s7*x73)*x76 = 1 := by linear_combination (rcp_rel ex76 h22.ne') + (-x76)*h11
  have h26 : (0:ℝ) ≤ -3/4*s7*u13 + 1/4*s7*u14 + s7*x73 := by linear_combination (mul_nonneg h13.le h8)
  have h27 : (0:ℝ) ≤ 1 - s7*u13*x76 := nonneg_of_mul (pow_pos h24 1) (by linear_combination h26 + (-((-s7*u13)*(1/4*s7*u13 + 1/4*s7*u14 + s7*x73)^(0:ℕ)*(((1/4*s7*u13 + 1/4*s7*u14 + s7*x73)*x76)^(0:ℕ))))*h25)
  have h28 : y1 ≤ y2 := by linear_combination h27 + h12 - ey2
  exact h28

/-- local normal bound 7 -/
def Fact18 (s u n : Nat → ℝ) : Prop := ((u 13) * ((s 7) * (n 7))) ≤ (1:ℝ)

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.input wf s u 13 22 rfl rfl), ← (Graph.state wf s u 7 rfl)]
  exact core18 (g.valR s u 7) (g.valR s u 22) (g.valR s u 23) (g.valR s u 36) (g.valR s u 65) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 82) _ _ (1:ℝ) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 46 70 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 47 71 (.bin .mul 36 70) rfl rfl) (Graph.row wf s u 48 72 (.bin .sub 22 71) rfl rfl) (Graph.row wf s u 49 73 (.bin .max 72 65) rfl rfl) (Graph.row wf s u 50 74 (.bin .add 71 73) rfl rfl) (Graph.row wf s u 51 75 (.bin .mul 7 74) rfl rfl) (Graph.row wf s u 52 76 (.una .rcp 75) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 14 ⟨.ge, 7, 82⟩ rfl) (h.get 44 ⟨.ge, 22, 36⟩ rfl) (h.get 46 ⟨.ge, 23, 36⟩ rfl) rfl rfl (by norm_num)

theorem core19 (s7 u13 u14 x36 x65 x70 x71 x72 x73 x74 x75 x76 x82 y0 y1 y2 y3 : ℝ)
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (u13 + u14))
    (ex71 : x71 = (x36 * x70))
    (ex73 : x73 = (max x72 x65))
    (ex74 : x74 = (x71 + x73))
    (ex75 : x75 = (s7 * x74))
    (ex76 : x76 = x75⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g14 : x82 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (g44 : x36 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g46 : x36 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u13 + u14))
    (ey1 : y1 = (s7 * x76))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 ≤ y3 := by
  have h0 : (0:ℝ) ≤ -1/8 + s7 := by linear_combination g14 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u13 := by linear_combination g44 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u14 := by linear_combination g46 - ex36
  have h6 : x71 = 1/4*u13 + 1/4*u14 := by linear_combination ex71 + (x70)*ex36 + (1/4)*ex70
  have h9 : (0:ℝ) ≤ x73 := by linear_combination ((le_max_right _ _).trans_eq ex73.symm) - ex65
  have h10 : x74 = 1/4*u13 + 1/4*u14 + x73 := by linear_combination ex74 + h6
  have h11 : x75 = 1/4*s7*u13 + 1/4*s7*u14 + s7*x73 := by linear_combination ex75 + (s7)*h10
  have h12 : y2 = s7*u13*x76 + s7*u14*x76 := by linear_combination ey2 + (y1)*ey0 + (u13 + u14)*ey1
  have h13 : (0:ℝ) < s7 := by linear_combination h0
  have h14 : (0:ℝ) < u13 := by linear_combination h2
  have h15 : (0:ℝ) < x36 := by linear_combination -ex36
  have h16 : (0:ℝ) < u14 := by linear_combination h4
  have h17 : (0:ℝ) < x70 := by linear_combination h14 + h16 - ex70
  have h18 : (0:ℝ) < x71 := by linear_combination (mul_pos h15 h17) - ex71
  have h21 : (0:ℝ) < x74 := by linear_combination h18 + h9 - ex74
  have h22 : (0:ℝ) < x75 := by linear_combination (mul_pos h13 h21) - ex75
  have h24 : (0:ℝ) < 1/4*s7*u13 + 1/4*s7*u14 + s7*x73 := by linear_combination h22 + h11
  have h25 : (1/4*s7*u13 + 1/4*s7*u14 + s7*x73)*x76 = 1 := by linear_combination (rcp_rel ex76 h22.ne') + (-x76)*h11
  have h26 : (0:ℝ) ≤ 4*s7*x73 := by linear_combination 4*(mul_nonneg h13.le h9)
  have h27 : (0:ℝ) ≤ 4 - s7*u13*x76 - s7*u14*x76 := nonneg_of_mul (pow_pos h24 1) (by linear_combination h26 + (-((-s7*u13 - s7*u14)*(1/4*s7*u13 + 1/4*s7*u14 + s7*x73)^(0:ℕ)*(((1/4*s7*u13 + 1/4*s7*u14 + s7*x73)*x76)^(0:ℕ))))*h25)
  have h28 : y2 ≤ y3 := by linear_combination h27 + h12 - ey3
  exact h28

/-- pooled normal bound 7 -/
def Fact19 (s u n : Nat → ℝ) : Prop := (((u 13) + (u 14)) * ((s 7) * (n 7))) ≤ (4:ℝ)

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  rw [← (Graph.input wf s u 13 22 rfl rfl), ← (Graph.input wf s u 14 23 rfl rfl), ← (Graph.state wf s u 7 rfl)]
  exact core19 (g.valR s u 7) (g.valR s u 22) (g.valR s u 23) (g.valR s u 36) (g.valR s u 65) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 82) _ _ _ (4:ℝ) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 46 70 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 47 71 (.bin .mul 36 70) rfl rfl) (Graph.row wf s u 49 73 (.bin .max 72 65) rfl rfl) (Graph.row wf s u 50 74 (.bin .add 71 73) rfl rfl) (Graph.row wf s u 51 75 (.bin .mul 7 74) rfl rfl) (Graph.row wf s u 52 76 (.una .rcp 75) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 14 ⟨.ge, 7, 82⟩ rfl) (h.get 44 ⟨.ge, 22, 36⟩ rfl) (h.get 46 ⟨.ge, 23, 36⟩ rfl) rfl rfl rfl (by norm_num)

theorem core20 (s7 u13 u14 x36 x65 x70 x71 x72 x73 x74 x75 x76 x82 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (u13 + u14))
    (ex71 : x71 = (x36 * x70))
    (ex72 : x72 = (u13 - x71))
    (ex73 : x73 = (max x72 x65))
    (ex74 : x74 = (x71 + x73))
    (ex75 : x75 = (s7 * x74))
    (ex76 : x76 = x75⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g14 : x82 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (g44 : x36 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g46 : x36 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u13 + u14))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (s7 * x76))
    (ey4 : y4 = (u13 * y3))
    (ey5 : y5 = (y0 * y3))
    (ey6 : y6 = (y1 - y4))
    (ey7 : y7 = (y2 - y5))
    (ey8 : y8 = (y6 * y7))
    (ey9 : y9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y8 = y9 := by
  rcases lt_or_ge x72 x65 with c0 | c0
  · have h0 : (0:ℝ) ≤ -1/8 + s7 := by linear_combination g14 - ex82
    have h2 : (0:ℝ) ≤ -1/4 + u13 := by linear_combination g44 - ex36
    have h4 : (0:ℝ) ≤ -1/4 + u14 := by linear_combination g46 - ex36
    have h6 : x71 = 1/4*u13 + 1/4*u14 := by linear_combination ex71 + (x70)*ex36 + (1/4)*ex70
    have h9 : x73 = 0 := by linear_combination (max_no ex73 c0.le) + ex65
    have h10 : x74 = 1/4*u13 + 1/4*u14 := by linear_combination ex74 + h6 + h9
    have h11 : x75 = 1/4*s7*u13 + 1/4*s7*u14 := by linear_combination ex75 + (s7)*h10
    have h12 : y4 = s7*u13*x76 := by linear_combination ey4 + (u13)*ey3
    have h13 : y5 = s7*u13*x76 + s7*u14*x76 := by linear_combination ey5 + (y3)*ey0 + (u13 + u14)*ey3
    have h14 : y6 = 1 - s7*u13*x76 := by linear_combination ey6 + ey1 - h12
    have h15 : y7 = 4 - s7*u13*x76 - s7*u14*x76 := by linear_combination ey7 + ey2 - h13
    have h16 : y8 = 4 - 5*s7*u13*x76 - s7*u14*x76 + s7^(2:ℕ)*u13*u14*x76^(2:ℕ) + s7^(2:ℕ)*u13^(2:ℕ)*x76^(2:ℕ) := by linear_combination ey8 + (y7)*h14 + (1 - s7*u13*x76)*h15
    have h17 : (0:ℝ) < s7 := by linear_combination h0
    have h18 : (0:ℝ) < x36 := by linear_combination -ex36
    have h19 : (0:ℝ) < u13 := by linear_combination h2
    have h20 : (0:ℝ) < u14 := by linear_combination h4
    have h21 : (0:ℝ) < x70 := by linear_combination h19 + h20 - ex70
    have h22 : (0:ℝ) < x71 := by linear_combination (mul_pos h18 h21) - ex71
    have h23 : (0:ℝ) ≤ x65 := by linear_combination -ex65
    have h25 : (0:ℝ) ≤ x73 := by linear_combination h23 - (max_no ex73 c0.le)
    have h26 : (0:ℝ) < x74 := by linear_combination h22 + h25 - ex74
    have h27 : (0:ℝ) < x75 := by linear_combination (mul_pos h17 h26) - ex75
    have h28 : (0:ℝ) < 1/4*s7*u13 + 1/4*s7*u14 := by linear_combination h27 + h11
    have h29 : (1/4*s7*u13 + 1/4*s7*u14)*x76 = 1 := by linear_combination (rcp_rel ex76 h27.ne') + (-x76)*h11
    have h30 : 4 - 5*s7*u13*x76 - s7*u14*x76 + s7^(2:ℕ)*u13*u14*x76^(2:ℕ) + s7^(2:ℕ)*u13^(2:ℕ)*x76^(2:ℕ) = 0 := zero_of_mul (pow_pos h28 2).ne' (by linear_combination ((-5*s7*u13 - s7*u14)*(1/4*s7*u13 + 1/4*s7*u14)^(1:ℕ)*(((1/4*s7*u13 + 1/4*s7*u14)*x76)^(0:ℕ)) + (s7^(2:ℕ)*u13*u14 + s7^(2:ℕ)*u13^(2:ℕ))*(1/4*s7*u13 + 1/4*s7*u14)^(0:ℕ)*(((1/4*s7*u13 + 1/4*s7*u14)*x76)^(0:ℕ) + ((1/4*s7*u13 + 1/4*s7*u14)*x76)^(1:ℕ)))*h29)
    have h31 : y8 = y9 := by linear_combination h16 - ey9 + h30
    exact h31
  · have h0 : (0:ℝ) ≤ -1/8 + s7 := by linear_combination g14 - ex82
    have h2 : (0:ℝ) ≤ -1/4 + u13 := by linear_combination g44 - ex36
    have h4 : (0:ℝ) ≤ -1/4 + u14 := by linear_combination g46 - ex36
    have h6 : x71 = 1/4*u13 + 1/4*u14 := by linear_combination ex71 + (x70)*ex36 + (1/4)*ex70
    have h7 : x72 = 3/4*u13 - 1/4*u14 := by linear_combination ex72 - h6
    have h8 : (0:ℝ) ≤ 3/4*u13 - 1/4*u14 := by linear_combination c0 - ex65 + h7
    have h9 : x73 = 3/4*u13 - 1/4*u14 := by linear_combination (max_yes ex73 c0) + h7
    have h10 : x74 = u13 := by linear_combination ex74 + h6 + h9
    have h11 : x75 = s7*u13 := by linear_combination ex75 + (s7)*h10
    have h12 : y4 = s7*u13*x76 := by linear_combination ey4 + (u13)*ey3
    have h13 : y5 = s7*u13*x76 + s7*u14*x76 := by linear_combination ey5 + (y3)*ey0 + (u13 + u14)*ey3
    have h14 : y6 = 1 - s7*u13*x76 := by linear_combination ey6 + ey1 - h12
    have h15 : y7 = 4 - s7*u13*x76 - s7*u14*x76 := by linear_combination ey7 + ey2 - h13
    have h16 : y8 = 4 - 5*s7*u13*x76 - s7*u14*x76 + s7^(2:ℕ)*u13*u14*x76^(2:ℕ) + s7^(2:ℕ)*u13^(2:ℕ)*x76^(2:ℕ) := by linear_combination ey8 + (y7)*h14 + (1 - s7*u13*x76)*h15
    have h17 : (0:ℝ) < s7 := by linear_combination h0
    have h18 : (0:ℝ) < x36 := by linear_combination -ex36
    have h19 : (0:ℝ) < u13 := by linear_combination h2
    have h20 : (0:ℝ) < u14 := by linear_combination h4
    have h21 : (0:ℝ) < x70 := by linear_combination h19 + h20 - ex70
    have h22 : (0:ℝ) < x71 := by linear_combination (mul_pos h18 h21) - ex71
    have h23 : (0:ℝ) ≤ x72 := by linear_combination h8 - h7
    have h24 : (0:ℝ) ≤ x73 := by linear_combination h23 - (max_yes ex73 c0)
    have h25 : (0:ℝ) < x74 := by linear_combination h22 + h24 - ex74
    have h26 : (0:ℝ) < x75 := by linear_combination (mul_pos h17 h25) - ex75
    have h27 : (0:ℝ) < s7*u13 := by linear_combination h26 + h11
    have h28 : (s7*u13)*x76 = 1 := by linear_combination (rcp_rel ex76 h26.ne') + (-x76)*h11
    have h29 : 1 - 5/4*s7*u13*x76 + 1/4*s7^(2:ℕ)*u13^(2:ℕ)*x76^(2:ℕ) = 0 := zero_of_mul (pow_pos h27 2).ne' (by linear_combination ((-5/4*s7*u13)*(s7*u13)^(1:ℕ)*(((s7*u13)*x76)^(0:ℕ)) + (1/4*s7^(2:ℕ)*u13^(2:ℕ))*(s7*u13)^(0:ℕ)*(((s7*u13)*x76)^(0:ℕ) + ((s7*u13)*x76)^(1:ℕ)))*h28)
    have h30 : s7*x76 - s7^(2:ℕ)*u13*x76^(2:ℕ) = 0 := zero_of_mul (pow_pos h27 2).ne' (by linear_combination ((s7)*(s7*u13)^(1:ℕ)*(((s7*u13)*x76)^(0:ℕ)) + (-s7^(2:ℕ)*u13)*(s7*u13)^(0:ℕ)*(((s7*u13)*x76)^(0:ℕ) + ((s7*u13)*x76)^(1:ℕ)))*h28)
    have h31 : 4 - 5*s7*u13*x76 - s7*u14*x76 + s7^(2:ℕ)*u13*u14*x76^(2:ℕ) + s7^(2:ℕ)*u13^(2:ℕ)*x76^(2:ℕ) = 0 := by linear_combination (4)*h29 + (-u14)*h30
    have h32 : y8 = y9 := by linear_combination h16 - ey9 + h31
    exact h32

/-- one bound is tight 7 -/
def Fact20 (s u n : Nat → ℝ) : Prop := (((1:ℝ) - ((u 13) * ((s 7) * (n 7)))) * ((4:ℝ) - (((u 13) + (u 14)) * ((s 7) * (n 7))))) = (0:ℝ)

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  rw [← (Graph.input wf s u 13 22 rfl rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.input wf s u 14 23 rfl rfl)]
  exact core20 (g.valR s u 7) (g.valR s u 22) (g.valR s u 23) (g.valR s u 36) (g.valR s u 65) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 82) _ (1:ℝ) (4:ℝ) _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 46 70 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 47 71 (.bin .mul 36 70) rfl rfl) (Graph.row wf s u 48 72 (.bin .sub 22 71) rfl rfl) (Graph.row wf s u 49 73 (.bin .max 72 65) rfl rfl) (Graph.row wf s u 50 74 (.bin .add 71 73) rfl rfl) (Graph.row wf s u 51 75 (.bin .mul 7 74) rfl rfl) (Graph.row wf s u 52 76 (.una .rcp 75) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 14 ⟨.ge, 7, 82⟩ rfl) (h.get 44 ⟨.ge, 22, 36⟩ rfl) (h.get 46 ⟨.ge, 23, 36⟩ rfl) rfl (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core21 (s8 u13 u14 x36 x65 x70 x71 x77 x78 x79 x80 x81 x82 y0 y1 y2 : ℝ)
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (u13 + u14))
    (ex71 : x71 = (x36 * x70))
    (ex77 : x77 = (u14 - x71))
    (ex78 : x78 = (max x77 x65))
    (ex79 : x79 = (x71 + x78))
    (ex80 : x80 = (s8 * x79))
    (ex81 : x81 = x80⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g16 : x82 ≤ s8 + ((0:ℕ):ℝ)/2^0)
    (g44 : x36 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g46 : x36 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s8 * x81))
    (ey1 : y1 = (u14 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  have h0 : (0:ℝ) ≤ -1/8 + s8 := by linear_combination g16 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u13 := by linear_combination g44 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u14 := by linear_combination g46 - ex36
  have h6 : x71 = 1/4*u13 + 1/4*u14 := by linear_combination ex71 + (x70)*ex36 + (1/4)*ex70
  have h7 : x77 = -1/4*u13 + 3/4*u14 := by linear_combination ex77 - h6
  have h8 : (0:ℝ) ≤ 1/4*u13 - 3/4*u14 + x78 := by linear_combination ((le_max_left _ _).trans_eq ex78.symm) - h7
  have h9 : (0:ℝ) ≤ x78 := by linear_combination ((le_max_right _ _).trans_eq ex78.symm) - ex65
  have h10 : x79 = 1/4*u13 + 1/4*u14 + x78 := by linear_combination ex79 + h6
  have h11 : x80 = 1/4*s8*u13 + 1/4*s8*u14 + s8*x78 := by linear_combination ex80 + (s8)*h10
  have h12 : y1 = s8*u14*x81 := by linear_combination ey1 + (u14)*ey0
  have h13 : (0:ℝ) < s8 := by linear_combination h0
  have h14 : (0:ℝ) < u14 := by linear_combination h4
  have h15 : (0:ℝ) < x36 := by linear_combination -ex36
  have h16 : (0:ℝ) < u13 := by linear_combination h2
  have h17 : (0:ℝ) < x70 := by linear_combination h16 + h14 - ex70
  have h18 : (0:ℝ) < x71 := by linear_combination (mul_pos h15 h17) - ex71
  have h21 : (0:ℝ) < x79 := by linear_combination h18 + h9 - ex79
  have h22 : (0:ℝ) < x80 := by linear_combination (mul_pos h13 h21) - ex80
  have h24 : (0:ℝ) < 1/4*s8*u13 + 1/4*s8*u14 + s8*x78 := by linear_combination h22 + h11
  have h25 : (1/4*s8*u13 + 1/4*s8*u14 + s8*x78)*x81 = 1 := by linear_combination (rcp_rel ex81 h22.ne') + (-x81)*h11
  have h26 : (0:ℝ) ≤ 1/4*s8*u13 - 3/4*s8*u14 + s8*x78 := by linear_combination (mul_nonneg h13.le h8)
  have h27 : (0:ℝ) ≤ 1 - s8*u14*x81 := nonneg_of_mul (pow_pos h24 1) (by linear_combination h26 + (-((-s8*u14)*(1/4*s8*u13 + 1/4*s8*u14 + s8*x78)^(0:ℕ)*(((1/4*s8*u13 + 1/4*s8*u14 + s8*x78)*x81)^(0:ℕ))))*h25)
  have h28 : y1 ≤ y2 := by linear_combination h27 + h12 - ey2
  exact h28

/-- local normal bound 8 -/
def Fact21 (s u n : Nat → ℝ) : Prop := ((u 14) * ((s 8) * (n 8))) ≤ (1:ℝ)

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  rw [← (Graph.input wf s u 14 23 rfl rfl), ← (Graph.state wf s u 8 rfl)]
  exact core21 (g.valR s u 8) (g.valR s u 22) (g.valR s u 23) (g.valR s u 36) (g.valR s u 65) (g.valR s u 70) (g.valR s u 71) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) _ _ (1:ℝ) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 46 70 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 47 71 (.bin .mul 36 70) rfl rfl) (Graph.row wf s u 53 77 (.bin .sub 23 71) rfl rfl) (Graph.row wf s u 54 78 (.bin .max 77 65) rfl rfl) (Graph.row wf s u 55 79 (.bin .add 71 78) rfl rfl) (Graph.row wf s u 56 80 (.bin .mul 8 79) rfl rfl) (Graph.row wf s u 57 81 (.una .rcp 80) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 16 ⟨.ge, 8, 82⟩ rfl) (h.get 44 ⟨.ge, 22, 36⟩ rfl) (h.get 46 ⟨.ge, 23, 36⟩ rfl) rfl rfl (by norm_num)

theorem core22 (s8 u13 u14 x36 x65 x70 x71 x77 x78 x79 x80 x81 x82 y0 y1 y2 y3 : ℝ)
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (u13 + u14))
    (ex71 : x71 = (x36 * x70))
    (ex78 : x78 = (max x77 x65))
    (ex79 : x79 = (x71 + x78))
    (ex80 : x80 = (s8 * x79))
    (ex81 : x81 = x80⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g16 : x82 ≤ s8 + ((0:ℕ):ℝ)/2^0)
    (g44 : x36 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g46 : x36 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u13 + u14))
    (ey1 : y1 = (s8 * x81))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 ≤ y3 := by
  have h0 : (0:ℝ) ≤ -1/8 + s8 := by linear_combination g16 - ex82
  have h2 : (0:ℝ) ≤ -1/4 + u13 := by linear_combination g44 - ex36
  have h4 : (0:ℝ) ≤ -1/4 + u14 := by linear_combination g46 - ex36
  have h6 : x71 = 1/4*u13 + 1/4*u14 := by linear_combination ex71 + (x70)*ex36 + (1/4)*ex70
  have h9 : (0:ℝ) ≤ x78 := by linear_combination ((le_max_right _ _).trans_eq ex78.symm) - ex65
  have h10 : x79 = 1/4*u13 + 1/4*u14 + x78 := by linear_combination ex79 + h6
  have h11 : x80 = 1/4*s8*u13 + 1/4*s8*u14 + s8*x78 := by linear_combination ex80 + (s8)*h10
  have h12 : y2 = s8*u13*x81 + s8*u14*x81 := by linear_combination ey2 + (y1)*ey0 + (u13 + u14)*ey1
  have h13 : (0:ℝ) < s8 := by linear_combination h0
  have h14 : (0:ℝ) < u13 := by linear_combination h2
  have h15 : (0:ℝ) < x36 := by linear_combination -ex36
  have h16 : (0:ℝ) < u14 := by linear_combination h4
  have h17 : (0:ℝ) < x70 := by linear_combination h14 + h16 - ex70
  have h18 : (0:ℝ) < x71 := by linear_combination (mul_pos h15 h17) - ex71
  have h21 : (0:ℝ) < x79 := by linear_combination h18 + h9 - ex79
  have h22 : (0:ℝ) < x80 := by linear_combination (mul_pos h13 h21) - ex80
  have h24 : (0:ℝ) < 1/4*s8*u13 + 1/4*s8*u14 + s8*x78 := by linear_combination h22 + h11
  have h25 : (1/4*s8*u13 + 1/4*s8*u14 + s8*x78)*x81 = 1 := by linear_combination (rcp_rel ex81 h22.ne') + (-x81)*h11
  have h26 : (0:ℝ) ≤ 4*s8*x78 := by linear_combination 4*(mul_nonneg h13.le h9)
  have h27 : (0:ℝ) ≤ 4 - s8*u13*x81 - s8*u14*x81 := nonneg_of_mul (pow_pos h24 1) (by linear_combination h26 + (-((-s8*u13 - s8*u14)*(1/4*s8*u13 + 1/4*s8*u14 + s8*x78)^(0:ℕ)*(((1/4*s8*u13 + 1/4*s8*u14 + s8*x78)*x81)^(0:ℕ))))*h25)
  have h28 : y2 ≤ y3 := by linear_combination h27 + h12 - ey3
  exact h28

/-- pooled normal bound 8 -/
def Fact22 (s u n : Nat → ℝ) : Prop := (((u 13) + (u 14)) * ((s 8) * (n 8))) ≤ (4:ℝ)

theorem fact22 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact22 s u (g.stepR u s) := by
  unfold Fact22
  rw [← (Graph.input wf s u 13 22 rfl rfl), ← (Graph.input wf s u 14 23 rfl rfl), ← (Graph.state wf s u 8 rfl)]
  exact core22 (g.valR s u 8) (g.valR s u 22) (g.valR s u 23) (g.valR s u 36) (g.valR s u 65) (g.valR s u 70) (g.valR s u 71) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) _ _ _ (4:ℝ) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 46 70 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 47 71 (.bin .mul 36 70) rfl rfl) (Graph.row wf s u 54 78 (.bin .max 77 65) rfl rfl) (Graph.row wf s u 55 79 (.bin .add 71 78) rfl rfl) (Graph.row wf s u 56 80 (.bin .mul 8 79) rfl rfl) (Graph.row wf s u 57 81 (.una .rcp 80) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 16 ⟨.ge, 8, 82⟩ rfl) (h.get 44 ⟨.ge, 22, 36⟩ rfl) (h.get 46 ⟨.ge, 23, 36⟩ rfl) rfl rfl rfl (by norm_num)

theorem core23 (s8 u13 u14 x36 x65 x70 x71 x77 x78 x79 x80 x81 x82 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex65 : x65 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (u13 + u14))
    (ex71 : x71 = (x36 * x70))
    (ex77 : x77 = (u14 - x71))
    (ex78 : x78 = (max x77 x65))
    (ex79 : x79 = (x71 + x78))
    (ex80 : x80 = (s8 * x79))
    (ex81 : x81 = x80⁻¹)
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g16 : x82 ≤ s8 + ((0:ℕ):ℝ)/2^0)
    (g44 : x36 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g46 : x36 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u13 + u14))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (s8 * x81))
    (ey4 : y4 = (u14 * y3))
    (ey5 : y5 = (y0 * y3))
    (ey6 : y6 = (y1 - y4))
    (ey7 : y7 = (y2 - y5))
    (ey8 : y8 = (y6 * y7))
    (ey9 : y9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y8 = y9 := by
  rcases lt_or_ge x77 x65 with c0 | c0
  · have h0 : (0:ℝ) ≤ -1/8 + s8 := by linear_combination g16 - ex82
    have h2 : (0:ℝ) ≤ -1/4 + u13 := by linear_combination g44 - ex36
    have h4 : (0:ℝ) ≤ -1/4 + u14 := by linear_combination g46 - ex36
    have h6 : x71 = 1/4*u13 + 1/4*u14 := by linear_combination ex71 + (x70)*ex36 + (1/4)*ex70
    have h9 : x78 = 0 := by linear_combination (max_no ex78 c0.le) + ex65
    have h10 : x79 = 1/4*u13 + 1/4*u14 := by linear_combination ex79 + h6 + h9
    have h11 : x80 = 1/4*s8*u13 + 1/4*s8*u14 := by linear_combination ex80 + (s8)*h10
    have h12 : y4 = s8*u14*x81 := by linear_combination ey4 + (u14)*ey3
    have h13 : y5 = s8*u13*x81 + s8*u14*x81 := by linear_combination ey5 + (y3)*ey0 + (u13 + u14)*ey3
    have h14 : y6 = 1 - s8*u14*x81 := by linear_combination ey6 + ey1 - h12
    have h15 : y7 = 4 - s8*u13*x81 - s8*u14*x81 := by linear_combination ey7 + ey2 - h13
    have h16 : y8 = 4 - s8*u13*x81 - 5*s8*u14*x81 + s8^(2:ℕ)*u13*u14*x81^(2:ℕ) + s8^(2:ℕ)*u14^(2:ℕ)*x81^(2:ℕ) := by linear_combination ey8 + (y7)*h14 + (1 - s8*u14*x81)*h15
    have h17 : (0:ℝ) < s8 := by linear_combination h0
    have h18 : (0:ℝ) < x36 := by linear_combination -ex36
    have h19 : (0:ℝ) < u13 := by linear_combination h2
    have h20 : (0:ℝ) < u14 := by linear_combination h4
    have h21 : (0:ℝ) < x70 := by linear_combination h19 + h20 - ex70
    have h22 : (0:ℝ) < x71 := by linear_combination (mul_pos h18 h21) - ex71
    have h23 : (0:ℝ) ≤ x65 := by linear_combination -ex65
    have h25 : (0:ℝ) ≤ x78 := by linear_combination h23 - (max_no ex78 c0.le)
    have h26 : (0:ℝ) < x79 := by linear_combination h22 + h25 - ex79
    have h27 : (0:ℝ) < x80 := by linear_combination (mul_pos h17 h26) - ex80
    have h28 : (0:ℝ) < 1/4*s8*u13 + 1/4*s8*u14 := by linear_combination h27 + h11
    have h29 : (1/4*s8*u13 + 1/4*s8*u14)*x81 = 1 := by linear_combination (rcp_rel ex81 h27.ne') + (-x81)*h11
    have h30 : 4 - s8*u13*x81 - 5*s8*u14*x81 + s8^(2:ℕ)*u13*u14*x81^(2:ℕ) + s8^(2:ℕ)*u14^(2:ℕ)*x81^(2:ℕ) = 0 := zero_of_mul (pow_pos h28 2).ne' (by linear_combination ((-s8*u13 - 5*s8*u14)*(1/4*s8*u13 + 1/4*s8*u14)^(1:ℕ)*(((1/4*s8*u13 + 1/4*s8*u14)*x81)^(0:ℕ)) + (s8^(2:ℕ)*u13*u14 + s8^(2:ℕ)*u14^(2:ℕ))*(1/4*s8*u13 + 1/4*s8*u14)^(0:ℕ)*(((1/4*s8*u13 + 1/4*s8*u14)*x81)^(0:ℕ) + ((1/4*s8*u13 + 1/4*s8*u14)*x81)^(1:ℕ)))*h29)
    have h31 : y8 = y9 := by linear_combination h16 - ey9 + h30
    exact h31
  · have h0 : (0:ℝ) ≤ -1/8 + s8 := by linear_combination g16 - ex82
    have h2 : (0:ℝ) ≤ -1/4 + u13 := by linear_combination g44 - ex36
    have h4 : (0:ℝ) ≤ -1/4 + u14 := by linear_combination g46 - ex36
    have h6 : x71 = 1/4*u13 + 1/4*u14 := by linear_combination ex71 + (x70)*ex36 + (1/4)*ex70
    have h7 : x77 = -1/4*u13 + 3/4*u14 := by linear_combination ex77 - h6
    have h8 : (0:ℝ) ≤ -1/4*u13 + 3/4*u14 := by linear_combination c0 - ex65 + h7
    have h9 : x78 = -1/4*u13 + 3/4*u14 := by linear_combination (max_yes ex78 c0) + h7
    have h10 : x79 = u14 := by linear_combination ex79 + h6 + h9
    have h11 : x80 = s8*u14 := by linear_combination ex80 + (s8)*h10
    have h12 : y4 = s8*u14*x81 := by linear_combination ey4 + (u14)*ey3
    have h13 : y5 = s8*u13*x81 + s8*u14*x81 := by linear_combination ey5 + (y3)*ey0 + (u13 + u14)*ey3
    have h14 : y6 = 1 - s8*u14*x81 := by linear_combination ey6 + ey1 - h12
    have h15 : y7 = 4 - s8*u13*x81 - s8*u14*x81 := by linear_combination ey7 + ey2 - h13
    have h16 : y8 = 4 - s8*u13*x81 - 5*s8*u14*x81 + s8^(2:ℕ)*u13*u14*x81^(2:ℕ) + s8^(2:ℕ)*u14^(2:ℕ)*x81^(2:ℕ) := by linear_combination ey8 + (y7)*h14 + (1 - s8*u14*x81)*h15
    have h17 : (0:ℝ) < s8 := by linear_combination h0
    have h18 : (0:ℝ) < x36 := by linear_combination -ex36
    have h19 : (0:ℝ) < u13 := by linear_combination h2
    have h20 : (0:ℝ) < u14 := by linear_combination h4
    have h21 : (0:ℝ) < x70 := by linear_combination h19 + h20 - ex70
    have h22 : (0:ℝ) < x71 := by linear_combination (mul_pos h18 h21) - ex71
    have h23 : (0:ℝ) ≤ x77 := by linear_combination h8 - h7
    have h24 : (0:ℝ) ≤ x78 := by linear_combination h23 - (max_yes ex78 c0)
    have h25 : (0:ℝ) < x79 := by linear_combination h22 + h24 - ex79
    have h26 : (0:ℝ) < x80 := by linear_combination (mul_pos h17 h25) - ex80
    have h27 : (0:ℝ) < s8*u14 := by linear_combination h26 + h11
    have h28 : (s8*u14)*x81 = 1 := by linear_combination (rcp_rel ex81 h26.ne') + (-x81)*h11
    have h29 : 1 - 5/4*s8*u14*x81 + 1/4*s8^(2:ℕ)*u14^(2:ℕ)*x81^(2:ℕ) = 0 := zero_of_mul (pow_pos h27 2).ne' (by linear_combination ((-5/4*s8*u14)*(s8*u14)^(1:ℕ)*(((s8*u14)*x81)^(0:ℕ)) + (1/4*s8^(2:ℕ)*u14^(2:ℕ))*(s8*u14)^(0:ℕ)*(((s8*u14)*x81)^(0:ℕ) + ((s8*u14)*x81)^(1:ℕ)))*h28)
    have h30 : s8*x81 - s8^(2:ℕ)*u14*x81^(2:ℕ) = 0 := zero_of_mul (pow_pos h27 2).ne' (by linear_combination ((s8)*(s8*u14)^(1:ℕ)*(((s8*u14)*x81)^(0:ℕ)) + (-s8^(2:ℕ)*u14)*(s8*u14)^(0:ℕ)*(((s8*u14)*x81)^(0:ℕ) + ((s8*u14)*x81)^(1:ℕ)))*h28)
    have h31 : 4 - s8*u13*x81 - 5*s8*u14*x81 + s8^(2:ℕ)*u13*u14*x81^(2:ℕ) + s8^(2:ℕ)*u14^(2:ℕ)*x81^(2:ℕ) = 0 := by linear_combination (4)*h29 + (-u13)*h30
    have h32 : y8 = y9 := by linear_combination h16 - ey9 + h31
    exact h32

/-- one bound is tight 8 -/
def Fact23 (s u n : Nat → ℝ) : Prop := (((1:ℝ) - ((u 14) * ((s 8) * (n 8)))) * ((4:ℝ) - (((u 13) + (u 14)) * ((s 8) * (n 8))))) = (0:ℝ)

theorem fact23 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact23 s u (g.stepR u s) := by
  unfold Fact23
  rw [← (Graph.input wf s u 14 23 rfl rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.input wf s u 13 22 rfl rfl)]
  exact core23 (g.valR s u 8) (g.valR s u 22) (g.valR s u 23) (g.valR s u 36) (g.valR s u 65) (g.valR s u 70) (g.valR s u 71) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) _ (1:ℝ) (4:ℝ) _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 12 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 41 65 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 46 70 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 47 71 (.bin .mul 36 70) rfl rfl) (Graph.row wf s u 53 77 (.bin .sub 23 71) rfl rfl) (Graph.row wf s u 54 78 (.bin .max 77 65) rfl rfl) (Graph.row wf s u 55 79 (.bin .add 71 78) rfl rfl) (Graph.row wf s u 56 80 (.bin .mul 8 79) rfl rfl) (Graph.row wf s u 57 81 (.una .rcp 80) rfl rfl) (Graph.row wf s u 58 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 16 ⟨.ge, 8, 82⟩ rfl) (h.get 44 ⟨.ge, 22, 36⟩ rfl) (h.get 46 ⟨.ge, 23, 36⟩ rfl) rfl (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl (by norm_num)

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

def gPlan : Near.Plan := (.cut [.fwd 24 62] (71) (316912650057057350374175801344) (.cut [.back 71, .back 70, .fwd 72 10] (35) (2535301200456458802993406410752) (.leaf [.back 35, .back 34, .back 32, .back 30, .back 28, .back 26, .fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4]) (.cut [.fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4] (35) (5070602400912917605986812821504) (.leaf [.back 35, .back 34, .back 32, .back 30, .back 28, .back 26, .fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4]) (.leaf [.fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4]))) (.cut [.back 71, .fwd 72 10] (71) (633825300114114700748351602688) (.cut [.back 71, .back 70, .fwd 72 10] (35) (2535301200456458802993406410752) (.leaf [.back 35, .back 34, .back 32, .back 30, .back 28, .back 26, .fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4]) (.cut [.fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4] (35) (5070602400912917605986812821504) (.leaf [.back 35, .back 34, .back 32, .back 30, .back 28, .back 26, .fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4]) (.leaf [.fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4]))) (.cut [.back 71, .fwd 72 10] (35) (2535301200456458802993406410752) (.leaf [.back 35, .back 34, .back 32, .back 30, .back 28, .back 26, .fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4]) (.cut [.fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4] (35) (5070602400912917605986812821504) (.leaf [.back 35, .back 34, .back 32, .back 30, .back 28, .back 26, .fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4]) (.leaf [.fwd 37 1, .fwd 39 3, .fwd 43 3, .fwd 47 3, .fwd 51 3, .fwd 55 3, .fwd 59 1, .fwd 61 4, .fwd 66 4])))))
def gStep : StepCert := ⟨100, gPlan, [(0, 576717, 63), (1, 576717, 63), (2, 576717, 63), (3, 576717, 63), (4, 576717, 63), (5, 576717, 64), (6, 603587, 58), (7, 565249, 60), (8, 565249, 60)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0), (44, 0, 0), (45, 0, 0), (46, 0, 0), (47, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(576717, 63), (576717, 63), (576717, 63), (576717, 63), (576717, 63), (576717, 64), (603587, 58), (565249, 60), (565249, 60)], [], 1, [(576717, 63), (576717, 63), (576717, 63), (576717, 63), (576717, 63), (576717, 64), (603587, 58), (565249, 60), (565249, 60)], []⟩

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
def stepSource : Source := ⟨9, 15, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .state 8,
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
    .bin .mul 9 15,
    .bin .mul 10 16,
    .bin .add 24 25,
    .bin .mul 11 17,
    .bin .add 26 27,
    .bin .mul 12 18,
    .bin .add 28 29,
    .bin .mul 13 19,
    .bin .add 30 31,
    .bin .mul 14 20,
    .bin .add 21 33,
    .bin .add 22 23,
    .bin .add 32 34,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 36 37,
    .una .rcp 9,
    .bin .mul 38 39,
    .bin .mul 0 40,
    .una .rcp 41,
    .una .rcp 10,
    .bin .mul 38 43,
    .bin .mul 1 44,
    .una .rcp 45,
    .una .rcp 11,
    .bin .mul 38 47,
    .bin .mul 2 48,
    .una .rcp 49,
    .una .rcp 12,
    .bin .mul 38 51,
    .bin .mul 3 52,
    .una .rcp 53,
    .una .rcp 13,
    .bin .mul 38 55,
    .bin .mul 4 56,
    .una .rcp 57,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 36 59,
    .una .rcp 14,
    .bin .mul 60 61,
    .bin .mul 5 62,
    .una .rcp 63,
    .bin .sub 21 38,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 65 66,
    .bin .add 38 67,
    .bin .mul 6 68,
    .una .rcp 69,
    .bin .mul 35 37,
    .bin .sub 22 71,
    .bin .max 72 66,
    .bin .add 71 73,
    .bin .mul 7 74,
    .una .rcp 75,
    .bin .sub 23 71,
    .bin .max 77 66,
    .bin .add 71 78,
    .bin .mul 8 79,
    .una .rcp 80,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4010000000000000 (4) 1],
  [42, 46, 50, 54, 58, 64, 70, 76, 81], [⟨.ge, 0, 82⟩, ⟨.le, 0, 83⟩, ⟨.ge, 1, 82⟩, ⟨.le, 1, 83⟩, ⟨.ge, 2, 82⟩, ⟨.le, 2, 83⟩, ⟨.ge, 3, 82⟩, ⟨.le, 3, 83⟩, ⟨.ge, 4, 82⟩, ⟨.le, 4, 83⟩, ⟨.ge, 5, 82⟩, ⟨.le, 5, 83⟩, ⟨.ge, 6, 82⟩, ⟨.le, 6, 83⟩, ⟨.ge, 7, 82⟩, ⟨.le, 7, 83⟩, ⟨.ge, 8, 82⟩, ⟨.le, 8, 83⟩, ⟨.ge, 9, 37⟩, ⟨.le, 9, 84⟩, ⟨.ge, 10, 37⟩, ⟨.le, 10, 84⟩, ⟨.ge, 11, 37⟩, ⟨.le, 11, 84⟩, ⟨.ge, 12, 37⟩, ⟨.le, 12, 84⟩, ⟨.ge, 13, 37⟩, ⟨.le, 13, 84⟩, ⟨.ge, 14, 37⟩, ⟨.le, 14, 84⟩, ⟨.ge, 15, 37⟩, ⟨.le, 15, 85⟩, ⟨.ge, 16, 37⟩, ⟨.le, 16, 85⟩, ⟨.ge, 17, 37⟩, ⟨.le, 17, 85⟩, ⟨.ge, 18, 37⟩, ⟨.le, 18, 85⟩, ⟨.ge, 19, 37⟩, ⟨.le, 19, 85⟩, ⟨.ge, 20, 37⟩, ⟨.le, 20, 85⟩, ⟨.ge, 21, 37⟩, ⟨.le, 21, 85⟩, ⟨.ge, 22, 37⟩, ⟨.le, 22, 85⟩, ⟨.ge, 23, 37⟩, ⟨.le, 23, 85⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 70, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
