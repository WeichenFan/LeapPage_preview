import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 21, [
    .bin .add 4 5,
    .bin .add 6 25,
    .bin .add 7 26,
    .bin .add 8 27,
    .bin .add 9 28,
    .bin .add 10 29,
    .bin .add 11 30,
    .bin .add 12 31,
    .bin .add 13 32,
    .bin .add 14 33,
    .bin .add 15 34,
    .bin .add 16 35,
    .bin .add 17 36,
    .bin .add 18 37,
    .bin .add 19 38,
    .bin .add 20 39,
    .bin .add 21 40,
    .bin .add 22 41,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 42 43,
    .bin .mul 23 44,
    .una .neg 9,
    .bin .add 10 46,
    .una .neg 15,
    .bin .add 47 48,
    .una .neg 16,
    .bin .add 49 50,
    .una .neg 17,
    .bin .add 51 52,
    .una .neg 18,
    .bin .add 53 54,
    .bin .add 19 55,
    .bin .add 20 56,
    .bin .add 21 57,
    .bin .add 22 58,
    .una .rcp 44,
    .bin .mul 59 60,
    .una .rcp 24,
    .bin .mul 61 62,
    .una .neg 7,
    .bin .add 8 64,
    .una .neg 11,
    .bin .add 65 66,
    .una .neg 12,
    .bin .add 67 68,
    .bin .add 13 69,
    .bin .add 14 70,
    .bin .add 52 71,
    .bin .add 18 72,
    .una .neg 21,
    .bin .add 73 74,
    .bin .add 22 75,
    .bin .mul 60 76,
    .bin .mul 62 77,
    .una .neg 5,
    .bin .add 6 79,
    .bin .add 66 80,
    .bin .add 12 81,
    .una .neg 13,
    .bin .add 82 83,
    .bin .add 14 84,
    .bin .add 48 85,
    .bin .add 16 86,
    .una .neg 19,
    .bin .add 87 88,
    .bin .add 20 89,
    .bin .mul 60 90,
    .bin .mul 62 91,
    .lit 0xbf80000000000000 (-1) 128,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fa0000000000000 (1) 32,
    .lit 0x3fc0000000000000 (1) 8],
  [45, 63, 78, 92], [⟨.ge, 4, 93⟩, ⟨.le, 4, 94⟩, ⟨.ge, 5, 93⟩, ⟨.le, 5, 94⟩, ⟨.ge, 6, 93⟩, ⟨.le, 6, 94⟩, ⟨.ge, 7, 93⟩, ⟨.le, 7, 94⟩, ⟨.ge, 8, 93⟩, ⟨.le, 8, 94⟩, ⟨.ge, 9, 93⟩, ⟨.le, 9, 94⟩, ⟨.ge, 10, 93⟩, ⟨.le, 10, 94⟩, ⟨.ge, 11, 93⟩, ⟨.le, 11, 94⟩, ⟨.ge, 12, 93⟩, ⟨.le, 12, 94⟩, ⟨.ge, 13, 93⟩, ⟨.le, 13, 94⟩, ⟨.ge, 14, 93⟩, ⟨.le, 14, 94⟩, ⟨.ge, 15, 93⟩, ⟨.le, 15, 94⟩, ⟨.ge, 16, 93⟩, ⟨.le, 16, 94⟩, ⟨.ge, 17, 93⟩, ⟨.le, 17, 94⟩, ⟨.ge, 18, 93⟩, ⟨.le, 18, 94⟩, ⟨.ge, 19, 93⟩, ⟨.le, 19, 94⟩, ⟨.ge, 20, 93⟩, ⟨.le, 20, 94⟩, ⟨.ge, 21, 93⟩, ⟨.le, 21, 94⟩, ⟨.ge, 22, 93⟩, ⟨.le, 22, 94⟩, ⟨.ge, 23, 95⟩, ⟨.le, 23, 96⟩, ⟨.ge, 24, 97⟩, ⟨.le, 24, 98⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 195, 317, 51, [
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
    .ldF 313 7 0,
    .ldF 314 7 8,
    .ldF 315 7 16,
    .ldF 316 7 24,
    .cvta 13 2,
    .madw 15 1 168 13,
    .ldF 17 15 0,
    .ldF 18 15 8,
    .ldF 19 15 16,
    .ldF 20 15 24,
    .ldF 21 15 32,
    .ldF 22 15 40,
    .ldF 23 15 48,
    .ldF 24 15 56,
    .ldF 25 15 64,
    .ldF 26 15 72,
    .ldF 27 15 80,
    .ldF 28 15 88,
    .ldF 29 15 96,
    .ldF 30 15 104,
    .ldF 31 15 112,
    .ldF 32 15 120,
    .ldF 33 15 128,
    .ldF 34 15 136,
    .ldF 35 15 144,
    .ldF 36 15 152,
    .ldF 37 15 160,
    .bin .add 38 17 18,
    .bin .add 41 19 38,
    .bin .add 44 20 41,
    .bin .add 47 21 44,
    .bin .add 50 22 47,
    .bin .add 53 23 50,
    .bin .add 56 24 53,
    .bin .add 59 25 56,
    .bin .add 62 26 59,
    .bin .add 65 27 62,
    .bin .add 68 28 65,
    .bin .add 71 29 68,
    .bin .add 74 30 71,
    .bin .add 77 31 74,
    .bin .add 80 32 77,
    .bin .add 83 33 80,
    .bin .add 86 34 83,
    .bin .add 89 35 86,
    .immF 94 4607182418800017408,
    .bin .add 92 89 94,
    .bin .mul 95 36 92,
    .una .neg 98 22,
    .bin .add 100 23 98,
    .una .neg 103 28,
    .bin .add 105 100 103,
    .una .neg 108 29,
    .bin .add 110 105 108,
    .una .neg 113 30,
    .bin .add 115 110 113,
    .una .neg 118 31,
    .bin .add 120 115 118,
    .bin .add 123 32 120,
    .bin .add 126 33 123,
    .bin .add 129 34 126,
    .bin .add 132 35 129,
    .una .rcp 135 92,
    .bin .mul 137 132 135,
    .una .rcp 140 37,
    .bin .mul 142 137 140,
    .una .neg 145 20,
    .bin .add 147 21 145,
    .una .neg 150 24,
    .bin .add 152 147 150,
    .una .neg 155 25,
    .bin .add 157 152 155,
    .bin .add 160 26 157,
    .bin .add 163 27 160,
    .bin .add 166 113 163,
    .bin .add 169 31 166,
    .una .neg 172 34,
    .bin .add 174 169 172,
    .bin .add 177 35 174,
    .bin .mul 180 135 177,
    .bin .mul 183 140 180,
    .una .neg 186 18,
    .bin .add 188 19 186,
    .bin .add 191 150 188,
    .bin .add 194 25 191,
    .una .neg 197 26,
    .bin .add 199 194 197,
    .bin .add 202 27 199,
    .bin .add 205 103 202,
    .bin .add 208 29 205,
    .una .neg 211 32,
    .bin .add 213 208 211,
    .bin .add 216 33 213,
    .bin .mul 219 135 216,
    .bin .mul 222 140 219,
    .immF 298 13799029258263199744,
    .bit .ge 15 17 298,
    .imm32 194 1,
    .and32 16 194 15,
    .immF 300 4575657221408423936,
    .bit .le 19 17 300,
    .and32 20 16 19,
    .bit .ge 23 18 298,
    .and32 24 20 23,
    .bit .le 27 18 300,
    .and32 28 24 27,
    .bit .ge 31 19 298,
    .and32 32 28 31,
    .bit .le 35 19 300,
    .and32 36 32 35,
    .bit .ge 39 20 298,
    .and32 40 36 39,
    .bit .le 43 20 300,
    .and32 44 40 43,
    .bit .ge 47 21 298,
    .and32 48 44 47,
    .bit .le 51 21 300,
    .and32 52 48 51,
    .bit .ge 55 22 298,
    .and32 56 52 55,
    .bit .le 59 22 300,
    .and32 60 56 59,
    .bit .ge 63 23 298,
    .and32 64 60 63,
    .bit .le 67 23 300,
    .and32 68 64 67,
    .bit .ge 71 24 298,
    .and32 72 68 71,
    .bit .le 75 24 300,
    .and32 76 72 75,
    .bit .ge 79 25 298,
    .and32 80 76 79,
    .bit .le 83 25 300,
    .and32 84 80 83,
    .bit .ge 87 26 298,
    .and32 88 84 87,
    .bit .le 91 26 300,
    .and32 92 88 91,
    .bit .ge 95 27 298,
    .and32 96 92 95,
    .bit .le 99 27 300,
    .and32 100 96 99,
    .bit .ge 103 28 298,
    .and32 104 100 103,
    .bit .le 107 28 300,
    .and32 108 104 107,
    .bit .ge 111 29 298,
    .and32 112 108 111,
    .bit .le 115 29 300,
    .and32 116 112 115,
    .bit .ge 119 30 298,
    .and32 120 116 119,
    .bit .le 123 30 300,
    .and32 124 120 123,
    .bit .ge 127 31 298,
    .and32 128 124 127,
    .bit .le 131 31 300,
    .and32 132 128 131,
    .bit .ge 135 32 298,
    .and32 136 132 135,
    .bit .le 139 32 300,
    .and32 140 136 139,
    .bit .ge 143 33 298,
    .and32 144 140 143,
    .bit .le 147 33 300,
    .and32 148 144 147,
    .bit .ge 151 34 298,
    .and32 152 148 151,
    .bit .le 155 34 300,
    .and32 156 152 155,
    .bit .ge 159 35 298,
    .and32 160 156 159,
    .bit .le 163 35 300,
    .and32 164 160 163,
    .immF 302 4602678819172646912,
    .bit .ge 167 36 302,
    .and32 168 164 167,
    .immF 304 4611686018427387904,
    .bit .le 171 36 304,
    .and32 172 168 171,
    .immF 306 4584664420663164928,
    .bit .ge 175 37 306,
    .and32 176 172 175,
    .immF 308 4593671619917905920,
    .bit .le 179 37 308,
    .and32 180 176 179,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 194 1,
    .imm32 192 0], .next⟩,
  ⟨some 3, true, [
    .and32 194 194 180,
    .add32 192 192 1,
    .setpR .lt 3 192 8,
    .movF 313 95,
    .movF 314 142,
    .movF 315 183,
    .movF 316 222], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 38 3,
    .madw 40 1 32 38,
    .cvta 42 4,
    .madw 44 1 4 42,
    .stF 40 0 313,
    .stF 40 8 314,
    .stF 40 16 315,
    .stF 40 24 316,
    .st32 44 0 194], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 0, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 0, 38, 0, 0, 39, 0, 0, 40, 0, 0, 41, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(95, (.val 45)), (142, (.val 63)), (183, (.val 78)), (222, (.val 92))], [(194, (.flg true 0)), (180, (.flg false 4398046511103)), (192, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(313, (.val 0)), (314, (.val 1)), (315, (.val 2)), (316, (.val 3))], [(1, .env), (194, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x93 x95 y0 : ℝ)
    (ex25 : x25 = (u0 + u1))
    (ex26 : x26 = (u2 + x25))
    (ex27 : x27 = (u3 + x26))
    (ex28 : x28 = (u4 + x27))
    (ex29 : x29 = (u5 + x28))
    (ex30 : x30 = (u6 + x29))
    (ex31 : x31 = (u7 + x30))
    (ex32 : x32 = (u8 + x31))
    (ex33 : x33 = (u9 + x32))
    (ex34 : x34 = (u10 + x33))
    (ex35 : x35 = (u11 + x34))
    (ex36 : x36 = (u12 + x35))
    (ex37 : x37 = (u13 + x36))
    (ex38 : x38 = (u14 + x37))
    (ex39 : x39 = (u15 + x38))
    (ex40 : x40 = (u16 + x39))
    (ex41 : x41 = (u17 + x40))
    (ex42 : x42 = (u18 + x41))
    (ex43 : x43 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = (x42 + x43))
    (ex45 : x45 = (u19 * x44))
    (ex93 : x93 = ((-1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex95 : x95 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x93 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x93 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x93 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x93 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x93 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x93 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g12 : x93 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x93 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g16 : x93 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g18 : x93 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g20 : x93 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g22 : x93 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g24 : x93 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g26 : x93 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g28 : x93 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g30 : x93 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g32 : x93 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g34 : x93 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g36 : x93 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g38 : x95 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x45 := by
  have h0 : (0:ℝ) ≤ 1/128 + u0 := by linear_combination g0 - ex93
  have h2 : (0:ℝ) ≤ 1/128 + u1 := by linear_combination g2 - ex93
  have h4 : (0:ℝ) ≤ 1/128 + u2 := by linear_combination g4 - ex93
  have h6 : (0:ℝ) ≤ 1/128 + u3 := by linear_combination g6 - ex93
  have h8 : (0:ℝ) ≤ 1/128 + u4 := by linear_combination g8 - ex93
  have h10 : (0:ℝ) ≤ 1/128 + u5 := by linear_combination g10 - ex93
  have h12 : (0:ℝ) ≤ 1/128 + u6 := by linear_combination g12 - ex93
  have h14 : (0:ℝ) ≤ 1/128 + u7 := by linear_combination g14 - ex93
  have h16 : (0:ℝ) ≤ 1/128 + u8 := by linear_combination g16 - ex93
  have h18 : (0:ℝ) ≤ 1/128 + u9 := by linear_combination g18 - ex93
  have h20 : (0:ℝ) ≤ 1/128 + u10 := by linear_combination g20 - ex93
  have h22 : (0:ℝ) ≤ 1/128 + u11 := by linear_combination g22 - ex93
  have h24 : (0:ℝ) ≤ 1/128 + u12 := by linear_combination g24 - ex93
  have h26 : (0:ℝ) ≤ 1/128 + u13 := by linear_combination g26 - ex93
  have h28 : (0:ℝ) ≤ 1/128 + u14 := by linear_combination g28 - ex93
  have h30 : (0:ℝ) ≤ 1/128 + u15 := by linear_combination g30 - ex93
  have h32 : (0:ℝ) ≤ 1/128 + u16 := by linear_combination g32 - ex93
  have h34 : (0:ℝ) ≤ 1/128 + u17 := by linear_combination g34 - ex93
  have h36 : (0:ℝ) ≤ 1/128 + u18 := by linear_combination g36 - ex93
  have h38 : (0:ℝ) ≤ -1/2 + u19 := by linear_combination g38 - ex95
  have h40 : x26 = u0 + u1 + u2 := by linear_combination ex26 + ex25
  have h41 : x27 = u0 + u1 + u2 + u3 := by linear_combination ex27 + h40
  have h42 : x28 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex28 + h41
  have h43 : x29 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex29 + h42
  have h44 : x30 = u0 + u1 + u2 + u3 + u4 + u5 + u6 := by linear_combination ex30 + h43
  have h45 : x31 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 := by linear_combination ex31 + h44
  have h46 : x32 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 := by linear_combination ex32 + h45
  have h47 : x33 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex33 + h46
  have h48 : x34 = u0 + u1 + u10 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex34 + h47
  have h49 : x35 = u0 + u1 + u10 + u11 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex35 + h48
  have h50 : x36 = u0 + u1 + u10 + u11 + u12 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex36 + h49
  have h51 : x37 = u0 + u1 + u10 + u11 + u12 + u13 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex37 + h50
  have h52 : x38 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex38 + h51
  have h53 : x39 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex39 + h52
  have h54 : x40 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex40 + h53
  have h55 : x41 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex41 + h54
  have h56 : x42 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex42 + h55
  have h57 : x44 = 1 + u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex44 + h56 + ex43
  have h58 : x45 = u0*u19 + u1*u19 + u10*u19 + u11*u19 + u12*u19 + u13*u19 + u14*u19 + u15*u19 + u16*u19 + u17*u19 + u18*u19 + u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ex45 + (u19)*h57
  have h59 : (0:ℝ) < u19 := by linear_combination h38
  have h60 : (0:ℝ) < 1 + u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination h0 + h2 + h4 + h6 + h8 + h10 + h12 + h14 + h16 + h18 + h20 + h22 + h24 + h26 + h28 + h30 + h32 + h34 + h36
  have h61 : (0:ℝ) < u0*u19 + u1*u19 + u10*u19 + u11*u19 + u12*u19 + u13*u19 + u14*u19 + u15*u19 + u16*u19 + u17*u19 + u18*u19 + u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination (mul_pos h59 h60)
  have h62 : y0 < x45 := by linear_combination h61 + ey0 - h58
  exact h62

/-- positive density -/
def Fact0 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 93) (g.valR s u 95) (0:ℝ) (Graph.row wf s u 0 25 (.bin .add 4 5) rfl rfl) (Graph.row wf s u 1 26 (.bin .add 6 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 7 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .add 8 27) rfl rfl) (Graph.row wf s u 4 29 (.bin .add 9 28) rfl rfl) (Graph.row wf s u 5 30 (.bin .add 10 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .add 11 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 12 31) rfl rfl) (Graph.row wf s u 8 33 (.bin .add 13 32) rfl rfl) (Graph.row wf s u 9 34 (.bin .add 14 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 15 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .add 16 35) rfl rfl) (Graph.row wf s u 12 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s u 13 38 (.bin .add 18 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .add 19 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 20 39) rfl rfl) (Graph.row wf s u 16 41 (.bin .add 21 40) rfl rfl) (Graph.row wf s u 17 42 (.bin .add 22 41) rfl rfl) (Graph.row wf s u 18 43 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 19 44 (.bin .add 42 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .mul 23 44) rfl rfl) (Graph.row wf s u 68 93 (.lit 0xbf80000000000000 (-1) 128) rfl rfl) (Graph.row wf s u 70 95 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 0 ⟨.ge, 4, 93⟩ rfl) (h.get 2 ⟨.ge, 5, 93⟩ rfl) (h.get 4 ⟨.ge, 6, 93⟩ rfl) (h.get 6 ⟨.ge, 7, 93⟩ rfl) (h.get 8 ⟨.ge, 8, 93⟩ rfl) (h.get 10 ⟨.ge, 9, 93⟩ rfl) (h.get 12 ⟨.ge, 10, 93⟩ rfl) (h.get 14 ⟨.ge, 11, 93⟩ rfl) (h.get 16 ⟨.ge, 12, 93⟩ rfl) (h.get 18 ⟨.ge, 13, 93⟩ rfl) (h.get 20 ⟨.ge, 14, 93⟩ rfl) (h.get 22 ⟨.ge, 15, 93⟩ rfl) (h.get 24 ⟨.ge, 16, 93⟩ rfl) (h.get 26 ⟨.ge, 17, 93⟩ rfl) (h.get 28 ⟨.ge, 18, 93⟩ rfl) (h.get 30 ⟨.ge, 19, 93⟩ rfl) (h.get 32 ⟨.ge, 20, 93⟩ rfl) (h.get 34 ⟨.ge, 21, 93⟩ rfl) (h.get 36 ⟨.ge, 22, 93⟩ rfl) (h.get 38 ⟨.ge, 23, 95⟩ rfl) (by norm_num)

theorem core1 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 : ℝ)
    (ex25 : x25 = (u0 + u1))
    (ex26 : x26 = (u2 + x25))
    (ex27 : x27 = (u3 + x26))
    (ex28 : x28 = (u4 + x27))
    (ex29 : x29 = (u5 + x28))
    (ex30 : x30 = (u6 + x29))
    (ex31 : x31 = (u7 + x30))
    (ex32 : x32 = (u8 + x31))
    (ex33 : x33 = (u9 + x32))
    (ex34 : x34 = (u10 + x33))
    (ex35 : x35 = (u11 + x34))
    (ex36 : x36 = (u12 + x35))
    (ex37 : x37 = (u13 + x36))
    (ex38 : x38 = (u14 + x37))
    (ex39 : x39 = (u15 + x38))
    (ex40 : x40 = (u16 + x39))
    (ex41 : x41 = (u17 + x40))
    (ex42 : x42 = (u18 + x41))
    (ex43 : x43 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = (x42 + x43))
    (ex45 : x45 = (u19 * x44))
    (ey0 : y0 = (x45 - u19))
    (ey1 : y1 = (u0 * u19))
    (ey2 : y2 = (u1 * u19))
    (ey3 : y3 = (u2 * u19))
    (ey4 : y4 = (u3 * u19))
    (ey5 : y5 = (u4 * u19))
    (ey6 : y6 = (u5 * u19))
    (ey7 : y7 = (u6 * u19))
    (ey8 : y8 = (u7 * u19))
    (ey9 : y9 = (u8 * u19))
    (ey10 : y10 = (u9 * u19))
    (ey11 : y11 = (u10 * u19))
    (ey12 : y12 = (u11 * u19))
    (ey13 : y13 = (u12 * u19))
    (ey14 : y14 = (u13 * u19))
    (ey15 : y15 = (u14 * u19))
    (ey16 : y16 = (u15 * u19))
    (ey17 : y17 = (u16 * u19))
    (ey18 : y18 = (u17 * u19))
    (ey19 : y19 = (u18 * u19))
    (ey20 : y20 = (y1 + y2))
    (ey21 : y21 = (y3 + y20))
    (ey22 : y22 = (y4 + y21))
    (ey23 : y23 = (y5 + y22))
    (ey24 : y24 = (y6 + y23))
    (ey25 : y25 = (y7 + y24))
    (ey26 : y26 = (y8 + y25))
    (ey27 : y27 = (y9 + y26))
    (ey28 : y28 = (y10 + y27))
    (ey29 : y29 = (y11 + y28))
    (ey30 : y30 = (y12 + y29))
    (ey31 : y31 = (y13 + y30))
    (ey32 : y32 = (y14 + y31))
    (ey33 : y33 = (y15 + y32))
    (ey34 : y34 = (y16 + y33))
    (ey35 : y35 = (y17 + y34))
    (ey36 : y36 = (y18 + y35))
    (ey37 : y37 = (y19 + y36))
    : y0 = y37 := by
  have h40 : x26 = u0 + u1 + u2 := by linear_combination ex26 + ex25
  have h41 : x27 = u0 + u1 + u2 + u3 := by linear_combination ex27 + h40
  have h42 : x28 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex28 + h41
  have h43 : x29 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex29 + h42
  have h44 : x30 = u0 + u1 + u2 + u3 + u4 + u5 + u6 := by linear_combination ex30 + h43
  have h45 : x31 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 := by linear_combination ex31 + h44
  have h46 : x32 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 := by linear_combination ex32 + h45
  have h47 : x33 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex33 + h46
  have h48 : x34 = u0 + u1 + u10 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex34 + h47
  have h49 : x35 = u0 + u1 + u10 + u11 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex35 + h48
  have h50 : x36 = u0 + u1 + u10 + u11 + u12 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex36 + h49
  have h51 : x37 = u0 + u1 + u10 + u11 + u12 + u13 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex37 + h50
  have h52 : x38 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex38 + h51
  have h53 : x39 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex39 + h52
  have h54 : x40 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex40 + h53
  have h55 : x41 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex41 + h54
  have h56 : x42 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex42 + h55
  have h57 : x44 = 1 + u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex44 + h56 + ex43
  have h58 : x45 = u0*u19 + u1*u19 + u10*u19 + u11*u19 + u12*u19 + u13*u19 + u14*u19 + u15*u19 + u16*u19 + u17*u19 + u18*u19 + u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ex45 + (u19)*h57
  have h59 : y20 = u0*u19 + u1*u19 := by linear_combination ey20 + ey1 + ey2
  have h60 : y21 = u0*u19 + u1*u19 + u19*u2 := by linear_combination ey21 + ey3 + h59
  have h61 : y22 = u0*u19 + u1*u19 + u19*u2 + u19*u3 := by linear_combination ey22 + ey4 + h60
  have h62 : y23 = u0*u19 + u1*u19 + u19*u2 + u19*u3 + u19*u4 := by linear_combination ey23 + ey5 + h61
  have h63 : y24 = u0*u19 + u1*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 := by linear_combination ey24 + ey6 + h62
  have h64 : y25 = u0*u19 + u1*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 := by linear_combination ey25 + ey7 + h63
  have h65 : y26 = u0*u19 + u1*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 := by linear_combination ey26 + ey8 + h64
  have h66 : y27 = u0*u19 + u1*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 := by linear_combination ey27 + ey9 + h65
  have h67 : y28 = u0*u19 + u1*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ey28 + ey10 + h66
  have h68 : y29 = u0*u19 + u1*u19 + u10*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ey29 + ey11 + h67
  have h69 : y30 = u0*u19 + u1*u19 + u10*u19 + u11*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ey30 + ey12 + h68
  have h70 : y31 = u0*u19 + u1*u19 + u10*u19 + u11*u19 + u12*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ey31 + ey13 + h69
  have h71 : y32 = u0*u19 + u1*u19 + u10*u19 + u11*u19 + u12*u19 + u13*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ey32 + ey14 + h70
  have h72 : y33 = u0*u19 + u1*u19 + u10*u19 + u11*u19 + u12*u19 + u13*u19 + u14*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ey33 + ey15 + h71
  have h73 : y34 = u0*u19 + u1*u19 + u10*u19 + u11*u19 + u12*u19 + u13*u19 + u14*u19 + u15*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ey34 + ey16 + h72
  have h74 : y35 = u0*u19 + u1*u19 + u10*u19 + u11*u19 + u12*u19 + u13*u19 + u14*u19 + u15*u19 + u16*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ey35 + ey17 + h73
  have h75 : y36 = u0*u19 + u1*u19 + u10*u19 + u11*u19 + u12*u19 + u13*u19 + u14*u19 + u15*u19 + u16*u19 + u17*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ey36 + ey18 + h74
  have h76 : y0 = u0*u19 + u1*u19 + u10*u19 + u11*u19 + u12*u19 + u13*u19 + u14*u19 + u15*u19 + u16*u19 + u17*u19 + u18*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ey0 + h58
  have h77 : y37 = u0*u19 + u1*u19 + u10*u19 + u11*u19 + u12*u19 + u13*u19 + u14*u19 + u15*u19 + u16*u19 + u17*u19 + u18*u19 + u19*u2 + u19*u3 + u19*u4 + u19*u5 + u19*u6 + u19*u7 + u19*u8 + u19*u9 := by linear_combination ey37 + ey19 + h75
  have h78 : y0 = y37 := by linear_combination h76 - h77
  exact h78

/-- density balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 0) - (u 19)) = (((u 18) * (u 19)) + (((u 17) * (u 19)) + (((u 16) * (u 19)) + (((u 15) * (u 19)) + (((u 14) * (u 19)) + (((u 13) * (u 19)) + (((u 12) * (u 19)) + (((u 11) * (u 19)) + (((u 10) * (u 19)) + (((u 9) * (u 19)) + (((u 8) * (u 19)) + (((u 7) * (u 19)) + (((u 6) * (u 19)) + (((u 5) * (u 19)) + (((u 4) * (u 19)) + (((u 3) * (u 19)) + (((u 2) * (u 19)) + (((u 0) * (u 19)) + ((u 1) * (u 19))))))))))))))))))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 19 23 rfl rfl), ← (Graph.input wf s u 18 22 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 15 19 rfl rfl), ← (Graph.input wf s u 14 18 rfl rfl), ← (Graph.input wf s u 13 17 rfl rfl), ← (Graph.input wf s u 12 16 rfl rfl), ← (Graph.input wf s u 11 15 rfl rfl), ← (Graph.input wf s u 10 14 rfl rfl), ← (Graph.input wf s u 9 13 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 1 5 rfl rfl)]
  exact core1 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 25 (.bin .add 4 5) rfl rfl) (Graph.row wf s u 1 26 (.bin .add 6 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 7 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .add 8 27) rfl rfl) (Graph.row wf s u 4 29 (.bin .add 9 28) rfl rfl) (Graph.row wf s u 5 30 (.bin .add 10 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .add 11 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 12 31) rfl rfl) (Graph.row wf s u 8 33 (.bin .add 13 32) rfl rfl) (Graph.row wf s u 9 34 (.bin .add 14 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 15 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .add 16 35) rfl rfl) (Graph.row wf s u 12 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s u 13 38 (.bin .add 18 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .add 19 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 20 39) rfl rfl) (Graph.row wf s u 16 41 (.bin .add 21 40) rfl rfl) (Graph.row wf s u 17 42 (.bin .add 22 41) rfl rfl) (Graph.row wf s u 18 43 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 19 44 (.bin .add 42 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .mul 23 44) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x93 x97 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 : ℝ)
    (ex25 : x25 = (u0 + u1))
    (ex26 : x26 = (u2 + x25))
    (ex27 : x27 = (u3 + x26))
    (ex28 : x28 = (u4 + x27))
    (ex29 : x29 = (u5 + x28))
    (ex30 : x30 = (u6 + x29))
    (ex31 : x31 = (u7 + x30))
    (ex32 : x32 = (u8 + x31))
    (ex33 : x33 = (u9 + x32))
    (ex34 : x34 = (u10 + x33))
    (ex35 : x35 = (u11 + x34))
    (ex36 : x36 = (u12 + x35))
    (ex37 : x37 = (u13 + x36))
    (ex38 : x38 = (u14 + x37))
    (ex39 : x39 = (u15 + x38))
    (ex40 : x40 = (u16 + x39))
    (ex41 : x41 = (u17 + x40))
    (ex42 : x42 = (u18 + x41))
    (ex43 : x43 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = (x42 + x43))
    (ex45 : x45 = (u19 * x44))
    (ex46 : x46 = (-u5))
    (ex47 : x47 = (u6 + x46))
    (ex48 : x48 = (-u11))
    (ex49 : x49 = (x47 + x48))
    (ex50 : x50 = (-u12))
    (ex51 : x51 = (x49 + x50))
    (ex52 : x52 = (-u13))
    (ex53 : x53 = (x51 + x52))
    (ex54 : x54 = (-u14))
    (ex55 : x55 = (x53 + x54))
    (ex56 : x56 = (u15 + x55))
    (ex57 : x57 = (u16 + x56))
    (ex58 : x58 = (u17 + x57))
    (ex59 : x59 = (u18 + x58))
    (ex60 : x60 = x44⁻¹)
    (ex61 : x61 = (x59 * x60))
    (ex62 : x62 = u20⁻¹)
    (ex63 : x63 = (x61 * x62))
    (ex93 : x93 = ((-1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex97 : x97 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g0 : x93 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x93 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x93 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x93 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x93 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x93 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g12 : x93 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x93 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g16 : x93 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g18 : x93 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g20 : x93 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g22 : x93 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g24 : x93 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g26 : x93 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g28 : x93 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g30 : x93 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g32 : x93 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g34 : x93 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g36 : x93 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g40 : x97 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x45 * x63))
    (ey1 : y1 = (u20 * y0))
    (ey2 : y2 = (u5 * u19))
    (ey3 : y3 = (u6 * u19))
    (ey4 : y4 = (u11 * u19))
    (ey5 : y5 = (u12 * u19))
    (ey6 : y6 = (u13 * u19))
    (ey7 : y7 = (u14 * u19))
    (ey8 : y8 = (u15 * u19))
    (ey9 : y9 = (u16 * u19))
    (ey10 : y10 = (u17 * u19))
    (ey11 : y11 = (u18 * u19))
    (ey12 : y12 = (-y2))
    (ey13 : y13 = (y3 + y12))
    (ey14 : y14 = (-y4))
    (ey15 : y15 = (y13 + y14))
    (ey16 : y16 = (-y5))
    (ey17 : y17 = (y15 + y16))
    (ey18 : y18 = (-y6))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (-y7))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (y8 + y21))
    (ey23 : y23 = (y9 + y22))
    (ey24 : y24 = (y10 + y23))
    (ey25 : y25 = (y11 + y24))
    : y1 = y25 := by
  have h0 : (0:ℝ) ≤ 1/128 + u0 := by linear_combination g0 - ex93
  have h2 : (0:ℝ) ≤ 1/128 + u1 := by linear_combination g2 - ex93
  have h4 : (0:ℝ) ≤ 1/128 + u2 := by linear_combination g4 - ex93
  have h6 : (0:ℝ) ≤ 1/128 + u3 := by linear_combination g6 - ex93
  have h8 : (0:ℝ) ≤ 1/128 + u4 := by linear_combination g8 - ex93
  have h10 : (0:ℝ) ≤ 1/128 + u5 := by linear_combination g10 - ex93
  have h12 : (0:ℝ) ≤ 1/128 + u6 := by linear_combination g12 - ex93
  have h14 : (0:ℝ) ≤ 1/128 + u7 := by linear_combination g14 - ex93
  have h16 : (0:ℝ) ≤ 1/128 + u8 := by linear_combination g16 - ex93
  have h18 : (0:ℝ) ≤ 1/128 + u9 := by linear_combination g18 - ex93
  have h20 : (0:ℝ) ≤ 1/128 + u10 := by linear_combination g20 - ex93
  have h22 : (0:ℝ) ≤ 1/128 + u11 := by linear_combination g22 - ex93
  have h24 : (0:ℝ) ≤ 1/128 + u12 := by linear_combination g24 - ex93
  have h26 : (0:ℝ) ≤ 1/128 + u13 := by linear_combination g26 - ex93
  have h28 : (0:ℝ) ≤ 1/128 + u14 := by linear_combination g28 - ex93
  have h30 : (0:ℝ) ≤ 1/128 + u15 := by linear_combination g30 - ex93
  have h32 : (0:ℝ) ≤ 1/128 + u16 := by linear_combination g32 - ex93
  have h34 : (0:ℝ) ≤ 1/128 + u17 := by linear_combination g34 - ex93
  have h36 : (0:ℝ) ≤ 1/128 + u18 := by linear_combination g36 - ex93
  have h40 : (0:ℝ) ≤ -1/32 + u20 := by linear_combination g40 - ex97
  have h42 : x26 = u0 + u1 + u2 := by linear_combination ex26 + ex25
  have h43 : x27 = u0 + u1 + u2 + u3 := by linear_combination ex27 + h42
  have h44 : x28 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex28 + h43
  have h45 : x29 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex29 + h44
  have h46 : x30 = u0 + u1 + u2 + u3 + u4 + u5 + u6 := by linear_combination ex30 + h45
  have h47 : x31 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 := by linear_combination ex31 + h46
  have h48 : x32 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 := by linear_combination ex32 + h47
  have h49 : x33 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex33 + h48
  have h50 : x34 = u0 + u1 + u10 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex34 + h49
  have h51 : x35 = u0 + u1 + u10 + u11 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex35 + h50
  have h52 : x36 = u0 + u1 + u10 + u11 + u12 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex36 + h51
  have h53 : x37 = u0 + u1 + u10 + u11 + u12 + u13 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex37 + h52
  have h54 : x38 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex38 + h53
  have h55 : x39 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex39 + h54
  have h56 : x40 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex40 + h55
  have h57 : x41 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex41 + h56
  have h58 : x42 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex42 + h57
  have h59 : x44 = 1 + u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex44 + h58 + ex43
  have h61 : x47 = -u5 + u6 := by linear_combination ex47 + ex46
  have h62 : x49 = -u11 - u5 + u6 := by linear_combination ex49 + h61 + ex48
  have h63 : x51 = -u11 - u12 - u5 + u6 := by linear_combination ex51 + h62 + ex50
  have h64 : x53 = -u11 - u12 - u13 - u5 + u6 := by linear_combination ex53 + h63 + ex52
  have h65 : x55 = -u11 - u12 - u13 - u14 - u5 + u6 := by linear_combination ex55 + h64 + ex54
  have h66 : x56 = -u11 - u12 - u13 - u14 + u15 - u5 + u6 := by linear_combination ex56 + h65
  have h67 : x57 = -u11 - u12 - u13 - u14 + u15 + u16 - u5 + u6 := by linear_combination ex57 + h66
  have h68 : x58 = -u11 - u12 - u13 - u14 + u15 + u16 + u17 - u5 + u6 := by linear_combination ex58 + h67
  have h69 : x59 = -u11 - u12 - u13 - u14 + u15 + u16 + u17 + u18 - u5 + u6 := by linear_combination ex59 + h68
  have h70 : x61 = -u11*x60 - u12*x60 - u13*x60 - u14*x60 + u15*x60 + u16*x60 + u17*x60 + u18*x60 - u5*x60 + u6*x60 := by linear_combination ex61 + (x60)*h69
  have h71 : x63 = -u11*x60*x62 - u12*x60*x62 - u13*x60*x62 - u14*x60*x62 + u15*x60*x62 + u16*x60*x62 + u17*x60*x62 + u18*x60*x62 - u5*x60*x62 + u6*x60*x62 := by linear_combination ex63 + (x62)*h70
  have h73 : y12 = -u19*u5 := by linear_combination ey12 - ey2
  have h74 : y13 = -u19*u5 + u19*u6 := by linear_combination ey13 + ey3 + h73
  have h75 : y14 = -u11*u19 := by linear_combination ey14 - ey4
  have h76 : y15 = -u11*u19 - u19*u5 + u19*u6 := by linear_combination ey15 + h74 + h75
  have h77 : y16 = -u12*u19 := by linear_combination ey16 - ey5
  have h78 : y17 = -u11*u19 - u12*u19 - u19*u5 + u19*u6 := by linear_combination ey17 + h76 + h77
  have h79 : y18 = -u13*u19 := by linear_combination ey18 - ey6
  have h80 : y19 = -u11*u19 - u12*u19 - u13*u19 - u19*u5 + u19*u6 := by linear_combination ey19 + h78 + h79
  have h81 : y20 = -u14*u19 := by linear_combination ey20 - ey7
  have h82 : y21 = -u11*u19 - u12*u19 - u13*u19 - u14*u19 - u19*u5 + u19*u6 := by linear_combination ey21 + h80 + h81
  have h83 : y22 = -u11*u19 - u12*u19 - u13*u19 - u14*u19 + u15*u19 - u19*u5 + u19*u6 := by linear_combination ey22 + ey8 + h82
  have h84 : y23 = -u11*u19 - u12*u19 - u13*u19 - u14*u19 + u15*u19 + u16*u19 - u19*u5 + u19*u6 := by linear_combination ey23 + ey9 + h83
  have h85 : y24 = -u11*u19 - u12*u19 - u13*u19 - u14*u19 + u15*u19 + u16*u19 + u17*u19 - u19*u5 + u19*u6 := by linear_combination ey24 + ey10 + h84
  have h87 : y25 = -u11*u19 - u12*u19 - u13*u19 - u14*u19 + u15*u19 + u16*u19 + u17*u19 + u18*u19 - u19*u5 + u19*u6 := by linear_combination ey25 + ey11 + h85
  have h88 : y0 = -u11*u19*x44*x60*x62 - u12*u19*x44*x60*x62 - u13*u19*x44*x60*x62 - u14*u19*x44*x60*x62 + u15*u19*x44*x60*x62 + u16*u19*x44*x60*x62 + u17*u19*x44*x60*x62 + u18*u19*x44*x60*x62 - u19*u5*x44*x60*x62 + u19*u6*x44*x60*x62 := by linear_combination ey0 + (x63)*ex45 + (u19*x44)*h71
  have h89 : y1 = -u11*u19*u20*x44*x60*x62 - u12*u19*u20*x44*x60*x62 - u13*u19*u20*x44*x60*x62 - u14*u19*u20*x44*x60*x62 + u15*u19*u20*x44*x60*x62 + u16*u19*u20*x44*x60*x62 + u17*u19*u20*x44*x60*x62 + u18*u19*u20*x44*x60*x62 - u19*u20*u5*x44*x60*x62 + u19*u20*u6*x44*x60*x62 := by linear_combination ey1 + (u20)*h88
  have h90 : (0:ℝ) < 1 + u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination h0 + h2 + h4 + h6 + h8 + h10 + h12 + h14 + h16 + h18 + h20 + h22 + h24 + h26 + h28 + h30 + h32 + h34 + h36
  have h91 : (0:ℝ) < x44 := by linear_combination h90 - h59
  have h92 : (x44)*x60 = 1 := by linear_combination (rcp_rel ex60 h91.ne')
  have h93 : (0:ℝ) < u20 := by linear_combination h40
  have h94 : (u20)*x62 = 1 := by linear_combination (rcp_rel ex62 h93.ne')
  have h95 : 1 - x44*x60 = 0 := zero_of_mul (pow_pos h91 1).ne' (by linear_combination ((-x44)*(x44)^(0:ℕ)*(((x44)*x60)^(0:ℕ)))*h92)
  have h96 : u20 - u20*x44*x60 = 0 := by linear_combination (u20)*h95
  have h97 : 1 - u20*x44*x60*x62 = 0 := zero_of_mul (pow_pos h93 1).ne' (by linear_combination h96 + ((-u20*x44*x60)*(u20)^(0:ℕ)*(((u20)*x62)^(0:ℕ)))*h94)
  have h98 : u11*u19 - u11*u19*u20*x44*x60*x62 + u12*u19 - u12*u19*u20*x44*x60*x62 + u13*u19 - u13*u19*u20*x44*x60*x62 + u14*u19 - u14*u19*u20*x44*x60*x62 - u15*u19 + u15*u19*u20*x44*x60*x62 - u16*u19 + u16*u19*u20*x44*x60*x62 - u17*u19 + u17*u19*u20*x44*x60*x62 - u18*u19 + u18*u19*u20*x44*x60*x62 - u19*u20*u5*x44*x60*x62 + u19*u20*u6*x44*x60*x62 + u19*u5 - u19*u6 = 0 := by linear_combination (u11*u19 + u12*u19 + u13*u19 + u14*u19 - u15*u19 - u16*u19 - u17*u19 - u18*u19 + u19*u5 - u19*u6)*h97
  have h99 : y1 = y25 := by linear_combination h89 - h87 + h98
  exact h99

/-- scaled momentum x -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((u 20) * ((n 0) * (n 1))) = (((u 18) * (u 19)) + (((u 17) * (u 19)) + (((u 16) * (u 19)) + (((u 15) * (u 19)) + (((((((u 6) * (u 19)) + (-((u 5) * (u 19)))) + (-((u 11) * (u 19)))) + (-((u 12) * (u 19)))) + (-((u 13) * (u 19)))) + (-((u 14) * (u 19))))))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 20 24 rfl rfl), ← (Graph.input wf s u 18 22 rfl rfl), ← (Graph.input wf s u 19 23 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 15 19 rfl rfl), ← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl), ← (Graph.input wf s u 11 15 rfl rfl), ← (Graph.input wf s u 12 16 rfl rfl), ← (Graph.input wf s u 13 17 rfl rfl), ← (Graph.input wf s u 14 18 rfl rfl)]
  exact core2 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 93) (g.valR s u 97) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 25 (.bin .add 4 5) rfl rfl) (Graph.row wf s u 1 26 (.bin .add 6 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 7 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .add 8 27) rfl rfl) (Graph.row wf s u 4 29 (.bin .add 9 28) rfl rfl) (Graph.row wf s u 5 30 (.bin .add 10 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .add 11 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 12 31) rfl rfl) (Graph.row wf s u 8 33 (.bin .add 13 32) rfl rfl) (Graph.row wf s u 9 34 (.bin .add 14 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 15 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .add 16 35) rfl rfl) (Graph.row wf s u 12 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s u 13 38 (.bin .add 18 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .add 19 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 20 39) rfl rfl) (Graph.row wf s u 16 41 (.bin .add 21 40) rfl rfl) (Graph.row wf s u 17 42 (.bin .add 22 41) rfl rfl) (Graph.row wf s u 18 43 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 19 44 (.bin .add 42 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .mul 23 44) rfl rfl) (Graph.row wf s u 21 46 (.una .neg 9) rfl rfl) (Graph.row wf s u 22 47 (.bin .add 10 46) rfl rfl) (Graph.row wf s u 23 48 (.una .neg 15) rfl rfl) (Graph.row wf s u 24 49 (.bin .add 47 48) rfl rfl) (Graph.row wf s u 25 50 (.una .neg 16) rfl rfl) (Graph.row wf s u 26 51 (.bin .add 49 50) rfl rfl) (Graph.row wf s u 27 52 (.una .neg 17) rfl rfl) (Graph.row wf s u 28 53 (.bin .add 51 52) rfl rfl) (Graph.row wf s u 29 54 (.una .neg 18) rfl rfl) (Graph.row wf s u 30 55 (.bin .add 53 54) rfl rfl) (Graph.row wf s u 31 56 (.bin .add 19 55) rfl rfl) (Graph.row wf s u 32 57 (.bin .add 20 56) rfl rfl) (Graph.row wf s u 33 58 (.bin .add 21 57) rfl rfl) (Graph.row wf s u 34 59 (.bin .add 22 58) rfl rfl) (Graph.row wf s u 35 60 (.una .rcp 44) rfl rfl) (Graph.row wf s u 36 61 (.bin .mul 59 60) rfl rfl) (Graph.row wf s u 37 62 (.una .rcp 24) rfl rfl) (Graph.row wf s u 38 63 (.bin .mul 61 62) rfl rfl) (Graph.row wf s u 68 93 (.lit 0xbf80000000000000 (-1) 128) rfl rfl) (Graph.row wf s u 72 97 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 0 ⟨.ge, 4, 93⟩ rfl) (h.get 2 ⟨.ge, 5, 93⟩ rfl) (h.get 4 ⟨.ge, 6, 93⟩ rfl) (h.get 6 ⟨.ge, 7, 93⟩ rfl) (h.get 8 ⟨.ge, 8, 93⟩ rfl) (h.get 10 ⟨.ge, 9, 93⟩ rfl) (h.get 12 ⟨.ge, 10, 93⟩ rfl) (h.get 14 ⟨.ge, 11, 93⟩ rfl) (h.get 16 ⟨.ge, 12, 93⟩ rfl) (h.get 18 ⟨.ge, 13, 93⟩ rfl) (h.get 20 ⟨.ge, 14, 93⟩ rfl) (h.get 22 ⟨.ge, 15, 93⟩ rfl) (h.get 24 ⟨.ge, 16, 93⟩ rfl) (h.get 26 ⟨.ge, 17, 93⟩ rfl) (h.get 28 ⟨.ge, 18, 93⟩ rfl) (h.get 30 ⟨.ge, 19, 93⟩ rfl) (h.get 32 ⟨.ge, 20, 93⟩ rfl) (h.get 34 ⟨.ge, 21, 93⟩ rfl) (h.get 36 ⟨.ge, 22, 93⟩ rfl) (h.get 40 ⟨.ge, 24, 97⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x52 x60 x62 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x93 x97 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 : ℝ)
    (ex25 : x25 = (u0 + u1))
    (ex26 : x26 = (u2 + x25))
    (ex27 : x27 = (u3 + x26))
    (ex28 : x28 = (u4 + x27))
    (ex29 : x29 = (u5 + x28))
    (ex30 : x30 = (u6 + x29))
    (ex31 : x31 = (u7 + x30))
    (ex32 : x32 = (u8 + x31))
    (ex33 : x33 = (u9 + x32))
    (ex34 : x34 = (u10 + x33))
    (ex35 : x35 = (u11 + x34))
    (ex36 : x36 = (u12 + x35))
    (ex37 : x37 = (u13 + x36))
    (ex38 : x38 = (u14 + x37))
    (ex39 : x39 = (u15 + x38))
    (ex40 : x40 = (u16 + x39))
    (ex41 : x41 = (u17 + x40))
    (ex42 : x42 = (u18 + x41))
    (ex43 : x43 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = (x42 + x43))
    (ex45 : x45 = (u19 * x44))
    (ex52 : x52 = (-u13))
    (ex60 : x60 = x44⁻¹)
    (ex62 : x62 = u20⁻¹)
    (ex64 : x64 = (-u3))
    (ex65 : x65 = (u4 + x64))
    (ex66 : x66 = (-u7))
    (ex67 : x67 = (x65 + x66))
    (ex68 : x68 = (-u8))
    (ex69 : x69 = (x67 + x68))
    (ex70 : x70 = (u9 + x69))
    (ex71 : x71 = (u10 + x70))
    (ex72 : x72 = (x52 + x71))
    (ex73 : x73 = (u14 + x72))
    (ex74 : x74 = (-u17))
    (ex75 : x75 = (x73 + x74))
    (ex76 : x76 = (u18 + x75))
    (ex77 : x77 = (x60 * x76))
    (ex78 : x78 = (x62 * x77))
    (ex93 : x93 = ((-1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex97 : x97 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g0 : x93 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x93 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x93 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x93 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x93 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x93 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g12 : x93 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x93 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g16 : x93 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g18 : x93 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g20 : x93 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g22 : x93 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g24 : x93 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g26 : x93 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g28 : x93 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g30 : x93 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g32 : x93 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g34 : x93 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g36 : x93 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g40 : x97 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x45 * x78))
    (ey1 : y1 = (u20 * y0))
    (ey2 : y2 = (u3 * u19))
    (ey3 : y3 = (u4 * u19))
    (ey4 : y4 = (u7 * u19))
    (ey5 : y5 = (u8 * u19))
    (ey6 : y6 = (u9 * u19))
    (ey7 : y7 = (u10 * u19))
    (ey8 : y8 = (u13 * u19))
    (ey9 : y9 = (u14 * u19))
    (ey10 : y10 = (u17 * u19))
    (ey11 : y11 = (u18 * u19))
    (ey12 : y12 = (-y8))
    (ey13 : y13 = (-y2))
    (ey14 : y14 = (y3 + y13))
    (ey15 : y15 = (-y4))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (-y5))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y6 + y18))
    (ey20 : y20 = (y7 + y19))
    (ey21 : y21 = (y12 + y20))
    (ey22 : y22 = (y9 + y21))
    (ey23 : y23 = (-y10))
    (ey24 : y24 = (y22 + y23))
    (ey25 : y25 = (y11 + y24))
    : y1 = y25 := by
  have h0 : (0:ℝ) ≤ 1/128 + u0 := by linear_combination g0 - ex93
  have h2 : (0:ℝ) ≤ 1/128 + u1 := by linear_combination g2 - ex93
  have h4 : (0:ℝ) ≤ 1/128 + u2 := by linear_combination g4 - ex93
  have h6 : (0:ℝ) ≤ 1/128 + u3 := by linear_combination g6 - ex93
  have h8 : (0:ℝ) ≤ 1/128 + u4 := by linear_combination g8 - ex93
  have h10 : (0:ℝ) ≤ 1/128 + u5 := by linear_combination g10 - ex93
  have h12 : (0:ℝ) ≤ 1/128 + u6 := by linear_combination g12 - ex93
  have h14 : (0:ℝ) ≤ 1/128 + u7 := by linear_combination g14 - ex93
  have h16 : (0:ℝ) ≤ 1/128 + u8 := by linear_combination g16 - ex93
  have h18 : (0:ℝ) ≤ 1/128 + u9 := by linear_combination g18 - ex93
  have h20 : (0:ℝ) ≤ 1/128 + u10 := by linear_combination g20 - ex93
  have h22 : (0:ℝ) ≤ 1/128 + u11 := by linear_combination g22 - ex93
  have h24 : (0:ℝ) ≤ 1/128 + u12 := by linear_combination g24 - ex93
  have h26 : (0:ℝ) ≤ 1/128 + u13 := by linear_combination g26 - ex93
  have h28 : (0:ℝ) ≤ 1/128 + u14 := by linear_combination g28 - ex93
  have h30 : (0:ℝ) ≤ 1/128 + u15 := by linear_combination g30 - ex93
  have h32 : (0:ℝ) ≤ 1/128 + u16 := by linear_combination g32 - ex93
  have h34 : (0:ℝ) ≤ 1/128 + u17 := by linear_combination g34 - ex93
  have h36 : (0:ℝ) ≤ 1/128 + u18 := by linear_combination g36 - ex93
  have h40 : (0:ℝ) ≤ -1/32 + u20 := by linear_combination g40 - ex97
  have h42 : x26 = u0 + u1 + u2 := by linear_combination ex26 + ex25
  have h43 : x27 = u0 + u1 + u2 + u3 := by linear_combination ex27 + h42
  have h44 : x28 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex28 + h43
  have h45 : x29 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex29 + h44
  have h46 : x30 = u0 + u1 + u2 + u3 + u4 + u5 + u6 := by linear_combination ex30 + h45
  have h47 : x31 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 := by linear_combination ex31 + h46
  have h48 : x32 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 := by linear_combination ex32 + h47
  have h49 : x33 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex33 + h48
  have h50 : x34 = u0 + u1 + u10 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex34 + h49
  have h51 : x35 = u0 + u1 + u10 + u11 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex35 + h50
  have h52 : x36 = u0 + u1 + u10 + u11 + u12 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex36 + h51
  have h53 : x37 = u0 + u1 + u10 + u11 + u12 + u13 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex37 + h52
  have h54 : x38 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex38 + h53
  have h55 : x39 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex39 + h54
  have h56 : x40 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex40 + h55
  have h57 : x41 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex41 + h56
  have h58 : x42 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex42 + h57
  have h59 : x44 = 1 + u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex44 + h58 + ex43
  have h61 : x65 = -u3 + u4 := by linear_combination ex65 + ex64
  have h62 : x67 = -u3 + u4 - u7 := by linear_combination ex67 + h61 + ex66
  have h63 : x69 = -u3 + u4 - u7 - u8 := by linear_combination ex69 + h62 + ex68
  have h64 : x70 = -u3 + u4 - u7 - u8 + u9 := by linear_combination ex70 + h63
  have h65 : x71 = u10 - u3 + u4 - u7 - u8 + u9 := by linear_combination ex71 + h64
  have h66 : x72 = u10 - u13 - u3 + u4 - u7 - u8 + u9 := by linear_combination ex72 + ex52 + h65
  have h67 : x73 = u10 - u13 + u14 - u3 + u4 - u7 - u8 + u9 := by linear_combination ex73 + h66
  have h68 : x75 = u10 - u13 + u14 - u17 - u3 + u4 - u7 - u8 + u9 := by linear_combination ex75 + h67 + ex74
  have h69 : x76 = u10 - u13 + u14 - u17 + u18 - u3 + u4 - u7 - u8 + u9 := by linear_combination ex76 + h68
  have h70 : x77 = u10*x60 - u13*x60 + u14*x60 - u17*x60 + u18*x60 - u3*x60 + u4*x60 - u7*x60 - u8*x60 + u9*x60 := by linear_combination ex77 + (x60)*h69
  have h71 : x78 = u10*x60*x62 - u13*x60*x62 + u14*x60*x62 - u17*x60*x62 + u18*x60*x62 - u3*x60*x62 + u4*x60*x62 - u7*x60*x62 - u8*x60*x62 + u9*x60*x62 := by linear_combination ex78 + (x62)*h70
  have h73 : y12 = -u13*u19 := by linear_combination ey12 - ey8
  have h74 : y13 = -u19*u3 := by linear_combination ey13 - ey2
  have h75 : y14 = -u19*u3 + u19*u4 := by linear_combination ey14 + ey3 + h74
  have h76 : y15 = -u19*u7 := by linear_combination ey15 - ey4
  have h77 : y16 = -u19*u3 + u19*u4 - u19*u7 := by linear_combination ey16 + h75 + h76
  have h78 : y17 = -u19*u8 := by linear_combination ey17 - ey5
  have h79 : y18 = -u19*u3 + u19*u4 - u19*u7 - u19*u8 := by linear_combination ey18 + h77 + h78
  have h80 : y19 = -u19*u3 + u19*u4 - u19*u7 - u19*u8 + u19*u9 := by linear_combination ey19 + ey6 + h79
  have h81 : y20 = u10*u19 - u19*u3 + u19*u4 - u19*u7 - u19*u8 + u19*u9 := by linear_combination ey20 + ey7 + h80
  have h82 : y21 = u10*u19 - u13*u19 - u19*u3 + u19*u4 - u19*u7 - u19*u8 + u19*u9 := by linear_combination ey21 + h73 + h81
  have h83 : y22 = u10*u19 - u13*u19 + u14*u19 - u19*u3 + u19*u4 - u19*u7 - u19*u8 + u19*u9 := by linear_combination ey22 + ey9 + h82
  have h84 : y23 = -u17*u19 := by linear_combination ey23 - ey10
  have h85 : y24 = u10*u19 - u13*u19 + u14*u19 - u17*u19 - u19*u3 + u19*u4 - u19*u7 - u19*u8 + u19*u9 := by linear_combination ey24 + h83 + h84
  have h87 : y25 = u10*u19 - u13*u19 + u14*u19 - u17*u19 + u18*u19 - u19*u3 + u19*u4 - u19*u7 - u19*u8 + u19*u9 := by linear_combination ey25 + ey11 + h85
  have h88 : y0 = u10*u19*x44*x60*x62 - u13*u19*x44*x60*x62 + u14*u19*x44*x60*x62 - u17*u19*x44*x60*x62 + u18*u19*x44*x60*x62 - u19*u3*x44*x60*x62 + u19*u4*x44*x60*x62 - u19*u7*x44*x60*x62 - u19*u8*x44*x60*x62 + u19*u9*x44*x60*x62 := by linear_combination ey0 + (x78)*ex45 + (u19*x44)*h71
  have h89 : y1 = u10*u19*u20*x44*x60*x62 - u13*u19*u20*x44*x60*x62 + u14*u19*u20*x44*x60*x62 - u17*u19*u20*x44*x60*x62 + u18*u19*u20*x44*x60*x62 - u19*u20*u3*x44*x60*x62 + u19*u20*u4*x44*x60*x62 - u19*u20*u7*x44*x60*x62 - u19*u20*u8*x44*x60*x62 + u19*u20*u9*x44*x60*x62 := by linear_combination ey1 + (u20)*h88
  have h90 : (0:ℝ) < 1 + u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination h0 + h2 + h4 + h6 + h8 + h10 + h12 + h14 + h16 + h18 + h20 + h22 + h24 + h26 + h28 + h30 + h32 + h34 + h36
  have h91 : (0:ℝ) < x44 := by linear_combination h90 - h59
  have h92 : (x44)*x60 = 1 := by linear_combination (rcp_rel ex60 h91.ne')
  have h93 : (0:ℝ) < u20 := by linear_combination h40
  have h94 : (u20)*x62 = 1 := by linear_combination (rcp_rel ex62 h93.ne')
  have h95 : 1 - x44*x60 = 0 := zero_of_mul (pow_pos h91 1).ne' (by linear_combination ((-x44)*(x44)^(0:ℕ)*(((x44)*x60)^(0:ℕ)))*h92)
  have h96 : u20 - u20*x44*x60 = 0 := by linear_combination (u20)*h95
  have h97 : 1 - u20*x44*x60*x62 = 0 := zero_of_mul (pow_pos h93 1).ne' (by linear_combination h96 + ((-u20*x44*x60)*(u20)^(0:ℕ)*(((u20)*x62)^(0:ℕ)))*h94)
  have h98 : -u10*u19 + u10*u19*u20*x44*x60*x62 + u13*u19 - u13*u19*u20*x44*x60*x62 - u14*u19 + u14*u19*u20*x44*x60*x62 + u17*u19 - u17*u19*u20*x44*x60*x62 - u18*u19 + u18*u19*u20*x44*x60*x62 - u19*u20*u3*x44*x60*x62 + u19*u20*u4*x44*x60*x62 - u19*u20*u7*x44*x60*x62 - u19*u20*u8*x44*x60*x62 + u19*u20*u9*x44*x60*x62 + u19*u3 - u19*u4 + u19*u7 + u19*u8 - u19*u9 = 0 := by linear_combination (-u10*u19 + u13*u19 - u14*u19 + u17*u19 - u18*u19 + u19*u3 - u19*u4 + u19*u7 + u19*u8 - u19*u9)*h97
  have h99 : y1 = y25 := by linear_combination h89 - h87 + h98
  exact h99

/-- scaled momentum y -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((u 20) * ((n 0) * (n 2))) = (((u 18) * (u 19)) + ((((u 14) * (u 19)) + ((-((u 13) * (u 19))) + (((u 10) * (u 19)) + (((u 9) * (u 19)) + (((((u 4) * (u 19)) + (-((u 3) * (u 19)))) + (-((u 7) * (u 19)))) + (-((u 8) * (u 19)))))))) + (-((u 17) * (u 19)))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 20 24 rfl rfl), ← (Graph.input wf s u 18 22 rfl rfl), ← (Graph.input wf s u 19 23 rfl rfl), ← (Graph.input wf s u 14 18 rfl rfl), ← (Graph.input wf s u 13 17 rfl rfl), ← (Graph.input wf s u 10 14 rfl rfl), ← (Graph.input wf s u 9 13 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl)]
  exact core3 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 52) (g.valR s u 60) (g.valR s u 62) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 93) (g.valR s u 97) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 25 (.bin .add 4 5) rfl rfl) (Graph.row wf s u 1 26 (.bin .add 6 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 7 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .add 8 27) rfl rfl) (Graph.row wf s u 4 29 (.bin .add 9 28) rfl rfl) (Graph.row wf s u 5 30 (.bin .add 10 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .add 11 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 12 31) rfl rfl) (Graph.row wf s u 8 33 (.bin .add 13 32) rfl rfl) (Graph.row wf s u 9 34 (.bin .add 14 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 15 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .add 16 35) rfl rfl) (Graph.row wf s u 12 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s u 13 38 (.bin .add 18 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .add 19 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 20 39) rfl rfl) (Graph.row wf s u 16 41 (.bin .add 21 40) rfl rfl) (Graph.row wf s u 17 42 (.bin .add 22 41) rfl rfl) (Graph.row wf s u 18 43 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 19 44 (.bin .add 42 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .mul 23 44) rfl rfl) (Graph.row wf s u 27 52 (.una .neg 17) rfl rfl) (Graph.row wf s u 35 60 (.una .rcp 44) rfl rfl) (Graph.row wf s u 37 62 (.una .rcp 24) rfl rfl) (Graph.row wf s u 39 64 (.una .neg 7) rfl rfl) (Graph.row wf s u 40 65 (.bin .add 8 64) rfl rfl) (Graph.row wf s u 41 66 (.una .neg 11) rfl rfl) (Graph.row wf s u 42 67 (.bin .add 65 66) rfl rfl) (Graph.row wf s u 43 68 (.una .neg 12) rfl rfl) (Graph.row wf s u 44 69 (.bin .add 67 68) rfl rfl) (Graph.row wf s u 45 70 (.bin .add 13 69) rfl rfl) (Graph.row wf s u 46 71 (.bin .add 14 70) rfl rfl) (Graph.row wf s u 47 72 (.bin .add 52 71) rfl rfl) (Graph.row wf s u 48 73 (.bin .add 18 72) rfl rfl) (Graph.row wf s u 49 74 (.una .neg 21) rfl rfl) (Graph.row wf s u 50 75 (.bin .add 73 74) rfl rfl) (Graph.row wf s u 51 76 (.bin .add 22 75) rfl rfl) (Graph.row wf s u 52 77 (.bin .mul 60 76) rfl rfl) (Graph.row wf s u 53 78 (.bin .mul 62 77) rfl rfl) (Graph.row wf s u 68 93 (.lit 0xbf80000000000000 (-1) 128) rfl rfl) (Graph.row wf s u 72 97 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 0 ⟨.ge, 4, 93⟩ rfl) (h.get 2 ⟨.ge, 5, 93⟩ rfl) (h.get 4 ⟨.ge, 6, 93⟩ rfl) (h.get 6 ⟨.ge, 7, 93⟩ rfl) (h.get 8 ⟨.ge, 8, 93⟩ rfl) (h.get 10 ⟨.ge, 9, 93⟩ rfl) (h.get 12 ⟨.ge, 10, 93⟩ rfl) (h.get 14 ⟨.ge, 11, 93⟩ rfl) (h.get 16 ⟨.ge, 12, 93⟩ rfl) (h.get 18 ⟨.ge, 13, 93⟩ rfl) (h.get 20 ⟨.ge, 14, 93⟩ rfl) (h.get 22 ⟨.ge, 15, 93⟩ rfl) (h.get 24 ⟨.ge, 16, 93⟩ rfl) (h.get 26 ⟨.ge, 17, 93⟩ rfl) (h.get 28 ⟨.ge, 18, 93⟩ rfl) (h.get 30 ⟨.ge, 19, 93⟩ rfl) (h.get 32 ⟨.ge, 20, 93⟩ rfl) (h.get 34 ⟨.ge, 21, 93⟩ rfl) (h.get 36 ⟨.ge, 22, 93⟩ rfl) (h.get 40 ⟨.ge, 24, 97⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x48 x60 x62 x66 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x97 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 : ℝ)
    (ex25 : x25 = (u0 + u1))
    (ex26 : x26 = (u2 + x25))
    (ex27 : x27 = (u3 + x26))
    (ex28 : x28 = (u4 + x27))
    (ex29 : x29 = (u5 + x28))
    (ex30 : x30 = (u6 + x29))
    (ex31 : x31 = (u7 + x30))
    (ex32 : x32 = (u8 + x31))
    (ex33 : x33 = (u9 + x32))
    (ex34 : x34 = (u10 + x33))
    (ex35 : x35 = (u11 + x34))
    (ex36 : x36 = (u12 + x35))
    (ex37 : x37 = (u13 + x36))
    (ex38 : x38 = (u14 + x37))
    (ex39 : x39 = (u15 + x38))
    (ex40 : x40 = (u16 + x39))
    (ex41 : x41 = (u17 + x40))
    (ex42 : x42 = (u18 + x41))
    (ex43 : x43 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = (x42 + x43))
    (ex45 : x45 = (u19 * x44))
    (ex48 : x48 = (-u11))
    (ex60 : x60 = x44⁻¹)
    (ex62 : x62 = u20⁻¹)
    (ex66 : x66 = (-u7))
    (ex79 : x79 = (-u1))
    (ex80 : x80 = (u2 + x79))
    (ex81 : x81 = (x66 + x80))
    (ex82 : x82 = (u8 + x81))
    (ex83 : x83 = (-u9))
    (ex84 : x84 = (x82 + x83))
    (ex85 : x85 = (u10 + x84))
    (ex86 : x86 = (x48 + x85))
    (ex87 : x87 = (u12 + x86))
    (ex88 : x88 = (-u15))
    (ex89 : x89 = (x87 + x88))
    (ex90 : x90 = (u16 + x89))
    (ex91 : x91 = (x60 * x90))
    (ex92 : x92 = (x62 * x91))
    (ex93 : x93 = ((-1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex97 : x97 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g0 : x93 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x93 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x93 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x93 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x93 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x93 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g12 : x93 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x93 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g16 : x93 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g18 : x93 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g20 : x93 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g22 : x93 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g24 : x93 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g26 : x93 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g28 : x93 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g30 : x93 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g32 : x93 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g34 : x93 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g36 : x93 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g40 : x97 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x45 * x92))
    (ey1 : y1 = (u20 * y0))
    (ey2 : y2 = (u1 * u19))
    (ey3 : y3 = (u2 * u19))
    (ey4 : y4 = (u7 * u19))
    (ey5 : y5 = (u8 * u19))
    (ey6 : y6 = (u9 * u19))
    (ey7 : y7 = (u10 * u19))
    (ey8 : y8 = (u11 * u19))
    (ey9 : y9 = (u12 * u19))
    (ey10 : y10 = (u15 * u19))
    (ey11 : y11 = (u16 * u19))
    (ey12 : y12 = (-y8))
    (ey13 : y13 = (-y4))
    (ey14 : y14 = (-y2))
    (ey15 : y15 = (y3 + y14))
    (ey16 : y16 = (y13 + y15))
    (ey17 : y17 = (y5 + y16))
    (ey18 : y18 = (-y6))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (y7 + y19))
    (ey21 : y21 = (y12 + y20))
    (ey22 : y22 = (y9 + y21))
    (ey23 : y23 = (-y10))
    (ey24 : y24 = (y22 + y23))
    (ey25 : y25 = (y11 + y24))
    : y1 = y25 := by
  have h0 : (0:ℝ) ≤ 1/128 + u0 := by linear_combination g0 - ex93
  have h2 : (0:ℝ) ≤ 1/128 + u1 := by linear_combination g2 - ex93
  have h4 : (0:ℝ) ≤ 1/128 + u2 := by linear_combination g4 - ex93
  have h6 : (0:ℝ) ≤ 1/128 + u3 := by linear_combination g6 - ex93
  have h8 : (0:ℝ) ≤ 1/128 + u4 := by linear_combination g8 - ex93
  have h10 : (0:ℝ) ≤ 1/128 + u5 := by linear_combination g10 - ex93
  have h12 : (0:ℝ) ≤ 1/128 + u6 := by linear_combination g12 - ex93
  have h14 : (0:ℝ) ≤ 1/128 + u7 := by linear_combination g14 - ex93
  have h16 : (0:ℝ) ≤ 1/128 + u8 := by linear_combination g16 - ex93
  have h18 : (0:ℝ) ≤ 1/128 + u9 := by linear_combination g18 - ex93
  have h20 : (0:ℝ) ≤ 1/128 + u10 := by linear_combination g20 - ex93
  have h22 : (0:ℝ) ≤ 1/128 + u11 := by linear_combination g22 - ex93
  have h24 : (0:ℝ) ≤ 1/128 + u12 := by linear_combination g24 - ex93
  have h26 : (0:ℝ) ≤ 1/128 + u13 := by linear_combination g26 - ex93
  have h28 : (0:ℝ) ≤ 1/128 + u14 := by linear_combination g28 - ex93
  have h30 : (0:ℝ) ≤ 1/128 + u15 := by linear_combination g30 - ex93
  have h32 : (0:ℝ) ≤ 1/128 + u16 := by linear_combination g32 - ex93
  have h34 : (0:ℝ) ≤ 1/128 + u17 := by linear_combination g34 - ex93
  have h36 : (0:ℝ) ≤ 1/128 + u18 := by linear_combination g36 - ex93
  have h40 : (0:ℝ) ≤ -1/32 + u20 := by linear_combination g40 - ex97
  have h42 : x26 = u0 + u1 + u2 := by linear_combination ex26 + ex25
  have h43 : x27 = u0 + u1 + u2 + u3 := by linear_combination ex27 + h42
  have h44 : x28 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex28 + h43
  have h45 : x29 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex29 + h44
  have h46 : x30 = u0 + u1 + u2 + u3 + u4 + u5 + u6 := by linear_combination ex30 + h45
  have h47 : x31 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 := by linear_combination ex31 + h46
  have h48 : x32 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 := by linear_combination ex32 + h47
  have h49 : x33 = u0 + u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex33 + h48
  have h50 : x34 = u0 + u1 + u10 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex34 + h49
  have h51 : x35 = u0 + u1 + u10 + u11 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex35 + h50
  have h52 : x36 = u0 + u1 + u10 + u11 + u12 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex36 + h51
  have h53 : x37 = u0 + u1 + u10 + u11 + u12 + u13 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex37 + h52
  have h54 : x38 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex38 + h53
  have h55 : x39 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex39 + h54
  have h56 : x40 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex40 + h55
  have h57 : x41 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex41 + h56
  have h58 : x42 = u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex42 + h57
  have h59 : x44 = 1 + u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination ex44 + h58 + ex43
  have h61 : x80 = -u1 + u2 := by linear_combination ex80 + ex79
  have h62 : x81 = -u1 + u2 - u7 := by linear_combination ex81 + ex66 + h61
  have h63 : x82 = -u1 + u2 - u7 + u8 := by linear_combination ex82 + h62
  have h64 : x84 = -u1 + u2 - u7 + u8 - u9 := by linear_combination ex84 + h63 + ex83
  have h65 : x85 = -u1 + u10 + u2 - u7 + u8 - u9 := by linear_combination ex85 + h64
  have h66 : x86 = -u1 + u10 - u11 + u2 - u7 + u8 - u9 := by linear_combination ex86 + ex48 + h65
  have h67 : x87 = -u1 + u10 - u11 + u12 + u2 - u7 + u8 - u9 := by linear_combination ex87 + h66
  have h68 : x89 = -u1 + u10 - u11 + u12 - u15 + u2 - u7 + u8 - u9 := by linear_combination ex89 + h67 + ex88
  have h69 : x90 = -u1 + u10 - u11 + u12 - u15 + u16 + u2 - u7 + u8 - u9 := by linear_combination ex90 + h68
  have h70 : x91 = -u1*x60 + u10*x60 - u11*x60 + u12*x60 - u15*x60 + u16*x60 + u2*x60 - u7*x60 + u8*x60 - u9*x60 := by linear_combination ex91 + (x60)*h69
  have h71 : x92 = -u1*x60*x62 + u10*x60*x62 - u11*x60*x62 + u12*x60*x62 - u15*x60*x62 + u16*x60*x62 + u2*x60*x62 - u7*x60*x62 + u8*x60*x62 - u9*x60*x62 := by linear_combination ex92 + (x62)*h70
  have h73 : y12 = -u11*u19 := by linear_combination ey12 - ey8
  have h74 : y13 = -u19*u7 := by linear_combination ey13 - ey4
  have h75 : y14 = -u1*u19 := by linear_combination ey14 - ey2
  have h76 : y15 = -u1*u19 + u19*u2 := by linear_combination ey15 + ey3 + h75
  have h77 : y16 = -u1*u19 + u19*u2 - u19*u7 := by linear_combination ey16 + h74 + h76
  have h78 : y17 = -u1*u19 + u19*u2 - u19*u7 + u19*u8 := by linear_combination ey17 + ey5 + h77
  have h79 : y18 = -u19*u9 := by linear_combination ey18 - ey6
  have h80 : y19 = -u1*u19 + u19*u2 - u19*u7 + u19*u8 - u19*u9 := by linear_combination ey19 + h78 + h79
  have h81 : y20 = -u1*u19 + u10*u19 + u19*u2 - u19*u7 + u19*u8 - u19*u9 := by linear_combination ey20 + ey7 + h80
  have h82 : y21 = -u1*u19 + u10*u19 - u11*u19 + u19*u2 - u19*u7 + u19*u8 - u19*u9 := by linear_combination ey21 + h73 + h81
  have h83 : y22 = -u1*u19 + u10*u19 - u11*u19 + u12*u19 + u19*u2 - u19*u7 + u19*u8 - u19*u9 := by linear_combination ey22 + ey9 + h82
  have h84 : y23 = -u15*u19 := by linear_combination ey23 - ey10
  have h85 : y24 = -u1*u19 + u10*u19 - u11*u19 + u12*u19 - u15*u19 + u19*u2 - u19*u7 + u19*u8 - u19*u9 := by linear_combination ey24 + h83 + h84
  have h87 : y25 = -u1*u19 + u10*u19 - u11*u19 + u12*u19 - u15*u19 + u16*u19 + u19*u2 - u19*u7 + u19*u8 - u19*u9 := by linear_combination ey25 + ey11 + h85
  have h88 : y0 = -u1*u19*x44*x60*x62 + u10*u19*x44*x60*x62 - u11*u19*x44*x60*x62 + u12*u19*x44*x60*x62 - u15*u19*x44*x60*x62 + u16*u19*x44*x60*x62 + u19*u2*x44*x60*x62 - u19*u7*x44*x60*x62 + u19*u8*x44*x60*x62 - u19*u9*x44*x60*x62 := by linear_combination ey0 + (x92)*ex45 + (u19*x44)*h71
  have h89 : y1 = -u1*u19*u20*x44*x60*x62 + u10*u19*u20*x44*x60*x62 - u11*u19*u20*x44*x60*x62 + u12*u19*u20*x44*x60*x62 - u15*u19*u20*x44*x60*x62 + u16*u19*u20*x44*x60*x62 + u19*u2*u20*x44*x60*x62 - u19*u20*u7*x44*x60*x62 + u19*u20*u8*x44*x60*x62 - u19*u20*u9*x44*x60*x62 := by linear_combination ey1 + (u20)*h88
  have h90 : (0:ℝ) < 1 + u0 + u1 + u10 + u11 + u12 + u13 + u14 + u15 + u16 + u17 + u18 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9 := by linear_combination h0 + h2 + h4 + h6 + h8 + h10 + h12 + h14 + h16 + h18 + h20 + h22 + h24 + h26 + h28 + h30 + h32 + h34 + h36
  have h91 : (0:ℝ) < x44 := by linear_combination h90 - h59
  have h92 : (x44)*x60 = 1 := by linear_combination (rcp_rel ex60 h91.ne')
  have h93 : (0:ℝ) < u20 := by linear_combination h40
  have h94 : (u20)*x62 = 1 := by linear_combination (rcp_rel ex62 h93.ne')
  have h95 : 1 - x44*x60 = 0 := zero_of_mul (pow_pos h91 1).ne' (by linear_combination ((-x44)*(x44)^(0:ℕ)*(((x44)*x60)^(0:ℕ)))*h92)
  have h96 : u20 - u20*x44*x60 = 0 := by linear_combination (u20)*h95
  have h97 : 1 - u20*x44*x60*x62 = 0 := zero_of_mul (pow_pos h93 1).ne' (by linear_combination h96 + ((-u20*x44*x60)*(u20)^(0:ℕ)*(((u20)*x62)^(0:ℕ)))*h94)
  have h98 : u1*u19 - u1*u19*u20*x44*x60*x62 - u10*u19 + u10*u19*u20*x44*x60*x62 + u11*u19 - u11*u19*u20*x44*x60*x62 - u12*u19 + u12*u19*u20*x44*x60*x62 + u15*u19 - u15*u19*u20*x44*x60*x62 - u16*u19 + u16*u19*u20*x44*x60*x62 - u19*u2 + u19*u2*u20*x44*x60*x62 - u19*u20*u7*x44*x60*x62 + u19*u20*u8*x44*x60*x62 - u19*u20*u9*x44*x60*x62 + u19*u7 - u19*u8 + u19*u9 = 0 := by linear_combination (u1*u19 - u10*u19 + u11*u19 - u12*u19 + u15*u19 - u16*u19 - u19*u2 + u19*u7 - u19*u8 + u19*u9)*h97
  have h99 : y1 = y25 := by linear_combination h89 - h87 + h98
  exact h99

/-- scaled momentum z -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((u 20) * ((n 0) * (n 3))) = (((u 16) * (u 19)) + ((((u 12) * (u 19)) + ((-((u 11) * (u 19))) + (((u 10) * (u 19)) + ((((u 8) * (u 19)) + ((-((u 7) * (u 19))) + (((u 2) * (u 19)) + (-((u 1) * (u 19)))))) + (-((u 9) * (u 19))))))) + (-((u 15) * (u 19)))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 20 24 rfl rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 19 23 rfl rfl), ← (Graph.input wf s u 12 16 rfl rfl), ← (Graph.input wf s u 11 15 rfl rfl), ← (Graph.input wf s u 10 14 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 9 13 rfl rfl), ← (Graph.input wf s u 15 19 rfl rfl)]
  exact core4 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 48) (g.valR s u 60) (g.valR s u 62) (g.valR s u 66) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 97) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 25 (.bin .add 4 5) rfl rfl) (Graph.row wf s u 1 26 (.bin .add 6 25) rfl rfl) (Graph.row wf s u 2 27 (.bin .add 7 26) rfl rfl) (Graph.row wf s u 3 28 (.bin .add 8 27) rfl rfl) (Graph.row wf s u 4 29 (.bin .add 9 28) rfl rfl) (Graph.row wf s u 5 30 (.bin .add 10 29) rfl rfl) (Graph.row wf s u 6 31 (.bin .add 11 30) rfl rfl) (Graph.row wf s u 7 32 (.bin .add 12 31) rfl rfl) (Graph.row wf s u 8 33 (.bin .add 13 32) rfl rfl) (Graph.row wf s u 9 34 (.bin .add 14 33) rfl rfl) (Graph.row wf s u 10 35 (.bin .add 15 34) rfl rfl) (Graph.row wf s u 11 36 (.bin .add 16 35) rfl rfl) (Graph.row wf s u 12 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s u 13 38 (.bin .add 18 37) rfl rfl) (Graph.row wf s u 14 39 (.bin .add 19 38) rfl rfl) (Graph.row wf s u 15 40 (.bin .add 20 39) rfl rfl) (Graph.row wf s u 16 41 (.bin .add 21 40) rfl rfl) (Graph.row wf s u 17 42 (.bin .add 22 41) rfl rfl) (Graph.row wf s u 18 43 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 19 44 (.bin .add 42 43) rfl rfl) (Graph.row wf s u 20 45 (.bin .mul 23 44) rfl rfl) (Graph.row wf s u 23 48 (.una .neg 15) rfl rfl) (Graph.row wf s u 35 60 (.una .rcp 44) rfl rfl) (Graph.row wf s u 37 62 (.una .rcp 24) rfl rfl) (Graph.row wf s u 41 66 (.una .neg 11) rfl rfl) (Graph.row wf s u 54 79 (.una .neg 5) rfl rfl) (Graph.row wf s u 55 80 (.bin .add 6 79) rfl rfl) (Graph.row wf s u 56 81 (.bin .add 66 80) rfl rfl) (Graph.row wf s u 57 82 (.bin .add 12 81) rfl rfl) (Graph.row wf s u 58 83 (.una .neg 13) rfl rfl) (Graph.row wf s u 59 84 (.bin .add 82 83) rfl rfl) (Graph.row wf s u 60 85 (.bin .add 14 84) rfl rfl) (Graph.row wf s u 61 86 (.bin .add 48 85) rfl rfl) (Graph.row wf s u 62 87 (.bin .add 16 86) rfl rfl) (Graph.row wf s u 63 88 (.una .neg 19) rfl rfl) (Graph.row wf s u 64 89 (.bin .add 87 88) rfl rfl) (Graph.row wf s u 65 90 (.bin .add 20 89) rfl rfl) (Graph.row wf s u 66 91 (.bin .mul 60 90) rfl rfl) (Graph.row wf s u 67 92 (.bin .mul 62 91) rfl rfl) (Graph.row wf s u 68 93 (.lit 0xbf80000000000000 (-1) 128) rfl rfl) (Graph.row wf s u 72 97 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 0 ⟨.ge, 4, 93⟩ rfl) (h.get 2 ⟨.ge, 5, 93⟩ rfl) (h.get 4 ⟨.ge, 6, 93⟩ rfl) (h.get 6 ⟨.ge, 7, 93⟩ rfl) (h.get 8 ⟨.ge, 8, 93⟩ rfl) (h.get 10 ⟨.ge, 9, 93⟩ rfl) (h.get 12 ⟨.ge, 10, 93⟩ rfl) (h.get 14 ⟨.ge, 11, 93⟩ rfl) (h.get 16 ⟨.ge, 12, 93⟩ rfl) (h.get 18 ⟨.ge, 13, 93⟩ rfl) (h.get 20 ⟨.ge, 14, 93⟩ rfl) (h.get 22 ⟨.ge, 15, 93⟩ rfl) (h.get 24 ⟨.ge, 16, 93⟩ rfl) (h.get 26 ⟨.ge, 17, 93⟩ rfl) (h.get 28 ⟨.ge, 18, 93⟩ rfl) (h.get 30 ⟨.ge, 19, 93⟩ rfl) (h.get 32 ⟨.ge, 20, 93⟩ rfl) (h.get 34 ⟨.ge, 21, 93⟩ rfl) (h.get 36 ⟨.ge, 22, 93⟩ rfl) (h.get 40 ⟨.ge, 24, 97⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 25 74])
def gStep : StepCert := ⟨100, gPlan, [(0, 989185, 70), (1, 583641, 67), (2, 583641, 67), (3, 583641, 67)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(989185, 70), (583641, 67), (583641, 67), (583641, 67)], [], 1, [(989185, 70), (583641, 67), (583641, 67), (583641, 67)], []⟩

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
    .inp 16,
    .inp 17,
    .inp 18,
    .inp 19,
    .inp 20,
    .bin .add 0 1,
    .bin .add 2 21,
    .bin .add 3 22,
    .bin .add 4 23,
    .bin .add 5 24,
    .bin .add 6 25,
    .bin .add 7 26,
    .bin .add 8 27,
    .bin .add 9 28,
    .bin .add 10 29,
    .bin .add 11 30,
    .bin .add 12 31,
    .bin .add 13 32,
    .bin .add 14 33,
    .bin .add 15 34,
    .bin .add 16 35,
    .bin .add 17 36,
    .bin .add 18 37,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 38 39,
    .una .neg 5,
    .bin .add 6 41,
    .una .neg 11,
    .bin .add 42 43,
    .una .neg 12,
    .bin .add 44 45,
    .una .neg 13,
    .bin .add 46 47,
    .una .neg 14,
    .bin .add 48 49,
    .bin .add 15 50,
    .bin .add 16 51,
    .bin .add 17 52,
    .bin .add 18 53,
    .una .neg 3,
    .bin .add 4 55,
    .una .neg 7,
    .bin .add 56 57,
    .una .neg 8,
    .bin .add 58 59,
    .bin .add 9 60,
    .bin .add 10 61,
    .bin .add 47 62,
    .bin .add 14 63,
    .una .neg 17,
    .bin .add 64 65,
    .bin .add 18 66,
    .una .neg 1,
    .bin .add 2 68,
    .bin .add 57 69,
    .bin .add 8 70,
    .una .neg 9,
    .bin .add 71 72,
    .bin .add 10 73,
    .bin .add 43 74,
    .bin .add 12 75,
    .una .neg 15,
    .bin .add 76 77,
    .bin .add 16 78,
    .bin .mul 19 40,
    .una .rcp 40,
    .bin .mul 54 81,
    .una .rcp 20,
    .bin .mul 82 83,
    .bin .mul 67 81,
    .bin .mul 83 85,
    .bin .mul 79 81,
    .bin .mul 83 87,
    .lit 0xbf80000000000000 (-1) 128,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fa0000000000000 (1) 32,
    .lit 0x3fc0000000000000 (1) 8],
  [80, 84, 86, 88], [⟨.ge, 0, 89⟩, ⟨.le, 0, 90⟩, ⟨.ge, 1, 89⟩, ⟨.le, 1, 90⟩, ⟨.ge, 2, 89⟩, ⟨.le, 2, 90⟩, ⟨.ge, 3, 89⟩, ⟨.le, 3, 90⟩, ⟨.ge, 4, 89⟩, ⟨.le, 4, 90⟩, ⟨.ge, 5, 89⟩, ⟨.le, 5, 90⟩, ⟨.ge, 6, 89⟩, ⟨.le, 6, 90⟩, ⟨.ge, 7, 89⟩, ⟨.le, 7, 90⟩, ⟨.ge, 8, 89⟩, ⟨.le, 8, 90⟩, ⟨.ge, 9, 89⟩, ⟨.le, 9, 90⟩, ⟨.ge, 10, 89⟩, ⟨.le, 10, 90⟩, ⟨.ge, 11, 89⟩, ⟨.le, 11, 90⟩, ⟨.ge, 12, 89⟩, ⟨.le, 12, 90⟩, ⟨.ge, 13, 89⟩, ⟨.le, 13, 90⟩, ⟨.ge, 14, 89⟩, ⟨.le, 14, 90⟩, ⟨.ge, 15, 89⟩, ⟨.le, 15, 90⟩, ⟨.ge, 16, 89⟩, ⟨.le, 16, 90⟩, ⟨.ge, 17, 89⟩, ⟨.le, 17, 90⟩, ⟨.ge, 18, 89⟩, ⟨.le, 18, 90⟩, ⟨.ge, 19, 91⟩, ⟨.le, 19, 92⟩, ⟨.ge, 20, 93⟩, ⟨.le, 20, 94⟩]⟩
def stepIds : List Nat := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 45, 60, 61, 62, 63, 77, 78, 91, 92, 93, 94, 95, 96, 97, 98]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
