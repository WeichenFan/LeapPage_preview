import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨12, 6, [
    .bin .mul 10 16,
    .bin .add 0 18,
    .bin .mul 11 16,
    .bin .add 1 20,
    .bin .mul 10 15,
    .bin .mul 11 15,
    .bin .mul 12 22,
    .bin .mul 13 23,
    .bin .sub 24 25,
    .bin .mul 16 26,
    .bin .sub 2 27,
    .bin .mul 13 22,
    .bin .mul 12 23,
    .bin .add 29 30,
    .bin .mul 16 31,
    .bin .sub 3 32,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 15 34,
    .bin .mul 16 35,
    .bin .mul 26 36,
    .bin .mul 31 36,
    .bin .mul 12 37,
    .bin .mul 13 38,
    .bin .sub 39 40,
    .bin .add 4 41,
    .bin .mul 13 37,
    .bin .mul 12 38,
    .bin .add 43 44,
    .bin .add 5 45,
    .bin .mul 10 17,
    .bin .add 6 47,
    .bin .mul 11 17,
    .bin .add 7 49,
    .bin .mul 17 26,
    .bin .sub 8 51,
    .bin .mul 17 31,
    .bin .sub 9 53,
    .bin .mul 12 14,
    .bin .mul 13 14,
    .bin .mul 55 55,
    .bin .mul 56 56,
    .bin .sub 57 58,
    .bin .mul 55 56,
    .bin .add 60 60,
    .bin .mul 10 59,
    .bin .mul 11 61,
    .bin .sub 62 63,
    .bin .mul 10 61,
    .bin .mul 11 59,
    .bin .add 65 66,
    .lit 0xc050000000000000 (-64) 1,
    .lit 0x4050000000000000 (64) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3ff8000000000000 (3) 2,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x4043800000000000 (39) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .bin .sub 15 34,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 15 78,
    .bin .mul 77 79,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 15 81,
    .bin .mul 80 82,
    .lit 0x401c000000000000 (7) 1,
    .bin .sub 15 84,
    .bin .mul 83 85,
    .lit 0x4022000000000000 (9) 1,
    .bin .sub 15 87,
    .bin .mul 86 88,
    .lit 0x4026000000000000 (11) 1,
    .bin .sub 15 90,
    .bin .mul 89 91,
    .lit 0x402a000000000000 (13) 1,
    .bin .sub 15 93,
    .bin .mul 92 94,
    .lit 0x402e000000000000 (15) 1,
    .bin .sub 15 96,
    .bin .mul 95 97,
    .lit 0x4031000000000000 (17) 1,
    .bin .sub 15 99,
    .bin .mul 98 100,
    .lit 0x4033000000000000 (19) 1,
    .bin .sub 15 102,
    .bin .mul 101 103,
    .lit 0x4035000000000000 (21) 1,
    .bin .sub 15 105,
    .bin .mul 104 106,
    .lit 0x4037000000000000 (23) 1,
    .bin .sub 15 108,
    .bin .mul 107 109,
    .lit 0x4039000000000000 (25) 1,
    .bin .sub 15 111,
    .bin .mul 110 112,
    .lit 0x403b000000000000 (27) 1,
    .bin .sub 15 114,
    .bin .mul 113 115,
    .lit 0x403d000000000000 (29) 1,
    .bin .sub 15 117,
    .bin .mul 116 118,
    .lit 0x403f000000000000 (31) 1,
    .bin .sub 15 120,
    .bin .mul 119 121,
    .lit 0x4040800000000000 (33) 1,
    .bin .sub 15 123,
    .bin .mul 122 124,
    .lit 0x4041800000000000 (35) 1,
    .bin .sub 15 126,
    .bin .mul 125 127,
    .lit 0x4042800000000000 (37) 1,
    .bin .sub 15 129,
    .bin .mul 128 130,
    .bin .sub 15 74,
    .bin .mul 131 132,
    .lit 0x0000000000000000 (0) 1],
  [19, 21, 28, 33, 42, 46, 48, 50, 52, 54, 64, 67], [⟨.ge, 0, 68⟩, ⟨.le, 0, 69⟩, ⟨.ge, 1, 68⟩, ⟨.le, 1, 69⟩, ⟨.ge, 2, 68⟩, ⟨.le, 2, 69⟩, ⟨.ge, 3, 68⟩, ⟨.le, 3, 69⟩, ⟨.ge, 4, 68⟩, ⟨.le, 4, 69⟩, ⟨.ge, 5, 68⟩, ⟨.le, 5, 69⟩, ⟨.ge, 6, 68⟩, ⟨.le, 6, 69⟩, ⟨.ge, 7, 68⟩, ⟨.le, 7, 69⟩, ⟨.ge, 8, 68⟩, ⟨.le, 8, 69⟩, ⟨.ge, 9, 68⟩, ⟨.le, 9, 69⟩, ⟨.ge, 10, 70⟩, ⟨.le, 10, 34⟩, ⟨.ge, 11, 70⟩, ⟨.le, 11, 34⟩, ⟨.ge, 12, 71⟩, ⟨.le, 12, 72⟩, ⟨.ge, 13, 70⟩, ⟨.le, 13, 34⟩, ⟨.ge, 14, 73⟩, ⟨.le, 14, 71⟩, ⟨.ge, 15, 34⟩, ⟨.le, 15, 74⟩, ⟨.ge, 16, 75⟩, ⟨.le, 16, 76⟩, ⟨.ge, 17, 75⟩, ⟨.le, 17, 76⟩, ⟨.ge, 133, 134⟩, ⟨.le, 133, 134⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 179, 451, 52, [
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
    .ldF 440 7 0,
    .ldF 439 7 8,
    .ldF 441 7 16,
    .ldF 442 7 24,
    .ldF 443 7 32,
    .ldF 444 7 40,
    .ldF 445 7 48,
    .ldF 446 7 56,
    .ldF 447 7 64,
    .ldF 448 7 72,
    .ldF 449 7 80,
    .ldF 450 7 88,
    .cvta 21 2,
    .madw 23 1 48 21,
    .ldF 69 23 0,
    .ldF 70 23 8,
    .ldF 71 23 16,
    .ldF 72 23 24,
    .ldF 73 23 32,
    .ldF 74 23 40,
    .immF 232 4607182418800017408,
    .bin .add 75 72 232,
    .bin .mul 78 73 75,
    .bin .mul 81 69 71,
    .bin .mul 84 70 71,
    .bin .mul 87 81 81,
    .bin .mul 90 84 84,
    .bin .sub 93 87 90,
    .bin .mul 96 81 84,
    .bin .add 99 96 96,
    .bin .sub 102 72 232,
    .immF 107 4613937818241073152,
    .bin .sub 105 72 107,
    .bin .mul 108 102 105,
    .immF 113 4617315517961601024,
    .bin .sub 111 72 113,
    .bin .mul 114 108 111,
    .immF 119 4619567317775286272,
    .bin .sub 117 72 119,
    .bin .mul 120 114 117,
    .immF 125 4621256167635550208,
    .bin .sub 123 72 125,
    .bin .mul 126 120 123,
    .immF 131 4622382067542392832,
    .bin .sub 129 72 131,
    .bin .mul 132 126 129,
    .immF 137 4623507967449235456,
    .bin .sub 135 72 137,
    .bin .mul 138 132 135,
    .immF 143 4624633867356078080,
    .bin .sub 141 72 143,
    .bin .mul 144 138 141,
    .immF 149 4625478292286210048,
    .bin .sub 147 72 149,
    .bin .mul 150 144 147,
    .immF 155 4626041242239631360,
    .bin .sub 153 72 155,
    .bin .mul 156 150 153,
    .immF 161 4626604192193052672,
    .bin .sub 159 72 161,
    .bin .mul 162 156 159,
    .immF 167 4627167142146473984,
    .bin .sub 165 72 167,
    .bin .mul 168 162 165,
    .immF 173 4627730092099895296,
    .bin .sub 171 72 173,
    .bin .mul 174 168 171,
    .immF 179 4628293042053316608,
    .bin .sub 177 72 179,
    .bin .mul 180 174 177,
    .immF 185 4628855992006737920,
    .bin .sub 183 72 185,
    .bin .mul 186 180 183,
    .immF 191 4629418941960159232,
    .bin .sub 189 72 191,
    .bin .mul 192 186 189,
    .immF 197 4629841154425225216,
    .bin .sub 195 72 197,
    .bin .mul 198 192 195,
    .immF 203 4630122629401935872,
    .bin .sub 201 72 203,
    .bin .mul 204 198 201,
    .immF 209 4630404104378646528,
    .bin .sub 207 72 209,
    .bin .mul 210 204 207,
    .immF 234 4630685579355357184,
    .bin .sub 213 72 234,
    .bin .mul 216 210 213,
    .immF 230 4602678819172646912,
    .bit .ge 15 69 230,
    .imm32 178 1,
    .and32 16 178 15,
    .immF 222 4609434218613702656,
    .bit .le 19 69 222,
    .and32 20 16 19,
    .immF 224 13830554455654793216,
    .bit .ge 23 70 224,
    .and32 24 20 23,
    .bit .le 27 70 232,
    .and32 28 24 27,
    .immF 228 4589168020290535424,
    .bit .ge 31 71 228,
    .and32 32 28 31,
    .bit .le 35 71 230,
    .and32 36 32 35,
    .bit .ge 39 72 232,
    .and32 40 36 39,
    .bit .le 43 72 234,
    .and32 44 40 43,
    .immF 240 13844065254536904704,
    .bit .ge 47 73 240,
    .and32 48 44 47,
    .immF 242 4620693217682128896,
    .bit .le 51 73 242,
    .and32 52 48 51,
    .bit .ge 55 74 240,
    .and32 56 52 55,
    .bit .le 59 74 242,
    .and32 60 56 59,
    .immF 246 0,
    .bit .ge 63 216 246,
    .and32 64 60 63,
    .bit .le 67 216 246,
    .and32 68 64 67,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 178 1,
    .imm32 176 0,
    .movF 427 450,
    .movF 428 449,
    .movF 429 448,
    .movF 430 447,
    .movF 431 446,
    .movF 432 445,
    .movF 433 444,
    .movF 434 443,
    .movF 435 442,
    .movF 436 441,
    .movF 437 440,
    .movF 438 439], .next⟩,
  ⟨some 3, true, [
    .and32 74 178 68,
    .bin .mul 247 428 73,
    .bin .add 440 437 247,
    .bin .mul 253 427 73,
    .bin .add 439 438 253,
    .bin .mul 259 428 72,
    .bin .mul 262 427 72,
    .bin .mul 265 69 259,
    .bin .mul 268 70 262,
    .bin .sub 271 265 268,
    .bin .mul 274 73 271,
    .bin .sub 441 436 274,
    .bin .mul 280 70 259,
    .bin .mul 283 69 262,
    .bin .add 286 280 283,
    .bin .mul 289 73 286,
    .bin .sub 442 435 289,
    .bin .mul 295 271 78,
    .bin .mul 298 286 78,
    .bin .mul 301 69 295,
    .bin .mul 304 70 298,
    .bin .sub 307 301 304,
    .bin .add 443 434 307,
    .bin .mul 313 70 295,
    .bin .mul 316 69 298,
    .bin .add 319 313 316,
    .bin .add 444 433 319,
    .bin .mul 325 428 74,
    .bin .add 445 432 325,
    .bin .mul 331 427 74,
    .bin .add 446 431 331,
    .bin .mul 337 74 271,
    .bin .sub 447 430 337,
    .bin .mul 343 74 286,
    .bin .sub 448 429 343,
    .bin .mul 349 428 93,
    .bin .mul 352 427 99,
    .bin .sub 449 349 352,
    .bin .mul 358 428 99,
    .bin .mul 361 427 93,
    .bin .add 450 358 361,
    .immF 404 13857576053419016192,
    .bit .ge 77 437 404,
    .and32 78 74 77,
    .immF 406 4634204016564240384,
    .bit .le 81 437 406,
    .and32 82 78 81,
    .bit .ge 85 438 404,
    .and32 86 82 85,
    .bit .le 89 438 406,
    .and32 90 86 89,
    .bit .ge 93 436 404,
    .and32 94 90 93,
    .bit .le 97 436 406,
    .and32 98 94 97,
    .bit .ge 101 435 404,
    .and32 102 98 101,
    .bit .le 105 435 406,
    .and32 106 102 105,
    .bit .ge 109 434 404,
    .and32 110 106 109,
    .bit .le 113 434 406,
    .and32 114 110 113,
    .bit .ge 117 433 404,
    .and32 118 114 117,
    .bit .le 121 433 406,
    .and32 122 118 121,
    .bit .ge 125 432 404,
    .and32 126 122 125,
    .bit .le 129 432 406,
    .and32 130 126 129,
    .bit .ge 133 431 404,
    .and32 134 130 133,
    .bit .le 137 431 406,
    .and32 138 134 137,
    .bit .ge 141 430 404,
    .and32 142 138 141,
    .bit .le 145 430 406,
    .and32 146 142 145,
    .bit .ge 149 429 404,
    .and32 150 146 149,
    .bit .le 153 429 406,
    .and32 154 150 153,
    .immF 412 13830554455654793216,
    .bit .ge 157 428 412,
    .and32 158 154 157,
    .immF 414 4607182418800017408,
    .bit .le 161 428 414,
    .and32 162 158 161,
    .bit .ge 165 427 412,
    .and32 166 162 165,
    .bit .le 169 427 414,
    .and32 178 166 169,
    .add32 176 176 1,
    .setpR .lt 3 176 8,
    .movF 427 450,
    .movF 428 449,
    .movF 429 448,
    .movF 430 447,
    .movF 431 446,
    .movF 432 445,
    .movF 433 444,
    .movF 434 443,
    .movF 435 442,
    .movF 436 441,
    .movF 437 440,
    .movF 438 439], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 31 3,
    .madw 33 1 96 31,
    .cvta 35 4,
    .madw 37 1 4 35,
    .stF 33 0 440,
    .stF 33 8 439,
    .stF 33 16 441,
    .stF 33 24 442,
    .stF 33 32 443,
    .stF 33 40 444,
    .stF 33 48 445,
    .stF 33 56 446,
    .stF 33 64 447,
    .stF 33 72 448,
    .stF 33 80 449,
    .stF 33 88 450,
    .st32 37 0 178], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[12, 13, 14, 15, 16, 17, 34, 35, 36, 55, 56, 57, 58, 59, 60, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 12, 13, 14, 15, 16, 17, 0, 35, 36, 55, 56, 57, 58, 59, 60, 61, 77, 0, 79, 80, 0, 82, 83, 0, 85, 86, 0, 88, 89, 0, 91, 92, 0, 94, 95, 0, 97, 98, 0, 100, 101, 0, 103, 104, 0, 106, 107, 0, 109, 110, 0, 112, 113, 0, 115, 116, 0, 118, 119, 0, 121, 122, 0, 124, 125, 0, 127, 128, 0, 130, 131, 0, 132, 133, 0, 24, 0, 0, 0, 25, 0, 0, 26, 0, 27, 0, 0, 28, 0, 29, 0, 30, 0, 31, 0, 0, 32, 0, 0, 33, 0, 34, 0, 35, 0, 0, 36, 0, 37, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 62, 63, 64, 65, 66, 67, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 0, 20, 0, 0, 21, 0, 22, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(428, (.val 10)), (73, (.val 16)), (437, (.val 0)), (427, (.val 11)), (438, (.val 1)), (72, (.val 15)), (69, (.val 12)), (70, (.val 13)), (436, (.val 2)), (435, (.val 3)), (78, (.val 36)), (434, (.val 4)), (433, (.val 5)), (74, (.val 17)), (432, (.val 6)), (431, (.val 7)), (430, (.val 8)), (429, (.val 9)), (93, (.val 59)), (99, (.val 61))], [(178, (.flg true 0)), (68, (.flg false 274861129728)), (176, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(440, (.val 0)), (439, (.val 1)), (441, (.val 2)), (442, (.val 3)), (443, (.val 4)), (444, (.val 5)), (445, (.val 6)), (446, (.val 7)), (447, (.val 8)), (448, (.val 9)), (449, (.val 10)), (450, (.val 11))], [(1, .env), (178, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (561341, 562), (561341, 562)]

theorem core0 (s0 s6 s10 u4 u5 x18 x19 x47 x48 y0 y1 y2 y3 : ℝ)
    (ex18 : x18 = (s10 * u4))
    (ex19 : x19 = (s0 + x18))
    (ex47 : x47 = (s10 * u5))
    (ex48 : x48 = (s6 + x47))
    (ey0 : y0 = (x19 - s0))
    (ey1 : y1 = (u5 * y0))
    (ey2 : y2 = (x48 - s6))
    (ey3 : y3 = (u4 * y2))
    : y1 = y3 := by
  have h10 : x19 = s0 + s10*u4 := by linear_combination ex19 + ex18
  have h11 : x48 = s10*u5 + s6 := by linear_combination ex48 + ex47
  have h12 : y0 = s10*u4 := by linear_combination ey0 + h10
  have h13 : y1 = s10*u4*u5 := by linear_combination ey1 + (u5)*h12
  have h14 : y2 = s10*u5 := by linear_combination ey2 + h11
  have h15 : y3 = s10*u4*u5 := by linear_combination ey3 + (u4)*h14
  have h16 : y1 = y3 := by linear_combination h13 - h15
  exact h16

/-- shared harmonic real part -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((u 5) * ((n 0) - (s 0))) = ((u 4) * ((n 6) - (s 6)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 5 17 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 4 16 rfl rfl), ← (Graph.state wf s u 6 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 6) (g.valR s u 10) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 47) (g.valR s u 48) _ _ _ _ (Graph.row wf s u 0 18 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 1 19 (.bin .add 0 18) rfl rfl) (Graph.row wf s u 29 47 (.bin .mul 10 17) rfl rfl) (Graph.row wf s u 30 48 (.bin .add 6 47) rfl rfl) rfl rfl rfl rfl

theorem core1 (s1 s7 s11 u4 u5 x20 x21 x49 x50 y0 y1 y2 y3 : ℝ)
    (ex20 : x20 = (s11 * u4))
    (ex21 : x21 = (s1 + x20))
    (ex49 : x49 = (s11 * u5))
    (ex50 : x50 = (s7 + x49))
    (ey0 : y0 = (x21 - s1))
    (ey1 : y1 = (u5 * y0))
    (ey2 : y2 = (x50 - s7))
    (ey3 : y3 = (u4 * y2))
    : y1 = y3 := by
  have h10 : x21 = s1 + s11*u4 := by linear_combination ex21 + ex20
  have h11 : x50 = s11*u5 + s7 := by linear_combination ex50 + ex49
  have h12 : y0 = s11*u4 := by linear_combination ey0 + h10
  have h13 : y1 = s11*u4*u5 := by linear_combination ey1 + (u5)*h12
  have h14 : y2 = s11*u5 := by linear_combination ey2 + h11
  have h15 : y3 = s11*u4*u5 := by linear_combination ey3 + (u4)*h14
  have h16 : y1 = y3 := by linear_combination h13 - h15
  exact h16

/-- shared harmonic imaginary part -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((u 5) * ((n 1) - (s 1))) = ((u 4) * ((n 7) - (s 7)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 5 17 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 4 16 rfl rfl), ← (Graph.state wf s u 7 rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 7) (g.valR s u 11) (g.valR s u 16) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 49) (g.valR s u 50) _ _ _ _ (Graph.row wf s u 2 20 (.bin .mul 11 16) rfl rfl) (Graph.row wf s u 3 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 31 49 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 32 50 (.bin .add 7 49) rfl rfl) rfl rfl rfl rfl

theorem core2 (s0 s6 s10 u4 u5 x18 x19 x47 x48 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex18 : x18 = (s10 * u4))
    (ex19 : x19 = (s0 + x18))
    (ex47 : x47 = (s10 * u5))
    (ex48 : x48 = (s6 + x47))
    (ey0 : y0 = (x19 - s0))
    (ey1 : y1 = (x48 - s6))
    (ey2 : y2 = (u4 * y0))
    (ey3 : y3 = (u5 * y1))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u4 * u4))
    (ey6 : y6 = (u5 * u5))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s10 * y7))
    : y4 = y8 := by
  have h10 : x19 = s0 + s10*u4 := by linear_combination ex19 + ex18
  have h11 : x48 = s10*u5 + s6 := by linear_combination ex48 + ex47
  have h12 : y0 = s10*u4 := by linear_combination ey0 + h10
  have h13 : y2 = s10*u4^(2:ℕ) := by linear_combination ey2 + (u4)*h12
  have h14 : y1 = s10*u5 := by linear_combination ey1 + h11
  have h15 : y3 = s10*u5^(2:ℕ) := by linear_combination ey3 + (u5)*h14
  have h16 : y7 = u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
  have h17 : y4 = s10*u4^(2:ℕ) + s10*u5^(2:ℕ) := by linear_combination ey4 + h13 + h15
  have h18 : y8 = s10*u4^(2:ℕ) + s10*u5^(2:ℕ) := by linear_combination ey8 + (s10)*h16
  have h19 : y4 = y8 := by linear_combination h17 - h18
  exact h19

/-- coefficient projection real part -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((u 4) * ((n 0) - (s 0))) + ((u 5) * ((n 6) - (s 6)))) = ((s 10) * (((u 4) * (u 4)) + ((u 5) * (u 5))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 4 16 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 5 17 rfl rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 10 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 6) (g.valR s u 10) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 47) (g.valR s u 48) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 18 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 1 19 (.bin .add 0 18) rfl rfl) (Graph.row wf s u 29 47 (.bin .mul 10 17) rfl rfl) (Graph.row wf s u 30 48 (.bin .add 6 47) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s1 s7 s11 u4 u5 x20 x21 x49 x50 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex20 : x20 = (s11 * u4))
    (ex21 : x21 = (s1 + x20))
    (ex49 : x49 = (s11 * u5))
    (ex50 : x50 = (s7 + x49))
    (ey0 : y0 = (x21 - s1))
    (ey1 : y1 = (x50 - s7))
    (ey2 : y2 = (u4 * y0))
    (ey3 : y3 = (u5 * y1))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u4 * u4))
    (ey6 : y6 = (u5 * u5))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s11 * y7))
    : y4 = y8 := by
  have h10 : x21 = s1 + s11*u4 := by linear_combination ex21 + ex20
  have h11 : x50 = s11*u5 + s7 := by linear_combination ex50 + ex49
  have h12 : y0 = s11*u4 := by linear_combination ey0 + h10
  have h13 : y2 = s11*u4^(2:ℕ) := by linear_combination ey2 + (u4)*h12
  have h14 : y1 = s11*u5 := by linear_combination ey1 + h11
  have h15 : y3 = s11*u5^(2:ℕ) := by linear_combination ey3 + (u5)*h14
  have h16 : y7 = u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
  have h17 : y4 = s11*u4^(2:ℕ) + s11*u5^(2:ℕ) := by linear_combination ey4 + h13 + h15
  have h18 : y8 = s11*u4^(2:ℕ) + s11*u5^(2:ℕ) := by linear_combination ey8 + (s11)*h16
  have h19 : y4 = y8 := by linear_combination h17 - h18
  exact h19

/-- coefficient projection imaginary part -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((u 4) * ((n 1) - (s 1))) + ((u 5) * ((n 7) - (s 7)))) = ((s 11) * (((u 4) * (u 4)) + ((u 5) * (u 5))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 4 16 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 5 17 rfl rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 11 rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 7) (g.valR s u 11) (g.valR s u 16) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 49) (g.valR s u 50) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 2 20 (.bin .mul 11 16) rfl rfl) (Graph.row wf s u 3 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 31 49 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 32 50 (.bin .add 7 49) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s0 s1 s2 s10 s11 u0 u1 u3 u4 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex18 : x18 = (s10 * u4))
    (ex19 : x19 = (s0 + x18))
    (ex20 : x20 = (s11 * u4))
    (ex21 : x21 = (s1 + x20))
    (ex22 : x22 = (s10 * u3))
    (ex23 : x23 = (s11 * u3))
    (ex24 : x24 = (u0 * x22))
    (ex25 : x25 = (u1 * x23))
    (ex26 : x26 = (x24 - x25))
    (ex27 : x27 = (u4 * x26))
    (ex28 : x28 = (s2 - x27))
    (ey0 : y0 = (x19 - s0))
    (ey1 : y1 = (x21 - s1))
    (ey2 : y2 = (x28 - s2))
    (ey3 : y3 = (u0 * y0))
    (ey4 : y4 = (u1 * y1))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (u3 * y5))
    (ey7 : y7 = (y2 + y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y7 = y8 := by
  have h18 : x24 = s10*u0*u3 := by linear_combination ex24 + (u0)*ex22
  have h19 : x25 = s11*u1*u3 := by linear_combination ex25 + (u1)*ex23
  have h20 : x26 = s10*u0*u3 - s11*u1*u3 := by linear_combination ex26 + h18 - h19
  have h21 : x27 = s10*u0*u3*u4 - s11*u1*u3*u4 := by linear_combination ex27 + (u4)*h20
  have h22 : x28 = -s10*u0*u3*u4 + s11*u1*u3*u4 + s2 := by linear_combination ex28 - h21
  have h23 : y2 = -s10*u0*u3*u4 + s11*u1*u3*u4 := by linear_combination ey2 + h22
  have h24 : x19 = s0 + s10*u4 := by linear_combination ex19 + ex18
  have h25 : x21 = s1 + s11*u4 := by linear_combination ex21 + ex20
  have h26 : y0 = s10*u4 := by linear_combination ey0 + h24
  have h27 : y1 = s11*u4 := by linear_combination ey1 + h25
  have h28 : y3 = s10*u0*u4 := by linear_combination ey3 + (u0)*h26
  have h29 : y4 = s11*u1*u4 := by linear_combination ey4 + (u1)*h27
  have h30 : y5 = s10*u0*u4 - s11*u1*u4 := by linear_combination ey5 + h28 - h29
  have h31 : y6 = s10*u0*u3*u4 - s11*u1*u3*u4 := by linear_combination ey6 + (u3)*h30
  have h32 : y7 = 0 := by linear_combination ey7 + h23 + h31
  have h33 : y7 = y8 := by linear_combination h32 - ey8
  exact h33

/-- phi derivative residual real part -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((n 2) - (s 2)) + ((u 3) * (((u 0) * ((n 0) - (s 0))) - ((u 1) * ((n 1) - (s 1)))))) = (0:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 18 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 1 19 (.bin .add 0 18) rfl rfl) (Graph.row wf s u 2 20 (.bin .mul 11 16) rfl rfl) (Graph.row wf s u 3 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 4 22 (.bin .mul 10 15) rfl rfl) (Graph.row wf s u 5 23 (.bin .mul 11 15) rfl rfl) (Graph.row wf s u 6 24 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 7 25 (.bin .mul 13 23) rfl rfl) (Graph.row wf s u 8 26 (.bin .sub 24 25) rfl rfl) (Graph.row wf s u 9 27 (.bin .mul 16 26) rfl rfl) (Graph.row wf s u 10 28 (.bin .sub 2 27) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core5 (s0 s1 s3 s10 s11 u0 u1 u3 u4 x18 x19 x20 x21 x22 x23 x29 x30 x31 x32 x33 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex18 : x18 = (s10 * u4))
    (ex19 : x19 = (s0 + x18))
    (ex20 : x20 = (s11 * u4))
    (ex21 : x21 = (s1 + x20))
    (ex22 : x22 = (s10 * u3))
    (ex23 : x23 = (s11 * u3))
    (ex29 : x29 = (u1 * x22))
    (ex30 : x30 = (u0 * x23))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (u4 * x31))
    (ex33 : x33 = (s3 - x32))
    (ey0 : y0 = (x19 - s0))
    (ey1 : y1 = (x21 - s1))
    (ey2 : y2 = (x33 - s3))
    (ey3 : y3 = (u0 * y1))
    (ey4 : y4 = (u1 * y0))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (u3 * y5))
    (ey7 : y7 = (y2 + y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y7 = y8 := by
  have h18 : x29 = s10*u1*u3 := by linear_combination ex29 + (u1)*ex22
  have h19 : x30 = s11*u0*u3 := by linear_combination ex30 + (u0)*ex23
  have h20 : x31 = s10*u1*u3 + s11*u0*u3 := by linear_combination ex31 + h18 + h19
  have h21 : x32 = s10*u1*u3*u4 + s11*u0*u3*u4 := by linear_combination ex32 + (u4)*h20
  have h22 : x33 = -s10*u1*u3*u4 - s11*u0*u3*u4 + s3 := by linear_combination ex33 - h21
  have h23 : y2 = -s10*u1*u3*u4 - s11*u0*u3*u4 := by linear_combination ey2 + h22
  have h24 : x19 = s0 + s10*u4 := by linear_combination ex19 + ex18
  have h25 : x21 = s1 + s11*u4 := by linear_combination ex21 + ex20
  have h26 : y0 = s10*u4 := by linear_combination ey0 + h24
  have h27 : y1 = s11*u4 := by linear_combination ey1 + h25
  have h28 : y3 = s11*u0*u4 := by linear_combination ey3 + (u0)*h27
  have h29 : y4 = s10*u1*u4 := by linear_combination ey4 + (u1)*h26
  have h30 : y5 = s10*u1*u4 + s11*u0*u4 := by linear_combination ey5 + h28 + h29
  have h31 : y6 = s10*u1*u3*u4 + s11*u0*u3*u4 := by linear_combination ey6 + (u3)*h30
  have h32 : y7 = 0 := by linear_combination ey7 + h23 + h31
  have h33 : y7 = y8 := by linear_combination h32 - ey8
  exact h33

/-- phi derivative residual imaginary part -/
def Fact5 (s u n : Nat → ℝ) : Prop := (((n 3) - (s 3)) + ((u 3) * (((u 0) * ((n 1) - (s 1))) + ((u 1) * ((n 0) - (s 0)))))) = (0:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 18 (.bin .mul 10 16) rfl rfl) (Graph.row wf s u 1 19 (.bin .add 0 18) rfl rfl) (Graph.row wf s u 2 20 (.bin .mul 11 16) rfl rfl) (Graph.row wf s u 3 21 (.bin .add 1 20) rfl rfl) (Graph.row wf s u 4 22 (.bin .mul 10 15) rfl rfl) (Graph.row wf s u 5 23 (.bin .mul 11 15) rfl rfl) (Graph.row wf s u 11 29 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 12 30 (.bin .mul 12 23) rfl rfl) (Graph.row wf s u 13 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 14 32 (.bin .mul 16 31) rfl rfl) (Graph.row wf s u 15 33 (.bin .sub 3 32) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core6 (s2 s3 s4 u0 u1 u3 u4 x26 x27 x28 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ)
    (ex27 : x27 = (u4 * x26))
    (ex28 : x28 = (s2 - x27))
    (ex32 : x32 = (u4 * x31))
    (ex33 : x33 = (s3 - x32))
    (ex34 : x34 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = (u3 + x34))
    (ex36 : x36 = (u4 * x35))
    (ex37 : x37 = (x26 * x36))
    (ex38 : x38 = (x31 * x36))
    (ex39 : x39 = (u0 * x37))
    (ex40 : x40 = (u1 * x38))
    (ex41 : x41 = (x39 - x40))
    (ex42 : x42 = (s4 + x41))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u3 + y0))
    (ey2 : y2 = (x28 - s2))
    (ey3 : y3 = (x33 - s3))
    (ey4 : y4 = (x42 - s4))
    (ey5 : y5 = (u0 * y2))
    (ey6 : y6 = (u1 * y3))
    (ey7 : y7 = (y5 - y6))
    (ey8 : y8 = (y1 * y7))
    (ey9 : y9 = (y4 + y8))
    (ey10 : y10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y9 = y10 := by
  norm_num at ex34 ey0 ey10
  linear_combination (-1) * ey10 + ey9 + ey8 + (y1) * ey7 + (-y1) * ey6 + (y1) * ey5 + ey4 + (-u1*y1) * ey3 + (u0*y1) * ey2 + (-s2*u0 + s3*u1 + u0*x28 - u1*x33) * ey1 + (-s2*u0 + s3*u1 + u0*x28 - u1*x33) * ey0 + ex42 + ex41 + (-1) * ex40 + ex39 + (-u1) * ex38 + (u0) * ex37 + (u0*x26 - u1*x31) * ex36 + (u0*u4*x26 - u1*u4*x31) * ex35 + (u0*u4*x26 - u1*u4*x31) * ex34 + (-u1 - u1*u3) * ex33 + (u1 + u1*u3) * ex32 + (u0 + u0*u3) * ex28 + (-u0 - u0*u3) * ex27

/-- dphi derivative residual real part -/
def Fact6 (s u n : Nat → ℝ) : Prop := (((n 4) - (s 4)) + (((u 3) + (1:ℝ)) * (((u 0) * ((n 2) - (s 2))) - ((u 1) * ((n 3) - (s 3)))))) = (0:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.state wf s u 3 rfl)]
  exact core6 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (1:ℝ) _ _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 9 27 (.bin .mul 16 26) rfl rfl) (Graph.row wf s u 10 28 (.bin .sub 2 27) rfl rfl) (Graph.row wf s u 14 32 (.bin .mul 16 31) rfl rfl) (Graph.row wf s u 15 33 (.bin .sub 3 32) rfl rfl) (Graph.row wf s u 16 34 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 17 35 (.bin .add 15 34) rfl rfl) (Graph.row wf s u 18 36 (.bin .mul 16 35) rfl rfl) (Graph.row wf s u 19 37 (.bin .mul 26 36) rfl rfl) (Graph.row wf s u 20 38 (.bin .mul 31 36) rfl rfl) (Graph.row wf s u 21 39 (.bin .mul 12 37) rfl rfl) (Graph.row wf s u 22 40 (.bin .mul 13 38) rfl rfl) (Graph.row wf s u 23 41 (.bin .sub 39 40) rfl rfl) (Graph.row wf s u 24 42 (.bin .add 4 41) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core7 (s2 s3 s5 u0 u1 u3 u4 x26 x27 x28 x31 x32 x33 x34 x35 x36 x37 x38 x43 x44 x45 x46 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ)
    (ex27 : x27 = (u4 * x26))
    (ex28 : x28 = (s2 - x27))
    (ex32 : x32 = (u4 * x31))
    (ex33 : x33 = (s3 - x32))
    (ex34 : x34 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = (u3 + x34))
    (ex36 : x36 = (u4 * x35))
    (ex37 : x37 = (x26 * x36))
    (ex38 : x38 = (x31 * x36))
    (ex43 : x43 = (u1 * x37))
    (ex44 : x44 = (u0 * x38))
    (ex45 : x45 = (x43 + x44))
    (ex46 : x46 = (s5 + x45))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u3 + y0))
    (ey2 : y2 = (x28 - s2))
    (ey3 : y3 = (x33 - s3))
    (ey4 : y4 = (x46 - s5))
    (ey5 : y5 = (u0 * y3))
    (ey6 : y6 = (u1 * y2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (y1 * y7))
    (ey9 : y9 = (y4 + y8))
    (ey10 : y10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y9 = y10 := by
  norm_num at ex34 ey0 ey10
  linear_combination (-1) * ey10 + ey9 + ey8 + (y1) * ey7 + (y1) * ey6 + (y1) * ey5 + ey4 + (u0*y1) * ey3 + (u1*y1) * ey2 + (-s2*u1 - s3*u0 + u0*x33 + u1*x28) * ey1 + (-s2*u1 - s3*u0 + u0*x33 + u1*x28) * ey0 + ex46 + ex45 + ex44 + ex43 + (u0) * ex38 + (u1) * ex37 + (u0*x31 + u1*x26) * ex36 + (u0*u4*x31 + u1*u4*x26) * ex35 + (u0*u4*x31 + u1*u4*x26) * ex34 + (u0 + u0*u3) * ex33 + (-u0 - u0*u3) * ex32 + (u1 + u1*u3) * ex28 + (-u1 - u1*u3) * ex27

/-- dphi derivative residual imaginary part -/
def Fact7 (s u n : Nat → ℝ) : Prop := (((n 5) - (s 5)) + (((u 3) + (1:ℝ)) * (((u 0) * ((n 3) - (s 3))) + ((u 1) * ((n 2) - (s 2)))))) = (0:ℝ)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.state wf s u 2 rfl)]
  exact core7 (g.valR s u 2) (g.valR s u 3) (g.valR s u 5) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (1:ℝ) _ _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 9 27 (.bin .mul 16 26) rfl rfl) (Graph.row wf s u 10 28 (.bin .sub 2 27) rfl rfl) (Graph.row wf s u 14 32 (.bin .mul 16 31) rfl rfl) (Graph.row wf s u 15 33 (.bin .sub 3 32) rfl rfl) (Graph.row wf s u 16 34 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 17 35 (.bin .add 15 34) rfl rfl) (Graph.row wf s u 18 36 (.bin .mul 16 35) rfl rfl) (Graph.row wf s u 19 37 (.bin .mul 26 36) rfl rfl) (Graph.row wf s u 20 38 (.bin .mul 31 36) rfl rfl) (Graph.row wf s u 25 43 (.bin .mul 13 37) rfl rfl) (Graph.row wf s u 26 44 (.bin .mul 12 38) rfl rfl) (Graph.row wf s u 27 45 (.bin .add 43 44) rfl rfl) (Graph.row wf s u 28 46 (.bin .add 5 45) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core8 (s6 s7 s8 s10 s11 u0 u1 u3 u5 x22 x23 x24 x25 x26 x47 x48 x49 x50 x51 x52 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex22 : x22 = (s10 * u3))
    (ex23 : x23 = (s11 * u3))
    (ex24 : x24 = (u0 * x22))
    (ex25 : x25 = (u1 * x23))
    (ex26 : x26 = (x24 - x25))
    (ex47 : x47 = (s10 * u5))
    (ex48 : x48 = (s6 + x47))
    (ex49 : x49 = (s11 * u5))
    (ex50 : x50 = (s7 + x49))
    (ex51 : x51 = (u5 * x26))
    (ex52 : x52 = (s8 - x51))
    (ey0 : y0 = (x48 - s6))
    (ey1 : y1 = (x50 - s7))
    (ey2 : y2 = (x52 - s8))
    (ey3 : y3 = (u0 * y0))
    (ey4 : y4 = (u1 * y1))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = (u3 * y5))
    (ey7 : y7 = (y2 + y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y7 = y8 := by
  have h18 : x24 = s10*u0*u3 := by linear_combination ex24 + (u0)*ex22
  have h19 : x25 = s11*u1*u3 := by linear_combination ex25 + (u1)*ex23
  have h20 : x26 = s10*u0*u3 - s11*u1*u3 := by linear_combination ex26 + h18 - h19
  have h21 : x51 = s10*u0*u3*u5 - s11*u1*u3*u5 := by linear_combination ex51 + (u5)*h20
  have h22 : x52 = -s10*u0*u3*u5 + s11*u1*u3*u5 + s8 := by linear_combination ex52 - h21
  have h23 : y2 = -s10*u0*u3*u5 + s11*u1*u3*u5 := by linear_combination ey2 + h22
  have h24 : x48 = s10*u5 + s6 := by linear_combination ex48 + ex47
  have h25 : x50 = s11*u5 + s7 := by linear_combination ex50 + ex49
  have h26 : y0 = s10*u5 := by linear_combination ey0 + h24
  have h27 : y1 = s11*u5 := by linear_combination ey1 + h25
  have h28 : y3 = s10*u0*u5 := by linear_combination ey3 + (u0)*h26
  have h29 : y4 = s11*u1*u5 := by linear_combination ey4 + (u1)*h27
  have h30 : y5 = s10*u0*u5 - s11*u1*u5 := by linear_combination ey5 + h28 - h29
  have h31 : y6 = s10*u0*u3*u5 - s11*u1*u3*u5 := by linear_combination ey6 + (u3)*h30
  have h32 : y7 = 0 := by linear_combination ey7 + h23 + h31
  have h33 : y7 = y8 := by linear_combination h32 - ey8
  exact h33

/-- psi derivative residual real part -/
def Fact8 (s u n : Nat → ℝ) : Prop := (((n 8) - (s 8)) + ((u 3) * (((u 0) * ((n 6) - (s 6))) - ((u 1) * ((n 7) - (s 7)))))) = (0:ℝ)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 8 rfl), ← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.state wf s u 7 rfl)]
  exact core8 (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 17) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 4 22 (.bin .mul 10 15) rfl rfl) (Graph.row wf s u 5 23 (.bin .mul 11 15) rfl rfl) (Graph.row wf s u 6 24 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 7 25 (.bin .mul 13 23) rfl rfl) (Graph.row wf s u 8 26 (.bin .sub 24 25) rfl rfl) (Graph.row wf s u 29 47 (.bin .mul 10 17) rfl rfl) (Graph.row wf s u 30 48 (.bin .add 6 47) rfl rfl) (Graph.row wf s u 31 49 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 32 50 (.bin .add 7 49) rfl rfl) (Graph.row wf s u 33 51 (.bin .mul 17 26) rfl rfl) (Graph.row wf s u 34 52 (.bin .sub 8 51) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core9 (s6 s7 s9 s10 s11 u0 u1 u3 u5 x22 x23 x29 x30 x31 x47 x48 x49 x50 x53 x54 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex22 : x22 = (s10 * u3))
    (ex23 : x23 = (s11 * u3))
    (ex29 : x29 = (u1 * x22))
    (ex30 : x30 = (u0 * x23))
    (ex31 : x31 = (x29 + x30))
    (ex47 : x47 = (s10 * u5))
    (ex48 : x48 = (s6 + x47))
    (ex49 : x49 = (s11 * u5))
    (ex50 : x50 = (s7 + x49))
    (ex53 : x53 = (u5 * x31))
    (ex54 : x54 = (s9 - x53))
    (ey0 : y0 = (x48 - s6))
    (ey1 : y1 = (x50 - s7))
    (ey2 : y2 = (x54 - s9))
    (ey3 : y3 = (u0 * y1))
    (ey4 : y4 = (u1 * y0))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (u3 * y5))
    (ey7 : y7 = (y2 + y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y7 = y8 := by
  have h18 : x29 = s10*u1*u3 := by linear_combination ex29 + (u1)*ex22
  have h19 : x30 = s11*u0*u3 := by linear_combination ex30 + (u0)*ex23
  have h20 : x31 = s10*u1*u3 + s11*u0*u3 := by linear_combination ex31 + h18 + h19
  have h21 : x53 = s10*u1*u3*u5 + s11*u0*u3*u5 := by linear_combination ex53 + (u5)*h20
  have h22 : x54 = -s10*u1*u3*u5 - s11*u0*u3*u5 + s9 := by linear_combination ex54 - h21
  have h23 : y2 = -s10*u1*u3*u5 - s11*u0*u3*u5 := by linear_combination ey2 + h22
  have h24 : x48 = s10*u5 + s6 := by linear_combination ex48 + ex47
  have h25 : x50 = s11*u5 + s7 := by linear_combination ex50 + ex49
  have h26 : y0 = s10*u5 := by linear_combination ey0 + h24
  have h27 : y1 = s11*u5 := by linear_combination ey1 + h25
  have h28 : y3 = s11*u0*u5 := by linear_combination ey3 + (u0)*h27
  have h29 : y4 = s10*u1*u5 := by linear_combination ey4 + (u1)*h26
  have h30 : y5 = s10*u1*u5 + s11*u0*u5 := by linear_combination ey5 + h28 + h29
  have h31 : y6 = s10*u1*u3*u5 + s11*u0*u3*u5 := by linear_combination ey6 + (u3)*h30
  have h32 : y7 = 0 := by linear_combination ey7 + h23 + h31
  have h33 : y7 = y8 := by linear_combination h32 - ey8
  exact h33

/-- psi derivative residual imaginary part -/
def Fact9 (s u n : Nat → ℝ) : Prop := (((n 9) - (s 9)) + ((u 3) * (((u 0) * ((n 7) - (s 7))) + ((u 1) * ((n 6) - (s 6)))))) = (0:ℝ)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.state wf s u 9 rfl), ← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.state wf s u 6 rfl)]
  exact core9 (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 17) (g.valR s u 22) (g.valR s u 23) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 53) (g.valR s u 54) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 4 22 (.bin .mul 10 15) rfl rfl) (Graph.row wf s u 5 23 (.bin .mul 11 15) rfl rfl) (Graph.row wf s u 11 29 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 12 30 (.bin .mul 12 23) rfl rfl) (Graph.row wf s u 13 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 29 47 (.bin .mul 10 17) rfl rfl) (Graph.row wf s u 30 48 (.bin .add 6 47) rfl rfl) (Graph.row wf s u 31 49 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 32 50 (.bin .add 7 49) rfl rfl) (Graph.row wf s u 35 53 (.bin .mul 17 31) rfl rfl) (Graph.row wf s u 36 54 (.bin .sub 9 53) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core10 (s10 s11 u0 u1 u2 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex55 : x55 = (u0 * u2))
    (ex56 : x56 = (u1 * u2))
    (ex57 : x57 = (x55 * x55))
    (ex58 : x58 = (x56 * x56))
    (ex59 : x59 = (x57 - x58))
    (ex60 : x60 = (x55 * x56))
    (ex61 : x61 = (x60 + x60))
    (ex62 : x62 = (s10 * x59))
    (ex63 : x63 = (s11 * x61))
    (ex64 : x64 = (x62 - x63))
    (ex65 : x65 = (s10 * x61))
    (ex66 : x66 = (s11 * x59))
    (ex67 : x67 = (x65 + x66))
    (ey0 : y0 = (x64 * x64))
    (ey1 : y1 = (x67 * x67))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (s10 * s10))
    (ey4 : y4 = (s11 * s11))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (u2 * u2))
    (ey7 : y7 = (u0 * u0))
    (ey8 : y8 = (u1 * u1))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (y6 * y9))
    (ey11 : y11 = (y10 * y10))
    (ey12 : y12 = (y5 * y11))
    : y2 = y12 := by
  have h10 : x57 = u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex57 + (x55)*ex55 + (u0*u2)*ex55
  have h11 : x58 = u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex58 + (x56)*ex56 + (u1*u2)*ex56
  have h12 : x59 = u0^(2:ℕ)*u2^(2:ℕ) - u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex59 + h10 - h11
  have h13 : x60 = u0*u1*u2^(2:ℕ) := by linear_combination ex60 + (x56)*ex55 + (u0*u2)*ex56
  have h14 : x61 = 2*u0*u1*u2^(2:ℕ) := by linear_combination ex61 + h13 + h13
  have h15 : x62 = s10*u0^(2:ℕ)*u2^(2:ℕ) - s10*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex62 + (s10)*h12
  have h16 : x63 = 2*s11*u0*u1*u2^(2:ℕ) := by linear_combination ex63 + (s11)*h14
  have h17 : x64 = s10*u0^(2:ℕ)*u2^(2:ℕ) - s10*u1^(2:ℕ)*u2^(2:ℕ) - 2*s11*u0*u1*u2^(2:ℕ) := by linear_combination ex64 + h15 - h16
  have h18 : x65 = 2*s10*u0*u1*u2^(2:ℕ) := by linear_combination ex65 + (s10)*h14
  have h19 : x66 = s11*u0^(2:ℕ)*u2^(2:ℕ) - s11*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex66 + (s11)*h12
  have h20 : x67 = 2*s10*u0*u1*u2^(2:ℕ) + s11*u0^(2:ℕ)*u2^(2:ℕ) - s11*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex67 + h18 + h19
  have h21 : y0 = 4*s10*s11*u0*u1^(3:ℕ)*u2^(4:ℕ) - 4*s10*s11*u0^(3:ℕ)*u1*u2^(4:ℕ) - 2*s10^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) + 4*s11^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) := by linear_combination ey0 + (x64)*h17 + (s10*u0^(2:ℕ)*u2^(2:ℕ) - s10*u1^(2:ℕ)*u2^(2:ℕ) - 2*s11*u0*u1*u2^(2:ℕ))*h17
  have h22 : y1 = -4*s10*s11*u0*u1^(3:ℕ)*u2^(4:ℕ) + 4*s10*s11*u0^(3:ℕ)*u1*u2^(4:ℕ) + 4*s10^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) - 2*s11^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) := by linear_combination ey1 + (x67)*h20 + (2*s10*u0*u1*u2^(2:ℕ) + s11*u0^(2:ℕ)*u2^(2:ℕ) - s11*u1^(2:ℕ)*u2^(2:ℕ))*h20
  have h23 : y5 = s10^(2:ℕ) + s11^(2:ℕ) := by linear_combination ey5 + ey3 + ey4
  have h24 : y9 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey9 + ey7 + ey8
  have h25 : y10 = u0^(2:ℕ)*u2^(2:ℕ) + u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey10 + (y9)*ey6 + (u2^(2:ℕ))*h24
  have h26 : y11 = 2*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + u0^(4:ℕ)*u2^(4:ℕ) + u1^(4:ℕ)*u2^(4:ℕ) := by linear_combination ey11 + (y10)*h25 + (u0^(2:ℕ)*u2^(2:ℕ) + u1^(2:ℕ)*u2^(2:ℕ))*h25
  have h27 : y2 = 2*s10^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) + 2*s11^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) := by linear_combination ey2 + h21 + h22
  have h28 : y12 = 2*s10^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) + 2*s11^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) := by linear_combination ey12 + (y11)*h23 + (s10^(2:ℕ) + s11^(2:ℕ))*h26
  have h29 : y2 = y12 := by linear_combination h27 - h28
  exact h29

/-- squared power magnitude -/
def Fact10 (s u n : Nat → ℝ) : Prop := (((n 10) * (n 10)) + ((n 11) * (n 11))) = ((((s 10) * (s 10)) + ((s 11) * (s 11))) * ((((u 2) * (u 2)) * (((u 0) * (u 0)) + ((u 1) * (u 1)))) * (((u 2) * (u 2)) * (((u 0) * (u 0)) + ((u 1) * (u 1))))))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.input wf s u 2 14 rfl rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.input wf s u 1 13 rfl rfl)]
  exact core10 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 37 55 (.bin .mul 12 14) rfl rfl) (Graph.row wf s u 38 56 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 39 57 (.bin .mul 55 55) rfl rfl) (Graph.row wf s u 40 58 (.bin .mul 56 56) rfl rfl) (Graph.row wf s u 41 59 (.bin .sub 57 58) rfl rfl) (Graph.row wf s u 42 60 (.bin .mul 55 56) rfl rfl) (Graph.row wf s u 43 61 (.bin .add 60 60) rfl rfl) (Graph.row wf s u 44 62 (.bin .mul 10 59) rfl rfl) (Graph.row wf s u 45 63 (.bin .mul 11 61) rfl rfl) (Graph.row wf s u 46 64 (.bin .sub 62 63) rfl rfl) (Graph.row wf s u 47 65 (.bin .mul 10 61) rfl rfl) (Graph.row wf s u 48 66 (.bin .mul 11 59) rfl rfl) (Graph.row wf s u 49 67 (.bin .add 65 66) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core11 (s10 s11 u0 u1 u2 x34 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x70 x71 x72 x73 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex34 : x34 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55 : x55 = (u0 * u2))
    (ex56 : x56 = (u1 * u2))
    (ex57 : x57 = (x55 * x55))
    (ex58 : x58 = (x56 * x56))
    (ex59 : x59 = (x57 - x58))
    (ex60 : x60 = (x55 * x56))
    (ex61 : x61 = (x60 + x60))
    (ex62 : x62 = (s10 * x59))
    (ex63 : x63 = (s11 * x61))
    (ex64 : x64 = (x62 - x63))
    (ex65 : x65 = (s10 * x61))
    (ex66 : x66 = (s11 * x59))
    (ex67 : x67 = (x65 + x66))
    (ex70 : x70 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex71 : x71 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex72 : x72 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex73 : x73 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g24 : x71 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g25 : u0 ≤ x72 + ((0:ℕ):ℝ)/2^0)
    (g26 : x70 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g27 : u1 ≤ x34 + ((0:ℕ):ℝ)/2^0)
    (g28 : x73 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g29 : u2 ≤ x71 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x64 * x64))
    (ey1 : y1 = (x67 * x67))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = ((256:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = (s10 * s10))
    (ey6 : y6 = (s11 * s11))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = ((169:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9 : y9 = (y7 * y8))
    : y4 ≤ y9 := by
  have bd0 : (1/2:ℝ) ≤ u0 := by linear_combination g24 - ex71
  have bd1 : u0 ≤ (3/2:ℝ) := by linear_combination g25 + ex72
  have bd2 : -(3/2:ℝ) ≤ (1/2:ℝ) := by norm_num
  have bd3 : (3/2:ℝ) ≤ (3/2:ℝ) := by norm_num
  have bd4 : |u0| ≤ (3/2:ℝ) := abs_le.mpr ⟨bd2.trans bd0, bd1.trans bd3⟩
  have bd5 : (3/2:ℝ) * (3/2:ℝ) = (9/4:ℝ) := by norm_num
  have bd6 : |(u0 * u0)| ≤ (9/4:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd4 bd4 (abs_nonneg _) ((abs_nonneg _).trans bd4)).trans_eq bd5
  have bd7 : (-1:ℝ) ≤ u1 := by linear_combination g26 - ex70
  have bd8 : u1 ≤ (1:ℝ) := by linear_combination g27 + ex34
  have bd9 : -(1:ℝ) ≤ (-1:ℝ) := by norm_num
  have bd10 : (1:ℝ) ≤ (1:ℝ) := by norm_num
  have bd11 : |u1| ≤ (1:ℝ) := abs_le.mpr ⟨bd9.trans bd7, bd8.trans bd10⟩
  have bd12 : (9/4:ℝ) * (1:ℝ) = (9/4:ℝ) := by norm_num
  have bd13 : |((u0 * u0) * u1)| ≤ (9/4:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd6 bd11 (abs_nonneg _) ((abs_nonneg _).trans bd6)).trans_eq bd12
  have bd14 : |(((u0 * u0) * u1) * u1)| ≤ (9/4:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd13 bd11 (abs_nonneg _) ((abs_nonneg _).trans bd13)).trans_eq bd12
  have bd15 : (1/16:ℝ) ≤ u2 := by linear_combination g28 - ex73
  have bd16 : u2 ≤ (1/2:ℝ) := by linear_combination g29 + ex71
  have bd17 : -(1/2:ℝ) ≤ (1/16:ℝ) := by norm_num
  have bd18 : (1/2:ℝ) ≤ (1/2:ℝ) := by norm_num
  have bd19 : |u2| ≤ (1/2:ℝ) := abs_le.mpr ⟨bd17.trans bd15, bd16.trans bd18⟩
  have bd20 : (9/4:ℝ) * (1/2:ℝ) = (9/8:ℝ) := by norm_num
  have bd21 : |((((u0 * u0) * u1) * u1) * u2)| ≤ (9/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd14 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd14)).trans_eq bd20
  have bd22 : (9/8:ℝ) * (1/2:ℝ) = (9/16:ℝ) := by norm_num
  have bd23 : |(((((u0 * u0) * u1) * u1) * u2) * u2)| ≤ (9/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd21 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd21)).trans_eq bd22
  have bd24 : (9/16:ℝ) * (1/2:ℝ) = (9/32:ℝ) := by norm_num
  have bd25 : |((((((u0 * u0) * u1) * u1) * u2) * u2) * u2)| ≤ (9/32:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd23 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd23)).trans_eq bd24
  have bd26 : (9/32:ℝ) * (1/2:ℝ) = (9/64:ℝ) := by norm_num
  have bd27 : |(((((((u0 * u0) * u1) * u1) * u2) * u2) * u2) * u2)| ≤ (9/64:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd25 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd25)).trans_eq bd26
  have bd28 : (9/4:ℝ) * (3/2:ℝ) = (27/8:ℝ) := by norm_num
  have bd29 : |((u0 * u0) * u0)| ≤ (27/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd6 bd4 (abs_nonneg _) ((abs_nonneg _).trans bd6)).trans_eq bd28
  have bd30 : (27/8:ℝ) * (3/2:ℝ) = (81/16:ℝ) := by norm_num
  have bd31 : |(((u0 * u0) * u0) * u0)| ≤ (81/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd29 bd4 (abs_nonneg _) ((abs_nonneg _).trans bd29)).trans_eq bd30
  have bd32 : (81/16:ℝ) * (1/2:ℝ) = (81/32:ℝ) := by norm_num
  have bd33 : |((((u0 * u0) * u0) * u0) * u2)| ≤ (81/32:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd31 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd31)).trans_eq bd32
  have bd34 : (81/32:ℝ) * (1/2:ℝ) = (81/64:ℝ) := by norm_num
  have bd35 : |(((((u0 * u0) * u0) * u0) * u2) * u2)| ≤ (81/64:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd33 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd33)).trans_eq bd34
  have bd36 : (81/64:ℝ) * (1/2:ℝ) = (81/128:ℝ) := by norm_num
  have bd37 : |((((((u0 * u0) * u0) * u0) * u2) * u2) * u2)| ≤ (81/128:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd35 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd35)).trans_eq bd36
  have bd38 : (81/128:ℝ) * (1/2:ℝ) = (81/256:ℝ) := by norm_num
  have bd39 : |(((((((u0 * u0) * u0) * u0) * u2) * u2) * u2) * u2)| ≤ (81/256:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd37 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd37)).trans_eq bd38
  have bd40 : (1:ℝ) * (1:ℝ) = (1:ℝ) := by norm_num
  have bd41 : |(u1 * u1)| ≤ (1:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd11 bd11 (abs_nonneg _) ((abs_nonneg _).trans bd11)).trans_eq bd40
  have bd42 : |((u1 * u1) * u1)| ≤ (1:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd41 bd11 (abs_nonneg _) ((abs_nonneg _).trans bd41)).trans_eq bd40
  have bd43 : |(((u1 * u1) * u1) * u1)| ≤ (1:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd42 bd11 (abs_nonneg _) ((abs_nonneg _).trans bd42)).trans_eq bd40
  have bd44 : (1:ℝ) * (1/2:ℝ) = (1/2:ℝ) := by norm_num
  have bd45 : |((((u1 * u1) * u1) * u1) * u2)| ≤ (1/2:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd43 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd43)).trans_eq bd44
  have bd46 : (1/2:ℝ) * (1/2:ℝ) = (1/4:ℝ) := by norm_num
  have bd47 : |(((((u1 * u1) * u1) * u1) * u2) * u2)| ≤ (1/4:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd45 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd45)).trans_eq bd46
  have bd48 : (1/4:ℝ) * (1/2:ℝ) = (1/8:ℝ) := by norm_num
  have bd49 : |((((((u1 * u1) * u1) * u1) * u2) * u2) * u2)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd47 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd47)).trans_eq bd48
  have bd50 : (1/8:ℝ) * (1/2:ℝ) = (1/16:ℝ) := by norm_num
  have bd51 : |(((((((u1 * u1) * u1) * u1) * u2) * u2) * u2) * u2)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd49 bd19 (abs_nonneg _) ((abs_nonneg _).trans bd49)).trans_eq bd50
  have bd52 : 512/169*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + 256/169*u0^(4:ℕ)*u2^(4:ℕ) + 256/169*u1^(4:ℕ)*u2^(4:ℕ) ≤ (1:ℝ) := by linear_combination (512/169:ℝ) * ((le_abs_self _).trans bd27) + (256/169:ℝ) * ((le_abs_self _).trans bd39) + (256/169:ℝ) * ((le_abs_self _).trans bd51)
  have bd53 : (1:ℝ) ≤ 1 := by norm_num
  have h10 : x57 = u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex57 + (x55)*ex55 + (u0*u2)*ex55
  have h11 : x58 = u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex58 + (x56)*ex56 + (u1*u2)*ex56
  have h12 : x59 = u0^(2:ℕ)*u2^(2:ℕ) - u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex59 + h10 - h11
  have h13 : x62 = s10*u0^(2:ℕ)*u2^(2:ℕ) - s10*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex62 + (s10)*h12
  have h14 : x60 = u0*u1*u2^(2:ℕ) := by linear_combination ex60 + (x56)*ex55 + (u0*u2)*ex56
  have h15 : x61 = 2*u0*u1*u2^(2:ℕ) := by linear_combination ex61 + h14 + h14
  have h16 : x63 = 2*s11*u0*u1*u2^(2:ℕ) := by linear_combination ex63 + (s11)*h15
  have h17 : x64 = s10*u0^(2:ℕ)*u2^(2:ℕ) - s10*u1^(2:ℕ)*u2^(2:ℕ) - 2*s11*u0*u1*u2^(2:ℕ) := by linear_combination ex64 + h13 - h16
  have h18 : y0 = 4*s10*s11*u0*u1^(3:ℕ)*u2^(4:ℕ) - 4*s10*s11*u0^(3:ℕ)*u1*u2^(4:ℕ) - 2*s10^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) + 4*s11^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) := by linear_combination ey0 + (x64)*h17 + (s10*u0^(2:ℕ)*u2^(2:ℕ) - s10*u1^(2:ℕ)*u2^(2:ℕ) - 2*s11*u0*u1*u2^(2:ℕ))*h17
  have h19 : x65 = 2*s10*u0*u1*u2^(2:ℕ) := by linear_combination ex65 + (s10)*h15
  have h20 : x66 = s11*u0^(2:ℕ)*u2^(2:ℕ) - s11*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex66 + (s11)*h12
  have h21 : x67 = 2*s10*u0*u1*u2^(2:ℕ) + s11*u0^(2:ℕ)*u2^(2:ℕ) - s11*u1^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex67 + h19 + h20
  have h22 : y1 = -4*s10*s11*u0*u1^(3:ℕ)*u2^(4:ℕ) + 4*s10*s11*u0^(3:ℕ)*u1*u2^(4:ℕ) + 4*s10^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) - 2*s11^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) := by linear_combination ey1 + (x67)*h21 + (2*s10*u0*u1*u2^(2:ℕ) + s11*u0^(2:ℕ)*u2^(2:ℕ) - s11*u1^(2:ℕ)*u2^(2:ℕ))*h21
  have h23 : y2 = 2*s10^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) + 2*s11^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) := by linear_combination ey2 + h18 + h22
  have h24 : y4 = 512*s10^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + 256*s10^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + 256*s10^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) + 512*s11^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + 256*s11^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + 256*s11^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) := by linear_combination ey4 + (y3)*h23 + (2*s10^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s10^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ) + 2*s11^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u0^(4:ℕ)*u2^(4:ℕ) + s11^(2:ℕ)*u1^(4:ℕ)*u2^(4:ℕ))*ey3
  have h25 : y7 = s10^(2:ℕ) + s11^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
  have h26 : y9 = 169*s10^(2:ℕ) + 169*s11^(2:ℕ) := by linear_combination ey9 + (y8)*h25 + (s10^(2:ℕ) + s11^(2:ℕ))*ey8
  have h27 : (0:ℝ) ≤ 169*s10^(2:ℕ) + 169*s11^(2:ℕ) := by linear_combination 169*(sq_nonneg (s10^(1:ℕ))) + 169*(sq_nonneg (s11^(1:ℕ)))
  have h28 : 0 ≤ y9 := by rw [h26]; exact h27
  have h29 : y4 = y9 * (512/169*u0^(2:ℕ)*u1^(2:ℕ)*u2^(4:ℕ) + 256/169*u0^(4:ℕ)*u2^(4:ℕ) + 256/169*u1^(4:ℕ)*u2^(4:ℕ)) := by rw [h24, h26]; ring
  exact h29.trans_le (mul_le_of_le_one_right h28 (bd52.trans bd53))

/-- power contraction -/
def Fact11 (s u n : Nat → ℝ) : Prop := ((((n 10) * (n 10)) + ((n 11) * (n 11))) * (256:ℝ)) ≤ ((((s 10) * (s 10)) + ((s 11) * (s 11))) * (169:ℝ))

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 11 rfl)]
  exact core11 (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 34) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) _ _ _ (256:ℝ) _ _ _ _ (169:ℝ) _ (Graph.row wf s u 16 34 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 37 55 (.bin .mul 12 14) rfl rfl) (Graph.row wf s u 38 56 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 39 57 (.bin .mul 55 55) rfl rfl) (Graph.row wf s u 40 58 (.bin .mul 56 56) rfl rfl) (Graph.row wf s u 41 59 (.bin .sub 57 58) rfl rfl) (Graph.row wf s u 42 60 (.bin .mul 55 56) rfl rfl) (Graph.row wf s u 43 61 (.bin .add 60 60) rfl rfl) (Graph.row wf s u 44 62 (.bin .mul 10 59) rfl rfl) (Graph.row wf s u 45 63 (.bin .mul 11 61) rfl rfl) (Graph.row wf s u 46 64 (.bin .sub 62 63) rfl rfl) (Graph.row wf s u 47 65 (.bin .mul 10 61) rfl rfl) (Graph.row wf s u 48 66 (.bin .mul 11 59) rfl rfl) (Graph.row wf s u 49 67 (.bin .add 65 66) rfl rfl) (Graph.row wf s u 52 70 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (Graph.row wf s u 53 71 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 54 72 (.lit 0x3ff8000000000000 (3) 2) rfl rfl) (Graph.row wf s u 55 73 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 24 ⟨.ge, 12, 71⟩ rfl) (h.get 25 ⟨.le, 12, 72⟩ rfl) (h.get 26 ⟨.ge, 13, 70⟩ rfl) (h.get 27 ⟨.le, 13, 34⟩ rfl) (h.get 28 ⟨.ge, 14, 73⟩ rfl) (h.get 29 ⟨.le, 14, 71⟩ rfl) rfl rfl rfl (by norm_num) rfl rfl rfl rfl (by norm_num) rfl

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
    Fact11 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 18 117, .test 36, .test 37])
def gStep : StepCert := ⟨640, gPlan, [(0, 655361, 66), (1, 655361, 66), (2, 1014785, 61), (3, 1014785, 61), (4, 702065, 53), (5, 702065, 53), (6, 655361, 66), (7, 655361, 66), (8, 1014785, 61), (9, 1014785, 61), (10, 565249, 69), (11, 565249, 69)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 561341, 562), (37, 561341, 562)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (561341, 562), (561341, 562)], [(655361, 66), (655361, 66), (1014785, 61), (1014785, 61), (702065, 53), (702065, 53), (655361, 66), (655361, 66), (1014785, 61), (1014785, 61), (565249, 69), (565249, 69)], [], 1, [(655361, 66), (655361, 66), (1014785, 61), (1014785, 61), (702065, 53), (702065, 53), (655361, 66), (655361, 66), (1014785, 61), (1014785, 61), (565249, 69), (565249, 69)], []⟩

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
def stepSource : Source := ⟨12, 6, 0, [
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
    .bin .mul 12 14,
    .bin .mul 13 14,
    .bin .mul 10 15,
    .bin .mul 11 15,
    .bin .mul 12 20,
    .bin .mul 13 21,
    .bin .sub 22 23,
    .bin .mul 13 20,
    .bin .mul 12 21,
    .bin .add 25 26,
    .bin .mul 10 16,
    .bin .mul 11 16,
    .bin .add 0 28,
    .bin .add 1 29,
    .bin .mul 16 24,
    .bin .mul 16 27,
    .bin .sub 2 32,
    .bin .sub 3 33,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 15 36,
    .bin .mul 16 37,
    .bin .mul 24 38,
    .bin .mul 27 38,
    .bin .mul 12 39,
    .bin .mul 13 40,
    .bin .sub 41 42,
    .bin .mul 13 39,
    .bin .mul 12 40,
    .bin .add 44 45,
    .bin .add 4 43,
    .bin .add 5 46,
    .bin .mul 10 17,
    .bin .mul 11 17,
    .bin .add 6 49,
    .bin .add 7 50,
    .bin .mul 17 24,
    .bin .mul 17 27,
    .bin .sub 8 53,
    .bin .sub 9 54,
    .bin .mul 18 18,
    .bin .mul 19 19,
    .bin .sub 57 58,
    .bin .mul 18 19,
    .bin .add 60 60,
    .bin .mul 10 59,
    .bin .mul 11 61,
    .bin .sub 62 63,
    .bin .mul 10 61,
    .bin .mul 11 59,
    .bin .add 65 66,
    .bin .sub 15 36,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 15 69,
    .bin .mul 68 70,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 15 72,
    .bin .mul 71 73,
    .lit 0x401c000000000000 (7) 1,
    .bin .sub 15 75,
    .bin .mul 74 76,
    .lit 0x4022000000000000 (9) 1,
    .bin .sub 15 78,
    .bin .mul 77 79,
    .lit 0x4026000000000000 (11) 1,
    .bin .sub 15 81,
    .bin .mul 80 82,
    .lit 0x402a000000000000 (13) 1,
    .bin .sub 15 84,
    .bin .mul 83 85,
    .lit 0x402e000000000000 (15) 1,
    .bin .sub 15 87,
    .bin .mul 86 88,
    .lit 0x4031000000000000 (17) 1,
    .bin .sub 15 90,
    .bin .mul 89 91,
    .lit 0x4033000000000000 (19) 1,
    .bin .sub 15 93,
    .bin .mul 92 94,
    .lit 0x4035000000000000 (21) 1,
    .bin .sub 15 96,
    .bin .mul 95 97,
    .lit 0x4037000000000000 (23) 1,
    .bin .sub 15 99,
    .bin .mul 98 100,
    .lit 0x4039000000000000 (25) 1,
    .bin .sub 15 102,
    .bin .mul 101 103,
    .lit 0x403b000000000000 (27) 1,
    .bin .sub 15 105,
    .bin .mul 104 106,
    .lit 0x403d000000000000 (29) 1,
    .bin .sub 15 108,
    .bin .mul 107 109,
    .lit 0x403f000000000000 (31) 1,
    .bin .sub 15 111,
    .bin .mul 110 112,
    .lit 0x4040800000000000 (33) 1,
    .bin .sub 15 114,
    .bin .mul 113 115,
    .lit 0x4041800000000000 (35) 1,
    .bin .sub 15 117,
    .bin .mul 116 118,
    .lit 0x4042800000000000 (37) 1,
    .bin .sub 15 120,
    .bin .mul 119 121,
    .lit 0x4043800000000000 (39) 1,
    .bin .sub 15 123,
    .bin .mul 122 124,
    .lit 0xc050000000000000 (-64) 1,
    .lit 0x4050000000000000 (64) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3ff8000000000000 (3) 2,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x0000000000000000 (0) 1],
  [30, 31, 34, 35, 47, 48, 51, 52, 55, 56, 64, 67], [⟨.ge, 0, 126⟩, ⟨.le, 0, 127⟩, ⟨.ge, 1, 126⟩, ⟨.le, 1, 127⟩, ⟨.ge, 2, 126⟩, ⟨.le, 2, 127⟩, ⟨.ge, 3, 126⟩, ⟨.le, 3, 127⟩, ⟨.ge, 4, 126⟩, ⟨.le, 4, 127⟩, ⟨.ge, 5, 126⟩, ⟨.le, 5, 127⟩, ⟨.ge, 6, 126⟩, ⟨.le, 6, 127⟩, ⟨.ge, 7, 126⟩, ⟨.le, 7, 127⟩, ⟨.ge, 8, 126⟩, ⟨.le, 8, 127⟩, ⟨.ge, 9, 126⟩, ⟨.le, 9, 127⟩, ⟨.ge, 10, 128⟩, ⟨.le, 10, 36⟩, ⟨.ge, 11, 128⟩, ⟨.le, 11, 36⟩, ⟨.ge, 12, 129⟩, ⟨.le, 12, 130⟩, ⟨.ge, 13, 128⟩, ⟨.le, 13, 36⟩, ⟨.ge, 14, 131⟩, ⟨.le, 14, 129⟩, ⟨.ge, 15, 36⟩, ⟨.le, 15, 123⟩, ⟨.ge, 16, 132⟩, ⟨.le, 16, 133⟩, ⟨.ge, 17, 132⟩, ⟨.le, 17, 133⟩, ⟨.ge, 125, 134⟩, ⟨.le, 125, 134⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 55, 56, 22, 23, 24, 25, 26, 29, 30, 31, 18, 20, 19, 21, 27, 32, 28, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 42, 46, 47, 49, 48, 50, 51, 53, 52, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 74, 132, 133, 68, 69, 70, 71, 72, 73, 75, 76, 134]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
