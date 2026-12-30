import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨16, 12, [
    .bin .mul 18 19,
    .bin .add 17 28,
    .una .neg 16,
    .una .rcp 29,
    .bin .mul 30 31,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 32 33,
    .bin .mul 22 34,
    .bin .mul 17 35,
    .bin .add 0 36,
    .bin .mul 23 34,
    .bin .mul 17 38,
    .bin .add 1 39,
    .bin .mul 24 34,
    .bin .mul 17 41,
    .bin .add 2 42,
    .una .neg 35,
    .una .rcp 20,
    .bin .mul 44 45,
    .una .rcp 21,
    .bin .mul 46 47,
    .bin .add 3 48,
    .una .neg 38,
    .bin .mul 45 50,
    .bin .mul 47 51,
    .bin .add 4 52,
    .una .neg 41,
    .bin .mul 45 54,
    .bin .mul 47 55,
    .bin .add 5 56,
    .bin .mul 26 56,
    .bin .mul 27 52,
    .bin .sub 58 59,
    .bin .add 6 60,
    .bin .mul 27 48,
    .bin .mul 25 56,
    .bin .sub 62 63,
    .bin .add 7 64,
    .bin .mul 25 52,
    .bin .mul 26 48,
    .bin .sub 66 67,
    .bin .add 8 68,
    .una .neg 46,
    .una .neg 51,
    .una .neg 55,
    .lit 0xc024000000000000 (-10) 1,
    .lit 0x4024000000000000 (10) 1,
    .lit 0xc08f400000000000 (-1000) 1,
    .lit 0x408f400000000000 (1000) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 19 78,
    .bin .sub 19 84,
    .bin .mul 85 86,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 19 88,
    .bin .mul 87 89,
    .bin .sub 19 80,
    .bin .mul 90 91,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 19 93,
    .bin .mul 92 94,
    .lit 0x4018000000000000 (6) 1,
    .bin .sub 19 96,
    .bin .mul 95 97,
    .lit 0x401c000000000000 (7) 1,
    .bin .sub 19 99,
    .bin .mul 98 100,
    .lit 0x4020000000000000 (8) 1,
    .bin .sub 19 102,
    .bin .mul 101 103,
    .lit 0x4022000000000000 (9) 1,
    .bin .sub 19 105,
    .bin .mul 104 106,
    .bin .sub 19 74,
    .bin .mul 107 108,
    .lit 0x4026000000000000 (11) 1,
    .bin .sub 19 110,
    .bin .mul 109 111,
    .lit 0x4028000000000000 (12) 1,
    .bin .sub 19 113,
    .bin .mul 112 114,
    .lit 0x402a000000000000 (13) 1,
    .bin .sub 19 116,
    .bin .mul 115 117,
    .lit 0x402c000000000000 (14) 1,
    .bin .sub 19 119,
    .bin .mul 118 120,
    .lit 0x402e000000000000 (15) 1,
    .bin .sub 19 122,
    .bin .mul 121 123,
    .bin .sub 19 81,
    .bin .mul 124 125,
    .bin .mul 22 22,
    .bin .mul 23 23,
    .bin .add 127 128,
    .bin .mul 24 24,
    .bin .add 129 130,
    .lit 0x3fefffffffffffe0 (281474976710655) 281474976710656,
    .lit 0x3ff0000000000010 (281474976710657) 281474976710656],
  [37, 40, 43, 49, 53, 57, 61, 65, 69, 70, 71, 72, 46, 51, 55, 34], [⟨.ge, 0, 73⟩, ⟨.le, 0, 74⟩, ⟨.ge, 1, 73⟩, ⟨.le, 1, 74⟩, ⟨.ge, 2, 73⟩, ⟨.le, 2, 74⟩, ⟨.ge, 3, 75⟩, ⟨.le, 3, 76⟩, ⟨.ge, 4, 75⟩, ⟨.le, 4, 76⟩, ⟨.ge, 5, 75⟩, ⟨.le, 5, 76⟩, ⟨.ge, 6, 75⟩, ⟨.le, 6, 76⟩, ⟨.ge, 7, 75⟩, ⟨.le, 7, 76⟩, ⟨.ge, 8, 75⟩, ⟨.le, 8, 76⟩, ⟨.ge, 16, 77⟩, ⟨.le, 16, 78⟩, ⟨.ge, 17, 79⟩, ⟨.le, 17, 80⟩, ⟨.ge, 18, 33⟩, ⟨.le, 18, 80⟩, ⟨.ge, 19, 78⟩, ⟨.le, 19, 81⟩, ⟨.ge, 20, 82⟩, ⟨.le, 20, 78⟩, ⟨.ge, 21, 82⟩, ⟨.le, 21, 78⟩, ⟨.ge, 22, 77⟩, ⟨.le, 22, 78⟩, ⟨.ge, 23, 77⟩, ⟨.le, 23, 78⟩, ⟨.ge, 24, 77⟩, ⟨.le, 24, 78⟩, ⟨.ge, 25, 83⟩, ⟨.le, 25, 84⟩, ⟨.ge, 26, 83⟩, ⟨.le, 26, 84⟩, ⟨.ge, 27, 83⟩, ⟨.le, 27, 84⟩, ⟨.ge, 126, 33⟩, ⟨.le, 126, 33⟩, ⟨.ge, 131, 132⟩, ⟨.le, 131, 133⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 211, 458, 68, [
  ⟨none, false, [
    .param32 9 0,
    .param32 8 1,
    .param64 1 2,
    .param64 2 3,
    .special 10 .ctaid,
    .special 11 .ntid,
    .special 12 .tid,
    .mad32 1 10 11 12,
    .setpR .ge 1 1 9], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 5 1,
    .madw 7 1 128 5,
    .ldF 447 7 0,
    .ldF 446 7 8,
    .ldF 445 7 16,
    .ldF 444 7 24,
    .ldF 443 7 32,
    .ldF 442 7 40,
    .ldF 448 7 48,
    .ldF 449 7 56,
    .ldF 450 7 64,
    .ldF 451 7 72,
    .ldF 452 7 80,
    .ldF 453 7 88,
    .ldF 454 7 96,
    .ldF 455 7 104,
    .ldF 456 7 112,
    .ldF 457 7 120,
    .cvta 25 2,
    .madw 27 1 96 25,
    .ldF 83 27 0,
    .ldF 84 27 8,
    .ldF 85 27 16,
    .ldF 86 27 24,
    .ldF 87 27 32,
    .ldF 88 27 40,
    .ldF 89 27 48,
    .ldF 90 27 56,
    .ldF 91 27 64,
    .ldF 92 27 72,
    .ldF 93 27 80,
    .ldF 94 27 88,
    .bin .mul 95 85 86,
    .bin .add 98 84 95,
    .una .neg 101 83,
    .una .rcp 103 98,
    .bin .mul 105 101 103,
    .immF 349 0,
    .bin .max 108 105 349,
    .bin .mul 111 89 108,
    .bin .mul 114 84 111,
    .bin .mul 117 90 108,
    .bin .mul 120 84 117,
    .bin .mul 123 91 108,
    .bin .mul 126 84 123,
    .una .neg 129 111,
    .una .rcp 131 87,
    .bin .mul 133 129 131,
    .una .rcp 136 88,
    .bin .mul 138 133 136,
    .una .neg 141 117,
    .bin .mul 143 131 141,
    .bin .mul 146 136 143,
    .una .neg 149 123,
    .bin .mul 151 131 149,
    .bin .mul 154 136 151,
    .bin .mul 157 93 154,
    .bin .mul 160 94 146,
    .bin .sub 163 157 160,
    .bin .mul 166 94 138,
    .bin .mul 169 92 154,
    .bin .sub 172 166 169,
    .bin .mul 175 92 146,
    .bin .mul 178 93 138,
    .bin .sub 181 175 178,
    .una .neg 184 133,
    .una .neg 186 143,
    .una .neg 188 151,
    .immF 333 4607182418800017408,
    .bin .sub 190 86 333,
    .immF 345 4611686018427387904,
    .bin .sub 193 86 345,
    .bin .mul 196 190 193,
    .immF 201 4613937818241073152,
    .bin .sub 199 86 201,
    .bin .mul 202 196 199,
    .immF 309 4616189618054758400,
    .bin .sub 205 86 309,
    .bin .mul 208 202 205,
    .immF 213 4617315517961601024,
    .bin .sub 211 86 213,
    .bin .mul 214 208 211,
    .immF 219 4618441417868443648,
    .bin .sub 217 86 219,
    .bin .mul 220 214 217,
    .immF 225 4619567317775286272,
    .bin .sub 223 86 225,
    .bin .mul 226 220 223,
    .immF 231 4620693217682128896,
    .bin .sub 229 86 231,
    .bin .mul 232 226 229,
    .immF 237 4621256167635550208,
    .bin .sub 235 86 237,
    .bin .mul 238 232 235,
    .immF 243 4621819117588971520,
    .bin .sub 241 86 243,
    .bin .mul 244 238 241,
    .immF 249 4622382067542392832,
    .bin .sub 247 86 249,
    .bin .mul 250 244 247,
    .immF 255 4622945017495814144,
    .bin .sub 253 86 255,
    .bin .mul 256 250 253,
    .immF 261 4623507967449235456,
    .bin .sub 259 86 261,
    .bin .mul 262 256 259,
    .immF 267 4624070917402656768,
    .bin .sub 265 86 267,
    .bin .mul 268 262 265,
    .immF 273 4624633867356078080,
    .bin .sub 271 86 273,
    .bin .mul 274 268 271,
    .immF 313 4625196817309499392,
    .bin .sub 277 86 313,
    .bin .mul 280 274 277,
    .bin .mul 283 89 89,
    .bin .mul 286 90 90,
    .bin .add 289 283 286,
    .bin .mul 292 91 91,
    .bin .add 295 289 292,
    .immF 331 13830554455654793216,
    .bit .ge 15 83 331,
    .imm32 210 1,
    .and32 16 210 15,
    .bit .le 19 83 333,
    .and32 20 16 19,
    .immF 303 4598175219545276416,
    .bit .ge 23 84 303,
    .and32 24 20 23,
    .bit .le 27 84 309,
    .and32 28 24 27,
    .bit .ge 31 85 349,
    .and32 32 28 31,
    .bit .le 35 85 309,
    .and32 36 32 35,
    .bit .ge 39 86 333,
    .and32 40 36 39,
    .bit .le 43 86 313,
    .and32 44 40 43,
    .immF 319 4593671619917905920,
    .bit .ge 47 87 319,
    .and32 48 44 47,
    .bit .le 51 87 333,
    .and32 52 48 51,
    .bit .ge 55 88 319,
    .and32 56 52 55,
    .bit .le 59 88 333,
    .and32 60 56 59,
    .bit .ge 63 89 331,
    .and32 64 60 63,
    .bit .le 67 89 333,
    .and32 68 64 67,
    .bit .ge 71 90 331,
    .and32 72 68 71,
    .bit .le 75 90 333,
    .and32 76 72 75,
    .bit .ge 79 91 331,
    .and32 80 76 79,
    .bit .le 83 91 333,
    .and32 84 80 83,
    .immF 343 13835058055282163712,
    .bit .ge 87 92 343,
    .and32 88 84 87,
    .bit .le 91 92 345,
    .and32 92 88 91,
    .bit .ge 95 93 343,
    .and32 96 92 95,
    .bit .le 99 93 345,
    .and32 100 96 99,
    .bit .ge 103 94 343,
    .and32 104 100 103,
    .bit .le 107 94 345,
    .and32 108 104 107,
    .bit .ge 111 280 349,
    .and32 112 108 111,
    .bit .le 115 280 349,
    .and32 116 112 115,
    .immF 351 4607182418800017376,
    .bit .ge 119 295 351,
    .and32 120 116 119,
    .immF 353 4607182418800017424,
    .bit .le 123 295 353,
    .and32 124 120 123,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 210 1,
    .imm32 208 0,
    .movF 433 450,
    .movF 434 449,
    .movF 435 448,
    .movF 436 447,
    .movF 437 446,
    .movF 438 445,
    .movF 439 444,
    .movF 440 443,
    .movF 441 442], .next⟩,
  ⟨some 3, true, [
    .and32 130 210 124,
    .bin .add 447 436 114,
    .bin .add 446 437 120,
    .bin .add 445 438 126,
    .bin .add 444 439 138,
    .bin .add 443 440 146,
    .bin .add 442 441 154,
    .bin .add 448 435 163,
    .bin .add 449 434 172,
    .bin .add 450 433 181,
    .immF 390 13845191154443747328,
    .bit .ge 133 436 390,
    .and32 134 130 133,
    .immF 392 4621819117588971520,
    .bit .le 137 436 392,
    .and32 138 134 137,
    .bit .ge 141 437 390,
    .and32 142 138 141,
    .bit .le 145 437 392,
    .and32 146 142 145,
    .bit .ge 149 438 390,
    .and32 150 146 149,
    .bit .le 153 438 392,
    .and32 154 150 153,
    .immF 414 13875379345695965184,
    .bit .ge 157 439 414,
    .and32 158 154 157,
    .immF 416 4652007308841189376,
    .bit .le 161 439 416,
    .and32 162 158 161,
    .bit .ge 165 440 414,
    .and32 166 162 165,
    .bit .le 169 440 416,
    .and32 170 166 169,
    .bit .ge 173 441 414,
    .and32 174 170 173,
    .bit .le 177 441 416,
    .and32 178 174 177,
    .bit .ge 181 435 414,
    .and32 182 178 181,
    .bit .le 185 435 416,
    .and32 186 182 185,
    .bit .ge 189 434 414,
    .and32 190 186 189,
    .bit .le 193 434 416,
    .and32 194 190 193,
    .bit .ge 197 433 414,
    .and32 198 194 197,
    .bit .le 201 433 416,
    .and32 210 198 201,
    .add32 208 208 1,
    .setpR .lt 3 208 8,
    .movF 433 450,
    .movF 434 449,
    .movF 435 448,
    .movF 436 447,
    .movF 437 446,
    .movF 438 445,
    .movF 439 444,
    .movF 440 443,
    .movF 441 442,
    .movF 451 184,
    .movF 452 186,
    .movF 453 188,
    .movF 454 133,
    .movF 455 143,
    .movF 456 151,
    .movF 457 108], .bra 3 3⟩,
  ⟨some 4, false, [
    .param64 67 5,
    .param64 66 4,
    .cvta 41 66,
    .madw 43 1 128 41,
    .cvta 45 67,
    .madw 47 1 4 45,
    .stF 43 0 447,
    .stF 43 8 446,
    .stF 43 16 445,
    .stF 43 24 444,
    .stF 43 32 443,
    .stF 43 40 442,
    .stF 43 48 448,
    .stF 43 56 449,
    .stF 43 64 450,
    .stF 43 72 451,
    .stF 43 80 452,
    .stF 43 88 453,
    .stF 43 96 454,
    .stF 43 104 455,
    .stF 43 112 456,
    .stF 43 120 457,
    .st32 47 0 210], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 41, 42, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 59, 60, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 0, 34, 35, 36, 38, 39, 41, 42, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 58, 59, 60, 62, 63, 64, 66, 67, 68, 70, 71, 72, 0, 85, 0, 86, 87, 0, 89, 90, 0, 91, 92, 0, 94, 95, 0, 97, 98, 0, 100, 101, 0, 103, 104, 0, 106, 107, 0, 108, 109, 0, 111, 112, 0, 114, 115, 0, 117, 118, 0, 120, 121, 0, 123, 124, 0, 125, 126, 127, 128, 129, 130, 131, 0, 18, 0, 0, 19, 0, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 42, 0, 43, 0, 0, 44, 0, 0, 45, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 37, 40, 43, 49, 53, 57, 61, 65, 69, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 6, 0, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(436, (.val 0)), (114, (.val 36)), (437, (.val 1)), (120, (.val 39)), (438, (.val 2)), (126, (.val 42)), (439, (.val 3)), (138, (.val 48)), (440, (.val 4)), (146, (.val 52)), (441, (.val 5)), (154, (.val 56)), (435, (.val 6)), (163, (.val 60)), (434, (.val 7)), (172, (.val 64)), (433, (.val 8)), (181, (.val 68)), (184, (.val 70)), (186, (.val 71)), (188, (.val 72)), (133, (.val 46)), (143, (.val 51)), (151, (.val 55)), (108, (.val 34))], [(210, (.flg true 0)), (124, (.flg false 70368743915520)), (208, (.ctr 0)), (8, .TT), (1, .env)], []⟩,
  ⟨[(447, (.val 0)), (446, (.val 1)), (445, (.val 2)), (444, (.val 3)), (443, (.val 4)), (442, (.val 5)), (448, (.val 6)), (449, (.val 7)), (450, (.val 8)), (451, (.val 9)), (452, (.val 10)), (453, (.val 11)), (454, (.val 12)), (455, (.val 13)), (456, (.val 14)), (457, (.val 15))], [(1, .env), (210, (.flg true 0))], []⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (714383, 602), (714383, 602), (786433, 71), (786433, 71)]

theorem core0 (u0 u1 u2 u3 x28 x29 x30 x31 x32 x33 x34 x78 x79 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex28 : x28 = (u2 * u3))
    (ex29 : x29 = (u1 + x28))
    (ex30 : x30 = (-u0))
    (ex31 : x31 = x29⁻¹)
    (ex32 : x32 = (x30 * x31))
    (ex33 : x33 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = (max x32 x33))
    (ex78 : x78 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex79 : x79 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g20 : x79 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x33 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x78 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u2 * u3))
    (ey1 : y1 = (u1 + y0))
    (ey2 : y2 = (x34 * y1))
    (ey3 : y3 = (u0 + y2))
    (ey4 : y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (max u0 y4))
    : y3 = y5 := by
  rcases lt_or_ge u0 y4 with c0 | c0
  · have h0 : (0:ℝ) < -u0 := by linear_combination c0 + ey4
    have h3 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex79
    have h5 : (0:ℝ) ≤ u2 := by linear_combination g22 - ex33
    have h7 : (0:ℝ) ≤ -1 + u3 := by linear_combination g24 - ex78
    have h9 : x29 = u1 + u2*u3 := by linear_combination ex29 + ex28
    have h10 : x32 = -u0*x31 := by linear_combination ex32 + (x31)*ex30
    have h11 : (0:ℝ) < u1 := by linear_combination h3
    have h12 : (0:ℝ) < u3 := by linear_combination h7
    have h13 : (0:ℝ) ≤ x28 := by linear_combination (mul_nonneg h5 h12.le) - ex28
    have h15 : (0:ℝ) < x29 := by linear_combination h11 + h13 - ex29
    have h16 : (0:ℝ) < x31 := rcp_pos ex31 h15
    have h17 : (0:ℝ) < u1 + u2*u3 := by linear_combination h15 + h9
    have h18 : (u1 + u2*u3)*x31 = 1 := by linear_combination (rcp_rel ex31 h15.ne') + (-x31)*h9
    have h19 : (0:ℝ) ≤ -u0*x31 := by linear_combination (mul_pos h0 h16)
    have h20 : x33 ≤ x32 := by linear_combination h19 + ex33 - h10
    have h21 : x34 = -u0*x31 := by linear_combination (max_yes ex34 h20) + h10
    have h22 : y1 = u1 + u2*u3 := by linear_combination ey1 + ey0
    have h23 : y2 = -u0*u1*x31 - u0*u2*u3*x31 := by linear_combination ey2 + (y1)*h21 + (-u0*x31)*h22
    have h24 : y3 = u0 - u0*u1*x31 - u0*u2*u3*x31 := by linear_combination ey3 + h23
    have h25 : y5 = 0 := by linear_combination (max_no ey5 c0.le) + ey4
    have h26 : 1 - u1*x31 - u2*u3*x31 = 0 := zero_of_mul (pow_pos h17 1).ne' (by linear_combination ((-u1 - u2*u3)*(u1 + u2*u3)^(0:ℕ)*(((u1 + u2*u3)*x31)^(0:ℕ)))*h18)
    have h27 : u0 - u0*u1*x31 - u0*u2*u3*x31 = 0 := by linear_combination (u0)*h26
    have h28 : y3 = y5 := by linear_combination h24 - h25 + h27
    exact h28
  · have h0 : (0:ℝ) ≤ u0 := by linear_combination c0 - ey4
    have h3 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex79
    have h5 : (0:ℝ) ≤ u2 := by linear_combination g22 - ex33
    have h7 : (0:ℝ) ≤ -1 + u3 := by linear_combination g24 - ex78
    have h10 : x32 = -u0*x31 := by linear_combination ex32 + (x31)*ex30
    have h11 : (0:ℝ) < u1 := by linear_combination h3
    have h12 : (0:ℝ) < u3 := by linear_combination h7
    have h13 : (0:ℝ) ≤ x28 := by linear_combination (mul_nonneg h5 h12.le) - ex28
    have h15 : (0:ℝ) < x29 := by linear_combination h11 + h13 - ex29
    have h16 : (0:ℝ) < x31 := rcp_pos ex31 h15
    have h17 : (0:ℝ) ≤ u0*x31 := by linear_combination (mul_nonneg h0 h16.le)
    have h18 : x32 ≤ x33 := by linear_combination h17 + h10 - ex33
    have h19 : x34 = 0 := by linear_combination (max_no ex34 h18) + ex33
    have h20 : y1 = u1 + u2*u3 := by linear_combination ey1 + ey0
    have h21 : y2 = 0 := by linear_combination ey2 + (y1)*h19 + (0)*h20
    have h22 : y3 = u0 := by linear_combination ey3 + h21
    have h23 : y3 = y5 := by linear_combination h22 - (max_yes ey5 c0)
    exact h23

/-- effective normal residual -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((u 0) + ((n 15) * ((u 1) + ((u 2) * (u 3))))) = (max (u 0) (0:ℝ))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 16 rfl rfl), ← (Graph.input wf s u 1 17 rfl rfl), ← (Graph.input wf s u 2 18 rfl rfl), ← (Graph.input wf s u 3 19 rfl rfl)]
  exact core0 (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 78) (g.valR s u 79) _ _ _ _ (0:ℝ) _ (Graph.row wf s u 0 28 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 1 29 (.bin .add 17 28) rfl rfl) (Graph.row wf s u 2 30 (.una .neg 16) rfl rfl) (Graph.row wf s u 3 31 (.una .rcp 29) rfl rfl) (Graph.row wf s u 4 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 5 33 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 34 (.bin .max 32 33) rfl rfl) (Graph.row wf s u 50 78 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 51 79 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 20 ⟨.ge, 17, 79⟩ rfl) (h.get 22 ⟨.ge, 18, 33⟩ rfl) (h.get 24 ⟨.ge, 19, 78⟩ rfl) rfl rfl rfl rfl (by norm_num) rfl

theorem core1 (u0 u1 u2 u3 x28 x29 x30 x31 x32 x33 x34 x78 x79 y0 y1 y2 y3 y4 : ℝ)
    (ex28 : x28 = (u2 * u3))
    (ex29 : x29 = (u1 + x28))
    (ex30 : x30 = (-u0))
    (ex31 : x31 = x29⁻¹)
    (ex32 : x32 = (x30 * x31))
    (ex33 : x33 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = (max x32 x33))
    (ex78 : x78 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex79 : x79 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g20 : x79 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x33 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x78 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u2 * u3))
    (ey2 : y2 = (u1 + y1))
    (ey3 : y3 = (x34 * y2))
    (ey4 : y4 = (u0 + y3))
    : y0 ≤ y4 := by
  have h2 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex79
  have h4 : (0:ℝ) ≤ u2 := by linear_combination g22 - ex33
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g24 - ex78
  have h8 : x29 = u1 + u2*u3 := by linear_combination ex29 + ex28
  have h9 : x32 = -u0*x31 := by linear_combination ex32 + (x31)*ex30
  have h10 : (0:ℝ) < u1 := by linear_combination h2
  have h11 : (0:ℝ) < u3 := by linear_combination h6
  have h12 : (0:ℝ) ≤ x28 := by linear_combination (mul_nonneg h4 h11.le) - ex28
  have h14 : (0:ℝ) < x29 := by linear_combination h10 + h12 - ex29
  have h15 : (0:ℝ) < u1 + u2*u3 := by linear_combination h14 + h8
  have h16 : (u1 + u2*u3)*x31 = 1 := by linear_combination (rcp_rel ex31 h14.ne') + (-x31)*h8
  have h17 : (0:ℝ) ≤ u0*x31 + x34 := by linear_combination ((le_max_left _ _).trans_eq ex34.symm) - h9
  have h19 : y2 = u1 + u2*u3 := by linear_combination ey2 + ey1
  have h20 : y3 = u1*x34 + u2*u3*x34 := by linear_combination ey3 + (x34)*h19
  have h21 : y4 = u0 + u1*x34 + u2*u3*x34 := by linear_combination ey4 + h20
  have h22 : (0:ℝ) ≤ u0 + u1*x34 + u2*u3*x34 := by linear_combination (mul_nonneg (pow_pos h15 1).le h17) + ((u0)*(u1 + u2*u3)^(0:ℕ)*(((u1 + u2*u3)*x31)^(0:ℕ)))*h16
  have h26 : y0 ≤ y4 := by linear_combination h22 + ey0 - h21
  exact h26

/-- nonnegative effective gap -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ ((u 0) + ((n 15) * ((u 1) + ((u 2) * (u 3)))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 16 rfl rfl), ← (Graph.input wf s u 1 17 rfl rfl), ← (Graph.input wf s u 2 18 rfl rfl), ← (Graph.input wf s u 3 19 rfl rfl)]
  exact core1 (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 78) (g.valR s u 79) (0:ℝ) _ _ _ _ (Graph.row wf s u 0 28 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 1 29 (.bin .add 17 28) rfl rfl) (Graph.row wf s u 2 30 (.una .neg 16) rfl rfl) (Graph.row wf s u 3 31 (.una .rcp 29) rfl rfl) (Graph.row wf s u 4 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 5 33 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 34 (.bin .max 32 33) rfl rfl) (Graph.row wf s u 50 78 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 51 79 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 20 ⟨.ge, 17, 79⟩ rfl) (h.get 22 ⟨.ge, 18, 33⟩ rfl) (h.get 24 ⟨.ge, 19, 78⟩ rfl) (by norm_num) rfl rfl rfl rfl

theorem core2 (x32 x33 x34 y0 : ℝ)
    (ex33 : x33 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = (max x32 x33))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x34 := by
  have h18 : (0:ℝ) ≤ x34 := by linear_combination ((le_max_right _ _).trans_eq ex34.symm) - ex33
  have h19 : y0 ≤ x34 := by linear_combination h18 + ey0
  exact h19

/-- nonnegative normal multiplier -/
def Fact2 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 15)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (0:ℝ) (Graph.row wf s u 5 33 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 34 (.bin .max 32 33) rfl rfl) (by norm_num)

theorem core3 (u0 u1 u2 u3 x28 x29 x30 x31 x32 x33 x34 x78 x79 y0 y1 y2 y3 : ℝ)
    (ex28 : x28 = (u2 * u3))
    (ex29 : x29 = (u1 + x28))
    (ex30 : x30 = (-u0))
    (ex31 : x31 = x29⁻¹)
    (ex32 : x32 = (x30 * x31))
    (ex33 : x33 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = (max x32 x33))
    (ex78 : x78 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex79 : x79 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g20 : x79 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g22 : x33 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g24 : x78 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x34 * u1))
    (ey1 : y1 = (-u0))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (max y1 y2))
    : y0 ≤ y3 := by
  rcases lt_or_ge y1 y2 with c0 | c0
  · rcases lt_or_ge x32 x33 with c1 | c1
    · have h12 : x34 = 0 := by linear_combination (max_no ex34 c1.le) + ex33
      have h13 : y0 = 0 := by linear_combination ey0 + (u1)*h12
      have h14 : y3 = 0 := by linear_combination (max_no ey3 c0.le) + ey2
      have h15 : (0:ℝ) ≤ 0 := by norm_num
      have h16 : y0 ≤ y3 := by linear_combination h15 + h13 - h14
      exact h16
    · have h2 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex79
      have h4 : (0:ℝ) ≤ u2 := by linear_combination g22 - ex33
      have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g24 - ex78
      have h9 : x32 = -u0*x31 := by linear_combination ex32 + (x31)*ex30
      have h11 : (0:ℝ) < u1 := by linear_combination h2
      have h12 : (0:ℝ) < u3 := by linear_combination h6
      have h13 : (0:ℝ) ≤ x28 := by linear_combination (mul_nonneg h4 h12.le) - ex28
      have h15 : (0:ℝ) < x29 := by linear_combination h11 + h13 - ex29
      have h18 : (0:ℝ) < u0 := by linear_combination c0 - ey1 + ey2
      have h19 : x34 = -u0*x31 := by linear_combination (max_yes ex34 c1) + h9
      have h20 : y0 = -u0*u1*x31 := by linear_combination ey0 + (u1)*h19
      have h21 : y3 = 0 := by linear_combination (max_no ey3 c0.le) + ey2
      have h22 : (0:ℝ) < x31 := rcp_pos ex31 h15
      have h23 : (0:ℝ) ≤ u0*u1*x31 := by linear_combination (mul_pos (mul_pos h18 h11) h22)
      have h24 : y0 ≤ y3 := by linear_combination h23 + h20 - h21
      exact h24
  · rcases lt_or_ge x32 x33 with c1 | c1
    · have h2 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex79
      have h4 : (0:ℝ) ≤ u2 := by linear_combination g22 - ex33
      have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g24 - ex78
      have h8 : x29 = u1 + u2*u3 := by linear_combination ex29 + ex28
      have h9 : x32 = -u0*x31 := by linear_combination ex32 + (x31)*ex30
      have h10 : (0:ℝ) < u0*x31 := by linear_combination c1 - h9 + ex33
      have h12 : (0:ℝ) < u1 := by linear_combination h2
      have h13 : (0:ℝ) < u3 := by linear_combination h6
      have h14 : (0:ℝ) ≤ x28 := by linear_combination (mul_nonneg h4 h13.le) - ex28
      have h16 : (0:ℝ) < x29 := by linear_combination h12 + h14 - ex29
      have h17 : (0:ℝ) < u1 + u2*u3 := by linear_combination h16 + h8
      have h18 : (u1 + u2*u3)*x31 = 1 := by linear_combination (rcp_rel ex31 h16.ne') + (-x31)*h8
      have h19 : (0:ℝ) < u0 := by linear_combination (mul_pos (pow_pos h17 1) h10) + ((u0)*(u1 + u2*u3)^(0:ℕ)*(((u1 + u2*u3)*x31)^(0:ℕ)))*h18
      have h20 : (0:ℝ) ≤ u0 := by linear_combination h19
      have h21 : y1 ≤ y2 := by linear_combination h20 + ey1 - ey2
      have h22 : x34 = 0 := by linear_combination (max_no ex34 c1.le) + ex33
      have h23 : y0 = 0 := by linear_combination ey0 + (u1)*h22
      have h24 : y3 = 0 := by linear_combination (max_no ey3 h21) + ey2
      have h25 : (0:ℝ) ≤ 0 := by norm_num
      have h26 : y0 ≤ y3 := by linear_combination h25 + h23 - h24
      exact h26
    · have h2 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g20 - ex79
      have h4 : (0:ℝ) ≤ u2 := by linear_combination g22 - ex33
      have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g24 - ex78
      have h8 : x29 = u1 + u2*u3 := by linear_combination ex29 + ex28
      have h9 : x32 = -u0*x31 := by linear_combination ex32 + (x31)*ex30
      have h11 : (0:ℝ) < u1 := by linear_combination h2
      have h12 : (0:ℝ) < u3 := by linear_combination h6
      have h13 : (0:ℝ) ≤ x28 := by linear_combination (mul_nonneg h4 h12.le) - ex28
      have h15 : (0:ℝ) < x29 := by linear_combination h11 + h13 - ex29
      have h16 : (0:ℝ) < u1 + u2*u3 := by linear_combination h15 + h8
      have h17 : (u1 + u2*u3)*x31 = 1 := by linear_combination (rcp_rel ex31 h15.ne') + (-x31)*h8
      have h18 : (0:ℝ) ≤ -u0 := by linear_combination c0 - ey2 + ey1
      have h19 : x34 = -u0*x31 := by linear_combination (max_yes ex34 c1) + h9
      have h20 : y0 = -u0*u1*x31 := by linear_combination ey0 + (u1)*h19
      have h21 : y3 = -u0 := by linear_combination (max_yes ey3 c0) + ey1
      have h23 : (0:ℝ) ≤ -u0*u2*u3 := by linear_combination (mul_nonneg (mul_nonneg h18 h4) h12.le)
      have h24 : (0:ℝ) ≤ -u0 + u0*u1*x31 := nonneg_of_mul (pow_pos h16 1) (by linear_combination h23 + (-((u0*u1)*(u1 + u2*u3)^(0:ℕ)*(((u1 + u2*u3)*x31)^(0:ℕ))))*h17)
      have h25 : y0 ≤ y3 := by linear_combination h24 + h20 - h21
      exact h25

/-- particle share of penetration -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 15) * (u 1)) ≤ (max (-(u 0)) (0:ℝ))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 1 17 rfl rfl), ← (Graph.input wf s u 0 16 rfl rfl)]
  exact core3 (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 78) (g.valR s u 79) _ _ (0:ℝ) _ (Graph.row wf s u 0 28 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 1 29 (.bin .add 17 28) rfl rfl) (Graph.row wf s u 2 30 (.una .neg 16) rfl rfl) (Graph.row wf s u 3 31 (.una .rcp 29) rfl rfl) (Graph.row wf s u 4 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 5 33 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 34 (.bin .max 32 33) rfl rfl) (Graph.row wf s u 50 78 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 51 79 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 20 ⟨.ge, 17, 79⟩ rfl) (h.get 22 ⟨.ge, 18, 33⟩ rfl) (h.get 24 ⟨.ge, 19, 78⟩ rfl) rfl rfl (by norm_num) rfl

theorem core4 (u4 u6 x34 x35 x44 x45 x46 x70 x82 y0 y1 : ℝ)
    (ex35 : x35 = (u6 * x34))
    (ex44 : x44 = (-x35))
    (ex45 : x45 = u4⁻¹)
    (ex46 : x46 = (x44 * x45))
    (ex70 : x70 = (-x46))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g26 : x82 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x70 * u4))
    (ey1 : y1 = (x34 * u6))
    : y0 = y1 := by
  have bd0 : (1/8:ℝ) ≤ u4 := by linear_combination g26 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u4 := lt_of_lt_of_le bd1 bd0
  have bd3 : u4 * x45 = 1 := by rw [ex45]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination (-1) * ey1 + ey0 + (u4) * ex70 + (-u4) * ex46 + (-x44) * bd3 + (-1) * ex44 + ex35

/-- normal impulse x -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 9) * (u 4)) = ((n 15) * (u 6))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 4 20 rfl rfl), ← (Graph.input wf s u 6 22 rfl rfl)]
  exact core4 (g.valR s u 20) (g.valR s u 22) (g.valR s u 34) (g.valR s u 35) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 70) (g.valR s u 82) _ _ (Graph.row wf s u 7 35 (.bin .mul 22 34) rfl rfl) (Graph.row wf s u 16 44 (.una .neg 35) rfl rfl) (Graph.row wf s u 17 45 (.una .rcp 20) rfl rfl) (Graph.row wf s u 18 46 (.bin .mul 44 45) rfl rfl) (Graph.row wf s u 42 70 (.una .neg 46) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 26 ⟨.ge, 20, 82⟩ rfl) rfl rfl

theorem core5 (x46 x70 y0 y1 : ℝ)
    (ex70 : x70 = (-x46))
    (ey0 : y0 = (x70 + x46))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 = y1 := by
  norm_num at ey1
  exact by linear_combination -ey1 + ey0 + ex70

/-- impulse balance x -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((n 9) + (n 12)) = (0:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 46) (g.valR s u 70) _ (0:ℝ) (Graph.row wf s u 42 70 (.una .neg 46) rfl rfl) rfl (by norm_num)

theorem core6 (s0 u1 u4 x35 x36 x37 x44 x45 x46 x70 x82 y0 y1 y2 : ℝ)
    (ex36 : x36 = (u1 * x35))
    (ex37 : x37 = (s0 + x36))
    (ex44 : x44 = (-x35))
    (ex45 : x45 = u4⁻¹)
    (ex46 : x46 = (x44 * x45))
    (ex70 : x70 = (-x46))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g26 : x82 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x37 - s0))
    (ey1 : y1 = (x70 * u4))
    (ey2 : y2 = (u1 * y1))
    : y0 = y2 := by
  have bd0 : (1/8:ℝ) ≤ u4 := by linear_combination g26 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u4 := lt_of_lt_of_le bd1 bd0
  have bd3 : u4 * x45 = 1 := by rw [ex45]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination (-1) * ey2 + (-u1) * ey1 + ey0 + (-u1*u4) * ex70 + (u1*u4) * ex46 + (u1*x44) * bd3 + (u1) * ex44 + ex37 + ex36

/-- particle displacement x -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) = ((u 1) * ((n 9) * (u 4)))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 1 17 rfl rfl), ← (Graph.input wf s u 4 20 rfl rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 17) (g.valR s u 20) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 70) (g.valR s u 82) _ _ _ (Graph.row wf s u 8 36 (.bin .mul 17 35) rfl rfl) (Graph.row wf s u 9 37 (.bin .add 0 36) rfl rfl) (Graph.row wf s u 16 44 (.una .neg 35) rfl rfl) (Graph.row wf s u 17 45 (.una .rcp 20) rfl rfl) (Graph.row wf s u 18 46 (.bin .mul 44 45) rfl rfl) (Graph.row wf s u 42 70 (.una .neg 46) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 26 ⟨.ge, 20, 82⟩ rfl) rfl rfl rfl

theorem core7 (s3 u5 x46 x47 x48 x49 x82 y0 y1 : ℝ)
    (ex47 : x47 = u5⁻¹)
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (s3 + x48))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g28 : x82 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x49 - s3))
    (ey1 : y1 = (u5 * y0))
    : y1 = x46 := by
  have bd0 : (1/8:ℝ) ≤ u5 := by linear_combination g28 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u5 := lt_of_lt_of_le bd1 bd0
  have bd3 : u5 * x47 = 1 := by rw [ex47]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination ey1 + (u5) * ey0 + (u5) * ex49 + (u5) * ex48 + (x46) * bd3

/-- body impulse from force x -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((u 5) * ((n 3) - (s 3))) = (n 12)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 5 21 rfl rfl), ← (Graph.state wf s u 3 rfl)]
  exact core7 (g.valR s u 3) (g.valR s u 21) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 82) _ _ (Graph.row wf s u 19 47 (.una .rcp 21) rfl rfl) (Graph.row wf s u 20 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 21 49 (.bin .add 3 48) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 28 ⟨.ge, 21, 82⟩ rfl) rfl rfl

theorem core8 (s6 u5 u10 u11 x47 x51 x52 x55 x56 x58 x59 x60 x61 x71 x72 x82 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex47 : x47 = u5⁻¹)
    (ex52 : x52 = (x47 * x51))
    (ex56 : x56 = (x47 * x55))
    (ex58 : x58 = (u10 * x56))
    (ex59 : x59 = (u11 * x52))
    (ex60 : x60 = (x58 - x59))
    (ex61 : x61 = (s6 + x60))
    (ex71 : x71 = (-x51))
    (ex72 : x72 = (-x55))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g28 : x82 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x72 * u10))
    (ey1 : y1 = (x71 * u11))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (x61 - s6))
    (ey4 : y4 = (u5 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y5 = y6 := by
  have bd0 : (1/8:ℝ) ≤ u5 := by linear_combination g28 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u5 := lt_of_lt_of_le bd1 bd0
  have bd3 : u5 * x47 = 1 := by rw [ex47]; exact mul_inv_cancel₀ bd2.ne'
  norm_num at ey6
  linear_combination (-1) * ey6 + ey5 + ey4 + (u5) * ey3 + ey2 + (-1) * ey1 + ey0 + (u10) * ex72 + (-u11) * ex71 + (u5) * ex61 + (u5) * ex60 + (-u5) * ex59 + (u5) * ex58 + (u10*u5) * ex56 + (u10*x55 - u11*x51) * bd3 + (-u11*u5) * ex52

/-- angular impulse balance x -/
def Fact8 (s u n : Nat → ℝ) : Prop := ((((n 11) * (u 10)) - ((n 10) * (u 11))) + ((u 5) * ((n 6) - (s 6)))) = (0:ℝ)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.input wf s u 10 26 rfl rfl), ← (Graph.input wf s u 11 27 rfl rfl), ← (Graph.input wf s u 5 21 rfl rfl), ← (Graph.state wf s u 6 rfl)]
  exact core8 (g.valR s u 6) (g.valR s u 21) (g.valR s u 26) (g.valR s u 27) (g.valR s u 47) (g.valR s u 51) (g.valR s u 52) (g.valR s u 55) (g.valR s u 56) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 71) (g.valR s u 72) (g.valR s u 82) _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 19 47 (.una .rcp 21) rfl rfl) (Graph.row wf s u 24 52 (.bin .mul 47 51) rfl rfl) (Graph.row wf s u 28 56 (.bin .mul 47 55) rfl rfl) (Graph.row wf s u 30 58 (.bin .mul 26 56) rfl rfl) (Graph.row wf s u 31 59 (.bin .mul 27 52) rfl rfl) (Graph.row wf s u 32 60 (.bin .sub 58 59) rfl rfl) (Graph.row wf s u 33 61 (.bin .add 6 60) rfl rfl) (Graph.row wf s u 43 71 (.una .neg 51) rfl rfl) (Graph.row wf s u 44 72 (.una .neg 55) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 28 ⟨.ge, 21, 82⟩ rfl) rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core9 (u4 u7 x34 x38 x45 x50 x51 x71 x82 y0 y1 : ℝ)
    (ex38 : x38 = (u7 * x34))
    (ex45 : x45 = u4⁻¹)
    (ex50 : x50 = (-x38))
    (ex51 : x51 = (x45 * x50))
    (ex71 : x71 = (-x51))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g26 : x82 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x71 * u4))
    (ey1 : y1 = (x34 * u7))
    : y0 = y1 := by
  have bd0 : (1/8:ℝ) ≤ u4 := by linear_combination g26 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u4 := lt_of_lt_of_le bd1 bd0
  have bd3 : u4 * x45 = 1 := by rw [ex45]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination (-1) * ey1 + ey0 + (u4) * ex71 + (-u4) * ex51 + (-x50) * bd3 + (-1) * ex50 + ex38

/-- normal impulse y -/
def Fact9 (s u n : Nat → ℝ) : Prop := ((n 10) * (u 4)) = ((n 15) * (u 7))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 4 20 rfl rfl), ← (Graph.input wf s u 7 23 rfl rfl)]
  exact core9 (g.valR s u 20) (g.valR s u 23) (g.valR s u 34) (g.valR s u 38) (g.valR s u 45) (g.valR s u 50) (g.valR s u 51) (g.valR s u 71) (g.valR s u 82) _ _ (Graph.row wf s u 10 38 (.bin .mul 23 34) rfl rfl) (Graph.row wf s u 17 45 (.una .rcp 20) rfl rfl) (Graph.row wf s u 22 50 (.una .neg 38) rfl rfl) (Graph.row wf s u 23 51 (.bin .mul 45 50) rfl rfl) (Graph.row wf s u 43 71 (.una .neg 51) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 26 ⟨.ge, 20, 82⟩ rfl) rfl rfl

theorem core10 (x51 x71 y0 y1 : ℝ)
    (ex71 : x71 = (-x51))
    (ey0 : y0 = (x71 + x51))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 = y1 := by
  norm_num at ey1
  exact by linear_combination -ey1 + ey0 + ex71

/-- impulse balance y -/
def Fact10 (s u n : Nat → ℝ) : Prop := ((n 10) + (n 13)) = (0:ℝ)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  exact core10 (g.valR s u 51) (g.valR s u 71) _ (0:ℝ) (Graph.row wf s u 43 71 (.una .neg 51) rfl rfl) rfl (by norm_num)

theorem core11 (s1 u1 u4 x38 x39 x40 x45 x50 x51 x71 x82 y0 y1 y2 : ℝ)
    (ex39 : x39 = (u1 * x38))
    (ex40 : x40 = (s1 + x39))
    (ex45 : x45 = u4⁻¹)
    (ex50 : x50 = (-x38))
    (ex51 : x51 = (x45 * x50))
    (ex71 : x71 = (-x51))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g26 : x82 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x40 - s1))
    (ey1 : y1 = (x71 * u4))
    (ey2 : y2 = (u1 * y1))
    : y0 = y2 := by
  have bd0 : (1/8:ℝ) ≤ u4 := by linear_combination g26 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u4 := lt_of_lt_of_le bd1 bd0
  have bd3 : u4 * x45 = 1 := by rw [ex45]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination (-1) * ey2 + (-u1) * ey1 + ey0 + (-u1*u4) * ex71 + (u1*u4) * ex51 + (u1*x50) * bd3 + (u1) * ex50 + ex40 + ex39

/-- particle displacement y -/
def Fact11 (s u n : Nat → ℝ) : Prop := ((n 1) - (s 1)) = ((u 1) * ((n 10) * (u 4)))

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 17 rfl rfl), ← (Graph.input wf s u 4 20 rfl rfl)]
  exact core11 (g.valR s u 1) (g.valR s u 17) (g.valR s u 20) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 45) (g.valR s u 50) (g.valR s u 51) (g.valR s u 71) (g.valR s u 82) _ _ _ (Graph.row wf s u 11 39 (.bin .mul 17 38) rfl rfl) (Graph.row wf s u 12 40 (.bin .add 1 39) rfl rfl) (Graph.row wf s u 17 45 (.una .rcp 20) rfl rfl) (Graph.row wf s u 22 50 (.una .neg 38) rfl rfl) (Graph.row wf s u 23 51 (.bin .mul 45 50) rfl rfl) (Graph.row wf s u 43 71 (.una .neg 51) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 26 ⟨.ge, 20, 82⟩ rfl) rfl rfl rfl

theorem core12 (s4 u5 x47 x51 x52 x53 x82 y0 y1 : ℝ)
    (ex47 : x47 = u5⁻¹)
    (ex52 : x52 = (x47 * x51))
    (ex53 : x53 = (s4 + x52))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g28 : x82 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x53 - s4))
    (ey1 : y1 = (u5 * y0))
    : y1 = x51 := by
  have bd0 : (1/8:ℝ) ≤ u5 := by linear_combination g28 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u5 := lt_of_lt_of_le bd1 bd0
  have bd3 : u5 * x47 = 1 := by rw [ex47]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination ey1 + (u5) * ey0 + (u5) * ex53 + (u5) * ex52 + (x51) * bd3

/-- body impulse from force y -/
def Fact12 (s u n : Nat → ℝ) : Prop := ((u 5) * ((n 4) - (s 4))) = (n 13)

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.input wf s u 5 21 rfl rfl), ← (Graph.state wf s u 4 rfl)]
  exact core12 (g.valR s u 4) (g.valR s u 21) (g.valR s u 47) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 82) _ _ (Graph.row wf s u 19 47 (.una .rcp 21) rfl rfl) (Graph.row wf s u 24 52 (.bin .mul 47 51) rfl rfl) (Graph.row wf s u 25 53 (.bin .add 4 52) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 28 ⟨.ge, 21, 82⟩ rfl) rfl rfl

theorem core13 (s7 u5 u9 u11 x46 x47 x48 x55 x56 x62 x63 x64 x65 x70 x72 x82 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex47 : x47 = u5⁻¹)
    (ex48 : x48 = (x46 * x47))
    (ex56 : x56 = (x47 * x55))
    (ex62 : x62 = (u11 * x48))
    (ex63 : x63 = (u9 * x56))
    (ex64 : x64 = (x62 - x63))
    (ex65 : x65 = (s7 + x64))
    (ex70 : x70 = (-x46))
    (ex72 : x72 = (-x55))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g28 : x82 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x70 * u11))
    (ey1 : y1 = (x72 * u9))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (x65 - s7))
    (ey4 : y4 = (u5 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y5 = y6 := by
  have bd0 : (1/8:ℝ) ≤ u5 := by linear_combination g28 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u5 := lt_of_lt_of_le bd1 bd0
  have bd3 : u5 * x47 = 1 := by rw [ex47]; exact mul_inv_cancel₀ bd2.ne'
  norm_num at ey6
  linear_combination (-1) * ey6 + ey5 + ey4 + (u5) * ey3 + ey2 + (-1) * ey1 + ey0 + (-u9) * ex72 + (u11) * ex70 + (u5) * ex65 + (u5) * ex64 + (-u5) * ex63 + (u5) * ex62 + (-u5*u9) * ex56 + (u11*x46 - u9*x55) * bd3 + (u11*u5) * ex48

/-- angular impulse balance y -/
def Fact13 (s u n : Nat → ℝ) : Prop := ((((n 9) * (u 11)) - ((n 11) * (u 9))) + ((u 5) * ((n 7) - (s 7)))) = (0:ℝ)

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  rw [← (Graph.input wf s u 11 27 rfl rfl), ← (Graph.input wf s u 9 25 rfl rfl), ← (Graph.input wf s u 5 21 rfl rfl), ← (Graph.state wf s u 7 rfl)]
  exact core13 (g.valR s u 7) (g.valR s u 21) (g.valR s u 25) (g.valR s u 27) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 55) (g.valR s u 56) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 70) (g.valR s u 72) (g.valR s u 82) _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 19 47 (.una .rcp 21) rfl rfl) (Graph.row wf s u 20 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 28 56 (.bin .mul 47 55) rfl rfl) (Graph.row wf s u 34 62 (.bin .mul 27 48) rfl rfl) (Graph.row wf s u 35 63 (.bin .mul 25 56) rfl rfl) (Graph.row wf s u 36 64 (.bin .sub 62 63) rfl rfl) (Graph.row wf s u 37 65 (.bin .add 7 64) rfl rfl) (Graph.row wf s u 42 70 (.una .neg 46) rfl rfl) (Graph.row wf s u 44 72 (.una .neg 55) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 28 ⟨.ge, 21, 82⟩ rfl) rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core14 (u4 u8 x34 x41 x45 x54 x55 x72 x82 y0 y1 : ℝ)
    (ex41 : x41 = (u8 * x34))
    (ex45 : x45 = u4⁻¹)
    (ex54 : x54 = (-x41))
    (ex55 : x55 = (x45 * x54))
    (ex72 : x72 = (-x55))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g26 : x82 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x72 * u4))
    (ey1 : y1 = (x34 * u8))
    : y0 = y1 := by
  have bd0 : (1/8:ℝ) ≤ u4 := by linear_combination g26 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u4 := lt_of_lt_of_le bd1 bd0
  have bd3 : u4 * x45 = 1 := by rw [ex45]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination (-1) * ey1 + ey0 + (u4) * ex72 + (-u4) * ex55 + (-x54) * bd3 + (-1) * ex54 + ex41

/-- normal impulse z -/
def Fact14 (s u n : Nat → ℝ) : Prop := ((n 11) * (u 4)) = ((n 15) * (u 8))

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  rw [← (Graph.input wf s u 4 20 rfl rfl), ← (Graph.input wf s u 8 24 rfl rfl)]
  exact core14 (g.valR s u 20) (g.valR s u 24) (g.valR s u 34) (g.valR s u 41) (g.valR s u 45) (g.valR s u 54) (g.valR s u 55) (g.valR s u 72) (g.valR s u 82) _ _ (Graph.row wf s u 13 41 (.bin .mul 24 34) rfl rfl) (Graph.row wf s u 17 45 (.una .rcp 20) rfl rfl) (Graph.row wf s u 26 54 (.una .neg 41) rfl rfl) (Graph.row wf s u 27 55 (.bin .mul 45 54) rfl rfl) (Graph.row wf s u 44 72 (.una .neg 55) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 26 ⟨.ge, 20, 82⟩ rfl) rfl rfl

theorem core15 (x55 x72 y0 y1 : ℝ)
    (ex72 : x72 = (-x55))
    (ey0 : y0 = (x72 + x55))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 = y1 := by
  norm_num at ey1
  exact by linear_combination -ey1 + ey0 + ex72

/-- impulse balance z -/
def Fact15 (s u n : Nat → ℝ) : Prop := ((n 11) + (n 14)) = (0:ℝ)

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  exact core15 (g.valR s u 55) (g.valR s u 72) _ (0:ℝ) (Graph.row wf s u 44 72 (.una .neg 55) rfl rfl) rfl (by norm_num)

theorem core16 (s2 u1 u4 x41 x42 x43 x45 x54 x55 x72 x82 y0 y1 y2 : ℝ)
    (ex42 : x42 = (u1 * x41))
    (ex43 : x43 = (s2 + x42))
    (ex45 : x45 = u4⁻¹)
    (ex54 : x54 = (-x41))
    (ex55 : x55 = (x45 * x54))
    (ex72 : x72 = (-x55))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g26 : x82 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x43 - s2))
    (ey1 : y1 = (x72 * u4))
    (ey2 : y2 = (u1 * y1))
    : y0 = y2 := by
  have bd0 : (1/8:ℝ) ≤ u4 := by linear_combination g26 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u4 := lt_of_lt_of_le bd1 bd0
  have bd3 : u4 * x45 = 1 := by rw [ex45]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination (-1) * ey2 + (-u1) * ey1 + ey0 + (-u1*u4) * ex72 + (u1*u4) * ex55 + (u1*x54) * bd3 + (u1) * ex54 + ex43 + ex42

/-- particle displacement z -/
def Fact16 (s u n : Nat → ℝ) : Prop := ((n 2) - (s 2)) = ((u 1) * ((n 11) * (u 4)))

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 1 17 rfl rfl), ← (Graph.input wf s u 4 20 rfl rfl)]
  exact core16 (g.valR s u 2) (g.valR s u 17) (g.valR s u 20) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 45) (g.valR s u 54) (g.valR s u 55) (g.valR s u 72) (g.valR s u 82) _ _ _ (Graph.row wf s u 14 42 (.bin .mul 17 41) rfl rfl) (Graph.row wf s u 15 43 (.bin .add 2 42) rfl rfl) (Graph.row wf s u 17 45 (.una .rcp 20) rfl rfl) (Graph.row wf s u 26 54 (.una .neg 41) rfl rfl) (Graph.row wf s u 27 55 (.bin .mul 45 54) rfl rfl) (Graph.row wf s u 44 72 (.una .neg 55) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 26 ⟨.ge, 20, 82⟩ rfl) rfl rfl rfl

theorem core17 (s5 u5 x47 x55 x56 x57 x82 y0 y1 : ℝ)
    (ex47 : x47 = u5⁻¹)
    (ex56 : x56 = (x47 * x55))
    (ex57 : x57 = (s5 + x56))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g28 : x82 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x57 - s5))
    (ey1 : y1 = (u5 * y0))
    : y1 = x55 := by
  have bd0 : (1/8:ℝ) ≤ u5 := by linear_combination g28 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u5 := lt_of_lt_of_le bd1 bd0
  have bd3 : u5 * x47 = 1 := by rw [ex47]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination ey1 + (u5) * ey0 + (u5) * ex57 + (u5) * ex56 + (x55) * bd3

/-- body impulse from force z -/
def Fact17 (s u n : Nat → ℝ) : Prop := ((u 5) * ((n 5) - (s 5))) = (n 14)

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  rw [← (Graph.input wf s u 5 21 rfl rfl), ← (Graph.state wf s u 5 rfl)]
  exact core17 (g.valR s u 5) (g.valR s u 21) (g.valR s u 47) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 82) _ _ (Graph.row wf s u 19 47 (.una .rcp 21) rfl rfl) (Graph.row wf s u 28 56 (.bin .mul 47 55) rfl rfl) (Graph.row wf s u 29 57 (.bin .add 5 56) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 28 ⟨.ge, 21, 82⟩ rfl) rfl rfl

theorem core18 (s8 u5 u9 u10 x46 x47 x48 x51 x52 x66 x67 x68 x69 x70 x71 x82 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex47 : x47 = u5⁻¹)
    (ex48 : x48 = (x46 * x47))
    (ex52 : x52 = (x47 * x51))
    (ex66 : x66 = (u9 * x52))
    (ex67 : x67 = (u10 * x48))
    (ex68 : x68 = (x66 - x67))
    (ex69 : x69 = (s8 + x68))
    (ex70 : x70 = (-x46))
    (ex71 : x71 = (-x51))
    (ex82 : x82 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g28 : x82 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x71 * u9))
    (ey1 : y1 = (x70 * u10))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (x69 - s8))
    (ey4 : y4 = (u5 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y5 = y6 := by
  have bd0 : (1/8:ℝ) ≤ u5 := by linear_combination g28 - ex82
  have bd1 : 0 < (1/8:ℝ) := by norm_num
  have bd2 : 0 < u5 := lt_of_lt_of_le bd1 bd0
  have bd3 : u5 * x47 = 1 := by rw [ex47]; exact mul_inv_cancel₀ bd2.ne'
  norm_num at ey6
  linear_combination (-1) * ey6 + ey5 + ey4 + (u5) * ey3 + ey2 + (-1) * ey1 + ey0 + (u9) * ex71 + (-u10) * ex70 + (u5) * ex69 + (u5) * ex68 + (-u5) * ex67 + (u5) * ex66 + (u5*u9) * ex52 + (-u10*x46 + u9*x51) * bd3 + (-u10*u5) * ex48

/-- angular impulse balance z -/
def Fact18 (s u n : Nat → ℝ) : Prop := ((((n 10) * (u 9)) - ((n 9) * (u 10))) + ((u 5) * ((n 8) - (s 8)))) = (0:ℝ)

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.input wf s u 9 25 rfl rfl), ← (Graph.input wf s u 10 26 rfl rfl), ← (Graph.input wf s u 5 21 rfl rfl), ← (Graph.state wf s u 8 rfl)]
  exact core18 (g.valR s u 8) (g.valR s u 21) (g.valR s u 25) (g.valR s u 26) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 51) (g.valR s u 52) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 82) _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 19 47 (.una .rcp 21) rfl rfl) (Graph.row wf s u 20 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 24 52 (.bin .mul 47 51) rfl rfl) (Graph.row wf s u 38 66 (.bin .mul 25 52) rfl rfl) (Graph.row wf s u 39 67 (.bin .mul 26 48) rfl rfl) (Graph.row wf s u 40 68 (.bin .sub 66 67) rfl rfl) (Graph.row wf s u 41 69 (.bin .add 8 68) rfl rfl) (Graph.row wf s u 42 70 (.una .neg 46) rfl rfl) (Graph.row wf s u 43 71 (.una .neg 51) rfl rfl) (Graph.row wf s u 54 82 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 28 ⟨.ge, 21, 82⟩ rfl) rfl rfl rfl rfl rfl rfl (by norm_num)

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
    Fact18 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h, fact14 h, fact15 h, fact16 h, fact17 h, fact18 h⟩

def gPlan : Near.Plan := (.cut [.fwd 28 106, .test 42, .test 43, .test 44, .test 45, .back 131] (17) (4562440617622195218641171605700291324893228507248559930579192517899275167208677386505912811317371399778642309573594407310688704721375437998252661319722214188251994674360264950082874192246603776) (.leaf [.fwd 29 1, .fwd 31 1, .fwd 36 2, .fwd 39 2, .fwd 42 2]) (.leaf [.fwd 29 1, .fwd 31 2, .fwd 34 11, .fwd 46 1, .fwd 48 25]))
def gStep : StepCert := ⟨640, gPlan, [(0, 622593, 67), (1, 622593, 67), (2, 622593, 67), (3, 911361, 61), (4, 911361, 61), (5, 911361, 61), (6, 850433, 59), (7, 850433, 59), (8, 850433, 59), (9, 917505, 65), (10, 917505, 65), (11, 917505, 65), (12, 917505, 65), (13, 917505, 65), (14, 917505, 65), (15, 524289, 68)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 714383, 602), (43, 714383, 602), (44, 786433, 71), (45, 786433, 71)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (714383, 602), (714383, 602), (786433, 71), (786433, 71)], [(622593, 67), (622593, 67), (622593, 67), (911361, 61), (911361, 61), (911361, 61), (850433, 59), (850433, 59), (850433, 59), (917505, 65), (917505, 65), (917505, 65), (917505, 65), (917505, 65), (917505, 65), (524289, 68)], [], 1, [(622593, 67), (622593, 67), (622593, 67), (911361, 61), (911361, 61), (911361, 61), (850433, 59), (850433, 59), (850433, 59), (917505, 65), (917505, 65), (917505, 65), (917505, 65), (917505, 65), (917505, 65), (524289, 68)], []⟩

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
def stepSource : Source := ⟨16, 12, 0, [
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
    .bin .mul 11 12,
    .bin .add 10 21,
    .una .neg 9,
    .una .rcp 22,
    .bin .mul 23 24,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 25 26,
    .bin .mul 15 27,
    .bin .mul 16 27,
    .bin .mul 17 27,
    .una .neg 28,
    .una .rcp 13,
    .bin .mul 31 32,
    .una .neg 29,
    .bin .mul 32 34,
    .una .neg 30,
    .bin .mul 32 36,
    .una .neg 33,
    .una .neg 35,
    .una .neg 37,
    .una .rcp 14,
    .bin .mul 33 41,
    .bin .mul 35 41,
    .bin .mul 37 41,
    .bin .mul 19 44,
    .bin .mul 20 43,
    .bin .sub 45 46,
    .bin .mul 20 42,
    .bin .mul 18 44,
    .bin .sub 48 49,
    .bin .mul 18 43,
    .bin .mul 19 42,
    .bin .sub 51 52,
    .bin .mul 10 28,
    .bin .add 0 54,
    .bin .mul 10 29,
    .bin .add 1 56,
    .bin .mul 10 30,
    .bin .add 2 58,
    .bin .add 3 42,
    .bin .add 4 43,
    .bin .add 5 44,
    .bin .add 6 47,
    .bin .add 7 50,
    .bin .add 8 53,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 12 66,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 12 68,
    .bin .mul 67 69,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 12 71,
    .bin .mul 70 72,
    .lit 0x4010000000000000 (4) 1,
    .bin .sub 12 74,
    .bin .mul 73 75,
    .lit 0x4014000000000000 (5) 1,
    .bin .sub 12 77,
    .bin .mul 76 78,
    .lit 0x4018000000000000 (6) 1,
    .bin .sub 12 80,
    .bin .mul 79 81,
    .lit 0x401c000000000000 (7) 1,
    .bin .sub 12 83,
    .bin .mul 82 84,
    .lit 0x4020000000000000 (8) 1,
    .bin .sub 12 86,
    .bin .mul 85 87,
    .lit 0x4022000000000000 (9) 1,
    .bin .sub 12 89,
    .bin .mul 88 90,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 12 92,
    .bin .mul 91 93,
    .lit 0x4026000000000000 (11) 1,
    .bin .sub 12 95,
    .bin .mul 94 96,
    .lit 0x4028000000000000 (12) 1,
    .bin .sub 12 98,
    .bin .mul 97 99,
    .lit 0x402a000000000000 (13) 1,
    .bin .sub 12 101,
    .bin .mul 100 102,
    .lit 0x402c000000000000 (14) 1,
    .bin .sub 12 104,
    .bin .mul 103 105,
    .lit 0x402e000000000000 (15) 1,
    .bin .sub 12 107,
    .bin .mul 106 108,
    .lit 0x4030000000000000 (16) 1,
    .bin .sub 12 110,
    .bin .mul 109 111,
    .bin .mul 15 15,
    .bin .mul 16 16,
    .bin .add 113 114,
    .bin .mul 17 17,
    .bin .add 115 116,
    .lit 0xc024000000000000 (-10) 1,
    .lit 0xc08f400000000000 (-1000) 1,
    .lit 0x408f400000000000 (1000) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x3fefffffffffffe0 (281474976710655) 281474976710656,
    .lit 0x3ff0000000000010 (281474976710657) 281474976710656],
  [55, 57, 59, 60, 61, 62, 63, 64, 65, 38, 39, 40, 33, 35, 37, 27], [⟨.ge, 0, 118⟩, ⟨.le, 0, 92⟩, ⟨.ge, 1, 118⟩, ⟨.le, 1, 92⟩, ⟨.ge, 2, 118⟩, ⟨.le, 2, 92⟩, ⟨.ge, 3, 119⟩, ⟨.le, 3, 120⟩, ⟨.ge, 4, 119⟩, ⟨.le, 4, 120⟩, ⟨.ge, 5, 119⟩, ⟨.le, 5, 120⟩, ⟨.ge, 6, 119⟩, ⟨.le, 6, 120⟩, ⟨.ge, 7, 119⟩, ⟨.le, 7, 120⟩, ⟨.ge, 8, 119⟩, ⟨.le, 8, 120⟩, ⟨.ge, 9, 121⟩, ⟨.le, 9, 66⟩, ⟨.ge, 10, 122⟩, ⟨.le, 10, 74⟩, ⟨.ge, 11, 26⟩, ⟨.le, 11, 74⟩, ⟨.ge, 12, 66⟩, ⟨.le, 12, 110⟩, ⟨.ge, 13, 123⟩, ⟨.le, 13, 66⟩, ⟨.ge, 14, 123⟩, ⟨.le, 14, 66⟩, ⟨.ge, 15, 121⟩, ⟨.le, 15, 66⟩, ⟨.ge, 16, 121⟩, ⟨.le, 16, 66⟩, ⟨.ge, 17, 121⟩, ⟨.le, 17, 66⟩, ⟨.ge, 18, 124⟩, ⟨.le, 18, 68⟩, ⟨.ge, 19, 124⟩, ⟨.le, 19, 68⟩, ⟨.ge, 20, 124⟩, ⟨.le, 20, 68⟩, ⟨.ge, 112, 26⟩, ⟨.le, 112, 26⟩, ⟨.ge, 117, 125⟩, ⟨.le, 117, 126⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 41, 44, 45, 46, 50, 51, 54, 55, 70, 71, 72, 47, 48, 52, 56, 58, 59, 60, 62, 63, 64, 66, 67, 68, 36, 37, 39, 40, 42, 43, 49, 53, 57, 61, 65, 69, 78, 85, 84, 86, 87, 88, 89, 90, 80, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 74, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 81, 125, 126, 127, 128, 129, 130, 131, 73, 75, 76, 77, 79, 82, 83, 132, 133]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
