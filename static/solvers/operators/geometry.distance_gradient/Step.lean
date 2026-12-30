import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 14, [
    .una .rcp 3,
    .bin .sub 0 4,
    .bin .mul 18 19,
    .bin .sub 1 5,
    .bin .mul 18 21,
    .bin .sub 2 6,
    .bin .mul 18 23,
    .bin .sub 20 7,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 25 26,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .min 27 28,
    .bin .sub 22 8,
    .bin .max 30 26,
    .bin .min 31 28,
    .bin .sub 24 9,
    .bin .max 33 26,
    .bin .min 34 28,
    .bin .add 7 29,
    .bin .sub 20 36,
    .bin .mul 3 37,
    .bin .mul 38 38,
    .bin .add 8 32,
    .bin .sub 22 40,
    .bin .mul 3 41,
    .bin .mul 42 42,
    .bin .add 39 43,
    .bin .add 9 35,
    .bin .sub 24 45,
    .bin .mul 3 46,
    .bin .mul 47 47,
    .bin .add 44 48,
    .bin .sub 28 29,
    .bin .sub 28 32,
    .bin .sub 28 35,
    .bin .mul 10 50,
    .bin .mul 51 53,
    .bin .mul 52 54,
    .bin .mul 11 50,
    .bin .mul 51 56,
    .bin .mul 35 57,
    .bin .add 55 58,
    .bin .mul 12 50,
    .bin .mul 32 60,
    .bin .mul 52 61,
    .bin .add 59 62,
    .bin .mul 13 50,
    .bin .mul 32 64,
    .bin .mul 35 65,
    .bin .add 63 66,
    .bin .mul 14 29,
    .bin .mul 51 68,
    .bin .mul 52 69,
    .bin .add 67 70,
    .bin .mul 15 29,
    .bin .mul 51 72,
    .bin .mul 35 73,
    .bin .add 71 74,
    .bin .mul 16 29,
    .bin .mul 32 76,
    .bin .mul 52 77,
    .bin .add 75 78,
    .bin .mul 17 29,
    .bin .mul 32 80,
    .bin .mul 35 81,
    .bin .add 79 82,
    .una .sqrt 49,
    .bin .add 83 84,
    .bin .sub 14 10,
    .bin .mul 51 86,
    .bin .mul 52 87,
    .bin .sub 15 11,
    .bin .mul 51 89,
    .bin .mul 35 90,
    .bin .add 88 91,
    .bin .sub 16 12,
    .bin .mul 32 93,
    .bin .mul 52 94,
    .bin .add 92 95,
    .bin .sub 17 13,
    .bin .mul 32 97,
    .bin .mul 35 98,
    .bin .add 96 99,
    .bin .mul 18 100,
    .bin .sub 12 10,
    .bin .mul 50 102,
    .bin .mul 52 103,
    .bin .sub 13 11,
    .bin .mul 50 105,
    .bin .mul 35 106,
    .bin .add 104 107,
    .bin .sub 16 14,
    .bin .mul 29 109,
    .bin .mul 52 110,
    .bin .add 108 111,
    .bin .sub 17 15,
    .bin .mul 29 113,
    .bin .mul 35 114,
    .bin .add 112 115,
    .bin .mul 18 116,
    .bin .sub 11 10,
    .bin .mul 50 118,
    .bin .mul 51 119,
    .bin .sub 13 12,
    .bin .mul 50 121,
    .bin .mul 32 122,
    .bin .add 120 123,
    .bin .sub 15 14,
    .bin .mul 29 125,
    .bin .mul 51 126,
    .bin .add 124 127,
    .bin .sub 17 16,
    .bin .mul 29 129,
    .bin .mul 32 130,
    .bin .add 128 131,
    .bin .mul 18 132,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x406fe00000000000 (255) 1],
  [85, 101, 117, 133], [⟨.ge, 0, 134⟩, ⟨.le, 0, 28⟩, ⟨.ge, 1, 134⟩, ⟨.le, 1, 28⟩, ⟨.ge, 2, 134⟩, ⟨.le, 2, 28⟩, ⟨.ge, 3, 135⟩, ⟨.le, 3, 28⟩, ⟨.ge, 4, 134⟩, ⟨.le, 4, 28⟩, ⟨.ge, 5, 134⟩, ⟨.le, 5, 28⟩, ⟨.ge, 6, 134⟩, ⟨.le, 6, 28⟩, ⟨.ge, 7, 26⟩, ⟨.le, 7, 136⟩, ⟨.ge, 8, 26⟩, ⟨.le, 8, 136⟩, ⟨.ge, 9, 26⟩, ⟨.le, 9, 136⟩, ⟨.ge, 10, 134⟩, ⟨.le, 10, 28⟩, ⟨.ge, 11, 134⟩, ⟨.le, 11, 28⟩, ⟨.ge, 12, 134⟩, ⟨.le, 12, 28⟩, ⟨.ge, 13, 134⟩, ⟨.le, 13, 28⟩, ⟨.ge, 14, 134⟩, ⟨.le, 14, 28⟩, ⟨.ge, 15, 134⟩, ⟨.le, 15, 28⟩, ⟨.ge, 16, 134⟩, ⟨.le, 16, 28⟩, ⟨.ge, 17, 134⟩, ⟨.le, 17, 28⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 175, 485, 46, [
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
    .madw 7 1 32 5,
    .ldF 481 7 0,
    .ldF 482 7 8,
    .ldF 483 7 16,
    .ldF 484 7 24,
    .cvta 13 2,
    .madw 15 1 112 13,
    .ldF 47 15 0,
    .ldF 48 15 8,
    .ldF 49 15 16,
    .ldF 50 15 24,
    .ldF 51 15 32,
    .ldF 52 15 40,
    .ldF 53 15 48,
    .ldF 54 15 56,
    .ldF 55 15 64,
    .ldF 56 15 72,
    .ldF 57 15 80,
    .ldF 58 15 88,
    .ldF 59 15 96,
    .ldF 60 15 104,
    .bin .sub 61 57 53,
    .bin .sub 64 58 54,
    .bin .sub 67 59 55,
    .bin .sub 70 60 56,
    .bin .sub 73 55 53,
    .bin .sub 76 56 54,
    .bin .sub 79 59 57,
    .bin .sub 82 60 58,
    .bin .sub 85 54 53,
    .bin .sub 88 56 55,
    .bin .sub 91 58 57,
    .bin .sub 94 60 59,
    .immF 150 13830554455654793216,
    .bit .ge 15 47 150,
    .imm32 174 1,
    .and32 16 174 15,
    .immF 152 4607182418800017408,
    .bit .le 19 47 152,
    .and32 20 16 19,
    .bit .ge 23 48 150,
    .and32 24 20 23,
    .bit .le 27 48 152,
    .and32 28 24 27,
    .bit .ge 31 49 150,
    .and32 32 28 31,
    .bit .le 35 49 152,
    .and32 36 32 35,
    .immF 118 0,
    .bit .ge 39 50 118,
    .and32 40 36 39,
    .immF 120 4643176031446892544,
    .bit .le 43 50 120,
    .and32 44 40 43,
    .bit .ge 47 51 118,
    .and32 48 44 47,
    .bit .le 51 51 120,
    .and32 52 48 51,
    .bit .ge 55 52 118,
    .and32 56 52 55,
    .bit .le 59 52 120,
    .and32 60 56 59,
    .bit .ge 63 53 150,
    .and32 64 60 63,
    .bit .le 67 53 152,
    .and32 68 64 67,
    .bit .ge 71 54 150,
    .and32 72 68 71,
    .bit .le 75 54 152,
    .and32 76 72 75,
    .bit .ge 79 55 150,
    .and32 80 76 79,
    .bit .le 83 55 152,
    .and32 84 80 83,
    .bit .ge 87 56 150,
    .and32 88 84 87,
    .bit .le 91 56 152,
    .and32 92 88 91,
    .bit .ge 95 57 150,
    .and32 96 92 95,
    .bit .le 99 57 152,
    .and32 100 96 99,
    .bit .ge 103 58 150,
    .and32 104 100 103,
    .bit .le 107 58 152,
    .and32 108 104 107,
    .bit .ge 111 59 150,
    .and32 112 108 111,
    .bit .le 115 59 152,
    .and32 116 112 115,
    .bit .ge 119 60 150,
    .and32 120 116 119,
    .bit .le 123 60 152,
    .and32 124 120 123,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 174 1,
    .imm32 172 0,
    .movF 477 484,
    .movF 478 483,
    .movF 479 482,
    .movF 480 481], .next⟩,
  ⟨some 3, true, [
    .and32 130 174 124,
    .una .rcp 153 477,
    .bin .sub 155 480 47,
    .bin .mul 158 153 155,
    .bin .sub 161 479 48,
    .bin .mul 164 153 161,
    .bin .sub 167 478 49,
    .bin .mul 170 153 167,
    .bin .sub 173 158 50,
    .immF 196 0,
    .bin .max 176 173 196,
    .immF 472 4607182418800017408,
    .bin .min 179 176 472,
    .bin .sub 182 164 51,
    .bin .max 185 182 196,
    .bin .min 188 185 472,
    .bin .sub 191 170 52,
    .bin .max 194 191 196,
    .bin .min 197 194 472,
    .bin .add 200 50 179,
    .bin .sub 203 158 200,
    .bin .mul 206 477 203,
    .bin .mul 209 206 206,
    .bin .add 212 51 188,
    .bin .sub 215 164 212,
    .bin .mul 218 477 215,
    .bin .mul 221 218 218,
    .bin .add 224 209 221,
    .bin .add 227 52 197,
    .bin .sub 230 170 227,
    .bin .mul 233 477 230,
    .bin .mul 236 233 233,
    .bin .add 239 224 236,
    .bin .sub 242 472 179,
    .bin .sub 245 472 188,
    .bin .sub 248 472 197,
    .bin .mul 251 53 242,
    .bin .mul 254 245 251,
    .bin .mul 257 248 254,
    .bin .mul 260 54 242,
    .bin .mul 263 245 260,
    .bin .mul 266 197 263,
    .bin .add 269 257 266,
    .bin .mul 272 55 242,
    .bin .mul 275 188 272,
    .bin .mul 278 248 275,
    .bin .add 281 269 278,
    .bin .mul 284 56 242,
    .bin .mul 287 188 284,
    .bin .mul 290 197 287,
    .bin .add 293 281 290,
    .bin .mul 296 57 179,
    .bin .mul 299 245 296,
    .bin .mul 302 248 299,
    .bin .add 305 293 302,
    .bin .mul 308 58 179,
    .bin .mul 311 245 308,
    .bin .mul 314 197 311,
    .bin .add 317 305 314,
    .bin .mul 320 59 179,
    .bin .mul 323 188 320,
    .bin .mul 326 248 323,
    .bin .add 329 317 326,
    .bin .mul 332 60 179,
    .bin .mul 335 188 332,
    .bin .mul 338 197 335,
    .bin .add 341 329 338,
    .una .sqrt 344 239,
    .bin .add 481 341 344,
    .bin .mul 349 245 61,
    .bin .mul 352 248 349,
    .bin .mul 355 245 64,
    .bin .mul 358 197 355,
    .bin .add 361 352 358,
    .bin .mul 364 188 67,
    .bin .mul 367 248 364,
    .bin .add 370 361 367,
    .bin .mul 373 188 70,
    .bin .mul 376 197 373,
    .bin .add 379 370 376,
    .bin .mul 482 153 379,
    .bin .mul 385 242 73,
    .bin .mul 388 248 385,
    .bin .mul 391 242 76,
    .bin .mul 394 197 391,
    .bin .add 397 388 394,
    .bin .mul 400 179 79,
    .bin .mul 403 248 400,
    .bin .add 406 397 403,
    .bin .mul 409 179 82,
    .bin .mul 412 197 409,
    .bin .add 415 406 412,
    .bin .mul 483 153 415,
    .bin .mul 421 242 85,
    .bin .mul 424 245 421,
    .bin .mul 427 242 88,
    .bin .mul 430 188 427,
    .bin .add 433 424 430,
    .bin .mul 436 179 91,
    .bin .mul 439 245 436,
    .bin .add 442 433 439,
    .bin .mul 445 179 94,
    .bin .mul 448 188 445,
    .bin .add 451 442 448,
    .bin .mul 484 153 451,
    .immF 466 13830554455654793216,
    .bit .ge 133 480 466,
    .and32 134 130 133,
    .bit .le 137 480 472,
    .and32 138 134 137,
    .bit .ge 141 479 466,
    .and32 142 138 141,
    .bit .le 145 479 472,
    .and32 146 142 145,
    .bit .ge 149 478 466,
    .and32 150 146 149,
    .bit .le 153 478 472,
    .and32 154 150 153,
    .immF 470 4553139223271571456,
    .bit .ge 157 477 470,
    .and32 158 154 157,
    .bit .le 161 477 472,
    .and32 174 158 161,
    .add32 172 172 1,
    .setpR .lt 3 172 8,
    .movF 477 484,
    .movF 478 483,
    .movF 479 482,
    .movF 480 481], .bra 3 3⟩,
  ⟨some 4, false, [
    .special 171 .tid,
    .special 170 .ntid,
    .special 169 .ctaid,
    .mad32 168 169 170 171,
    .param64 45 5,
    .param64 44 4,
    .cvta 31 44,
    .madw 33 168 32 31,
    .cvta 35 45,
    .madw 37 168 4 35,
    .stF 33 0 481,
    .stF 33 8 482,
    .stF 33 16 483,
    .stF 33 24 484,
    .st32 37 0 174], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 26, 28, 86, 89, 93, 97, 102, 105, 109, 113, 118, 121, 125, 129, 134, 135, 136],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 86, 89, 93, 97, 102, 105, 109, 113, 118, 121, 125, 129, 0, 8, 0, 0, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 0, 14, 0, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 18, 19, 20, 21, 22, 23, 24, 25, 0, 27, 0, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 90, 91, 92, 94, 95, 96, 98, 99, 100, 101, 103, 104, 106, 107, 108, 110, 111, 112, 114, 115, 116, 117, 119, 120, 122, 123, 124, 126, 127, 128, 130, 131, 132, 133, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(477, (.val 3)), (480, (.val 0)), (47, (.val 4)), (479, (.val 1)), (48, (.val 5)), (478, (.val 2)), (49, (.val 6)), (50, (.val 7)), (51, (.val 8)), (52, (.val 9)), (53, (.val 10)), (54, (.val 11)), (55, (.val 12)), (56, (.val 13)), (57, (.val 14)), (58, (.val 15)), (59, (.val 16)), (60, (.val 17)), (61, (.val 86)), (64, (.val 89)), (67, (.val 93)), (70, (.val 97)), (73, (.val 102)), (76, (.val 105)), (79, (.val 109)), (82, (.val 113)), (85, (.val 118)), (88, (.val 121)), (91, (.val 125)), (94, (.val 129))], [(174, (.flg true 0)), (124, (.flg false 68719476480)), (172, (.ctr 0)), (8, .TT)], []⟩,
  ⟨[(481, (.val 0)), (482, (.val 1)), (483, (.val 2)), (484, (.val 3))], [(174, (.flg true 0))], []⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 s3 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x135 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 : ℝ)
    (ex18 : x18 = s3⁻¹)
    (ex19 : x19 = (s0 - u0))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = (s1 - u1))
    (ex22 : x22 = (x18 * x21))
    (ex23 : x23 = (s2 - u2))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x20 - u3))
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = (max x25 x26))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = (min x27 x28))
    (ex30 : x30 = (x22 - u4))
    (ex31 : x31 = (max x30 x26))
    (ex32 : x32 = (min x31 x28))
    (ex33 : x33 = (x24 - u5))
    (ex34 : x34 = (max x33 x26))
    (ex35 : x35 = (min x34 x28))
    (ex50 : x50 = (x28 - x29))
    (ex51 : x51 = (x28 - x32))
    (ex52 : x52 = (x28 - x35))
    (ex53 : x53 = (u6 * x50))
    (ex54 : x54 = (x51 * x53))
    (ex55 : x55 = (x52 * x54))
    (ex56 : x56 = (u7 * x50))
    (ex57 : x57 = (x51 * x56))
    (ex58 : x58 = (x35 * x57))
    (ex59 : x59 = (x55 + x58))
    (ex60 : x60 = (u8 * x50))
    (ex61 : x61 = (x32 * x60))
    (ex62 : x62 = (x52 * x61))
    (ex63 : x63 = (x59 + x62))
    (ex64 : x64 = (u9 * x50))
    (ex65 : x65 = (x32 * x64))
    (ex66 : x66 = (x35 * x65))
    (ex67 : x67 = (x63 + x66))
    (ex68 : x68 = (u10 * x29))
    (ex69 : x69 = (x51 * x68))
    (ex70 : x70 = (x52 * x69))
    (ex71 : x71 = (x67 + x70))
    (ex72 : x72 = (u11 * x29))
    (ex73 : x73 = (x51 * x72))
    (ex74 : x74 = (x35 * x73))
    (ex75 : x75 = (x71 + x74))
    (ex76 : x76 = (u12 * x29))
    (ex77 : x77 = (x32 * x76))
    (ex78 : x78 = (x52 * x77))
    (ex79 : x79 = (x75 + x78))
    (ex80 : x80 = (u13 * x29))
    (ex81 : x81 = (x32 * x80))
    (ex82 : x82 = (x35 * x81))
    (ex83 : x83 = (x79 + x82))
    (ex84 : x84 = √x49)
    (ex85 : x85 = (x83 + x84))
    (ex86 : x86 = (u10 - u6))
    (ex87 : x87 = (x51 * x86))
    (ex88 : x88 = (x52 * x87))
    (ex89 : x89 = (u11 - u7))
    (ex90 : x90 = (x51 * x89))
    (ex91 : x91 = (x35 * x90))
    (ex92 : x92 = (x88 + x91))
    (ex93 : x93 = (u12 - u8))
    (ex94 : x94 = (x32 * x93))
    (ex95 : x95 = (x52 * x94))
    (ex96 : x96 = (x92 + x95))
    (ex97 : x97 = (u13 - u9))
    (ex98 : x98 = (x32 * x97))
    (ex99 : x99 = (x35 * x98))
    (ex100 : x100 = (x96 + x99))
    (ex101 : x101 = (x18 * x100))
    (ex135 : x135 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (g6 : x135 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = s3⁻¹)
    (ey2 : y2 = (s0 - u0))
    (ey3 : y3 = (y1 * y2))
    (ey4 : y4 = (s1 - u1))
    (ey5 : y5 = (y1 * y4))
    (ey6 : y6 = (s2 - u2))
    (ey7 : y7 = (y1 * y6))
    (ey8 : y8 = (y3 - u3))
    (ey9 : y9 = (max y8 y0))
    (ey10 : y10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey11 : y11 = (min y9 y10))
    (ey12 : y12 = (y5 - u4))
    (ey13 : y13 = (max y12 y0))
    (ey14 : y14 = (min y13 y10))
    (ey15 : y15 = (y7 - u5))
    (ey16 : y16 = (max y15 y0))
    (ey17 : y17 = (min y16 y10))
    (ey18 : y18 = (u7 - u6))
    (ey19 : y19 = (u9 - u8))
    (ey20 : y20 = (y17 * y18))
    (ey21 : y21 = (u6 + y20))
    (ey22 : y22 = (y17 * y19))
    (ey23 : y23 = (u8 + y22))
    (ey24 : y24 = (y23 - y21))
    (ey25 : y25 = (y14 * y24))
    (ey26 : y26 = (y21 + y25))
    (ey27 : y27 = (x85 - y26))
    (ey28 : y28 = (s3 * x101))
    (ey29 : y29 = (y11 * y28))
    (ey30 : y30 = (y27 - y29))
    : y0 ≤ y30 := by
  have h6 : (0:ℝ) ≤ -1/4096 + s3 := by linear_combination g6 - ex135
  have h36 : x24 = s2*x18 - u2*x18 := by linear_combination ex24 + (x18)*ex23
  have h37 : x33 = s2*x18 - u2*x18 - u5 := by linear_combination ex33 + h36
  have h42 : x52 = 1 - x35 := by linear_combination ex52 + ex28
  have h43 : x22 = s1*x18 - u1*x18 := by linear_combination ex22 + (x18)*ex21
  have h44 : x30 = s1*x18 - u1*x18 - u4 := by linear_combination ex30 + h43
  have h49 : x51 = 1 - x32 := by linear_combination ex51 + ex28
  have h50 : x20 = s0*x18 - u0*x18 := by linear_combination ex20 + (x18)*ex19
  have h51 : x25 = s0*x18 - u0*x18 - u3 := by linear_combination ex25 + h50
  have h56 : x50 = 1 - x29 := by linear_combination ex50 + ex28
  have h57 : x53 = u6 - u6*x29 := by linear_combination ex53 + (u6)*h56
  have h58 : x54 = u6 - u6*x29 + u6*x29*x32 - u6*x32 := by linear_combination ex54 + (x53)*h49 + (1 - x32)*h57
  have h59 : x55 = u6 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 - u6*x32 + u6*x32*x35 - u6*x35 := by linear_combination ex55 + (x54)*h42 + (1 - x35)*h58
  have h60 : x56 = u7 - u7*x29 := by linear_combination ex56 + (u7)*h56
  have h61 : x57 = u7 - u7*x29 + u7*x29*x32 - u7*x32 := by linear_combination ex57 + (x56)*h49 + (1 - x32)*h60
  have h62 : x58 = u7*x29*x32*x35 - u7*x29*x35 - u7*x32*x35 + u7*x35 := by linear_combination ex58 + (x35)*h61
  have h63 : x59 = u6 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 - u6*x32 + u6*x32*x35 - u6*x35 + u7*x29*x32*x35 - u7*x29*x35 - u7*x32*x35 + u7*x35 := by linear_combination ex59 + h59 + h62
  have h64 : x60 = u8 - u8*x29 := by linear_combination ex60 + (u8)*h56
  have h65 : x61 = -u8*x29*x32 + u8*x32 := by linear_combination ex61 + (x32)*h64
  have h66 : x62 = -u8*x29*x32 + u8*x29*x32*x35 + u8*x32 - u8*x32*x35 := by linear_combination ex62 + (x61)*h42 + (1 - x35)*h65
  have h67 : x63 = u6 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 - u6*x32 + u6*x32*x35 - u6*x35 + u7*x29*x32*x35 - u7*x29*x35 - u7*x32*x35 + u7*x35 - u8*x29*x32 + u8*x29*x32*x35 + u8*x32 - u8*x32*x35 := by linear_combination ex63 + h63 + h66
  have h68 : x64 = u9 - u9*x29 := by linear_combination ex64 + (u9)*h56
  have h69 : x65 = -u9*x29*x32 + u9*x32 := by linear_combination ex65 + (x32)*h68
  have h70 : x66 = -u9*x29*x32*x35 + u9*x32*x35 := by linear_combination ex66 + (x35)*h69
  have h71 : x67 = u6 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 - u6*x32 + u6*x32*x35 - u6*x35 + u7*x29*x32*x35 - u7*x29*x35 - u7*x32*x35 + u7*x35 - u8*x29*x32 + u8*x29*x32*x35 + u8*x32 - u8*x32*x35 - u9*x29*x32*x35 + u9*x32*x35 := by linear_combination ex67 + h67 + h70
  have h72 : x69 = u10*x29 - u10*x29*x32 := by linear_combination ex69 + (x68)*h49 + (1 - x32)*ex68
  have h73 : x70 = u10*x29 - u10*x29*x32 + u10*x29*x32*x35 - u10*x29*x35 := by linear_combination ex70 + (x69)*h42 + (1 - x35)*h72
  have h74 : x71 = u10*x29 - u10*x29*x32 + u10*x29*x32*x35 - u10*x29*x35 + u6 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 - u6*x32 + u6*x32*x35 - u6*x35 + u7*x29*x32*x35 - u7*x29*x35 - u7*x32*x35 + u7*x35 - u8*x29*x32 + u8*x29*x32*x35 + u8*x32 - u8*x32*x35 - u9*x29*x32*x35 + u9*x32*x35 := by linear_combination ex71 + h71 + h73
  have h75 : x73 = u11*x29 - u11*x29*x32 := by linear_combination ex73 + (x72)*h49 + (1 - x32)*ex72
  have h76 : x74 = -u11*x29*x32*x35 + u11*x29*x35 := by linear_combination ex74 + (x35)*h75
  have h77 : x75 = u10*x29 - u10*x29*x32 + u10*x29*x32*x35 - u10*x29*x35 - u11*x29*x32*x35 + u11*x29*x35 + u6 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 - u6*x32 + u6*x32*x35 - u6*x35 + u7*x29*x32*x35 - u7*x29*x35 - u7*x32*x35 + u7*x35 - u8*x29*x32 + u8*x29*x32*x35 + u8*x32 - u8*x32*x35 - u9*x29*x32*x35 + u9*x32*x35 := by linear_combination ex75 + h74 + h76
  have h78 : x77 = u12*x29*x32 := by linear_combination ex77 + (x32)*ex76
  have h79 : x78 = u12*x29*x32 - u12*x29*x32*x35 := by linear_combination ex78 + (x77)*h42 + (1 - x35)*h78
  have h80 : x79 = u10*x29 - u10*x29*x32 + u10*x29*x32*x35 - u10*x29*x35 - u11*x29*x32*x35 + u11*x29*x35 + u12*x29*x32 - u12*x29*x32*x35 + u6 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 - u6*x32 + u6*x32*x35 - u6*x35 + u7*x29*x32*x35 - u7*x29*x35 - u7*x32*x35 + u7*x35 - u8*x29*x32 + u8*x29*x32*x35 + u8*x32 - u8*x32*x35 - u9*x29*x32*x35 + u9*x32*x35 := by linear_combination ex79 + h77 + h79
  have h81 : x81 = u13*x29*x32 := by linear_combination ex81 + (x32)*ex80
  have h82 : x82 = u13*x29*x32*x35 := by linear_combination ex82 + (x35)*h81
  have h83 : x83 = u10*x29 - u10*x29*x32 + u10*x29*x32*x35 - u10*x29*x35 - u11*x29*x32*x35 + u11*x29*x35 + u12*x29*x32 - u12*x29*x32*x35 + u13*x29*x32*x35 + u6 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 - u6*x32 + u6*x32*x35 - u6*x35 + u7*x29*x32*x35 - u7*x29*x35 - u7*x32*x35 + u7*x35 - u8*x29*x32 + u8*x29*x32*x35 + u8*x32 - u8*x32*x35 - u9*x29*x32*x35 + u9*x32*x35 := by linear_combination ex83 + h80 + h82
  have h95 : x85 = u10*x29 - u10*x29*x32 + u10*x29*x32*x35 - u10*x29*x35 - u11*x29*x32*x35 + u11*x29*x35 + u12*x29*x32 - u12*x29*x32*x35 + u13*x29*x32*x35 + u6 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 - u6*x32 + u6*x32*x35 - u6*x35 + u7*x29*x32*x35 - u7*x29*x35 - u7*x32*x35 + u7*x35 - u8*x29*x32 + u8*x29*x32*x35 + u8*x32 - u8*x32*x35 - u9*x29*x32*x35 + u9*x32*x35 + x84 := by linear_combination ex85 + h83
  have h96 : y1 = x18 := ey1.trans ((congrArg Inv.inv (rfl : s3 = s3)).trans ex18.symm)
  have h97 : y7 = s2*x18 - u2*x18 := by linear_combination ey7 + (y6)*h96 + (x18)*ey6
  have h98 : y15 = s2*x18 - u2*x18 - u5 := by linear_combination ey15 + h97
  have h99 : y15 = x33 := by linear_combination h98 - h37
  have h100 : y0 = x26 := by linear_combination ey0 - ex26
  have h101 : y16 = x34 := ey16.trans ((congrArg₂ max h99 h100).trans ex34.symm)
  have h102 : y10 = x28 := by linear_combination ey10 - ex28
  have h103 : y17 = x35 := ey17.trans ((congrArg₂ min h101 h102).trans ex35.symm)
  have h104 : y20 = -u6*x35 + u7*x35 := by linear_combination ey20 + (y18)*h103 + (x35)*ey18
  have h105 : y21 = u6 - u6*x35 + u7*x35 := by linear_combination ey21 + h104
  have h106 : y5 = s1*x18 - u1*x18 := by linear_combination ey5 + (y4)*h96 + (x18)*ey4
  have h107 : y12 = s1*x18 - u1*x18 - u4 := by linear_combination ey12 + h106
  have h108 : y12 = x30 := by linear_combination h107 - h44
  have h109 : y13 = x31 := ey13.trans ((congrArg₂ max h108 h100).trans ex31.symm)
  have h110 : y14 = x32 := ey14.trans ((congrArg₂ min h109 h102).trans ex32.symm)
  have h111 : y22 = -u8*x35 + u9*x35 := by linear_combination ey22 + (y19)*h103 + (x35)*ey19
  have h112 : y23 = u8 - u8*x35 + u9*x35 := by linear_combination ey23 + h111
  have h113 : y24 = -u6 + u6*x35 - u7*x35 + u8 - u8*x35 + u9*x35 := by linear_combination ey24 + h112 - h105
  have h114 : y25 = -u6*x32 + u6*x32*x35 - u7*x32*x35 + u8*x32 - u8*x32*x35 + u9*x32*x35 := by linear_combination ey25 + (y24)*h110 + (x32)*h113
  have h115 : y26 = u6 - u6*x32 + u6*x32*x35 - u6*x35 - u7*x32*x35 + u7*x35 + u8*x32 - u8*x32*x35 + u9*x32*x35 := by linear_combination ey26 + h105 + h114
  have h116 : y27 = u10*x29 - u10*x29*x32 + u10*x29*x32*x35 - u10*x29*x35 - u11*x29*x32*x35 + u11*x29*x35 + u12*x29*x32 - u12*x29*x32*x35 + u13*x29*x32*x35 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 + u7*x29*x32*x35 - u7*x29*x35 - u8*x29*x32 + u8*x29*x32*x35 - u9*x29*x32*x35 + x84 := by linear_combination ey27 + h95 - h115
  have h117 : y3 = s0*x18 - u0*x18 := by linear_combination ey3 + (y2)*h96 + (x18)*ey2
  have h118 : y8 = s0*x18 - u0*x18 - u3 := by linear_combination ey8 + h117
  have h119 : y8 = x25 := by linear_combination h118 - h51
  have h120 : y9 = x27 := ey9.trans ((congrArg₂ max h119 h100).trans ex27.symm)
  have h121 : y11 = x29 := ey11.trans ((congrArg₂ min h120 h102).trans ex29.symm)
  have h122 : x87 = u10 - u10*x32 - u6 + u6*x32 := by linear_combination ex87 + (x86)*h49 + (1 - x32)*ex86
  have h123 : x88 = u10 - u10*x32 + u10*x32*x35 - u10*x35 - u6 + u6*x32 - u6*x32*x35 + u6*x35 := by linear_combination ex88 + (x87)*h42 + (1 - x35)*h122
  have h124 : x90 = u11 - u11*x32 - u7 + u7*x32 := by linear_combination ex90 + (x89)*h49 + (1 - x32)*ex89
  have h125 : x91 = -u11*x32*x35 + u11*x35 + u7*x32*x35 - u7*x35 := by linear_combination ex91 + (x35)*h124
  have h126 : x92 = u10 - u10*x32 + u10*x32*x35 - u10*x35 - u11*x32*x35 + u11*x35 - u6 + u6*x32 - u6*x32*x35 + u6*x35 + u7*x32*x35 - u7*x35 := by linear_combination ex92 + h123 + h125
  have h127 : x94 = u12*x32 - u8*x32 := by linear_combination ex94 + (x32)*ex93
  have h128 : x95 = u12*x32 - u12*x32*x35 - u8*x32 + u8*x32*x35 := by linear_combination ex95 + (x94)*h42 + (1 - x35)*h127
  have h129 : x96 = u10 - u10*x32 + u10*x32*x35 - u10*x35 - u11*x32*x35 + u11*x35 + u12*x32 - u12*x32*x35 - u6 + u6*x32 - u6*x32*x35 + u6*x35 + u7*x32*x35 - u7*x35 - u8*x32 + u8*x32*x35 := by linear_combination ex96 + h126 + h128
  have h130 : x98 = u13*x32 - u9*x32 := by linear_combination ex98 + (x32)*ex97
  have h131 : x99 = u13*x32*x35 - u9*x32*x35 := by linear_combination ex99 + (x35)*h130
  have h132 : x100 = u10 - u10*x32 + u10*x32*x35 - u10*x35 - u11*x32*x35 + u11*x35 + u12*x32 - u12*x32*x35 + u13*x32*x35 - u6 + u6*x32 - u6*x32*x35 + u6*x35 + u7*x32*x35 - u7*x35 - u8*x32 + u8*x32*x35 - u9*x32*x35 := by linear_combination ex100 + h129 + h131
  have h133 : x101 = u10*x18 - u10*x18*x32 + u10*x18*x32*x35 - u10*x18*x35 - u11*x18*x32*x35 + u11*x18*x35 + u12*x18*x32 - u12*x18*x32*x35 + u13*x18*x32*x35 - u6*x18 + u6*x18*x32 - u6*x18*x32*x35 + u6*x18*x35 + u7*x18*x32*x35 - u7*x18*x35 - u8*x18*x32 + u8*x18*x32*x35 - u9*x18*x32*x35 := by linear_combination ex101 + (x18)*h132
  have h134 : y28 = s3*u10*x18 - s3*u10*x18*x32 + s3*u10*x18*x32*x35 - s3*u10*x18*x35 - s3*u11*x18*x32*x35 + s3*u11*x18*x35 + s3*u12*x18*x32 - s3*u12*x18*x32*x35 + s3*u13*x18*x32*x35 - s3*u6*x18 + s3*u6*x18*x32 - s3*u6*x18*x32*x35 + s3*u6*x18*x35 + s3*u7*x18*x32*x35 - s3*u7*x18*x35 - s3*u8*x18*x32 + s3*u8*x18*x32*x35 - s3*u9*x18*x32*x35 := by linear_combination ey28 + (s3)*h133
  have h135 : y29 = s3*u10*x18*x29 - s3*u10*x18*x29*x32 + s3*u10*x18*x29*x32*x35 - s3*u10*x18*x29*x35 - s3*u11*x18*x29*x32*x35 + s3*u11*x18*x29*x35 + s3*u12*x18*x29*x32 - s3*u12*x18*x29*x32*x35 + s3*u13*x18*x29*x32*x35 - s3*u6*x18*x29 + s3*u6*x18*x29*x32 - s3*u6*x18*x29*x32*x35 + s3*u6*x18*x29*x35 + s3*u7*x18*x29*x32*x35 - s3*u7*x18*x29*x35 - s3*u8*x18*x29*x32 + s3*u8*x18*x29*x32*x35 - s3*u9*x18*x29*x32*x35 := by linear_combination ey29 + (y28)*h121 + (x29)*h134
  have h136 : y30 = -s3*u10*x18*x29 + s3*u10*x18*x29*x32 - s3*u10*x18*x29*x32*x35 + s3*u10*x18*x29*x35 + s3*u11*x18*x29*x32*x35 - s3*u11*x18*x29*x35 - s3*u12*x18*x29*x32 + s3*u12*x18*x29*x32*x35 - s3*u13*x18*x29*x32*x35 + s3*u6*x18*x29 - s3*u6*x18*x29*x32 + s3*u6*x18*x29*x32*x35 - s3*u6*x18*x29*x35 - s3*u7*x18*x29*x32*x35 + s3*u7*x18*x29*x35 + s3*u8*x18*x29*x32 - s3*u8*x18*x29*x32*x35 + s3*u9*x18*x29*x32*x35 + u10*x29 - u10*x29*x32 + u10*x29*x32*x35 - u10*x29*x35 - u11*x29*x32*x35 + u11*x29*x35 + u12*x29*x32 - u12*x29*x32*x35 + u13*x29*x32*x35 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 + u7*x29*x32*x35 - u7*x29*x35 - u8*x29*x32 + u8*x29*x32*x35 - u9*x29*x32*x35 + x84 := by linear_combination ey30 + h116 - h135
  have h137 : (0:ℝ) < s3 := by linear_combination h6
  have h138 : (s3)*x18 = 1 := by linear_combination (rcp_rel ex18 h137.ne')
  have h154 : (0:ℝ) ≤ x84 := sqrt_nonneg' ex84
  have h155 : (0:ℝ) ≤ s3*x84 := by linear_combination (mul_nonneg h137.le h154)
  have h156 : (0:ℝ) ≤ -s3*u10*x18*x29 + s3*u10*x18*x29*x32 - s3*u10*x18*x29*x32*x35 + s3*u10*x18*x29*x35 + s3*u11*x18*x29*x32*x35 - s3*u11*x18*x29*x35 - s3*u12*x18*x29*x32 + s3*u12*x18*x29*x32*x35 - s3*u13*x18*x29*x32*x35 + s3*u6*x18*x29 - s3*u6*x18*x29*x32 + s3*u6*x18*x29*x32*x35 - s3*u6*x18*x29*x35 - s3*u7*x18*x29*x32*x35 + s3*u7*x18*x29*x35 + s3*u8*x18*x29*x32 - s3*u8*x18*x29*x32*x35 + s3*u9*x18*x29*x32*x35 + u10*x29 - u10*x29*x32 + u10*x29*x32*x35 - u10*x29*x35 - u11*x29*x32*x35 + u11*x29*x35 + u12*x29*x32 - u12*x29*x32*x35 + u13*x29*x32*x35 - u6*x29 + u6*x29*x32 - u6*x29*x32*x35 + u6*x29*x35 + u7*x29*x32*x35 - u7*x29*x35 - u8*x29*x32 + u8*x29*x32*x35 - u9*x29*x32*x35 + x84 := nonneg_of_mul (pow_pos h137 1) (by linear_combination h155 + (-((-s3*u10*x29 + s3*u10*x29*x32 - s3*u10*x29*x32*x35 + s3*u10*x29*x35 + s3*u11*x29*x32*x35 - s3*u11*x29*x35 - s3*u12*x29*x32 + s3*u12*x29*x32*x35 - s3*u13*x29*x32*x35 + s3*u6*x29 - s3*u6*x29*x32 + s3*u6*x29*x32*x35 - s3*u6*x29*x35 - s3*u7*x29*x32*x35 + s3*u7*x29*x35 + s3*u8*x29*x32 - s3*u8*x29*x32*x35 + s3*u9*x29*x32*x35)*(s3)^(0:ℕ)*(((s3)*x18)^(0:ℕ))))*h138)
  have h157 : y0 ≤ y30 := by linear_combination h156 + ey0 - h136
  exact h157

/-- nonnegative exterior increment -/
def Fact0 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (((n 0) - (((u 6) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 7) - (u 6)))) + ((min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ)) * (((u 8) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 9) - (u 8)))) - ((u 6) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 7) - (u 6)))))))) - ((min (max (((s 3)⁻¹ * ((s 0) - (u 0))) - (u 3)) (0:ℝ)) (1:ℝ)) * ((s 3) * (n 1))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.input wf s u 9 13 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 135) (0:ℝ) _ _ _ _ _ _ _ _ _ (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 18 (.una .rcp 3) rfl rfl) (Graph.row wf s u 1 19 (.bin .sub 0 4) rfl rfl) (Graph.row wf s u 2 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 3 21 (.bin .sub 1 5) rfl rfl) (Graph.row wf s u 4 22 (.bin .mul 18 21) rfl rfl) (Graph.row wf s u 5 23 (.bin .sub 2 6) rfl rfl) (Graph.row wf s u 6 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 7 25 (.bin .sub 20 7) rfl rfl) (Graph.row wf s u 8 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 27 (.bin .max 25 26) rfl rfl) (Graph.row wf s u 10 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 11 29 (.bin .min 27 28) rfl rfl) (Graph.row wf s u 12 30 (.bin .sub 22 8) rfl rfl) (Graph.row wf s u 13 31 (.bin .max 30 26) rfl rfl) (Graph.row wf s u 14 32 (.bin .min 31 28) rfl rfl) (Graph.row wf s u 15 33 (.bin .sub 24 9) rfl rfl) (Graph.row wf s u 16 34 (.bin .max 33 26) rfl rfl) (Graph.row wf s u 17 35 (.bin .min 34 28) rfl rfl) (Graph.row wf s u 32 50 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 33 51 (.bin .sub 28 32) rfl rfl) (Graph.row wf s u 34 52 (.bin .sub 28 35) rfl rfl) (Graph.row wf s u 35 53 (.bin .mul 10 50) rfl rfl) (Graph.row wf s u 36 54 (.bin .mul 51 53) rfl rfl) (Graph.row wf s u 37 55 (.bin .mul 52 54) rfl rfl) (Graph.row wf s u 38 56 (.bin .mul 11 50) rfl rfl) (Graph.row wf s u 39 57 (.bin .mul 51 56) rfl rfl) (Graph.row wf s u 40 58 (.bin .mul 35 57) rfl rfl) (Graph.row wf s u 41 59 (.bin .add 55 58) rfl rfl) (Graph.row wf s u 42 60 (.bin .mul 12 50) rfl rfl) (Graph.row wf s u 43 61 (.bin .mul 32 60) rfl rfl) (Graph.row wf s u 44 62 (.bin .mul 52 61) rfl rfl) (Graph.row wf s u 45 63 (.bin .add 59 62) rfl rfl) (Graph.row wf s u 46 64 (.bin .mul 13 50) rfl rfl) (Graph.row wf s u 47 65 (.bin .mul 32 64) rfl rfl) (Graph.row wf s u 48 66 (.bin .mul 35 65) rfl rfl) (Graph.row wf s u 49 67 (.bin .add 63 66) rfl rfl) (Graph.row wf s u 50 68 (.bin .mul 14 29) rfl rfl) (Graph.row wf s u 51 69 (.bin .mul 51 68) rfl rfl) (Graph.row wf s u 52 70 (.bin .mul 52 69) rfl rfl) (Graph.row wf s u 53 71 (.bin .add 67 70) rfl rfl) (Graph.row wf s u 54 72 (.bin .mul 15 29) rfl rfl) (Graph.row wf s u 55 73 (.bin .mul 51 72) rfl rfl) (Graph.row wf s u 56 74 (.bin .mul 35 73) rfl rfl) (Graph.row wf s u 57 75 (.bin .add 71 74) rfl rfl) (Graph.row wf s u 58 76 (.bin .mul 16 29) rfl rfl) (Graph.row wf s u 59 77 (.bin .mul 32 76) rfl rfl) (Graph.row wf s u 60 78 (.bin .mul 52 77) rfl rfl) (Graph.row wf s u 61 79 (.bin .add 75 78) rfl rfl) (Graph.row wf s u 62 80 (.bin .mul 17 29) rfl rfl) (Graph.row wf s u 63 81 (.bin .mul 32 80) rfl rfl) (Graph.row wf s u 64 82 (.bin .mul 35 81) rfl rfl) (Graph.row wf s u 65 83 (.bin .add 79 82) rfl rfl) (Graph.row wf s u 66 84 (.una .sqrt 49) rfl rfl) (Graph.row wf s u 67 85 (.bin .add 83 84) rfl rfl) (Graph.row wf s u 68 86 (.bin .sub 14 10) rfl rfl) (Graph.row wf s u 69 87 (.bin .mul 51 86) rfl rfl) (Graph.row wf s u 70 88 (.bin .mul 52 87) rfl rfl) (Graph.row wf s u 71 89 (.bin .sub 15 11) rfl rfl) (Graph.row wf s u 72 90 (.bin .mul 51 89) rfl rfl) (Graph.row wf s u 73 91 (.bin .mul 35 90) rfl rfl) (Graph.row wf s u 74 92 (.bin .add 88 91) rfl rfl) (Graph.row wf s u 75 93 (.bin .sub 16 12) rfl rfl) (Graph.row wf s u 76 94 (.bin .mul 32 93) rfl rfl) (Graph.row wf s u 77 95 (.bin .mul 52 94) rfl rfl) (Graph.row wf s u 78 96 (.bin .add 92 95) rfl rfl) (Graph.row wf s u 79 97 (.bin .sub 17 13) rfl rfl) (Graph.row wf s u 80 98 (.bin .mul 32 97) rfl rfl) (Graph.row wf s u 81 99 (.bin .mul 35 98) rfl rfl) (Graph.row wf s u 82 100 (.bin .add 96 99) rfl rfl) (Graph.row wf s u 83 101 (.bin .mul 18 100) rfl rfl) (Graph.row wf s u 117 135 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (h.get 6 ⟨.ge, 3, 135⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 s2 s3 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x135 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 : ℝ)
    (ex18 : x18 = s3⁻¹)
    (ex19 : x19 = (s0 - u0))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = (s1 - u1))
    (ex22 : x22 = (x18 * x21))
    (ex23 : x23 = (s2 - u2))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x20 - u3))
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = (max x25 x26))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = (min x27 x28))
    (ex30 : x30 = (x22 - u4))
    (ex31 : x31 = (max x30 x26))
    (ex32 : x32 = (min x31 x28))
    (ex33 : x33 = (x24 - u5))
    (ex34 : x34 = (max x33 x26))
    (ex35 : x35 = (min x34 x28))
    (ex36 : x36 = (u3 + x29))
    (ex37 : x37 = (x20 - x36))
    (ex38 : x38 = (s3 * x37))
    (ex39 : x39 = (x38 * x38))
    (ex40 : x40 = (u4 + x32))
    (ex41 : x41 = (x22 - x40))
    (ex42 : x42 = (s3 * x41))
    (ex43 : x43 = (x42 * x42))
    (ex44 : x44 = (x39 + x43))
    (ex45 : x45 = (u5 + x35))
    (ex46 : x46 = (x24 - x45))
    (ex47 : x47 = (s3 * x46))
    (ex48 : x48 = (x47 * x47))
    (ex49 : x49 = (x44 + x48))
    (ex50 : x50 = (x28 - x29))
    (ex51 : x51 = (x28 - x32))
    (ex52 : x52 = (x28 - x35))
    (ex53 : x53 = (u6 * x50))
    (ex54 : x54 = (x51 * x53))
    (ex55 : x55 = (x52 * x54))
    (ex56 : x56 = (u7 * x50))
    (ex57 : x57 = (x51 * x56))
    (ex58 : x58 = (x35 * x57))
    (ex59 : x59 = (x55 + x58))
    (ex60 : x60 = (u8 * x50))
    (ex61 : x61 = (x32 * x60))
    (ex62 : x62 = (x52 * x61))
    (ex63 : x63 = (x59 + x62))
    (ex64 : x64 = (u9 * x50))
    (ex65 : x65 = (x32 * x64))
    (ex66 : x66 = (x35 * x65))
    (ex67 : x67 = (x63 + x66))
    (ex68 : x68 = (u10 * x29))
    (ex69 : x69 = (x51 * x68))
    (ex70 : x70 = (x52 * x69))
    (ex71 : x71 = (x67 + x70))
    (ex72 : x72 = (u11 * x29))
    (ex73 : x73 = (x51 * x72))
    (ex74 : x74 = (x35 * x73))
    (ex75 : x75 = (x71 + x74))
    (ex76 : x76 = (u12 * x29))
    (ex77 : x77 = (x32 * x76))
    (ex78 : x78 = (x52 * x77))
    (ex79 : x79 = (x75 + x78))
    (ex80 : x80 = (u13 * x29))
    (ex81 : x81 = (x32 * x80))
    (ex82 : x82 = (x35 * x81))
    (ex83 : x83 = (x79 + x82))
    (ex84 : x84 = √x49)
    (ex85 : x85 = (x83 + x84))
    (ex86 : x86 = (u10 - u6))
    (ex87 : x87 = (x51 * x86))
    (ex88 : x88 = (x52 * x87))
    (ex89 : x89 = (u11 - u7))
    (ex90 : x90 = (x51 * x89))
    (ex91 : x91 = (x35 * x90))
    (ex92 : x92 = (x88 + x91))
    (ex93 : x93 = (u12 - u8))
    (ex94 : x94 = (x32 * x93))
    (ex95 : x95 = (x52 * x94))
    (ex96 : x96 = (x92 + x95))
    (ex97 : x97 = (u13 - u9))
    (ex98 : x98 = (x32 * x97))
    (ex99 : x99 = (x35 * x98))
    (ex100 : x100 = (x96 + x99))
    (ex101 : x101 = (x18 * x100))
    (ex135 : x135 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (g6 : x135 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = s3⁻¹)
    (ey1 : y1 = (s0 - u0))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s1 - u1))
    (ey4 : y4 = (y0 * y3))
    (ey5 : y5 = (s2 - u2))
    (ey6 : y6 = (y0 * y5))
    (ey7 : y7 = (y2 - u3))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9 : y9 = (max y7 y8))
    (ey10 : y10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey11 : y11 = (min y9 y10))
    (ey12 : y12 = (y4 - u4))
    (ey13 : y13 = (max y12 y8))
    (ey14 : y14 = (min y13 y10))
    (ey15 : y15 = (y6 - u5))
    (ey16 : y16 = (max y15 y8))
    (ey17 : y17 = (min y16 y10))
    (ey18 : y18 = (u7 - u6))
    (ey19 : y19 = (u9 - u8))
    (ey20 : y20 = (y17 * y18))
    (ey21 : y21 = (u6 + y20))
    (ey22 : y22 = (y17 * y19))
    (ey23 : y23 = (u8 + y22))
    (ey24 : y24 = (y23 - y21))
    (ey25 : y25 = (y14 * y24))
    (ey26 : y26 = (y21 + y25))
    (ey27 : y27 = (x85 - y26))
    (ey28 : y28 = (s3 * x101))
    (ey29 : y29 = (y11 * y28))
    (ey30 : y30 = (y27 - y29))
    (ey31 : y31 = (y30 * y30))
    (ey32 : y32 = (u3 + y11))
    (ey33 : y33 = (y2 - y32))
    (ey34 : y34 = (s3 * y33))
    (ey35 : y35 = (y34 * y34))
    (ey36 : y36 = (u4 + y14))
    (ey37 : y37 = (y4 - y36))
    (ey38 : y38 = (s3 * y37))
    (ey39 : y39 = (y38 * y38))
    (ey40 : y40 = (y35 + y39))
    (ey41 : y41 = (u5 + y17))
    (ey42 : y42 = (y6 - y41))
    (ey43 : y43 = (s3 * y42))
    (ey44 : y44 = (y43 * y43))
    (ey45 : y45 = (y40 + y44))
    : y31 = y45 := by
  have h6 : (0:ℝ) ≤ -1/4096 + s3 := by linear_combination g6 - ex135
  have h36 : x20 = s0*x18 - u0*x18 := by linear_combination ex20 + (x18)*ex19
  have h37 : x25 = s0*x18 - u0*x18 - u3 := by linear_combination ex25 + h36
  have h42 : x50 = 1 - x29 := by linear_combination ex50 + ex28
  have h43 : x22 = s1*x18 - u1*x18 := by linear_combination ex22 + (x18)*ex21
  have h44 : x30 = s1*x18 - u1*x18 - u4 := by linear_combination ex30 + h43
  have h49 : x51 = 1 - x32 := by linear_combination ex51 + ex28
  have h50 : x24 = s2*x18 - u2*x18 := by linear_combination ex24 + (x18)*ex23
  have h51 : x33 = s2*x18 - u2*x18 - u5 := by linear_combination ex33 + h50
  have h56 : x52 = 1 - x35 := by linear_combination ex52 + ex28
  have h60 : x56 = u7 - u7*x29 := by linear_combination ex56 + (u7)*h42
  have h61 : x57 = u7 - u7*x29 + u7*x29*x32 - u7*x32 := by linear_combination ex57 + (x56)*h49 + (1 - x32)*h60
  have h62 : x58 = u7*x29*x32*x35 - u7*x29*x35 - u7*x32*x35 + u7*x35 := by linear_combination ex58 + (x35)*h61
  have h68 : x64 = u9 - u9*x29 := by linear_combination ex64 + (u9)*h42
  have h69 : x65 = -u9*x29*x32 + u9*x32 := by linear_combination ex65 + (x32)*h68
  have h70 : x66 = -u9*x29*x32*x35 + u9*x32*x35 := by linear_combination ex66 + (x35)*h69
  have h84 : x37 = s0*x18 - u0*x18 - u3 - x29 := by linear_combination ex37 + h36 - ex36
  have h85 : x38 = s0*s3*x18 - s3*u0*x18 - s3*u3 - s3*x29 := by linear_combination ex38 + (s3)*h84
  have h86 : x39 = -2*s0*s3^(2:ℕ)*u0*x18^(2:ℕ) - 2*s0*s3^(2:ℕ)*u3*x18 - 2*s0*s3^(2:ℕ)*x18*x29 + s0^(2:ℕ)*s3^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u0*u3*x18 + 2*s3^(2:ℕ)*u0*x18*x29 + s3^(2:ℕ)*u0^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u3*x29 + s3^(2:ℕ)*u3^(2:ℕ) + s3^(2:ℕ)*x29^(2:ℕ) := by linear_combination ex39 + (x38)*h85 + (s0*s3*x18 - s3*u0*x18 - s3*u3 - s3*x29)*h85
  have h87 : x41 = s1*x18 - u1*x18 - u4 - x32 := by linear_combination ex41 + h43 - ex40
  have h88 : x42 = s1*s3*x18 - s3*u1*x18 - s3*u4 - s3*x32 := by linear_combination ex42 + (s3)*h87
  have h89 : x43 = -2*s1*s3^(2:ℕ)*u1*x18^(2:ℕ) - 2*s1*s3^(2:ℕ)*u4*x18 - 2*s1*s3^(2:ℕ)*x18*x32 + s1^(2:ℕ)*s3^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u1*u4*x18 + 2*s3^(2:ℕ)*u1*x18*x32 + s3^(2:ℕ)*u1^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u4*x32 + s3^(2:ℕ)*u4^(2:ℕ) + s3^(2:ℕ)*x32^(2:ℕ) := by linear_combination ex43 + (x42)*h88 + (s1*s3*x18 - s3*u1*x18 - s3*u4 - s3*x32)*h88
  have h90 : x44 = -2*s0*s3^(2:ℕ)*u0*x18^(2:ℕ) - 2*s0*s3^(2:ℕ)*u3*x18 - 2*s0*s3^(2:ℕ)*x18*x29 + s0^(2:ℕ)*s3^(2:ℕ)*x18^(2:ℕ) - 2*s1*s3^(2:ℕ)*u1*x18^(2:ℕ) - 2*s1*s3^(2:ℕ)*u4*x18 - 2*s1*s3^(2:ℕ)*x18*x32 + s1^(2:ℕ)*s3^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u0*u3*x18 + 2*s3^(2:ℕ)*u0*x18*x29 + s3^(2:ℕ)*u0^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u1*u4*x18 + 2*s3^(2:ℕ)*u1*x18*x32 + s3^(2:ℕ)*u1^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u3*x29 + s3^(2:ℕ)*u3^(2:ℕ) + 2*s3^(2:ℕ)*u4*x32 + s3^(2:ℕ)*u4^(2:ℕ) + s3^(2:ℕ)*x29^(2:ℕ) + s3^(2:ℕ)*x32^(2:ℕ) := by linear_combination ex44 + h86 + h89
  have h91 : x46 = s2*x18 - u2*x18 - u5 - x35 := by linear_combination ex46 + h50 - ex45
  have h92 : x47 = s2*s3*x18 - s3*u2*x18 - s3*u5 - s3*x35 := by linear_combination ex47 + (s3)*h91
  have h93 : x48 = -2*s2*s3^(2:ℕ)*u2*x18^(2:ℕ) - 2*s2*s3^(2:ℕ)*u5*x18 - 2*s2*s3^(2:ℕ)*x18*x35 + s2^(2:ℕ)*s3^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u2*u5*x18 + 2*s3^(2:ℕ)*u2*x18*x35 + s3^(2:ℕ)*u2^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u5*x35 + s3^(2:ℕ)*u5^(2:ℕ) + s3^(2:ℕ)*x35^(2:ℕ) := by linear_combination ex48 + (x47)*h92 + (s2*s3*x18 - s3*u2*x18 - s3*u5 - s3*x35)*h92
  have h108 : y0 = x18 := ey0.trans ((congrArg Inv.inv (rfl : s3 = s3)).trans ex18.symm)
  have h109 : y6 = s2*x18 - u2*x18 := by linear_combination ey6 + (y5)*h108 + (x18)*ey5
  have h110 : y15 = s2*x18 - u2*x18 - u5 := by linear_combination ey15 + h109
  have h111 : y15 = x33 := by linear_combination h110 - h51
  have h112 : y8 = x26 := by linear_combination ey8 - ex26
  have h113 : y16 = x34 := ey16.trans ((congrArg₂ max h111 h112).trans ex34.symm)
  have h114 : y10 = x28 := by linear_combination ey10 - ex28
  have h115 : y17 = x35 := ey17.trans ((congrArg₂ min h113 h114).trans ex35.symm)
  have h121 : y4 = s1*x18 - u1*x18 := by linear_combination ey4 + (y3)*h108 + (x18)*ey3
  have h122 : y12 = s1*x18 - u1*x18 - u4 := by linear_combination ey12 + h121
  have h123 : y12 = x30 := by linear_combination h122 - h44
  have h124 : y13 = x31 := ey13.trans ((congrArg₂ max h123 h112).trans ex31.symm)
  have h125 : y14 = x32 := ey14.trans ((congrArg₂ min h124 h114).trans ex32.symm)
  have h129 : y2 = s0*x18 - u0*x18 := by linear_combination ey2 + (y1)*h108 + (x18)*ey1
  have h130 : y7 = s0*x18 - u0*x18 - u3 := by linear_combination ey7 + h129
  have h131 : y7 = x25 := by linear_combination h130 - h37
  have h132 : y9 = x27 := ey9.trans ((congrArg₂ max h131 h112).trans ex27.symm)
  have h133 : y11 = x29 := ey11.trans ((congrArg₂ min h132 h114).trans ex29.symm)
  have h138 : y32 = u3 + x29 := by linear_combination ey32 + h133
  have h139 : y33 = s0*x18 - u0*x18 - u3 - x29 := by linear_combination ey33 + h129 - h138
  have h140 : y34 = s0*s3*x18 - s3*u0*x18 - s3*u3 - s3*x29 := by linear_combination ey34 + (s3)*h139
  have h141 : y35 = -2*s0*s3^(2:ℕ)*u0*x18^(2:ℕ) - 2*s0*s3^(2:ℕ)*u3*x18 - 2*s0*s3^(2:ℕ)*x18*x29 + s0^(2:ℕ)*s3^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u0*u3*x18 + 2*s3^(2:ℕ)*u0*x18*x29 + s3^(2:ℕ)*u0^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u3*x29 + s3^(2:ℕ)*u3^(2:ℕ) + s3^(2:ℕ)*x29^(2:ℕ) := by linear_combination ey35 + (y34)*h140 + (s0*s3*x18 - s3*u0*x18 - s3*u3 - s3*x29)*h140
  have h142 : y36 = u4 + x32 := by linear_combination ey36 + h125
  have h143 : y37 = s1*x18 - u1*x18 - u4 - x32 := by linear_combination ey37 + h121 - h142
  have h144 : y38 = s1*s3*x18 - s3*u1*x18 - s3*u4 - s3*x32 := by linear_combination ey38 + (s3)*h143
  have h145 : y39 = -2*s1*s3^(2:ℕ)*u1*x18^(2:ℕ) - 2*s1*s3^(2:ℕ)*u4*x18 - 2*s1*s3^(2:ℕ)*x18*x32 + s1^(2:ℕ)*s3^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u1*u4*x18 + 2*s3^(2:ℕ)*u1*x18*x32 + s3^(2:ℕ)*u1^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u4*x32 + s3^(2:ℕ)*u4^(2:ℕ) + s3^(2:ℕ)*x32^(2:ℕ) := by linear_combination ey39 + (y38)*h144 + (s1*s3*x18 - s3*u1*x18 - s3*u4 - s3*x32)*h144
  have h146 : y40 = -2*s0*s3^(2:ℕ)*u0*x18^(2:ℕ) - 2*s0*s3^(2:ℕ)*u3*x18 - 2*s0*s3^(2:ℕ)*x18*x29 + s0^(2:ℕ)*s3^(2:ℕ)*x18^(2:ℕ) - 2*s1*s3^(2:ℕ)*u1*x18^(2:ℕ) - 2*s1*s3^(2:ℕ)*u4*x18 - 2*s1*s3^(2:ℕ)*x18*x32 + s1^(2:ℕ)*s3^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u0*u3*x18 + 2*s3^(2:ℕ)*u0*x18*x29 + s3^(2:ℕ)*u0^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u1*u4*x18 + 2*s3^(2:ℕ)*u1*x18*x32 + s3^(2:ℕ)*u1^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u3*x29 + s3^(2:ℕ)*u3^(2:ℕ) + 2*s3^(2:ℕ)*u4*x32 + s3^(2:ℕ)*u4^(2:ℕ) + s3^(2:ℕ)*x29^(2:ℕ) + s3^(2:ℕ)*x32^(2:ℕ) := by linear_combination ey40 + h141 + h145
  have h147 : y41 = u5 + x35 := by linear_combination ey41 + h115
  have h148 : y42 = s2*x18 - u2*x18 - u5 - x35 := by linear_combination ey42 + h109 - h147
  have h149 : y43 = s2*s3*x18 - s3*u2*x18 - s3*u5 - s3*x35 := by linear_combination ey43 + (s3)*h148
  have h150 : y44 = -2*s2*s3^(2:ℕ)*u2*x18^(2:ℕ) - 2*s2*s3^(2:ℕ)*u5*x18 - 2*s2*s3^(2:ℕ)*x18*x35 + s2^(2:ℕ)*s3^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u2*u5*x18 + 2*s3^(2:ℕ)*u2*x18*x35 + s3^(2:ℕ)*u2^(2:ℕ)*x18^(2:ℕ) + 2*s3^(2:ℕ)*u5*x35 + s3^(2:ℕ)*u5^(2:ℕ) + s3^(2:ℕ)*x35^(2:ℕ) := by linear_combination ey44 + (y43)*h149 + (s2*s3*x18 - s3*u2*x18 - s3*u5 - s3*x35)*h149
  have h152 : y40 = x44 := by linear_combination h146 - h90
  have h153 : y44 = x48 := by linear_combination h150 - h93
  have h154 : y45 = x44 + x48 := by linear_combination ey45 + h152 + h153
  have h155 : u6 = u7 - y18 := by linear_combination ey18
  have h156 : x53 = u7 - u7*x29 + x29*y18 - y18 := by linear_combination ex53 + (x50)*h155 + (u7 - y18)*h42
  have h157 : x54 = u7 - u7*x29 + u7*x29*x32 - u7*x32 - x29*x32*y18 + x29*y18 + x32*y18 - y18 := by linear_combination ex54 + (x53)*h49 + (1 - x32)*h156
  have h158 : x55 = u7 - u7*x29 + u7*x29*x32 - u7*x29*x32*x35 + u7*x29*x35 - u7*x32 + u7*x32*x35 - u7*x35 + x29*x32*x35*y18 - x29*x32*y18 - x29*x35*y18 + x29*y18 - x32*x35*y18 + x32*y18 + x35*y18 - y18 := by linear_combination ex55 + (x54)*h56 + (1 - x35)*h157
  have h159 : x59 = u7 - u7*x29 + u7*x29*x32 - u7*x32 + x29*x32*x35*y18 - x29*x32*y18 - x29*x35*y18 + x29*y18 - x32*x35*y18 + x32*y18 + x35*y18 - y18 := by linear_combination ex59 + h158 + h62
  have h160 : u8 = u9 - y19 := by linear_combination ey19
  have h161 : x60 = u9 - u9*x29 + x29*y19 - y19 := by linear_combination ex60 + (x50)*h160 + (u9 - y19)*h42
  have h162 : x61 = -u9*x29*x32 + u9*x32 + x29*x32*y19 - x32*y19 := by linear_combination ex61 + (x32)*h161
  have h163 : x62 = -u9*x29*x32 + u9*x29*x32*x35 + u9*x32 - u9*x32*x35 - x29*x32*x35*y19 + x29*x32*y19 + x32*x35*y19 - x32*y19 := by linear_combination ex62 + (x61)*h56 + (1 - x35)*h162
  have h164 : x63 = u7 - u7*x29 + u7*x29*x32 - u7*x32 - u9*x29*x32 + u9*x29*x32*x35 + u9*x32 - u9*x32*x35 + x29*x32*x35*y18 - x29*x32*x35*y19 - x29*x32*y18 + x29*x32*y19 - x29*x35*y18 + x29*y18 - x32*x35*y18 + x32*x35*y19 + x32*y18 - x32*y19 + x35*y18 - y18 := by linear_combination ex63 + h159 + h163
  have h165 : x67 = u7 - u7*x29 + u7*x29*x32 - u7*x32 - u9*x29*x32 + u9*x32 + x29*x32*x35*y18 - x29*x32*x35*y19 - x29*x32*y18 + x29*x32*y19 - x29*x35*y18 + x29*y18 - x32*x35*y18 + x32*x35*y19 + x32*y18 - x32*y19 + x35*y18 - y18 := by linear_combination ex67 + h164 + h70
  have h166 : u10 = u7 + x86 - y18 := by linear_combination -ex86 + h155
  have h167 : x68 = u7*x29 + x29*x86 - x29*y18 := by linear_combination ex68 + (x29)*h166
  have h168 : x69 = u7*x29 - u7*x29*x32 - x29*x32*x86 + x29*x32*y18 + x29*x86 - x29*y18 := by linear_combination ex69 + (x68)*h49 + (1 - x32)*h167
  have h169 : x70 = u7*x29 - u7*x29*x32 + u7*x29*x32*x35 - u7*x29*x35 + x29*x32*x35*x86 - x29*x32*x35*y18 - x29*x32*x86 + x29*x32*y18 - x29*x35*x86 + x29*x35*y18 + x29*x86 - x29*y18 := by linear_combination ex70 + (x69)*h56 + (1 - x35)*h168
  have h170 : x71 = u7 + u7*x29*x32*x35 - u7*x29*x35 - u7*x32 - u9*x29*x32 + u9*x32 + x29*x32*x35*x86 - x29*x32*x35*y19 - x29*x32*x86 + x29*x32*y19 - x29*x35*x86 + x29*x86 - x32*x35*y18 + x32*x35*y19 + x32*y18 - x32*y19 + x35*y18 - y18 := by linear_combination ex71 + h165 + h169
  have h171 : u11 = u7 + x89 := by linear_combination -ex89
  have h172 : x72 = u7*x29 + x29*x89 := by linear_combination ex72 + (x29)*h171
  have h173 : x73 = u7*x29 - u7*x29*x32 - x29*x32*x89 + x29*x89 := by linear_combination ex73 + (x72)*h49 + (1 - x32)*h172
  have h174 : x74 = -u7*x29*x32*x35 + u7*x29*x35 - x29*x32*x35*x89 + x29*x35*x89 := by linear_combination ex74 + (x35)*h173
  have h175 : x75 = u7 - u7*x32 - u9*x29*x32 + u9*x32 + x29*x32*x35*x86 - x29*x32*x35*x89 - x29*x32*x35*y19 - x29*x32*x86 + x29*x32*y19 - x29*x35*x86 + x29*x35*x89 + x29*x86 - x32*x35*y18 + x32*x35*y19 + x32*y18 - x32*y19 + x35*y18 - y18 := by linear_combination ex75 + h170 + h174
  have h176 : u12 = u9 + x93 - y19 := by linear_combination -ex93 + h160
  have h177 : x76 = u9*x29 + x29*x93 - x29*y19 := by linear_combination ex76 + (x29)*h176
  have h178 : x77 = u9*x29*x32 + x29*x32*x93 - x29*x32*y19 := by linear_combination ex77 + (x32)*h177
  have h179 : x78 = u9*x29*x32 - u9*x29*x32*x35 - x29*x32*x35*x93 + x29*x32*x35*y19 + x29*x32*x93 - x29*x32*y19 := by linear_combination ex78 + (x77)*h56 + (1 - x35)*h178
  have h180 : x79 = u7 - u7*x32 - u9*x29*x32*x35 + u9*x32 + x29*x32*x35*x86 - x29*x32*x35*x89 - x29*x32*x35*x93 - x29*x32*x86 + x29*x32*x93 - x29*x35*x86 + x29*x35*x89 + x29*x86 - x32*x35*y18 + x32*x35*y19 + x32*y18 - x32*y19 + x35*y18 - y18 := by linear_combination ex79 + h175 + h179
  have h181 : u13 = u9 + x97 := by linear_combination -ex97
  have h182 : x80 = u9*x29 + x29*x97 := by linear_combination ex80 + (x29)*h181
  have h183 : x81 = u9*x29*x32 + x29*x32*x97 := by linear_combination ex81 + (x32)*h182
  have h184 : x82 = u9*x29*x32*x35 + x29*x32*x35*x97 := by linear_combination ex82 + (x35)*h183
  have h185 : x83 = u7 - u7*x32 + u9*x32 + x29*x32*x35*x86 - x29*x32*x35*x89 - x29*x32*x35*x93 + x29*x32*x35*x97 - x29*x32*x86 + x29*x32*x93 - x29*x35*x86 + x29*x35*x89 + x29*x86 - x32*x35*y18 + x32*x35*y19 + x32*y18 - x32*y19 + x35*y18 - y18 := by linear_combination ex83 + h180 + h184
  have h186 : x85 = u7 - u7*x32 + u9*x32 + x29*x32*x35*x86 - x29*x32*x35*x89 - x29*x32*x35*x93 + x29*x32*x35*x97 - x29*x32*x86 + x29*x32*x93 - x29*x35*x86 + x29*x35*x89 + x29*x86 - x32*x35*y18 + x32*x35*y19 + x32*y18 - x32*y19 + x35*y18 + x84 - y18 := by linear_combination ex85 + h185
  have h187 : y20 = x35*y18 := by linear_combination ey20 + (y18)*h115
  have h188 : y21 = u7 + x35*y18 - y18 := by linear_combination ey21 + h155 + h187
  have h189 : y22 = x35*y19 := by linear_combination ey22 + (y19)*h115
  have h190 : y23 = u9 + x35*y19 - y19 := by linear_combination ey23 + h160 + h189
  have h191 : y24 = -u7 + u9 - x35*y18 + x35*y19 + y18 - y19 := by linear_combination ey24 + h190 - h188
  have h192 : y25 = -u7*x32 + u9*x32 - x32*x35*y18 + x32*x35*y19 + x32*y18 - x32*y19 := by linear_combination ey25 + (y24)*h125 + (x32)*h191
  have h193 : y26 = u7 - u7*x32 + u9*x32 - x32*x35*y18 + x32*x35*y19 + x32*y18 - x32*y19 + x35*y18 - y18 := by linear_combination ey26 + h188 + h192
  have h194 : y27 = x29*x32*x35*x86 - x29*x32*x35*x89 - x29*x32*x35*x93 + x29*x32*x35*x97 - x29*x32*x86 + x29*x32*x93 - x29*x35*x86 + x29*x35*x89 + x29*x86 + x84 := by linear_combination ey27 + h186 - h193
  have h195 : x87 = -x32*x86 + x86 := by linear_combination ex87 + (x86)*h49
  have h196 : x88 = x32*x35*x86 - x32*x86 - x35*x86 + x86 := by linear_combination ex88 + (x87)*h56 + (1 - x35)*h195
  have h197 : x90 = -x32*x89 + x89 := by linear_combination ex90 + (x89)*h49
  have h198 : x91 = -x32*x35*x89 + x35*x89 := by linear_combination ex91 + (x35)*h197
  have h199 : x92 = x32*x35*x86 - x32*x35*x89 - x32*x86 - x35*x86 + x35*x89 + x86 := by linear_combination ex92 + h196 + h198
  have h200 : x95 = -x32*x35*x93 + x32*x93 := by linear_combination ex95 + (x94)*h56 + (1 - x35)*ex94
  have h201 : x96 = x32*x35*x86 - x32*x35*x89 - x32*x35*x93 - x32*x86 + x32*x93 - x35*x86 + x35*x89 + x86 := by linear_combination ex96 + h199 + h200
  have h202 : x99 = x32*x35*x97 := by linear_combination ex99 + (x35)*ex98
  have h203 : x100 = x32*x35*x86 - x32*x35*x89 - x32*x35*x93 + x32*x35*x97 - x32*x86 + x32*x93 - x35*x86 + x35*x89 + x86 := by linear_combination ex100 + h201 + h202
  have h204 : x101 = x18*x32*x35*x86 - x18*x32*x35*x89 - x18*x32*x35*x93 + x18*x32*x35*x97 - x18*x32*x86 + x18*x32*x93 - x18*x35*x86 + x18*x35*x89 + x18*x86 := by linear_combination ex101 + (x18)*h203
  have h205 : y28 = s3*x18*x32*x35*x86 - s3*x18*x32*x35*x89 - s3*x18*x32*x35*x93 + s3*x18*x32*x35*x97 - s3*x18*x32*x86 + s3*x18*x32*x93 - s3*x18*x35*x86 + s3*x18*x35*x89 + s3*x18*x86 := by linear_combination ey28 + (s3)*h204
  have h206 : y29 = s3*x18*x29*x32*x35*x86 - s3*x18*x29*x32*x35*x89 - s3*x18*x29*x32*x35*x93 + s3*x18*x29*x32*x35*x97 - s3*x18*x29*x32*x86 + s3*x18*x29*x32*x93 - s3*x18*x29*x35*x86 + s3*x18*x29*x35*x89 + s3*x18*x29*x86 := by linear_combination ey29 + (y28)*h133 + (x29)*h205
  have h207 : y30 = -s3*x18*x29*x32*x35*x86 + s3*x18*x29*x32*x35*x89 + s3*x18*x29*x32*x35*x93 - s3*x18*x29*x32*x35*x97 + s3*x18*x29*x32*x86 - s3*x18*x29*x32*x93 + s3*x18*x29*x35*x86 - s3*x18*x29*x35*x89 - s3*x18*x29*x86 + x29*x32*x35*x86 - x29*x32*x35*x89 - x29*x32*x35*x93 + x29*x32*x35*x97 - x29*x32*x86 + x29*x32*x93 - x29*x35*x86 + x29*x35*x89 + x29*x86 + x84 := by linear_combination ey30 + h194 - h206
  have h208 : y31 = -2*s3*x18*x29*x32*x35*x84*x86 + 2*s3*x18*x29*x32*x35*x84*x89 + 2*s3*x18*x29*x32*x35*x84*x93 - 2*s3*x18*x29*x32*x35*x84*x97 + 2*s3*x18*x29*x32*x84*x86 - 2*s3*x18*x29*x32*x84*x93 + 2*s3*x18*x29*x35*x84*x86 - 2*s3*x18*x29*x35*x84*x89 - 2*s3*x18*x29*x84*x86 + 8*s3*x18*x29^(2:ℕ)*x32*x35*x86*x89 + 8*s3*x18*x29^(2:ℕ)*x32*x35*x86*x93 - 4*s3*x18*x29^(2:ℕ)*x32*x35*x86*x97 - 8*s3*x18*x29^(2:ℕ)*x32*x35*x86^(2:ℕ) - 4*s3*x18*x29^(2:ℕ)*x32*x35*x89*x93 - 8*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x89 - 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x93 + 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x97 + 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x93 - 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x97 + 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89^(2:ℕ) - 4*s3*x18*x29^(2:ℕ)*x32*x86*x93 + 4*s3*x18*x29^(2:ℕ)*x32*x86^(2:ℕ) - 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x89 - 8*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x93 + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x97 + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x89*x93 - 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93*x97 + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x89 + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x93 - 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x97 - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) - 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x93 + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x97 - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93*x97 - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93^(2:ℕ) - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x97^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x86*x93 - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x86^(2:ℕ) - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x93^(2:ℕ) - 4*s3*x18*x29^(2:ℕ)*x35*x86*x89 + 4*s3*x18*x29^(2:ℕ)*x35*x86^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x35^(2:ℕ)*x86*x89 - 2*s3*x18*x29^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) - 2*s3*x18*x29^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) - 2*s3*x18*x29^(2:ℕ)*x86^(2:ℕ) - 4*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35*x86*x89 - 4*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35*x86*x93 + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35*x86*x97 + 4*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35*x86^(2:ℕ) + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35*x89*x93 + 4*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x89 + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x93 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x97 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x93 + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x97 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89^(2:ℕ) + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x86*x93 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x86^(2:ℕ) + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x89 + 4*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x93 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x97 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x89*x93 + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93*x97 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x89 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x93 + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x97 + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x93 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x97 + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93*x97 + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93^(2:ℕ) + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x97^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x86*x93 + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x86^(2:ℕ) + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x93^(2:ℕ) + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x35*x86*x89 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x35*x86^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x35^(2:ℕ)*x86*x89 + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x86^(2:ℕ) + 2*x29*x32*x35*x84*x86 - 2*x29*x32*x35*x84*x89 - 2*x29*x32*x35*x84*x93 + 2*x29*x32*x35*x84*x97 - 2*x29*x32*x84*x86 + 2*x29*x32*x84*x93 - 2*x29*x35*x84*x86 + 2*x29*x35*x84*x89 + 2*x29*x84*x86 - 4*x29^(2:ℕ)*x32*x35*x86*x89 - 4*x29^(2:ℕ)*x32*x35*x86*x93 + 2*x29^(2:ℕ)*x32*x35*x86*x97 + 4*x29^(2:ℕ)*x32*x35*x86^(2:ℕ) + 2*x29^(2:ℕ)*x32*x35*x89*x93 + 4*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x89 + 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x93 - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x97 - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86^(2:ℕ) - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x93 + 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x97 - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89^(2:ℕ) + 2*x29^(2:ℕ)*x32*x86*x93 - 2*x29^(2:ℕ)*x32*x86^(2:ℕ) + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x89 + 4*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x93 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x97 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x89*x93 + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93*x97 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x89 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x93 + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x97 + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x93 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x97 + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93*x97 + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93^(2:ℕ) + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x97^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x86*x93 + x29^(2:ℕ)*x32^(2:ℕ)*x86^(2:ℕ) + x29^(2:ℕ)*x32^(2:ℕ)*x93^(2:ℕ) + 2*x29^(2:ℕ)*x35*x86*x89 - 2*x29^(2:ℕ)*x35*x86^(2:ℕ) - 2*x29^(2:ℕ)*x35^(2:ℕ)*x86*x89 + x29^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) + x29^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) + x29^(2:ℕ)*x86^(2:ℕ) + x84^(2:ℕ) := by linear_combination ey31 + (y30)*h207 + (-s3*x18*x29*x32*x35*x86 + s3*x18*x29*x32*x35*x89 + s3*x18*x29*x32*x35*x93 - s3*x18*x29*x32*x35*x97 + s3*x18*x29*x32*x86 - s3*x18*x29*x32*x93 + s3*x18*x29*x35*x86 - s3*x18*x29*x35*x89 - s3*x18*x29*x86 + x29*x32*x35*x86 - x29*x32*x35*x89 - x29*x32*x35*x93 + x29*x32*x35*x97 - x29*x32*x86 + x29*x32*x93 - x29*x35*x86 + x29*x35*x89 + x29*x86 + x84)*h207
  have h209 : (0:ℝ) ≤ x39 := by linear_combination (mul_self_nonneg x38) - ex39
  have h210 : (0:ℝ) < s3 := by linear_combination h6
  have h212 : (s3)*x18 = 1 := by linear_combination (rcp_rel ex18 h210.ne')
  have h220 : (0:ℝ) ≤ x43 := by linear_combination (mul_self_nonneg x42) - ex43
  have h222 : (0:ℝ) ≤ x44 := by linear_combination h209 + h220 - ex44
  have h223 : (0:ℝ) ≤ x48 := by linear_combination (mul_self_nonneg x47) - ex48
  have h225 : (0:ℝ) ≤ x49 := by linear_combination h222 + h223 - ex49
  have h227 : x84^(2:ℕ) = x44 + x48 := by linear_combination (sqrt_rel ex84 h225) + ex49
  have h228 : 1 - 2*s3*x18 + s3^(2:ℕ)*x18^(2:ℕ) = 0 := zero_of_mul (pow_pos h210 2).ne' (by linear_combination ((-2*s3)*(s3)^(1:ℕ)*(((s3)*x18)^(0:ℕ)) + (s3^(2:ℕ))*(s3)^(0:ℕ)*(((s3)*x18)^(0:ℕ) + ((s3)*x18)^(1:ℕ)))*h212)
  have h229 : s3*x18*x84 - x84 = 0 := zero_of_mul (pow_pos h210 1).ne' (by linear_combination ((s3*x84)*(s3)^(0:ℕ)*(((s3)*x18)^(0:ℕ)))*h212)
  have h230 : x44 + x48 - x84^(2:ℕ) = 0 := by linear_combination ((-1)*(x84^(0:ℕ)*(x44 + x48)^(0:ℕ)))*h227
  have h231 : -2*s3*x18*x29*x32*x35*x84*x86 + 2*s3*x18*x29*x32*x35*x84*x89 + 2*s3*x18*x29*x32*x35*x84*x93 - 2*s3*x18*x29*x32*x35*x84*x97 + 2*s3*x18*x29*x32*x84*x86 - 2*s3*x18*x29*x32*x84*x93 + 2*s3*x18*x29*x35*x84*x86 - 2*s3*x18*x29*x35*x84*x89 - 2*s3*x18*x29*x84*x86 + 8*s3*x18*x29^(2:ℕ)*x32*x35*x86*x89 + 8*s3*x18*x29^(2:ℕ)*x32*x35*x86*x93 - 4*s3*x18*x29^(2:ℕ)*x32*x35*x86*x97 - 8*s3*x18*x29^(2:ℕ)*x32*x35*x86^(2:ℕ) - 4*s3*x18*x29^(2:ℕ)*x32*x35*x89*x93 - 8*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x89 - 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x93 + 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x97 + 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x93 - 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x97 + 4*s3*x18*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89^(2:ℕ) - 4*s3*x18*x29^(2:ℕ)*x32*x86*x93 + 4*s3*x18*x29^(2:ℕ)*x32*x86^(2:ℕ) - 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x89 - 8*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x93 + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x97 + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x89*x93 - 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93*x97 + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x89 + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x93 - 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x97 - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) - 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x93 + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x97 - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93*x97 - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93^(2:ℕ) - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x97^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x86*x93 - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x86^(2:ℕ) - 2*s3*x18*x29^(2:ℕ)*x32^(2:ℕ)*x93^(2:ℕ) - 4*s3*x18*x29^(2:ℕ)*x35*x86*x89 + 4*s3*x18*x29^(2:ℕ)*x35*x86^(2:ℕ) + 4*s3*x18*x29^(2:ℕ)*x35^(2:ℕ)*x86*x89 - 2*s3*x18*x29^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) - 2*s3*x18*x29^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) - 2*s3*x18*x29^(2:ℕ)*x86^(2:ℕ) - 4*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35*x86*x89 - 4*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35*x86*x93 + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35*x86*x97 + 4*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35*x86^(2:ℕ) + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35*x89*x93 + 4*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x89 + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x93 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x97 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x93 + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x97 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89^(2:ℕ) + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x86*x93 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32*x86^(2:ℕ) + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x89 + 4*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x93 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x97 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x89*x93 + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93*x97 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x89 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x93 + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x97 + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x93 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x97 + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93*x97 + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93^(2:ℕ) + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x97^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x86*x93 + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x86^(2:ℕ) + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x32^(2:ℕ)*x93^(2:ℕ) + 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x35*x86*x89 - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x35*x86^(2:ℕ) - 2*s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x35^(2:ℕ)*x86*x89 + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) + s3^(2:ℕ)*x18^(2:ℕ)*x29^(2:ℕ)*x86^(2:ℕ) + 2*x29*x32*x35*x84*x86 - 2*x29*x32*x35*x84*x89 - 2*x29*x32*x35*x84*x93 + 2*x29*x32*x35*x84*x97 - 2*x29*x32*x84*x86 + 2*x29*x32*x84*x93 - 2*x29*x35*x84*x86 + 2*x29*x35*x84*x89 + 2*x29*x84*x86 - 4*x29^(2:ℕ)*x32*x35*x86*x89 - 4*x29^(2:ℕ)*x32*x35*x86*x93 + 2*x29^(2:ℕ)*x32*x35*x86*x97 + 4*x29^(2:ℕ)*x32*x35*x86^(2:ℕ) + 2*x29^(2:ℕ)*x32*x35*x89*x93 + 4*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x89 + 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x93 - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x97 - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86^(2:ℕ) - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x93 + 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x97 - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89^(2:ℕ) + 2*x29^(2:ℕ)*x32*x86*x93 - 2*x29^(2:ℕ)*x32*x86^(2:ℕ) + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x89 + 4*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x93 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x97 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x89*x93 + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93*x97 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x89 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x93 + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x97 + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x93 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x97 + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93*x97 + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93^(2:ℕ) + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x97^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x86*x93 + x29^(2:ℕ)*x32^(2:ℕ)*x86^(2:ℕ) + x29^(2:ℕ)*x32^(2:ℕ)*x93^(2:ℕ) + 2*x29^(2:ℕ)*x35*x86*x89 - 2*x29^(2:ℕ)*x35*x86^(2:ℕ) - 2*x29^(2:ℕ)*x35^(2:ℕ)*x86*x89 + x29^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) + x29^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) + x29^(2:ℕ)*x86^(2:ℕ) - x44 - x48 + x84^(2:ℕ) = 0 := by linear_combination (-4*x29^(2:ℕ)*x32*x35*x86*x89 - 4*x29^(2:ℕ)*x32*x35*x86*x93 + 2*x29^(2:ℕ)*x32*x35*x86*x97 + 4*x29^(2:ℕ)*x32*x35*x86^(2:ℕ) + 2*x29^(2:ℕ)*x32*x35*x89*x93 + 4*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x89 + 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x93 - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86*x97 - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x86^(2:ℕ) - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x93 + 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89*x97 - 2*x29^(2:ℕ)*x32*x35^(2:ℕ)*x89^(2:ℕ) + 2*x29^(2:ℕ)*x32*x86*x93 - 2*x29^(2:ℕ)*x32*x86^(2:ℕ) + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x89 + 4*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x93 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86*x97 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x86^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x89*x93 + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93*x97 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35*x93^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x89 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x93 + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86*x97 + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) + 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x93 - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89*x97 + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93*x97 + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x93^(2:ℕ) + x29^(2:ℕ)*x32^(2:ℕ)*x35^(2:ℕ)*x97^(2:ℕ) - 2*x29^(2:ℕ)*x32^(2:ℕ)*x86*x93 + x29^(2:ℕ)*x32^(2:ℕ)*x86^(2:ℕ) + x29^(2:ℕ)*x32^(2:ℕ)*x93^(2:ℕ) + 2*x29^(2:ℕ)*x35*x86*x89 - 2*x29^(2:ℕ)*x35*x86^(2:ℕ) - 2*x29^(2:ℕ)*x35^(2:ℕ)*x86*x89 + x29^(2:ℕ)*x35^(2:ℕ)*x86^(2:ℕ) + x29^(2:ℕ)*x35^(2:ℕ)*x89^(2:ℕ) + x29^(2:ℕ)*x86^(2:ℕ))*h228 + (-2*x29*x32*x35*x86 + 2*x29*x32*x35*x89 + 2*x29*x32*x35*x93 - 2*x29*x32*x35*x97 + 2*x29*x32*x86 - 2*x29*x32*x93 + 2*x29*x35*x86 - 2*x29*x35*x89 - 2*x29*x86)*h229 + (-1)*h230
  have h232 : y31 = y45 := by linear_combination h208 - h154 + h231
  exact h232

/-- squared exterior increment -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((((n 0) - (((u 6) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 7) - (u 6)))) + ((min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ)) * (((u 8) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 9) - (u 8)))) - ((u 6) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 7) - (u 6)))))))) - ((min (max (((s 3)⁻¹ * ((s 0) - (u 0))) - (u 3)) (0:ℝ)) (1:ℝ)) * ((s 3) * (n 1)))) * (((n 0) - (((u 6) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 7) - (u 6)))) + ((min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ)) * (((u 8) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 9) - (u 8)))) - ((u 6) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 7) - (u 6)))))))) - ((min (max (((s 3)⁻¹ * ((s 0) - (u 0))) - (u 3)) (0:ℝ)) (1:ℝ)) * ((s 3) * (n 1))))) = (((((s 3) * (((s 3)⁻¹ * ((s 0) - (u 0))) - ((u 3) + (min (max (((s 3)⁻¹ * ((s 0) - (u 0))) - (u 3)) (0:ℝ)) (1:ℝ))))) * ((s 3) * (((s 3)⁻¹ * ((s 0) - (u 0))) - ((u 3) + (min (max (((s 3)⁻¹ * ((s 0) - (u 0))) - (u 3)) (0:ℝ)) (1:ℝ)))))) + (((s 3) * (((s 3)⁻¹ * ((s 1) - (u 1))) - ((u 4) + (min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ))))) * ((s 3) * (((s 3)⁻¹ * ((s 1) - (u 1))) - ((u 4) + (min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ))))))) + (((s 3) * (((s 3)⁻¹ * ((s 2) - (u 2))) - ((u 5) + (min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ))))) * ((s 3) * (((s 3)⁻¹ * ((s 2) - (u 2))) - ((u 5) + (min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)))))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.input wf s u 9 13 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 135) _ _ _ _ _ _ _ _ (0:ℝ) _ (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 18 (.una .rcp 3) rfl rfl) (Graph.row wf s u 1 19 (.bin .sub 0 4) rfl rfl) (Graph.row wf s u 2 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 3 21 (.bin .sub 1 5) rfl rfl) (Graph.row wf s u 4 22 (.bin .mul 18 21) rfl rfl) (Graph.row wf s u 5 23 (.bin .sub 2 6) rfl rfl) (Graph.row wf s u 6 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 7 25 (.bin .sub 20 7) rfl rfl) (Graph.row wf s u 8 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 27 (.bin .max 25 26) rfl rfl) (Graph.row wf s u 10 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 11 29 (.bin .min 27 28) rfl rfl) (Graph.row wf s u 12 30 (.bin .sub 22 8) rfl rfl) (Graph.row wf s u 13 31 (.bin .max 30 26) rfl rfl) (Graph.row wf s u 14 32 (.bin .min 31 28) rfl rfl) (Graph.row wf s u 15 33 (.bin .sub 24 9) rfl rfl) (Graph.row wf s u 16 34 (.bin .max 33 26) rfl rfl) (Graph.row wf s u 17 35 (.bin .min 34 28) rfl rfl) (Graph.row wf s u 18 36 (.bin .add 7 29) rfl rfl) (Graph.row wf s u 19 37 (.bin .sub 20 36) rfl rfl) (Graph.row wf s u 20 38 (.bin .mul 3 37) rfl rfl) (Graph.row wf s u 21 39 (.bin .mul 38 38) rfl rfl) (Graph.row wf s u 22 40 (.bin .add 8 32) rfl rfl) (Graph.row wf s u 23 41 (.bin .sub 22 40) rfl rfl) (Graph.row wf s u 24 42 (.bin .mul 3 41) rfl rfl) (Graph.row wf s u 25 43 (.bin .mul 42 42) rfl rfl) (Graph.row wf s u 26 44 (.bin .add 39 43) rfl rfl) (Graph.row wf s u 27 45 (.bin .add 9 35) rfl rfl) (Graph.row wf s u 28 46 (.bin .sub 24 45) rfl rfl) (Graph.row wf s u 29 47 (.bin .mul 3 46) rfl rfl) (Graph.row wf s u 30 48 (.bin .mul 47 47) rfl rfl) (Graph.row wf s u 31 49 (.bin .add 44 48) rfl rfl) (Graph.row wf s u 32 50 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 33 51 (.bin .sub 28 32) rfl rfl) (Graph.row wf s u 34 52 (.bin .sub 28 35) rfl rfl) (Graph.row wf s u 35 53 (.bin .mul 10 50) rfl rfl) (Graph.row wf s u 36 54 (.bin .mul 51 53) rfl rfl) (Graph.row wf s u 37 55 (.bin .mul 52 54) rfl rfl) (Graph.row wf s u 38 56 (.bin .mul 11 50) rfl rfl) (Graph.row wf s u 39 57 (.bin .mul 51 56) rfl rfl) (Graph.row wf s u 40 58 (.bin .mul 35 57) rfl rfl) (Graph.row wf s u 41 59 (.bin .add 55 58) rfl rfl) (Graph.row wf s u 42 60 (.bin .mul 12 50) rfl rfl) (Graph.row wf s u 43 61 (.bin .mul 32 60) rfl rfl) (Graph.row wf s u 44 62 (.bin .mul 52 61) rfl rfl) (Graph.row wf s u 45 63 (.bin .add 59 62) rfl rfl) (Graph.row wf s u 46 64 (.bin .mul 13 50) rfl rfl) (Graph.row wf s u 47 65 (.bin .mul 32 64) rfl rfl) (Graph.row wf s u 48 66 (.bin .mul 35 65) rfl rfl) (Graph.row wf s u 49 67 (.bin .add 63 66) rfl rfl) (Graph.row wf s u 50 68 (.bin .mul 14 29) rfl rfl) (Graph.row wf s u 51 69 (.bin .mul 51 68) rfl rfl) (Graph.row wf s u 52 70 (.bin .mul 52 69) rfl rfl) (Graph.row wf s u 53 71 (.bin .add 67 70) rfl rfl) (Graph.row wf s u 54 72 (.bin .mul 15 29) rfl rfl) (Graph.row wf s u 55 73 (.bin .mul 51 72) rfl rfl) (Graph.row wf s u 56 74 (.bin .mul 35 73) rfl rfl) (Graph.row wf s u 57 75 (.bin .add 71 74) rfl rfl) (Graph.row wf s u 58 76 (.bin .mul 16 29) rfl rfl) (Graph.row wf s u 59 77 (.bin .mul 32 76) rfl rfl) (Graph.row wf s u 60 78 (.bin .mul 52 77) rfl rfl) (Graph.row wf s u 61 79 (.bin .add 75 78) rfl rfl) (Graph.row wf s u 62 80 (.bin .mul 17 29) rfl rfl) (Graph.row wf s u 63 81 (.bin .mul 32 80) rfl rfl) (Graph.row wf s u 64 82 (.bin .mul 35 81) rfl rfl) (Graph.row wf s u 65 83 (.bin .add 79 82) rfl rfl) (Graph.row wf s u 66 84 (.una .sqrt 49) rfl rfl) (Graph.row wf s u 67 85 (.bin .add 83 84) rfl rfl) (Graph.row wf s u 68 86 (.bin .sub 14 10) rfl rfl) (Graph.row wf s u 69 87 (.bin .mul 51 86) rfl rfl) (Graph.row wf s u 70 88 (.bin .mul 52 87) rfl rfl) (Graph.row wf s u 71 89 (.bin .sub 15 11) rfl rfl) (Graph.row wf s u 72 90 (.bin .mul 51 89) rfl rfl) (Graph.row wf s u 73 91 (.bin .mul 35 90) rfl rfl) (Graph.row wf s u 74 92 (.bin .add 88 91) rfl rfl) (Graph.row wf s u 75 93 (.bin .sub 16 12) rfl rfl) (Graph.row wf s u 76 94 (.bin .mul 32 93) rfl rfl) (Graph.row wf s u 77 95 (.bin .mul 52 94) rfl rfl) (Graph.row wf s u 78 96 (.bin .add 92 95) rfl rfl) (Graph.row wf s u 79 97 (.bin .sub 17 13) rfl rfl) (Graph.row wf s u 80 98 (.bin .mul 32 97) rfl rfl) (Graph.row wf s u 81 99 (.bin .mul 35 98) rfl rfl) (Graph.row wf s u 82 100 (.bin .add 96 99) rfl rfl) (Graph.row wf s u 83 101 (.bin .mul 18 100) rfl rfl) (Graph.row wf s u 117 135 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (h.get 6 ⟨.ge, 3, 135⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s1 s2 s3 u1 u2 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 x18 x21 x22 x23 x24 x26 x28 x30 x31 x32 x33 x34 x35 x51 x52 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x135 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 : ℝ)
    (ex18 : x18 = s3⁻¹)
    (ex21 : x21 = (s1 - u1))
    (ex22 : x22 = (x18 * x21))
    (ex23 : x23 = (s2 - u2))
    (ex24 : x24 = (x18 * x23))
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = (x22 - u4))
    (ex31 : x31 = (max x30 x26))
    (ex32 : x32 = (min x31 x28))
    (ex33 : x33 = (x24 - u5))
    (ex34 : x34 = (max x33 x26))
    (ex35 : x35 = (min x34 x28))
    (ex51 : x51 = (x28 - x32))
    (ex52 : x52 = (x28 - x35))
    (ex86 : x86 = (u10 - u6))
    (ex87 : x87 = (x51 * x86))
    (ex88 : x88 = (x52 * x87))
    (ex89 : x89 = (u11 - u7))
    (ex90 : x90 = (x51 * x89))
    (ex91 : x91 = (x35 * x90))
    (ex92 : x92 = (x88 + x91))
    (ex93 : x93 = (u12 - u8))
    (ex94 : x94 = (x32 * x93))
    (ex95 : x95 = (x52 * x94))
    (ex96 : x96 = (x92 + x95))
    (ex97 : x97 = (u13 - u9))
    (ex98 : x98 = (x32 * x97))
    (ex99 : x99 = (x35 * x98))
    (ex100 : x100 = (x96 + x99))
    (ex101 : x101 = (x18 * x100))
    (ex135 : x135 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (g6 : x135 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s3 * x101))
    (ey1 : y1 = s3⁻¹)
    (ey2 : y2 = (s1 - u1))
    (ey3 : y3 = (y1 * y2))
    (ey4 : y4 = (s2 - u2))
    (ey5 : y5 = (y1 * y4))
    (ey6 : y6 = (y3 - u4))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey8 : y8 = (max y6 y7))
    (ey9 : y9 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey10 : y10 = (min y8 y9))
    (ey11 : y11 = (y5 - u5))
    (ey12 : y12 = (max y11 y7))
    (ey13 : y13 = (min y12 y9))
    (ey14 : y14 = (u7 - u6))
    (ey15 : y15 = (u9 - u8))
    (ey16 : y16 = (u11 - u10))
    (ey17 : y17 = (u13 - u12))
    (ey18 : y18 = (y13 * y14))
    (ey19 : y19 = (u6 + y18))
    (ey20 : y20 = (y13 * y15))
    (ey21 : y21 = (u8 + y20))
    (ey22 : y22 = (y21 - y19))
    (ey23 : y23 = (y10 * y22))
    (ey24 : y24 = (y19 + y23))
    (ey25 : y25 = (y13 * y16))
    (ey26 : y26 = (u10 + y25))
    (ey27 : y27 = (y13 * y17))
    (ey28 : y28 = (u12 + y27))
    (ey29 : y29 = (y28 - y26))
    (ey30 : y30 = (y10 * y29))
    (ey31 : y31 = (y26 + y30))
    (ey32 : y32 = (y31 - y24))
    : y0 = y32 := by
  have h4 : (0:ℝ) ≤ -1/4096 + s3 := by linear_combination g6 - ex135
  have h30 : x22 = s1*x18 - u1*x18 := by linear_combination ex22 + (x18)*ex21
  have h31 : x30 = s1*x18 - u1*x18 - u4 := by linear_combination ex30 + h30
  have h36 : x51 = 1 - x32 := by linear_combination ex51 + ex28
  have h37 : x24 = s2*x18 - u2*x18 := by linear_combination ex24 + (x18)*ex23
  have h38 : x33 = s2*x18 - u2*x18 - u5 := by linear_combination ex33 + h37
  have h43 : x52 = 1 - x35 := by linear_combination ex52 + ex28
  have h44 : x87 = u10 - u10*x32 - u6 + u6*x32 := by linear_combination ex87 + (x86)*h36 + (1 - x32)*ex86
  have h45 : x88 = u10 - u10*x32 + u10*x32*x35 - u10*x35 - u6 + u6*x32 - u6*x32*x35 + u6*x35 := by linear_combination ex88 + (x87)*h43 + (1 - x35)*h44
  have h46 : x90 = u11 - u11*x32 - u7 + u7*x32 := by linear_combination ex90 + (x89)*h36 + (1 - x32)*ex89
  have h47 : x91 = -u11*x32*x35 + u11*x35 + u7*x32*x35 - u7*x35 := by linear_combination ex91 + (x35)*h46
  have h48 : x92 = u10 - u10*x32 + u10*x32*x35 - u10*x35 - u11*x32*x35 + u11*x35 - u6 + u6*x32 - u6*x32*x35 + u6*x35 + u7*x32*x35 - u7*x35 := by linear_combination ex92 + h45 + h47
  have h49 : x94 = u12*x32 - u8*x32 := by linear_combination ex94 + (x32)*ex93
  have h50 : x95 = u12*x32 - u12*x32*x35 - u8*x32 + u8*x32*x35 := by linear_combination ex95 + (x94)*h43 + (1 - x35)*h49
  have h51 : x96 = u10 - u10*x32 + u10*x32*x35 - u10*x35 - u11*x32*x35 + u11*x35 + u12*x32 - u12*x32*x35 - u6 + u6*x32 - u6*x32*x35 + u6*x35 + u7*x32*x35 - u7*x35 - u8*x32 + u8*x32*x35 := by linear_combination ex96 + h48 + h50
  have h52 : x98 = u13*x32 - u9*x32 := by linear_combination ex98 + (x32)*ex97
  have h53 : x99 = u13*x32*x35 - u9*x32*x35 := by linear_combination ex99 + (x35)*h52
  have h54 : x100 = u10 - u10*x32 + u10*x32*x35 - u10*x35 - u11*x32*x35 + u11*x35 + u12*x32 - u12*x32*x35 + u13*x32*x35 - u6 + u6*x32 - u6*x32*x35 + u6*x35 + u7*x32*x35 - u7*x35 - u8*x32 + u8*x32*x35 - u9*x32*x35 := by linear_combination ex100 + h51 + h53
  have h55 : x101 = u10*x18 - u10*x18*x32 + u10*x18*x32*x35 - u10*x18*x35 - u11*x18*x32*x35 + u11*x18*x35 + u12*x18*x32 - u12*x18*x32*x35 + u13*x18*x32*x35 - u6*x18 + u6*x18*x32 - u6*x18*x32*x35 + u6*x18*x35 + u7*x18*x32*x35 - u7*x18*x35 - u8*x18*x32 + u8*x18*x32*x35 - u9*x18*x32*x35 := by linear_combination ex101 + (x18)*h54
  have h56 : y1 = x18 := ey1.trans ((congrArg Inv.inv (rfl : s3 = s3)).trans ex18.symm)
  have h57 : y5 = s2*x18 - u2*x18 := by linear_combination ey5 + (y4)*h56 + (x18)*ey4
  have h58 : y11 = s2*x18 - u2*x18 - u5 := by linear_combination ey11 + h57
  have h59 : y11 = x33 := by linear_combination h58 - h38
  have h60 : y7 = x26 := by linear_combination ey7 - ex26
  have h61 : y12 = x34 := ey12.trans ((congrArg₂ max h59 h60).trans ex34.symm)
  have h62 : y9 = x28 := by linear_combination ey9 - ex28
  have h63 : y13 = x35 := ey13.trans ((congrArg₂ min h61 h62).trans ex35.symm)
  have h64 : y18 = -u6*x35 + u7*x35 := by linear_combination ey18 + (y14)*h63 + (x35)*ey14
  have h65 : y19 = u6 - u6*x35 + u7*x35 := by linear_combination ey19 + h64
  have h66 : y20 = -u8*x35 + u9*x35 := by linear_combination ey20 + (y15)*h63 + (x35)*ey15
  have h67 : y21 = u8 - u8*x35 + u9*x35 := by linear_combination ey21 + h66
  have h68 : y22 = -u6 + u6*x35 - u7*x35 + u8 - u8*x35 + u9*x35 := by linear_combination ey22 + h67 - h65
  have h69 : y3 = s1*x18 - u1*x18 := by linear_combination ey3 + (y2)*h56 + (x18)*ey2
  have h70 : y6 = s1*x18 - u1*x18 - u4 := by linear_combination ey6 + h69
  have h71 : y6 = x30 := by linear_combination h70 - h31
  have h72 : y8 = x31 := ey8.trans ((congrArg₂ max h71 h60).trans ex31.symm)
  have h73 : y10 = x32 := ey10.trans ((congrArg₂ min h72 h62).trans ex32.symm)
  have h74 : y23 = -u6*x32 + u6*x32*x35 - u7*x32*x35 + u8*x32 - u8*x32*x35 + u9*x32*x35 := by linear_combination ey23 + (y22)*h73 + (x32)*h68
  have h75 : y24 = u6 - u6*x32 + u6*x32*x35 - u6*x35 - u7*x32*x35 + u7*x35 + u8*x32 - u8*x32*x35 + u9*x32*x35 := by linear_combination ey24 + h65 + h74
  have h76 : y25 = -u10*x35 + u11*x35 := by linear_combination ey25 + (y16)*h63 + (x35)*ey16
  have h77 : y26 = u10 - u10*x35 + u11*x35 := by linear_combination ey26 + h76
  have h78 : y27 = -u12*x35 + u13*x35 := by linear_combination ey27 + (y17)*h63 + (x35)*ey17
  have h79 : y28 = u12 - u12*x35 + u13*x35 := by linear_combination ey28 + h78
  have h80 : y29 = -u10 + u10*x35 - u11*x35 + u12 - u12*x35 + u13*x35 := by linear_combination ey29 + h79 - h77
  have h81 : y30 = -u10*x32 + u10*x32*x35 - u11*x32*x35 + u12*x32 - u12*x32*x35 + u13*x32*x35 := by linear_combination ey30 + (y29)*h73 + (x32)*h80
  have h82 : y31 = u10 - u10*x32 + u10*x32*x35 - u10*x35 - u11*x32*x35 + u11*x35 + u12*x32 - u12*x32*x35 + u13*x32*x35 := by linear_combination ey31 + h77 + h81
  have h83 : y0 = s3*u10*x18 - s3*u10*x18*x32 + s3*u10*x18*x32*x35 - s3*u10*x18*x35 - s3*u11*x18*x32*x35 + s3*u11*x18*x35 + s3*u12*x18*x32 - s3*u12*x18*x32*x35 + s3*u13*x18*x32*x35 - s3*u6*x18 + s3*u6*x18*x32 - s3*u6*x18*x32*x35 + s3*u6*x18*x35 + s3*u7*x18*x32*x35 - s3*u7*x18*x35 - s3*u8*x18*x32 + s3*u8*x18*x32*x35 - s3*u9*x18*x32*x35 := by linear_combination ey0 + (s3)*h55
  have h84 : y32 = u10 - u10*x32 + u10*x32*x35 - u10*x35 - u11*x32*x35 + u11*x35 + u12*x32 - u12*x32*x35 + u13*x32*x35 - u6 + u6*x32 - u6*x32*x35 + u6*x35 + u7*x32*x35 - u7*x35 - u8*x32 + u8*x32*x35 - u9*x32*x35 := by linear_combination ey32 + h82 - h75
  have h85 : (0:ℝ) < s3 := by linear_combination h4
  have h86 : (s3)*x18 = 1 := by linear_combination (rcp_rel ex18 h85.ne')
  have h87 : 1 - s3*x18 = 0 := zero_of_mul (pow_pos h85 1).ne' (by linear_combination ((-s3)*(s3)^(0:ℕ)*(((s3)*x18)^(0:ℕ)))*h86)
  have h88 : s3*u10*x18 - s3*u10*x18*x32 + s3*u10*x18*x32*x35 - s3*u10*x18*x35 - s3*u11*x18*x32*x35 + s3*u11*x18*x35 + s3*u12*x18*x32 - s3*u12*x18*x32*x35 + s3*u13*x18*x32*x35 - s3*u6*x18 + s3*u6*x18*x32 - s3*u6*x18*x32*x35 + s3*u6*x18*x35 + s3*u7*x18*x32*x35 - s3*u7*x18*x35 - s3*u8*x18*x32 + s3*u8*x18*x32*x35 - s3*u9*x18*x32*x35 - u10 + u10*x32 - u10*x32*x35 + u10*x35 + u11*x32*x35 - u11*x35 - u12*x32 + u12*x32*x35 - u13*x32*x35 + u6 - u6*x32 + u6*x32*x35 - u6*x35 - u7*x32*x35 + u7*x35 + u8*x32 - u8*x32*x35 + u9*x32*x35 = 0 := by linear_combination (-u10 + u10*x32 - u10*x32*x35 + u10*x35 + u11*x32*x35 - u11*x35 - u12*x32 + u12*x32*x35 - u13*x32*x35 + u6 - u6*x32 + u6*x32*x35 - u6*x35 - u7*x32*x35 + u7*x35 + u8*x32 - u8*x32*x35 + u9*x32*x35)*h87
  have h89 : y0 = y32 := by linear_combination h83 - h84 + h88
  exact h89

/-- x face difference -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((s 3) * (n 1)) = ((((u 10) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 11) - (u 10)))) + ((min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ)) * (((u 12) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 13) - (u 12)))) - ((u 10) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 11) - (u 10))))))) - (((u 6) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 7) - (u 6)))) + ((min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ)) * (((u 8) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 9) - (u 8)))) - ((u 6) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 7) - (u 6))))))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 10 14 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl), ← (Graph.input wf s u 11 15 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 12 16 rfl rfl), ← (Graph.input wf s u 13 17 rfl rfl), ← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.input wf s u 9 13 rfl rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 5) (g.valR s u 6) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 26) (g.valR s u 28) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 51) (g.valR s u 52) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 135) _ _ _ _ _ _ _ (0:ℝ) _ (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 18 (.una .rcp 3) rfl rfl) (Graph.row wf s u 3 21 (.bin .sub 1 5) rfl rfl) (Graph.row wf s u 4 22 (.bin .mul 18 21) rfl rfl) (Graph.row wf s u 5 23 (.bin .sub 2 6) rfl rfl) (Graph.row wf s u 6 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 8 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 10 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 12 30 (.bin .sub 22 8) rfl rfl) (Graph.row wf s u 13 31 (.bin .max 30 26) rfl rfl) (Graph.row wf s u 14 32 (.bin .min 31 28) rfl rfl) (Graph.row wf s u 15 33 (.bin .sub 24 9) rfl rfl) (Graph.row wf s u 16 34 (.bin .max 33 26) rfl rfl) (Graph.row wf s u 17 35 (.bin .min 34 28) rfl rfl) (Graph.row wf s u 33 51 (.bin .sub 28 32) rfl rfl) (Graph.row wf s u 34 52 (.bin .sub 28 35) rfl rfl) (Graph.row wf s u 68 86 (.bin .sub 14 10) rfl rfl) (Graph.row wf s u 69 87 (.bin .mul 51 86) rfl rfl) (Graph.row wf s u 70 88 (.bin .mul 52 87) rfl rfl) (Graph.row wf s u 71 89 (.bin .sub 15 11) rfl rfl) (Graph.row wf s u 72 90 (.bin .mul 51 89) rfl rfl) (Graph.row wf s u 73 91 (.bin .mul 35 90) rfl rfl) (Graph.row wf s u 74 92 (.bin .add 88 91) rfl rfl) (Graph.row wf s u 75 93 (.bin .sub 16 12) rfl rfl) (Graph.row wf s u 76 94 (.bin .mul 32 93) rfl rfl) (Graph.row wf s u 77 95 (.bin .mul 52 94) rfl rfl) (Graph.row wf s u 78 96 (.bin .add 92 95) rfl rfl) (Graph.row wf s u 79 97 (.bin .sub 17 13) rfl rfl) (Graph.row wf s u 80 98 (.bin .mul 32 97) rfl rfl) (Graph.row wf s u 81 99 (.bin .mul 35 98) rfl rfl) (Graph.row wf s u 82 100 (.bin .add 96 99) rfl rfl) (Graph.row wf s u 83 101 (.bin .mul 18 100) rfl rfl) (Graph.row wf s u 117 135 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (h.get 6 ⟨.ge, 3, 135⟩ rfl) rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s3 u6 u7 u8 u9 u10 u11 u12 u13 x18 x26 x28 x30 x31 x32 x33 x34 x35 x51 x52 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x134 x135 y0 y1 y2 : ℝ)
    (ex18 : x18 = s3⁻¹)
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31 : x31 = (max x30 x26))
    (ex32 : x32 = (min x31 x28))
    (ex34 : x34 = (max x33 x26))
    (ex35 : x35 = (min x34 x28))
    (ex51 : x51 = (x28 - x32))
    (ex52 : x52 = (x28 - x35))
    (ex86 : x86 = (u10 - u6))
    (ex87 : x87 = (x51 * x86))
    (ex88 : x88 = (x52 * x87))
    (ex89 : x89 = (u11 - u7))
    (ex90 : x90 = (x51 * x89))
    (ex91 : x91 = (x35 * x90))
    (ex92 : x92 = (x88 + x91))
    (ex93 : x93 = (u12 - u8))
    (ex94 : x94 = (x32 * x93))
    (ex95 : x95 = (x52 * x94))
    (ex96 : x96 = (x92 + x95))
    (ex97 : x97 = (u13 - u9))
    (ex98 : x98 = (x32 * x97))
    (ex99 : x99 = (x35 * x98))
    (ex100 : x100 = (x96 + x99))
    (ex101 : x101 = (x18 * x100))
    (ex134 : x134 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex135 : x135 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (g6 : x135 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g20 : x134 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g21 : u6 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g22 : x134 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g23 : u7 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g24 : x134 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g26 : x134 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g27 : u9 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g28 : x134 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g29 : u10 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g30 : x134 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g31 : u11 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g32 : x134 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g33 : u12 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g34 : x134 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g35 : u13 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s3 * x101))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  have bd0 : (1/4096:ℝ) ≤ s3 := by linear_combination g6 - ex135
  have bd1 : 0 < (1/4096:ℝ) := by norm_num
  have bd2 : 0 < s3 := lt_of_lt_of_le bd1 bd0
  have bd3 : y0 = x100 := by rw [ey0, ex101, ex18]; field_simp [bd2.ne']
  have bd4 : (0:ℝ) ≤ x26 := by rw [ex26]; norm_num
  have bd5 : (1:ℝ) ≤ x28 := by rw [ex28]; norm_num
  have bd6 : 0 ≤ (1:ℝ) := by norm_num
  have bd7 : 0 ≤ x28 := bd6.trans bd5
  have bd8 : 0 ≤ x32 := by rw [ex32, ex31]; exact le_min (bd4.trans (le_max_right _ _)) bd7
  have bd9 : 0 ≤ x35 := by rw [ex35, ex34]; exact le_min (bd4.trans (le_max_right _ _)) bd7
  have bd10 : (-1:ℝ) ≤ u13 := by linear_combination g34 - ex134
  have bd11 : u13 ≤ (1:ℝ) := by linear_combination g35 + ex28
  have bd12 : -(1:ℝ) ≤ (-1:ℝ) := by norm_num
  have bd13 : (1:ℝ) ≤ (1:ℝ) := by norm_num
  have bd14 : |u13| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd10, bd11.trans bd13⟩
  have bd15 : (-1:ℝ) ≤ u9 := by linear_combination g26 - ex134
  have bd16 : u9 ≤ (1:ℝ) := by linear_combination g27 + ex28
  have bd17 : |u9| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd15, bd16.trans bd13⟩
  have bd18 : (1:ℝ) + (1:ℝ) = (2:ℝ) := by norm_num
  have bd19 : |x97| ≤ (2:ℝ) := by rw [ex97, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd14 ((abs_neg u9).trans_le bd17)).trans_eq bd18)
  have bd20 : 0 ≤ x52 := by rw [ex52, ex35]; exact sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num [ex28]))
  have bd21 : (-1:ℝ) ≤ u12 := by linear_combination g32 - ex134
  have bd22 : u12 ≤ (1:ℝ) := by linear_combination g33 + ex28
  have bd23 : |u12| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd21, bd22.trans bd13⟩
  have bd24 : (-1:ℝ) ≤ u8 := by linear_combination g24 - ex134
  have bd25 : u8 ≤ (1:ℝ) := by linear_combination g25 + ex28
  have bd26 : |u8| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd24, bd25.trans bd13⟩
  have bd27 : |x93| ≤ (2:ℝ) := by rw [ex93, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd23 ((abs_neg u8).trans_le bd26)).trans_eq bd18)
  have bd28 : 0 ≤ x51 := by rw [ex51, ex32]; exact sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num [ex28]))
  have bd29 : (-1:ℝ) ≤ u11 := by linear_combination g30 - ex134
  have bd30 : u11 ≤ (1:ℝ) := by linear_combination g31 + ex28
  have bd31 : |u11| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd29, bd30.trans bd13⟩
  have bd32 : (-1:ℝ) ≤ u7 := by linear_combination g22 - ex134
  have bd33 : u7 ≤ (1:ℝ) := by linear_combination g23 + ex28
  have bd34 : |u7| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd32, bd33.trans bd13⟩
  have bd35 : |x89| ≤ (2:ℝ) := by rw [ex89, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd31 ((abs_neg u7).trans_le bd34)).trans_eq bd18)
  have bd36 : (-1:ℝ) ≤ u10 := by linear_combination g28 - ex134
  have bd37 : u10 ≤ (1:ℝ) := by linear_combination g29 + ex28
  have bd38 : |u10| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd36, bd37.trans bd13⟩
  have bd39 : (-1:ℝ) ≤ u6 := by linear_combination g20 - ex134
  have bd40 : u6 ≤ (1:ℝ) := by linear_combination g21 + ex28
  have bd41 : |u6| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd39, bd40.trans bd13⟩
  have bd42 : |x86| ≤ (2:ℝ) := by rw [ex86, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd38 ((abs_neg u6).trans_le bd41)).trans_eq bd18)
  have bd43 : (x32 * x35) + (x32 * x52) + (x51 * x35) + (x51 * x52) = 1 := by norm_num [ex52, ex51, ex28] <;> ring
  have bd44 : x100 = x97 * (x32 * x35) + x93 * (x32 * x52) + x89 * (x51 * x35) + x86 * (x51 * x52) := by norm_num [ex100, ex99, ex98, ex96, ex95, ex94, ex92, ex91, ex90, ex88, ex87] <;> ring
  have bd45 : y0 = x97 * (x32 * x35) + x93 * (x32 * x52) + x89 * (x51 * x35) + x86 * (x51 * x52) := bd3.trans bd44
  have bd46 : -(2:ℝ) ≤ y0 := by linear_combination -bd45 + (2:ℝ) * bd43 + (mul_le_mul_of_nonneg_right (abs_le.mp bd19).1 (mul_nonneg bd8 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd27).1 (mul_nonneg bd8 bd20)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd35).1 (mul_nonneg bd28 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd42).1 (mul_nonneg bd28 bd20))
  have bd47 : y0 ≤ (2:ℝ) := by linear_combination bd45 + (2:ℝ) * bd43 + (mul_le_mul_of_nonneg_right (abs_le.mp bd19).2 (mul_nonneg bd8 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd27).2 (mul_nonneg bd8 bd20)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd35).2 (mul_nonneg bd28 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd42).2 (mul_nonneg bd28 bd20))
  have bd48 : |y0| ≤ (2:ℝ) := abs_le.mpr ⟨bd46, bd47⟩
  have bd49 : y0 * y0 ≤ (2:ℝ) * (2:ℝ) := by simpa only [← pow_two, sq_abs] using mul_le_mul bd48 bd48 (abs_nonneg _) ((abs_nonneg _).trans bd48)
  rw [ey1, ey2]
  exact bd49.trans (by norm_num)

/-- x face difference bound -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((s 3) * (n 1)) * ((s 3) * (n 1))) ≤ (4:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 3 rfl)]
  exact core3 (g.valR s u 3) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 26) (g.valR s u 28) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 51) (g.valR s u 52) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 134) (g.valR s u 135) _ _ (4:ℝ) (Graph.row wf s u 0 18 (.una .rcp 3) rfl rfl) (Graph.row wf s u 8 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 10 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 31 (.bin .max 30 26) rfl rfl) (Graph.row wf s u 14 32 (.bin .min 31 28) rfl rfl) (Graph.row wf s u 16 34 (.bin .max 33 26) rfl rfl) (Graph.row wf s u 17 35 (.bin .min 34 28) rfl rfl) (Graph.row wf s u 33 51 (.bin .sub 28 32) rfl rfl) (Graph.row wf s u 34 52 (.bin .sub 28 35) rfl rfl) (Graph.row wf s u 68 86 (.bin .sub 14 10) rfl rfl) (Graph.row wf s u 69 87 (.bin .mul 51 86) rfl rfl) (Graph.row wf s u 70 88 (.bin .mul 52 87) rfl rfl) (Graph.row wf s u 71 89 (.bin .sub 15 11) rfl rfl) (Graph.row wf s u 72 90 (.bin .mul 51 89) rfl rfl) (Graph.row wf s u 73 91 (.bin .mul 35 90) rfl rfl) (Graph.row wf s u 74 92 (.bin .add 88 91) rfl rfl) (Graph.row wf s u 75 93 (.bin .sub 16 12) rfl rfl) (Graph.row wf s u 76 94 (.bin .mul 32 93) rfl rfl) (Graph.row wf s u 77 95 (.bin .mul 52 94) rfl rfl) (Graph.row wf s u 78 96 (.bin .add 92 95) rfl rfl) (Graph.row wf s u 79 97 (.bin .sub 17 13) rfl rfl) (Graph.row wf s u 80 98 (.bin .mul 32 97) rfl rfl) (Graph.row wf s u 81 99 (.bin .mul 35 98) rfl rfl) (Graph.row wf s u 82 100 (.bin .add 96 99) rfl rfl) (Graph.row wf s u 83 101 (.bin .mul 18 100) rfl rfl) (Graph.row wf s u 116 134 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (Graph.row wf s u 117 135 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (h.get 6 ⟨.ge, 3, 135⟩ rfl) (h.get 20 ⟨.ge, 10, 134⟩ rfl) (h.get 21 ⟨.le, 10, 28⟩ rfl) (h.get 22 ⟨.ge, 11, 134⟩ rfl) (h.get 23 ⟨.le, 11, 28⟩ rfl) (h.get 24 ⟨.ge, 12, 134⟩ rfl) (h.get 25 ⟨.le, 12, 28⟩ rfl) (h.get 26 ⟨.ge, 13, 134⟩ rfl) (h.get 27 ⟨.le, 13, 28⟩ rfl) (h.get 28 ⟨.ge, 14, 134⟩ rfl) (h.get 29 ⟨.le, 14, 28⟩ rfl) (h.get 30 ⟨.ge, 15, 134⟩ rfl) (h.get 31 ⟨.le, 15, 28⟩ rfl) (h.get 32 ⟨.ge, 16, 134⟩ rfl) (h.get 33 ⟨.le, 16, 28⟩ rfl) (h.get 34 ⟨.ge, 17, 134⟩ rfl) (h.get 35 ⟨.le, 17, 28⟩ rfl) rfl rfl (by norm_num)

theorem core4 (s0 s2 s3 u0 u2 u3 u5 u6 u7 u8 u9 u10 u11 u12 u13 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x33 x34 x35 x50 x52 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x135 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 : ℝ)
    (ex18 : x18 = s3⁻¹)
    (ex19 : x19 = (s0 - u0))
    (ex20 : x20 = (x18 * x19))
    (ex23 : x23 = (s2 - u2))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x20 - u3))
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = (max x25 x26))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = (min x27 x28))
    (ex33 : x33 = (x24 - u5))
    (ex34 : x34 = (max x33 x26))
    (ex35 : x35 = (min x34 x28))
    (ex50 : x50 = (x28 - x29))
    (ex52 : x52 = (x28 - x35))
    (ex102 : x102 = (u8 - u6))
    (ex103 : x103 = (x50 * x102))
    (ex104 : x104 = (x52 * x103))
    (ex105 : x105 = (u9 - u7))
    (ex106 : x106 = (x50 * x105))
    (ex107 : x107 = (x35 * x106))
    (ex108 : x108 = (x104 + x107))
    (ex109 : x109 = (u12 - u10))
    (ex110 : x110 = (x29 * x109))
    (ex111 : x111 = (x52 * x110))
    (ex112 : x112 = (x108 + x111))
    (ex113 : x113 = (u13 - u11))
    (ex114 : x114 = (x29 * x113))
    (ex115 : x115 = (x35 * x114))
    (ex116 : x116 = (x112 + x115))
    (ex117 : x117 = (x18 * x116))
    (ex135 : x135 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (g6 : x135 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s3 * x117))
    (ey1 : y1 = s3⁻¹)
    (ey2 : y2 = (s0 - u0))
    (ey3 : y3 = (y1 * y2))
    (ey4 : y4 = (s2 - u2))
    (ey5 : y5 = (y1 * y4))
    (ey6 : y6 = (y3 - u3))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey8 : y8 = (max y6 y7))
    (ey9 : y9 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey10 : y10 = (min y8 y9))
    (ey11 : y11 = (y5 - u5))
    (ey12 : y12 = (max y11 y7))
    (ey13 : y13 = (min y12 y9))
    (ey14 : y14 = (u7 - u6))
    (ey15 : y15 = (u9 - u8))
    (ey16 : y16 = (u11 - u10))
    (ey17 : y17 = (u13 - u12))
    (ey18 : y18 = (y13 * y14))
    (ey19 : y19 = (u6 + y18))
    (ey20 : y20 = (y13 * y15))
    (ey21 : y21 = (u8 + y20))
    (ey22 : y22 = (y13 * y16))
    (ey23 : y23 = (u10 + y22))
    (ey24 : y24 = (y13 * y17))
    (ey25 : y25 = (u12 + y24))
    (ey26 : y26 = (y23 - y19))
    (ey27 : y27 = (y10 * y26))
    (ey28 : y28 = (y19 + y27))
    (ey29 : y29 = (y25 - y21))
    (ey30 : y30 = (y10 * y29))
    (ey31 : y31 = (y21 + y30))
    (ey32 : y32 = (y31 - y28))
    : y0 = y32 := by
  have h4 : (0:ℝ) ≤ -1/4096 + s3 := by linear_combination g6 - ex135
  have h30 : x20 = s0*x18 - u0*x18 := by linear_combination ex20 + (x18)*ex19
  have h31 : x25 = s0*x18 - u0*x18 - u3 := by linear_combination ex25 + h30
  have h36 : x50 = 1 - x29 := by linear_combination ex50 + ex28
  have h37 : x24 = s2*x18 - u2*x18 := by linear_combination ex24 + (x18)*ex23
  have h38 : x33 = s2*x18 - u2*x18 - u5 := by linear_combination ex33 + h37
  have h43 : x52 = 1 - x35 := by linear_combination ex52 + ex28
  have h44 : x103 = -u6 + u6*x29 + u8 - u8*x29 := by linear_combination ex103 + (x102)*h36 + (1 - x29)*ex102
  have h45 : x104 = -u6 + u6*x29 - u6*x29*x35 + u6*x35 + u8 - u8*x29 + u8*x29*x35 - u8*x35 := by linear_combination ex104 + (x103)*h43 + (1 - x35)*h44
  have h46 : x106 = -u7 + u7*x29 + u9 - u9*x29 := by linear_combination ex106 + (x105)*h36 + (1 - x29)*ex105
  have h47 : x107 = u7*x29*x35 - u7*x35 - u9*x29*x35 + u9*x35 := by linear_combination ex107 + (x35)*h46
  have h48 : x108 = -u6 + u6*x29 - u6*x29*x35 + u6*x35 + u7*x29*x35 - u7*x35 + u8 - u8*x29 + u8*x29*x35 - u8*x35 - u9*x29*x35 + u9*x35 := by linear_combination ex108 + h45 + h47
  have h49 : x110 = -u10*x29 + u12*x29 := by linear_combination ex110 + (x29)*ex109
  have h50 : x111 = -u10*x29 + u10*x29*x35 + u12*x29 - u12*x29*x35 := by linear_combination ex111 + (x110)*h43 + (1 - x35)*h49
  have h51 : x112 = -u10*x29 + u10*x29*x35 + u12*x29 - u12*x29*x35 - u6 + u6*x29 - u6*x29*x35 + u6*x35 + u7*x29*x35 - u7*x35 + u8 - u8*x29 + u8*x29*x35 - u8*x35 - u9*x29*x35 + u9*x35 := by linear_combination ex112 + h48 + h50
  have h52 : x114 = -u11*x29 + u13*x29 := by linear_combination ex114 + (x29)*ex113
  have h53 : x115 = -u11*x29*x35 + u13*x29*x35 := by linear_combination ex115 + (x35)*h52
  have h54 : x116 = -u10*x29 + u10*x29*x35 - u11*x29*x35 + u12*x29 - u12*x29*x35 + u13*x29*x35 - u6 + u6*x29 - u6*x29*x35 + u6*x35 + u7*x29*x35 - u7*x35 + u8 - u8*x29 + u8*x29*x35 - u8*x35 - u9*x29*x35 + u9*x35 := by linear_combination ex116 + h51 + h53
  have h55 : x117 = -u10*x18*x29 + u10*x18*x29*x35 - u11*x18*x29*x35 + u12*x18*x29 - u12*x18*x29*x35 + u13*x18*x29*x35 - u6*x18 + u6*x18*x29 - u6*x18*x29*x35 + u6*x18*x35 + u7*x18*x29*x35 - u7*x18*x35 + u8*x18 - u8*x18*x29 + u8*x18*x29*x35 - u8*x18*x35 - u9*x18*x29*x35 + u9*x18*x35 := by linear_combination ex117 + (x18)*h54
  have h56 : y1 = x18 := ey1.trans ((congrArg Inv.inv (rfl : s3 = s3)).trans ex18.symm)
  have h57 : y5 = s2*x18 - u2*x18 := by linear_combination ey5 + (y4)*h56 + (x18)*ey4
  have h58 : y11 = s2*x18 - u2*x18 - u5 := by linear_combination ey11 + h57
  have h59 : y11 = x33 := by linear_combination h58 - h38
  have h60 : y7 = x26 := by linear_combination ey7 - ex26
  have h61 : y12 = x34 := ey12.trans ((congrArg₂ max h59 h60).trans ex34.symm)
  have h62 : y9 = x28 := by linear_combination ey9 - ex28
  have h63 : y13 = x35 := ey13.trans ((congrArg₂ min h61 h62).trans ex35.symm)
  have h64 : y18 = -u6*x35 + u7*x35 := by linear_combination ey18 + (y14)*h63 + (x35)*ey14
  have h65 : y19 = u6 - u6*x35 + u7*x35 := by linear_combination ey19 + h64
  have h66 : y20 = -u8*x35 + u9*x35 := by linear_combination ey20 + (y15)*h63 + (x35)*ey15
  have h67 : y21 = u8 - u8*x35 + u9*x35 := by linear_combination ey21 + h66
  have h68 : y22 = -u10*x35 + u11*x35 := by linear_combination ey22 + (y16)*h63 + (x35)*ey16
  have h69 : y23 = u10 - u10*x35 + u11*x35 := by linear_combination ey23 + h68
  have h70 : y24 = -u12*x35 + u13*x35 := by linear_combination ey24 + (y17)*h63 + (x35)*ey17
  have h71 : y25 = u12 - u12*x35 + u13*x35 := by linear_combination ey25 + h70
  have h72 : y26 = u10 - u10*x35 + u11*x35 - u6 + u6*x35 - u7*x35 := by linear_combination ey26 + h69 - h65
  have h73 : y3 = s0*x18 - u0*x18 := by linear_combination ey3 + (y2)*h56 + (x18)*ey2
  have h74 : y6 = s0*x18 - u0*x18 - u3 := by linear_combination ey6 + h73
  have h75 : y6 = x25 := by linear_combination h74 - h31
  have h76 : y8 = x27 := ey8.trans ((congrArg₂ max h75 h60).trans ex27.symm)
  have h77 : y10 = x29 := ey10.trans ((congrArg₂ min h76 h62).trans ex29.symm)
  have h78 : y27 = u10*x29 - u10*x29*x35 + u11*x29*x35 - u6*x29 + u6*x29*x35 - u7*x29*x35 := by linear_combination ey27 + (y26)*h77 + (x29)*h72
  have h79 : y28 = u10*x29 - u10*x29*x35 + u11*x29*x35 + u6 - u6*x29 + u6*x29*x35 - u6*x35 - u7*x29*x35 + u7*x35 := by linear_combination ey28 + h65 + h78
  have h80 : y29 = u12 - u12*x35 + u13*x35 - u8 + u8*x35 - u9*x35 := by linear_combination ey29 + h71 - h67
  have h81 : y30 = u12*x29 - u12*x29*x35 + u13*x29*x35 - u8*x29 + u8*x29*x35 - u9*x29*x35 := by linear_combination ey30 + (y29)*h77 + (x29)*h80
  have h82 : y31 = u12*x29 - u12*x29*x35 + u13*x29*x35 + u8 - u8*x29 + u8*x29*x35 - u8*x35 - u9*x29*x35 + u9*x35 := by linear_combination ey31 + h67 + h81
  have h83 : y0 = -s3*u10*x18*x29 + s3*u10*x18*x29*x35 - s3*u11*x18*x29*x35 + s3*u12*x18*x29 - s3*u12*x18*x29*x35 + s3*u13*x18*x29*x35 - s3*u6*x18 + s3*u6*x18*x29 - s3*u6*x18*x29*x35 + s3*u6*x18*x35 + s3*u7*x18*x29*x35 - s3*u7*x18*x35 + s3*u8*x18 - s3*u8*x18*x29 + s3*u8*x18*x29*x35 - s3*u8*x18*x35 - s3*u9*x18*x29*x35 + s3*u9*x18*x35 := by linear_combination ey0 + (s3)*h55
  have h84 : y32 = -u10*x29 + u10*x29*x35 - u11*x29*x35 + u12*x29 - u12*x29*x35 + u13*x29*x35 - u6 + u6*x29 - u6*x29*x35 + u6*x35 + u7*x29*x35 - u7*x35 + u8 - u8*x29 + u8*x29*x35 - u8*x35 - u9*x29*x35 + u9*x35 := by linear_combination ey32 + h82 - h79
  have h85 : (0:ℝ) < s3 := by linear_combination h4
  have h86 : (s3)*x18 = 1 := by linear_combination (rcp_rel ex18 h85.ne')
  have h87 : 1 - s3*x18 = 0 := zero_of_mul (pow_pos h85 1).ne' (by linear_combination ((-s3)*(s3)^(0:ℕ)*(((s3)*x18)^(0:ℕ)))*h86)
  have h88 : -s3*u10*x18*x29 + s3*u10*x18*x29*x35 - s3*u11*x18*x29*x35 + s3*u12*x18*x29 - s3*u12*x18*x29*x35 + s3*u13*x18*x29*x35 - s3*u6*x18 + s3*u6*x18*x29 - s3*u6*x18*x29*x35 + s3*u6*x18*x35 + s3*u7*x18*x29*x35 - s3*u7*x18*x35 + s3*u8*x18 - s3*u8*x18*x29 + s3*u8*x18*x29*x35 - s3*u8*x18*x35 - s3*u9*x18*x29*x35 + s3*u9*x18*x35 + u10*x29 - u10*x29*x35 + u11*x29*x35 - u12*x29 + u12*x29*x35 - u13*x29*x35 + u6 - u6*x29 + u6*x29*x35 - u6*x35 - u7*x29*x35 + u7*x35 - u8 + u8*x29 - u8*x29*x35 + u8*x35 + u9*x29*x35 - u9*x35 = 0 := by linear_combination (u10*x29 - u10*x29*x35 + u11*x29*x35 - u12*x29 + u12*x29*x35 - u13*x29*x35 + u6 - u6*x29 + u6*x29*x35 - u6*x35 - u7*x29*x35 + u7*x35 - u8 + u8*x29 - u8*x29*x35 + u8*x35 + u9*x29*x35 - u9*x35)*h87
  have h89 : y0 = y32 := by linear_combination h83 - h84 + h88
  exact h89

/-- y face difference -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((s 3) * (n 2)) = ((((u 8) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 9) - (u 8)))) + ((min (max (((s 3)⁻¹ * ((s 0) - (u 0))) - (u 3)) (0:ℝ)) (1:ℝ)) * (((u 12) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 13) - (u 12)))) - ((u 8) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 9) - (u 8))))))) - (((u 6) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 7) - (u 6)))) + ((min (max (((s 3)⁻¹ * ((s 0) - (u 0))) - (u 3)) (0:ℝ)) (1:ℝ)) * (((u 10) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 11) - (u 10)))) - ((u 6) + ((min (max (((s 3)⁻¹ * ((s 2) - (u 2))) - (u 5)) (0:ℝ)) (1:ℝ)) * ((u 7) - (u 6))))))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl), ← (Graph.input wf s u 9 13 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 12 16 rfl rfl), ← (Graph.input wf s u 13 17 rfl rfl), ← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.input wf s u 10 14 rfl rfl), ← (Graph.input wf s u 11 15 rfl rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 50) (g.valR s u 52) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 135) _ _ _ _ _ _ _ (0:ℝ) _ (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 18 (.una .rcp 3) rfl rfl) (Graph.row wf s u 1 19 (.bin .sub 0 4) rfl rfl) (Graph.row wf s u 2 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 5 23 (.bin .sub 2 6) rfl rfl) (Graph.row wf s u 6 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 7 25 (.bin .sub 20 7) rfl rfl) (Graph.row wf s u 8 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 27 (.bin .max 25 26) rfl rfl) (Graph.row wf s u 10 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 11 29 (.bin .min 27 28) rfl rfl) (Graph.row wf s u 15 33 (.bin .sub 24 9) rfl rfl) (Graph.row wf s u 16 34 (.bin .max 33 26) rfl rfl) (Graph.row wf s u 17 35 (.bin .min 34 28) rfl rfl) (Graph.row wf s u 32 50 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 34 52 (.bin .sub 28 35) rfl rfl) (Graph.row wf s u 84 102 (.bin .sub 12 10) rfl rfl) (Graph.row wf s u 85 103 (.bin .mul 50 102) rfl rfl) (Graph.row wf s u 86 104 (.bin .mul 52 103) rfl rfl) (Graph.row wf s u 87 105 (.bin .sub 13 11) rfl rfl) (Graph.row wf s u 88 106 (.bin .mul 50 105) rfl rfl) (Graph.row wf s u 89 107 (.bin .mul 35 106) rfl rfl) (Graph.row wf s u 90 108 (.bin .add 104 107) rfl rfl) (Graph.row wf s u 91 109 (.bin .sub 16 14) rfl rfl) (Graph.row wf s u 92 110 (.bin .mul 29 109) rfl rfl) (Graph.row wf s u 93 111 (.bin .mul 52 110) rfl rfl) (Graph.row wf s u 94 112 (.bin .add 108 111) rfl rfl) (Graph.row wf s u 95 113 (.bin .sub 17 15) rfl rfl) (Graph.row wf s u 96 114 (.bin .mul 29 113) rfl rfl) (Graph.row wf s u 97 115 (.bin .mul 35 114) rfl rfl) (Graph.row wf s u 98 116 (.bin .add 112 115) rfl rfl) (Graph.row wf s u 99 117 (.bin .mul 18 116) rfl rfl) (Graph.row wf s u 117 135 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (h.get 6 ⟨.ge, 3, 135⟩ rfl) rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (s3 u6 u7 u8 u9 u10 u11 u12 u13 x18 x25 x26 x27 x28 x29 x33 x34 x35 x50 x52 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x134 x135 y0 y1 y2 : ℝ)
    (ex18 : x18 = s3⁻¹)
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = (max x25 x26))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = (min x27 x28))
    (ex34 : x34 = (max x33 x26))
    (ex35 : x35 = (min x34 x28))
    (ex50 : x50 = (x28 - x29))
    (ex52 : x52 = (x28 - x35))
    (ex102 : x102 = (u8 - u6))
    (ex103 : x103 = (x50 * x102))
    (ex104 : x104 = (x52 * x103))
    (ex105 : x105 = (u9 - u7))
    (ex106 : x106 = (x50 * x105))
    (ex107 : x107 = (x35 * x106))
    (ex108 : x108 = (x104 + x107))
    (ex109 : x109 = (u12 - u10))
    (ex110 : x110 = (x29 * x109))
    (ex111 : x111 = (x52 * x110))
    (ex112 : x112 = (x108 + x111))
    (ex113 : x113 = (u13 - u11))
    (ex114 : x114 = (x29 * x113))
    (ex115 : x115 = (x35 * x114))
    (ex116 : x116 = (x112 + x115))
    (ex117 : x117 = (x18 * x116))
    (ex134 : x134 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex135 : x135 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (g6 : x135 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g20 : x134 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g21 : u6 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g22 : x134 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g23 : u7 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g24 : x134 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g26 : x134 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g27 : u9 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g28 : x134 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g29 : u10 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g30 : x134 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g31 : u11 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g32 : x134 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g33 : u12 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g34 : x134 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g35 : u13 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s3 * x117))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  have bd0 : (1/4096:ℝ) ≤ s3 := by linear_combination g6 - ex135
  have bd1 : 0 < (1/4096:ℝ) := by norm_num
  have bd2 : 0 < s3 := lt_of_lt_of_le bd1 bd0
  have bd3 : y0 = x116 := by rw [ey0, ex117, ex18]; field_simp [bd2.ne']
  have bd4 : (0:ℝ) ≤ x26 := by rw [ex26]; norm_num
  have bd5 : (1:ℝ) ≤ x28 := by rw [ex28]; norm_num
  have bd6 : 0 ≤ (1:ℝ) := by norm_num
  have bd7 : 0 ≤ x28 := bd6.trans bd5
  have bd8 : 0 ≤ x29 := by rw [ex29, ex27]; exact le_min (bd4.trans (le_max_right _ _)) bd7
  have bd9 : 0 ≤ x35 := by rw [ex35, ex34]; exact le_min (bd4.trans (le_max_right _ _)) bd7
  have bd10 : (-1:ℝ) ≤ u13 := by linear_combination g34 - ex134
  have bd11 : u13 ≤ (1:ℝ) := by linear_combination g35 + ex28
  have bd12 : -(1:ℝ) ≤ (-1:ℝ) := by norm_num
  have bd13 : (1:ℝ) ≤ (1:ℝ) := by norm_num
  have bd14 : |u13| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd10, bd11.trans bd13⟩
  have bd15 : (-1:ℝ) ≤ u11 := by linear_combination g30 - ex134
  have bd16 : u11 ≤ (1:ℝ) := by linear_combination g31 + ex28
  have bd17 : |u11| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd15, bd16.trans bd13⟩
  have bd18 : (1:ℝ) + (1:ℝ) = (2:ℝ) := by norm_num
  have bd19 : |x113| ≤ (2:ℝ) := by rw [ex113, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd14 ((abs_neg u11).trans_le bd17)).trans_eq bd18)
  have bd20 : 0 ≤ x52 := by rw [ex52, ex35]; exact sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num [ex28]))
  have bd21 : (-1:ℝ) ≤ u12 := by linear_combination g32 - ex134
  have bd22 : u12 ≤ (1:ℝ) := by linear_combination g33 + ex28
  have bd23 : |u12| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd21, bd22.trans bd13⟩
  have bd24 : (-1:ℝ) ≤ u10 := by linear_combination g28 - ex134
  have bd25 : u10 ≤ (1:ℝ) := by linear_combination g29 + ex28
  have bd26 : |u10| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd24, bd25.trans bd13⟩
  have bd27 : |x109| ≤ (2:ℝ) := by rw [ex109, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd23 ((abs_neg u10).trans_le bd26)).trans_eq bd18)
  have bd28 : 0 ≤ x50 := by rw [ex50, ex29]; exact sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num [ex28]))
  have bd29 : (-1:ℝ) ≤ u9 := by linear_combination g26 - ex134
  have bd30 : u9 ≤ (1:ℝ) := by linear_combination g27 + ex28
  have bd31 : |u9| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd29, bd30.trans bd13⟩
  have bd32 : (-1:ℝ) ≤ u7 := by linear_combination g22 - ex134
  have bd33 : u7 ≤ (1:ℝ) := by linear_combination g23 + ex28
  have bd34 : |u7| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd32, bd33.trans bd13⟩
  have bd35 : |x105| ≤ (2:ℝ) := by rw [ex105, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd31 ((abs_neg u7).trans_le bd34)).trans_eq bd18)
  have bd36 : (-1:ℝ) ≤ u8 := by linear_combination g24 - ex134
  have bd37 : u8 ≤ (1:ℝ) := by linear_combination g25 + ex28
  have bd38 : |u8| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd36, bd37.trans bd13⟩
  have bd39 : (-1:ℝ) ≤ u6 := by linear_combination g20 - ex134
  have bd40 : u6 ≤ (1:ℝ) := by linear_combination g21 + ex28
  have bd41 : |u6| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd39, bd40.trans bd13⟩
  have bd42 : |x102| ≤ (2:ℝ) := by rw [ex102, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd38 ((abs_neg u6).trans_le bd41)).trans_eq bd18)
  have bd43 : (x29 * x35) + (x29 * x52) + (x50 * x35) + (x50 * x52) = 1 := by norm_num [ex52, ex50, ex28] <;> ring
  have bd44 : x116 = x113 * (x29 * x35) + x109 * (x29 * x52) + x105 * (x50 * x35) + x102 * (x50 * x52) := by norm_num [ex116, ex115, ex114, ex112, ex111, ex110, ex108, ex107, ex106, ex104, ex103] <;> ring
  have bd45 : y0 = x113 * (x29 * x35) + x109 * (x29 * x52) + x105 * (x50 * x35) + x102 * (x50 * x52) := bd3.trans bd44
  have bd46 : -(2:ℝ) ≤ y0 := by linear_combination -bd45 + (2:ℝ) * bd43 + (mul_le_mul_of_nonneg_right (abs_le.mp bd19).1 (mul_nonneg bd8 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd27).1 (mul_nonneg bd8 bd20)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd35).1 (mul_nonneg bd28 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd42).1 (mul_nonneg bd28 bd20))
  have bd47 : y0 ≤ (2:ℝ) := by linear_combination bd45 + (2:ℝ) * bd43 + (mul_le_mul_of_nonneg_right (abs_le.mp bd19).2 (mul_nonneg bd8 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd27).2 (mul_nonneg bd8 bd20)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd35).2 (mul_nonneg bd28 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd42).2 (mul_nonneg bd28 bd20))
  have bd48 : |y0| ≤ (2:ℝ) := abs_le.mpr ⟨bd46, bd47⟩
  have bd49 : y0 * y0 ≤ (2:ℝ) * (2:ℝ) := by simpa only [← pow_two, sq_abs] using mul_le_mul bd48 bd48 (abs_nonneg _) ((abs_nonneg _).trans bd48)
  rw [ey1, ey2]
  exact bd49.trans (by norm_num)

/-- y face difference bound -/
def Fact5 (s u n : Nat → ℝ) : Prop := (((s 3) * (n 2)) * ((s 3) * (n 2))) ≤ (4:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 3 rfl)]
  exact core5 (g.valR s u 3) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 50) (g.valR s u 52) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 134) (g.valR s u 135) _ _ (4:ℝ) (Graph.row wf s u 0 18 (.una .rcp 3) rfl rfl) (Graph.row wf s u 8 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 27 (.bin .max 25 26) rfl rfl) (Graph.row wf s u 10 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 11 29 (.bin .min 27 28) rfl rfl) (Graph.row wf s u 16 34 (.bin .max 33 26) rfl rfl) (Graph.row wf s u 17 35 (.bin .min 34 28) rfl rfl) (Graph.row wf s u 32 50 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 34 52 (.bin .sub 28 35) rfl rfl) (Graph.row wf s u 84 102 (.bin .sub 12 10) rfl rfl) (Graph.row wf s u 85 103 (.bin .mul 50 102) rfl rfl) (Graph.row wf s u 86 104 (.bin .mul 52 103) rfl rfl) (Graph.row wf s u 87 105 (.bin .sub 13 11) rfl rfl) (Graph.row wf s u 88 106 (.bin .mul 50 105) rfl rfl) (Graph.row wf s u 89 107 (.bin .mul 35 106) rfl rfl) (Graph.row wf s u 90 108 (.bin .add 104 107) rfl rfl) (Graph.row wf s u 91 109 (.bin .sub 16 14) rfl rfl) (Graph.row wf s u 92 110 (.bin .mul 29 109) rfl rfl) (Graph.row wf s u 93 111 (.bin .mul 52 110) rfl rfl) (Graph.row wf s u 94 112 (.bin .add 108 111) rfl rfl) (Graph.row wf s u 95 113 (.bin .sub 17 15) rfl rfl) (Graph.row wf s u 96 114 (.bin .mul 29 113) rfl rfl) (Graph.row wf s u 97 115 (.bin .mul 35 114) rfl rfl) (Graph.row wf s u 98 116 (.bin .add 112 115) rfl rfl) (Graph.row wf s u 99 117 (.bin .mul 18 116) rfl rfl) (Graph.row wf s u 116 134 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (Graph.row wf s u 117 135 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (h.get 6 ⟨.ge, 3, 135⟩ rfl) (h.get 20 ⟨.ge, 10, 134⟩ rfl) (h.get 21 ⟨.le, 10, 28⟩ rfl) (h.get 22 ⟨.ge, 11, 134⟩ rfl) (h.get 23 ⟨.le, 11, 28⟩ rfl) (h.get 24 ⟨.ge, 12, 134⟩ rfl) (h.get 25 ⟨.le, 12, 28⟩ rfl) (h.get 26 ⟨.ge, 13, 134⟩ rfl) (h.get 27 ⟨.le, 13, 28⟩ rfl) (h.get 28 ⟨.ge, 14, 134⟩ rfl) (h.get 29 ⟨.le, 14, 28⟩ rfl) (h.get 30 ⟨.ge, 15, 134⟩ rfl) (h.get 31 ⟨.le, 15, 28⟩ rfl) (h.get 32 ⟨.ge, 16, 134⟩ rfl) (h.get 33 ⟨.le, 16, 28⟩ rfl) (h.get 34 ⟨.ge, 17, 134⟩ rfl) (h.get 35 ⟨.le, 17, 28⟩ rfl) rfl rfl (by norm_num)

theorem core6 (s0 s1 s3 u0 u1 u3 u4 u6 u7 u8 u9 u10 u11 u12 u13 x18 x19 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 x32 x50 x51 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 x135 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 : ℝ)
    (ex18 : x18 = s3⁻¹)
    (ex19 : x19 = (s0 - u0))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = (s1 - u1))
    (ex22 : x22 = (x18 * x21))
    (ex25 : x25 = (x20 - u3))
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = (max x25 x26))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = (min x27 x28))
    (ex30 : x30 = (x22 - u4))
    (ex31 : x31 = (max x30 x26))
    (ex32 : x32 = (min x31 x28))
    (ex50 : x50 = (x28 - x29))
    (ex51 : x51 = (x28 - x32))
    (ex118 : x118 = (u7 - u6))
    (ex119 : x119 = (x50 * x118))
    (ex120 : x120 = (x51 * x119))
    (ex121 : x121 = (u9 - u8))
    (ex122 : x122 = (x50 * x121))
    (ex123 : x123 = (x32 * x122))
    (ex124 : x124 = (x120 + x123))
    (ex125 : x125 = (u11 - u10))
    (ex126 : x126 = (x29 * x125))
    (ex127 : x127 = (x51 * x126))
    (ex128 : x128 = (x124 + x127))
    (ex129 : x129 = (u13 - u12))
    (ex130 : x130 = (x29 * x129))
    (ex131 : x131 = (x32 * x130))
    (ex132 : x132 = (x128 + x131))
    (ex133 : x133 = (x18 * x132))
    (ex135 : x135 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (g6 : x135 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s3 * x133))
    (ey1 : y1 = s3⁻¹)
    (ey2 : y2 = (s0 - u0))
    (ey3 : y3 = (y1 * y2))
    (ey4 : y4 = (s1 - u1))
    (ey5 : y5 = (y1 * y4))
    (ey6 : y6 = (y3 - u3))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey8 : y8 = (max y6 y7))
    (ey9 : y9 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey10 : y10 = (min y8 y9))
    (ey11 : y11 = (y5 - u4))
    (ey12 : y12 = (max y11 y7))
    (ey13 : y13 = (min y12 y9))
    (ey14 : y14 = (u8 - u6))
    (ey15 : y15 = (u9 - u7))
    (ey16 : y16 = (u12 - u10))
    (ey17 : y17 = (u13 - u11))
    (ey18 : y18 = (y13 * y14))
    (ey19 : y19 = (u6 + y18))
    (ey20 : y20 = (y13 * y16))
    (ey21 : y21 = (u10 + y20))
    (ey22 : y22 = (y21 - y19))
    (ey23 : y23 = (y10 * y22))
    (ey24 : y24 = (y19 + y23))
    (ey25 : y25 = (y13 * y15))
    (ey26 : y26 = (u7 + y25))
    (ey27 : y27 = (y13 * y17))
    (ey28 : y28 = (u11 + y27))
    (ey29 : y29 = (y28 - y26))
    (ey30 : y30 = (y10 * y29))
    (ey31 : y31 = (y26 + y30))
    (ey32 : y32 = (y31 - y24))
    : y0 = y32 := by
  have h4 : (0:ℝ) ≤ -1/4096 + s3 := by linear_combination g6 - ex135
  have h30 : x20 = s0*x18 - u0*x18 := by linear_combination ex20 + (x18)*ex19
  have h31 : x25 = s0*x18 - u0*x18 - u3 := by linear_combination ex25 + h30
  have h36 : x50 = 1 - x29 := by linear_combination ex50 + ex28
  have h37 : x22 = s1*x18 - u1*x18 := by linear_combination ex22 + (x18)*ex21
  have h38 : x30 = s1*x18 - u1*x18 - u4 := by linear_combination ex30 + h37
  have h43 : x51 = 1 - x32 := by linear_combination ex51 + ex28
  have h44 : x119 = -u6 + u6*x29 + u7 - u7*x29 := by linear_combination ex119 + (x118)*h36 + (1 - x29)*ex118
  have h45 : x120 = -u6 + u6*x29 - u6*x29*x32 + u6*x32 + u7 - u7*x29 + u7*x29*x32 - u7*x32 := by linear_combination ex120 + (x119)*h43 + (1 - x32)*h44
  have h46 : x122 = -u8 + u8*x29 + u9 - u9*x29 := by linear_combination ex122 + (x121)*h36 + (1 - x29)*ex121
  have h47 : x123 = u8*x29*x32 - u8*x32 - u9*x29*x32 + u9*x32 := by linear_combination ex123 + (x32)*h46
  have h48 : x124 = -u6 + u6*x29 - u6*x29*x32 + u6*x32 + u7 - u7*x29 + u7*x29*x32 - u7*x32 + u8*x29*x32 - u8*x32 - u9*x29*x32 + u9*x32 := by linear_combination ex124 + h45 + h47
  have h49 : x126 = -u10*x29 + u11*x29 := by linear_combination ex126 + (x29)*ex125
  have h50 : x127 = -u10*x29 + u10*x29*x32 + u11*x29 - u11*x29*x32 := by linear_combination ex127 + (x126)*h43 + (1 - x32)*h49
  have h51 : x128 = -u10*x29 + u10*x29*x32 + u11*x29 - u11*x29*x32 - u6 + u6*x29 - u6*x29*x32 + u6*x32 + u7 - u7*x29 + u7*x29*x32 - u7*x32 + u8*x29*x32 - u8*x32 - u9*x29*x32 + u9*x32 := by linear_combination ex128 + h48 + h50
  have h52 : x130 = -u12*x29 + u13*x29 := by linear_combination ex130 + (x29)*ex129
  have h53 : x131 = -u12*x29*x32 + u13*x29*x32 := by linear_combination ex131 + (x32)*h52
  have h54 : x132 = -u10*x29 + u10*x29*x32 + u11*x29 - u11*x29*x32 - u12*x29*x32 + u13*x29*x32 - u6 + u6*x29 - u6*x29*x32 + u6*x32 + u7 - u7*x29 + u7*x29*x32 - u7*x32 + u8*x29*x32 - u8*x32 - u9*x29*x32 + u9*x32 := by linear_combination ex132 + h51 + h53
  have h55 : x133 = -u10*x18*x29 + u10*x18*x29*x32 + u11*x18*x29 - u11*x18*x29*x32 - u12*x18*x29*x32 + u13*x18*x29*x32 - u6*x18 + u6*x18*x29 - u6*x18*x29*x32 + u6*x18*x32 + u7*x18 - u7*x18*x29 + u7*x18*x29*x32 - u7*x18*x32 + u8*x18*x29*x32 - u8*x18*x32 - u9*x18*x29*x32 + u9*x18*x32 := by linear_combination ex133 + (x18)*h54
  have h56 : y1 = x18 := ey1.trans ((congrArg Inv.inv (rfl : s3 = s3)).trans ex18.symm)
  have h57 : y5 = s1*x18 - u1*x18 := by linear_combination ey5 + (y4)*h56 + (x18)*ey4
  have h58 : y11 = s1*x18 - u1*x18 - u4 := by linear_combination ey11 + h57
  have h59 : y11 = x30 := by linear_combination h58 - h38
  have h60 : y7 = x26 := by linear_combination ey7 - ex26
  have h61 : y12 = x31 := ey12.trans ((congrArg₂ max h59 h60).trans ex31.symm)
  have h62 : y9 = x28 := by linear_combination ey9 - ex28
  have h63 : y13 = x32 := ey13.trans ((congrArg₂ min h61 h62).trans ex32.symm)
  have h64 : y18 = -u6*x32 + u8*x32 := by linear_combination ey18 + (y14)*h63 + (x32)*ey14
  have h65 : y19 = u6 - u6*x32 + u8*x32 := by linear_combination ey19 + h64
  have h66 : y20 = -u10*x32 + u12*x32 := by linear_combination ey20 + (y16)*h63 + (x32)*ey16
  have h67 : y21 = u10 - u10*x32 + u12*x32 := by linear_combination ey21 + h66
  have h68 : y22 = u10 - u10*x32 + u12*x32 - u6 + u6*x32 - u8*x32 := by linear_combination ey22 + h67 - h65
  have h69 : y3 = s0*x18 - u0*x18 := by linear_combination ey3 + (y2)*h56 + (x18)*ey2
  have h70 : y6 = s0*x18 - u0*x18 - u3 := by linear_combination ey6 + h69
  have h71 : y6 = x25 := by linear_combination h70 - h31
  have h72 : y8 = x27 := ey8.trans ((congrArg₂ max h71 h60).trans ex27.symm)
  have h73 : y10 = x29 := ey10.trans ((congrArg₂ min h72 h62).trans ex29.symm)
  have h74 : y23 = u10*x29 - u10*x29*x32 + u12*x29*x32 - u6*x29 + u6*x29*x32 - u8*x29*x32 := by linear_combination ey23 + (y22)*h73 + (x29)*h68
  have h75 : y24 = u10*x29 - u10*x29*x32 + u12*x29*x32 + u6 - u6*x29 + u6*x29*x32 - u6*x32 - u8*x29*x32 + u8*x32 := by linear_combination ey24 + h65 + h74
  have h76 : y25 = -u7*x32 + u9*x32 := by linear_combination ey25 + (y15)*h63 + (x32)*ey15
  have h77 : y26 = u7 - u7*x32 + u9*x32 := by linear_combination ey26 + h76
  have h78 : y27 = -u11*x32 + u13*x32 := by linear_combination ey27 + (y17)*h63 + (x32)*ey17
  have h79 : y28 = u11 - u11*x32 + u13*x32 := by linear_combination ey28 + h78
  have h80 : y29 = u11 - u11*x32 + u13*x32 - u7 + u7*x32 - u9*x32 := by linear_combination ey29 + h79 - h77
  have h81 : y30 = u11*x29 - u11*x29*x32 + u13*x29*x32 - u7*x29 + u7*x29*x32 - u9*x29*x32 := by linear_combination ey30 + (y29)*h73 + (x29)*h80
  have h82 : y31 = u11*x29 - u11*x29*x32 + u13*x29*x32 + u7 - u7*x29 + u7*x29*x32 - u7*x32 - u9*x29*x32 + u9*x32 := by linear_combination ey31 + h77 + h81
  have h83 : y0 = -s3*u10*x18*x29 + s3*u10*x18*x29*x32 + s3*u11*x18*x29 - s3*u11*x18*x29*x32 - s3*u12*x18*x29*x32 + s3*u13*x18*x29*x32 - s3*u6*x18 + s3*u6*x18*x29 - s3*u6*x18*x29*x32 + s3*u6*x18*x32 + s3*u7*x18 - s3*u7*x18*x29 + s3*u7*x18*x29*x32 - s3*u7*x18*x32 + s3*u8*x18*x29*x32 - s3*u8*x18*x32 - s3*u9*x18*x29*x32 + s3*u9*x18*x32 := by linear_combination ey0 + (s3)*h55
  have h84 : y32 = -u10*x29 + u10*x29*x32 + u11*x29 - u11*x29*x32 - u12*x29*x32 + u13*x29*x32 - u6 + u6*x29 - u6*x29*x32 + u6*x32 + u7 - u7*x29 + u7*x29*x32 - u7*x32 + u8*x29*x32 - u8*x32 - u9*x29*x32 + u9*x32 := by linear_combination ey32 + h82 - h75
  have h85 : (0:ℝ) < s3 := by linear_combination h4
  have h86 : (s3)*x18 = 1 := by linear_combination (rcp_rel ex18 h85.ne')
  have h87 : 1 - s3*x18 = 0 := zero_of_mul (pow_pos h85 1).ne' (by linear_combination ((-s3)*(s3)^(0:ℕ)*(((s3)*x18)^(0:ℕ)))*h86)
  have h88 : -s3*u10*x18*x29 + s3*u10*x18*x29*x32 + s3*u11*x18*x29 - s3*u11*x18*x29*x32 - s3*u12*x18*x29*x32 + s3*u13*x18*x29*x32 - s3*u6*x18 + s3*u6*x18*x29 - s3*u6*x18*x29*x32 + s3*u6*x18*x32 + s3*u7*x18 - s3*u7*x18*x29 + s3*u7*x18*x29*x32 - s3*u7*x18*x32 + s3*u8*x18*x29*x32 - s3*u8*x18*x32 - s3*u9*x18*x29*x32 + s3*u9*x18*x32 + u10*x29 - u10*x29*x32 - u11*x29 + u11*x29*x32 + u12*x29*x32 - u13*x29*x32 + u6 - u6*x29 + u6*x29*x32 - u6*x32 - u7 + u7*x29 - u7*x29*x32 + u7*x32 - u8*x29*x32 + u8*x32 + u9*x29*x32 - u9*x32 = 0 := by linear_combination (u10*x29 - u10*x29*x32 - u11*x29 + u11*x29*x32 + u12*x29*x32 - u13*x29*x32 + u6 - u6*x29 + u6*x29*x32 - u6*x32 - u7 + u7*x29 - u7*x29*x32 + u7*x32 - u8*x29*x32 + u8*x32 + u9*x29*x32 - u9*x32)*h87
  have h89 : y0 = y32 := by linear_combination h83 - h84 + h88
  exact h89

/-- z face difference -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((s 3) * (n 3)) = ((((u 7) + ((min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ)) * ((u 9) - (u 7)))) + ((min (max (((s 3)⁻¹ * ((s 0) - (u 0))) - (u 3)) (0:ℝ)) (1:ℝ)) * (((u 11) + ((min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ)) * ((u 13) - (u 11)))) - ((u 7) + ((min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ)) * ((u 9) - (u 7))))))) - (((u 6) + ((min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ)) * ((u 8) - (u 6)))) + ((min (max (((s 3)⁻¹ * ((s 0) - (u 0))) - (u 3)) (0:ℝ)) (1:ℝ)) * (((u 10) + ((min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ)) * ((u 12) - (u 10)))) - ((u 6) + ((min (max (((s 3)⁻¹ * ((s 1) - (u 1))) - (u 4)) (0:ℝ)) (1:ℝ)) * ((u 8) - (u 6))))))))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 9 13 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 11 15 rfl rfl), ← (Graph.input wf s u 13 17 rfl rfl), ← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.input wf s u 10 14 rfl rfl), ← (Graph.input wf s u 12 16 rfl rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 50) (g.valR s u 51) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 130) (g.valR s u 131) (g.valR s u 132) (g.valR s u 133) (g.valR s u 135) _ _ _ _ _ _ _ (0:ℝ) _ (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 18 (.una .rcp 3) rfl rfl) (Graph.row wf s u 1 19 (.bin .sub 0 4) rfl rfl) (Graph.row wf s u 2 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 3 21 (.bin .sub 1 5) rfl rfl) (Graph.row wf s u 4 22 (.bin .mul 18 21) rfl rfl) (Graph.row wf s u 7 25 (.bin .sub 20 7) rfl rfl) (Graph.row wf s u 8 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 27 (.bin .max 25 26) rfl rfl) (Graph.row wf s u 10 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 11 29 (.bin .min 27 28) rfl rfl) (Graph.row wf s u 12 30 (.bin .sub 22 8) rfl rfl) (Graph.row wf s u 13 31 (.bin .max 30 26) rfl rfl) (Graph.row wf s u 14 32 (.bin .min 31 28) rfl rfl) (Graph.row wf s u 32 50 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 33 51 (.bin .sub 28 32) rfl rfl) (Graph.row wf s u 100 118 (.bin .sub 11 10) rfl rfl) (Graph.row wf s u 101 119 (.bin .mul 50 118) rfl rfl) (Graph.row wf s u 102 120 (.bin .mul 51 119) rfl rfl) (Graph.row wf s u 103 121 (.bin .sub 13 12) rfl rfl) (Graph.row wf s u 104 122 (.bin .mul 50 121) rfl rfl) (Graph.row wf s u 105 123 (.bin .mul 32 122) rfl rfl) (Graph.row wf s u 106 124 (.bin .add 120 123) rfl rfl) (Graph.row wf s u 107 125 (.bin .sub 15 14) rfl rfl) (Graph.row wf s u 108 126 (.bin .mul 29 125) rfl rfl) (Graph.row wf s u 109 127 (.bin .mul 51 126) rfl rfl) (Graph.row wf s u 110 128 (.bin .add 124 127) rfl rfl) (Graph.row wf s u 111 129 (.bin .sub 17 16) rfl rfl) (Graph.row wf s u 112 130 (.bin .mul 29 129) rfl rfl) (Graph.row wf s u 113 131 (.bin .mul 32 130) rfl rfl) (Graph.row wf s u 114 132 (.bin .add 128 131) rfl rfl) (Graph.row wf s u 115 133 (.bin .mul 18 132) rfl rfl) (Graph.row wf s u 117 135 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (h.get 6 ⟨.ge, 3, 135⟩ rfl) rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core7 (s3 u6 u7 u8 u9 u10 u11 u12 u13 x18 x25 x26 x27 x28 x29 x30 x31 x32 x50 x51 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 x134 x135 y0 y1 y2 : ℝ)
    (ex18 : x18 = s3⁻¹)
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = (max x25 x26))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = (min x27 x28))
    (ex31 : x31 = (max x30 x26))
    (ex32 : x32 = (min x31 x28))
    (ex50 : x50 = (x28 - x29))
    (ex51 : x51 = (x28 - x32))
    (ex118 : x118 = (u7 - u6))
    (ex119 : x119 = (x50 * x118))
    (ex120 : x120 = (x51 * x119))
    (ex121 : x121 = (u9 - u8))
    (ex122 : x122 = (x50 * x121))
    (ex123 : x123 = (x32 * x122))
    (ex124 : x124 = (x120 + x123))
    (ex125 : x125 = (u11 - u10))
    (ex126 : x126 = (x29 * x125))
    (ex127 : x127 = (x51 * x126))
    (ex128 : x128 = (x124 + x127))
    (ex129 : x129 = (u13 - u12))
    (ex130 : x130 = (x29 * x129))
    (ex131 : x131 = (x32 * x130))
    (ex132 : x132 = (x128 + x131))
    (ex133 : x133 = (x18 * x132))
    (ex134 : x134 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex135 : x135 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (g6 : x135 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g20 : x134 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g21 : u6 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g22 : x134 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g23 : u7 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g24 : x134 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g26 : x134 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g27 : u9 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g28 : x134 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g29 : u10 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g30 : x134 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g31 : u11 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g32 : x134 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g33 : u12 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g34 : x134 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g35 : u13 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s3 * x133))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  have bd0 : (1/4096:ℝ) ≤ s3 := by linear_combination g6 - ex135
  have bd1 : 0 < (1/4096:ℝ) := by norm_num
  have bd2 : 0 < s3 := lt_of_lt_of_le bd1 bd0
  have bd3 : y0 = x132 := by rw [ey0, ex133, ex18]; field_simp [bd2.ne']
  have bd4 : (0:ℝ) ≤ x26 := by rw [ex26]; norm_num
  have bd5 : (1:ℝ) ≤ x28 := by rw [ex28]; norm_num
  have bd6 : 0 ≤ (1:ℝ) := by norm_num
  have bd7 : 0 ≤ x28 := bd6.trans bd5
  have bd8 : 0 ≤ x29 := by rw [ex29, ex27]; exact le_min (bd4.trans (le_max_right _ _)) bd7
  have bd9 : 0 ≤ x32 := by rw [ex32, ex31]; exact le_min (bd4.trans (le_max_right _ _)) bd7
  have bd10 : (-1:ℝ) ≤ u13 := by linear_combination g34 - ex134
  have bd11 : u13 ≤ (1:ℝ) := by linear_combination g35 + ex28
  have bd12 : -(1:ℝ) ≤ (-1:ℝ) := by norm_num
  have bd13 : (1:ℝ) ≤ (1:ℝ) := by norm_num
  have bd14 : |u13| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd10, bd11.trans bd13⟩
  have bd15 : (-1:ℝ) ≤ u12 := by linear_combination g32 - ex134
  have bd16 : u12 ≤ (1:ℝ) := by linear_combination g33 + ex28
  have bd17 : |u12| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd15, bd16.trans bd13⟩
  have bd18 : (1:ℝ) + (1:ℝ) = (2:ℝ) := by norm_num
  have bd19 : |x129| ≤ (2:ℝ) := by rw [ex129, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd14 ((abs_neg u12).trans_le bd17)).trans_eq bd18)
  have bd20 : 0 ≤ x51 := by rw [ex51, ex32]; exact sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num [ex28]))
  have bd21 : (-1:ℝ) ≤ u11 := by linear_combination g30 - ex134
  have bd22 : u11 ≤ (1:ℝ) := by linear_combination g31 + ex28
  have bd23 : |u11| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd21, bd22.trans bd13⟩
  have bd24 : (-1:ℝ) ≤ u10 := by linear_combination g28 - ex134
  have bd25 : u10 ≤ (1:ℝ) := by linear_combination g29 + ex28
  have bd26 : |u10| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd24, bd25.trans bd13⟩
  have bd27 : |x125| ≤ (2:ℝ) := by rw [ex125, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd23 ((abs_neg u10).trans_le bd26)).trans_eq bd18)
  have bd28 : 0 ≤ x50 := by rw [ex50, ex29]; exact sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num [ex28]))
  have bd29 : (-1:ℝ) ≤ u9 := by linear_combination g26 - ex134
  have bd30 : u9 ≤ (1:ℝ) := by linear_combination g27 + ex28
  have bd31 : |u9| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd29, bd30.trans bd13⟩
  have bd32 : (-1:ℝ) ≤ u8 := by linear_combination g24 - ex134
  have bd33 : u8 ≤ (1:ℝ) := by linear_combination g25 + ex28
  have bd34 : |u8| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd32, bd33.trans bd13⟩
  have bd35 : |x121| ≤ (2:ℝ) := by rw [ex121, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd31 ((abs_neg u8).trans_le bd34)).trans_eq bd18)
  have bd36 : (-1:ℝ) ≤ u7 := by linear_combination g22 - ex134
  have bd37 : u7 ≤ (1:ℝ) := by linear_combination g23 + ex28
  have bd38 : |u7| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd36, bd37.trans bd13⟩
  have bd39 : (-1:ℝ) ≤ u6 := by linear_combination g20 - ex134
  have bd40 : u6 ≤ (1:ℝ) := by linear_combination g21 + ex28
  have bd41 : |u6| ≤ (1:ℝ) := abs_le.mpr ⟨bd12.trans bd39, bd40.trans bd13⟩
  have bd42 : |x118| ≤ (2:ℝ) := by rw [ex118, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd38 ((abs_neg u6).trans_le bd41)).trans_eq bd18)
  have bd43 : (x29 * x32) + (x29 * x51) + (x50 * x32) + (x50 * x51) = 1 := by norm_num [ex51, ex50, ex28] <;> ring
  have bd44 : x132 = x129 * (x29 * x32) + x125 * (x29 * x51) + x121 * (x50 * x32) + x118 * (x50 * x51) := by norm_num [ex132, ex131, ex130, ex128, ex127, ex126, ex124, ex123, ex122, ex120, ex119] <;> ring
  have bd45 : y0 = x129 * (x29 * x32) + x125 * (x29 * x51) + x121 * (x50 * x32) + x118 * (x50 * x51) := bd3.trans bd44
  have bd46 : -(2:ℝ) ≤ y0 := by linear_combination -bd45 + (2:ℝ) * bd43 + (mul_le_mul_of_nonneg_right (abs_le.mp bd19).1 (mul_nonneg bd8 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd27).1 (mul_nonneg bd8 bd20)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd35).1 (mul_nonneg bd28 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd42).1 (mul_nonneg bd28 bd20))
  have bd47 : y0 ≤ (2:ℝ) := by linear_combination bd45 + (2:ℝ) * bd43 + (mul_le_mul_of_nonneg_right (abs_le.mp bd19).2 (mul_nonneg bd8 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd27).2 (mul_nonneg bd8 bd20)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd35).2 (mul_nonneg bd28 bd9)) + (mul_le_mul_of_nonneg_right (abs_le.mp bd42).2 (mul_nonneg bd28 bd20))
  have bd48 : |y0| ≤ (2:ℝ) := abs_le.mpr ⟨bd46, bd47⟩
  have bd49 : y0 * y0 ≤ (2:ℝ) * (2:ℝ) := by simpa only [← pow_two, sq_abs] using mul_le_mul bd48 bd48 (abs_nonneg _) ((abs_nonneg _).trans bd48)
  rw [ey1, ey2]
  exact bd49.trans (by norm_num)

/-- z face difference bound -/
def Fact7 (s u n : Nat → ℝ) : Prop := (((s 3) * (n 3)) * ((s 3) * (n 3))) ≤ (4:ℝ)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 3 rfl)]
  exact core7 (g.valR s u 3) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 50) (g.valR s u 51) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 130) (g.valR s u 131) (g.valR s u 132) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) _ _ (4:ℝ) (Graph.row wf s u 0 18 (.una .rcp 3) rfl rfl) (Graph.row wf s u 8 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 27 (.bin .max 25 26) rfl rfl) (Graph.row wf s u 10 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 11 29 (.bin .min 27 28) rfl rfl) (Graph.row wf s u 13 31 (.bin .max 30 26) rfl rfl) (Graph.row wf s u 14 32 (.bin .min 31 28) rfl rfl) (Graph.row wf s u 32 50 (.bin .sub 28 29) rfl rfl) (Graph.row wf s u 33 51 (.bin .sub 28 32) rfl rfl) (Graph.row wf s u 100 118 (.bin .sub 11 10) rfl rfl) (Graph.row wf s u 101 119 (.bin .mul 50 118) rfl rfl) (Graph.row wf s u 102 120 (.bin .mul 51 119) rfl rfl) (Graph.row wf s u 103 121 (.bin .sub 13 12) rfl rfl) (Graph.row wf s u 104 122 (.bin .mul 50 121) rfl rfl) (Graph.row wf s u 105 123 (.bin .mul 32 122) rfl rfl) (Graph.row wf s u 106 124 (.bin .add 120 123) rfl rfl) (Graph.row wf s u 107 125 (.bin .sub 15 14) rfl rfl) (Graph.row wf s u 108 126 (.bin .mul 29 125) rfl rfl) (Graph.row wf s u 109 127 (.bin .mul 51 126) rfl rfl) (Graph.row wf s u 110 128 (.bin .add 124 127) rfl rfl) (Graph.row wf s u 111 129 (.bin .sub 17 16) rfl rfl) (Graph.row wf s u 112 130 (.bin .mul 29 129) rfl rfl) (Graph.row wf s u 113 131 (.bin .mul 32 130) rfl rfl) (Graph.row wf s u 114 132 (.bin .add 128 131) rfl rfl) (Graph.row wf s u 115 133 (.bin .mul 18 132) rfl rfl) (Graph.row wf s u 116 134 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (Graph.row wf s u 117 135 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (h.get 6 ⟨.ge, 3, 135⟩ rfl) (h.get 20 ⟨.ge, 10, 134⟩ rfl) (h.get 21 ⟨.le, 10, 28⟩ rfl) (h.get 22 ⟨.ge, 11, 134⟩ rfl) (h.get 23 ⟨.le, 11, 28⟩ rfl) (h.get 24 ⟨.ge, 12, 134⟩ rfl) (h.get 25 ⟨.le, 12, 28⟩ rfl) (h.get 26 ⟨.ge, 13, 134⟩ rfl) (h.get 27 ⟨.le, 13, 28⟩ rfl) (h.get 28 ⟨.ge, 14, 134⟩ rfl) (h.get 29 ⟨.le, 14, 28⟩ rfl) (h.get 30 ⟨.ge, 15, 134⟩ rfl) (h.get 31 ⟨.le, 15, 28⟩ rfl) (h.get 32 ⟨.ge, 16, 134⟩ rfl) (h.get 33 ⟨.le, 16, 28⟩ rfl) (h.get 34 ⟨.ge, 17, 134⟩ rfl) (h.get 35 ⟨.le, 17, 28⟩ rfl) rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h⟩

def gPlan : Near.Plan := (.cut [.fwd 18 119] (3) (19807040628566084398385987584) (.leaf [.fwd 18 1, .fwd 38 2, .fwd 42 3, .fwd 47 3, .fwd 84 2]) (.cut [.fwd 18 1, .fwd 20 1, .fwd 22 1, .fwd 24 2, .fwd 27 1, .fwd 29 57, .fwd 87 2, .fwd 90 3, .fwd 94 3, .fwd 98 4, .fwd 103 2, .fwd 106 3, .fwd 110 3, .fwd 114 4, .fwd 119 2, .fwd 122 3, .fwd 126 3, .fwd 130 4] (3) (633825300114114700748351602688) (.leaf [.fwd 18 1, .fwd 38 2, .fwd 42 3, .fwd 47 3, .fwd 84 2]) (.leaf [.fwd 18 1, .fwd 20 1, .fwd 22 1, .fwd 24 2, .fwd 27 1, .fwd 29 57, .fwd 87 2, .fwd 90 3, .fwd 94 3, .fwd 98 4, .fwd 103 2, .fwd 106 3, .fwd 110 3, .fwd 114 4, .fwd 119 2, .fwd 122 3, .fwd 126 3, .fwd 130 4])))
def gStep : StepCert := ⟨100, gPlan, [(0, 331055, 35), (1, 786597, 42), (2, 786597, 42), (3, 786597, 42)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(331055, 35), (786597, 42), (786597, 42), (786597, 42)], [], 1, [(331055, 35), (786597, 42), (786597, 42), (786597, 42)], []⟩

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
def stepSource : Source := ⟨4, 14, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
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
    .una .rcp 3,
    .bin .sub 0 4,
    .bin .mul 18 19,
    .bin .sub 1 5,
    .bin .mul 18 21,
    .bin .sub 2 6,
    .bin .mul 18 23,
    .bin .sub 20 7,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 25 26,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .min 27 28,
    .bin .sub 22 8,
    .bin .max 30 26,
    .bin .min 31 28,
    .bin .sub 24 9,
    .bin .max 33 26,
    .bin .min 34 28,
    .bin .add 7 29,
    .bin .sub 20 36,
    .bin .mul 3 37,
    .bin .mul 38 38,
    .bin .add 8 32,
    .bin .sub 22 40,
    .bin .mul 3 41,
    .bin .mul 42 42,
    .bin .add 39 43,
    .bin .add 9 35,
    .bin .sub 24 45,
    .bin .mul 3 46,
    .bin .mul 47 47,
    .bin .add 44 48,
    .bin .sub 28 29,
    .bin .sub 28 32,
    .bin .sub 28 35,
    .bin .mul 10 50,
    .bin .mul 51 53,
    .bin .mul 52 54,
    .bin .mul 11 50,
    .bin .mul 51 56,
    .bin .mul 35 57,
    .bin .add 55 58,
    .bin .mul 12 50,
    .bin .mul 32 60,
    .bin .mul 52 61,
    .bin .add 59 62,
    .bin .mul 13 50,
    .bin .mul 32 64,
    .bin .mul 35 65,
    .bin .add 63 66,
    .bin .mul 14 29,
    .bin .mul 51 68,
    .bin .mul 52 69,
    .bin .add 67 70,
    .bin .mul 15 29,
    .bin .mul 51 72,
    .bin .mul 35 73,
    .bin .add 71 74,
    .bin .mul 16 29,
    .bin .mul 32 76,
    .bin .mul 52 77,
    .bin .add 75 78,
    .bin .mul 17 29,
    .bin .mul 32 80,
    .bin .mul 35 81,
    .bin .add 79 82,
    .bin .sub 14 10,
    .bin .mul 51 84,
    .bin .mul 52 85,
    .bin .sub 15 11,
    .bin .mul 51 87,
    .bin .mul 35 88,
    .bin .add 86 89,
    .bin .sub 16 12,
    .bin .mul 32 91,
    .bin .mul 52 92,
    .bin .add 90 93,
    .bin .sub 17 13,
    .bin .mul 32 95,
    .bin .mul 35 96,
    .bin .add 94 97,
    .bin .sub 12 10,
    .bin .mul 50 99,
    .bin .mul 52 100,
    .bin .sub 13 11,
    .bin .mul 50 102,
    .bin .mul 35 103,
    .bin .add 101 104,
    .bin .sub 16 14,
    .bin .mul 29 106,
    .bin .mul 52 107,
    .bin .add 105 108,
    .bin .sub 17 15,
    .bin .mul 29 110,
    .bin .mul 35 111,
    .bin .add 109 112,
    .bin .sub 11 10,
    .bin .mul 50 114,
    .bin .mul 51 115,
    .bin .sub 13 12,
    .bin .mul 50 117,
    .bin .mul 32 118,
    .bin .add 116 119,
    .bin .sub 15 14,
    .bin .mul 29 121,
    .bin .mul 51 122,
    .bin .add 120 123,
    .bin .sub 17 16,
    .bin .mul 29 125,
    .bin .mul 32 126,
    .bin .add 124 127,
    .una .sqrt 49,
    .bin .add 83 129,
    .bin .mul 18 98,
    .bin .mul 18 113,
    .bin .mul 18 128,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x406fe00000000000 (255) 1],
  [130, 131, 132, 133], [⟨.ge, 0, 134⟩, ⟨.le, 0, 28⟩, ⟨.ge, 1, 134⟩, ⟨.le, 1, 28⟩, ⟨.ge, 2, 134⟩, ⟨.le, 2, 28⟩, ⟨.ge, 3, 135⟩, ⟨.le, 3, 28⟩, ⟨.ge, 4, 134⟩, ⟨.le, 4, 28⟩, ⟨.ge, 5, 134⟩, ⟨.le, 5, 28⟩, ⟨.ge, 6, 134⟩, ⟨.le, 6, 28⟩, ⟨.ge, 7, 26⟩, ⟨.le, 7, 136⟩, ⟨.ge, 8, 26⟩, ⟨.le, 8, 136⟩, ⟨.ge, 9, 26⟩, ⟨.le, 9, 136⟩, ⟨.ge, 10, 134⟩, ⟨.le, 10, 28⟩, ⟨.ge, 11, 134⟩, ⟨.le, 11, 28⟩, ⟨.ge, 12, 134⟩, ⟨.le, 12, 28⟩, ⟨.ge, 13, 134⟩, ⟨.le, 13, 28⟩, ⟨.ge, 14, 134⟩, ⟨.le, 14, 28⟩, ⟨.ge, 15, 134⟩, ⟨.le, 15, 28⟩, ⟨.ge, 16, 134⟩, ⟨.le, 16, 28⟩, ⟨.ge, 17, 134⟩, ⟨.le, 17, 28⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 84, 85, 101, 117, 133, 134, 135, 136]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
