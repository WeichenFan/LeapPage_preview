import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨12, 29, [
    .bin .mul 0 12,
    .bin .mul 1 16,
    .bin .add 41 42,
    .bin .mul 2 20,
    .bin .add 43 44,
    .bin .mul 3 24,
    .bin .add 45 46,
    .bin .add 0 47,
    .bin .mul 0 13,
    .bin .mul 1 17,
    .bin .add 49 50,
    .bin .mul 2 21,
    .bin .add 51 52,
    .bin .mul 3 25,
    .bin .add 53 54,
    .bin .add 1 55,
    .bin .mul 0 14,
    .bin .mul 1 18,
    .bin .add 57 58,
    .bin .mul 2 22,
    .bin .add 59 60,
    .bin .mul 3 26,
    .bin .add 61 62,
    .bin .add 2 63,
    .bin .mul 0 15,
    .bin .mul 1 19,
    .bin .add 65 66,
    .bin .mul 2 23,
    .bin .add 67 68,
    .bin .mul 3 27,
    .bin .add 69 70,
    .bin .add 3 71,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 0 73,
    .una .neg 0,
    .bin .max 75 73,
    .bin .add 74 76,
    .bin .add 4 77,
    .bin .max 1 73,
    .una .neg 1,
    .bin .max 80 73,
    .bin .add 79 81,
    .bin .add 5 82,
    .bin .max 2 73,
    .una .neg 2,
    .bin .max 85 73,
    .bin .add 84 86,
    .bin .add 6 87,
    .bin .max 3 73,
    .una .neg 3,
    .bin .max 90 73,
    .bin .add 89 91,
    .bin .add 7 92,
    .bin .mul 0 28,
    .bin .mul 1 31,
    .bin .add 94 95,
    .bin .mul 2 34,
    .bin .add 96 97,
    .bin .mul 3 37,
    .bin .add 98 99,
    .bin .mul 0 29,
    .bin .mul 1 32,
    .bin .add 101 102,
    .bin .mul 2 35,
    .bin .add 103 104,
    .bin .mul 3 38,
    .bin .add 105 106,
    .bin .mul 0 30,
    .bin .mul 1 33,
    .bin .add 108 109,
    .bin .mul 2 36,
    .bin .add 110 111,
    .bin .mul 3 39,
    .bin .add 112 113,
    .bin .max 100 73,
    .una .neg 100,
    .bin .max 116 73,
    .bin .add 115 117,
    .bin .max 107 73,
    .una .neg 107,
    .bin .max 120 73,
    .bin .add 119 121,
    .bin .add 118 122,
    .bin .max 114 73,
    .una .neg 114,
    .bin .max 125 73,
    .bin .add 124 126,
    .bin .add 123 127,
    .bin .add 8 128,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 116 73 130 73,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 131 132,
    .bin .sub 130 133,
    .bin .mul 40 134,
    .ite .gt 120 73 130 73,
    .bin .mul 132 136,
    .bin .sub 130 137,
    .bin .mul 40 138,
    .ite .gt 125 73 130 73,
    .bin .mul 132 140,
    .bin .sub 130 141,
    .bin .mul 40 142,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x4040000000000000 (32) 1,
    .lit 0x4088000000000000 (768) 1,
    .lit 0xbff8000000000000 (-3) 2,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0xbfc0000000000000 (-1) 8,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0xc000000000000000 (-2) 1],
  [48, 56, 64, 72, 78, 83, 88, 93, 129, 135, 139, 143], [⟨.ge, 0, 144⟩, ⟨.le, 0, 145⟩, ⟨.ge, 1, 144⟩, ⟨.le, 1, 145⟩, ⟨.ge, 2, 144⟩, ⟨.le, 2, 145⟩, ⟨.ge, 3, 144⟩, ⟨.le, 3, 145⟩, ⟨.ge, 4, 73⟩, ⟨.le, 4, 146⟩, ⟨.ge, 5, 73⟩, ⟨.le, 5, 146⟩, ⟨.ge, 6, 73⟩, ⟨.le, 6, 146⟩, ⟨.ge, 7, 73⟩, ⟨.le, 7, 146⟩, ⟨.ge, 8, 73⟩, ⟨.le, 8, 147⟩, ⟨.ge, 12, 148⟩, ⟨.le, 12, 149⟩, ⟨.ge, 13, 150⟩, ⟨.le, 13, 151⟩, ⟨.ge, 14, 150⟩, ⟨.le, 14, 151⟩, ⟨.ge, 15, 150⟩, ⟨.le, 15, 151⟩, ⟨.ge, 16, 150⟩, ⟨.le, 16, 151⟩, ⟨.ge, 17, 148⟩, ⟨.le, 17, 149⟩, ⟨.ge, 18, 150⟩, ⟨.le, 18, 151⟩, ⟨.ge, 19, 150⟩, ⟨.le, 19, 151⟩, ⟨.ge, 20, 150⟩, ⟨.le, 20, 151⟩, ⟨.ge, 21, 150⟩, ⟨.le, 21, 151⟩, ⟨.ge, 22, 148⟩, ⟨.le, 22, 149⟩, ⟨.ge, 23, 150⟩, ⟨.le, 23, 151⟩, ⟨.ge, 24, 150⟩, ⟨.le, 24, 151⟩, ⟨.ge, 25, 150⟩, ⟨.le, 25, 151⟩, ⟨.ge, 26, 150⟩, ⟨.le, 26, 151⟩, ⟨.ge, 27, 148⟩, ⟨.le, 27, 149⟩, ⟨.ge, 28, 152⟩, ⟨.le, 28, 132⟩, ⟨.ge, 29, 152⟩, ⟨.le, 29, 132⟩, ⟨.ge, 30, 152⟩, ⟨.le, 30, 132⟩, ⟨.ge, 31, 152⟩, ⟨.le, 31, 132⟩, ⟨.ge, 32, 152⟩, ⟨.le, 32, 132⟩, ⟨.ge, 33, 152⟩, ⟨.le, 33, 132⟩, ⟨.ge, 34, 152⟩, ⟨.le, 34, 132⟩, ⟨.ge, 35, 152⟩, ⟨.le, 35, 132⟩, ⟨.ge, 36, 152⟩, ⟨.le, 36, 132⟩, ⟨.ge, 37, 152⟩, ⟨.le, 37, 132⟩, ⟨.ge, 38, 152⟩, ⟨.le, 38, 132⟩, ⟨.ge, 39, 152⟩, ⟨.le, 39, 132⟩, ⟨.ge, 40, 151⟩, ⟨.le, 40, 145⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 335, 600, 77, [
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
    .madw 7 1 96 5,
    .ldF 589 7 0,
    .ldF 588 7 8,
    .ldF 590 7 16,
    .ldF 591 7 24,
    .ldF 592 7 32,
    .ldF 593 7 40,
    .ldF 594 7 48,
    .ldF 595 7 56,
    .ldF 596 7 64,
    .ldF 597 7 72,
    .ldF 598 7 80,
    .ldF 599 7 88,
    .cvta 21 2,
    .madw 23 1 232 21,
    .ldF 87 23 0,
    .ldF 88 23 8,
    .ldF 89 23 16,
    .ldF 90 23 24,
    .ldF 91 23 32,
    .ldF 92 23 40,
    .ldF 93 23 48,
    .ldF 94 23 56,
    .ldF 95 23 64,
    .ldF 96 23 72,
    .ldF 97 23 80,
    .ldF 98 23 88,
    .ldF 99 23 96,
    .ldF 100 23 104,
    .ldF 101 23 112,
    .ldF 102 23 120,
    .ldF 103 23 128,
    .ldF 104 23 136,
    .ldF 105 23 144,
    .ldF 106 23 152,
    .ldF 107 23 160,
    .ldF 108 23 168,
    .ldF 109 23 176,
    .ldF 110 23 184,
    .ldF 111 23 192,
    .ldF 112 23 200,
    .ldF 113 23 208,
    .ldF 114 23 216,
    .ldF 115 23 224,
    .immF 177 13832806255468478464,
    .bit .ge 15 87 177,
    .imm32 334 1,
    .and32 16 334 15,
    .immF 179 13826050856027422720,
    .bit .le 19 87 179,
    .and32 20 16 19,
    .immF 173 13817043656772681728,
    .bit .ge 23 88 173,
    .and32 24 20 23,
    .immF 229 4593671619917905920,
    .bit .le 27 88 229,
    .and32 28 24 27,
    .bit .ge 31 89 173,
    .and32 32 28 31,
    .bit .le 35 89 229,
    .and32 36 32 35,
    .bit .ge 39 90 173,
    .and32 40 36 39,
    .bit .le 43 90 229,
    .and32 44 40 43,
    .bit .ge 47 91 173,
    .and32 48 44 47,
    .bit .le 51 91 229,
    .and32 52 48 51,
    .bit .ge 55 92 177,
    .and32 56 52 55,
    .bit .le 59 92 179,
    .and32 60 56 59,
    .bit .ge 63 93 173,
    .and32 64 60 63,
    .bit .le 67 93 229,
    .and32 68 64 67,
    .bit .ge 71 94 173,
    .and32 72 68 71,
    .bit .le 75 94 229,
    .and32 76 72 75,
    .bit .ge 79 95 173,
    .and32 80 76 79,
    .bit .le 83 95 229,
    .and32 84 80 83,
    .bit .ge 87 96 173,
    .and32 88 84 87,
    .bit .le 91 96 229,
    .and32 92 88 91,
    .bit .ge 95 97 177,
    .and32 96 92 95,
    .bit .le 99 97 179,
    .and32 100 96 99,
    .bit .ge 103 98 173,
    .and32 104 100 103,
    .bit .le 107 98 229,
    .and32 108 104 107,
    .bit .ge 111 99 173,
    .and32 112 108 111,
    .bit .le 115 99 229,
    .and32 116 112 115,
    .bit .ge 119 100 173,
    .and32 120 116 119,
    .bit .le 123 100 229,
    .and32 124 120 123,
    .bit .ge 127 101 173,
    .and32 128 124 127,
    .bit .le 131 101 229,
    .and32 132 128 131,
    .bit .ge 135 102 177,
    .and32 136 132 135,
    .bit .le 139 102 179,
    .and32 140 136 139,
    .immF 225 13835058055282163712,
    .bit .ge 143 103 225,
    .and32 144 140 143,
    .immF 227 4611686018427387904,
    .bit .le 147 103 227,
    .and32 148 144 147,
    .bit .ge 151 104 225,
    .and32 152 148 151,
    .bit .le 155 104 227,
    .and32 156 152 155,
    .bit .ge 159 105 225,
    .and32 160 156 159,
    .bit .le 163 105 227,
    .and32 164 160 163,
    .bit .ge 167 106 225,
    .and32 168 164 167,
    .bit .le 171 106 227,
    .and32 172 168 171,
    .bit .ge 175 107 225,
    .and32 176 172 175,
    .bit .le 179 107 227,
    .and32 180 176 179,
    .bit .ge 183 108 225,
    .and32 184 180 183,
    .bit .le 187 108 227,
    .and32 188 184 187,
    .bit .ge 191 109 225,
    .and32 192 188 191,
    .bit .le 195 109 227,
    .and32 196 192 195,
    .bit .ge 199 110 225,
    .and32 200 196 199,
    .bit .le 203 110 227,
    .and32 204 200 203,
    .bit .ge 207 111 225,
    .and32 208 204 207,
    .bit .le 211 111 227,
    .and32 212 208 211,
    .bit .ge 215 112 225,
    .and32 216 212 215,
    .bit .le 219 112 227,
    .and32 220 216 219,
    .bit .ge 223 113 225,
    .and32 224 220 223,
    .bit .le 227 113 227,
    .and32 228 224 227,
    .bit .ge 231 114 225,
    .and32 232 228 231,
    .bit .le 235 114 227,
    .and32 236 232 235,
    .bit .ge 239 115 229,
    .and32 240 236 239,
    .immF 231 4616189618054758400,
    .bit .le 243 115 231,
    .and32 244 240 243,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 334 1,
    .imm32 332 0,
    .movF 579 596,
    .movF 580 595,
    .movF 581 594,
    .movF 582 593,
    .movF 583 592,
    .movF 584 591,
    .movF 585 590,
    .movF 586 589,
    .movF 587 588], .next⟩,
  ⟨some 3, true, [
    .and32 250 334 244,
    .bin .mul 232 586 87,
    .bin .mul 235 587 91,
    .bin .add 238 232 235,
    .bin .mul 241 585 95,
    .bin .add 244 238 241,
    .bin .mul 247 584 99,
    .bin .add 250 244 247,
    .bin .add 589 586 250,
    .bin .mul 256 586 88,
    .bin .mul 259 587 92,
    .bin .add 262 256 259,
    .bin .mul 265 585 96,
    .bin .add 268 262 265,
    .bin .mul 271 584 100,
    .bin .add 274 268 271,
    .bin .add 588 587 274,
    .bin .mul 280 586 89,
    .bin .mul 283 587 93,
    .bin .add 286 280 283,
    .bin .mul 289 585 97,
    .bin .add 292 286 289,
    .bin .mul 295 584 101,
    .bin .add 298 292 295,
    .bin .add 590 585 298,
    .bin .mul 304 586 90,
    .bin .mul 307 587 94,
    .bin .add 310 304 307,
    .bin .mul 313 585 98,
    .bin .add 316 310 313,
    .bin .mul 319 584 102,
    .bin .add 322 316 319,
    .bin .add 591 584 322,
    .immF 564 0,
    .bin .max 328 586 564,
    .una .neg 331 586,
    .bin .max 333 331 564,
    .bin .add 336 328 333,
    .bin .add 592 583 336,
    .bin .max 342 587 564,
    .una .neg 345 587,
    .bin .max 347 345 564,
    .bin .add 350 342 347,
    .bin .add 593 582 350,
    .bin .max 356 585 564,
    .una .neg 359 585,
    .bin .max 361 359 564,
    .bin .add 364 356 361,
    .bin .add 594 581 364,
    .bin .max 370 584 564,
    .una .neg 373 584,
    .bin .max 375 373 564,
    .bin .add 378 370 375,
    .bin .add 595 580 378,
    .bin .mul 384 586 103,
    .bin .mul 387 587 106,
    .bin .add 390 384 387,
    .bin .mul 393 585 109,
    .bin .add 396 390 393,
    .bin .mul 399 584 112,
    .bin .add 402 396 399,
    .bin .mul 405 586 104,
    .bin .mul 408 587 107,
    .bin .add 411 405 408,
    .bin .mul 414 585 110,
    .bin .add 417 411 414,
    .bin .mul 420 584 113,
    .bin .add 423 417 420,
    .bin .mul 426 586 105,
    .bin .mul 429 587 108,
    .bin .add 432 426 429,
    .bin .mul 435 585 111,
    .bin .add 438 432 435,
    .bin .mul 441 584 114,
    .bin .add 444 438 441,
    .bin .max 447 402 564,
    .una .neg 450 402,
    .bin .max 452 450 564,
    .bin .add 455 447 452,
    .bin .max 458 423 564,
    .una .neg 461 423,
    .bin .max 463 461 564,
    .bin .add 466 458 463,
    .bin .add 469 455 466,
    .bin .max 472 444 564,
    .una .neg 475 444,
    .bin .max 477 475 564,
    .bin .add 480 472 477,
    .bin .add 483 469 480,
    .bin .add 596 579 483,
    .immF 526 4607182418800017408,
    .sel .gt 489 450 564 526 564,
    .immF 523 4611686018427387904,
    .bin .mul 494 489 523,
    .bin .sub 497 526 494,
    .bin .mul 597 115 497,
    .sel .gt 503 461 564 526 564,
    .bin .mul 508 523 503,
    .bin .sub 511 526 508,
    .bin .mul 598 115 511,
    .sel .gt 517 475 564 526 564,
    .bin .mul 522 523 517,
    .bin .sub 525 526 522,
    .bin .mul 599 115 525,
    .immF 544 13839561654909534208,
    .bit .ge 253 586 544,
    .and32 254 250 253,
    .immF 546 4616189618054758400,
    .bit .le 257 586 546,
    .and32 258 254 257,
    .bit .ge 261 587 544,
    .and32 262 258 261,
    .bit .le 265 587 546,
    .and32 266 262 265,
    .bit .ge 269 585 544,
    .and32 270 266 269,
    .bit .le 273 585 546,
    .and32 274 270 273,
    .bit .ge 277 584 544,
    .and32 278 274 277,
    .bit .le 281 584 546,
    .and32 282 278 281,
    .bit .ge 285 583 564,
    .and32 286 282 285,
    .immF 562 4629700416936869888,
    .bit .le 289 583 562,
    .and32 290 286 289,
    .bit .ge 293 582 564,
    .and32 294 290 293,
    .bit .le 297 582 562,
    .and32 298 294 297,
    .bit .ge 301 581 564,
    .and32 302 298 301,
    .bit .le 305 581 562,
    .and32 306 302 305,
    .bit .ge 309 580 564,
    .and32 310 306 309,
    .bit .le 313 580 562,
    .and32 314 310 313,
    .bit .ge 317 579 564,
    .and32 318 314 317,
    .immF 566 4649966615260037120,
    .bit .le 321 579 566,
    .and32 334 318 321,
    .add32 332 332 1,
    .setpR .lt 3 332 8,
    .movF 579 596,
    .movF 580 595,
    .movF 581 594,
    .movF 582 593,
    .movF 583 592,
    .movF 584 591,
    .movF 585 590,
    .movF 586 589,
    .movF 587 588], .bra 3 3⟩,
  ⟨some 4, false, [
    .special 331 .tid,
    .special 330 .ntid,
    .special 329 .ctaid,
    .mad32 328 329 330 331,
    .param64 76 5,
    .param64 75 4,
    .cvta 54 75,
    .madw 56 328 96 54,
    .cvta 58 76,
    .madw 60 328 4 58,
    .stF 56 0 589,
    .stF 56 8 588,
    .stF 56 16 590,
    .stF 56 24 591,
    .stF 56 32 592,
    .stF 56 40 593,
    .stF 56 48 594,
    .stF 56 56 595,
    .stF 56 64 596,
    .stF 56 72 597,
    .stF 56 80 598,
    .stF 56 88 599,
    .st32 60 0 334], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 73, 130, 132, 144, 145, 146, 147, 148, 149, 150, 151, 152],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 0, 18, 0, 0, 0, 19, 0, 0, 20, 0, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 42, 0, 43, 0, 44, 0, 45, 0, 46, 0, 47, 0, 48, 0, 49, 0, 0, 50, 0, 0, 51, 0, 52, 0, 53, 0, 54, 0, 55, 0, 56, 0, 57, 0, 58, 0, 59, 0, 60, 0, 61, 0, 62, 0, 63, 0, 64, 0, 65, 0, 66, 0, 67, 0, 68, 0, 69, 0, 70, 0, 71, 0, 72, 0, 73, 0, 74, 0, 0, 75, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 0, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 0, 131, 0, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(586, (.val 0)), (87, (.val 12)), (587, (.val 1)), (91, (.val 16)), (585, (.val 2)), (95, (.val 20)), (584, (.val 3)), (99, (.val 24)), (88, (.val 13)), (92, (.val 17)), (96, (.val 21)), (100, (.val 25)), (89, (.val 14)), (93, (.val 18)), (97, (.val 22)), (101, (.val 26)), (90, (.val 15)), (94, (.val 19)), (98, (.val 23)), (102, (.val 27)), (583, (.val 4)), (582, (.val 5)), (581, (.val 6)), (580, (.val 7)), (103, (.val 28)), (106, (.val 31)), (109, (.val 34)), (112, (.val 37)), (104, (.val 29)), (107, (.val 32)), (110, (.val 35)), (113, (.val 38)), (105, (.val 30)), (108, (.val 33)), (111, (.val 36)), (114, (.val 39)), (579, (.val 8)), (115, (.val 40))], [(334, (.flg true 0)), (244, (.flg false 75557863725914323156992)), (332, (.ctr 0)), (8, .TT)], []⟩,
  ⟨[(589, (.val 0)), (588, (.val 1)), (590, (.val 2)), (591, (.val 3)), (592, (.val 4)), (593, (.val 5)), (594, (.val 6)), (595, (.val 7)), (596, (.val 8)), (597, (.val 9)), (598, (.val 10)), (599, (.val 11))], [(334, (.flg true 0))], []⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 x149 y0 y1 y2 : ℝ)
    (ex149 : x149 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g19 : u0 ≤ x149 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u0 + y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  have h1 : (0:ℝ) ≤ -1/2 - u0 := by linear_combination g19 + ex149
  have h2 : y1 = 1 + u0 := by linear_combination ey1 + ey0
  have h3 : y1 ≤ y2 := by linear_combination h1 + h2 - ey2
  exact h3

/-- I plus D coefficient 0 0 upper -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((u 0) + (1:ℝ)) ≤ (1/2:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 12 rfl rfl)]
  exact core0 (g.valR s u 12) (g.valR s u 149) (1:ℝ) _ (1/2:ℝ) (Graph.row wf s u 108 149 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (h.get 19 ⟨.le, 12, 149⟩ rfl) (by norm_num) rfl (by norm_num)

theorem core1 (u0 x148 y0 y1 y2 y3 : ℝ)
    (ex148 : x148 = ((-3:ℤ):ℝ)/((2:ℕ):ℝ))
    (g18 : x148 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u0 + y0))
    (ey2 : y2 = (-y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    : y2 ≤ y3 := by
  have h0 : (0:ℝ) ≤ 3/2 + u0 := by linear_combination g18 - ex148
  have h2 : y1 = 1 + u0 := by linear_combination ey1 + ey0
  have h3 : y2 = -1 - u0 := by linear_combination ey2 - h2
  have h4 : y2 ≤ y3 := by linear_combination h0 + h3 - ey3
  exact h4

/-- I plus D coefficient 0 0 lower -/
def Fact1 (s u n : Nat → ℝ) : Prop := (-((u 0) + (1:ℝ))) ≤ (1/2:ℝ)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 12 rfl rfl)]
  exact core1 (g.valR s u 12) (g.valR s u 148) (1:ℝ) _ _ (1/2:ℝ) (Graph.row wf s u 107 148 (.lit 0xbff8000000000000 (-3) 2) rfl rfl) (h.get 18 ⟨.ge, 12, 148⟩ rfl) (by norm_num) rfl rfl (by norm_num)

theorem core2 (u1 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g21 : u1 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u1 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u1 := by linear_combination g21 + ex151
  have h2 : u1 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 0 1 upper -/
def Fact2 (s u n : Nat → ℝ) : Prop := (u 1) ≤ (1/8:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 1 13 rfl rfl)]
  exact core2 (g.valR s u 13) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 21 ⟨.le, 13, 151⟩ rfl) (by norm_num)

theorem core3 (u1 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g20 : x150 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u1))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u1 := by linear_combination g20 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 0 1 lower -/
def Fact3 (s u n : Nat → ℝ) : Prop := (-(u 1)) ≤ (1/8:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 1 13 rfl rfl)]
  exact core3 (g.valR s u 13) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 20 ⟨.ge, 13, 150⟩ rfl) rfl (by norm_num)

theorem core4 (u2 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g23 : u2 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u2 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u2 := by linear_combination g23 + ex151
  have h2 : u2 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 0 2 upper -/
def Fact4 (s u n : Nat → ℝ) : Prop := (u 2) ≤ (1/8:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 2 14 rfl rfl)]
  exact core4 (g.valR s u 14) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 23 ⟨.le, 14, 151⟩ rfl) (by norm_num)

theorem core5 (u2 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g22 : x150 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u2))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u2 := by linear_combination g22 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 0 2 lower -/
def Fact5 (s u n : Nat → ℝ) : Prop := (-(u 2)) ≤ (1/8:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 2 14 rfl rfl)]
  exact core5 (g.valR s u 14) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 22 ⟨.ge, 14, 150⟩ rfl) rfl (by norm_num)

theorem core6 (u3 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g25 : u3 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u3 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u3 := by linear_combination g25 + ex151
  have h2 : u3 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 0 3 upper -/
def Fact6 (s u n : Nat → ℝ) : Prop := (u 3) ≤ (1/8:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 3 15 rfl rfl)]
  exact core6 (g.valR s u 15) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 25 ⟨.le, 15, 151⟩ rfl) (by norm_num)

theorem core7 (u3 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g24 : x150 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u3))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u3 := by linear_combination g24 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 0 3 lower -/
def Fact7 (s u n : Nat → ℝ) : Prop := (-(u 3)) ≤ (1/8:ℝ)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 3 15 rfl rfl)]
  exact core7 (g.valR s u 15) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 24 ⟨.ge, 15, 150⟩ rfl) rfl (by norm_num)

theorem core8 (u4 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g27 : u4 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u4 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u4 := by linear_combination g27 + ex151
  have h2 : u4 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 1 0 upper -/
def Fact8 (s u n : Nat → ℝ) : Prop := (u 4) ≤ (1/8:ℝ)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.input wf s u 4 16 rfl rfl)]
  exact core8 (g.valR s u 16) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 27 ⟨.le, 16, 151⟩ rfl) (by norm_num)

theorem core9 (u4 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g26 : x150 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u4))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u4 := by linear_combination g26 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 1 0 lower -/
def Fact9 (s u n : Nat → ℝ) : Prop := (-(u 4)) ≤ (1/8:ℝ)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 4 16 rfl rfl)]
  exact core9 (g.valR s u 16) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 26 ⟨.ge, 16, 150⟩ rfl) rfl (by norm_num)

theorem core10 (u5 x149 y0 y1 y2 : ℝ)
    (ex149 : x149 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g29 : u5 ≤ x149 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u5 + y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  have h1 : (0:ℝ) ≤ -1/2 - u5 := by linear_combination g29 + ex149
  have h2 : y1 = 1 + u5 := by linear_combination ey1 + ey0
  have h3 : y1 ≤ y2 := by linear_combination h1 + h2 - ey2
  exact h3

/-- I plus D coefficient 1 1 upper -/
def Fact10 (s u n : Nat → ℝ) : Prop := ((u 5) + (1:ℝ)) ≤ (1/2:ℝ)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.input wf s u 5 17 rfl rfl)]
  exact core10 (g.valR s u 17) (g.valR s u 149) (1:ℝ) _ (1/2:ℝ) (Graph.row wf s u 108 149 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (h.get 29 ⟨.le, 17, 149⟩ rfl) (by norm_num) rfl (by norm_num)

theorem core11 (u5 x148 y0 y1 y2 y3 : ℝ)
    (ex148 : x148 = ((-3:ℤ):ℝ)/((2:ℕ):ℝ))
    (g28 : x148 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u5 + y0))
    (ey2 : y2 = (-y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    : y2 ≤ y3 := by
  have h0 : (0:ℝ) ≤ 3/2 + u5 := by linear_combination g28 - ex148
  have h2 : y1 = 1 + u5 := by linear_combination ey1 + ey0
  have h3 : y2 = -1 - u5 := by linear_combination ey2 - h2
  have h4 : y2 ≤ y3 := by linear_combination h0 + h3 - ey3
  exact h4

/-- I plus D coefficient 1 1 lower -/
def Fact11 (s u n : Nat → ℝ) : Prop := (-((u 5) + (1:ℝ))) ≤ (1/2:ℝ)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.input wf s u 5 17 rfl rfl)]
  exact core11 (g.valR s u 17) (g.valR s u 148) (1:ℝ) _ _ (1/2:ℝ) (Graph.row wf s u 107 148 (.lit 0xbff8000000000000 (-3) 2) rfl rfl) (h.get 28 ⟨.ge, 17, 148⟩ rfl) (by norm_num) rfl rfl (by norm_num)

theorem core12 (u6 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g31 : u6 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u6 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u6 := by linear_combination g31 + ex151
  have h2 : u6 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 1 2 upper -/
def Fact12 (s u n : Nat → ℝ) : Prop := (u 6) ≤ (1/8:ℝ)

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.input wf s u 6 18 rfl rfl)]
  exact core12 (g.valR s u 18) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 31 ⟨.le, 18, 151⟩ rfl) (by norm_num)

theorem core13 (u6 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g30 : x150 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u6))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u6 := by linear_combination g30 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 1 2 lower -/
def Fact13 (s u n : Nat → ℝ) : Prop := (-(u 6)) ≤ (1/8:ℝ)

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  rw [← (Graph.input wf s u 6 18 rfl rfl)]
  exact core13 (g.valR s u 18) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 30 ⟨.ge, 18, 150⟩ rfl) rfl (by norm_num)

theorem core14 (u7 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g33 : u7 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u7 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u7 := by linear_combination g33 + ex151
  have h2 : u7 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 1 3 upper -/
def Fact14 (s u n : Nat → ℝ) : Prop := (u 7) ≤ (1/8:ℝ)

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  rw [← (Graph.input wf s u 7 19 rfl rfl)]
  exact core14 (g.valR s u 19) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 33 ⟨.le, 19, 151⟩ rfl) (by norm_num)

theorem core15 (u7 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g32 : x150 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u7))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u7 := by linear_combination g32 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 1 3 lower -/
def Fact15 (s u n : Nat → ℝ) : Prop := (-(u 7)) ≤ (1/8:ℝ)

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  rw [← (Graph.input wf s u 7 19 rfl rfl)]
  exact core15 (g.valR s u 19) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 32 ⟨.ge, 19, 150⟩ rfl) rfl (by norm_num)

theorem core16 (u8 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g35 : u8 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u8 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u8 := by linear_combination g35 + ex151
  have h2 : u8 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 2 0 upper -/
def Fact16 (s u n : Nat → ℝ) : Prop := (u 8) ≤ (1/8:ℝ)

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  rw [← (Graph.input wf s u 8 20 rfl rfl)]
  exact core16 (g.valR s u 20) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 35 ⟨.le, 20, 151⟩ rfl) (by norm_num)

theorem core17 (u8 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g34 : x150 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u8))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u8 := by linear_combination g34 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 2 0 lower -/
def Fact17 (s u n : Nat → ℝ) : Prop := (-(u 8)) ≤ (1/8:ℝ)

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  rw [← (Graph.input wf s u 8 20 rfl rfl)]
  exact core17 (g.valR s u 20) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 34 ⟨.ge, 20, 150⟩ rfl) rfl (by norm_num)

theorem core18 (u9 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g37 : u9 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u9 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u9 := by linear_combination g37 + ex151
  have h2 : u9 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 2 1 upper -/
def Fact18 (s u n : Nat → ℝ) : Prop := (u 9) ≤ (1/8:ℝ)

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.input wf s u 9 21 rfl rfl)]
  exact core18 (g.valR s u 21) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 37 ⟨.le, 21, 151⟩ rfl) (by norm_num)

theorem core19 (u9 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g36 : x150 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u9))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u9 := by linear_combination g36 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 2 1 lower -/
def Fact19 (s u n : Nat → ℝ) : Prop := (-(u 9)) ≤ (1/8:ℝ)

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  rw [← (Graph.input wf s u 9 21 rfl rfl)]
  exact core19 (g.valR s u 21) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 36 ⟨.ge, 21, 150⟩ rfl) rfl (by norm_num)

theorem core20 (u10 x149 y0 y1 y2 : ℝ)
    (ex149 : x149 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g39 : u10 ≤ x149 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u10 + y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  have h1 : (0:ℝ) ≤ -1/2 - u10 := by linear_combination g39 + ex149
  have h2 : y1 = 1 + u10 := by linear_combination ey1 + ey0
  have h3 : y1 ≤ y2 := by linear_combination h1 + h2 - ey2
  exact h3

/-- I plus D coefficient 2 2 upper -/
def Fact20 (s u n : Nat → ℝ) : Prop := ((u 10) + (1:ℝ)) ≤ (1/2:ℝ)

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  rw [← (Graph.input wf s u 10 22 rfl rfl)]
  exact core20 (g.valR s u 22) (g.valR s u 149) (1:ℝ) _ (1/2:ℝ) (Graph.row wf s u 108 149 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (h.get 39 ⟨.le, 22, 149⟩ rfl) (by norm_num) rfl (by norm_num)

theorem core21 (u10 x148 y0 y1 y2 y3 : ℝ)
    (ex148 : x148 = ((-3:ℤ):ℝ)/((2:ℕ):ℝ))
    (g38 : x148 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u10 + y0))
    (ey2 : y2 = (-y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    : y2 ≤ y3 := by
  have h0 : (0:ℝ) ≤ 3/2 + u10 := by linear_combination g38 - ex148
  have h2 : y1 = 1 + u10 := by linear_combination ey1 + ey0
  have h3 : y2 = -1 - u10 := by linear_combination ey2 - h2
  have h4 : y2 ≤ y3 := by linear_combination h0 + h3 - ey3
  exact h4

/-- I plus D coefficient 2 2 lower -/
def Fact21 (s u n : Nat → ℝ) : Prop := (-((u 10) + (1:ℝ))) ≤ (1/2:ℝ)

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  rw [← (Graph.input wf s u 10 22 rfl rfl)]
  exact core21 (g.valR s u 22) (g.valR s u 148) (1:ℝ) _ _ (1/2:ℝ) (Graph.row wf s u 107 148 (.lit 0xbff8000000000000 (-3) 2) rfl rfl) (h.get 38 ⟨.ge, 22, 148⟩ rfl) (by norm_num) rfl rfl (by norm_num)

theorem core22 (u11 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g41 : u11 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u11 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u11 := by linear_combination g41 + ex151
  have h2 : u11 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 2 3 upper -/
def Fact22 (s u n : Nat → ℝ) : Prop := (u 11) ≤ (1/8:ℝ)

theorem fact22 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact22 s u (g.stepR u s) := by
  unfold Fact22
  rw [← (Graph.input wf s u 11 23 rfl rfl)]
  exact core22 (g.valR s u 23) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 41 ⟨.le, 23, 151⟩ rfl) (by norm_num)

theorem core23 (u11 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g40 : x150 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u11))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u11 := by linear_combination g40 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 2 3 lower -/
def Fact23 (s u n : Nat → ℝ) : Prop := (-(u 11)) ≤ (1/8:ℝ)

theorem fact23 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact23 s u (g.stepR u s) := by
  unfold Fact23
  rw [← (Graph.input wf s u 11 23 rfl rfl)]
  exact core23 (g.valR s u 23) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 40 ⟨.ge, 23, 150⟩ rfl) rfl (by norm_num)

theorem core24 (u12 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g43 : u12 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u12 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u12 := by linear_combination g43 + ex151
  have h2 : u12 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 3 0 upper -/
def Fact24 (s u n : Nat → ℝ) : Prop := (u 12) ≤ (1/8:ℝ)

theorem fact24 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact24 s u (g.stepR u s) := by
  unfold Fact24
  rw [← (Graph.input wf s u 12 24 rfl rfl)]
  exact core24 (g.valR s u 24) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 43 ⟨.le, 24, 151⟩ rfl) (by norm_num)

theorem core25 (u12 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g42 : x150 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u12))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u12 := by linear_combination g42 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 3 0 lower -/
def Fact25 (s u n : Nat → ℝ) : Prop := (-(u 12)) ≤ (1/8:ℝ)

theorem fact25 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact25 s u (g.stepR u s) := by
  unfold Fact25
  rw [← (Graph.input wf s u 12 24 rfl rfl)]
  exact core25 (g.valR s u 24) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 42 ⟨.ge, 24, 150⟩ rfl) rfl (by norm_num)

theorem core26 (u13 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g45 : u13 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u13 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u13 := by linear_combination g45 + ex151
  have h2 : u13 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 3 1 upper -/
def Fact26 (s u n : Nat → ℝ) : Prop := (u 13) ≤ (1/8:ℝ)

theorem fact26 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact26 s u (g.stepR u s) := by
  unfold Fact26
  rw [← (Graph.input wf s u 13 25 rfl rfl)]
  exact core26 (g.valR s u 25) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 45 ⟨.le, 25, 151⟩ rfl) (by norm_num)

theorem core27 (u13 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g44 : x150 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u13))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u13 := by linear_combination g44 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 3 1 lower -/
def Fact27 (s u n : Nat → ℝ) : Prop := (-(u 13)) ≤ (1/8:ℝ)

theorem fact27 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact27 s u (g.stepR u s) := by
  unfold Fact27
  rw [← (Graph.input wf s u 13 25 rfl rfl)]
  exact core27 (g.valR s u 25) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 44 ⟨.ge, 25, 150⟩ rfl) rfl (by norm_num)

theorem core28 (u14 x151 y0 : ℝ)
    (ex151 : x151 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g47 : u14 ≤ x151 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : u14 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1/8 - u14 := by linear_combination g47 + ex151
  have h2 : u14 ≤ y0 := by linear_combination h1 - ey0
  exact h2

/-- I plus D coefficient 3 2 upper -/
def Fact28 (s u n : Nat → ℝ) : Prop := (u 14) ≤ (1/8:ℝ)

theorem fact28 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact28 s u (g.stepR u s) := by
  unfold Fact28
  rw [← (Graph.input wf s u 14 26 rfl rfl)]
  exact core28 (g.valR s u 26) (g.valR s u 151) (1/8:ℝ) (Graph.row wf s u 110 151 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 47 ⟨.le, 26, 151⟩ rfl) (by norm_num)

theorem core29 (u14 x150 y0 y1 : ℝ)
    (ex150 : x150 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g46 : x150 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u14))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h0 : (0:ℝ) ≤ 1/8 + u14 := by linear_combination g46 - ex150
  have h2 : y0 ≤ y1 := by linear_combination h0 + ey0 - ey1
  exact h2

/-- I plus D coefficient 3 2 lower -/
def Fact29 (s u n : Nat → ℝ) : Prop := (-(u 14)) ≤ (1/8:ℝ)

theorem fact29 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact29 s u (g.stepR u s) := by
  unfold Fact29
  rw [← (Graph.input wf s u 14 26 rfl rfl)]
  exact core29 (g.valR s u 26) (g.valR s u 150) _ (1/8:ℝ) (Graph.row wf s u 109 150 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (h.get 46 ⟨.ge, 26, 150⟩ rfl) rfl (by norm_num)

theorem core30 (u15 x149 y0 y1 y2 : ℝ)
    (ex149 : x149 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g49 : u15 ≤ x149 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u15 + y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  have h1 : (0:ℝ) ≤ -1/2 - u15 := by linear_combination g49 + ex149
  have h2 : y1 = 1 + u15 := by linear_combination ey1 + ey0
  have h3 : y1 ≤ y2 := by linear_combination h1 + h2 - ey2
  exact h3

/-- I plus D coefficient 3 3 upper -/
def Fact30 (s u n : Nat → ℝ) : Prop := ((u 15) + (1:ℝ)) ≤ (1/2:ℝ)

theorem fact30 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact30 s u (g.stepR u s) := by
  unfold Fact30
  rw [← (Graph.input wf s u 15 27 rfl rfl)]
  exact core30 (g.valR s u 27) (g.valR s u 149) (1:ℝ) _ (1/2:ℝ) (Graph.row wf s u 108 149 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (h.get 49 ⟨.le, 27, 149⟩ rfl) (by norm_num) rfl (by norm_num)

theorem core31 (u15 x148 y0 y1 y2 y3 : ℝ)
    (ex148 : x148 = ((-3:ℤ):ℝ)/((2:ℕ):ℝ))
    (g48 : x148 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u15 + y0))
    (ey2 : y2 = (-y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    : y2 ≤ y3 := by
  have h0 : (0:ℝ) ≤ 3/2 + u15 := by linear_combination g48 - ex148
  have h2 : y1 = 1 + u15 := by linear_combination ey1 + ey0
  have h3 : y2 = -1 - u15 := by linear_combination ey2 - h2
  have h4 : y2 ≤ y3 := by linear_combination h0 + h3 - ey3
  exact h4

/-- I plus D coefficient 3 3 lower -/
def Fact31 (s u n : Nat → ℝ) : Prop := (-((u 15) + (1:ℝ))) ≤ (1/2:ℝ)

theorem fact31 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact31 s u (g.stepR u s) := by
  unfold Fact31
  rw [← (Graph.input wf s u 15 27 rfl rfl)]
  exact core31 (g.valR s u 27) (g.valR s u 148) (1:ℝ) _ _ (1/2:ℝ) (Graph.row wf s u 107 148 (.lit 0xbff8000000000000 (-3) 2) rfl rfl) (h.get 48 ⟨.ge, 27, 148⟩ rfl) (by norm_num) rfl rfl (by norm_num)

theorem core32 (s0 s1 s2 s3 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u19 u22 u25 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 : ℝ)
    (ex41 : x41 = (s0 * u0))
    (ex42 : x42 = (s1 * u4))
    (ex43 : x43 = (x41 + x42))
    (ex44 : x44 = (s2 * u8))
    (ex45 : x45 = (x43 + x44))
    (ex46 : x46 = (s3 * u12))
    (ex47 : x47 = (x45 + x46))
    (ex48 : x48 = (s0 + x47))
    (ex49 : x49 = (s0 * u1))
    (ex50 : x50 = (s1 * u5))
    (ex51 : x51 = (x49 + x50))
    (ex52 : x52 = (s2 * u9))
    (ex53 : x53 = (x51 + x52))
    (ex54 : x54 = (s3 * u13))
    (ex55 : x55 = (x53 + x54))
    (ex56 : x56 = (s1 + x55))
    (ex57 : x57 = (s0 * u2))
    (ex58 : x58 = (s1 * u6))
    (ex59 : x59 = (x57 + x58))
    (ex60 : x60 = (s2 * u10))
    (ex61 : x61 = (x59 + x60))
    (ex62 : x62 = (s3 * u14))
    (ex63 : x63 = (x61 + x62))
    (ex64 : x64 = (s2 + x63))
    (ex65 : x65 = (s0 * u3))
    (ex66 : x66 = (s1 * u7))
    (ex67 : x67 = (x65 + x66))
    (ex68 : x68 = (s2 * u11))
    (ex69 : x69 = (x67 + x68))
    (ex70 : x70 = (s3 * u15))
    (ex71 : x71 = (x69 + x70))
    (ex72 : x72 = (s3 + x71))
    (ey0 : y0 = (s0 * u16))
    (ey1 : y1 = (s1 * u19))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (s2 * u22))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s3 * u25))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (x48 * u16))
    (ey8 : y8 = (x56 * u19))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (x64 * u22))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x72 * u25))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (y13 - y6))
    (ey15 : y15 = (u0 * u16))
    (ey16 : y16 = (u1 * u19))
    (ey17 : y17 = (y15 + y16))
    (ey18 : y18 = (u2 * u22))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (u3 * u25))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (u4 * u16))
    (ey23 : y23 = (u5 * u19))
    (ey24 : y24 = (y22 + y23))
    (ey25 : y25 = (u6 * u22))
    (ey26 : y26 = (y24 + y25))
    (ey27 : y27 = (u7 * u25))
    (ey28 : y28 = (y26 + y27))
    (ey29 : y29 = (u8 * u16))
    (ey30 : y30 = (u9 * u19))
    (ey31 : y31 = (y29 + y30))
    (ey32 : y32 = (u10 * u22))
    (ey33 : y33 = (y31 + y32))
    (ey34 : y34 = (u11 * u25))
    (ey35 : y35 = (y33 + y34))
    (ey36 : y36 = (u12 * u16))
    (ey37 : y37 = (u13 * u19))
    (ey38 : y38 = (y36 + y37))
    (ey39 : y39 = (u14 * u22))
    (ey40 : y40 = (y38 + y39))
    (ey41 : y41 = (u15 * u25))
    (ey42 : y42 = (y40 + y41))
    (ey43 : y43 = (s0 * y21))
    (ey44 : y44 = (s1 * y28))
    (ey45 : y45 = (y43 + y44))
    (ey46 : y46 = (s2 * y35))
    (ey47 : y47 = (y45 + y46))
    (ey48 : y48 = (s3 * y42))
    (ey49 : y49 = (y47 + y48))
    : y14 = y49 := by
  have h48 : x43 = s0*u0 + s1*u4 := by linear_combination ex43 + ex41 + ex42
  have h49 : x45 = s0*u0 + s1*u4 + s2*u8 := by linear_combination ex45 + h48 + ex44
  have h50 : x47 = s0*u0 + s1*u4 + s2*u8 + s3*u12 := by linear_combination ex47 + h49 + ex46
  have h51 : x48 = s0 + s0*u0 + s1*u4 + s2*u8 + s3*u12 := by linear_combination ex48 + h50
  have h52 : x51 = s0*u1 + s1*u5 := by linear_combination ex51 + ex49 + ex50
  have h53 : x53 = s0*u1 + s1*u5 + s2*u9 := by linear_combination ex53 + h52 + ex52
  have h54 : x55 = s0*u1 + s1*u5 + s2*u9 + s3*u13 := by linear_combination ex55 + h53 + ex54
  have h55 : x56 = s0*u1 + s1 + s1*u5 + s2*u9 + s3*u13 := by linear_combination ex56 + h54
  have h56 : x59 = s0*u2 + s1*u6 := by linear_combination ex59 + ex57 + ex58
  have h57 : x61 = s0*u2 + s1*u6 + s2*u10 := by linear_combination ex61 + h56 + ex60
  have h58 : x63 = s0*u2 + s1*u6 + s2*u10 + s3*u14 := by linear_combination ex63 + h57 + ex62
  have h59 : x64 = s0*u2 + s1*u6 + s2 + s2*u10 + s3*u14 := by linear_combination ex64 + h58
  have h60 : x67 = s0*u3 + s1*u7 := by linear_combination ex67 + ex65 + ex66
  have h61 : x69 = s0*u3 + s1*u7 + s2*u11 := by linear_combination ex69 + h60 + ex68
  have h62 : x71 = s0*u3 + s1*u7 + s2*u11 + s3*u15 := by linear_combination ex71 + h61 + ex70
  have h63 : x72 = s0*u3 + s1*u7 + s2*u11 + s3 + s3*u15 := by linear_combination ex72 + h62
  have h64 : y2 = s0*u16 + s1*u19 := by linear_combination ey2 + ey0 + ey1
  have h65 : y4 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ey4 + h64 + ey3
  have h66 : y6 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ey6 + h65 + ey5
  have h67 : y7 = s0*u0*u16 + s0*u16 + s1*u16*u4 + s2*u16*u8 + s3*u12*u16 := by linear_combination ey7 + (u16)*h51
  have h68 : y8 = s0*u1*u19 + s1*u19 + s1*u19*u5 + s2*u19*u9 + s3*u13*u19 := by linear_combination ey8 + (u19)*h55
  have h69 : y9 = s0*u0*u16 + s0*u1*u19 + s0*u16 + s1*u16*u4 + s1*u19 + s1*u19*u5 + s2*u16*u8 + s2*u19*u9 + s3*u12*u16 + s3*u13*u19 := by linear_combination ey9 + h67 + h68
  have h70 : y10 = s0*u2*u22 + s1*u22*u6 + s2*u10*u22 + s2*u22 + s3*u14*u22 := by linear_combination ey10 + (u22)*h59
  have h71 : y11 = s0*u0*u16 + s0*u1*u19 + s0*u16 + s0*u2*u22 + s1*u16*u4 + s1*u19 + s1*u19*u5 + s1*u22*u6 + s2*u10*u22 + s2*u16*u8 + s2*u19*u9 + s2*u22 + s3*u12*u16 + s3*u13*u19 + s3*u14*u22 := by linear_combination ey11 + h69 + h70
  have h72 : y12 = s0*u25*u3 + s1*u25*u7 + s2*u11*u25 + s3*u15*u25 + s3*u25 := by linear_combination ey12 + (u25)*h63
  have h73 : y13 = s0*u0*u16 + s0*u1*u19 + s0*u16 + s0*u2*u22 + s0*u25*u3 + s1*u16*u4 + s1*u19 + s1*u19*u5 + s1*u22*u6 + s1*u25*u7 + s2*u10*u22 + s2*u11*u25 + s2*u16*u8 + s2*u19*u9 + s2*u22 + s3*u12*u16 + s3*u13*u19 + s3*u14*u22 + s3*u15*u25 + s3*u25 := by linear_combination ey13 + h71 + h72
  have h74 : y17 = u0*u16 + u1*u19 := by linear_combination ey17 + ey15 + ey16
  have h75 : y19 = u0*u16 + u1*u19 + u2*u22 := by linear_combination ey19 + h74 + ey18
  have h76 : y21 = u0*u16 + u1*u19 + u2*u22 + u25*u3 := by linear_combination ey21 + h75 + ey20
  have h77 : y24 = u16*u4 + u19*u5 := by linear_combination ey24 + ey22 + ey23
  have h78 : y26 = u16*u4 + u19*u5 + u22*u6 := by linear_combination ey26 + h77 + ey25
  have h79 : y28 = u16*u4 + u19*u5 + u22*u6 + u25*u7 := by linear_combination ey28 + h78 + ey27
  have h80 : y31 = u16*u8 + u19*u9 := by linear_combination ey31 + ey29 + ey30
  have h81 : y33 = u10*u22 + u16*u8 + u19*u9 := by linear_combination ey33 + h80 + ey32
  have h82 : y35 = u10*u22 + u11*u25 + u16*u8 + u19*u9 := by linear_combination ey35 + h81 + ey34
  have h83 : y38 = u12*u16 + u13*u19 := by linear_combination ey38 + ey36 + ey37
  have h84 : y40 = u12*u16 + u13*u19 + u14*u22 := by linear_combination ey40 + h83 + ey39
  have h85 : y42 = u12*u16 + u13*u19 + u14*u22 + u15*u25 := by linear_combination ey42 + h84 + ey41
  have h86 : y43 = s0*u0*u16 + s0*u1*u19 + s0*u2*u22 + s0*u25*u3 := by linear_combination ey43 + (s0)*h76
  have h87 : y44 = s1*u16*u4 + s1*u19*u5 + s1*u22*u6 + s1*u25*u7 := by linear_combination ey44 + (s1)*h79
  have h88 : y45 = s0*u0*u16 + s0*u1*u19 + s0*u2*u22 + s0*u25*u3 + s1*u16*u4 + s1*u19*u5 + s1*u22*u6 + s1*u25*u7 := by linear_combination ey45 + h86 + h87
  have h89 : y46 = s2*u10*u22 + s2*u11*u25 + s2*u16*u8 + s2*u19*u9 := by linear_combination ey46 + (s2)*h82
  have h90 : y47 = s0*u0*u16 + s0*u1*u19 + s0*u2*u22 + s0*u25*u3 + s1*u16*u4 + s1*u19*u5 + s1*u22*u6 + s1*u25*u7 + s2*u10*u22 + s2*u11*u25 + s2*u16*u8 + s2*u19*u9 := by linear_combination ey47 + h88 + h89
  have h91 : y48 = s3*u12*u16 + s3*u13*u19 + s3*u14*u22 + s3*u15*u25 := by linear_combination ey48 + (s3)*h85
  have h92 : y14 = s0*u0*u16 + s0*u1*u19 + s0*u2*u22 + s0*u25*u3 + s1*u16*u4 + s1*u19*u5 + s1*u22*u6 + s1*u25*u7 + s2*u10*u22 + s2*u11*u25 + s2*u16*u8 + s2*u19*u9 + s3*u12*u16 + s3*u13*u19 + s3*u14*u22 + s3*u15*u25 := by linear_combination ey14 + h73 - h66
  have h93 : y49 = s0*u0*u16 + s0*u1*u19 + s0*u2*u22 + s0*u25*u3 + s1*u16*u4 + s1*u19*u5 + s1*u22*u6 + s1*u25*u7 + s2*u10*u22 + s2*u11*u25 + s2*u16*u8 + s2*u19*u9 + s3*u12*u16 + s3*u13*u19 + s3*u14*u22 + s3*u15*u25 := by linear_combination ey49 + h90 + h91
  have h94 : y14 = y49 := by linear_combination h92 - h93
  exact h94

/-- adjoint pairing with the first gust direction -/
def Fact32 (s u n : Nat → ℝ) : Prop := ((((((n 0) * (u 16)) + ((n 1) * (u 19))) + ((n 2) * (u 22))) + ((n 3) * (u 25))) - (((((s 0) * (u 16)) + ((s 1) * (u 19))) + ((s 2) * (u 22))) + ((s 3) * (u 25)))) = (((((s 0) * (((((u 0) * (u 16)) + ((u 1) * (u 19))) + ((u 2) * (u 22))) + ((u 3) * (u 25)))) + ((s 1) * (((((u 4) * (u 16)) + ((u 5) * (u 19))) + ((u 6) * (u 22))) + ((u 7) * (u 25))))) + ((s 2) * (((((u 8) * (u 16)) + ((u 9) * (u 19))) + ((u 10) * (u 22))) + ((u 11) * (u 25))))) + ((s 3) * (((((u 12) * (u 16)) + ((u 13) * (u 19))) + ((u 14) * (u 22))) + ((u 15) * (u 25)))))

theorem fact32 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact32 s u (g.stepR u s) := by
  unfold Fact32
  rw [← (Graph.input wf s u 16 28 rfl rfl), ← (Graph.input wf s u 19 31 rfl rfl), ← (Graph.input wf s u 22 34 rfl rfl), ← (Graph.input wf s u 25 37 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.input wf s u 2 14 rfl rfl), ← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.input wf s u 4 16 rfl rfl), ← (Graph.input wf s u 5 17 rfl rfl), ← (Graph.input wf s u 6 18 rfl rfl), ← (Graph.input wf s u 7 19 rfl rfl), ← (Graph.input wf s u 8 20 rfl rfl), ← (Graph.input wf s u 9 21 rfl rfl), ← (Graph.input wf s u 10 22 rfl rfl), ← (Graph.input wf s u 11 23 rfl rfl), ← (Graph.input wf s u 12 24 rfl rfl), ← (Graph.input wf s u 13 25 rfl rfl), ← (Graph.input wf s u 14 26 rfl rfl), ← (Graph.input wf s u 15 27 rfl rfl)]
  exact core32 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 31) (g.valR s u 34) (g.valR s u 37) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 41 (.bin .mul 0 12) rfl rfl) (Graph.row wf s u 1 42 (.bin .mul 1 16) rfl rfl) (Graph.row wf s u 2 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 3 44 (.bin .mul 2 20) rfl rfl) (Graph.row wf s u 4 45 (.bin .add 43 44) rfl rfl) (Graph.row wf s u 5 46 (.bin .mul 3 24) rfl rfl) (Graph.row wf s u 6 47 (.bin .add 45 46) rfl rfl) (Graph.row wf s u 7 48 (.bin .add 0 47) rfl rfl) (Graph.row wf s u 8 49 (.bin .mul 0 13) rfl rfl) (Graph.row wf s u 9 50 (.bin .mul 1 17) rfl rfl) (Graph.row wf s u 10 51 (.bin .add 49 50) rfl rfl) (Graph.row wf s u 11 52 (.bin .mul 2 21) rfl rfl) (Graph.row wf s u 12 53 (.bin .add 51 52) rfl rfl) (Graph.row wf s u 13 54 (.bin .mul 3 25) rfl rfl) (Graph.row wf s u 14 55 (.bin .add 53 54) rfl rfl) (Graph.row wf s u 15 56 (.bin .add 1 55) rfl rfl) (Graph.row wf s u 16 57 (.bin .mul 0 14) rfl rfl) (Graph.row wf s u 17 58 (.bin .mul 1 18) rfl rfl) (Graph.row wf s u 18 59 (.bin .add 57 58) rfl rfl) (Graph.row wf s u 19 60 (.bin .mul 2 22) rfl rfl) (Graph.row wf s u 20 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s u 21 62 (.bin .mul 3 26) rfl rfl) (Graph.row wf s u 22 63 (.bin .add 61 62) rfl rfl) (Graph.row wf s u 23 64 (.bin .add 2 63) rfl rfl) (Graph.row wf s u 24 65 (.bin .mul 0 15) rfl rfl) (Graph.row wf s u 25 66 (.bin .mul 1 19) rfl rfl) (Graph.row wf s u 26 67 (.bin .add 65 66) rfl rfl) (Graph.row wf s u 27 68 (.bin .mul 2 23) rfl rfl) (Graph.row wf s u 28 69 (.bin .add 67 68) rfl rfl) (Graph.row wf s u 29 70 (.bin .mul 3 27) rfl rfl) (Graph.row wf s u 30 71 (.bin .add 69 70) rfl rfl) (Graph.row wf s u 31 72 (.bin .add 3 71) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core33 (s0 s1 s2 s3 s8 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 x73 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 x134 x135 x136 x137 x138 x139 x140 x141 x142 x143 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 : ℝ)
    (ex73 : x73 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex94 : x94 = (s0 * u16))
    (ex95 : x95 = (s1 * u19))
    (ex96 : x96 = (x94 + x95))
    (ex97 : x97 = (s2 * u22))
    (ex98 : x98 = (x96 + x97))
    (ex99 : x99 = (s3 * u25))
    (ex100 : x100 = (x98 + x99))
    (ex101 : x101 = (s0 * u17))
    (ex102 : x102 = (s1 * u20))
    (ex103 : x103 = (x101 + x102))
    (ex104 : x104 = (s2 * u23))
    (ex105 : x105 = (x103 + x104))
    (ex106 : x106 = (s3 * u26))
    (ex107 : x107 = (x105 + x106))
    (ex108 : x108 = (s0 * u18))
    (ex109 : x109 = (s1 * u21))
    (ex110 : x110 = (x108 + x109))
    (ex111 : x111 = (s2 * u24))
    (ex112 : x112 = (x110 + x111))
    (ex113 : x113 = (s3 * u27))
    (ex114 : x114 = (x112 + x113))
    (ex115 : x115 = (max x100 x73))
    (ex116 : x116 = (-x100))
    (ex117 : x117 = (max x116 x73))
    (ex118 : x118 = (x115 + x117))
    (ex119 : x119 = (max x107 x73))
    (ex120 : x120 = (-x107))
    (ex121 : x121 = (max x120 x73))
    (ex122 : x122 = (x119 + x121))
    (ex123 : x123 = (x118 + x122))
    (ex124 : x124 = (max x114 x73))
    (ex125 : x125 = (-x114))
    (ex126 : x126 = (max x125 x73))
    (ex127 : x127 = (x124 + x126))
    (ex128 : x128 = (x123 + x127))
    (ex129 : x129 = (s8 + x128))
    (ex130 : x130 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex131a : x73 < x116 → x131 = x130)
    (ex131b : x116 ≤ x73 → x131 = x73)
    (ex132 : x132 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex133 : x133 = (x131 * x132))
    (ex134 : x134 = (x130 - x133))
    (ex135 : x135 = (u28 * x134))
    (ex136a : x73 < x120 → x136 = x130)
    (ex136b : x120 ≤ x73 → x136 = x73)
    (ex137 : x137 = (x132 * x136))
    (ex138 : x138 = (x130 - x137))
    (ex139 : x139 = (u28 * x138))
    (ex140a : x73 < x125 → x140 = x130)
    (ex140b : x125 ≤ x73 → x140 = x73)
    (ex141 : x141 = (x132 * x140))
    (ex142 : x142 = (x130 - x141))
    (ex143 : x143 = (u28 * x142))
    (ey0 : y0 = (x135 * u16))
    (ey1 : y1 = (x139 * u17))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x143 * u18))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (x135 * u19))
    (ey6 : y6 = (x139 * u20))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (x143 * u21))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (x135 * u22))
    (ey11 : y11 = (x139 * u23))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (x143 * u24))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (x135 * u25))
    (ey16 : y16 = (x139 * u26))
    (ey17 : y17 = (y15 + y16))
    (ey18 : y18 = (x143 * u27))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (s0 * y4))
    (ey21 : y21 = (s1 * y9))
    (ey22 : y22 = (y20 + y21))
    (ey23 : y23 = (s2 * y14))
    (ey24 : y24 = (y22 + y23))
    (ey25 : y25 = (s3 * y19))
    (ey26 : y26 = (y24 + y25))
    (ey27 : y27 = (x129 - s8))
    (ey28 : y28 = (u28 * y27))
    : y26 = y28 := by
  rcases lt_or_ge x73 x125 with c0 | c0
  · rcases lt_or_ge x73 x120 with c1 | c1
    · rcases lt_or_ge x73 x116 with c2 | c2
      · rcases lt_or_ge x114 x73 with c3 | c3
        · rcases lt_or_ge x107 x73 with c4 | c4
          · rcases lt_or_ge x100 x73 with c5 | c5
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h40 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
              have h41 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h40 + ex104
              have h42 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h41 + ex106
              have h44 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
              have h45 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h44 + ex111
              have h46 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h45 + ex113
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h42
              have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h46
              have h51 : x115 = 0 := by linear_combination (max_no ex115 c5.le) + ex73
              have h52 : x117 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination (max_yes ex117 c2.le) + h48
              have h53 : x118 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex118 + h51 + h52
              have h54 : x119 = 0 := by linear_combination (max_no ex119 c4.le) + ex73
              have h55 : x121 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination (max_yes ex121 c1.le) + h49
              have h56 : x122 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex122 + h54 + h55
              have h57 : x123 = -s0*u16 - s0*u17 - s1*u19 - s1*u20 - s2*u22 - s2*u23 - s3*u25 - s3*u26 := by linear_combination ex123 + h53 + h56
              have h58 : x124 = 0 := by linear_combination (max_no ex124 c3.le) + ex73
              have h59 : x126 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination (max_yes ex126 c0.le) + h50
              have h60 : x127 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex127 + h58 + h59
              have h61 : x128 = -s0*u16 - s0*u17 - s0*u18 - s1*u19 - s1*u20 - s1*u21 - s2*u22 - s2*u23 - s2*u24 - s3*u25 - s3*u26 - s3*u27 := by linear_combination ex128 + h57 + h60
              have h62 : x129 = -s0*u16 - s0*u17 - s0*u18 - s1*u19 - s1*u20 - s1*u21 - s2*u22 - s2*u23 - s2*u24 - s3*u25 - s3*u26 - s3*u27 + s8 := by linear_combination ex129 + h61
              have h63 : x131 = 1 := by linear_combination (ex131a c2) + ex130
              have h64 : x133 = 2 := by linear_combination ex133 + (x132)*h63 + (1)*ex132
              have h65 : x134 = -1 := by linear_combination ex134 + ex130 - h64
              have h66 : x135 = -u28 := by linear_combination ex135 + (u28)*h65
              have h67 : y0 = -u16*u28 := by linear_combination ey0 + (u16)*h66
              have h68 : x136 = 1 := by linear_combination (ex136a c1) + ex130
              have h69 : x137 = 2 := by linear_combination ex137 + (x136)*ex132 + (2)*h68
              have h70 : x138 = -1 := by linear_combination ex138 + ex130 - h69
              have h71 : x139 = -u28 := by linear_combination ex139 + (u28)*h70
              have h72 : y1 = -u17*u28 := by linear_combination ey1 + (u17)*h71
              have h73 : y2 = -u16*u28 - u17*u28 := by linear_combination ey2 + h67 + h72
              have h74 : x140 = 1 := by linear_combination (ex140a c0) + ex130
              have h75 : x141 = 2 := by linear_combination ex141 + (x140)*ex132 + (2)*h74
              have h76 : x142 = -1 := by linear_combination ex142 + ex130 - h75
              have h77 : x143 = -u28 := by linear_combination ex143 + (u28)*h76
              have h78 : y3 = -u18*u28 := by linear_combination ey3 + (u18)*h77
              have h79 : y4 = -u16*u28 - u17*u28 - u18*u28 := by linear_combination ey4 + h73 + h78
              have h80 : y5 = -u19*u28 := by linear_combination ey5 + (u19)*h66
              have h81 : y6 = -u20*u28 := by linear_combination ey6 + (u20)*h71
              have h82 : y7 = -u19*u28 - u20*u28 := by linear_combination ey7 + h80 + h81
              have h83 : y8 = -u21*u28 := by linear_combination ey8 + (u21)*h77
              have h84 : y9 = -u19*u28 - u20*u28 - u21*u28 := by linear_combination ey9 + h82 + h83
              have h85 : y10 = -u22*u28 := by linear_combination ey10 + (u22)*h66
              have h86 : y11 = -u23*u28 := by linear_combination ey11 + (u23)*h71
              have h87 : y12 = -u22*u28 - u23*u28 := by linear_combination ey12 + h85 + h86
              have h88 : y13 = -u24*u28 := by linear_combination ey13 + (u24)*h77
              have h89 : y14 = -u22*u28 - u23*u28 - u24*u28 := by linear_combination ey14 + h87 + h88
              have h90 : y15 = -u25*u28 := by linear_combination ey15 + (u25)*h66
              have h91 : y16 = -u26*u28 := by linear_combination ey16 + (u26)*h71
              have h92 : y17 = -u25*u28 - u26*u28 := by linear_combination ey17 + h90 + h91
              have h93 : y18 = -u27*u28 := by linear_combination ey18 + (u27)*h77
              have h94 : y19 = -u25*u28 - u26*u28 - u27*u28 := by linear_combination ey19 + h92 + h93
              have h95 : y20 = -s0*u16*u28 - s0*u17*u28 - s0*u18*u28 := by linear_combination ey20 + (s0)*h79
              have h96 : y21 = -s1*u19*u28 - s1*u20*u28 - s1*u21*u28 := by linear_combination ey21 + (s1)*h84
              have h97 : y22 = -s0*u16*u28 - s0*u17*u28 - s0*u18*u28 - s1*u19*u28 - s1*u20*u28 - s1*u21*u28 := by linear_combination ey22 + h95 + h96
              have h98 : y23 = -s2*u22*u28 - s2*u23*u28 - s2*u24*u28 := by linear_combination ey23 + (s2)*h89
              have h99 : y24 = -s0*u16*u28 - s0*u17*u28 - s0*u18*u28 - s1*u19*u28 - s1*u20*u28 - s1*u21*u28 - s2*u22*u28 - s2*u23*u28 - s2*u24*u28 := by linear_combination ey24 + h97 + h98
              have h100 : y25 = -s3*u25*u28 - s3*u26*u28 - s3*u27*u28 := by linear_combination ey25 + (s3)*h94
              have h101 : y26 = -s0*u16*u28 - s0*u17*u28 - s0*u18*u28 - s1*u19*u28 - s1*u20*u28 - s1*u21*u28 - s2*u22*u28 - s2*u23*u28 - s2*u24*u28 - s3*u25*u28 - s3*u26*u28 - s3*u27*u28 := by linear_combination ey26 + h99 + h100
              have h102 : y27 = -s0*u16 - s0*u17 - s0*u18 - s1*u19 - s1*u20 - s1*u21 - s2*u22 - s2*u23 - s2*u24 - s3*u25 - s3*u26 - s3*u27 := by linear_combination ey27 + h62
              have h103 : y28 = -s0*u16*u28 - s0*u17*u28 - s0*u18*u28 - s1*u19*u28 - s1*u20*u28 - s1*u21*u28 - s2*u22*u28 - s2*u23*u28 - s2*u24*u28 - s3*u25*u28 - s3*u26*u28 - s3*u27*u28 := by linear_combination ey28 + (u28)*h102
              have h104 : y26 = y28 := by linear_combination h101 - h103
              exact h104
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h39 : (0:ℝ) ≤ s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination c5 - ex73 + h38
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h49 : (0:ℝ) < -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination c2 - ex73 + h48
              exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h49)).elim
          · have h36 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
            have h37 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h36 + ex104
            have h38 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h37 + ex106
            have h39 : (0:ℝ) ≤ s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination c4 - ex73 + h38
            have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h38
            have h50 : (0:ℝ) < -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination c1 - ex73 + h49
            exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h50)).elim
        · have h36 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
          have h37 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h36 + ex111
          have h38 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h37 + ex113
          have h39 : (0:ℝ) ≤ s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination c3 - ex73 + h38
          have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h38
          have h51 : (0:ℝ) < -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination c0 - ex73 + h50
          exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h51)).elim
      · rcases lt_or_ge x114 x73 with c3 | c3
        · rcases lt_or_ge x107 x73 with c4 | c4
          · rcases lt_or_ge x100 x73 with c5 | c5
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h39 : (0:ℝ) < -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination c5 - h38 + ex73
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h49 : (0:ℝ) ≤ s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination c2 - h48 + ex73
              exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h49)).elim
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h40 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
              have h41 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h40 + ex104
              have h42 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h41 + ex106
              have h44 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
              have h45 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h44 + ex111
              have h46 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h45 + ex113
              have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h42
              have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h46
              have h51 : x115 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination (max_yes ex115 c5) + h38
              have h52 : x117 = 0 := by linear_combination (max_no ex117 c2) + ex73
              have h53 : x118 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex118 + h51 + h52
              have h54 : x119 = 0 := by linear_combination (max_no ex119 c4.le) + ex73
              have h55 : x121 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination (max_yes ex121 c1.le) + h49
              have h56 : x122 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex122 + h54 + h55
              have h57 : x123 = s0*u16 - s0*u17 + s1*u19 - s1*u20 + s2*u22 - s2*u23 + s3*u25 - s3*u26 := by linear_combination ex123 + h53 + h56
              have h58 : x124 = 0 := by linear_combination (max_no ex124 c3.le) + ex73
              have h59 : x126 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination (max_yes ex126 c0.le) + h50
              have h60 : x127 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex127 + h58 + h59
              have h61 : x128 = s0*u16 - s0*u17 - s0*u18 + s1*u19 - s1*u20 - s1*u21 + s2*u22 - s2*u23 - s2*u24 + s3*u25 - s3*u26 - s3*u27 := by linear_combination ex128 + h57 + h60
              have h62 : x129 = s0*u16 - s0*u17 - s0*u18 + s1*u19 - s1*u20 - s1*u21 + s2*u22 - s2*u23 - s2*u24 + s3*u25 - s3*u26 - s3*u27 + s8 := by linear_combination ex129 + h61
              have h63 : x136 = 1 := by linear_combination (ex136a c1) + ex130
              have h64 : x137 = 2 := by linear_combination ex137 + (x136)*ex132 + (2)*h63
              have h65 : x138 = -1 := by linear_combination ex138 + ex130 - h64
              have h66 : x139 = -u28 := by linear_combination ex139 + (u28)*h65
              have h67 : x131 = 0 := by linear_combination (ex131b c2) + ex73
              have h68 : x133 = 0 := by linear_combination ex133 + (x132)*h67 + (0)*ex132
              have h69 : x134 = 1 := by linear_combination ex134 + ex130 - h68
              have h70 : x135 = u28 := by linear_combination ex135 + (u28)*h69
              have h71 : y0 = u16*u28 := by linear_combination ey0 + (u16)*h70
              have h72 : y1 = -u17*u28 := by linear_combination ey1 + (u17)*h66
              have h73 : y2 = u16*u28 - u17*u28 := by linear_combination ey2 + h71 + h72
              have h74 : x140 = 1 := by linear_combination (ex140a c0) + ex130
              have h75 : x141 = 2 := by linear_combination ex141 + (x140)*ex132 + (2)*h74
              have h76 : x142 = -1 := by linear_combination ex142 + ex130 - h75
              have h77 : x143 = -u28 := by linear_combination ex143 + (u28)*h76
              have h78 : y3 = -u18*u28 := by linear_combination ey3 + (u18)*h77
              have h79 : y4 = u16*u28 - u17*u28 - u18*u28 := by linear_combination ey4 + h73 + h78
              have h80 : y5 = u19*u28 := by linear_combination ey5 + (u19)*h70
              have h81 : y6 = -u20*u28 := by linear_combination ey6 + (u20)*h66
              have h82 : y7 = u19*u28 - u20*u28 := by linear_combination ey7 + h80 + h81
              have h83 : y8 = -u21*u28 := by linear_combination ey8 + (u21)*h77
              have h84 : y9 = u19*u28 - u20*u28 - u21*u28 := by linear_combination ey9 + h82 + h83
              have h85 : y10 = u22*u28 := by linear_combination ey10 + (u22)*h70
              have h86 : y11 = -u23*u28 := by linear_combination ey11 + (u23)*h66
              have h87 : y12 = u22*u28 - u23*u28 := by linear_combination ey12 + h85 + h86
              have h88 : y13 = -u24*u28 := by linear_combination ey13 + (u24)*h77
              have h89 : y14 = u22*u28 - u23*u28 - u24*u28 := by linear_combination ey14 + h87 + h88
              have h90 : y15 = u25*u28 := by linear_combination ey15 + (u25)*h70
              have h91 : y16 = -u26*u28 := by linear_combination ey16 + (u26)*h66
              have h92 : y17 = u25*u28 - u26*u28 := by linear_combination ey17 + h90 + h91
              have h93 : y18 = -u27*u28 := by linear_combination ey18 + (u27)*h77
              have h94 : y19 = u25*u28 - u26*u28 - u27*u28 := by linear_combination ey19 + h92 + h93
              have h95 : y20 = s0*u16*u28 - s0*u17*u28 - s0*u18*u28 := by linear_combination ey20 + (s0)*h79
              have h96 : y21 = s1*u19*u28 - s1*u20*u28 - s1*u21*u28 := by linear_combination ey21 + (s1)*h84
              have h97 : y22 = s0*u16*u28 - s0*u17*u28 - s0*u18*u28 + s1*u19*u28 - s1*u20*u28 - s1*u21*u28 := by linear_combination ey22 + h95 + h96
              have h98 : y23 = s2*u22*u28 - s2*u23*u28 - s2*u24*u28 := by linear_combination ey23 + (s2)*h89
              have h99 : y24 = s0*u16*u28 - s0*u17*u28 - s0*u18*u28 + s1*u19*u28 - s1*u20*u28 - s1*u21*u28 + s2*u22*u28 - s2*u23*u28 - s2*u24*u28 := by linear_combination ey24 + h97 + h98
              have h100 : y25 = s3*u25*u28 - s3*u26*u28 - s3*u27*u28 := by linear_combination ey25 + (s3)*h94
              have h101 : y26 = s0*u16*u28 - s0*u17*u28 - s0*u18*u28 + s1*u19*u28 - s1*u20*u28 - s1*u21*u28 + s2*u22*u28 - s2*u23*u28 - s2*u24*u28 + s3*u25*u28 - s3*u26*u28 - s3*u27*u28 := by linear_combination ey26 + h99 + h100
              have h102 : y27 = s0*u16 - s0*u17 - s0*u18 + s1*u19 - s1*u20 - s1*u21 + s2*u22 - s2*u23 - s2*u24 + s3*u25 - s3*u26 - s3*u27 := by linear_combination ey27 + h62
              have h103 : y28 = s0*u16*u28 - s0*u17*u28 - s0*u18*u28 + s1*u19*u28 - s1*u20*u28 - s1*u21*u28 + s2*u22*u28 - s2*u23*u28 - s2*u24*u28 + s3*u25*u28 - s3*u26*u28 - s3*u27*u28 := by linear_combination ey28 + (u28)*h102
              have h104 : y26 = y28 := by linear_combination h101 - h103
              exact h104
          · have h36 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
            have h37 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h36 + ex104
            have h38 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h37 + ex106
            have h39 : (0:ℝ) ≤ s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination c4 - ex73 + h38
            have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h38
            have h50 : (0:ℝ) < -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination c1 - ex73 + h49
            exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h50)).elim
        · have h36 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
          have h37 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h36 + ex111
          have h38 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h37 + ex113
          have h39 : (0:ℝ) ≤ s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination c3 - ex73 + h38
          have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h38
          have h51 : (0:ℝ) < -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination c0 - ex73 + h50
          exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h51)).elim
    · rcases lt_or_ge x73 x116 with c2 | c2
      · rcases lt_or_ge x114 x73 with c3 | c3
        · rcases lt_or_ge x107 x73 with c4 | c4
          · have h36 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
            have h37 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h36 + ex104
            have h38 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h37 + ex106
            have h39 : (0:ℝ) < -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination c4 - h38 + ex73
            have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h38
            have h50 : (0:ℝ) ≤ s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination c1 - h49 + ex73
            exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h50)).elim
          · rcases lt_or_ge x100 x73 with c5 | c5
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h40 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
              have h41 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h40 + ex104
              have h42 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h41 + ex106
              have h44 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
              have h45 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h44 + ex111
              have h46 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h45 + ex113
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h46
              have h51 : x115 = 0 := by linear_combination (max_no ex115 c5.le) + ex73
              have h52 : x117 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination (max_yes ex117 c2.le) + h48
              have h53 : x118 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex118 + h51 + h52
              have h54 : x119 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination (max_yes ex119 c4) + h42
              have h55 : x121 = 0 := by linear_combination (max_no ex121 c1) + ex73
              have h56 : x122 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex122 + h54 + h55
              have h57 : x123 = -s0*u16 + s0*u17 - s1*u19 + s1*u20 - s2*u22 + s2*u23 - s3*u25 + s3*u26 := by linear_combination ex123 + h53 + h56
              have h58 : x124 = 0 := by linear_combination (max_no ex124 c3.le) + ex73
              have h59 : x126 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination (max_yes ex126 c0.le) + h50
              have h60 : x127 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex127 + h58 + h59
              have h61 : x128 = -s0*u16 + s0*u17 - s0*u18 - s1*u19 + s1*u20 - s1*u21 - s2*u22 + s2*u23 - s2*u24 - s3*u25 + s3*u26 - s3*u27 := by linear_combination ex128 + h57 + h60
              have h62 : x129 = -s0*u16 + s0*u17 - s0*u18 - s1*u19 + s1*u20 - s1*u21 - s2*u22 + s2*u23 - s2*u24 - s3*u25 + s3*u26 - s3*u27 + s8 := by linear_combination ex129 + h61
              have h63 : x131 = 1 := by linear_combination (ex131a c2) + ex130
              have h64 : x133 = 2 := by linear_combination ex133 + (x132)*h63 + (1)*ex132
              have h65 : x134 = -1 := by linear_combination ex134 + ex130 - h64
              have h66 : x135 = -u28 := by linear_combination ex135 + (u28)*h65
              have h67 : y0 = -u16*u28 := by linear_combination ey0 + (u16)*h66
              have h68 : x136 = 0 := by linear_combination (ex136b c1) + ex73
              have h69 : x137 = 0 := by linear_combination ex137 + (x136)*ex132 + (2)*h68
              have h70 : x138 = 1 := by linear_combination ex138 + ex130 - h69
              have h71 : x139 = u28 := by linear_combination ex139 + (u28)*h70
              have h72 : y1 = u17*u28 := by linear_combination ey1 + (u17)*h71
              have h73 : y2 = -u16*u28 + u17*u28 := by linear_combination ey2 + h67 + h72
              have h74 : x140 = 1 := by linear_combination (ex140a c0) + ex130
              have h75 : x141 = 2 := by linear_combination ex141 + (x140)*ex132 + (2)*h74
              have h76 : x142 = -1 := by linear_combination ex142 + ex130 - h75
              have h77 : x143 = -u28 := by linear_combination ex143 + (u28)*h76
              have h78 : y3 = -u18*u28 := by linear_combination ey3 + (u18)*h77
              have h79 : y4 = -u16*u28 + u17*u28 - u18*u28 := by linear_combination ey4 + h73 + h78
              have h80 : y5 = -u19*u28 := by linear_combination ey5 + (u19)*h66
              have h81 : y6 = u20*u28 := by linear_combination ey6 + (u20)*h71
              have h82 : y7 = -u19*u28 + u20*u28 := by linear_combination ey7 + h80 + h81
              have h83 : y8 = -u21*u28 := by linear_combination ey8 + (u21)*h77
              have h84 : y9 = -u19*u28 + u20*u28 - u21*u28 := by linear_combination ey9 + h82 + h83
              have h85 : y10 = -u22*u28 := by linear_combination ey10 + (u22)*h66
              have h86 : y11 = u23*u28 := by linear_combination ey11 + (u23)*h71
              have h87 : y12 = -u22*u28 + u23*u28 := by linear_combination ey12 + h85 + h86
              have h88 : y13 = -u24*u28 := by linear_combination ey13 + (u24)*h77
              have h89 : y14 = -u22*u28 + u23*u28 - u24*u28 := by linear_combination ey14 + h87 + h88
              have h90 : y15 = -u25*u28 := by linear_combination ey15 + (u25)*h66
              have h91 : y16 = u26*u28 := by linear_combination ey16 + (u26)*h71
              have h92 : y17 = -u25*u28 + u26*u28 := by linear_combination ey17 + h90 + h91
              have h93 : y18 = -u27*u28 := by linear_combination ey18 + (u27)*h77
              have h94 : y19 = -u25*u28 + u26*u28 - u27*u28 := by linear_combination ey19 + h92 + h93
              have h95 : y20 = -s0*u16*u28 + s0*u17*u28 - s0*u18*u28 := by linear_combination ey20 + (s0)*h79
              have h96 : y21 = -s1*u19*u28 + s1*u20*u28 - s1*u21*u28 := by linear_combination ey21 + (s1)*h84
              have h97 : y22 = -s0*u16*u28 + s0*u17*u28 - s0*u18*u28 - s1*u19*u28 + s1*u20*u28 - s1*u21*u28 := by linear_combination ey22 + h95 + h96
              have h98 : y23 = -s2*u22*u28 + s2*u23*u28 - s2*u24*u28 := by linear_combination ey23 + (s2)*h89
              have h99 : y24 = -s0*u16*u28 + s0*u17*u28 - s0*u18*u28 - s1*u19*u28 + s1*u20*u28 - s1*u21*u28 - s2*u22*u28 + s2*u23*u28 - s2*u24*u28 := by linear_combination ey24 + h97 + h98
              have h100 : y25 = -s3*u25*u28 + s3*u26*u28 - s3*u27*u28 := by linear_combination ey25 + (s3)*h94
              have h101 : y26 = -s0*u16*u28 + s0*u17*u28 - s0*u18*u28 - s1*u19*u28 + s1*u20*u28 - s1*u21*u28 - s2*u22*u28 + s2*u23*u28 - s2*u24*u28 - s3*u25*u28 + s3*u26*u28 - s3*u27*u28 := by linear_combination ey26 + h99 + h100
              have h102 : y27 = -s0*u16 + s0*u17 - s0*u18 - s1*u19 + s1*u20 - s1*u21 - s2*u22 + s2*u23 - s2*u24 - s3*u25 + s3*u26 - s3*u27 := by linear_combination ey27 + h62
              have h103 : y28 = -s0*u16*u28 + s0*u17*u28 - s0*u18*u28 - s1*u19*u28 + s1*u20*u28 - s1*u21*u28 - s2*u22*u28 + s2*u23*u28 - s2*u24*u28 - s3*u25*u28 + s3*u26*u28 - s3*u27*u28 := by linear_combination ey28 + (u28)*h102
              have h104 : y26 = y28 := by linear_combination h101 - h103
              exact h104
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h39 : (0:ℝ) ≤ s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination c5 - ex73 + h38
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h49 : (0:ℝ) < -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination c2 - ex73 + h48
              exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h49)).elim
        · have h36 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
          have h37 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h36 + ex111
          have h38 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h37 + ex113
          have h39 : (0:ℝ) ≤ s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination c3 - ex73 + h38
          have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h38
          have h51 : (0:ℝ) < -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination c0 - ex73 + h50
          exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h51)).elim
      · rcases lt_or_ge x114 x73 with c3 | c3
        · rcases lt_or_ge x107 x73 with c4 | c4
          · have h36 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
            have h37 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h36 + ex104
            have h38 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h37 + ex106
            have h39 : (0:ℝ) < -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination c4 - h38 + ex73
            have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h38
            have h50 : (0:ℝ) ≤ s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination c1 - h49 + ex73
            exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h50)).elim
          · rcases lt_or_ge x100 x73 with c5 | c5
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h39 : (0:ℝ) < -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination c5 - h38 + ex73
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h49 : (0:ℝ) ≤ s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination c2 - h48 + ex73
              exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h49)).elim
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h40 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
              have h41 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h40 + ex104
              have h42 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h41 + ex106
              have h44 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
              have h45 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h44 + ex111
              have h46 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h45 + ex113
              have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h46
              have h51 : x115 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination (max_yes ex115 c5) + h38
              have h52 : x117 = 0 := by linear_combination (max_no ex117 c2) + ex73
              have h53 : x118 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex118 + h51 + h52
              have h54 : x119 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination (max_yes ex119 c4) + h42
              have h55 : x121 = 0 := by linear_combination (max_no ex121 c1) + ex73
              have h56 : x122 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex122 + h54 + h55
              have h57 : x123 = s0*u16 + s0*u17 + s1*u19 + s1*u20 + s2*u22 + s2*u23 + s3*u25 + s3*u26 := by linear_combination ex123 + h53 + h56
              have h58 : x124 = 0 := by linear_combination (max_no ex124 c3.le) + ex73
              have h59 : x126 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination (max_yes ex126 c0.le) + h50
              have h60 : x127 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex127 + h58 + h59
              have h61 : x128 = s0*u16 + s0*u17 - s0*u18 + s1*u19 + s1*u20 - s1*u21 + s2*u22 + s2*u23 - s2*u24 + s3*u25 + s3*u26 - s3*u27 := by linear_combination ex128 + h57 + h60
              have h62 : x129 = s0*u16 + s0*u17 - s0*u18 + s1*u19 + s1*u20 - s1*u21 + s2*u22 + s2*u23 - s2*u24 + s3*u25 + s3*u26 - s3*u27 + s8 := by linear_combination ex129 + h61
              have h63 : x140 = 1 := by linear_combination (ex140a c0) + ex130
              have h64 : x141 = 2 := by linear_combination ex141 + (x140)*ex132 + (2)*h63
              have h65 : x142 = -1 := by linear_combination ex142 + ex130 - h64
              have h66 : x143 = -u28 := by linear_combination ex143 + (u28)*h65
              have h67 : x131 = 0 := by linear_combination (ex131b c2) + ex73
              have h68 : x133 = 0 := by linear_combination ex133 + (x132)*h67 + (0)*ex132
              have h69 : x134 = 1 := by linear_combination ex134 + ex130 - h68
              have h70 : x135 = u28 := by linear_combination ex135 + (u28)*h69
              have h71 : y0 = u16*u28 := by linear_combination ey0 + (u16)*h70
              have h72 : x136 = 0 := by linear_combination (ex136b c1) + ex73
              have h73 : x137 = 0 := by linear_combination ex137 + (x136)*ex132 + (2)*h72
              have h74 : x138 = 1 := by linear_combination ex138 + ex130 - h73
              have h75 : x139 = u28 := by linear_combination ex139 + (u28)*h74
              have h76 : y1 = u17*u28 := by linear_combination ey1 + (u17)*h75
              have h77 : y2 = u16*u28 + u17*u28 := by linear_combination ey2 + h71 + h76
              have h78 : y3 = -u18*u28 := by linear_combination ey3 + (u18)*h66
              have h79 : y4 = u16*u28 + u17*u28 - u18*u28 := by linear_combination ey4 + h77 + h78
              have h80 : y5 = u19*u28 := by linear_combination ey5 + (u19)*h70
              have h81 : y6 = u20*u28 := by linear_combination ey6 + (u20)*h75
              have h82 : y7 = u19*u28 + u20*u28 := by linear_combination ey7 + h80 + h81
              have h83 : y8 = -u21*u28 := by linear_combination ey8 + (u21)*h66
              have h84 : y9 = u19*u28 + u20*u28 - u21*u28 := by linear_combination ey9 + h82 + h83
              have h85 : y10 = u22*u28 := by linear_combination ey10 + (u22)*h70
              have h86 : y11 = u23*u28 := by linear_combination ey11 + (u23)*h75
              have h87 : y12 = u22*u28 + u23*u28 := by linear_combination ey12 + h85 + h86
              have h88 : y13 = -u24*u28 := by linear_combination ey13 + (u24)*h66
              have h89 : y14 = u22*u28 + u23*u28 - u24*u28 := by linear_combination ey14 + h87 + h88
              have h90 : y15 = u25*u28 := by linear_combination ey15 + (u25)*h70
              have h91 : y16 = u26*u28 := by linear_combination ey16 + (u26)*h75
              have h92 : y17 = u25*u28 + u26*u28 := by linear_combination ey17 + h90 + h91
              have h93 : y18 = -u27*u28 := by linear_combination ey18 + (u27)*h66
              have h94 : y19 = u25*u28 + u26*u28 - u27*u28 := by linear_combination ey19 + h92 + h93
              have h95 : y20 = s0*u16*u28 + s0*u17*u28 - s0*u18*u28 := by linear_combination ey20 + (s0)*h79
              have h96 : y21 = s1*u19*u28 + s1*u20*u28 - s1*u21*u28 := by linear_combination ey21 + (s1)*h84
              have h97 : y22 = s0*u16*u28 + s0*u17*u28 - s0*u18*u28 + s1*u19*u28 + s1*u20*u28 - s1*u21*u28 := by linear_combination ey22 + h95 + h96
              have h98 : y23 = s2*u22*u28 + s2*u23*u28 - s2*u24*u28 := by linear_combination ey23 + (s2)*h89
              have h99 : y24 = s0*u16*u28 + s0*u17*u28 - s0*u18*u28 + s1*u19*u28 + s1*u20*u28 - s1*u21*u28 + s2*u22*u28 + s2*u23*u28 - s2*u24*u28 := by linear_combination ey24 + h97 + h98
              have h100 : y25 = s3*u25*u28 + s3*u26*u28 - s3*u27*u28 := by linear_combination ey25 + (s3)*h94
              have h101 : y26 = s0*u16*u28 + s0*u17*u28 - s0*u18*u28 + s1*u19*u28 + s1*u20*u28 - s1*u21*u28 + s2*u22*u28 + s2*u23*u28 - s2*u24*u28 + s3*u25*u28 + s3*u26*u28 - s3*u27*u28 := by linear_combination ey26 + h99 + h100
              have h102 : y27 = s0*u16 + s0*u17 - s0*u18 + s1*u19 + s1*u20 - s1*u21 + s2*u22 + s2*u23 - s2*u24 + s3*u25 + s3*u26 - s3*u27 := by linear_combination ey27 + h62
              have h103 : y28 = s0*u16*u28 + s0*u17*u28 - s0*u18*u28 + s1*u19*u28 + s1*u20*u28 - s1*u21*u28 + s2*u22*u28 + s2*u23*u28 - s2*u24*u28 + s3*u25*u28 + s3*u26*u28 - s3*u27*u28 := by linear_combination ey28 + (u28)*h102
              have h104 : y26 = y28 := by linear_combination h101 - h103
              exact h104
        · have h36 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
          have h37 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h36 + ex111
          have h38 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h37 + ex113
          have h39 : (0:ℝ) ≤ s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination c3 - ex73 + h38
          have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h38
          have h51 : (0:ℝ) < -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination c0 - ex73 + h50
          exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h51)).elim
  · rcases lt_or_ge x73 x120 with c1 | c1
    · rcases lt_or_ge x73 x116 with c2 | c2
      · rcases lt_or_ge x114 x73 with c3 | c3
        · have h36 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
          have h37 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h36 + ex111
          have h38 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h37 + ex113
          have h39 : (0:ℝ) < -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination c3 - h38 + ex73
          have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h38
          have h51 : (0:ℝ) ≤ s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination c0 - h50 + ex73
          exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h51)).elim
        · rcases lt_or_ge x107 x73 with c4 | c4
          · rcases lt_or_ge x100 x73 with c5 | c5
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h40 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
              have h41 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h40 + ex104
              have h42 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h41 + ex106
              have h44 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
              have h45 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h44 + ex111
              have h46 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h45 + ex113
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h42
              have h51 : x115 = 0 := by linear_combination (max_no ex115 c5.le) + ex73
              have h52 : x117 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination (max_yes ex117 c2.le) + h48
              have h53 : x118 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex118 + h51 + h52
              have h54 : x119 = 0 := by linear_combination (max_no ex119 c4.le) + ex73
              have h55 : x121 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination (max_yes ex121 c1.le) + h49
              have h56 : x122 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex122 + h54 + h55
              have h57 : x123 = -s0*u16 - s0*u17 - s1*u19 - s1*u20 - s2*u22 - s2*u23 - s3*u25 - s3*u26 := by linear_combination ex123 + h53 + h56
              have h58 : x124 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination (max_yes ex124 c3) + h46
              have h59 : x126 = 0 := by linear_combination (max_no ex126 c0) + ex73
              have h60 : x127 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex127 + h58 + h59
              have h61 : x128 = -s0*u16 - s0*u17 + s0*u18 - s1*u19 - s1*u20 + s1*u21 - s2*u22 - s2*u23 + s2*u24 - s3*u25 - s3*u26 + s3*u27 := by linear_combination ex128 + h57 + h60
              have h62 : x129 = -s0*u16 - s0*u17 + s0*u18 - s1*u19 - s1*u20 + s1*u21 - s2*u22 - s2*u23 + s2*u24 - s3*u25 - s3*u26 + s3*u27 + s8 := by linear_combination ex129 + h61
              have h63 : x131 = 1 := by linear_combination (ex131a c2) + ex130
              have h64 : x133 = 2 := by linear_combination ex133 + (x132)*h63 + (1)*ex132
              have h65 : x134 = -1 := by linear_combination ex134 + ex130 - h64
              have h66 : x135 = -u28 := by linear_combination ex135 + (u28)*h65
              have h67 : y0 = -u16*u28 := by linear_combination ey0 + (u16)*h66
              have h68 : x136 = 1 := by linear_combination (ex136a c1) + ex130
              have h69 : x137 = 2 := by linear_combination ex137 + (x136)*ex132 + (2)*h68
              have h70 : x138 = -1 := by linear_combination ex138 + ex130 - h69
              have h71 : x139 = -u28 := by linear_combination ex139 + (u28)*h70
              have h72 : y1 = -u17*u28 := by linear_combination ey1 + (u17)*h71
              have h73 : y2 = -u16*u28 - u17*u28 := by linear_combination ey2 + h67 + h72
              have h74 : x140 = 0 := by linear_combination (ex140b c0) + ex73
              have h75 : x141 = 0 := by linear_combination ex141 + (x140)*ex132 + (2)*h74
              have h76 : x142 = 1 := by linear_combination ex142 + ex130 - h75
              have h77 : x143 = u28 := by linear_combination ex143 + (u28)*h76
              have h78 : y3 = u18*u28 := by linear_combination ey3 + (u18)*h77
              have h79 : y4 = -u16*u28 - u17*u28 + u18*u28 := by linear_combination ey4 + h73 + h78
              have h80 : y5 = -u19*u28 := by linear_combination ey5 + (u19)*h66
              have h81 : y6 = -u20*u28 := by linear_combination ey6 + (u20)*h71
              have h82 : y7 = -u19*u28 - u20*u28 := by linear_combination ey7 + h80 + h81
              have h83 : y8 = u21*u28 := by linear_combination ey8 + (u21)*h77
              have h84 : y9 = -u19*u28 - u20*u28 + u21*u28 := by linear_combination ey9 + h82 + h83
              have h85 : y10 = -u22*u28 := by linear_combination ey10 + (u22)*h66
              have h86 : y11 = -u23*u28 := by linear_combination ey11 + (u23)*h71
              have h87 : y12 = -u22*u28 - u23*u28 := by linear_combination ey12 + h85 + h86
              have h88 : y13 = u24*u28 := by linear_combination ey13 + (u24)*h77
              have h89 : y14 = -u22*u28 - u23*u28 + u24*u28 := by linear_combination ey14 + h87 + h88
              have h90 : y15 = -u25*u28 := by linear_combination ey15 + (u25)*h66
              have h91 : y16 = -u26*u28 := by linear_combination ey16 + (u26)*h71
              have h92 : y17 = -u25*u28 - u26*u28 := by linear_combination ey17 + h90 + h91
              have h93 : y18 = u27*u28 := by linear_combination ey18 + (u27)*h77
              have h94 : y19 = -u25*u28 - u26*u28 + u27*u28 := by linear_combination ey19 + h92 + h93
              have h95 : y20 = -s0*u16*u28 - s0*u17*u28 + s0*u18*u28 := by linear_combination ey20 + (s0)*h79
              have h96 : y21 = -s1*u19*u28 - s1*u20*u28 + s1*u21*u28 := by linear_combination ey21 + (s1)*h84
              have h97 : y22 = -s0*u16*u28 - s0*u17*u28 + s0*u18*u28 - s1*u19*u28 - s1*u20*u28 + s1*u21*u28 := by linear_combination ey22 + h95 + h96
              have h98 : y23 = -s2*u22*u28 - s2*u23*u28 + s2*u24*u28 := by linear_combination ey23 + (s2)*h89
              have h99 : y24 = -s0*u16*u28 - s0*u17*u28 + s0*u18*u28 - s1*u19*u28 - s1*u20*u28 + s1*u21*u28 - s2*u22*u28 - s2*u23*u28 + s2*u24*u28 := by linear_combination ey24 + h97 + h98
              have h100 : y25 = -s3*u25*u28 - s3*u26*u28 + s3*u27*u28 := by linear_combination ey25 + (s3)*h94
              have h101 : y26 = -s0*u16*u28 - s0*u17*u28 + s0*u18*u28 - s1*u19*u28 - s1*u20*u28 + s1*u21*u28 - s2*u22*u28 - s2*u23*u28 + s2*u24*u28 - s3*u25*u28 - s3*u26*u28 + s3*u27*u28 := by linear_combination ey26 + h99 + h100
              have h102 : y27 = -s0*u16 - s0*u17 + s0*u18 - s1*u19 - s1*u20 + s1*u21 - s2*u22 - s2*u23 + s2*u24 - s3*u25 - s3*u26 + s3*u27 := by linear_combination ey27 + h62
              have h103 : y28 = -s0*u16*u28 - s0*u17*u28 + s0*u18*u28 - s1*u19*u28 - s1*u20*u28 + s1*u21*u28 - s2*u22*u28 - s2*u23*u28 + s2*u24*u28 - s3*u25*u28 - s3*u26*u28 + s3*u27*u28 := by linear_combination ey28 + (u28)*h102
              have h104 : y26 = y28 := by linear_combination h101 - h103
              exact h104
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h39 : (0:ℝ) ≤ s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination c5 - ex73 + h38
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h49 : (0:ℝ) < -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination c2 - ex73 + h48
              exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h49)).elim
          · have h36 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
            have h37 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h36 + ex104
            have h38 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h37 + ex106
            have h39 : (0:ℝ) ≤ s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination c4 - ex73 + h38
            have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h38
            have h50 : (0:ℝ) < -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination c1 - ex73 + h49
            exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h50)).elim
      · rcases lt_or_ge x114 x73 with c3 | c3
        · have h36 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
          have h37 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h36 + ex111
          have h38 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h37 + ex113
          have h39 : (0:ℝ) < -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination c3 - h38 + ex73
          have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h38
          have h51 : (0:ℝ) ≤ s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination c0 - h50 + ex73
          exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h51)).elim
        · rcases lt_or_ge x107 x73 with c4 | c4
          · rcases lt_or_ge x100 x73 with c5 | c5
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h39 : (0:ℝ) < -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination c5 - h38 + ex73
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h49 : (0:ℝ) ≤ s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination c2 - h48 + ex73
              exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h49)).elim
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h40 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
              have h41 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h40 + ex104
              have h42 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h41 + ex106
              have h44 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
              have h45 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h44 + ex111
              have h46 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h45 + ex113
              have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h42
              have h51 : x115 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination (max_yes ex115 c5) + h38
              have h52 : x117 = 0 := by linear_combination (max_no ex117 c2) + ex73
              have h53 : x118 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex118 + h51 + h52
              have h54 : x119 = 0 := by linear_combination (max_no ex119 c4.le) + ex73
              have h55 : x121 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination (max_yes ex121 c1.le) + h49
              have h56 : x122 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex122 + h54 + h55
              have h57 : x123 = s0*u16 - s0*u17 + s1*u19 - s1*u20 + s2*u22 - s2*u23 + s3*u25 - s3*u26 := by linear_combination ex123 + h53 + h56
              have h58 : x124 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination (max_yes ex124 c3) + h46
              have h59 : x126 = 0 := by linear_combination (max_no ex126 c0) + ex73
              have h60 : x127 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex127 + h58 + h59
              have h61 : x128 = s0*u16 - s0*u17 + s0*u18 + s1*u19 - s1*u20 + s1*u21 + s2*u22 - s2*u23 + s2*u24 + s3*u25 - s3*u26 + s3*u27 := by linear_combination ex128 + h57 + h60
              have h62 : x129 = s0*u16 - s0*u17 + s0*u18 + s1*u19 - s1*u20 + s1*u21 + s2*u22 - s2*u23 + s2*u24 + s3*u25 - s3*u26 + s3*u27 + s8 := by linear_combination ex129 + h61
              have h63 : x136 = 1 := by linear_combination (ex136a c1) + ex130
              have h64 : x137 = 2 := by linear_combination ex137 + (x136)*ex132 + (2)*h63
              have h65 : x138 = -1 := by linear_combination ex138 + ex130 - h64
              have h66 : x139 = -u28 := by linear_combination ex139 + (u28)*h65
              have h67 : x131 = 0 := by linear_combination (ex131b c2) + ex73
              have h68 : x133 = 0 := by linear_combination ex133 + (x132)*h67 + (0)*ex132
              have h69 : x134 = 1 := by linear_combination ex134 + ex130 - h68
              have h70 : x135 = u28 := by linear_combination ex135 + (u28)*h69
              have h71 : y0 = u16*u28 := by linear_combination ey0 + (u16)*h70
              have h72 : y1 = -u17*u28 := by linear_combination ey1 + (u17)*h66
              have h73 : y2 = u16*u28 - u17*u28 := by linear_combination ey2 + h71 + h72
              have h74 : x140 = 0 := by linear_combination (ex140b c0) + ex73
              have h75 : x141 = 0 := by linear_combination ex141 + (x140)*ex132 + (2)*h74
              have h76 : x142 = 1 := by linear_combination ex142 + ex130 - h75
              have h77 : x143 = u28 := by linear_combination ex143 + (u28)*h76
              have h78 : y3 = u18*u28 := by linear_combination ey3 + (u18)*h77
              have h79 : y4 = u16*u28 - u17*u28 + u18*u28 := by linear_combination ey4 + h73 + h78
              have h80 : y5 = u19*u28 := by linear_combination ey5 + (u19)*h70
              have h81 : y6 = -u20*u28 := by linear_combination ey6 + (u20)*h66
              have h82 : y7 = u19*u28 - u20*u28 := by linear_combination ey7 + h80 + h81
              have h83 : y8 = u21*u28 := by linear_combination ey8 + (u21)*h77
              have h84 : y9 = u19*u28 - u20*u28 + u21*u28 := by linear_combination ey9 + h82 + h83
              have h85 : y10 = u22*u28 := by linear_combination ey10 + (u22)*h70
              have h86 : y11 = -u23*u28 := by linear_combination ey11 + (u23)*h66
              have h87 : y12 = u22*u28 - u23*u28 := by linear_combination ey12 + h85 + h86
              have h88 : y13 = u24*u28 := by linear_combination ey13 + (u24)*h77
              have h89 : y14 = u22*u28 - u23*u28 + u24*u28 := by linear_combination ey14 + h87 + h88
              have h90 : y15 = u25*u28 := by linear_combination ey15 + (u25)*h70
              have h91 : y16 = -u26*u28 := by linear_combination ey16 + (u26)*h66
              have h92 : y17 = u25*u28 - u26*u28 := by linear_combination ey17 + h90 + h91
              have h93 : y18 = u27*u28 := by linear_combination ey18 + (u27)*h77
              have h94 : y19 = u25*u28 - u26*u28 + u27*u28 := by linear_combination ey19 + h92 + h93
              have h95 : y20 = s0*u16*u28 - s0*u17*u28 + s0*u18*u28 := by linear_combination ey20 + (s0)*h79
              have h96 : y21 = s1*u19*u28 - s1*u20*u28 + s1*u21*u28 := by linear_combination ey21 + (s1)*h84
              have h97 : y22 = s0*u16*u28 - s0*u17*u28 + s0*u18*u28 + s1*u19*u28 - s1*u20*u28 + s1*u21*u28 := by linear_combination ey22 + h95 + h96
              have h98 : y23 = s2*u22*u28 - s2*u23*u28 + s2*u24*u28 := by linear_combination ey23 + (s2)*h89
              have h99 : y24 = s0*u16*u28 - s0*u17*u28 + s0*u18*u28 + s1*u19*u28 - s1*u20*u28 + s1*u21*u28 + s2*u22*u28 - s2*u23*u28 + s2*u24*u28 := by linear_combination ey24 + h97 + h98
              have h100 : y25 = s3*u25*u28 - s3*u26*u28 + s3*u27*u28 := by linear_combination ey25 + (s3)*h94
              have h101 : y26 = s0*u16*u28 - s0*u17*u28 + s0*u18*u28 + s1*u19*u28 - s1*u20*u28 + s1*u21*u28 + s2*u22*u28 - s2*u23*u28 + s2*u24*u28 + s3*u25*u28 - s3*u26*u28 + s3*u27*u28 := by linear_combination ey26 + h99 + h100
              have h102 : y27 = s0*u16 - s0*u17 + s0*u18 + s1*u19 - s1*u20 + s1*u21 + s2*u22 - s2*u23 + s2*u24 + s3*u25 - s3*u26 + s3*u27 := by linear_combination ey27 + h62
              have h103 : y28 = s0*u16*u28 - s0*u17*u28 + s0*u18*u28 + s1*u19*u28 - s1*u20*u28 + s1*u21*u28 + s2*u22*u28 - s2*u23*u28 + s2*u24*u28 + s3*u25*u28 - s3*u26*u28 + s3*u27*u28 := by linear_combination ey28 + (u28)*h102
              have h104 : y26 = y28 := by linear_combination h101 - h103
              exact h104
          · have h36 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
            have h37 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h36 + ex104
            have h38 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h37 + ex106
            have h39 : (0:ℝ) ≤ s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination c4 - ex73 + h38
            have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h38
            have h50 : (0:ℝ) < -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination c1 - ex73 + h49
            exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h50)).elim
    · rcases lt_or_ge x73 x116 with c2 | c2
      · rcases lt_or_ge x114 x73 with c3 | c3
        · have h36 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
          have h37 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h36 + ex111
          have h38 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h37 + ex113
          have h39 : (0:ℝ) < -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination c3 - h38 + ex73
          have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h38
          have h51 : (0:ℝ) ≤ s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination c0 - h50 + ex73
          exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h51)).elim
        · rcases lt_or_ge x107 x73 with c4 | c4
          · have h36 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
            have h37 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h36 + ex104
            have h38 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h37 + ex106
            have h39 : (0:ℝ) < -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination c4 - h38 + ex73
            have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h38
            have h50 : (0:ℝ) ≤ s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination c1 - h49 + ex73
            exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h50)).elim
          · rcases lt_or_ge x100 x73 with c5 | c5
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h40 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
              have h41 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h40 + ex104
              have h42 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h41 + ex106
              have h44 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
              have h45 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h44 + ex111
              have h46 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h45 + ex113
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h51 : x115 = 0 := by linear_combination (max_no ex115 c5.le) + ex73
              have h52 : x117 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination (max_yes ex117 c2.le) + h48
              have h53 : x118 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex118 + h51 + h52
              have h54 : x119 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination (max_yes ex119 c4) + h42
              have h55 : x121 = 0 := by linear_combination (max_no ex121 c1) + ex73
              have h56 : x122 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex122 + h54 + h55
              have h57 : x123 = -s0*u16 + s0*u17 - s1*u19 + s1*u20 - s2*u22 + s2*u23 - s3*u25 + s3*u26 := by linear_combination ex123 + h53 + h56
              have h58 : x124 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination (max_yes ex124 c3) + h46
              have h59 : x126 = 0 := by linear_combination (max_no ex126 c0) + ex73
              have h60 : x127 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex127 + h58 + h59
              have h61 : x128 = -s0*u16 + s0*u17 + s0*u18 - s1*u19 + s1*u20 + s1*u21 - s2*u22 + s2*u23 + s2*u24 - s3*u25 + s3*u26 + s3*u27 := by linear_combination ex128 + h57 + h60
              have h62 : x129 = -s0*u16 + s0*u17 + s0*u18 - s1*u19 + s1*u20 + s1*u21 - s2*u22 + s2*u23 + s2*u24 - s3*u25 + s3*u26 + s3*u27 + s8 := by linear_combination ex129 + h61
              have h63 : x131 = 1 := by linear_combination (ex131a c2) + ex130
              have h64 : x133 = 2 := by linear_combination ex133 + (x132)*h63 + (1)*ex132
              have h65 : x134 = -1 := by linear_combination ex134 + ex130 - h64
              have h66 : x135 = -u28 := by linear_combination ex135 + (u28)*h65
              have h67 : y0 = -u16*u28 := by linear_combination ey0 + (u16)*h66
              have h68 : x136 = 0 := by linear_combination (ex136b c1) + ex73
              have h69 : x137 = 0 := by linear_combination ex137 + (x136)*ex132 + (2)*h68
              have h70 : x138 = 1 := by linear_combination ex138 + ex130 - h69
              have h71 : x139 = u28 := by linear_combination ex139 + (u28)*h70
              have h72 : y1 = u17*u28 := by linear_combination ey1 + (u17)*h71
              have h73 : y2 = -u16*u28 + u17*u28 := by linear_combination ey2 + h67 + h72
              have h74 : x140 = 0 := by linear_combination (ex140b c0) + ex73
              have h75 : x141 = 0 := by linear_combination ex141 + (x140)*ex132 + (2)*h74
              have h76 : x142 = 1 := by linear_combination ex142 + ex130 - h75
              have h77 : x143 = u28 := by linear_combination ex143 + (u28)*h76
              have h78 : y3 = u18*u28 := by linear_combination ey3 + (u18)*h77
              have h79 : y4 = -u16*u28 + u17*u28 + u18*u28 := by linear_combination ey4 + h73 + h78
              have h80 : y5 = -u19*u28 := by linear_combination ey5 + (u19)*h66
              have h81 : y6 = u20*u28 := by linear_combination ey6 + (u20)*h71
              have h82 : y7 = -u19*u28 + u20*u28 := by linear_combination ey7 + h80 + h81
              have h83 : y8 = u21*u28 := by linear_combination ey8 + (u21)*h77
              have h84 : y9 = -u19*u28 + u20*u28 + u21*u28 := by linear_combination ey9 + h82 + h83
              have h85 : y10 = -u22*u28 := by linear_combination ey10 + (u22)*h66
              have h86 : y11 = u23*u28 := by linear_combination ey11 + (u23)*h71
              have h87 : y12 = -u22*u28 + u23*u28 := by linear_combination ey12 + h85 + h86
              have h88 : y13 = u24*u28 := by linear_combination ey13 + (u24)*h77
              have h89 : y14 = -u22*u28 + u23*u28 + u24*u28 := by linear_combination ey14 + h87 + h88
              have h90 : y15 = -u25*u28 := by linear_combination ey15 + (u25)*h66
              have h91 : y16 = u26*u28 := by linear_combination ey16 + (u26)*h71
              have h92 : y17 = -u25*u28 + u26*u28 := by linear_combination ey17 + h90 + h91
              have h93 : y18 = u27*u28 := by linear_combination ey18 + (u27)*h77
              have h94 : y19 = -u25*u28 + u26*u28 + u27*u28 := by linear_combination ey19 + h92 + h93
              have h95 : y20 = -s0*u16*u28 + s0*u17*u28 + s0*u18*u28 := by linear_combination ey20 + (s0)*h79
              have h96 : y21 = -s1*u19*u28 + s1*u20*u28 + s1*u21*u28 := by linear_combination ey21 + (s1)*h84
              have h97 : y22 = -s0*u16*u28 + s0*u17*u28 + s0*u18*u28 - s1*u19*u28 + s1*u20*u28 + s1*u21*u28 := by linear_combination ey22 + h95 + h96
              have h98 : y23 = -s2*u22*u28 + s2*u23*u28 + s2*u24*u28 := by linear_combination ey23 + (s2)*h89
              have h99 : y24 = -s0*u16*u28 + s0*u17*u28 + s0*u18*u28 - s1*u19*u28 + s1*u20*u28 + s1*u21*u28 - s2*u22*u28 + s2*u23*u28 + s2*u24*u28 := by linear_combination ey24 + h97 + h98
              have h100 : y25 = -s3*u25*u28 + s3*u26*u28 + s3*u27*u28 := by linear_combination ey25 + (s3)*h94
              have h101 : y26 = -s0*u16*u28 + s0*u17*u28 + s0*u18*u28 - s1*u19*u28 + s1*u20*u28 + s1*u21*u28 - s2*u22*u28 + s2*u23*u28 + s2*u24*u28 - s3*u25*u28 + s3*u26*u28 + s3*u27*u28 := by linear_combination ey26 + h99 + h100
              have h102 : y27 = -s0*u16 + s0*u17 + s0*u18 - s1*u19 + s1*u20 + s1*u21 - s2*u22 + s2*u23 + s2*u24 - s3*u25 + s3*u26 + s3*u27 := by linear_combination ey27 + h62
              have h103 : y28 = -s0*u16*u28 + s0*u17*u28 + s0*u18*u28 - s1*u19*u28 + s1*u20*u28 + s1*u21*u28 - s2*u22*u28 + s2*u23*u28 + s2*u24*u28 - s3*u25*u28 + s3*u26*u28 + s3*u27*u28 := by linear_combination ey28 + (u28)*h102
              have h104 : y26 = y28 := by linear_combination h101 - h103
              exact h104
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h39 : (0:ℝ) ≤ s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination c5 - ex73 + h38
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h49 : (0:ℝ) < -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination c2 - ex73 + h48
              exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h49)).elim
      · rcases lt_or_ge x114 x73 with c3 | c3
        · have h36 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
          have h37 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h36 + ex111
          have h38 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h37 + ex113
          have h39 : (0:ℝ) < -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination c3 - h38 + ex73
          have h50 : x125 = -s0*u18 - s1*u21 - s2*u24 - s3*u27 := by linear_combination ex125 - h38
          have h51 : (0:ℝ) ≤ s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination c0 - h50 + ex73
          exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h51)).elim
        · rcases lt_or_ge x107 x73 with c4 | c4
          · have h36 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
            have h37 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h36 + ex104
            have h38 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h37 + ex106
            have h39 : (0:ℝ) < -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination c4 - h38 + ex73
            have h49 : x120 = -s0*u17 - s1*u20 - s2*u23 - s3*u26 := by linear_combination ex120 - h38
            have h50 : (0:ℝ) ≤ s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination c1 - h49 + ex73
            exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h50)).elim
          · rcases lt_or_ge x100 x73 with c5 | c5
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h39 : (0:ℝ) < -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination c5 - h38 + ex73
              have h48 : x116 = -s0*u16 - s1*u19 - s2*u22 - s3*u25 := by linear_combination ex116 - h38
              have h49 : (0:ℝ) ≤ s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination c2 - h48 + ex73
              exact (lt_irrefl (0:ℝ) (by linear_combination h39 + h49)).elim
            · have h36 : x96 = s0*u16 + s1*u19 := by linear_combination ex96 + ex94 + ex95
              have h37 : x98 = s0*u16 + s1*u19 + s2*u22 := by linear_combination ex98 + h36 + ex97
              have h38 : x100 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex100 + h37 + ex99
              have h40 : x103 = s0*u17 + s1*u20 := by linear_combination ex103 + ex101 + ex102
              have h41 : x105 = s0*u17 + s1*u20 + s2*u23 := by linear_combination ex105 + h40 + ex104
              have h42 : x107 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex107 + h41 + ex106
              have h44 : x110 = s0*u18 + s1*u21 := by linear_combination ex110 + ex108 + ex109
              have h45 : x112 = s0*u18 + s1*u21 + s2*u24 := by linear_combination ex112 + h44 + ex111
              have h46 : x114 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex114 + h45 + ex113
              have h51 : x115 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination (max_yes ex115 c5) + h38
              have h52 : x117 = 0 := by linear_combination (max_no ex117 c2) + ex73
              have h53 : x118 = s0*u16 + s1*u19 + s2*u22 + s3*u25 := by linear_combination ex118 + h51 + h52
              have h54 : x119 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination (max_yes ex119 c4) + h42
              have h55 : x121 = 0 := by linear_combination (max_no ex121 c1) + ex73
              have h56 : x122 = s0*u17 + s1*u20 + s2*u23 + s3*u26 := by linear_combination ex122 + h54 + h55
              have h57 : x123 = s0*u16 + s0*u17 + s1*u19 + s1*u20 + s2*u22 + s2*u23 + s3*u25 + s3*u26 := by linear_combination ex123 + h53 + h56
              have h58 : x124 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination (max_yes ex124 c3) + h46
              have h59 : x126 = 0 := by linear_combination (max_no ex126 c0) + ex73
              have h60 : x127 = s0*u18 + s1*u21 + s2*u24 + s3*u27 := by linear_combination ex127 + h58 + h59
              have h61 : x128 = s0*u16 + s0*u17 + s0*u18 + s1*u19 + s1*u20 + s1*u21 + s2*u22 + s2*u23 + s2*u24 + s3*u25 + s3*u26 + s3*u27 := by linear_combination ex128 + h57 + h60
              have h62 : x129 = s0*u16 + s0*u17 + s0*u18 + s1*u19 + s1*u20 + s1*u21 + s2*u22 + s2*u23 + s2*u24 + s3*u25 + s3*u26 + s3*u27 + s8 := by linear_combination ex129 + h61
              have h63 : x131 = 0 := by linear_combination (ex131b c2) + ex73
              have h64 : x133 = 0 := by linear_combination ex133 + (x132)*h63 + (0)*ex132
              have h65 : x134 = 1 := by linear_combination ex134 + ex130 - h64
              have h66 : x135 = u28 := by linear_combination ex135 + (u28)*h65
              have h67 : y0 = u16*u28 := by linear_combination ey0 + (u16)*h66
              have h68 : x136 = 0 := by linear_combination (ex136b c1) + ex73
              have h69 : x137 = 0 := by linear_combination ex137 + (x136)*ex132 + (2)*h68
              have h70 : x138 = 1 := by linear_combination ex138 + ex130 - h69
              have h71 : x139 = u28 := by linear_combination ex139 + (u28)*h70
              have h72 : y1 = u17*u28 := by linear_combination ey1 + (u17)*h71
              have h73 : y2 = u16*u28 + u17*u28 := by linear_combination ey2 + h67 + h72
              have h74 : x140 = 0 := by linear_combination (ex140b c0) + ex73
              have h75 : x141 = 0 := by linear_combination ex141 + (x140)*ex132 + (2)*h74
              have h76 : x142 = 1 := by linear_combination ex142 + ex130 - h75
              have h77 : x143 = u28 := by linear_combination ex143 + (u28)*h76
              have h78 : y3 = u18*u28 := by linear_combination ey3 + (u18)*h77
              have h79 : y4 = u16*u28 + u17*u28 + u18*u28 := by linear_combination ey4 + h73 + h78
              have h80 : y5 = u19*u28 := by linear_combination ey5 + (u19)*h66
              have h81 : y6 = u20*u28 := by linear_combination ey6 + (u20)*h71
              have h82 : y7 = u19*u28 + u20*u28 := by linear_combination ey7 + h80 + h81
              have h83 : y8 = u21*u28 := by linear_combination ey8 + (u21)*h77
              have h84 : y9 = u19*u28 + u20*u28 + u21*u28 := by linear_combination ey9 + h82 + h83
              have h85 : y10 = u22*u28 := by linear_combination ey10 + (u22)*h66
              have h86 : y11 = u23*u28 := by linear_combination ey11 + (u23)*h71
              have h87 : y12 = u22*u28 + u23*u28 := by linear_combination ey12 + h85 + h86
              have h88 : y13 = u24*u28 := by linear_combination ey13 + (u24)*h77
              have h89 : y14 = u22*u28 + u23*u28 + u24*u28 := by linear_combination ey14 + h87 + h88
              have h90 : y15 = u25*u28 := by linear_combination ey15 + (u25)*h66
              have h91 : y16 = u26*u28 := by linear_combination ey16 + (u26)*h71
              have h92 : y17 = u25*u28 + u26*u28 := by linear_combination ey17 + h90 + h91
              have h93 : y18 = u27*u28 := by linear_combination ey18 + (u27)*h77
              have h94 : y19 = u25*u28 + u26*u28 + u27*u28 := by linear_combination ey19 + h92 + h93
              have h95 : y20 = s0*u16*u28 + s0*u17*u28 + s0*u18*u28 := by linear_combination ey20 + (s0)*h79
              have h96 : y21 = s1*u19*u28 + s1*u20*u28 + s1*u21*u28 := by linear_combination ey21 + (s1)*h84
              have h97 : y22 = s0*u16*u28 + s0*u17*u28 + s0*u18*u28 + s1*u19*u28 + s1*u20*u28 + s1*u21*u28 := by linear_combination ey22 + h95 + h96
              have h98 : y23 = s2*u22*u28 + s2*u23*u28 + s2*u24*u28 := by linear_combination ey23 + (s2)*h89
              have h99 : y24 = s0*u16*u28 + s0*u17*u28 + s0*u18*u28 + s1*u19*u28 + s1*u20*u28 + s1*u21*u28 + s2*u22*u28 + s2*u23*u28 + s2*u24*u28 := by linear_combination ey24 + h97 + h98
              have h100 : y25 = s3*u25*u28 + s3*u26*u28 + s3*u27*u28 := by linear_combination ey25 + (s3)*h94
              have h101 : y26 = s0*u16*u28 + s0*u17*u28 + s0*u18*u28 + s1*u19*u28 + s1*u20*u28 + s1*u21*u28 + s2*u22*u28 + s2*u23*u28 + s2*u24*u28 + s3*u25*u28 + s3*u26*u28 + s3*u27*u28 := by linear_combination ey26 + h99 + h100
              have h102 : y27 = s0*u16 + s0*u17 + s0*u18 + s1*u19 + s1*u20 + s1*u21 + s2*u22 + s2*u23 + s2*u24 + s3*u25 + s3*u26 + s3*u27 := by linear_combination ey27 + h62
              have h103 : y28 = s0*u16*u28 + s0*u17*u28 + s0*u18*u28 + s1*u19*u28 + s1*u20*u28 + s1*u21*u28 + s2*u22*u28 + s2*u23*u28 + s2*u24*u28 + s3*u25*u28 + s3*u26*u28 + s3*u27*u28 := by linear_combination ey28 + (u28)*h102
              have h104 : y26 = y28 := by linear_combination h101 - h103
              exact h104

/-- witness attains the weighted mass increment -/
def Fact33 (s u n : Nat → ℝ) : Prop := (((((s 0) * ((((n 9) * (u 16)) + ((n 10) * (u 17))) + ((n 11) * (u 18)))) + ((s 1) * ((((n 9) * (u 19)) + ((n 10) * (u 20))) + ((n 11) * (u 21))))) + ((s 2) * ((((n 9) * (u 22)) + ((n 10) * (u 23))) + ((n 11) * (u 24))))) + ((s 3) * ((((n 9) * (u 25)) + ((n 10) * (u 26))) + ((n 11) * (u 27))))) = ((u 28) * ((n 8) - (s 8)))

theorem fact33 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact33 s u (g.stepR u s) := by
  unfold Fact33
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 16 28 rfl rfl), ← (Graph.input wf s u 17 29 rfl rfl), ← (Graph.input wf s u 18 30 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 19 31 rfl rfl), ← (Graph.input wf s u 20 32 rfl rfl), ← (Graph.input wf s u 21 33 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 22 34 rfl rfl), ← (Graph.input wf s u 23 35 rfl rfl), ← (Graph.input wf s u 24 36 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 25 37 rfl rfl), ← (Graph.input wf s u 26 38 rfl rfl), ← (Graph.input wf s u 27 39 rfl rfl), ← (Graph.input wf s u 28 40 rfl rfl), ← (Graph.state wf s u 8 rfl)]
  exact core33 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 73) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 130) (g.valR s u 131) (g.valR s u 132) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 136) (g.valR s u 137) (g.valR s u 138) (g.valR s u 139) (g.valR s u 140) (g.valR s u 141) (g.valR s u 142) (g.valR s u 143) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 32 73 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 53 94 (.bin .mul 0 28) rfl rfl) (Graph.row wf s u 54 95 (.bin .mul 1 31) rfl rfl) (Graph.row wf s u 55 96 (.bin .add 94 95) rfl rfl) (Graph.row wf s u 56 97 (.bin .mul 2 34) rfl rfl) (Graph.row wf s u 57 98 (.bin .add 96 97) rfl rfl) (Graph.row wf s u 58 99 (.bin .mul 3 37) rfl rfl) (Graph.row wf s u 59 100 (.bin .add 98 99) rfl rfl) (Graph.row wf s u 60 101 (.bin .mul 0 29) rfl rfl) (Graph.row wf s u 61 102 (.bin .mul 1 32) rfl rfl) (Graph.row wf s u 62 103 (.bin .add 101 102) rfl rfl) (Graph.row wf s u 63 104 (.bin .mul 2 35) rfl rfl) (Graph.row wf s u 64 105 (.bin .add 103 104) rfl rfl) (Graph.row wf s u 65 106 (.bin .mul 3 38) rfl rfl) (Graph.row wf s u 66 107 (.bin .add 105 106) rfl rfl) (Graph.row wf s u 67 108 (.bin .mul 0 30) rfl rfl) (Graph.row wf s u 68 109 (.bin .mul 1 33) rfl rfl) (Graph.row wf s u 69 110 (.bin .add 108 109) rfl rfl) (Graph.row wf s u 70 111 (.bin .mul 2 36) rfl rfl) (Graph.row wf s u 71 112 (.bin .add 110 111) rfl rfl) (Graph.row wf s u 72 113 (.bin .mul 3 39) rfl rfl) (Graph.row wf s u 73 114 (.bin .add 112 113) rfl rfl) (Graph.row wf s u 74 115 (.bin .max 100 73) rfl rfl) (Graph.row wf s u 75 116 (.una .neg 100) rfl rfl) (Graph.row wf s u 76 117 (.bin .max 116 73) rfl rfl) (Graph.row wf s u 77 118 (.bin .add 115 117) rfl rfl) (Graph.row wf s u 78 119 (.bin .max 107 73) rfl rfl) (Graph.row wf s u 79 120 (.una .neg 107) rfl rfl) (Graph.row wf s u 80 121 (.bin .max 120 73) rfl rfl) (Graph.row wf s u 81 122 (.bin .add 119 121) rfl rfl) (Graph.row wf s u 82 123 (.bin .add 118 122) rfl rfl) (Graph.row wf s u 83 124 (.bin .max 114 73) rfl rfl) (Graph.row wf s u 84 125 (.una .neg 114) rfl rfl) (Graph.row wf s u 85 126 (.bin .max 125 73) rfl rfl) (Graph.row wf s u 86 127 (.bin .add 124 126) rfl rfl) (Graph.row wf s u 87 128 (.bin .add 123 127) rfl rfl) (Graph.row wf s u 88 129 (.bin .add 8 128) rfl rfl) (Graph.row wf s u 89 130 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 90 131 (.ite .gt 116 73 130 73) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 90 131 (.ite .gt 116 73 130 73) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 91 132 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 92 133 (.bin .mul 131 132) rfl rfl) (Graph.row wf s u 93 134 (.bin .sub 130 133) rfl rfl) (Graph.row wf s u 94 135 (.bin .mul 40 134) rfl rfl) (fun h => ite_yes (Graph.row wf s u 95 136 (.ite .gt 120 73 130 73) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 95 136 (.ite .gt 120 73 130 73) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 96 137 (.bin .mul 132 136) rfl rfl) (Graph.row wf s u 97 138 (.bin .sub 130 137) rfl rfl) (Graph.row wf s u 98 139 (.bin .mul 40 138) rfl rfl) (fun h => ite_yes (Graph.row wf s u 99 140 (.ite .gt 125 73 130 73) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 99 140 (.ite .gt 125 73 130 73) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 100 141 (.bin .mul 132 140) rfl rfl) (Graph.row wf s u 101 142 (.bin .sub 130 141) rfl rfl) (Graph.row wf s u 102 143 (.bin .mul 40 142) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core34 (s8 x73 x100 x107 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 : ℝ)
    (ex73 : x73 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex115 : x115 = (max x100 x73))
    (ex117 : x117 = (max x116 x73))
    (ex118 : x118 = (x115 + x117))
    (ex119 : x119 = (max x107 x73))
    (ex121 : x121 = (max x120 x73))
    (ex122 : x122 = (x119 + x121))
    (ex123 : x123 = (x118 + x122))
    (ex124 : x124 = (max x114 x73))
    (ex126 : x126 = (max x125 x73))
    (ex127 : x127 = (x124 + x126))
    (ex128 : x128 = (x123 + x127))
    (ex129 : x129 = (s8 + x128))
    : s8 ≤ x129 := by
  have h38 : (0:ℝ) ≤ x115 := by linear_combination ((le_max_right _ _).trans_eq ex115.symm) - ex73
  have h41 : (0:ℝ) ≤ x117 := by linear_combination ((le_max_right _ _).trans_eq ex117.symm) - ex73
  have h46 : (0:ℝ) ≤ x119 := by linear_combination ((le_max_right _ _).trans_eq ex119.symm) - ex73
  have h49 : (0:ℝ) ≤ x121 := by linear_combination ((le_max_right _ _).trans_eq ex121.symm) - ex73
  have h50 : x123 = x115 + x117 + x119 + x121 := by linear_combination ex123 + ex118 + ex122
  have h55 : (0:ℝ) ≤ x124 := by linear_combination ((le_max_right _ _).trans_eq ex124.symm) - ex73
  have h58 : (0:ℝ) ≤ x126 := by linear_combination ((le_max_right _ _).trans_eq ex126.symm) - ex73
  have h59 : x128 = x115 + x117 + x119 + x121 + x124 + x126 := by linear_combination ex128 + h50 + ex127
  have h60 : x129 = s8 + x115 + x117 + x119 + x121 + x124 + x126 := by linear_combination ex129 + h59
  have h63 : (0:ℝ) ≤ x115 + x117 + x119 + x121 + x124 + x126 := by linear_combination h38 + h41 + h46 + h49 + h55 + h58
  have h64 : s8 ≤ x129 := by linear_combination h63 - h60
  exact h64

/-- impulse mass never decreases -/
def Fact34 (s u n : Nat → ℝ) : Prop := (s 8) ≤ (n 8)

theorem fact34 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact34 s u (g.stepR u s) := by
  unfold Fact34
  rw [← (Graph.state wf s u 8 rfl)]
  exact core34 (g.valR s u 8) (g.valR s u 73) (g.valR s u 100) (g.valR s u 107) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (Graph.row wf s u 32 73 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 74 115 (.bin .max 100 73) rfl rfl) (Graph.row wf s u 76 117 (.bin .max 116 73) rfl rfl) (Graph.row wf s u 77 118 (.bin .add 115 117) rfl rfl) (Graph.row wf s u 78 119 (.bin .max 107 73) rfl rfl) (Graph.row wf s u 80 121 (.bin .max 120 73) rfl rfl) (Graph.row wf s u 81 122 (.bin .add 119 121) rfl rfl) (Graph.row wf s u 82 123 (.bin .add 118 122) rfl rfl) (Graph.row wf s u 83 124 (.bin .max 114 73) rfl rfl) (Graph.row wf s u 85 126 (.bin .max 125 73) rfl rfl) (Graph.row wf s u 86 127 (.bin .add 124 126) rfl rfl) (Graph.row wf s u 87 128 (.bin .add 123 127) rfl rfl) (Graph.row wf s u 88 129 (.bin .add 8 128) rfl rfl)

theorem core35 (s0 s4 x73 x74 x75 x76 x77 x78 : ℝ)
    (ex73 : x73 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex74 : x74 = (max s0 x73))
    (ex76 : x76 = (max x75 x73))
    (ex77 : x77 = (x74 + x76))
    (ex78 : x78 = (s4 + x77))
    : s4 ≤ x78 := by
  have h5 : (0:ℝ) ≤ x74 := by linear_combination ((le_max_right _ _).trans_eq ex74.symm) - ex73
  have h7 : (0:ℝ) ≤ x76 := by linear_combination ((le_max_right _ _).trans_eq ex76.symm) - ex73
  have h8 : x78 = s4 + x74 + x76 := by linear_combination ex78 + ex77
  have h11 : (0:ℝ) ≤ x74 + x76 := by linear_combination h5 + h7
  have h12 : s4 ≤ x78 := by linear_combination h11 - h8
  exact h12

/-- total 0 never decreases -/
def Fact35 (s u n : Nat → ℝ) : Prop := (s 4) ≤ (n 4)

theorem fact35 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact35 s u (g.stepR u s) := by
  unfold Fact35
  rw [← (Graph.state wf s u 4 rfl)]
  exact core35 (g.valR s u 0) (g.valR s u 4) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (Graph.row wf s u 32 73 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 33 74 (.bin .max 0 73) rfl rfl) (Graph.row wf s u 35 76 (.bin .max 75 73) rfl rfl) (Graph.row wf s u 36 77 (.bin .add 74 76) rfl rfl) (Graph.row wf s u 37 78 (.bin .add 4 77) rfl rfl)

theorem core36 (s0 s4 x73 x74 x75 x76 x77 x78 y0 y1 y2 : ℝ)
    (ex73 : x73 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex74 : x74 = (max s0 x73))
    (ex75 : x75 = (-s0))
    (ex76 : x76 = (max x75 x73))
    (ex77 : x77 = (x74 + x76))
    (ex78 : x78 = (s4 + x77))
    (ey0 : y0 = (x78 - s4))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = (s0 * s0))
    : y1 = y2 := by
  rcases lt_or_ge x75 x73 with c0 | c0
  · rcases lt_or_ge s0 x73 with c1 | c1
    · have h0 : (0:ℝ) < -s0 := by linear_combination c1 + ex73
      have h5 : (0:ℝ) < s0 := by linear_combination c0 - ex75 + ex73
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h0 + 1/2*h5)).elim
    · have h6 : x76 = 0 := by linear_combination (max_no ex76 c0.le) + ex73
      have h7 : x77 = s0 := by linear_combination ex77 + (max_yes ex74 c1) + h6
      have h8 : x78 = s0 + s4 := by linear_combination ex78 + h7
      have h9 : y0 = s0 := by linear_combination ey0 + h8
      have h10 : y1 = s0^(2:ℕ) := by linear_combination ey1 + (y0)*h9 + (s0)*h9
      have h11 : y1 = y2 := by linear_combination h10 - ey2
      exact h11
  · rcases lt_or_ge s0 x73 with c1 | c1
    · have h6 : x74 = 0 := by linear_combination (max_no ex74 c1.le) + ex73
      have h7 : x76 = -s0 := by linear_combination (max_yes ex76 c0) + ex75
      have h8 : x77 = -s0 := by linear_combination ex77 + h6 + h7
      have h9 : x78 = -s0 + s4 := by linear_combination ex78 + h8
      have h10 : y0 = -s0 := by linear_combination ey0 + h9
      have h11 : y1 = s0^(2:ℕ) := by linear_combination ey1 + (y0)*h10 + (-s0)*h10
      have h12 : y1 = y2 := by linear_combination h11 - ey2
      exact h12
    · have h0 : (0:ℝ) ≤ s0 := by linear_combination c1 - ex73
      have h6 : x75 ≤ x73 := by linear_combination h0 + ex75 - ex73
      have h7 : x76 = 0 := by linear_combination (max_no ex76 h6) + ex73
      have h8 : x77 = s0 := by linear_combination ex77 + (max_yes ex74 c1) + h7
      have h9 : x78 = s0 + s4 := by linear_combination ex78 + h8
      have h10 : y0 = s0 := by linear_combination ey0 + h9
      have h11 : y1 = s0^(2:ℕ) := by linear_combination ey1 + (y0)*h10 + (s0)*h10
      have h12 : y1 = y2 := by linear_combination h11 - ey2
      exact h12

/-- squared magnitude increment 0 -/
def Fact36 (s u n : Nat → ℝ) : Prop := (((n 4) - (s 4)) * ((n 4) - (s 4))) = ((s 0) * (s 0))

theorem fact36 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact36 s u (g.stepR u s) := by
  unfold Fact36
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 0 rfl)]
  exact core36 (g.valR s u 0) (g.valR s u 4) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) _ _ _ (Graph.row wf s u 32 73 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 33 74 (.bin .max 0 73) rfl rfl) (Graph.row wf s u 34 75 (.una .neg 0) rfl rfl) (Graph.row wf s u 35 76 (.bin .max 75 73) rfl rfl) (Graph.row wf s u 36 77 (.bin .add 74 76) rfl rfl) (Graph.row wf s u 37 78 (.bin .add 4 77) rfl rfl) rfl rfl rfl

theorem core37 (s1 s5 x73 x79 x80 x81 x82 x83 : ℝ)
    (ex73 : x73 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex79 : x79 = (max s1 x73))
    (ex81 : x81 = (max x80 x73))
    (ex82 : x82 = (x79 + x81))
    (ex83 : x83 = (s5 + x82))
    : s5 ≤ x83 := by
  have h5 : (0:ℝ) ≤ x79 := by linear_combination ((le_max_right _ _).trans_eq ex79.symm) - ex73
  have h7 : (0:ℝ) ≤ x81 := by linear_combination ((le_max_right _ _).trans_eq ex81.symm) - ex73
  have h8 : x83 = s5 + x79 + x81 := by linear_combination ex83 + ex82
  have h11 : (0:ℝ) ≤ x79 + x81 := by linear_combination h5 + h7
  have h12 : s5 ≤ x83 := by linear_combination h11 - h8
  exact h12

/-- total 1 never decreases -/
def Fact37 (s u n : Nat → ℝ) : Prop := (s 5) ≤ (n 5)

theorem fact37 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact37 s u (g.stepR u s) := by
  unfold Fact37
  rw [← (Graph.state wf s u 5 rfl)]
  exact core37 (g.valR s u 1) (g.valR s u 5) (g.valR s u 73) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (Graph.row wf s u 32 73 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 38 79 (.bin .max 1 73) rfl rfl) (Graph.row wf s u 40 81 (.bin .max 80 73) rfl rfl) (Graph.row wf s u 41 82 (.bin .add 79 81) rfl rfl) (Graph.row wf s u 42 83 (.bin .add 5 82) rfl rfl)

theorem core38 (s1 s5 x73 x79 x80 x81 x82 x83 y0 y1 y2 : ℝ)
    (ex73 : x73 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex79 : x79 = (max s1 x73))
    (ex80 : x80 = (-s1))
    (ex81 : x81 = (max x80 x73))
    (ex82 : x82 = (x79 + x81))
    (ex83 : x83 = (s5 + x82))
    (ey0 : y0 = (x83 - s5))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = (s1 * s1))
    : y1 = y2 := by
  rcases lt_or_ge x80 x73 with c0 | c0
  · rcases lt_or_ge s1 x73 with c1 | c1
    · have h0 : (0:ℝ) < -s1 := by linear_combination c1 + ex73
      have h5 : (0:ℝ) < s1 := by linear_combination c0 - ex80 + ex73
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h0 + 1/2*h5)).elim
    · have h6 : x81 = 0 := by linear_combination (max_no ex81 c0.le) + ex73
      have h7 : x82 = s1 := by linear_combination ex82 + (max_yes ex79 c1) + h6
      have h8 : x83 = s1 + s5 := by linear_combination ex83 + h7
      have h9 : y0 = s1 := by linear_combination ey0 + h8
      have h10 : y1 = s1^(2:ℕ) := by linear_combination ey1 + (y0)*h9 + (s1)*h9
      have h11 : y1 = y2 := by linear_combination h10 - ey2
      exact h11
  · rcases lt_or_ge s1 x73 with c1 | c1
    · have h6 : x79 = 0 := by linear_combination (max_no ex79 c1.le) + ex73
      have h7 : x81 = -s1 := by linear_combination (max_yes ex81 c0) + ex80
      have h8 : x82 = -s1 := by linear_combination ex82 + h6 + h7
      have h9 : x83 = -s1 + s5 := by linear_combination ex83 + h8
      have h10 : y0 = -s1 := by linear_combination ey0 + h9
      have h11 : y1 = s1^(2:ℕ) := by linear_combination ey1 + (y0)*h10 + (-s1)*h10
      have h12 : y1 = y2 := by linear_combination h11 - ey2
      exact h12
    · have h0 : (0:ℝ) ≤ s1 := by linear_combination c1 - ex73
      have h6 : x80 ≤ x73 := by linear_combination h0 + ex80 - ex73
      have h7 : x81 = 0 := by linear_combination (max_no ex81 h6) + ex73
      have h8 : x82 = s1 := by linear_combination ex82 + (max_yes ex79 c1) + h7
      have h9 : x83 = s1 + s5 := by linear_combination ex83 + h8
      have h10 : y0 = s1 := by linear_combination ey0 + h9
      have h11 : y1 = s1^(2:ℕ) := by linear_combination ey1 + (y0)*h10 + (s1)*h10
      have h12 : y1 = y2 := by linear_combination h11 - ey2
      exact h12

/-- squared magnitude increment 1 -/
def Fact38 (s u n : Nat → ℝ) : Prop := (((n 5) - (s 5)) * ((n 5) - (s 5))) = ((s 1) * (s 1))

theorem fact38 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact38 s u (g.stepR u s) := by
  unfold Fact38
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core38 (g.valR s u 1) (g.valR s u 5) (g.valR s u 73) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) _ _ _ (Graph.row wf s u 32 73 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 38 79 (.bin .max 1 73) rfl rfl) (Graph.row wf s u 39 80 (.una .neg 1) rfl rfl) (Graph.row wf s u 40 81 (.bin .max 80 73) rfl rfl) (Graph.row wf s u 41 82 (.bin .add 79 81) rfl rfl) (Graph.row wf s u 42 83 (.bin .add 5 82) rfl rfl) rfl rfl rfl

theorem core39 (s2 s6 x73 x84 x85 x86 x87 x88 : ℝ)
    (ex73 : x73 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex84 : x84 = (max s2 x73))
    (ex86 : x86 = (max x85 x73))
    (ex87 : x87 = (x84 + x86))
    (ex88 : x88 = (s6 + x87))
    : s6 ≤ x88 := by
  have h5 : (0:ℝ) ≤ x84 := by linear_combination ((le_max_right _ _).trans_eq ex84.symm) - ex73
  have h7 : (0:ℝ) ≤ x86 := by linear_combination ((le_max_right _ _).trans_eq ex86.symm) - ex73
  have h8 : x88 = s6 + x84 + x86 := by linear_combination ex88 + ex87
  have h11 : (0:ℝ) ≤ x84 + x86 := by linear_combination h5 + h7
  have h12 : s6 ≤ x88 := by linear_combination h11 - h8
  exact h12

/-- total 2 never decreases -/
def Fact39 (s u n : Nat → ℝ) : Prop := (s 6) ≤ (n 6)

theorem fact39 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact39 s u (g.stepR u s) := by
  unfold Fact39
  rw [← (Graph.state wf s u 6 rfl)]
  exact core39 (g.valR s u 2) (g.valR s u 6) (g.valR s u 73) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (Graph.row wf s u 32 73 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 43 84 (.bin .max 2 73) rfl rfl) (Graph.row wf s u 45 86 (.bin .max 85 73) rfl rfl) (Graph.row wf s u 46 87 (.bin .add 84 86) rfl rfl) (Graph.row wf s u 47 88 (.bin .add 6 87) rfl rfl)

theorem core40 (s2 s6 x73 x84 x85 x86 x87 x88 y0 y1 y2 : ℝ)
    (ex73 : x73 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex84 : x84 = (max s2 x73))
    (ex85 : x85 = (-s2))
    (ex86 : x86 = (max x85 x73))
    (ex87 : x87 = (x84 + x86))
    (ex88 : x88 = (s6 + x87))
    (ey0 : y0 = (x88 - s6))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = (s2 * s2))
    : y1 = y2 := by
  rcases lt_or_ge x85 x73 with c0 | c0
  · rcases lt_or_ge s2 x73 with c1 | c1
    · have h0 : (0:ℝ) < -s2 := by linear_combination c1 + ex73
      have h5 : (0:ℝ) < s2 := by linear_combination c0 - ex85 + ex73
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h0 + 1/2*h5)).elim
    · have h6 : x86 = 0 := by linear_combination (max_no ex86 c0.le) + ex73
      have h7 : x87 = s2 := by linear_combination ex87 + (max_yes ex84 c1) + h6
      have h8 : x88 = s2 + s6 := by linear_combination ex88 + h7
      have h9 : y0 = s2 := by linear_combination ey0 + h8
      have h10 : y1 = s2^(2:ℕ) := by linear_combination ey1 + (y0)*h9 + (s2)*h9
      have h11 : y1 = y2 := by linear_combination h10 - ey2
      exact h11
  · rcases lt_or_ge s2 x73 with c1 | c1
    · have h6 : x84 = 0 := by linear_combination (max_no ex84 c1.le) + ex73
      have h7 : x86 = -s2 := by linear_combination (max_yes ex86 c0) + ex85
      have h8 : x87 = -s2 := by linear_combination ex87 + h6 + h7
      have h9 : x88 = -s2 + s6 := by linear_combination ex88 + h8
      have h10 : y0 = -s2 := by linear_combination ey0 + h9
      have h11 : y1 = s2^(2:ℕ) := by linear_combination ey1 + (y0)*h10 + (-s2)*h10
      have h12 : y1 = y2 := by linear_combination h11 - ey2
      exact h12
    · have h0 : (0:ℝ) ≤ s2 := by linear_combination c1 - ex73
      have h6 : x85 ≤ x73 := by linear_combination h0 + ex85 - ex73
      have h7 : x86 = 0 := by linear_combination (max_no ex86 h6) + ex73
      have h8 : x87 = s2 := by linear_combination ex87 + (max_yes ex84 c1) + h7
      have h9 : x88 = s2 + s6 := by linear_combination ex88 + h8
      have h10 : y0 = s2 := by linear_combination ey0 + h9
      have h11 : y1 = s2^(2:ℕ) := by linear_combination ey1 + (y0)*h10 + (s2)*h10
      have h12 : y1 = y2 := by linear_combination h11 - ey2
      exact h12

/-- squared magnitude increment 2 -/
def Fact40 (s u n : Nat → ℝ) : Prop := (((n 6) - (s 6)) * ((n 6) - (s 6))) = ((s 2) * (s 2))

theorem fact40 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact40 s u (g.stepR u s) := by
  unfold Fact40
  rw [← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core40 (g.valR s u 2) (g.valR s u 6) (g.valR s u 73) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) _ _ _ (Graph.row wf s u 32 73 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 43 84 (.bin .max 2 73) rfl rfl) (Graph.row wf s u 44 85 (.una .neg 2) rfl rfl) (Graph.row wf s u 45 86 (.bin .max 85 73) rfl rfl) (Graph.row wf s u 46 87 (.bin .add 84 86) rfl rfl) (Graph.row wf s u 47 88 (.bin .add 6 87) rfl rfl) rfl rfl rfl

theorem core41 (s3 s7 x73 x89 x90 x91 x92 x93 : ℝ)
    (ex73 : x73 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex89 : x89 = (max s3 x73))
    (ex91 : x91 = (max x90 x73))
    (ex92 : x92 = (x89 + x91))
    (ex93 : x93 = (s7 + x92))
    : s7 ≤ x93 := by
  have h5 : (0:ℝ) ≤ x89 := by linear_combination ((le_max_right _ _).trans_eq ex89.symm) - ex73
  have h7 : (0:ℝ) ≤ x91 := by linear_combination ((le_max_right _ _).trans_eq ex91.symm) - ex73
  have h8 : x93 = s7 + x89 + x91 := by linear_combination ex93 + ex92
  have h11 : (0:ℝ) ≤ x89 + x91 := by linear_combination h5 + h7
  have h12 : s7 ≤ x93 := by linear_combination h11 - h8
  exact h12

/-- total 3 never decreases -/
def Fact41 (s u n : Nat → ℝ) : Prop := (s 7) ≤ (n 7)

theorem fact41 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact41 s u (g.stepR u s) := by
  unfold Fact41
  rw [← (Graph.state wf s u 7 rfl)]
  exact core41 (g.valR s u 3) (g.valR s u 7) (g.valR s u 73) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (Graph.row wf s u 32 73 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 48 89 (.bin .max 3 73) rfl rfl) (Graph.row wf s u 50 91 (.bin .max 90 73) rfl rfl) (Graph.row wf s u 51 92 (.bin .add 89 91) rfl rfl) (Graph.row wf s u 52 93 (.bin .add 7 92) rfl rfl)

theorem core42 (s3 s7 x73 x89 x90 x91 x92 x93 y0 y1 y2 : ℝ)
    (ex73 : x73 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex89 : x89 = (max s3 x73))
    (ex90 : x90 = (-s3))
    (ex91 : x91 = (max x90 x73))
    (ex92 : x92 = (x89 + x91))
    (ex93 : x93 = (s7 + x92))
    (ey0 : y0 = (x93 - s7))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = (s3 * s3))
    : y1 = y2 := by
  rcases lt_or_ge x90 x73 with c0 | c0
  · rcases lt_or_ge s3 x73 with c1 | c1
    · have h0 : (0:ℝ) < -s3 := by linear_combination c1 + ex73
      have h5 : (0:ℝ) < s3 := by linear_combination c0 - ex90 + ex73
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h0 + 1/2*h5)).elim
    · have h6 : x91 = 0 := by linear_combination (max_no ex91 c0.le) + ex73
      have h7 : x92 = s3 := by linear_combination ex92 + (max_yes ex89 c1) + h6
      have h8 : x93 = s3 + s7 := by linear_combination ex93 + h7
      have h9 : y0 = s3 := by linear_combination ey0 + h8
      have h10 : y1 = s3^(2:ℕ) := by linear_combination ey1 + (y0)*h9 + (s3)*h9
      have h11 : y1 = y2 := by linear_combination h10 - ey2
      exact h11
  · rcases lt_or_ge s3 x73 with c1 | c1
    · have h6 : x89 = 0 := by linear_combination (max_no ex89 c1.le) + ex73
      have h7 : x91 = -s3 := by linear_combination (max_yes ex91 c0) + ex90
      have h8 : x92 = -s3 := by linear_combination ex92 + h6 + h7
      have h9 : x93 = -s3 + s7 := by linear_combination ex93 + h8
      have h10 : y0 = -s3 := by linear_combination ey0 + h9
      have h11 : y1 = s3^(2:ℕ) := by linear_combination ey1 + (y0)*h10 + (-s3)*h10
      have h12 : y1 = y2 := by linear_combination h11 - ey2
      exact h12
    · have h0 : (0:ℝ) ≤ s3 := by linear_combination c1 - ex73
      have h6 : x90 ≤ x73 := by linear_combination h0 + ex90 - ex73
      have h7 : x91 = 0 := by linear_combination (max_no ex91 h6) + ex73
      have h8 : x92 = s3 := by linear_combination ex92 + (max_yes ex89 c1) + h7
      have h9 : x93 = s3 + s7 := by linear_combination ex93 + h8
      have h10 : y0 = s3 := by linear_combination ey0 + h9
      have h11 : y1 = s3^(2:ℕ) := by linear_combination ey1 + (y0)*h10 + (s3)*h10
      have h12 : y1 = y2 := by linear_combination h11 - ey2
      exact h12

/-- squared magnitude increment 3 -/
def Fact42 (s u n : Nat → ℝ) : Prop := (((n 7) - (s 7)) * ((n 7) - (s 7))) = ((s 3) * (s 3))

theorem fact42 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact42 s u (g.stepR u s) := by
  unfold Fact42
  rw [← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 3 rfl)]
  exact core42 (g.valR s u 3) (g.valR s u 7) (g.valR s u 73) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) _ _ _ (Graph.row wf s u 32 73 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 48 89 (.bin .max 3 73) rfl rfl) (Graph.row wf s u 49 90 (.una .neg 3) rfl rfl) (Graph.row wf s u 50 91 (.bin .max 90 73) rfl rfl) (Graph.row wf s u 51 92 (.bin .add 89 91) rfl rfl) (Graph.row wf s u 52 93 (.bin .add 7 92) rfl rfl) rfl rfl rfl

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
    Fact24 s u (g.stepR u s) ∧
    Fact25 s u (g.stepR u s) ∧
    Fact26 s u (g.stepR u s) ∧
    Fact27 s u (g.stepR u s) ∧
    Fact28 s u (g.stepR u s) ∧
    Fact29 s u (g.stepR u s) ∧
    Fact30 s u (g.stepR u s) ∧
    Fact31 s u (g.stepR u s) ∧
    Fact32 s u (g.stepR u s) ∧
    Fact33 s u (g.stepR u s) ∧
    Fact34 s u (g.stepR u s) ∧
    Fact35 s u (g.stepR u s) ∧
    Fact36 s u (g.stepR u s) ∧
    Fact37 s u (g.stepR u s) ∧
    Fact38 s u (g.stepR u s) ∧
    Fact39 s u (g.stepR u s) ∧
    Fact40 s u (g.stepR u s) ∧
    Fact41 s u (g.stepR u s) ∧
    Fact42 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h, fact14 h, fact15 h, fact16 h, fact17 h, fact18 h, fact19 h, fact20 h, fact21 h, fact22 h, fact23 h, fact24 h, fact25 h, fact26 h, fact27 h, fact28 h, fact29 h, fact30 h, fact31 h, fact32 h, fact33 h, fact34 h, fact35 h, fact36 h, fact37 h, fact38 h, fact39 h, fact40 h, fact41 h, fact42 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 41 112])
def gStep : StepCert := ⟨100, gPlan, [(0, 655361, 67), (1, 655361, 67), (2, 565249, 67), (3, 950273, 68), (4, 655361, 66), (5, 655361, 66), (6, 655361, 66), (7, 655361, 66), (8, 669697, 60), (9, 524289, 68), (10, 524289, 68), (11, 524289, 68)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0), (44, 0, 0), (45, 0, 0), (46, 0, 0), (47, 0, 0), (48, 0, 0), (49, 0, 0), (50, 0, 0), (51, 0, 0), (52, 0, 0), (53, 0, 0), (54, 0, 0), (55, 0, 0), (56, 0, 0), (57, 0, 0), (58, 0, 0), (59, 0, 0), (60, 0, 0), (61, 0, 0), (62, 0, 0), (63, 0, 0), (64, 0, 0), (65, 0, 0), (66, 0, 0), (67, 0, 0), (68, 0, 0), (69, 0, 0), (70, 0, 0), (71, 0, 0), (72, 0, 0), (73, 0, 0), (74, 0, 0), (75, 0, 0)], [(90, 851969, 66), (95, 851969, 66), (99, 851969, 66)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(655361, 67), (655361, 67), (565249, 67), (950273, 68), (655361, 66), (655361, 66), (655361, 66), (655361, 66), (669697, 60), (524289, 68), (524289, 68), (524289, 68)], [(90, 851969, 66), (95, 851969, 66), (99, 851969, 66)], 1, [(655361, 67), (655361, 67), (565249, 67), (950273, 68), (655361, 66), (655361, 66), (655361, 66), (655361, 66), (669697, 60), (524289, 68), (524289, 68), (524289, 68)], [(90, 851969, 66), (95, 851969, 66), (99, 851969, 66)]⟩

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
def stepSource : Source := ⟨12, 29, 0, [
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
    .inp 15,
    .inp 16,
    .inp 17,
    .inp 18,
    .inp 19,
    .inp 20,
    .inp 21,
    .inp 22,
    .inp 23,
    .inp 24,
    .inp 25,
    .inp 26,
    .inp 27,
    .inp 28,
    .bin .mul 0 25,
    .bin .mul 1 28,
    .bin .add 38 39,
    .bin .mul 2 31,
    .bin .add 40 41,
    .bin .mul 3 34,
    .bin .add 42 43,
    .bin .mul 0 26,
    .bin .mul 1 29,
    .bin .add 45 46,
    .bin .mul 2 32,
    .bin .add 47 48,
    .bin .mul 3 35,
    .bin .add 49 50,
    .bin .mul 0 27,
    .bin .mul 1 30,
    .bin .add 52 53,
    .bin .mul 2 33,
    .bin .add 54 55,
    .bin .mul 3 36,
    .bin .add 56 57,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 0 59,
    .una .neg 0,
    .bin .max 61 59,
    .bin .add 60 62,
    .bin .add 4 63,
    .bin .max 1 59,
    .una .neg 1,
    .bin .max 66 59,
    .bin .add 65 67,
    .bin .add 5 68,
    .bin .max 2 59,
    .una .neg 2,
    .bin .max 71 59,
    .bin .add 70 72,
    .bin .add 6 73,
    .bin .max 3 59,
    .una .neg 3,
    .bin .max 76 59,
    .bin .add 75 77,
    .bin .add 7 78,
    .bin .max 44 59,
    .una .neg 44,
    .bin .max 81 59,
    .bin .add 80 82,
    .bin .max 51 59,
    .una .neg 51,
    .bin .max 85 59,
    .bin .add 84 86,
    .bin .add 83 87,
    .bin .max 58 59,
    .una .neg 58,
    .bin .max 90 59,
    .bin .add 89 91,
    .bin .add 88 92,
    .bin .add 8 93,
    .bin .mul 0 9,
    .bin .mul 1 13,
    .bin .add 95 96,
    .bin .mul 2 17,
    .bin .add 97 98,
    .bin .mul 3 21,
    .bin .add 99 100,
    .bin .mul 0 10,
    .bin .mul 1 14,
    .bin .add 102 103,
    .bin .mul 2 18,
    .bin .add 104 105,
    .bin .mul 3 22,
    .bin .add 106 107,
    .bin .mul 0 11,
    .bin .mul 1 15,
    .bin .add 109 110,
    .bin .mul 2 19,
    .bin .add 111 112,
    .bin .mul 3 23,
    .bin .add 113 114,
    .bin .mul 0 12,
    .bin .mul 1 16,
    .bin .add 116 117,
    .bin .mul 2 20,
    .bin .add 118 119,
    .bin .mul 3 24,
    .bin .add 120 121,
    .bin .add 0 101,
    .bin .add 1 108,
    .bin .add 2 115,
    .bin .add 3 122,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 81 59 127 59,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 128 129,
    .bin .sub 127 130,
    .bin .mul 37 131,
    .ite .gt 85 59 127 59,
    .bin .mul 129 133,
    .bin .sub 127 134,
    .bin .mul 37 135,
    .ite .gt 90 59 127 59,
    .bin .mul 129 137,
    .bin .sub 127 138,
    .bin .mul 37 139,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x4040000000000000 (32) 1,
    .lit 0x4088000000000000 (768) 1,
    .lit 0xbff8000000000000 (-3) 2,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0xbfc0000000000000 (-1) 8,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0xc000000000000000 (-2) 1],
  [123, 124, 125, 126, 64, 69, 74, 79, 94, 132, 136, 140], [⟨.ge, 0, 141⟩, ⟨.le, 0, 142⟩, ⟨.ge, 1, 141⟩, ⟨.le, 1, 142⟩, ⟨.ge, 2, 141⟩, ⟨.le, 2, 142⟩, ⟨.ge, 3, 141⟩, ⟨.le, 3, 142⟩, ⟨.ge, 4, 59⟩, ⟨.le, 4, 143⟩, ⟨.ge, 5, 59⟩, ⟨.le, 5, 143⟩, ⟨.ge, 6, 59⟩, ⟨.le, 6, 143⟩, ⟨.ge, 7, 59⟩, ⟨.le, 7, 143⟩, ⟨.ge, 8, 59⟩, ⟨.le, 8, 144⟩, ⟨.ge, 9, 145⟩, ⟨.le, 9, 146⟩, ⟨.ge, 10, 147⟩, ⟨.le, 10, 148⟩, ⟨.ge, 11, 147⟩, ⟨.le, 11, 148⟩, ⟨.ge, 12, 147⟩, ⟨.le, 12, 148⟩, ⟨.ge, 13, 147⟩, ⟨.le, 13, 148⟩, ⟨.ge, 14, 145⟩, ⟨.le, 14, 146⟩, ⟨.ge, 15, 147⟩, ⟨.le, 15, 148⟩, ⟨.ge, 16, 147⟩, ⟨.le, 16, 148⟩, ⟨.ge, 17, 147⟩, ⟨.le, 17, 148⟩, ⟨.ge, 18, 147⟩, ⟨.le, 18, 148⟩, ⟨.ge, 19, 145⟩, ⟨.le, 19, 146⟩, ⟨.ge, 20, 147⟩, ⟨.le, 20, 148⟩, ⟨.ge, 21, 147⟩, ⟨.le, 21, 148⟩, ⟨.ge, 22, 147⟩, ⟨.le, 22, 148⟩, ⟨.ge, 23, 147⟩, ⟨.le, 23, 148⟩, ⟨.ge, 24, 145⟩, ⟨.le, 24, 146⟩, ⟨.ge, 25, 149⟩, ⟨.le, 25, 129⟩, ⟨.ge, 26, 149⟩, ⟨.le, 26, 129⟩, ⟨.ge, 27, 149⟩, ⟨.le, 27, 129⟩, ⟨.ge, 28, 149⟩, ⟨.le, 28, 129⟩, ⟨.ge, 29, 149⟩, ⟨.le, 29, 129⟩, ⟨.ge, 30, 149⟩, ⟨.le, 30, 129⟩, ⟨.ge, 31, 149⟩, ⟨.le, 31, 129⟩, ⟨.ge, 32, 149⟩, ⟨.le, 32, 129⟩, ⟨.ge, 33, 149⟩, ⟨.le, 33, 129⟩, ⟨.ge, 34, 149⟩, ⟨.le, 34, 129⟩, ⟨.ge, 35, 149⟩, ⟨.le, 35, 129⟩, ⟨.ge, 36, 149⟩, ⟨.le, 36, 129⟩, ⟨.ge, 37, 148⟩, ⟨.le, 37, 142⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 48, 56, 64, 72, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
