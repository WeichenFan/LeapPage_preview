import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨18, 28, [
    .bin .sub 36 33,
    .bin .mul 23 46,
    .bin .sub 39 33,
    .bin .mul 26 48,
    .bin .add 47 49,
    .bin .sub 42 33,
    .bin .mul 29 51,
    .bin .add 50 52,
    .bin .sub 37 34,
    .bin .sub 40 34,
    .bin .sub 43 34,
    .bin .mul 24 54,
    .bin .mul 27 55,
    .bin .add 57 58,
    .bin .mul 30 56,
    .bin .add 59 60,
    .bin .sub 38 35,
    .bin .sub 41 35,
    .bin .sub 44 35,
    .bin .mul 25 62,
    .bin .mul 28 63,
    .bin .add 65 66,
    .bin .mul 31 64,
    .bin .add 67 68,
    .bin .add 53 53,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 70 72,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 73 74,
    .bin .add 61 61,
    .bin .mul 72 76,
    .bin .sub 77 74,
    .bin .add 69 69,
    .bin .mul 72 79,
    .bin .sub 80 74,
    .bin .add 75 78,
    .bin .add 81 82,
    .lit 0x3fd5555555555555 (1) 3,
    .bin .mul 83 84,
    .bin .add 19 74,
    .una .rcp 86,
    .bin .mul 18 87,
    .bin .sub 85 45,
    .bin .mul 18 89,
    .bin .mul 19 71,
    .bin .sub 74 91,
    .una .rcp 92,
    .bin .mul 90 93,
    .bin .sub 75 85,
    .bin .mul 88 95,
    .bin .add 94 96,
    .bin .sub 78 85,
    .bin .mul 88 98,
    .bin .add 94 99,
    .bin .sub 81 85,
    .bin .mul 88 101,
    .bin .add 94 102,
    .bin .mul 24 46,
    .bin .mul 27 48,
    .bin .add 104 105,
    .bin .mul 30 51,
    .bin .add 106 107,
    .bin .mul 23 54,
    .bin .mul 26 55,
    .bin .add 109 110,
    .bin .mul 29 56,
    .bin .add 111 112,
    .bin .add 108 113,
    .bin .mul 72 114,
    .bin .mul 88 115,
    .bin .mul 25 54,
    .bin .mul 28 55,
    .bin .add 117 118,
    .bin .mul 31 56,
    .bin .add 119 120,
    .bin .mul 24 62,
    .bin .mul 27 63,
    .bin .add 122 123,
    .bin .mul 30 64,
    .bin .add 124 125,
    .bin .add 121 126,
    .bin .mul 72 127,
    .bin .mul 88 128,
    .bin .mul 25 46,
    .bin .mul 28 48,
    .bin .add 130 131,
    .bin .mul 31 51,
    .bin .add 132 133,
    .bin .mul 23 62,
    .bin .mul 26 63,
    .bin .add 135 136,
    .bin .mul 29 64,
    .bin .add 137 138,
    .bin .add 134 139,
    .bin .mul 72 140,
    .bin .mul 88 141,
    .una .neg 32,
    .bin .mul 20 97,
    .bin .mul 21 116,
    .bin .add 144 145,
    .bin .mul 22 142,
    .bin .add 146 147,
    .bin .mul 143 148,
    .bin .mul 20 116,
    .bin .mul 21 100,
    .bin .add 150 151,
    .bin .mul 22 129,
    .bin .add 152 153,
    .bin .mul 143 154,
    .bin .mul 20 142,
    .bin .mul 21 129,
    .bin .add 156 157,
    .bin .mul 22 103,
    .bin .add 158 159,
    .bin .mul 143 160,
    .bin .mul 23 97,
    .bin .mul 24 116,
    .bin .add 162 163,
    .bin .mul 25 142,
    .bin .add 164 165,
    .bin .mul 143 166,
    .bin .mul 23 116,
    .bin .mul 24 100,
    .bin .add 168 169,
    .bin .mul 25 129,
    .bin .add 170 171,
    .bin .mul 143 172,
    .bin .mul 23 142,
    .bin .mul 24 129,
    .bin .add 174 175,
    .bin .mul 25 103,
    .bin .add 176 177,
    .bin .mul 143 178,
    .bin .mul 26 97,
    .bin .mul 27 116,
    .bin .add 180 181,
    .bin .mul 28 142,
    .bin .add 182 183,
    .bin .mul 143 184,
    .bin .mul 26 116,
    .bin .mul 27 100,
    .bin .add 186 187,
    .bin .mul 28 129,
    .bin .add 188 189,
    .bin .mul 143 190,
    .bin .mul 26 142,
    .bin .mul 27 129,
    .bin .add 192 193,
    .bin .mul 28 103,
    .bin .add 194 195,
    .bin .mul 143 196,
    .bin .mul 29 97,
    .bin .mul 30 116,
    .bin .add 198 199,
    .bin .mul 31 142,
    .bin .add 200 201,
    .bin .mul 143 202,
    .bin .mul 29 116,
    .bin .mul 30 100,
    .bin .add 204 205,
    .bin .mul 31 129,
    .bin .add 206 207,
    .bin .mul 143 208,
    .bin .mul 29 142,
    .bin .mul 30 129,
    .bin .add 210 211,
    .bin .mul 31 103,
    .bin .add 212 213,
    .bin .mul 143 214,
    .lit 0x41d0000000000000 (1073741824) 1,
    .lit 0x4250000000000000 (274877906944) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fd8000000000000 (3) 8,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3fc5555555555555 (6004799503160661) 36028797018963968,
    .lit 0xbf90000000000000 (-1) 64,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3fef800000000000 (63) 64,
    .lit 0x3ff0400000000000 (65) 64,
    .lit 0xbfa0000000000000 (-1) 32,
    .lit 0x3fa0000000000000 (1) 32],
  [97, 100, 103, 116, 129, 142, 149, 155, 161, 167, 173, 179, 185, 191, 197, 203, 209, 215], [⟨.ge, 18, 216⟩, ⟨.le, 18, 217⟩, ⟨.ge, 19, 218⟩, ⟨.le, 19, 219⟩, ⟨.ge, 20, 220⟩, ⟨.le, 20, 220⟩, ⟨.ge, 21, 218⟩, ⟨.le, 21, 218⟩, ⟨.ge, 22, 218⟩, ⟨.le, 22, 218⟩, ⟨.ge, 23, 74⟩, ⟨.le, 23, 74⟩, ⟨.ge, 24, 220⟩, ⟨.le, 24, 220⟩, ⟨.ge, 25, 218⟩, ⟨.le, 25, 218⟩, ⟨.ge, 26, 218⟩, ⟨.le, 26, 218⟩, ⟨.ge, 27, 74⟩, ⟨.le, 27, 74⟩, ⟨.ge, 28, 220⟩, ⟨.le, 28, 220⟩, ⟨.ge, 29, 218⟩, ⟨.le, 29, 218⟩, ⟨.ge, 30, 218⟩, ⟨.le, 30, 218⟩, ⟨.ge, 31, 74⟩, ⟨.le, 31, 74⟩, ⟨.ge, 32, 221⟩, ⟨.le, 32, 221⟩, ⟨.ge, 33, 222⟩, ⟨.le, 33, 223⟩, ⟨.ge, 34, 222⟩, ⟨.le, 34, 223⟩, ⟨.ge, 35, 222⟩, ⟨.le, 35, 223⟩, ⟨.ge, 36, 224⟩, ⟨.le, 36, 225⟩, ⟨.ge, 37, 222⟩, ⟨.le, 37, 223⟩, ⟨.ge, 38, 222⟩, ⟨.le, 38, 223⟩, ⟨.ge, 39, 224⟩, ⟨.le, 39, 225⟩, ⟨.ge, 40, 224⟩, ⟨.le, 40, 225⟩, ⟨.ge, 41, 222⟩, ⟨.le, 41, 223⟩, ⟨.ge, 42, 224⟩, ⟨.le, 42, 225⟩, ⟨.ge, 43, 224⟩, ⟨.le, 43, 225⟩, ⟨.ge, 44, 224⟩, ⟨.le, 44, 225⟩, ⟨.ge, 45, 226⟩, ⟨.le, 45, 227⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 251, 744, 88, [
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
    .madw 7 1 144 5,
    .ldF 733 7 0,
    .ldF 732 7 8,
    .ldF 731 7 16,
    .ldF 730 7 24,
    .ldF 729 7 32,
    .ldF 728 7 40,
    .ldF 727 7 48,
    .ldF 726 7 56,
    .ldF 734 7 64,
    .ldF 735 7 72,
    .ldF 736 7 80,
    .ldF 737 7 88,
    .ldF 738 7 96,
    .ldF 739 7 104,
    .ldF 740 7 112,
    .ldF 741 7 120,
    .ldF 742 7 128,
    .ldF 743 7 136,
    .cvta 27 2,
    .madw 29 1 224 27,
    .ldF 73 29 0,
    .ldF 74 29 8,
    .ldF 75 29 16,
    .ldF 76 29 24,
    .ldF 77 29 32,
    .ldF 78 29 40,
    .ldF 79 29 48,
    .ldF 80 29 56,
    .ldF 81 29 64,
    .ldF 82 29 72,
    .ldF 83 29 80,
    .ldF 84 29 88,
    .ldF 85 29 96,
    .ldF 86 29 104,
    .ldF 87 29 112,
    .ldF 88 29 120,
    .ldF 89 29 128,
    .ldF 90 29 136,
    .ldF 91 29 144,
    .ldF 92 29 152,
    .ldF 93 29 160,
    .ldF 94 29 168,
    .ldF 95 29 176,
    .ldF 96 29 184,
    .ldF 97 29 192,
    .ldF 98 29 200,
    .ldF 99 29 208,
    .ldF 100 29 216,
    .bin .sub 101 91 88,
    .bin .mul 104 78 101,
    .bin .sub 107 94 88,
    .bin .mul 110 81 107,
    .bin .add 113 104 110,
    .bin .sub 116 97 88,
    .bin .mul 119 84 116,
    .bin .add 122 113 119,
    .bin .sub 125 92 89,
    .bin .sub 128 95 89,
    .bin .sub 131 98 89,
    .bin .mul 134 79 125,
    .bin .mul 137 82 128,
    .bin .add 140 134 137,
    .bin .mul 143 85 131,
    .bin .add 146 140 143,
    .bin .sub 149 93 90,
    .bin .sub 152 96 90,
    .bin .sub 155 99 90,
    .bin .mul 158 80 149,
    .bin .mul 161 83 152,
    .bin .add 164 158 161,
    .bin .mul 167 86 155,
    .bin .add 170 164 167,
    .bin .add 173 122 122,
    .immF 373 4602678819172646912,
    .bin .mul 176 173 373,
    .immF 651 4607182418800017408,
    .bin .sub 179 176 651,
    .bin .add 182 146 146,
    .bin .mul 185 373 182,
    .bin .sub 188 185 651,
    .bin .add 191 170 170,
    .bin .mul 194 373 191,
    .bin .sub 197 194 651,
    .bin .add 200 179 188,
    .bin .add 203 197 200,
    .immF 208 4599676419421066581,
    .bin .mul 206 203 208,
    .bin .add 209 74 651,
    .una .rcp 212 209,
    .bin .mul 214 73 212,
    .bin .sub 217 206 100,
    .bin .mul 220 73 217,
    .immF 225 4611686018427387904,
    .bin .mul 223 74 225,
    .bin .sub 226 651 223,
    .una .rcp 229 226,
    .bin .mul 231 220 229,
    .bin .sub 234 179 206,
    .bin .mul 237 214 234,
    .bin .add 240 231 237,
    .bin .sub 243 188 206,
    .bin .mul 246 214 243,
    .bin .add 249 231 246,
    .bin .sub 252 197 206,
    .bin .mul 255 214 252,
    .bin .add 258 231 255,
    .bin .mul 261 79 101,
    .bin .mul 264 82 107,
    .bin .add 267 261 264,
    .bin .mul 270 85 116,
    .bin .add 273 267 270,
    .bin .mul 276 78 125,
    .bin .mul 279 81 128,
    .bin .add 282 276 279,
    .bin .mul 285 84 131,
    .bin .add 288 282 285,
    .bin .add 291 273 288,
    .bin .mul 294 373 291,
    .bin .mul 297 214 294,
    .bin .mul 300 80 125,
    .bin .mul 303 83 128,
    .bin .add 306 300 303,
    .bin .mul 309 86 131,
    .bin .add 312 306 309,
    .bin .mul 315 79 149,
    .bin .mul 318 82 152,
    .bin .add 321 315 318,
    .bin .mul 324 85 155,
    .bin .add 327 321 324,
    .bin .add 330 312 327,
    .bin .mul 333 373 330,
    .bin .mul 336 214 333,
    .bin .mul 339 80 101,
    .bin .mul 342 83 107,
    .bin .add 345 339 342,
    .bin .mul 348 86 116,
    .bin .add 351 345 348,
    .bin .mul 354 78 149,
    .bin .mul 357 81 152,
    .bin .add 360 354 357,
    .bin .mul 363 84 155,
    .bin .add 366 360 363,
    .bin .add 369 351 366,
    .bin .mul 372 373 369,
    .bin .mul 375 214 372,
    .una .neg 378 87,
    .bin .mul 380 75 240,
    .bin .mul 383 76 297,
    .bin .add 386 380 383,
    .bin .mul 389 77 375,
    .bin .add 392 386 389,
    .bin .mul 395 378 392,
    .bin .mul 398 75 297,
    .bin .mul 401 76 249,
    .bin .add 404 398 401,
    .bin .mul 407 77 336,
    .bin .add 410 404 407,
    .bin .mul 413 378 410,
    .bin .mul 416 75 375,
    .bin .mul 419 76 336,
    .bin .add 422 416 419,
    .bin .mul 425 77 258,
    .bin .add 428 422 425,
    .bin .mul 431 378 428,
    .bin .mul 434 78 240,
    .bin .mul 437 79 297,
    .bin .add 440 434 437,
    .bin .mul 443 80 375,
    .bin .add 446 440 443,
    .bin .mul 449 378 446,
    .bin .mul 452 78 297,
    .bin .mul 455 79 249,
    .bin .add 458 452 455,
    .bin .mul 461 80 336,
    .bin .add 464 458 461,
    .bin .mul 467 378 464,
    .bin .mul 470 78 375,
    .bin .mul 473 79 336,
    .bin .add 476 470 473,
    .bin .mul 479 80 258,
    .bin .add 482 476 479,
    .bin .mul 485 378 482,
    .bin .mul 488 81 240,
    .bin .mul 491 82 297,
    .bin .add 494 488 491,
    .bin .mul 497 83 375,
    .bin .add 500 494 497,
    .bin .mul 503 378 500,
    .bin .mul 506 81 297,
    .bin .mul 509 82 249,
    .bin .add 512 506 509,
    .bin .mul 515 83 336,
    .bin .add 518 512 515,
    .bin .mul 521 378 518,
    .bin .mul 524 81 375,
    .bin .mul 527 82 336,
    .bin .add 530 524 527,
    .bin .mul 533 83 258,
    .bin .add 536 530 533,
    .bin .mul 539 378 536,
    .bin .mul 542 84 240,
    .bin .mul 545 85 297,
    .bin .add 548 542 545,
    .bin .mul 551 86 375,
    .bin .add 554 548 551,
    .bin .mul 557 378 554,
    .bin .mul 560 84 297,
    .bin .mul 563 85 249,
    .bin .add 566 560 563,
    .bin .mul 569 86 336,
    .bin .add 572 566 569,
    .bin .mul 575 378 572,
    .bin .mul 578 84 375,
    .bin .mul 581 85 336,
    .bin .add 584 578 581,
    .bin .mul 587 86 258,
    .bin .add 590 584 587,
    .bin .mul 593 378 590,
    .immF 597 4742290407621132288,
    .bit .ge 15 73 597,
    .imm32 250 1,
    .and32 16 250 15,
    .immF 599 4778319204640096256,
    .bit .le 19 73 599,
    .and32 20 16 19,
    .immF 647 0,
    .bit .ge 23 74 647,
    .and32 24 20 23,
    .immF 603 4600427019358961664,
    .bit .le 27 74 603,
    .and32 28 24 27,
    .immF 639 13830554455654793216,
    .bit .ge 31 75 639,
    .and32 32 28 31,
    .bit .le 35 75 639,
    .and32 36 32 35,
    .bit .ge 39 76 647,
    .and32 40 36 39,
    .bit .le 43 76 647,
    .and32 44 40 43,
    .bit .ge 47 77 647,
    .and32 48 44 47,
    .bit .le 51 77 647,
    .and32 52 48 51,
    .bit .ge 55 78 651,
    .and32 56 52 55,
    .bit .le 59 78 651,
    .and32 60 56 59,
    .bit .ge 63 79 639,
    .and32 64 60 63,
    .bit .le 67 79 639,
    .and32 68 64 67,
    .bit .ge 71 80 647,
    .and32 72 68 71,
    .bit .le 75 80 647,
    .and32 76 72 75,
    .bit .ge 79 81 647,
    .and32 80 76 79,
    .bit .le 83 81 647,
    .and32 84 80 83,
    .bit .ge 87 82 651,
    .and32 88 84 87,
    .bit .le 91 82 651,
    .and32 92 88 91,
    .bit .ge 95 83 639,
    .and32 96 92 95,
    .bit .le 99 83 639,
    .and32 100 96 99,
    .bit .ge 103 84 647,
    .and32 104 100 103,
    .bit .le 107 84 647,
    .and32 108 104 107,
    .bit .ge 111 85 647,
    .and32 112 108 111,
    .bit .le 115 85 647,
    .and32 116 112 115,
    .bit .ge 119 86 651,
    .and32 120 116 119,
    .bit .le 123 86 651,
    .and32 124 120 123,
    .immF 655 4595172819793696085,
    .bit .ge 127 87 655,
    .and32 128 124 127,
    .bit .le 131 87 655,
    .and32 132 128 131,
    .immF 689 13803532857890570240,
    .bit .ge 135 88 689,
    .and32 136 132 135,
    .immF 691 4580160821035794432,
    .bit .le 139 88 691,
    .and32 140 136 139,
    .bit .ge 143 89 689,
    .and32 144 140 143,
    .bit .le 147 89 691,
    .and32 148 144 147,
    .bit .ge 151 90 689,
    .and32 152 148 151,
    .bit .le 155 90 691,
    .and32 156 152 155,
    .immF 701 4607041681311662080,
    .bit .ge 159 91 701,
    .and32 160 156 159,
    .immF 703 4607252787544195072,
    .bit .le 163 91 703,
    .and32 164 160 163,
    .bit .ge 167 92 689,
    .and32 168 164 167,
    .bit .le 171 92 691,
    .and32 172 168 171,
    .bit .ge 175 93 689,
    .and32 176 172 175,
    .bit .le 179 93 691,
    .and32 180 176 179,
    .bit .ge 183 94 701,
    .and32 184 180 183,
    .bit .le 187 94 703,
    .and32 188 184 187,
    .bit .ge 191 95 701,
    .and32 192 188 191,
    .bit .le 195 95 703,
    .and32 196 192 195,
    .bit .ge 199 96 689,
    .and32 200 196 199,
    .bit .le 203 96 691,
    .and32 204 200 203,
    .bit .ge 207 97 701,
    .and32 208 204 207,
    .bit .le 211 97 703,
    .and32 212 208 211,
    .bit .ge 215 98 701,
    .and32 216 212 215,
    .bit .le 219 98 703,
    .and32 220 216 219,
    .bit .ge 223 99 701,
    .and32 224 220 223,
    .bit .le 227 99 703,
    .and32 228 224 227,
    .immF 705 13808036457517940736,
    .bit .ge 231 100 705,
    .and32 232 228 231,
    .immF 707 4584664420663164928,
    .bit .le 235 100 707,
    .and32 236 232 235,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 250 1,
    .imm32 248 0], .next⟩,
  ⟨some 3, true, [
    .and32 250 250 236,
    .add32 248 248 1,
    .setpR .lt 3 248 8,
    .movF 726 413,
    .movF 727 395,
    .movF 728 375,
    .movF 729 336,
    .movF 730 297,
    .movF 731 258,
    .movF 732 249,
    .movF 733 240,
    .movF 734 431,
    .movF 735 449,
    .movF 736 467,
    .movF 737 485,
    .movF 738 503,
    .movF 739 521,
    .movF 740 539,
    .movF 741 557,
    .movF 742 575,
    .movF 743 593], .bra 3 3⟩,
  ⟨some 4, false, [
    .param64 87 5,
    .param64 86 4,
    .cvta 59 86,
    .madw 61 1 144 59,
    .cvta 63 87,
    .madw 65 1 4 63,
    .stF 61 0 733,
    .stF 61 8 732,
    .stF 61 16 731,
    .stF 61 24 730,
    .stF 61 32 729,
    .stF 61 40 728,
    .stF 61 48 727,
    .stF 61 56 726,
    .stF 61 64 734,
    .stF 61 72 735,
    .stF 61 80 736,
    .stF 61 88 737,
    .stF 61 96 738,
    .stF 61 104 739,
    .stF 61 112 740,
    .stF 61 120 741,
    .stF 61 128 742,
    .stF 61 136 743,
    .st32 65 0 250], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 0, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 0, 73, 0, 75, 76, 77, 78, 79, 80, 81, 82, 83, 0, 85, 86, 87, 88, 89, 90, 0, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 0, 28, 0, 29, 0, 0, 30, 0, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 0, 36, 0, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 42, 0, 43, 0, 44, 0, 45, 0, 46, 0, 47, 0, 48, 0, 49, 0, 50, 0, 51, 0, 52, 0, 53, 0, 0, 54, 0, 0, 55, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(413, (.val 155)), (395, (.val 149)), (375, (.val 142)), (336, (.val 129)), (297, (.val 116)), (258, (.val 103)), (249, (.val 100)), (240, (.val 97)), (431, (.val 161)), (449, (.val 167)), (467, (.val 173)), (485, (.val 179)), (503, (.val 185)), (521, (.val 191)), (539, (.val 197)), (557, (.val 203)), (575, (.val 209)), (593, (.val 215))], [(250, (.flg true 0)), (236, (.flg false 72057594037927935)), (248, (.ctr 0)), (8, .TT), (1, .env)], []⟩,
  ⟨[(733, (.val 0)), (732, (.val 1)), (731, (.val 2)), (730, (.val 3)), (729, (.val 4)), (728, (.val 5)), (727, (.val 6)), (726, (.val 7)), (734, (.val 8)), (735, (.val 9)), (736, (.val 10)), (737, (.val 11)), (738, (.val 12)), (739, (.val 13)), (740, (.val 14)), (741, (.val 15)), (742, (.val 16)), (743, (.val 17))], [(1, .env), (250, (.flg true 0))], []⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 x74 x97 x116 x142 x143 x144 x145 x146 x147 x148 x149 x162 x163 x164 x165 x166 x167 x180 x181 x182 x183 x184 x185 x198 x199 x200 x201 x202 x203 x218 x220 y0 y1 y2 y3 : ℝ)
    (ex74 : x74 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex144 : x144 = (u2 * x97))
    (ex145 : x145 = (u3 * x116))
    (ex146 : x146 = (x144 + x145))
    (ex147 : x147 = (u4 * x142))
    (ex148 : x148 = (x146 + x147))
    (ex149 : x149 = (x143 * x148))
    (ex162 : x162 = (u5 * x97))
    (ex163 : x163 = (u6 * x116))
    (ex164 : x164 = (x162 + x163))
    (ex165 : x165 = (u7 * x142))
    (ex166 : x166 = (x164 + x165))
    (ex167 : x167 = (x143 * x166))
    (ex180 : x180 = (u8 * x97))
    (ex181 : x181 = (u9 * x116))
    (ex182 : x182 = (x180 + x181))
    (ex183 : x183 = (u10 * x142))
    (ex184 : x184 = (x182 + x183))
    (ex185 : x185 = (x143 * x184))
    (ex198 : x198 = (u11 * x97))
    (ex199 : x199 = (u12 * x116))
    (ex200 : x200 = (x198 + x199))
    (ex201 : x201 = (u13 * x142))
    (ex202 : x202 = (x200 + x201))
    (ex203 : x203 = (x143 * x202))
    (ex218 : x218 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex220 : x220 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x220 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g6 : x218 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g8 : x218 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g10 : x74 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g12 : x220 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g14 : x218 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g16 : x218 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g18 : x74 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g20 : x220 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g22 : x218 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g24 : x218 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g26 : x74 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x149 + x167))
    (ey1 : y1 = (x185 + y0))
    (ey2 : y2 = (x203 + y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 = y3 := by
  have bd0 : (1:ℝ) ≤ u13 := by linear_combination g26 - ex74
  have bd1 : u13 ≤ (1:ℝ) := by linear_combination g27 + ex74
  have bd2 : u13 = (1:ℝ) := le_antisymm bd1 bd0
  have bd3 : (0:ℝ) ≤ u12 := by linear_combination g24 - ex218
  have bd4 : u12 ≤ (0:ℝ) := by linear_combination g25 + ex218
  have bd5 : u12 = (0:ℝ) := le_antisymm bd4 bd3
  have bd6 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex218
  have bd7 : u11 ≤ (0:ℝ) := by linear_combination g23 + ex218
  have bd8 : u11 = (0:ℝ) := le_antisymm bd7 bd6
  have bd9 : (-1:ℝ) ≤ u10 := by linear_combination g20 - ex220
  have bd10 : u10 ≤ (-1:ℝ) := by linear_combination g21 + ex220
  have bd11 : u10 = (-1:ℝ) := le_antisymm bd10 bd9
  have bd12 : (1:ℝ) ≤ u9 := by linear_combination g18 - ex74
  have bd13 : u9 ≤ (1:ℝ) := by linear_combination g19 + ex74
  have bd14 : u9 = (1:ℝ) := le_antisymm bd13 bd12
  have bd15 : (0:ℝ) ≤ u8 := by linear_combination g16 - ex218
  have bd16 : u8 ≤ (0:ℝ) := by linear_combination g17 + ex218
  have bd17 : u8 = (0:ℝ) := le_antisymm bd16 bd15
  have bd18 : (0:ℝ) ≤ u7 := by linear_combination g14 - ex218
  have bd19 : u7 ≤ (0:ℝ) := by linear_combination g15 + ex218
  have bd20 : u7 = (0:ℝ) := le_antisymm bd19 bd18
  have bd21 : (-1:ℝ) ≤ u6 := by linear_combination g12 - ex220
  have bd22 : u6 ≤ (-1:ℝ) := by linear_combination g13 + ex220
  have bd23 : u6 = (-1:ℝ) := le_antisymm bd22 bd21
  have bd24 : (1:ℝ) ≤ u5 := by linear_combination g10 - ex74
  have bd25 : u5 ≤ (1:ℝ) := by linear_combination g11 + ex74
  have bd26 : u5 = (1:ℝ) := le_antisymm bd25 bd24
  have bd27 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex218
  have bd28 : u4 ≤ (0:ℝ) := by linear_combination g9 + ex218
  have bd29 : u4 = (0:ℝ) := le_antisymm bd28 bd27
  have bd30 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex218
  have bd31 : u3 ≤ (0:ℝ) := by linear_combination g7 + ex218
  have bd32 : u3 = (0:ℝ) := le_antisymm bd31 bd30
  have bd33 : (-1:ℝ) ≤ u2 := by linear_combination g4 - ex220
  have bd34 : u2 ≤ (-1:ℝ) := by linear_combination g5 + ex220
  have bd35 : u2 = (-1:ℝ) := le_antisymm bd34 bd33
  norm_num at ey3
  linear_combination (-1) * ey3 + ey2 + ey1 + ey0 + ex203 + (x143) * ex202 + (x143) * ex201 + (x142*x143) * bd2 + (x143) * ex200 + (x143) * ex199 + (x116*x143) * bd5 + (x143) * ex198 + (x143*x97) * bd8 + ex185 + (x143) * ex184 + (x143) * ex183 + (x142*x143) * bd11 + (x143) * ex182 + (x143) * ex181 + (x116*x143) * bd14 + (x143) * ex180 + (x143*x97) * bd17 + ex167 + (x143) * ex166 + (x143) * ex165 + (x142*x143) * bd20 + (x143) * ex164 + (x143) * ex163 + (x116*x143) * bd23 + (x143) * ex162 + (x143*x97) * bd26 + ex149 + (x143) * ex148 + (x143) * ex147 + (x142*x143) * bd29 + (x143) * ex146 + (x143) * ex145 + (x116*x143) * bd32 + (x143) * ex144 + (x143*x97) * bd35

/-- net force x -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 15) + ((n 12) + ((n 6) + (n 9)))) = (0:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 74) (g.valR s u 97) (g.valR s u 116) (g.valR s u 142) (g.valR s u 143) (g.valR s u 144) (g.valR s u 145) (g.valR s u 146) (g.valR s u 147) (g.valR s u 148) (g.valR s u 149) (g.valR s u 162) (g.valR s u 163) (g.valR s u 164) (g.valR s u 165) (g.valR s u 166) (g.valR s u 167) (g.valR s u 180) (g.valR s u 181) (g.valR s u 182) (g.valR s u 183) (g.valR s u 184) (g.valR s u 185) (g.valR s u 198) (g.valR s u 199) (g.valR s u 200) (g.valR s u 201) (g.valR s u 202) (g.valR s u 203) (g.valR s u 218) (g.valR s u 220) _ _ _ (0:ℝ) (Graph.row wf s u 28 74 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 98 144 (.bin .mul 20 97) rfl rfl) (Graph.row wf s u 99 145 (.bin .mul 21 116) rfl rfl) (Graph.row wf s u 100 146 (.bin .add 144 145) rfl rfl) (Graph.row wf s u 101 147 (.bin .mul 22 142) rfl rfl) (Graph.row wf s u 102 148 (.bin .add 146 147) rfl rfl) (Graph.row wf s u 103 149 (.bin .mul 143 148) rfl rfl) (Graph.row wf s u 116 162 (.bin .mul 23 97) rfl rfl) (Graph.row wf s u 117 163 (.bin .mul 24 116) rfl rfl) (Graph.row wf s u 118 164 (.bin .add 162 163) rfl rfl) (Graph.row wf s u 119 165 (.bin .mul 25 142) rfl rfl) (Graph.row wf s u 120 166 (.bin .add 164 165) rfl rfl) (Graph.row wf s u 121 167 (.bin .mul 143 166) rfl rfl) (Graph.row wf s u 134 180 (.bin .mul 26 97) rfl rfl) (Graph.row wf s u 135 181 (.bin .mul 27 116) rfl rfl) (Graph.row wf s u 136 182 (.bin .add 180 181) rfl rfl) (Graph.row wf s u 137 183 (.bin .mul 28 142) rfl rfl) (Graph.row wf s u 138 184 (.bin .add 182 183) rfl rfl) (Graph.row wf s u 139 185 (.bin .mul 143 184) rfl rfl) (Graph.row wf s u 152 198 (.bin .mul 29 97) rfl rfl) (Graph.row wf s u 153 199 (.bin .mul 30 116) rfl rfl) (Graph.row wf s u 154 200 (.bin .add 198 199) rfl rfl) (Graph.row wf s u 155 201 (.bin .mul 31 142) rfl rfl) (Graph.row wf s u 156 202 (.bin .add 200 201) rfl rfl) (Graph.row wf s u 157 203 (.bin .mul 143 202) rfl rfl) (Graph.row wf s u 172 218 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 174 220 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 4 ⟨.ge, 20, 220⟩ rfl) (h.get 5 ⟨.le, 20, 220⟩ rfl) (h.get 6 ⟨.ge, 21, 218⟩ rfl) (h.get 7 ⟨.le, 21, 218⟩ rfl) (h.get 8 ⟨.ge, 22, 218⟩ rfl) (h.get 9 ⟨.le, 22, 218⟩ rfl) (h.get 10 ⟨.ge, 23, 74⟩ rfl) (h.get 11 ⟨.le, 23, 74⟩ rfl) (h.get 12 ⟨.ge, 24, 220⟩ rfl) (h.get 13 ⟨.le, 24, 220⟩ rfl) (h.get 14 ⟨.ge, 25, 218⟩ rfl) (h.get 15 ⟨.le, 25, 218⟩ rfl) (h.get 16 ⟨.ge, 26, 218⟩ rfl) (h.get 17 ⟨.le, 26, 218⟩ rfl) (h.get 18 ⟨.ge, 27, 74⟩ rfl) (h.get 19 ⟨.le, 27, 74⟩ rfl) (h.get 20 ⟨.ge, 28, 220⟩ rfl) (h.get 21 ⟨.le, 28, 220⟩ rfl) (h.get 22 ⟨.ge, 29, 218⟩ rfl) (h.get 23 ⟨.le, 29, 218⟩ rfl) (h.get 24 ⟨.ge, 30, 218⟩ rfl) (h.get 25 ⟨.le, 30, 218⟩ rfl) (h.get 26 ⟨.ge, 31, 74⟩ rfl) (h.get 27 ⟨.le, 31, 74⟩ rfl) rfl rfl rfl (by norm_num)

theorem core1 (u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 x74 x100 x116 x129 x143 x150 x151 x152 x153 x154 x155 x168 x169 x170 x171 x172 x173 x186 x187 x188 x189 x190 x191 x204 x205 x206 x207 x208 x209 x218 x220 y0 y1 y2 y3 : ℝ)
    (ex74 : x74 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex150 : x150 = (u2 * x116))
    (ex151 : x151 = (u3 * x100))
    (ex152 : x152 = (x150 + x151))
    (ex153 : x153 = (u4 * x129))
    (ex154 : x154 = (x152 + x153))
    (ex155 : x155 = (x143 * x154))
    (ex168 : x168 = (u5 * x116))
    (ex169 : x169 = (u6 * x100))
    (ex170 : x170 = (x168 + x169))
    (ex171 : x171 = (u7 * x129))
    (ex172 : x172 = (x170 + x171))
    (ex173 : x173 = (x143 * x172))
    (ex186 : x186 = (u8 * x116))
    (ex187 : x187 = (u9 * x100))
    (ex188 : x188 = (x186 + x187))
    (ex189 : x189 = (u10 * x129))
    (ex190 : x190 = (x188 + x189))
    (ex191 : x191 = (x143 * x190))
    (ex204 : x204 = (u11 * x116))
    (ex205 : x205 = (u12 * x100))
    (ex206 : x206 = (x204 + x205))
    (ex207 : x207 = (u13 * x129))
    (ex208 : x208 = (x206 + x207))
    (ex209 : x209 = (x143 * x208))
    (ex218 : x218 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex220 : x220 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x220 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g6 : x218 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g8 : x218 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g10 : x74 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g12 : x220 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g14 : x218 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g16 : x218 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g18 : x74 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g20 : x220 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g22 : x218 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g24 : x218 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g26 : x74 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x155 + x173))
    (ey1 : y1 = (x191 + y0))
    (ey2 : y2 = (x209 + y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 = y3 := by
  have bd0 : (1:ℝ) ≤ u13 := by linear_combination g26 - ex74
  have bd1 : u13 ≤ (1:ℝ) := by linear_combination g27 + ex74
  have bd2 : u13 = (1:ℝ) := le_antisymm bd1 bd0
  have bd3 : (0:ℝ) ≤ u12 := by linear_combination g24 - ex218
  have bd4 : u12 ≤ (0:ℝ) := by linear_combination g25 + ex218
  have bd5 : u12 = (0:ℝ) := le_antisymm bd4 bd3
  have bd6 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex218
  have bd7 : u11 ≤ (0:ℝ) := by linear_combination g23 + ex218
  have bd8 : u11 = (0:ℝ) := le_antisymm bd7 bd6
  have bd9 : (-1:ℝ) ≤ u10 := by linear_combination g20 - ex220
  have bd10 : u10 ≤ (-1:ℝ) := by linear_combination g21 + ex220
  have bd11 : u10 = (-1:ℝ) := le_antisymm bd10 bd9
  have bd12 : (1:ℝ) ≤ u9 := by linear_combination g18 - ex74
  have bd13 : u9 ≤ (1:ℝ) := by linear_combination g19 + ex74
  have bd14 : u9 = (1:ℝ) := le_antisymm bd13 bd12
  have bd15 : (0:ℝ) ≤ u8 := by linear_combination g16 - ex218
  have bd16 : u8 ≤ (0:ℝ) := by linear_combination g17 + ex218
  have bd17 : u8 = (0:ℝ) := le_antisymm bd16 bd15
  have bd18 : (0:ℝ) ≤ u7 := by linear_combination g14 - ex218
  have bd19 : u7 ≤ (0:ℝ) := by linear_combination g15 + ex218
  have bd20 : u7 = (0:ℝ) := le_antisymm bd19 bd18
  have bd21 : (-1:ℝ) ≤ u6 := by linear_combination g12 - ex220
  have bd22 : u6 ≤ (-1:ℝ) := by linear_combination g13 + ex220
  have bd23 : u6 = (-1:ℝ) := le_antisymm bd22 bd21
  have bd24 : (1:ℝ) ≤ u5 := by linear_combination g10 - ex74
  have bd25 : u5 ≤ (1:ℝ) := by linear_combination g11 + ex74
  have bd26 : u5 = (1:ℝ) := le_antisymm bd25 bd24
  have bd27 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex218
  have bd28 : u4 ≤ (0:ℝ) := by linear_combination g9 + ex218
  have bd29 : u4 = (0:ℝ) := le_antisymm bd28 bd27
  have bd30 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex218
  have bd31 : u3 ≤ (0:ℝ) := by linear_combination g7 + ex218
  have bd32 : u3 = (0:ℝ) := le_antisymm bd31 bd30
  have bd33 : (-1:ℝ) ≤ u2 := by linear_combination g4 - ex220
  have bd34 : u2 ≤ (-1:ℝ) := by linear_combination g5 + ex220
  have bd35 : u2 = (-1:ℝ) := le_antisymm bd34 bd33
  norm_num at ey3
  linear_combination (-1) * ey3 + ey2 + ey1 + ey0 + ex209 + (x143) * ex208 + (x143) * ex207 + (x129*x143) * bd2 + (x143) * ex206 + (x143) * ex205 + (x100*x143) * bd5 + (x143) * ex204 + (x116*x143) * bd8 + ex191 + (x143) * ex190 + (x143) * ex189 + (x129*x143) * bd11 + (x143) * ex188 + (x143) * ex187 + (x100*x143) * bd14 + (x143) * ex186 + (x116*x143) * bd17 + ex173 + (x143) * ex172 + (x143) * ex171 + (x129*x143) * bd20 + (x143) * ex170 + (x143) * ex169 + (x100*x143) * bd23 + (x143) * ex168 + (x116*x143) * bd26 + ex155 + (x143) * ex154 + (x143) * ex153 + (x129*x143) * bd29 + (x143) * ex152 + (x143) * ex151 + (x100*x143) * bd32 + (x143) * ex150 + (x116*x143) * bd35

/-- net force y -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 16) + ((n 13) + ((n 7) + (n 10)))) = (0:ℝ)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 74) (g.valR s u 100) (g.valR s u 116) (g.valR s u 129) (g.valR s u 143) (g.valR s u 150) (g.valR s u 151) (g.valR s u 152) (g.valR s u 153) (g.valR s u 154) (g.valR s u 155) (g.valR s u 168) (g.valR s u 169) (g.valR s u 170) (g.valR s u 171) (g.valR s u 172) (g.valR s u 173) (g.valR s u 186) (g.valR s u 187) (g.valR s u 188) (g.valR s u 189) (g.valR s u 190) (g.valR s u 191) (g.valR s u 204) (g.valR s u 205) (g.valR s u 206) (g.valR s u 207) (g.valR s u 208) (g.valR s u 209) (g.valR s u 218) (g.valR s u 220) _ _ _ (0:ℝ) (Graph.row wf s u 28 74 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 104 150 (.bin .mul 20 116) rfl rfl) (Graph.row wf s u 105 151 (.bin .mul 21 100) rfl rfl) (Graph.row wf s u 106 152 (.bin .add 150 151) rfl rfl) (Graph.row wf s u 107 153 (.bin .mul 22 129) rfl rfl) (Graph.row wf s u 108 154 (.bin .add 152 153) rfl rfl) (Graph.row wf s u 109 155 (.bin .mul 143 154) rfl rfl) (Graph.row wf s u 122 168 (.bin .mul 23 116) rfl rfl) (Graph.row wf s u 123 169 (.bin .mul 24 100) rfl rfl) (Graph.row wf s u 124 170 (.bin .add 168 169) rfl rfl) (Graph.row wf s u 125 171 (.bin .mul 25 129) rfl rfl) (Graph.row wf s u 126 172 (.bin .add 170 171) rfl rfl) (Graph.row wf s u 127 173 (.bin .mul 143 172) rfl rfl) (Graph.row wf s u 140 186 (.bin .mul 26 116) rfl rfl) (Graph.row wf s u 141 187 (.bin .mul 27 100) rfl rfl) (Graph.row wf s u 142 188 (.bin .add 186 187) rfl rfl) (Graph.row wf s u 143 189 (.bin .mul 28 129) rfl rfl) (Graph.row wf s u 144 190 (.bin .add 188 189) rfl rfl) (Graph.row wf s u 145 191 (.bin .mul 143 190) rfl rfl) (Graph.row wf s u 158 204 (.bin .mul 29 116) rfl rfl) (Graph.row wf s u 159 205 (.bin .mul 30 100) rfl rfl) (Graph.row wf s u 160 206 (.bin .add 204 205) rfl rfl) (Graph.row wf s u 161 207 (.bin .mul 31 129) rfl rfl) (Graph.row wf s u 162 208 (.bin .add 206 207) rfl rfl) (Graph.row wf s u 163 209 (.bin .mul 143 208) rfl rfl) (Graph.row wf s u 172 218 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 174 220 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 4 ⟨.ge, 20, 220⟩ rfl) (h.get 5 ⟨.le, 20, 220⟩ rfl) (h.get 6 ⟨.ge, 21, 218⟩ rfl) (h.get 7 ⟨.le, 21, 218⟩ rfl) (h.get 8 ⟨.ge, 22, 218⟩ rfl) (h.get 9 ⟨.le, 22, 218⟩ rfl) (h.get 10 ⟨.ge, 23, 74⟩ rfl) (h.get 11 ⟨.le, 23, 74⟩ rfl) (h.get 12 ⟨.ge, 24, 220⟩ rfl) (h.get 13 ⟨.le, 24, 220⟩ rfl) (h.get 14 ⟨.ge, 25, 218⟩ rfl) (h.get 15 ⟨.le, 25, 218⟩ rfl) (h.get 16 ⟨.ge, 26, 218⟩ rfl) (h.get 17 ⟨.le, 26, 218⟩ rfl) (h.get 18 ⟨.ge, 27, 74⟩ rfl) (h.get 19 ⟨.le, 27, 74⟩ rfl) (h.get 20 ⟨.ge, 28, 220⟩ rfl) (h.get 21 ⟨.le, 28, 220⟩ rfl) (h.get 22 ⟨.ge, 29, 218⟩ rfl) (h.get 23 ⟨.le, 29, 218⟩ rfl) (h.get 24 ⟨.ge, 30, 218⟩ rfl) (h.get 25 ⟨.le, 30, 218⟩ rfl) (h.get 26 ⟨.ge, 31, 74⟩ rfl) (h.get 27 ⟨.le, 31, 74⟩ rfl) rfl rfl rfl (by norm_num)

theorem core2 (u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 x74 x103 x129 x142 x143 x156 x157 x158 x159 x160 x161 x174 x175 x176 x177 x178 x179 x192 x193 x194 x195 x196 x197 x210 x211 x212 x213 x214 x215 x218 x220 y0 y1 y2 y3 : ℝ)
    (ex74 : x74 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex156 : x156 = (u2 * x142))
    (ex157 : x157 = (u3 * x129))
    (ex158 : x158 = (x156 + x157))
    (ex159 : x159 = (u4 * x103))
    (ex160 : x160 = (x158 + x159))
    (ex161 : x161 = (x143 * x160))
    (ex174 : x174 = (u5 * x142))
    (ex175 : x175 = (u6 * x129))
    (ex176 : x176 = (x174 + x175))
    (ex177 : x177 = (u7 * x103))
    (ex178 : x178 = (x176 + x177))
    (ex179 : x179 = (x143 * x178))
    (ex192 : x192 = (u8 * x142))
    (ex193 : x193 = (u9 * x129))
    (ex194 : x194 = (x192 + x193))
    (ex195 : x195 = (u10 * x103))
    (ex196 : x196 = (x194 + x195))
    (ex197 : x197 = (x143 * x196))
    (ex210 : x210 = (u11 * x142))
    (ex211 : x211 = (u12 * x129))
    (ex212 : x212 = (x210 + x211))
    (ex213 : x213 = (u13 * x103))
    (ex214 : x214 = (x212 + x213))
    (ex215 : x215 = (x143 * x214))
    (ex218 : x218 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex220 : x220 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x220 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g6 : x218 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g8 : x218 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g10 : x74 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g12 : x220 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g14 : x218 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g16 : x218 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g18 : x74 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g20 : x220 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g22 : x218 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g24 : x218 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g26 : x74 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x161 + x179))
    (ey1 : y1 = (x197 + y0))
    (ey2 : y2 = (x215 + y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 = y3 := by
  have bd0 : (1:ℝ) ≤ u13 := by linear_combination g26 - ex74
  have bd1 : u13 ≤ (1:ℝ) := by linear_combination g27 + ex74
  have bd2 : u13 = (1:ℝ) := le_antisymm bd1 bd0
  have bd3 : (0:ℝ) ≤ u12 := by linear_combination g24 - ex218
  have bd4 : u12 ≤ (0:ℝ) := by linear_combination g25 + ex218
  have bd5 : u12 = (0:ℝ) := le_antisymm bd4 bd3
  have bd6 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex218
  have bd7 : u11 ≤ (0:ℝ) := by linear_combination g23 + ex218
  have bd8 : u11 = (0:ℝ) := le_antisymm bd7 bd6
  have bd9 : (-1:ℝ) ≤ u10 := by linear_combination g20 - ex220
  have bd10 : u10 ≤ (-1:ℝ) := by linear_combination g21 + ex220
  have bd11 : u10 = (-1:ℝ) := le_antisymm bd10 bd9
  have bd12 : (1:ℝ) ≤ u9 := by linear_combination g18 - ex74
  have bd13 : u9 ≤ (1:ℝ) := by linear_combination g19 + ex74
  have bd14 : u9 = (1:ℝ) := le_antisymm bd13 bd12
  have bd15 : (0:ℝ) ≤ u8 := by linear_combination g16 - ex218
  have bd16 : u8 ≤ (0:ℝ) := by linear_combination g17 + ex218
  have bd17 : u8 = (0:ℝ) := le_antisymm bd16 bd15
  have bd18 : (0:ℝ) ≤ u7 := by linear_combination g14 - ex218
  have bd19 : u7 ≤ (0:ℝ) := by linear_combination g15 + ex218
  have bd20 : u7 = (0:ℝ) := le_antisymm bd19 bd18
  have bd21 : (-1:ℝ) ≤ u6 := by linear_combination g12 - ex220
  have bd22 : u6 ≤ (-1:ℝ) := by linear_combination g13 + ex220
  have bd23 : u6 = (-1:ℝ) := le_antisymm bd22 bd21
  have bd24 : (1:ℝ) ≤ u5 := by linear_combination g10 - ex74
  have bd25 : u5 ≤ (1:ℝ) := by linear_combination g11 + ex74
  have bd26 : u5 = (1:ℝ) := le_antisymm bd25 bd24
  have bd27 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex218
  have bd28 : u4 ≤ (0:ℝ) := by linear_combination g9 + ex218
  have bd29 : u4 = (0:ℝ) := le_antisymm bd28 bd27
  have bd30 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex218
  have bd31 : u3 ≤ (0:ℝ) := by linear_combination g7 + ex218
  have bd32 : u3 = (0:ℝ) := le_antisymm bd31 bd30
  have bd33 : (-1:ℝ) ≤ u2 := by linear_combination g4 - ex220
  have bd34 : u2 ≤ (-1:ℝ) := by linear_combination g5 + ex220
  have bd35 : u2 = (-1:ℝ) := le_antisymm bd34 bd33
  norm_num at ey3
  linear_combination (-1) * ey3 + ey2 + ey1 + ey0 + ex215 + (x143) * ex214 + (x143) * ex213 + (x103*x143) * bd2 + (x143) * ex212 + (x143) * ex211 + (x129*x143) * bd5 + (x143) * ex210 + (x142*x143) * bd8 + ex197 + (x143) * ex196 + (x143) * ex195 + (x103*x143) * bd11 + (x143) * ex194 + (x143) * ex193 + (x129*x143) * bd14 + (x143) * ex192 + (x142*x143) * bd17 + ex179 + (x143) * ex178 + (x143) * ex177 + (x103*x143) * bd20 + (x143) * ex176 + (x143) * ex175 + (x129*x143) * bd23 + (x143) * ex174 + (x142*x143) * bd26 + ex161 + (x143) * ex160 + (x143) * ex159 + (x103*x143) * bd29 + (x143) * ex158 + (x143) * ex157 + (x129*x143) * bd32 + (x143) * ex156 + (x142*x143) * bd35

/-- net force z -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 17) + ((n 14) + ((n 8) + (n 11)))) = (0:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 74) (g.valR s u 103) (g.valR s u 129) (g.valR s u 142) (g.valR s u 143) (g.valR s u 156) (g.valR s u 157) (g.valR s u 158) (g.valR s u 159) (g.valR s u 160) (g.valR s u 161) (g.valR s u 174) (g.valR s u 175) (g.valR s u 176) (g.valR s u 177) (g.valR s u 178) (g.valR s u 179) (g.valR s u 192) (g.valR s u 193) (g.valR s u 194) (g.valR s u 195) (g.valR s u 196) (g.valR s u 197) (g.valR s u 210) (g.valR s u 211) (g.valR s u 212) (g.valR s u 213) (g.valR s u 214) (g.valR s u 215) (g.valR s u 218) (g.valR s u 220) _ _ _ (0:ℝ) (Graph.row wf s u 28 74 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 110 156 (.bin .mul 20 142) rfl rfl) (Graph.row wf s u 111 157 (.bin .mul 21 129) rfl rfl) (Graph.row wf s u 112 158 (.bin .add 156 157) rfl rfl) (Graph.row wf s u 113 159 (.bin .mul 22 103) rfl rfl) (Graph.row wf s u 114 160 (.bin .add 158 159) rfl rfl) (Graph.row wf s u 115 161 (.bin .mul 143 160) rfl rfl) (Graph.row wf s u 128 174 (.bin .mul 23 142) rfl rfl) (Graph.row wf s u 129 175 (.bin .mul 24 129) rfl rfl) (Graph.row wf s u 130 176 (.bin .add 174 175) rfl rfl) (Graph.row wf s u 131 177 (.bin .mul 25 103) rfl rfl) (Graph.row wf s u 132 178 (.bin .add 176 177) rfl rfl) (Graph.row wf s u 133 179 (.bin .mul 143 178) rfl rfl) (Graph.row wf s u 146 192 (.bin .mul 26 142) rfl rfl) (Graph.row wf s u 147 193 (.bin .mul 27 129) rfl rfl) (Graph.row wf s u 148 194 (.bin .add 192 193) rfl rfl) (Graph.row wf s u 149 195 (.bin .mul 28 103) rfl rfl) (Graph.row wf s u 150 196 (.bin .add 194 195) rfl rfl) (Graph.row wf s u 151 197 (.bin .mul 143 196) rfl rfl) (Graph.row wf s u 164 210 (.bin .mul 29 142) rfl rfl) (Graph.row wf s u 165 211 (.bin .mul 30 129) rfl rfl) (Graph.row wf s u 166 212 (.bin .add 210 211) rfl rfl) (Graph.row wf s u 167 213 (.bin .mul 31 103) rfl rfl) (Graph.row wf s u 168 214 (.bin .add 212 213) rfl rfl) (Graph.row wf s u 169 215 (.bin .mul 143 214) rfl rfl) (Graph.row wf s u 172 218 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 174 220 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 4 ⟨.ge, 20, 220⟩ rfl) (h.get 5 ⟨.le, 20, 220⟩ rfl) (h.get 6 ⟨.ge, 21, 218⟩ rfl) (h.get 7 ⟨.le, 21, 218⟩ rfl) (h.get 8 ⟨.ge, 22, 218⟩ rfl) (h.get 9 ⟨.le, 22, 218⟩ rfl) (h.get 10 ⟨.ge, 23, 74⟩ rfl) (h.get 11 ⟨.le, 23, 74⟩ rfl) (h.get 12 ⟨.ge, 24, 220⟩ rfl) (h.get 13 ⟨.le, 24, 220⟩ rfl) (h.get 14 ⟨.ge, 25, 218⟩ rfl) (h.get 15 ⟨.le, 25, 218⟩ rfl) (h.get 16 ⟨.ge, 26, 218⟩ rfl) (h.get 17 ⟨.le, 26, 218⟩ rfl) (h.get 18 ⟨.ge, 27, 74⟩ rfl) (h.get 19 ⟨.le, 27, 74⟩ rfl) (h.get 20 ⟨.ge, 28, 220⟩ rfl) (h.get 21 ⟨.le, 28, 220⟩ rfl) (h.get 22 ⟨.ge, 29, 218⟩ rfl) (h.get 23 ⟨.le, 29, 218⟩ rfl) (h.get 24 ⟨.ge, 30, 218⟩ rfl) (h.get 25 ⟨.le, 30, 218⟩ rfl) (h.get 26 ⟨.ge, 31, 74⟩ rfl) (h.get 27 ⟨.le, 31, 74⟩ rfl) rfl rfl rfl (by norm_num)

theorem core3 (u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 x74 x97 x100 x103 x116 x129 x142 x143 x162 x163 x164 x165 x166 x167 x180 x181 x182 x183 x184 x185 x186 x187 x188 x189 x190 x191 x198 x199 x200 x201 x202 x203 x204 x205 x206 x207 x208 x209 x210 x211 x212 x213 x214 x215 x218 x220 x221 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex74 : x74 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex143 : x143 = (-u14))
    (ex162 : x162 = (u5 * x97))
    (ex163 : x163 = (u6 * x116))
    (ex164 : x164 = (x162 + x163))
    (ex165 : x165 = (u7 * x142))
    (ex166 : x166 = (x164 + x165))
    (ex167 : x167 = (x143 * x166))
    (ex180 : x180 = (u8 * x97))
    (ex181 : x181 = (u9 * x116))
    (ex182 : x182 = (x180 + x181))
    (ex183 : x183 = (u10 * x142))
    (ex184 : x184 = (x182 + x183))
    (ex185 : x185 = (x143 * x184))
    (ex186 : x186 = (u8 * x116))
    (ex187 : x187 = (u9 * x100))
    (ex188 : x188 = (x186 + x187))
    (ex189 : x189 = (u10 * x129))
    (ex190 : x190 = (x188 + x189))
    (ex191 : x191 = (x143 * x190))
    (ex198 : x198 = (u11 * x97))
    (ex199 : x199 = (u12 * x116))
    (ex200 : x200 = (x198 + x199))
    (ex201 : x201 = (u13 * x142))
    (ex202 : x202 = (x200 + x201))
    (ex203 : x203 = (x143 * x202))
    (ex204 : x204 = (u11 * x116))
    (ex205 : x205 = (u12 * x100))
    (ex206 : x206 = (x204 + x205))
    (ex207 : x207 = (u13 * x129))
    (ex208 : x208 = (x206 + x207))
    (ex209 : x209 = (x143 * x208))
    (ex210 : x210 = (u11 * x142))
    (ex211 : x211 = (u12 * x129))
    (ex212 : x212 = (x210 + x211))
    (ex213 : x213 = (u13 * x103))
    (ex214 : x214 = (x212 + x213))
    (ex215 : x215 = (x143 * x214))
    (ex218 : x218 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex220 : x220 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex221 : x221 = ((6004799503160661:ℤ):ℝ)/((36028797018963968:ℕ):ℝ))
    (g10 : x74 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g12 : x220 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g14 : x218 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g16 : x218 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g18 : x74 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g20 : x220 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g22 : x218 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g24 : x218 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g26 : x74 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g28 : x221 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g29 : u14 ≤ x221 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x167 + x185))
    (ey1 : y1 = (x191 + y0))
    (ey2 : y2 = (x203 + y1))
    (ey3 : y3 = (x209 + y2))
    (ey4 : y4 = (x215 + y3))
    (ey5 : y5 = (-u14))
    (ey6 : y6 = (x97 + x100))
    (ey7 : y7 = (x103 + y6))
    (ey8 : y8 = (y5 * y7))
    : y4 = y8 := by
  have bd0 : (6004799503160661/36028797018963968:ℝ) ≤ u14 := by linear_combination g28 - ex221
  have bd1 : u14 ≤ (6004799503160661/36028797018963968:ℝ) := by linear_combination g29 + ex221
  have bd2 : u14 = (6004799503160661/36028797018963968:ℝ) := le_antisymm bd1 bd0
  have bd3 : (1:ℝ) ≤ u13 := by linear_combination g26 - ex74
  have bd4 : u13 ≤ (1:ℝ) := by linear_combination g27 + ex74
  have bd5 : u13 = (1:ℝ) := le_antisymm bd4 bd3
  have bd6 : (0:ℝ) ≤ u12 := by linear_combination g24 - ex218
  have bd7 : u12 ≤ (0:ℝ) := by linear_combination g25 + ex218
  have bd8 : u12 = (0:ℝ) := le_antisymm bd7 bd6
  have bd9 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex218
  have bd10 : u11 ≤ (0:ℝ) := by linear_combination g23 + ex218
  have bd11 : u11 = (0:ℝ) := le_antisymm bd10 bd9
  have bd12 : (-1:ℝ) ≤ u10 := by linear_combination g20 - ex220
  have bd13 : u10 ≤ (-1:ℝ) := by linear_combination g21 + ex220
  have bd14 : u10 = (-1:ℝ) := le_antisymm bd13 bd12
  have bd15 : (1:ℝ) ≤ u9 := by linear_combination g18 - ex74
  have bd16 : u9 ≤ (1:ℝ) := by linear_combination g19 + ex74
  have bd17 : u9 = (1:ℝ) := le_antisymm bd16 bd15
  have bd18 : (0:ℝ) ≤ u8 := by linear_combination g16 - ex218
  have bd19 : u8 ≤ (0:ℝ) := by linear_combination g17 + ex218
  have bd20 : u8 = (0:ℝ) := le_antisymm bd19 bd18
  have bd21 : (0:ℝ) ≤ u7 := by linear_combination g14 - ex218
  have bd22 : u7 ≤ (0:ℝ) := by linear_combination g15 + ex218
  have bd23 : u7 = (0:ℝ) := le_antisymm bd22 bd21
  have bd24 : (-1:ℝ) ≤ u6 := by linear_combination g12 - ex220
  have bd25 : u6 ≤ (-1:ℝ) := by linear_combination g13 + ex220
  have bd26 : u6 = (-1:ℝ) := le_antisymm bd25 bd24
  have bd27 : (1:ℝ) ≤ u5 := by linear_combination g10 - ex74
  have bd28 : u5 ≤ (1:ℝ) := by linear_combination g11 + ex74
  have bd29 : u5 = (1:ℝ) := le_antisymm bd28 bd27
  linear_combination (-1) * ey8 + (-y5) * ey7 + (-y5) * ey6 + (-x100 - x103 - x97) * ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + ex215 + (x143) * ex214 + (x143) * ex213 + (x103*x143 + x129*x143 + x142*x143) * bd5 + (x143) * ex212 + (x143) * ex211 + (x100*x143 + x116*x143 + x129*x143) * bd8 + (x143) * ex210 + (x116*x143 + x142*x143 + x143*x97) * bd11 + ex209 + (x143) * ex208 + (x143) * ex207 + (x143) * ex206 + (x143) * ex205 + (x143) * ex204 + ex203 + (x143) * ex202 + (x143) * ex201 + (x143) * ex200 + (x143) * ex199 + (x143) * ex198 + ex191 + (x143) * ex190 + (x143) * ex189 + (x129*x143 + x142*x143) * bd14 + (x143) * ex188 + (x143) * ex187 + (x100*x143 + x116*x143) * bd17 + (x143) * ex186 + (x116*x143 + x143*x97) * bd20 + ex185 + (x143) * ex184 + (x143) * ex183 + (x143) * ex182 + (x143) * ex181 + (x143) * ex180 + ex167 + (x143) * ex166 + (x143) * ex165 + (x142*x143) * bd23 + (x143) * ex164 + (x143) * ex163 + (x116*x143) * bd26 + (x143) * ex162 + (x143*x97) * bd29 + (x100 + x103 + x97) * ex143

/-- reference dilation work -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 17) + ((n 16) + ((n 15) + ((n 13) + ((n 9) + (n 12)))))) = ((-(u 14)) * ((n 2) + ((n 0) + (n 1))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 14 32 rfl rfl)]
  exact core3 (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 74) (g.valR s u 97) (g.valR s u 100) (g.valR s u 103) (g.valR s u 116) (g.valR s u 129) (g.valR s u 142) (g.valR s u 143) (g.valR s u 162) (g.valR s u 163) (g.valR s u 164) (g.valR s u 165) (g.valR s u 166) (g.valR s u 167) (g.valR s u 180) (g.valR s u 181) (g.valR s u 182) (g.valR s u 183) (g.valR s u 184) (g.valR s u 185) (g.valR s u 186) (g.valR s u 187) (g.valR s u 188) (g.valR s u 189) (g.valR s u 190) (g.valR s u 191) (g.valR s u 198) (g.valR s u 199) (g.valR s u 200) (g.valR s u 201) (g.valR s u 202) (g.valR s u 203) (g.valR s u 204) (g.valR s u 205) (g.valR s u 206) (g.valR s u 207) (g.valR s u 208) (g.valR s u 209) (g.valR s u 210) (g.valR s u 211) (g.valR s u 212) (g.valR s u 213) (g.valR s u 214) (g.valR s u 215) (g.valR s u 218) (g.valR s u 220) (g.valR s u 221) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 28 74 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 97 143 (.una .neg 32) rfl rfl) (Graph.row wf s u 116 162 (.bin .mul 23 97) rfl rfl) (Graph.row wf s u 117 163 (.bin .mul 24 116) rfl rfl) (Graph.row wf s u 118 164 (.bin .add 162 163) rfl rfl) (Graph.row wf s u 119 165 (.bin .mul 25 142) rfl rfl) (Graph.row wf s u 120 166 (.bin .add 164 165) rfl rfl) (Graph.row wf s u 121 167 (.bin .mul 143 166) rfl rfl) (Graph.row wf s u 134 180 (.bin .mul 26 97) rfl rfl) (Graph.row wf s u 135 181 (.bin .mul 27 116) rfl rfl) (Graph.row wf s u 136 182 (.bin .add 180 181) rfl rfl) (Graph.row wf s u 137 183 (.bin .mul 28 142) rfl rfl) (Graph.row wf s u 138 184 (.bin .add 182 183) rfl rfl) (Graph.row wf s u 139 185 (.bin .mul 143 184) rfl rfl) (Graph.row wf s u 140 186 (.bin .mul 26 116) rfl rfl) (Graph.row wf s u 141 187 (.bin .mul 27 100) rfl rfl) (Graph.row wf s u 142 188 (.bin .add 186 187) rfl rfl) (Graph.row wf s u 143 189 (.bin .mul 28 129) rfl rfl) (Graph.row wf s u 144 190 (.bin .add 188 189) rfl rfl) (Graph.row wf s u 145 191 (.bin .mul 143 190) rfl rfl) (Graph.row wf s u 152 198 (.bin .mul 29 97) rfl rfl) (Graph.row wf s u 153 199 (.bin .mul 30 116) rfl rfl) (Graph.row wf s u 154 200 (.bin .add 198 199) rfl rfl) (Graph.row wf s u 155 201 (.bin .mul 31 142) rfl rfl) (Graph.row wf s u 156 202 (.bin .add 200 201) rfl rfl) (Graph.row wf s u 157 203 (.bin .mul 143 202) rfl rfl) (Graph.row wf s u 158 204 (.bin .mul 29 116) rfl rfl) (Graph.row wf s u 159 205 (.bin .mul 30 100) rfl rfl) (Graph.row wf s u 160 206 (.bin .add 204 205) rfl rfl) (Graph.row wf s u 161 207 (.bin .mul 31 129) rfl rfl) (Graph.row wf s u 162 208 (.bin .add 206 207) rfl rfl) (Graph.row wf s u 163 209 (.bin .mul 143 208) rfl rfl) (Graph.row wf s u 164 210 (.bin .mul 29 142) rfl rfl) (Graph.row wf s u 165 211 (.bin .mul 30 129) rfl rfl) (Graph.row wf s u 166 212 (.bin .add 210 211) rfl rfl) (Graph.row wf s u 167 213 (.bin .mul 31 103) rfl rfl) (Graph.row wf s u 168 214 (.bin .add 212 213) rfl rfl) (Graph.row wf s u 169 215 (.bin .mul 143 214) rfl rfl) (Graph.row wf s u 172 218 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 174 220 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (Graph.row wf s u 175 221 (.lit 0x3fc5555555555555 (6004799503160661) 36028797018963968) rfl rfl) (h.get 10 ⟨.ge, 23, 74⟩ rfl) (h.get 11 ⟨.le, 23, 74⟩ rfl) (h.get 12 ⟨.ge, 24, 220⟩ rfl) (h.get 13 ⟨.le, 24, 220⟩ rfl) (h.get 14 ⟨.ge, 25, 218⟩ rfl) (h.get 15 ⟨.le, 25, 218⟩ rfl) (h.get 16 ⟨.ge, 26, 218⟩ rfl) (h.get 17 ⟨.le, 26, 218⟩ rfl) (h.get 18 ⟨.ge, 27, 74⟩ rfl) (h.get 19 ⟨.le, 27, 74⟩ rfl) (h.get 20 ⟨.ge, 28, 220⟩ rfl) (h.get 21 ⟨.le, 28, 220⟩ rfl) (h.get 22 ⟨.ge, 29, 218⟩ rfl) (h.get 23 ⟨.le, 29, 218⟩ rfl) (h.get 24 ⟨.ge, 30, 218⟩ rfl) (h.get 25 ⟨.le, 30, 218⟩ rfl) (h.get 26 ⟨.ge, 31, 74⟩ rfl) (h.get 27 ⟨.le, 31, 74⟩ rfl) (h.get 28 ⟨.ge, 32, 221⟩ rfl) (h.get 29 ⟨.le, 32, 221⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (u0 u1 u5 u6 u7 u8 u9 u10 u11 u12 u13 u15 u16 u17 u18 u19 u22 u23 u26 u27 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x218 x219 x220 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 : ℝ)
    (ex46 : x46 = (u18 - u15))
    (ex47 : x47 = (u5 * x46))
    (ex49 : x49 = (u8 * x48))
    (ex50 : x50 = (x47 + x49))
    (ex52 : x52 = (u11 * x51))
    (ex53 : x53 = (x50 + x52))
    (ex54 : x54 = (u19 - u16))
    (ex55 : x55 = (u22 - u16))
    (ex57 : x57 = (u6 * x54))
    (ex58 : x58 = (u9 * x55))
    (ex59 : x59 = (x57 + x58))
    (ex60 : x60 = (u12 * x56))
    (ex61 : x61 = (x59 + x60))
    (ex63 : x63 = (u23 - u17))
    (ex64 : x64 = (u26 - u17))
    (ex65 : x65 = (u7 * x62))
    (ex66 : x66 = (u10 * x63))
    (ex67 : x67 = (x65 + x66))
    (ex68 : x68 = (u13 * x64))
    (ex69 : x69 = (x67 + x68))
    (ex70 : x70 = (x53 + x53))
    (ex71 : x71 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex72 : x72 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex73 : x73 = (x70 * x72))
    (ex74 : x74 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex75 : x75 = (x73 - x74))
    (ex76 : x76 = (x61 + x61))
    (ex77 : x77 = (x72 * x76))
    (ex78 : x78 = (x77 - x74))
    (ex79 : x79 = (x69 + x69))
    (ex80 : x80 = (x72 * x79))
    (ex81 : x81 = (x80 - x74))
    (ex82 : x82 = (x75 + x78))
    (ex83 : x83 = (x81 + x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex85 : x85 = (x83 * x84))
    (ex88 : x88 = (u0 * x87))
    (ex89 : x89 = (x85 - u27))
    (ex90 : x90 = (u0 * x89))
    (ex91 : x91 = (u1 * x71))
    (ex92 : x92 = (x74 - x91))
    (ex93 : x93 = x92⁻¹)
    (ex94 : x94 = (x90 * x93))
    (ex95 : x95 = (x75 - x85))
    (ex96 : x96 = (x88 * x95))
    (ex97 : x97 = (x94 + x96))
    (ex98 : x98 = (x78 - x85))
    (ex99 : x99 = (x88 * x98))
    (ex100 : x100 = (x94 + x99))
    (ex101 : x101 = (x81 - x85))
    (ex102 : x102 = (x88 * x101))
    (ex103 : x103 = (x94 + x102))
    (ex218 : x218 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex219 : x219 = ((3:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex220 : x220 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x218 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x219 + ((0:ℕ):ℝ)/2^0)
    (g10 : x74 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g12 : x220 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g14 : x218 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g16 : x218 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g18 : x74 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g20 : x220 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g22 : x218 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g24 : x218 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g26 : x74 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (u1 * y0))
    (ey3 : y3 = (y1 - y2))
    (ey4 : y4 = (x97 + x100))
    (ey5 : y5 = (x103 + y4))
    (ey6 : y6 = (y3 * y5))
    (ey7 : y7 = (u18 - u15))
    (ey8 : y8 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9 : y9 = (u22 - u19))
    (ey10 : y10 = (y7 + y9))
    (ey11 : y11 = (u26 - u23))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y12 - y8))
    (ey14 : y14 = (u27 * y8))
    (ey15 : y15 = (y13 - y14))
    (ey16 : y16 = (u0 * y15))
    : y6 = y16 := by
  have bd0 : (1:ℝ) ≤ u13 := by linear_combination g26 - ex74
  have bd1 : u13 ≤ (1:ℝ) := by linear_combination g27 + ex74
  have bd2 : u13 = (1:ℝ) := le_antisymm bd1 bd0
  have bd3 : (-1:ℝ) ≤ u10 := by linear_combination g20 - ex220
  have bd4 : u10 ≤ (-1:ℝ) := by linear_combination g21 + ex220
  have bd5 : u10 = (-1:ℝ) := le_antisymm bd4 bd3
  have bd6 : (0:ℝ) ≤ u7 := by linear_combination g14 - ex218
  have bd7 : u7 ≤ (0:ℝ) := by linear_combination g15 + ex218
  have bd8 : u7 = (0:ℝ) := le_antisymm bd7 bd6
  have bd9 : (0:ℝ) ≤ u12 := by linear_combination g24 - ex218
  have bd10 : u12 ≤ (0:ℝ) := by linear_combination g25 + ex218
  have bd11 : u12 = (0:ℝ) := le_antisymm bd10 bd9
  have bd12 : (1:ℝ) ≤ u9 := by linear_combination g18 - ex74
  have bd13 : u9 ≤ (1:ℝ) := by linear_combination g19 + ex74
  have bd14 : u9 = (1:ℝ) := le_antisymm bd13 bd12
  have bd15 : (-1:ℝ) ≤ u6 := by linear_combination g12 - ex220
  have bd16 : u6 ≤ (-1:ℝ) := by linear_combination g13 + ex220
  have bd17 : u6 = (-1:ℝ) := le_antisymm bd16 bd15
  have bd18 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex218
  have bd19 : u11 ≤ (0:ℝ) := by linear_combination g23 + ex218
  have bd20 : u11 = (0:ℝ) := le_antisymm bd19 bd18
  have bd21 : (0:ℝ) ≤ u8 := by linear_combination g16 - ex218
  have bd22 : u8 ≤ (0:ℝ) := by linear_combination g17 + ex218
  have bd23 : u8 = (0:ℝ) := le_antisymm bd22 bd21
  have bd24 : (1:ℝ) ≤ u5 := by linear_combination g10 - ex74
  have bd25 : u5 ≤ (1:ℝ) := by linear_combination g11 + ex74
  have bd26 : u5 = (1:ℝ) := le_antisymm bd25 bd24
  have bd27 : (1:ℝ) ≤ x74 := by rw [ex74]; norm_num
  have bd28 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex218
  have bd29 : u1 ≤ (3/8:ℝ) := by linear_combination g3 + ex219
  have bd30 : -(3/8:ℝ) ≤ (0:ℝ) := by norm_num
  have bd31 : (3/8:ℝ) ≤ (3/8:ℝ) := by norm_num
  have bd32 : |u1| ≤ (3/8:ℝ) := abs_le.mpr ⟨bd30.trans bd28, bd29.trans bd31⟩
  have bd33 : |x71| ≤ (2:ℝ) := by rw [ex71]; norm_num
  have bd34 : (3/8:ℝ) * (2:ℝ) = (3/4:ℝ) := by norm_num
  have bd35 : |x91| ≤ (3/4:ℝ) := by rw [ex91, abs_mul]; exact (mul_le_mul bd32 bd33 (abs_nonneg _) ((abs_nonneg _).trans bd32)).trans_eq bd34
  have bd36 : (1/4:ℝ) = (1:ℝ) - (3/4:ℝ) := by norm_num
  have bd37 : (1/4:ℝ) ≤ x92 := bd36.trans_le ((sub_le_sub bd27 ((le_abs_self _).trans bd35)).trans_eq ex92.symm)
  have bd38 : 0 < (1/4:ℝ) := by norm_num
  have bd39 : 0 < x92 := lt_of_lt_of_le bd38 bd37
  have bd40 : x92 = 1 - 2*u1 := by norm_num [ex92, ex91, ex74, ex71] <;> ring
  have bd41 : (1 - 2*u1) * x93 = 1 := by rw [← bd40, ex93]; exact mul_inv_cancel₀ bd39.ne'
  norm_num at ex72 ex74 ex84 ey0 ey1 ey8
  linear_combination (-1) * ey16 + (-u0) * ey15 + (u0) * ey14 + (u0 + u0*u27) * ey8 + (-u0) * ey13 + (-u0) * ey12 + (-u0) * ey11 + (-u0) * ey10 + (-u0) * ey9 + (-u0) * ey7 + ey6 + (y3) * ey5 + (y3) * ey4 + (x100 + x103 + x97) * ey3 + (x100 + x103 + x97) * ey1 + (-x100 - x103 - x97) * ey2 + (-u1*x100 - u1*x103 - u1*x97) * ey0 + (1 - 2*u1) * ex103 + (1 - 2*u1) * ex102 + (-2*u1*x88 + x88) * ex101 + (1 - 2*u1) * ex100 + (1 - 2*u1) * ex99 + (-2*u1*x88 + x88) * ex98 + (1 - 2*u1) * ex97 + (1 - 2*u1) * ex96 + (-2*u1*x88 + x88) * ex95 + (3 - 6*u1) * ex94 + (-6*u1*x93 + 3*x93) * ex90 + (-6*u0*u1*x93 + 3*u0*x93) * ex89 + (-2*u1*x75 - 2*u1*x78 - 2*u1*x81 + 6*u1*x85 + x75 + x78 + x81 - 3*x85) * ex88 + (6*u0*u1*x87 - 6*u0*u1*x93 - 3*u0*x87 + 3*u0*x93) * ex85 + (6*u0*u1*x83*x87 - 6*u0*u1*x83*x93 - 3*u0*x83*x87 + 3*u0*x83*x93) * ex84 + (2*u0*u1*x87 - 2*u0*u1*x93 - u0*x87 + u0*x93) * ex83 + (2*u0*u1*x87 - 2*u0*u1*x93 - u0*x87 + u0*x93) * ex82 + (-2*u0*u1*x93 + u0*x93) * ex81 + (6*u0*u1*x93 - 3*u0*x93) * ex74 + (-2*u0*u1*x93 + u0*x93) * ex80 + (-2*u0*u1*x70*x93 - 2*u0*u1*x76*x93 - 2*u0*u1*x79*x93 + u0*x70*x93 + u0*x76*x93 + u0*x79*x93) * ex72 + (-u0*u1*x93 + 1/2*u0*x93) * ex79 + (-2*u0*u1*x93 + u0*x93) * ex78 + (-2*u0*u1*x93 + u0*x93) * ex77 + (-u0*u1*x93 + 1/2*u0*x93) * ex76 + (-2*u0*u1*x93 + u0*x93) * ex75 + (-2*u0*u1*x93 + u0*x93) * ex73 + (-u0*u1*x93 + 1/2*u0*x93) * ex70 + (-2*u0*u1*x93 + u0*x93) * ex69 + (-2*u0*u1*x93 + u0*x93) * ex68 + (-2*u0*u1*x64*x93 + u0*x64*x93) * bd2 + (-2*u0*u1*x93 + u0*x93) * ex67 + (-2*u0*u1*x93 + u0*x93) * ex66 + (-2*u0*u1*x63*x93 + u0*x63*x93) * bd5 + (-2*u0*u1*x93 + u0*x93) * ex65 + (-2*u0*u1*x62*x93 + u0*x62*x93) * bd8 + (-2*u0*u1*x93 + u0*x93) * ex64 + (2*u0*u1*x93 - u0*x93) * ex63 + (-2*u0*u1*x93 + u0*x93) * ex61 + (-2*u0*u1*x93 + u0*x93) * ex60 + (-2*u0*u1*x56*x93 + u0*x56*x93) * bd11 + (-2*u0*u1*x93 + u0*x93) * ex59 + (-2*u0*u1*x93 + u0*x93) * ex58 + (-2*u0*u1*x55*x93 + u0*x55*x93) * bd14 + (-2*u0*u1*x93 + u0*x93) * ex57 + (-2*u0*u1*x54*x93 + u0*x54*x93) * bd17 + (-2*u0*u1*x93 + u0*x93) * ex55 + (2*u0*u1*x93 - u0*x93) * ex54 + (-2*u0*u1*x93 + u0*x93) * ex53 + (-2*u0*u1*x93 + u0*x93) * ex52 + (-2*u0*u1*x51*x93 + u0*x51*x93) * bd20 + (-2*u0*u1*x93 + u0*x93) * ex50 + (-2*u0*u1*x93 + u0*x93) * ex49 + (-2*u0*u1*x48*x93 + u0*x48*x93) * bd23 + (-2*u0*u1*x93 + u0*x93) * ex47 + (-2*u0*u1*x46*x93 + u0*x46*x93) * bd26 + (-2*u0*u1*x93 + u0*x93) * ex46 + (-3*u0 - u0*u15 + u0*u18 - u0*u19 + u0*u22 - u0*u23 + u0*u26 - 3*u0*u27) * bd41

/-- volumetric stress -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((1:ℝ) - ((u 1) * (2:ℝ))) * ((n 2) + ((n 0) + (n 1)))) = ((u 0) * ((((((u 18) - (u 15)) + ((u 22) - (u 19))) + ((u 26) - (u 23))) - (3:ℝ)) - ((u 27) * (3:ℝ))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 1 19 rfl rfl), ← (Graph.input wf s u 0 18 rfl rfl), ← (Graph.input wf s u 18 36 rfl rfl), ← (Graph.input wf s u 15 33 rfl rfl), ← (Graph.input wf s u 22 40 rfl rfl), ← (Graph.input wf s u 19 37 rfl rfl), ← (Graph.input wf s u 26 44 rfl rfl), ← (Graph.input wf s u 23 41 rfl rfl), ← (Graph.input wf s u 27 45 rfl rfl)]
  exact core4 (g.valR s u 18) (g.valR s u 19) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 40) (g.valR s u 41) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 218) (g.valR s u 219) (g.valR s u 220) (2:ℝ) (1:ℝ) _ _ _ _ _ _ (3:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 46 (.bin .sub 36 33) rfl rfl) (Graph.row wf s u 1 47 (.bin .mul 23 46) rfl rfl) (Graph.row wf s u 3 49 (.bin .mul 26 48) rfl rfl) (Graph.row wf s u 4 50 (.bin .add 47 49) rfl rfl) (Graph.row wf s u 6 52 (.bin .mul 29 51) rfl rfl) (Graph.row wf s u 7 53 (.bin .add 50 52) rfl rfl) (Graph.row wf s u 8 54 (.bin .sub 37 34) rfl rfl) (Graph.row wf s u 9 55 (.bin .sub 40 34) rfl rfl) (Graph.row wf s u 11 57 (.bin .mul 24 54) rfl rfl) (Graph.row wf s u 12 58 (.bin .mul 27 55) rfl rfl) (Graph.row wf s u 13 59 (.bin .add 57 58) rfl rfl) (Graph.row wf s u 14 60 (.bin .mul 30 56) rfl rfl) (Graph.row wf s u 15 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s u 17 63 (.bin .sub 41 35) rfl rfl) (Graph.row wf s u 18 64 (.bin .sub 44 35) rfl rfl) (Graph.row wf s u 19 65 (.bin .mul 25 62) rfl rfl) (Graph.row wf s u 20 66 (.bin .mul 28 63) rfl rfl) (Graph.row wf s u 21 67 (.bin .add 65 66) rfl rfl) (Graph.row wf s u 22 68 (.bin .mul 31 64) rfl rfl) (Graph.row wf s u 23 69 (.bin .add 67 68) rfl rfl) (Graph.row wf s u 24 70 (.bin .add 53 53) rfl rfl) (Graph.row wf s u 25 71 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 26 72 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 27 73 (.bin .mul 70 72) rfl rfl) (Graph.row wf s u 28 74 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 29 75 (.bin .sub 73 74) rfl rfl) (Graph.row wf s u 30 76 (.bin .add 61 61) rfl rfl) (Graph.row wf s u 31 77 (.bin .mul 72 76) rfl rfl) (Graph.row wf s u 32 78 (.bin .sub 77 74) rfl rfl) (Graph.row wf s u 33 79 (.bin .add 69 69) rfl rfl) (Graph.row wf s u 34 80 (.bin .mul 72 79) rfl rfl) (Graph.row wf s u 35 81 (.bin .sub 80 74) rfl rfl) (Graph.row wf s u 36 82 (.bin .add 75 78) rfl rfl) (Graph.row wf s u 37 83 (.bin .add 81 82) rfl rfl) (Graph.row wf s u 38 84 (.lit 0x3fd5555555555555 (1) 3) rfl rfl) (Graph.row wf s u 39 85 (.bin .mul 83 84) rfl rfl) (Graph.row wf s u 42 88 (.bin .mul 18 87) rfl rfl) (Graph.row wf s u 43 89 (.bin .sub 85 45) rfl rfl) (Graph.row wf s u 44 90 (.bin .mul 18 89) rfl rfl) (Graph.row wf s u 45 91 (.bin .mul 19 71) rfl rfl) (Graph.row wf s u 46 92 (.bin .sub 74 91) rfl rfl) (Graph.row wf s u 47 93 (.una .rcp 92) rfl rfl) (Graph.row wf s u 48 94 (.bin .mul 90 93) rfl rfl) (Graph.row wf s u 49 95 (.bin .sub 75 85) rfl rfl) (Graph.row wf s u 50 96 (.bin .mul 88 95) rfl rfl) (Graph.row wf s u 51 97 (.bin .add 94 96) rfl rfl) (Graph.row wf s u 52 98 (.bin .sub 78 85) rfl rfl) (Graph.row wf s u 53 99 (.bin .mul 88 98) rfl rfl) (Graph.row wf s u 54 100 (.bin .add 94 99) rfl rfl) (Graph.row wf s u 55 101 (.bin .sub 81 85) rfl rfl) (Graph.row wf s u 56 102 (.bin .mul 88 101) rfl rfl) (Graph.row wf s u 57 103 (.bin .add 94 102) rfl rfl) (Graph.row wf s u 172 218 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 173 219 (.lit 0x3fd8000000000000 (3) 8) rfl rfl) (Graph.row wf s u 174 220 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 2 ⟨.ge, 19, 218⟩ rfl) (h.get 3 ⟨.le, 19, 219⟩ rfl) (h.get 10 ⟨.ge, 23, 74⟩ rfl) (h.get 11 ⟨.le, 23, 74⟩ rfl) (h.get 12 ⟨.ge, 24, 220⟩ rfl) (h.get 13 ⟨.le, 24, 220⟩ rfl) (h.get 14 ⟨.ge, 25, 218⟩ rfl) (h.get 15 ⟨.le, 25, 218⟩ rfl) (h.get 16 ⟨.ge, 26, 218⟩ rfl) (h.get 17 ⟨.le, 26, 218⟩ rfl) (h.get 18 ⟨.ge, 27, 74⟩ rfl) (h.get 19 ⟨.le, 27, 74⟩ rfl) (h.get 20 ⟨.ge, 28, 220⟩ rfl) (h.get 21 ⟨.le, 28, 220⟩ rfl) (h.get 22 ⟨.ge, 29, 218⟩ rfl) (h.get 23 ⟨.le, 29, 218⟩ rfl) (h.get 24 ⟨.ge, 30, 218⟩ rfl) (h.get 25 ⟨.le, 30, 218⟩ rfl) (h.get 26 ⟨.ge, 31, 74⟩ rfl) (h.get 27 ⟨.le, 31, 74⟩ rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (u0 u1 u5 u6 u7 u8 u9 u10 u11 u12 u13 u15 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x216 x219 U0 U1 U5 U6 U7 U8 U9 U10 U11 U12 U13 U15 U16 U17 U18 U19 U20 U21 U22 U23 U24 U25 U26 U27 X46 X47 X48 X49 X50 X51 X52 X53 X54 X55 X56 X57 X58 X59 X60 X61 X62 X63 X64 X65 X66 X67 X68 X69 X70 X71 X72 X73 X74 X75 X76 X77 X78 X79 X80 X81 X82 X83 X84 X85 X86 X87 X88 X89 X90 X91 X92 X93 X94 X95 X96 X97 : ℝ)
    (ex46 : x46 = (u18 - u15))
    (ex47 : x47 = (u5 * x46))
    (ex48 : x48 = (u21 - u15))
    (ex49 : x49 = (u8 * x48))
    (ex50 : x50 = (x47 + x49))
    (ex51 : x51 = (u24 - u15))
    (ex52 : x52 = (u11 * x51))
    (ex53 : x53 = (x50 + x52))
    (ex54 : x54 = (u19 - u16))
    (ex55 : x55 = (u22 - u16))
    (ex56 : x56 = (u25 - u16))
    (ex57 : x57 = (u6 * x54))
    (ex58 : x58 = (u9 * x55))
    (ex59 : x59 = (x57 + x58))
    (ex60 : x60 = (u12 * x56))
    (ex61 : x61 = (x59 + x60))
    (ex62 : x62 = (u20 - u17))
    (ex63 : x63 = (u23 - u17))
    (ex64 : x64 = (u26 - u17))
    (ex65 : x65 = (u7 * x62))
    (ex66 : x66 = (u10 * x63))
    (ex67 : x67 = (x65 + x66))
    (ex68 : x68 = (u13 * x64))
    (ex69 : x69 = (x67 + x68))
    (ex70 : x70 = (x53 + x53))
    (ex71 : x71 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex72 : x72 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex73 : x73 = (x70 * x72))
    (ex74 : x74 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex75 : x75 = (x73 - x74))
    (ex76 : x76 = (x61 + x61))
    (ex77 : x77 = (x72 * x76))
    (ex78 : x78 = (x77 - x74))
    (ex79 : x79 = (x69 + x69))
    (ex80 : x80 = (x72 * x79))
    (ex81 : x81 = (x80 - x74))
    (ex82 : x82 = (x75 + x78))
    (ex83 : x83 = (x81 + x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex85 : x85 = (x83 * x84))
    (ex86 : x86 = (u1 + x74))
    (ex87 : x87 = x86⁻¹)
    (ex88 : x88 = (u0 * x87))
    (ex89 : x89 = (x85 - u27))
    (ex90 : x90 = (u0 * x89))
    (ex91 : x91 = (u1 * x71))
    (ex92 : x92 = (x74 - x91))
    (ex93 : x93 = x92⁻¹)
    (ex94 : x94 = (x90 * x93))
    (ex95 : x95 = (x75 - x85))
    (ex96 : x96 = (x88 * x95))
    (ex97 : x97 = (x94 + x96))
    (ex216 : x216 = ((1073741824:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex219 : x219 = ((3:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x216 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x219 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU5 : U5 = u5)
    (eU6 : U6 = u6)
    (eU7 : U7 = u7)
    (eU8 : U8 = u8)
    (eU9 : U9 = u9)
    (eU10 : U10 = u10)
    (eU11 : U11 = u11)
    (eU12 : U12 = u12)
    (eU13 : U13 = u13)
    (eU15 : U15 = u15)
    (eU16 : U16 = u16)
    (eU17 : U17 = u17)
    (eU18 : U18 = u18)
    (eU19 : U19 = u19)
    (eU20 : U20 = u20)
    (eU21 : U21 = u21)
    (eU22 : U22 = u22)
    (eU23 : U23 = u23)
    (eU24 : U24 = u24)
    (eU25 : U25 = u25)
    (eU26 : U26 = u26)
    (eX46 : X46 = (U18 - U15))
    (eX47 : X47 = (U5 * X46))
    (eX48 : X48 = (U21 - U15))
    (eX49 : X49 = (U8 * X48))
    (eX50 : X50 = (X47 + X49))
    (eX51 : X51 = (U24 - U15))
    (eX52 : X52 = (U11 * X51))
    (eX53 : X53 = (X50 + X52))
    (eX54 : X54 = (U19 - U16))
    (eX55 : X55 = (U22 - U16))
    (eX56 : X56 = (U25 - U16))
    (eX57 : X57 = (U6 * X54))
    (eX58 : X58 = (U9 * X55))
    (eX59 : X59 = (X57 + X58))
    (eX60 : X60 = (U12 * X56))
    (eX61 : X61 = (X59 + X60))
    (eX62 : X62 = (U20 - U17))
    (eX63 : X63 = (U23 - U17))
    (eX64 : X64 = (U26 - U17))
    (eX65 : X65 = (U7 * X62))
    (eX66 : X66 = (U10 * X63))
    (eX67 : X67 = (X65 + X66))
    (eX68 : X68 = (U13 * X64))
    (eX69 : X69 = (X67 + X68))
    (eX70 : X70 = (X53 + X53))
    (eX71 : X71 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX72 : X72 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (eX73 : X73 = (X70 * X72))
    (eX74 : X74 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX75 : X75 = (X73 - X74))
    (eX76 : X76 = (X61 + X61))
    (eX77 : X77 = (X72 * X76))
    (eX78 : X78 = (X77 - X74))
    (eX79 : X79 = (X69 + X69))
    (eX80 : X80 = (X72 * X79))
    (eX81 : X81 = (X80 - X74))
    (eX82 : X82 = (X75 + X78))
    (eX83 : X83 = (X81 + X82))
    (eX84 : X84 = ((1:ℤ):ℝ)/((3:ℕ):ℝ))
    (eX85 : X85 = (X83 * X84))
    (eX86 : X86 = (U1 + X74))
    (eX87 : X87 = X86⁻¹)
    (eX88 : X88 = (U0 * X87))
    (eX89 : X89 = (X85 - U27))
    (eX90 : X90 = (U0 * X89))
    (eX91 : X91 = (U1 * X71))
    (eX92 : X92 = (X74 - X91))
    (eX93 : X93 = X92⁻¹)
    (eX94 : X94 = (X90 * X93))
    (eX95 : X95 = (X75 - X85))
    (eX96 : X96 = (X88 * X95))
    (eX97 : X97 = (X94 + X96))
    (hl : u27 ≤ U27)
    : X97 ≤ x97 := by
  have h0 : (0:ℝ) ≤ -1073741824 + u0 := by linear_combination g0 - ex216
  have h3 : (0:ℝ) ≤ 3/8 - u1 := by linear_combination g3 + ex219
  have h50 : (0:ℝ) ≤ U27 - u27 := by linear_combination hl
  have h51 : X62 = -u17 + u20 := by linear_combination eX62 + eU20 - eU17
  have h52 : X65 = -u17*u7 + u20*u7 := by linear_combination eX65 + (X62)*eU7 + (u7)*h51
  have h53 : X63 = -u17 + u23 := by linear_combination eX63 + eU23 - eU17
  have h54 : X66 = -u10*u17 + u10*u23 := by linear_combination eX66 + (X63)*eU10 + (u10)*h53
  have h55 : X67 = -u10*u17 + u10*u23 - u17*u7 + u20*u7 := by linear_combination eX67 + h52 + h54
  have h56 : X64 = -u17 + u26 := by linear_combination eX64 + eU26 - eU17
  have h57 : X68 = -u13*u17 + u13*u26 := by linear_combination eX68 + (X64)*eU13 + (u13)*h56
  have h58 : X69 = -u10*u17 + u10*u23 - u13*u17 + u13*u26 - u17*u7 + u20*u7 := by linear_combination eX69 + h55 + h57
  have h59 : X79 = -2*u10*u17 + 2*u10*u23 - 2*u13*u17 + 2*u13*u26 - 2*u17*u7 + 2*u20*u7 := by linear_combination eX79 + h58 + h58
  have h60 : X80 = -u10*u17 + u10*u23 - u13*u17 + u13*u26 - u17*u7 + u20*u7 := by linear_combination eX80 + (X79)*eX72 + (1/2)*h59
  have h61 : X81 = -1 - u10*u17 + u10*u23 - u13*u17 + u13*u26 - u17*u7 + u20*u7 := by linear_combination eX81 + h60 - eX74
  have h62 : X46 = -u15 + u18 := by linear_combination eX46 + eU18 - eU15
  have h63 : X47 = -u15*u5 + u18*u5 := by linear_combination eX47 + (X46)*eU5 + (u5)*h62
  have h64 : X48 = -u15 + u21 := by linear_combination eX48 + eU21 - eU15
  have h65 : X49 = -u15*u8 + u21*u8 := by linear_combination eX49 + (X48)*eU8 + (u8)*h64
  have h66 : X50 = -u15*u5 - u15*u8 + u18*u5 + u21*u8 := by linear_combination eX50 + h63 + h65
  have h67 : X51 = -u15 + u24 := by linear_combination eX51 + eU24 - eU15
  have h68 : X52 = -u11*u15 + u11*u24 := by linear_combination eX52 + (X51)*eU11 + (u11)*h67
  have h69 : X53 = -u11*u15 + u11*u24 - u15*u5 - u15*u8 + u18*u5 + u21*u8 := by linear_combination eX53 + h66 + h68
  have h70 : X70 = -2*u11*u15 + 2*u11*u24 - 2*u15*u5 - 2*u15*u8 + 2*u18*u5 + 2*u21*u8 := by linear_combination eX70 + h69 + h69
  have h71 : X73 = -u11*u15 + u11*u24 - u15*u5 - u15*u8 + u18*u5 + u21*u8 := by linear_combination eX73 + (X72)*h70 + (-2*u11*u15 + 2*u11*u24 - 2*u15*u5 - 2*u15*u8 + 2*u18*u5 + 2*u21*u8)*eX72
  have h72 : X75 = -1 - u11*u15 + u11*u24 - u15*u5 - u15*u8 + u18*u5 + u21*u8 := by linear_combination eX75 + h71 - eX74
  have h73 : X54 = -u16 + u19 := by linear_combination eX54 + eU19 - eU16
  have h74 : X57 = -u16*u6 + u19*u6 := by linear_combination eX57 + (X54)*eU6 + (u6)*h73
  have h75 : X55 = -u16 + u22 := by linear_combination eX55 + eU22 - eU16
  have h76 : X58 = -u16*u9 + u22*u9 := by linear_combination eX58 + (X55)*eU9 + (u9)*h75
  have h77 : X59 = -u16*u6 - u16*u9 + u19*u6 + u22*u9 := by linear_combination eX59 + h74 + h76
  have h78 : X56 = -u16 + u25 := by linear_combination eX56 + eU25 - eU16
  have h79 : X60 = -u12*u16 + u12*u25 := by linear_combination eX60 + (X56)*eU12 + (u12)*h78
  have h80 : X61 = -u12*u16 + u12*u25 - u16*u6 - u16*u9 + u19*u6 + u22*u9 := by linear_combination eX61 + h77 + h79
  have h81 : X76 = -2*u12*u16 + 2*u12*u25 - 2*u16*u6 - 2*u16*u9 + 2*u19*u6 + 2*u22*u9 := by linear_combination eX76 + h80 + h80
  have h82 : X77 = -u12*u16 + u12*u25 - u16*u6 - u16*u9 + u19*u6 + u22*u9 := by linear_combination eX77 + (X76)*eX72 + (1/2)*h81
  have h83 : X78 = -1 - u12*u16 + u12*u25 - u16*u6 - u16*u9 + u19*u6 + u22*u9 := by linear_combination eX78 + h82 - eX74
  have h84 : X82 = -2 - u11*u15 + u11*u24 - u12*u16 + u12*u25 - u15*u5 - u15*u8 - u16*u6 - u16*u9 + u18*u5 + u19*u6 + u21*u8 + u22*u9 := by linear_combination eX82 + h72 + h83
  have h85 : X83 = -3 - u10*u17 + u10*u23 - u11*u15 + u11*u24 - u12*u16 + u12*u25 - u13*u17 + u13*u26 - u15*u5 - u15*u8 - u16*u6 - u16*u9 - u17*u7 + u18*u5 + u19*u6 + u20*u7 + u21*u8 + u22*u9 := by linear_combination eX83 + h61 + h84
  have h86 : X85 = -1 - 1/3*u10*u17 + 1/3*u10*u23 - 1/3*u11*u15 + 1/3*u11*u24 - 1/3*u12*u16 + 1/3*u12*u25 - 1/3*u13*u17 + 1/3*u13*u26 - 1/3*u15*u5 - 1/3*u15*u8 - 1/3*u16*u6 - 1/3*u16*u9 - 1/3*u17*u7 + 1/3*u18*u5 + 1/3*u19*u6 + 1/3*u20*u7 + 1/3*u21*u8 + 1/3*u22*u9 := by linear_combination eX85 + (X84)*h85 + (-3 - u10*u17 + u10*u23 - u11*u15 + u11*u24 - u12*u16 + u12*u25 - u13*u17 + u13*u26 - u15*u5 - u15*u8 - u16*u6 - u16*u9 - u17*u7 + u18*u5 + u19*u6 + u20*u7 + u21*u8 + u22*u9)*eX84
  have h87 : X89 = -1 - U27 - 1/3*u10*u17 + 1/3*u10*u23 - 1/3*u11*u15 + 1/3*u11*u24 - 1/3*u12*u16 + 1/3*u12*u25 - 1/3*u13*u17 + 1/3*u13*u26 - 1/3*u15*u5 - 1/3*u15*u8 - 1/3*u16*u6 - 1/3*u16*u9 - 1/3*u17*u7 + 1/3*u18*u5 + 1/3*u19*u6 + 1/3*u20*u7 + 1/3*u21*u8 + 1/3*u22*u9 := by linear_combination eX89 + h86
  have h88 : X90 = -U27*u0 - u0 - 1/3*u0*u10*u17 + 1/3*u0*u10*u23 - 1/3*u0*u11*u15 + 1/3*u0*u11*u24 - 1/3*u0*u12*u16 + 1/3*u0*u12*u25 - 1/3*u0*u13*u17 + 1/3*u0*u13*u26 - 1/3*u0*u15*u5 - 1/3*u0*u15*u8 - 1/3*u0*u16*u6 - 1/3*u0*u16*u9 - 1/3*u0*u17*u7 + 1/3*u0*u18*u5 + 1/3*u0*u19*u6 + 1/3*u0*u20*u7 + 1/3*u0*u21*u8 + 1/3*u0*u22*u9 := by linear_combination eX90 + (X89)*eU0 + (u0)*h87
  have h89 : X91 = 2*u1 := by linear_combination eX91 + (X71)*eU1 + (u1)*eX71
  have h90 : X92 = 1 - 2*u1 := by linear_combination eX92 + eX74 - h89
  have h91 : X94 = -U27*X93*u0 - X93*u0 - 1/3*X93*u0*u10*u17 + 1/3*X93*u0*u10*u23 - 1/3*X93*u0*u11*u15 + 1/3*X93*u0*u11*u24 - 1/3*X93*u0*u12*u16 + 1/3*X93*u0*u12*u25 - 1/3*X93*u0*u13*u17 + 1/3*X93*u0*u13*u26 - 1/3*X93*u0*u15*u5 - 1/3*X93*u0*u15*u8 - 1/3*X93*u0*u16*u6 - 1/3*X93*u0*u16*u9 - 1/3*X93*u0*u17*u7 + 1/3*X93*u0*u18*u5 + 1/3*X93*u0*u19*u6 + 1/3*X93*u0*u20*u7 + 1/3*X93*u0*u21*u8 + 1/3*X93*u0*u22*u9 := by linear_combination eX94 + (X93)*h88
  have h92 : X86 = 1 + u1 := by linear_combination eX86 + eU1 + eX74
  have h93 : X88 = X87*u0 := by linear_combination eX88 + (X87)*eU0
  have h94 : X95 = 1/3*u10*u17 - 1/3*u10*u23 - 2/3*u11*u15 + 2/3*u11*u24 + 1/3*u12*u16 - 1/3*u12*u25 + 1/3*u13*u17 - 1/3*u13*u26 - 2/3*u15*u5 - 2/3*u15*u8 + 1/3*u16*u6 + 1/3*u16*u9 + 1/3*u17*u7 + 2/3*u18*u5 - 1/3*u19*u6 - 1/3*u20*u7 + 2/3*u21*u8 - 1/3*u22*u9 := by linear_combination eX95 + h72 - h86
  have h95 : X96 = 1/3*X87*u0*u10*u17 - 1/3*X87*u0*u10*u23 - 2/3*X87*u0*u11*u15 + 2/3*X87*u0*u11*u24 + 1/3*X87*u0*u12*u16 - 1/3*X87*u0*u12*u25 + 1/3*X87*u0*u13*u17 - 1/3*X87*u0*u13*u26 - 2/3*X87*u0*u15*u5 - 2/3*X87*u0*u15*u8 + 1/3*X87*u0*u16*u6 + 1/3*X87*u0*u16*u9 + 1/3*X87*u0*u17*u7 + 2/3*X87*u0*u18*u5 - 1/3*X87*u0*u19*u6 - 1/3*X87*u0*u20*u7 + 2/3*X87*u0*u21*u8 - 1/3*X87*u0*u22*u9 := by linear_combination eX96 + (X95)*h93 + (X87*u0)*h94
  have h96 : X97 = -U27*X93*u0 + 1/3*X87*u0*u10*u17 - 1/3*X87*u0*u10*u23 - 2/3*X87*u0*u11*u15 + 2/3*X87*u0*u11*u24 + 1/3*X87*u0*u12*u16 - 1/3*X87*u0*u12*u25 + 1/3*X87*u0*u13*u17 - 1/3*X87*u0*u13*u26 - 2/3*X87*u0*u15*u5 - 2/3*X87*u0*u15*u8 + 1/3*X87*u0*u16*u6 + 1/3*X87*u0*u16*u9 + 1/3*X87*u0*u17*u7 + 2/3*X87*u0*u18*u5 - 1/3*X87*u0*u19*u6 - 1/3*X87*u0*u20*u7 + 2/3*X87*u0*u21*u8 - 1/3*X87*u0*u22*u9 - X93*u0 - 1/3*X93*u0*u10*u17 + 1/3*X93*u0*u10*u23 - 1/3*X93*u0*u11*u15 + 1/3*X93*u0*u11*u24 - 1/3*X93*u0*u12*u16 + 1/3*X93*u0*u12*u25 - 1/3*X93*u0*u13*u17 + 1/3*X93*u0*u13*u26 - 1/3*X93*u0*u15*u5 - 1/3*X93*u0*u15*u8 - 1/3*X93*u0*u16*u6 - 1/3*X93*u0*u16*u9 - 1/3*X93*u0*u17*u7 + 1/3*X93*u0*u18*u5 + 1/3*X93*u0*u19*u6 + 1/3*X93*u0*u20*u7 + 1/3*X93*u0*u21*u8 + 1/3*X93*u0*u22*u9 := by linear_combination eX97 + h91 + h95
  have h97 : x65 = -u17*u7 + u20*u7 := by linear_combination ex65 + (u7)*ex62
  have h98 : x66 = -u10*u17 + u10*u23 := by linear_combination ex66 + (u10)*ex63
  have h99 : x67 = -u10*u17 + u10*u23 - u17*u7 + u20*u7 := by linear_combination ex67 + h97 + h98
  have h100 : x68 = -u13*u17 + u13*u26 := by linear_combination ex68 + (u13)*ex64
  have h101 : x69 = -u10*u17 + u10*u23 - u13*u17 + u13*u26 - u17*u7 + u20*u7 := by linear_combination ex69 + h99 + h100
  have h102 : x79 = -2*u10*u17 + 2*u10*u23 - 2*u13*u17 + 2*u13*u26 - 2*u17*u7 + 2*u20*u7 := by linear_combination ex79 + h101 + h101
  have h103 : x80 = -u10*u17 + u10*u23 - u13*u17 + u13*u26 - u17*u7 + u20*u7 := by linear_combination ex80 + (x79)*ex72 + (1/2)*h102
  have h104 : x81 = -1 - u10*u17 + u10*u23 - u13*u17 + u13*u26 - u17*u7 + u20*u7 := by linear_combination ex81 + h103 - ex74
  have h105 : x47 = -u15*u5 + u18*u5 := by linear_combination ex47 + (u5)*ex46
  have h106 : x49 = -u15*u8 + u21*u8 := by linear_combination ex49 + (u8)*ex48
  have h107 : x50 = -u15*u5 - u15*u8 + u18*u5 + u21*u8 := by linear_combination ex50 + h105 + h106
  have h108 : x52 = -u11*u15 + u11*u24 := by linear_combination ex52 + (u11)*ex51
  have h109 : x53 = -u11*u15 + u11*u24 - u15*u5 - u15*u8 + u18*u5 + u21*u8 := by linear_combination ex53 + h107 + h108
  have h110 : x70 = -2*u11*u15 + 2*u11*u24 - 2*u15*u5 - 2*u15*u8 + 2*u18*u5 + 2*u21*u8 := by linear_combination ex70 + h109 + h109
  have h111 : x73 = -u11*u15 + u11*u24 - u15*u5 - u15*u8 + u18*u5 + u21*u8 := by linear_combination ex73 + (x72)*h110 + (-2*u11*u15 + 2*u11*u24 - 2*u15*u5 - 2*u15*u8 + 2*u18*u5 + 2*u21*u8)*ex72
  have h112 : x75 = -1 - u11*u15 + u11*u24 - u15*u5 - u15*u8 + u18*u5 + u21*u8 := by linear_combination ex75 + h111 - ex74
  have h113 : x57 = -u16*u6 + u19*u6 := by linear_combination ex57 + (u6)*ex54
  have h114 : x58 = -u16*u9 + u22*u9 := by linear_combination ex58 + (u9)*ex55
  have h115 : x59 = -u16*u6 - u16*u9 + u19*u6 + u22*u9 := by linear_combination ex59 + h113 + h114
  have h116 : x60 = -u12*u16 + u12*u25 := by linear_combination ex60 + (u12)*ex56
  have h117 : x61 = -u12*u16 + u12*u25 - u16*u6 - u16*u9 + u19*u6 + u22*u9 := by linear_combination ex61 + h115 + h116
  have h118 : x76 = -2*u12*u16 + 2*u12*u25 - 2*u16*u6 - 2*u16*u9 + 2*u19*u6 + 2*u22*u9 := by linear_combination ex76 + h117 + h117
  have h119 : x77 = -u12*u16 + u12*u25 - u16*u6 - u16*u9 + u19*u6 + u22*u9 := by linear_combination ex77 + (x76)*ex72 + (1/2)*h118
  have h120 : x78 = -1 - u12*u16 + u12*u25 - u16*u6 - u16*u9 + u19*u6 + u22*u9 := by linear_combination ex78 + h119 - ex74
  have h121 : x82 = -2 - u11*u15 + u11*u24 - u12*u16 + u12*u25 - u15*u5 - u15*u8 - u16*u6 - u16*u9 + u18*u5 + u19*u6 + u21*u8 + u22*u9 := by linear_combination ex82 + h112 + h120
  have h122 : x83 = -3 - u10*u17 + u10*u23 - u11*u15 + u11*u24 - u12*u16 + u12*u25 - u13*u17 + u13*u26 - u15*u5 - u15*u8 - u16*u6 - u16*u9 - u17*u7 + u18*u5 + u19*u6 + u20*u7 + u21*u8 + u22*u9 := by linear_combination ex83 + h104 + h121
  have h123 : x85 = -1 - 1/3*u10*u17 + 1/3*u10*u23 - 1/3*u11*u15 + 1/3*u11*u24 - 1/3*u12*u16 + 1/3*u12*u25 - 1/3*u13*u17 + 1/3*u13*u26 - 1/3*u15*u5 - 1/3*u15*u8 - 1/3*u16*u6 - 1/3*u16*u9 - 1/3*u17*u7 + 1/3*u18*u5 + 1/3*u19*u6 + 1/3*u20*u7 + 1/3*u21*u8 + 1/3*u22*u9 := by linear_combination ex85 + (x84)*h122 + (-3 - u10*u17 + u10*u23 - u11*u15 + u11*u24 - u12*u16 + u12*u25 - u13*u17 + u13*u26 - u15*u5 - u15*u8 - u16*u6 - u16*u9 - u17*u7 + u18*u5 + u19*u6 + u20*u7 + u21*u8 + u22*u9)*ex84
  have h124 : x89 = -1 - 1/3*u10*u17 + 1/3*u10*u23 - 1/3*u11*u15 + 1/3*u11*u24 - 1/3*u12*u16 + 1/3*u12*u25 - 1/3*u13*u17 + 1/3*u13*u26 - 1/3*u15*u5 - 1/3*u15*u8 - 1/3*u16*u6 - 1/3*u16*u9 - 1/3*u17*u7 + 1/3*u18*u5 + 1/3*u19*u6 + 1/3*u20*u7 + 1/3*u21*u8 + 1/3*u22*u9 - u27 := by linear_combination ex89 + h123
  have h125 : x90 = -u0 - 1/3*u0*u10*u17 + 1/3*u0*u10*u23 - 1/3*u0*u11*u15 + 1/3*u0*u11*u24 - 1/3*u0*u12*u16 + 1/3*u0*u12*u25 - 1/3*u0*u13*u17 + 1/3*u0*u13*u26 - 1/3*u0*u15*u5 - 1/3*u0*u15*u8 - 1/3*u0*u16*u6 - 1/3*u0*u16*u9 - 1/3*u0*u17*u7 + 1/3*u0*u18*u5 + 1/3*u0*u19*u6 + 1/3*u0*u20*u7 + 1/3*u0*u21*u8 + 1/3*u0*u22*u9 - u0*u27 := by linear_combination ex90 + (u0)*h124
  have h126 : x91 = 2*u1 := by linear_combination ex91 + (u1)*ex71
  have h127 : x92 = 1 - 2*u1 := by linear_combination ex92 + ex74 - h126
  have h128 : x92 = X92 := by linear_combination h127 - h90
  have h129 : x93 = X93 := ex93.trans ((congrArg Inv.inv h128).trans eX93.symm)
  have h130 : x94 = -X93*u0 - 1/3*X93*u0*u10*u17 + 1/3*X93*u0*u10*u23 - 1/3*X93*u0*u11*u15 + 1/3*X93*u0*u11*u24 - 1/3*X93*u0*u12*u16 + 1/3*X93*u0*u12*u25 - 1/3*X93*u0*u13*u17 + 1/3*X93*u0*u13*u26 - 1/3*X93*u0*u15*u5 - 1/3*X93*u0*u15*u8 - 1/3*X93*u0*u16*u6 - 1/3*X93*u0*u16*u9 - 1/3*X93*u0*u17*u7 + 1/3*X93*u0*u18*u5 + 1/3*X93*u0*u19*u6 + 1/3*X93*u0*u20*u7 + 1/3*X93*u0*u21*u8 + 1/3*X93*u0*u22*u9 - X93*u0*u27 := by linear_combination ex94 + (x93)*h125 + (-u0 - 1/3*u0*u10*u17 + 1/3*u0*u10*u23 - 1/3*u0*u11*u15 + 1/3*u0*u11*u24 - 1/3*u0*u12*u16 + 1/3*u0*u12*u25 - 1/3*u0*u13*u17 + 1/3*u0*u13*u26 - 1/3*u0*u15*u5 - 1/3*u0*u15*u8 - 1/3*u0*u16*u6 - 1/3*u0*u16*u9 - 1/3*u0*u17*u7 + 1/3*u0*u18*u5 + 1/3*u0*u19*u6 + 1/3*u0*u20*u7 + 1/3*u0*u21*u8 + 1/3*u0*u22*u9 - u0*u27)*h129
  have h131 : x86 = 1 + u1 := by linear_combination ex86 + ex74
  have h132 : x86 = X86 := by linear_combination h131 - h92
  have h133 : x87 = X87 := ex87.trans ((congrArg Inv.inv h132).trans eX87.symm)
  have h134 : x88 = X87*u0 := by linear_combination ex88 + (u0)*h133
  have h135 : x95 = 1/3*u10*u17 - 1/3*u10*u23 - 2/3*u11*u15 + 2/3*u11*u24 + 1/3*u12*u16 - 1/3*u12*u25 + 1/3*u13*u17 - 1/3*u13*u26 - 2/3*u15*u5 - 2/3*u15*u8 + 1/3*u16*u6 + 1/3*u16*u9 + 1/3*u17*u7 + 2/3*u18*u5 - 1/3*u19*u6 - 1/3*u20*u7 + 2/3*u21*u8 - 1/3*u22*u9 := by linear_combination ex95 + h112 - h123
  have h136 : x96 = 1/3*X87*u0*u10*u17 - 1/3*X87*u0*u10*u23 - 2/3*X87*u0*u11*u15 + 2/3*X87*u0*u11*u24 + 1/3*X87*u0*u12*u16 - 1/3*X87*u0*u12*u25 + 1/3*X87*u0*u13*u17 - 1/3*X87*u0*u13*u26 - 2/3*X87*u0*u15*u5 - 2/3*X87*u0*u15*u8 + 1/3*X87*u0*u16*u6 + 1/3*X87*u0*u16*u9 + 1/3*X87*u0*u17*u7 + 2/3*X87*u0*u18*u5 - 1/3*X87*u0*u19*u6 - 1/3*X87*u0*u20*u7 + 2/3*X87*u0*u21*u8 - 1/3*X87*u0*u22*u9 := by linear_combination ex96 + (x95)*h134 + (X87*u0)*h135
  have h137 : x97 = 1/3*X87*u0*u10*u17 - 1/3*X87*u0*u10*u23 - 2/3*X87*u0*u11*u15 + 2/3*X87*u0*u11*u24 + 1/3*X87*u0*u12*u16 - 1/3*X87*u0*u12*u25 + 1/3*X87*u0*u13*u17 - 1/3*X87*u0*u13*u26 - 2/3*X87*u0*u15*u5 - 2/3*X87*u0*u15*u8 + 1/3*X87*u0*u16*u6 + 1/3*X87*u0*u16*u9 + 1/3*X87*u0*u17*u7 + 2/3*X87*u0*u18*u5 - 1/3*X87*u0*u19*u6 - 1/3*X87*u0*u20*u7 + 2/3*X87*u0*u21*u8 - 1/3*X87*u0*u22*u9 - X93*u0 - 1/3*X93*u0*u10*u17 + 1/3*X93*u0*u10*u23 - 1/3*X93*u0*u11*u15 + 1/3*X93*u0*u11*u24 - 1/3*X93*u0*u12*u16 + 1/3*X93*u0*u12*u25 - 1/3*X93*u0*u13*u17 + 1/3*X93*u0*u13*u26 - 1/3*X93*u0*u15*u5 - 1/3*X93*u0*u15*u8 - 1/3*X93*u0*u16*u6 - 1/3*X93*u0*u16*u9 - 1/3*X93*u0*u17*u7 + 1/3*X93*u0*u18*u5 + 1/3*X93*u0*u19*u6 + 1/3*X93*u0*u20*u7 + 1/3*X93*u0*u21*u8 + 1/3*X93*u0*u22*u9 - X93*u0*u27 := by linear_combination ex97 + h130 + h136
  have h139 : (0:ℝ) < 1 - 2*u1 := by linear_combination 2*h3
  have h140 : (0:ℝ) < X92 := by linear_combination h139 - h90
  have h142 : (0:ℝ) < u0 := by linear_combination h0
  have h143 : (1 - 2*u1)*X93 = 1 := by linear_combination (rcp_rel eX93 h140.ne') + (-X93)*h90
  have h144 : (0:ℝ) ≤ U27*u0 - u0*u27 := by linear_combination (mul_nonneg h142.le h50)
  have h145 : (0:ℝ) ≤ U27*X93*u0 - X93*u0*u27 := nonneg_of_mul (pow_pos h139 1) (by linear_combination h144 + (-((U27*u0 - u0*u27)*(1 - 2*u1)^(0:ℕ)*(((1 - 2*u1)*X93)^(0:ℕ))))*h143)
  have h146 : X97 ≤ x97 := by linear_combination h145 + h96 - h137
  exact h146

/-- xx stress with free strain -/
def Fact5 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 27 → u' i = u i) → u 27 ≤ u' 27 → (n' 0) ≤ (n 0)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact5 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact5
  intro hs hu le
  exact core5 (g.valR s u 18) (g.valR s u 19) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 216) (g.valR s u 219) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (g.valR s' u' 47) (g.valR s' u' 48) (g.valR s' u' 49) (g.valR s' u' 50) (g.valR s' u' 51) (g.valR s' u' 52) (g.valR s' u' 53) (g.valR s' u' 54) (g.valR s' u' 55) (g.valR s' u' 56) (g.valR s' u' 57) (g.valR s' u' 58) (g.valR s' u' 59) (g.valR s' u' 60) (g.valR s' u' 61) (g.valR s' u' 62) (g.valR s' u' 63) (g.valR s' u' 64) (g.valR s' u' 65) (g.valR s' u' 66) (g.valR s' u' 67) (g.valR s' u' 68) (g.valR s' u' 69) (g.valR s' u' 70) (g.valR s' u' 71) (g.valR s' u' 72) (g.valR s' u' 73) (g.valR s' u' 74) (g.valR s' u' 75) (g.valR s' u' 76) (g.valR s' u' 77) (g.valR s' u' 78) (g.valR s' u' 79) (g.valR s' u' 80) (g.valR s' u' 81) (g.valR s' u' 82) (g.valR s' u' 83) (g.valR s' u' 84) (g.valR s' u' 85) (g.valR s' u' 86) (g.valR s' u' 87) (g.valR s' u' 88) (g.valR s' u' 89) (g.valR s' u' 90) (g.valR s' u' 91) (g.valR s' u' 92) (g.valR s' u' 93) (g.valR s' u' 94) (g.valR s' u' 95) (g.valR s' u' 96) (g.valR s' u' 97) (Graph.row wf s u 0 46 (.bin .sub 36 33) rfl rfl) (Graph.row wf s u 1 47 (.bin .mul 23 46) rfl rfl) (Graph.row wf s u 2 48 (.bin .sub 39 33) rfl rfl) (Graph.row wf s u 3 49 (.bin .mul 26 48) rfl rfl) (Graph.row wf s u 4 50 (.bin .add 47 49) rfl rfl) (Graph.row wf s u 5 51 (.bin .sub 42 33) rfl rfl) (Graph.row wf s u 6 52 (.bin .mul 29 51) rfl rfl) (Graph.row wf s u 7 53 (.bin .add 50 52) rfl rfl) (Graph.row wf s u 8 54 (.bin .sub 37 34) rfl rfl) (Graph.row wf s u 9 55 (.bin .sub 40 34) rfl rfl) (Graph.row wf s u 10 56 (.bin .sub 43 34) rfl rfl) (Graph.row wf s u 11 57 (.bin .mul 24 54) rfl rfl) (Graph.row wf s u 12 58 (.bin .mul 27 55) rfl rfl) (Graph.row wf s u 13 59 (.bin .add 57 58) rfl rfl) (Graph.row wf s u 14 60 (.bin .mul 30 56) rfl rfl) (Graph.row wf s u 15 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s u 16 62 (.bin .sub 38 35) rfl rfl) (Graph.row wf s u 17 63 (.bin .sub 41 35) rfl rfl) (Graph.row wf s u 18 64 (.bin .sub 44 35) rfl rfl) (Graph.row wf s u 19 65 (.bin .mul 25 62) rfl rfl) (Graph.row wf s u 20 66 (.bin .mul 28 63) rfl rfl) (Graph.row wf s u 21 67 (.bin .add 65 66) rfl rfl) (Graph.row wf s u 22 68 (.bin .mul 31 64) rfl rfl) (Graph.row wf s u 23 69 (.bin .add 67 68) rfl rfl) (Graph.row wf s u 24 70 (.bin .add 53 53) rfl rfl) (Graph.row wf s u 25 71 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 26 72 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 27 73 (.bin .mul 70 72) rfl rfl) (Graph.row wf s u 28 74 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 29 75 (.bin .sub 73 74) rfl rfl) (Graph.row wf s u 30 76 (.bin .add 61 61) rfl rfl) (Graph.row wf s u 31 77 (.bin .mul 72 76) rfl rfl) (Graph.row wf s u 32 78 (.bin .sub 77 74) rfl rfl) (Graph.row wf s u 33 79 (.bin .add 69 69) rfl rfl) (Graph.row wf s u 34 80 (.bin .mul 72 79) rfl rfl) (Graph.row wf s u 35 81 (.bin .sub 80 74) rfl rfl) (Graph.row wf s u 36 82 (.bin .add 75 78) rfl rfl) (Graph.row wf s u 37 83 (.bin .add 81 82) rfl rfl) (Graph.row wf s u 38 84 (.lit 0x3fd5555555555555 (1) 3) rfl rfl) (Graph.row wf s u 39 85 (.bin .mul 83 84) rfl rfl) (Graph.row wf s u 40 86 (.bin .add 19 74) rfl rfl) (Graph.row wf s u 41 87 (.una .rcp 86) rfl rfl) (Graph.row wf s u 42 88 (.bin .mul 18 87) rfl rfl) (Graph.row wf s u 43 89 (.bin .sub 85 45) rfl rfl) (Graph.row wf s u 44 90 (.bin .mul 18 89) rfl rfl) (Graph.row wf s u 45 91 (.bin .mul 19 71) rfl rfl) (Graph.row wf s u 46 92 (.bin .sub 74 91) rfl rfl) (Graph.row wf s u 47 93 (.una .rcp 92) rfl rfl) (Graph.row wf s u 48 94 (.bin .mul 90 93) rfl rfl) (Graph.row wf s u 49 95 (.bin .sub 75 85) rfl rfl) (Graph.row wf s u 50 96 (.bin .mul 88 95) rfl rfl) (Graph.row wf s u 51 97 (.bin .add 94 96) rfl rfl) (Graph.row wf s u 170 216 (.lit 0x41d0000000000000 (1073741824) 1) rfl rfl) (Graph.row wf s u 173 219 (.lit 0x3fd8000000000000 (3) 8) rfl rfl) (h.get 0 ⟨.ge, 18, 216⟩ rfl) (h.get 3 ⟨.le, 19, 219⟩ rfl) ((Graph.input wf s' u' 0 18 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 18 rfl rfl).symm)) ((Graph.input wf s' u' 1 19 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 19 rfl rfl).symm)) ((Graph.input wf s' u' 5 23 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 23 rfl rfl).symm)) ((Graph.input wf s' u' 6 24 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 24 rfl rfl).symm)) ((Graph.input wf s' u' 7 25 rfl rfl).trans ((hu 7 (by decide)).trans (Graph.input wf s u 7 25 rfl rfl).symm)) ((Graph.input wf s' u' 8 26 rfl rfl).trans ((hu 8 (by decide)).trans (Graph.input wf s u 8 26 rfl rfl).symm)) ((Graph.input wf s' u' 9 27 rfl rfl).trans ((hu 9 (by decide)).trans (Graph.input wf s u 9 27 rfl rfl).symm)) ((Graph.input wf s' u' 10 28 rfl rfl).trans ((hu 10 (by decide)).trans (Graph.input wf s u 10 28 rfl rfl).symm)) ((Graph.input wf s' u' 11 29 rfl rfl).trans ((hu 11 (by decide)).trans (Graph.input wf s u 11 29 rfl rfl).symm)) ((Graph.input wf s' u' 12 30 rfl rfl).trans ((hu 12 (by decide)).trans (Graph.input wf s u 12 30 rfl rfl).symm)) ((Graph.input wf s' u' 13 31 rfl rfl).trans ((hu 13 (by decide)).trans (Graph.input wf s u 13 31 rfl rfl).symm)) ((Graph.input wf s' u' 15 33 rfl rfl).trans ((hu 15 (by decide)).trans (Graph.input wf s u 15 33 rfl rfl).symm)) ((Graph.input wf s' u' 16 34 rfl rfl).trans ((hu 16 (by decide)).trans (Graph.input wf s u 16 34 rfl rfl).symm)) ((Graph.input wf s' u' 17 35 rfl rfl).trans ((hu 17 (by decide)).trans (Graph.input wf s u 17 35 rfl rfl).symm)) ((Graph.input wf s' u' 18 36 rfl rfl).trans ((hu 18 (by decide)).trans (Graph.input wf s u 18 36 rfl rfl).symm)) ((Graph.input wf s' u' 19 37 rfl rfl).trans ((hu 19 (by decide)).trans (Graph.input wf s u 19 37 rfl rfl).symm)) ((Graph.input wf s' u' 20 38 rfl rfl).trans ((hu 20 (by decide)).trans (Graph.input wf s u 20 38 rfl rfl).symm)) ((Graph.input wf s' u' 21 39 rfl rfl).trans ((hu 21 (by decide)).trans (Graph.input wf s u 21 39 rfl rfl).symm)) ((Graph.input wf s' u' 22 40 rfl rfl).trans ((hu 22 (by decide)).trans (Graph.input wf s u 22 40 rfl rfl).symm)) ((Graph.input wf s' u' 23 41 rfl rfl).trans ((hu 23 (by decide)).trans (Graph.input wf s u 23 41 rfl rfl).symm)) ((Graph.input wf s' u' 24 42 rfl rfl).trans ((hu 24 (by decide)).trans (Graph.input wf s u 24 42 rfl rfl).symm)) ((Graph.input wf s' u' 25 43 rfl rfl).trans ((hu 25 (by decide)).trans (Graph.input wf s u 25 43 rfl rfl).symm)) ((Graph.input wf s' u' 26 44 rfl rfl).trans ((hu 26 (by decide)).trans (Graph.input wf s u 26 44 rfl rfl).symm)) (Graph.row wf s' u' 0 46 (.bin .sub 36 33) rfl rfl) (Graph.row wf s' u' 1 47 (.bin .mul 23 46) rfl rfl) (Graph.row wf s' u' 2 48 (.bin .sub 39 33) rfl rfl) (Graph.row wf s' u' 3 49 (.bin .mul 26 48) rfl rfl) (Graph.row wf s' u' 4 50 (.bin .add 47 49) rfl rfl) (Graph.row wf s' u' 5 51 (.bin .sub 42 33) rfl rfl) (Graph.row wf s' u' 6 52 (.bin .mul 29 51) rfl rfl) (Graph.row wf s' u' 7 53 (.bin .add 50 52) rfl rfl) (Graph.row wf s' u' 8 54 (.bin .sub 37 34) rfl rfl) (Graph.row wf s' u' 9 55 (.bin .sub 40 34) rfl rfl) (Graph.row wf s' u' 10 56 (.bin .sub 43 34) rfl rfl) (Graph.row wf s' u' 11 57 (.bin .mul 24 54) rfl rfl) (Graph.row wf s' u' 12 58 (.bin .mul 27 55) rfl rfl) (Graph.row wf s' u' 13 59 (.bin .add 57 58) rfl rfl) (Graph.row wf s' u' 14 60 (.bin .mul 30 56) rfl rfl) (Graph.row wf s' u' 15 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s' u' 16 62 (.bin .sub 38 35) rfl rfl) (Graph.row wf s' u' 17 63 (.bin .sub 41 35) rfl rfl) (Graph.row wf s' u' 18 64 (.bin .sub 44 35) rfl rfl) (Graph.row wf s' u' 19 65 (.bin .mul 25 62) rfl rfl) (Graph.row wf s' u' 20 66 (.bin .mul 28 63) rfl rfl) (Graph.row wf s' u' 21 67 (.bin .add 65 66) rfl rfl) (Graph.row wf s' u' 22 68 (.bin .mul 31 64) rfl rfl) (Graph.row wf s' u' 23 69 (.bin .add 67 68) rfl rfl) (Graph.row wf s' u' 24 70 (.bin .add 53 53) rfl rfl) (Graph.row wf s' u' 25 71 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 26 72 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s' u' 27 73 (.bin .mul 70 72) rfl rfl) (Graph.row wf s' u' 28 74 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s' u' 29 75 (.bin .sub 73 74) rfl rfl) (Graph.row wf s' u' 30 76 (.bin .add 61 61) rfl rfl) (Graph.row wf s' u' 31 77 (.bin .mul 72 76) rfl rfl) (Graph.row wf s' u' 32 78 (.bin .sub 77 74) rfl rfl) (Graph.row wf s' u' 33 79 (.bin .add 69 69) rfl rfl) (Graph.row wf s' u' 34 80 (.bin .mul 72 79) rfl rfl) (Graph.row wf s' u' 35 81 (.bin .sub 80 74) rfl rfl) (Graph.row wf s' u' 36 82 (.bin .add 75 78) rfl rfl) (Graph.row wf s' u' 37 83 (.bin .add 81 82) rfl rfl) (Graph.row wf s' u' 38 84 (.lit 0x3fd5555555555555 (1) 3) rfl rfl) (Graph.row wf s' u' 39 85 (.bin .mul 83 84) rfl rfl) (Graph.row wf s' u' 40 86 (.bin .add 19 74) rfl rfl) (Graph.row wf s' u' 41 87 (.una .rcp 86) rfl rfl) (Graph.row wf s' u' 42 88 (.bin .mul 18 87) rfl rfl) (Graph.row wf s' u' 43 89 (.bin .sub 85 45) rfl rfl) (Graph.row wf s' u' 44 90 (.bin .mul 18 89) rfl rfl) (Graph.row wf s' u' 45 91 (.bin .mul 19 71) rfl rfl) (Graph.row wf s' u' 46 92 (.bin .sub 74 91) rfl rfl) (Graph.row wf s' u' 47 93 (.una .rcp 92) rfl rfl) (Graph.row wf s' u' 48 94 (.bin .mul 90 93) rfl rfl) (Graph.row wf s' u' 49 95 (.bin .sub 75 85) rfl rfl) (Graph.row wf s' u' 50 96 (.bin .mul 88 95) rfl rfl) (Graph.row wf s' u' 51 97 (.bin .add 94 96) rfl rfl) ((Graph.input wf s u 27 45 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 27 45 rfl rfl).symm))

theorem core6 (u0 u1 u5 u6 u8 u9 u11 u12 u15 u16 u18 u19 u21 x46 x48 x51 x54 x55 x56 x72 x74 x86 x87 x88 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x218 x220 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex46 : x46 = (u18 - u15))
    (ex48 : x48 = (u21 - u15))
    (ex54 : x54 = (u19 - u16))
    (ex72 : x72 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex74 : x74 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex86 : x86 = (u1 + x74))
    (ex87 : x87 = x86⁻¹)
    (ex88 : x88 = (u0 * x87))
    (ex104 : x104 = (u6 * x46))
    (ex105 : x105 = (u9 * x48))
    (ex106 : x106 = (x104 + x105))
    (ex107 : x107 = (u12 * x51))
    (ex108 : x108 = (x106 + x107))
    (ex109 : x109 = (u5 * x54))
    (ex110 : x110 = (u8 * x55))
    (ex111 : x111 = (x109 + x110))
    (ex112 : x112 = (u11 * x56))
    (ex113 : x113 = (x111 + x112))
    (ex114 : x114 = (x108 + x113))
    (ex115 : x115 = (x72 * x114))
    (ex116 : x116 = (x88 * x115))
    (ex218 : x218 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex220 : x220 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x218 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x74 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g12 : x220 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g16 : x218 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g18 : x74 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g22 : x218 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g24 : x218 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (u1 + y1))
    (ey3 : y3 = (y0 * y2))
    (ey4 : y4 = (x116 * y3))
    (ey5 : y5 = (u19 - u16))
    (ey6 : y6 = (u21 - u18))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (u0 * y7))
    : y4 = y8 := by
  have bd0 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex218
  have bd1 : u11 ≤ (0:ℝ) := by linear_combination g23 + ex218
  have bd2 : u11 = (0:ℝ) := le_antisymm bd1 bd0
  have bd3 : (0:ℝ) ≤ u8 := by linear_combination g16 - ex218
  have bd4 : u8 ≤ (0:ℝ) := by linear_combination g17 + ex218
  have bd5 : u8 = (0:ℝ) := le_antisymm bd4 bd3
  have bd6 : (1:ℝ) ≤ u5 := by linear_combination g10 - ex74
  have bd7 : u5 ≤ (1:ℝ) := by linear_combination g11 + ex74
  have bd8 : u5 = (1:ℝ) := le_antisymm bd7 bd6
  have bd9 : (0:ℝ) ≤ u12 := by linear_combination g24 - ex218
  have bd10 : u12 ≤ (0:ℝ) := by linear_combination g25 + ex218
  have bd11 : u12 = (0:ℝ) := le_antisymm bd10 bd9
  have bd12 : (1:ℝ) ≤ u9 := by linear_combination g18 - ex74
  have bd13 : u9 ≤ (1:ℝ) := by linear_combination g19 + ex74
  have bd14 : u9 = (1:ℝ) := le_antisymm bd13 bd12
  have bd15 : (-1:ℝ) ≤ u6 := by linear_combination g12 - ex220
  have bd16 : u6 ≤ (-1:ℝ) := by linear_combination g13 + ex220
  have bd17 : u6 = (-1:ℝ) := le_antisymm bd16 bd15
  have bd18 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex218
  have bd19 : (1:ℝ) ≤ x74 := by rw [ex74]; norm_num
  have bd20 : (1:ℝ) = (0:ℝ) + (1:ℝ) := by norm_num
  have bd21 : (1:ℝ) ≤ x86 := bd20.trans_le ((add_le_add bd18 bd19).trans_eq ex86.symm)
  have bd22 : 0 < (1:ℝ) := by norm_num
  have bd23 : 0 < x86 := lt_of_lt_of_le bd22 bd21
  have bd24 : x86 = 1 + u1 := by norm_num [ex86, ex74] <;> ring
  have bd25 : (1 + u1) * x87 = 1 := by rw [← bd24, ex87]; exact mul_inv_cancel₀ bd23.ne'
  norm_num at ex72 ey0 ey1
  linear_combination (-1) * ey8 + (-u0) * ey7 + (-u0) * ey6 + (-u0) * ey5 + ey4 + (x116) * ey3 + (x116*y2) * ey0 + (2*x116) * ey2 + (2*x116) * ey1 + (2 + 2*u1) * ex116 + (2*u1*x88 + 2*x88) * ex115 + (2*u1*x114*x88 + 2*x114*x88) * ex72 + (u1*x88 + x88) * ex114 + (u1*x88 + x88) * ex113 + (u1*x88 + x88) * ex112 + (u1*x56*x88 + x56*x88) * bd2 + (u1*x88 + x88) * ex111 + (u1*x88 + x88) * ex110 + (u1*x55*x88 + x55*x88) * bd5 + (u1*x88 + x88) * ex109 + (u1*x54*x88 + x54*x88) * bd8 + (u1*x88 + x88) * ex108 + (u1*x88 + x88) * ex107 + (u1*x51*x88 + x51*x88) * bd11 + (u1*x88 + x88) * ex106 + (u1*x88 + x88) * ex105 + (u1*x48*x88 + x48*x88) * bd14 + (u1*x88 + x88) * ex104 + (u1*x46*x88 + x46*x88) * bd17 + (-u1*x46 + u1*x48 + u1*x54 - x46 + x48 + x54) * ex88 + (u0*u1*x87 + u0*x87) * ex54 + (u0*u1*x87 + u0*x87) * ex48 + (-u0*u1*x87 - u0*x87) * ex46 + (-u0*u16 - u0*u18 + u0*u19 + u0*u21) * bd25

/-- xy tensor shear -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((n 3) * ((2:ℝ) * ((u 1) + (1:ℝ)))) = ((u 0) * (((u 19) - (u 16)) + ((u 21) - (u 18))))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 1 19 rfl rfl), ← (Graph.input wf s u 0 18 rfl rfl), ← (Graph.input wf s u 19 37 rfl rfl), ← (Graph.input wf s u 16 34 rfl rfl), ← (Graph.input wf s u 21 39 rfl rfl), ← (Graph.input wf s u 18 36 rfl rfl)]
  exact core6 (g.valR s u 18) (g.valR s u 19) (g.valR s u 23) (g.valR s u 24) (g.valR s u 26) (g.valR s u 27) (g.valR s u 29) (g.valR s u 30) (g.valR s u 33) (g.valR s u 34) (g.valR s u 36) (g.valR s u 37) (g.valR s u 39) (g.valR s u 46) (g.valR s u 48) (g.valR s u 51) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 72) (g.valR s u 74) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 218) (g.valR s u 220) (2:ℝ) (1:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 0 46 (.bin .sub 36 33) rfl rfl) (Graph.row wf s u 2 48 (.bin .sub 39 33) rfl rfl) (Graph.row wf s u 8 54 (.bin .sub 37 34) rfl rfl) (Graph.row wf s u 26 72 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 28 74 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 40 86 (.bin .add 19 74) rfl rfl) (Graph.row wf s u 41 87 (.una .rcp 86) rfl rfl) (Graph.row wf s u 42 88 (.bin .mul 18 87) rfl rfl) (Graph.row wf s u 58 104 (.bin .mul 24 46) rfl rfl) (Graph.row wf s u 59 105 (.bin .mul 27 48) rfl rfl) (Graph.row wf s u 60 106 (.bin .add 104 105) rfl rfl) (Graph.row wf s u 61 107 (.bin .mul 30 51) rfl rfl) (Graph.row wf s u 62 108 (.bin .add 106 107) rfl rfl) (Graph.row wf s u 63 109 (.bin .mul 23 54) rfl rfl) (Graph.row wf s u 64 110 (.bin .mul 26 55) rfl rfl) (Graph.row wf s u 65 111 (.bin .add 109 110) rfl rfl) (Graph.row wf s u 66 112 (.bin .mul 29 56) rfl rfl) (Graph.row wf s u 67 113 (.bin .add 111 112) rfl rfl) (Graph.row wf s u 68 114 (.bin .add 108 113) rfl rfl) (Graph.row wf s u 69 115 (.bin .mul 72 114) rfl rfl) (Graph.row wf s u 70 116 (.bin .mul 88 115) rfl rfl) (Graph.row wf s u 172 218 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 174 220 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 2 ⟨.ge, 19, 218⟩ rfl) (h.get 10 ⟨.ge, 23, 74⟩ rfl) (h.get 11 ⟨.le, 23, 74⟩ rfl) (h.get 12 ⟨.ge, 24, 220⟩ rfl) (h.get 13 ⟨.le, 24, 220⟩ rfl) (h.get 16 ⟨.ge, 26, 218⟩ rfl) (h.get 17 ⟨.le, 26, 218⟩ rfl) (h.get 18 ⟨.ge, 27, 74⟩ rfl) (h.get 19 ⟨.le, 27, 74⟩ rfl) (h.get 22 ⟨.ge, 29, 218⟩ rfl) (h.get 23 ⟨.le, 29, 218⟩ rfl) (h.get 24 ⟨.ge, 30, 218⟩ rfl) (h.get 25 ⟨.le, 30, 218⟩ rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core7 (u0 u1 u6 u7 u9 u10 u12 u13 u16 u17 u20 u22 u23 u25 x54 x55 x56 x62 x63 x64 x72 x74 x86 x87 x88 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x218 x220 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex55 : x55 = (u22 - u16))
    (ex56 : x56 = (u25 - u16))
    (ex62 : x62 = (u20 - u17))
    (ex63 : x63 = (u23 - u17))
    (ex72 : x72 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex74 : x74 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex86 : x86 = (u1 + x74))
    (ex87 : x87 = x86⁻¹)
    (ex88 : x88 = (u0 * x87))
    (ex117 : x117 = (u7 * x54))
    (ex118 : x118 = (u10 * x55))
    (ex119 : x119 = (x117 + x118))
    (ex120 : x120 = (u13 * x56))
    (ex121 : x121 = (x119 + x120))
    (ex122 : x122 = (u6 * x62))
    (ex123 : x123 = (u9 * x63))
    (ex124 : x124 = (x122 + x123))
    (ex125 : x125 = (u12 * x64))
    (ex126 : x126 = (x124 + x125))
    (ex127 : x127 = (x121 + x126))
    (ex128 : x128 = (x72 * x127))
    (ex129 : x129 = (x88 * x128))
    (ex218 : x218 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex220 : x220 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x218 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g12 : x220 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g14 : x218 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g18 : x74 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g19 : u9 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g20 : x220 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g24 : x218 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g26 : x74 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (u1 + y1))
    (ey3 : y3 = (y0 * y2))
    (ey4 : y4 = (x129 * y3))
    (ey5 : y5 = (u25 - u22))
    (ey6 : y6 = (u23 - u20))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (u0 * y7))
    : y4 = y8 := by
  have bd0 : (0:ℝ) ≤ u12 := by linear_combination g24 - ex218
  have bd1 : u12 ≤ (0:ℝ) := by linear_combination g25 + ex218
  have bd2 : u12 = (0:ℝ) := le_antisymm bd1 bd0
  have bd3 : (1:ℝ) ≤ u9 := by linear_combination g18 - ex74
  have bd4 : u9 ≤ (1:ℝ) := by linear_combination g19 + ex74
  have bd5 : u9 = (1:ℝ) := le_antisymm bd4 bd3
  have bd6 : (-1:ℝ) ≤ u6 := by linear_combination g12 - ex220
  have bd7 : u6 ≤ (-1:ℝ) := by linear_combination g13 + ex220
  have bd8 : u6 = (-1:ℝ) := le_antisymm bd7 bd6
  have bd9 : (1:ℝ) ≤ u13 := by linear_combination g26 - ex74
  have bd10 : u13 ≤ (1:ℝ) := by linear_combination g27 + ex74
  have bd11 : u13 = (1:ℝ) := le_antisymm bd10 bd9
  have bd12 : (-1:ℝ) ≤ u10 := by linear_combination g20 - ex220
  have bd13 : u10 ≤ (-1:ℝ) := by linear_combination g21 + ex220
  have bd14 : u10 = (-1:ℝ) := le_antisymm bd13 bd12
  have bd15 : (0:ℝ) ≤ u7 := by linear_combination g14 - ex218
  have bd16 : u7 ≤ (0:ℝ) := by linear_combination g15 + ex218
  have bd17 : u7 = (0:ℝ) := le_antisymm bd16 bd15
  have bd18 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex218
  have bd19 : (1:ℝ) ≤ x74 := by rw [ex74]; norm_num
  have bd20 : (1:ℝ) = (0:ℝ) + (1:ℝ) := by norm_num
  have bd21 : (1:ℝ) ≤ x86 := bd20.trans_le ((add_le_add bd18 bd19).trans_eq ex86.symm)
  have bd22 : 0 < (1:ℝ) := by norm_num
  have bd23 : 0 < x86 := lt_of_lt_of_le bd22 bd21
  have bd24 : x86 = 1 + u1 := by norm_num [ex86, ex74] <;> ring
  have bd25 : (1 + u1) * x87 = 1 := by rw [← bd24, ex87]; exact mul_inv_cancel₀ bd23.ne'
  norm_num at ex72 ey0 ey1
  linear_combination (-1) * ey8 + (-u0) * ey7 + (-u0) * ey6 + (-u0) * ey5 + ey4 + (x129) * ey3 + (x129*y2) * ey0 + (2*x129) * ey2 + (2*x129) * ey1 + (2 + 2*u1) * ex129 + (2*u1*x88 + 2*x88) * ex128 + (2*u1*x127*x88 + 2*x127*x88) * ex72 + (u1*x88 + x88) * ex127 + (u1*x88 + x88) * ex126 + (u1*x88 + x88) * ex125 + (u1*x64*x88 + x64*x88) * bd2 + (u1*x88 + x88) * ex124 + (u1*x88 + x88) * ex123 + (u1*x63*x88 + x63*x88) * bd5 + (u1*x88 + x88) * ex122 + (u1*x62*x88 + x62*x88) * bd8 + (u1*x88 + x88) * ex121 + (u1*x88 + x88) * ex120 + (u1*x56*x88 + x56*x88) * bd11 + (u1*x88 + x88) * ex119 + (u1*x88 + x88) * ex118 + (u1*x55*x88 + x55*x88) * bd14 + (u1*x88 + x88) * ex117 + (u1*x54*x88 + x54*x88) * bd17 + (-u1*x55 + u1*x56 - u1*x62 + u1*x63 - x55 + x56 - x62 + x63) * ex88 + (u0*u1*x87 + u0*x87) * ex63 + (-u0*u1*x87 - u0*x87) * ex62 + (u0*u1*x87 + u0*x87) * ex56 + (-u0*u1*x87 - u0*x87) * ex55 + (-u0*u20 - u0*u22 + u0*u23 + u0*u25) * bd25

/-- yz tensor shear -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((n 4) * ((2:ℝ) * ((u 1) + (1:ℝ)))) = ((u 0) * (((u 25) - (u 22)) + ((u 23) - (u 20))))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 1 19 rfl rfl), ← (Graph.input wf s u 0 18 rfl rfl), ← (Graph.input wf s u 25 43 rfl rfl), ← (Graph.input wf s u 22 40 rfl rfl), ← (Graph.input wf s u 23 41 rfl rfl), ← (Graph.input wf s u 20 38 rfl rfl)]
  exact core7 (g.valR s u 18) (g.valR s u 19) (g.valR s u 24) (g.valR s u 25) (g.valR s u 27) (g.valR s u 28) (g.valR s u 30) (g.valR s u 31) (g.valR s u 34) (g.valR s u 35) (g.valR s u 38) (g.valR s u 40) (g.valR s u 41) (g.valR s u 43) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 72) (g.valR s u 74) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 117) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 218) (g.valR s u 220) (2:ℝ) (1:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 9 55 (.bin .sub 40 34) rfl rfl) (Graph.row wf s u 10 56 (.bin .sub 43 34) rfl rfl) (Graph.row wf s u 16 62 (.bin .sub 38 35) rfl rfl) (Graph.row wf s u 17 63 (.bin .sub 41 35) rfl rfl) (Graph.row wf s u 26 72 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 28 74 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 40 86 (.bin .add 19 74) rfl rfl) (Graph.row wf s u 41 87 (.una .rcp 86) rfl rfl) (Graph.row wf s u 42 88 (.bin .mul 18 87) rfl rfl) (Graph.row wf s u 71 117 (.bin .mul 25 54) rfl rfl) (Graph.row wf s u 72 118 (.bin .mul 28 55) rfl rfl) (Graph.row wf s u 73 119 (.bin .add 117 118) rfl rfl) (Graph.row wf s u 74 120 (.bin .mul 31 56) rfl rfl) (Graph.row wf s u 75 121 (.bin .add 119 120) rfl rfl) (Graph.row wf s u 76 122 (.bin .mul 24 62) rfl rfl) (Graph.row wf s u 77 123 (.bin .mul 27 63) rfl rfl) (Graph.row wf s u 78 124 (.bin .add 122 123) rfl rfl) (Graph.row wf s u 79 125 (.bin .mul 30 64) rfl rfl) (Graph.row wf s u 80 126 (.bin .add 124 125) rfl rfl) (Graph.row wf s u 81 127 (.bin .add 121 126) rfl rfl) (Graph.row wf s u 82 128 (.bin .mul 72 127) rfl rfl) (Graph.row wf s u 83 129 (.bin .mul 88 128) rfl rfl) (Graph.row wf s u 172 218 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 174 220 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 2 ⟨.ge, 19, 218⟩ rfl) (h.get 12 ⟨.ge, 24, 220⟩ rfl) (h.get 13 ⟨.le, 24, 220⟩ rfl) (h.get 14 ⟨.ge, 25, 218⟩ rfl) (h.get 15 ⟨.le, 25, 218⟩ rfl) (h.get 18 ⟨.ge, 27, 74⟩ rfl) (h.get 19 ⟨.le, 27, 74⟩ rfl) (h.get 20 ⟨.ge, 28, 220⟩ rfl) (h.get 21 ⟨.le, 28, 220⟩ rfl) (h.get 24 ⟨.ge, 30, 218⟩ rfl) (h.get 25 ⟨.le, 30, 218⟩ rfl) (h.get 26 ⟨.ge, 31, 74⟩ rfl) (h.get 27 ⟨.le, 31, 74⟩ rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core8 (u0 u1 u5 u7 u8 u10 u11 u13 u15 u17 u20 u21 u24 x46 x48 x51 x62 x63 x64 x72 x74 x86 x87 x88 x130 x131 x132 x133 x134 x135 x136 x137 x138 x139 x140 x141 x142 x218 x220 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex48 : x48 = (u21 - u15))
    (ex51 : x51 = (u24 - u15))
    (ex62 : x62 = (u20 - u17))
    (ex72 : x72 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex74 : x74 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex86 : x86 = (u1 + x74))
    (ex87 : x87 = x86⁻¹)
    (ex88 : x88 = (u0 * x87))
    (ex130 : x130 = (u7 * x46))
    (ex131 : x131 = (u10 * x48))
    (ex132 : x132 = (x130 + x131))
    (ex133 : x133 = (u13 * x51))
    (ex134 : x134 = (x132 + x133))
    (ex135 : x135 = (u5 * x62))
    (ex136 : x136 = (u8 * x63))
    (ex137 : x137 = (x135 + x136))
    (ex138 : x138 = (u11 * x64))
    (ex139 : x139 = (x137 + x138))
    (ex140 : x140 = (x134 + x139))
    (ex141 : x141 = (x72 * x140))
    (ex142 : x142 = (x88 * x141))
    (ex218 : x218 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex220 : x220 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x218 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x74 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g14 : x218 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g16 : x218 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g20 : x220 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g21 : u10 ≤ x220 + ((0:ℕ):ℝ)/2^0)
    (g22 : x218 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g23 : u11 ≤ x218 + ((0:ℕ):ℝ)/2^0)
    (g26 : x74 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (u1 + y1))
    (ey3 : y3 = (y0 * y2))
    (ey4 : y4 = (x142 * y3))
    (ey5 : y5 = (u20 - u17))
    (ey6 : y6 = (u24 - u21))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (u0 * y7))
    : y4 = y8 := by
  have bd0 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex218
  have bd1 : u11 ≤ (0:ℝ) := by linear_combination g23 + ex218
  have bd2 : u11 = (0:ℝ) := le_antisymm bd1 bd0
  have bd3 : (0:ℝ) ≤ u8 := by linear_combination g16 - ex218
  have bd4 : u8 ≤ (0:ℝ) := by linear_combination g17 + ex218
  have bd5 : u8 = (0:ℝ) := le_antisymm bd4 bd3
  have bd6 : (1:ℝ) ≤ u5 := by linear_combination g10 - ex74
  have bd7 : u5 ≤ (1:ℝ) := by linear_combination g11 + ex74
  have bd8 : u5 = (1:ℝ) := le_antisymm bd7 bd6
  have bd9 : (1:ℝ) ≤ u13 := by linear_combination g26 - ex74
  have bd10 : u13 ≤ (1:ℝ) := by linear_combination g27 + ex74
  have bd11 : u13 = (1:ℝ) := le_antisymm bd10 bd9
  have bd12 : (-1:ℝ) ≤ u10 := by linear_combination g20 - ex220
  have bd13 : u10 ≤ (-1:ℝ) := by linear_combination g21 + ex220
  have bd14 : u10 = (-1:ℝ) := le_antisymm bd13 bd12
  have bd15 : (0:ℝ) ≤ u7 := by linear_combination g14 - ex218
  have bd16 : u7 ≤ (0:ℝ) := by linear_combination g15 + ex218
  have bd17 : u7 = (0:ℝ) := le_antisymm bd16 bd15
  have bd18 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex218
  have bd19 : (1:ℝ) ≤ x74 := by rw [ex74]; norm_num
  have bd20 : (1:ℝ) = (0:ℝ) + (1:ℝ) := by norm_num
  have bd21 : (1:ℝ) ≤ x86 := bd20.trans_le ((add_le_add bd18 bd19).trans_eq ex86.symm)
  have bd22 : 0 < (1:ℝ) := by norm_num
  have bd23 : 0 < x86 := lt_of_lt_of_le bd22 bd21
  have bd24 : x86 = 1 + u1 := by norm_num [ex86, ex74] <;> ring
  have bd25 : (1 + u1) * x87 = 1 := by rw [← bd24, ex87]; exact mul_inv_cancel₀ bd23.ne'
  norm_num at ex72 ey0 ey1
  linear_combination (-1) * ey8 + (-u0) * ey7 + (-u0) * ey6 + (-u0) * ey5 + ey4 + (x142) * ey3 + (x142*y2) * ey0 + (2*x142) * ey2 + (2*x142) * ey1 + (2 + 2*u1) * ex142 + (2*u1*x88 + 2*x88) * ex141 + (2*u1*x140*x88 + 2*x140*x88) * ex72 + (u1*x88 + x88) * ex140 + (u1*x88 + x88) * ex139 + (u1*x88 + x88) * ex138 + (u1*x64*x88 + x64*x88) * bd2 + (u1*x88 + x88) * ex137 + (u1*x88 + x88) * ex136 + (u1*x63*x88 + x63*x88) * bd5 + (u1*x88 + x88) * ex135 + (u1*x62*x88 + x62*x88) * bd8 + (u1*x88 + x88) * ex134 + (u1*x88 + x88) * ex133 + (u1*x51*x88 + x51*x88) * bd11 + (u1*x88 + x88) * ex132 + (u1*x88 + x88) * ex131 + (u1*x48*x88 + x48*x88) * bd14 + (u1*x88 + x88) * ex130 + (u1*x46*x88 + x46*x88) * bd17 + (-u1*x48 + u1*x51 + u1*x62 - x48 + x51 + x62) * ex88 + (u0*u1*x87 + u0*x87) * ex62 + (u0*u1*x87 + u0*x87) * ex51 + (-u0*u1*x87 - u0*x87) * ex48 + (-u0*u17 + u0*u20 - u0*u21 + u0*u24) * bd25

/-- xz tensor shear -/
def Fact8 (s u n : Nat → ℝ) : Prop := ((n 5) * ((2:ℝ) * ((u 1) + (1:ℝ)))) = ((u 0) * (((u 20) - (u 17)) + ((u 24) - (u 21))))

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.input wf s u 1 19 rfl rfl), ← (Graph.input wf s u 0 18 rfl rfl), ← (Graph.input wf s u 20 38 rfl rfl), ← (Graph.input wf s u 17 35 rfl rfl), ← (Graph.input wf s u 24 42 rfl rfl), ← (Graph.input wf s u 21 39 rfl rfl)]
  exact core8 (g.valR s u 18) (g.valR s u 19) (g.valR s u 23) (g.valR s u 25) (g.valR s u 26) (g.valR s u 28) (g.valR s u 29) (g.valR s u 31) (g.valR s u 33) (g.valR s u 35) (g.valR s u 38) (g.valR s u 39) (g.valR s u 42) (g.valR s u 46) (g.valR s u 48) (g.valR s u 51) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 72) (g.valR s u 74) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 130) (g.valR s u 131) (g.valR s u 132) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 136) (g.valR s u 137) (g.valR s u 138) (g.valR s u 139) (g.valR s u 140) (g.valR s u 141) (g.valR s u 142) (g.valR s u 218) (g.valR s u 220) (2:ℝ) (1:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 2 48 (.bin .sub 39 33) rfl rfl) (Graph.row wf s u 5 51 (.bin .sub 42 33) rfl rfl) (Graph.row wf s u 16 62 (.bin .sub 38 35) rfl rfl) (Graph.row wf s u 26 72 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 28 74 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 40 86 (.bin .add 19 74) rfl rfl) (Graph.row wf s u 41 87 (.una .rcp 86) rfl rfl) (Graph.row wf s u 42 88 (.bin .mul 18 87) rfl rfl) (Graph.row wf s u 84 130 (.bin .mul 25 46) rfl rfl) (Graph.row wf s u 85 131 (.bin .mul 28 48) rfl rfl) (Graph.row wf s u 86 132 (.bin .add 130 131) rfl rfl) (Graph.row wf s u 87 133 (.bin .mul 31 51) rfl rfl) (Graph.row wf s u 88 134 (.bin .add 132 133) rfl rfl) (Graph.row wf s u 89 135 (.bin .mul 23 62) rfl rfl) (Graph.row wf s u 90 136 (.bin .mul 26 63) rfl rfl) (Graph.row wf s u 91 137 (.bin .add 135 136) rfl rfl) (Graph.row wf s u 92 138 (.bin .mul 29 64) rfl rfl) (Graph.row wf s u 93 139 (.bin .add 137 138) rfl rfl) (Graph.row wf s u 94 140 (.bin .add 134 139) rfl rfl) (Graph.row wf s u 95 141 (.bin .mul 72 140) rfl rfl) (Graph.row wf s u 96 142 (.bin .mul 88 141) rfl rfl) (Graph.row wf s u 172 218 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 174 220 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 2 ⟨.ge, 19, 218⟩ rfl) (h.get 10 ⟨.ge, 23, 74⟩ rfl) (h.get 11 ⟨.le, 23, 74⟩ rfl) (h.get 14 ⟨.ge, 25, 218⟩ rfl) (h.get 15 ⟨.le, 25, 218⟩ rfl) (h.get 16 ⟨.ge, 26, 218⟩ rfl) (h.get 17 ⟨.le, 26, 218⟩ rfl) (h.get 20 ⟨.ge, 28, 220⟩ rfl) (h.get 21 ⟨.le, 28, 220⟩ rfl) (h.get 22 ⟨.ge, 29, 218⟩ rfl) (h.get 23 ⟨.le, 29, 218⟩ rfl) (h.get 26 ⟨.ge, 31, 74⟩ rfl) (h.get 27 ⟨.le, 31, 74⟩ rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact5 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s) ∧
    Fact8 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fun _ _ h' => fact5 h h', fact6 h, fact7 h, fact8 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 46 182])
def gStep : StepCert := ⟨100, gPlan, [(0, 332845, 28), (1, 336173, 28), (2, 327725, 28), (3, 647169, 33), (4, 815105, 33), (5, 774145, 33), (6, 923995, 32), (7, 928427, 36), (8, 548865, 35), (9, 491011, 31), (10, 993627, 32), (11, 567979, 34), (12, 502443, 34), (13, 503811, 31), (14, 976675, 32), (15, 540673, 35), (16, 576171, 35), (17, 112911, 29)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0), (44, 0, 0), (45, 0, 0), (46, 0, 0), (47, 0, 0), (48, 0, 0), (49, 0, 0), (50, 0, 0), (51, 0, 0), (52, 0, 0), (53, 0, 0), (54, 0, 0), (55, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(332845, 28), (336173, 28), (327725, 28), (647169, 33), (815105, 33), (774145, 33), (923995, 32), (928427, 36), (548865, 35), (491011, 31), (993627, 32), (567979, 34), (502443, 34), (503811, 31), (976675, 32), (540673, 35), (576171, 35), (112911, 29)], [], 1, [(332845, 28), (336173, 28), (327725, 28), (647169, 33), (815105, 33), (774145, 33), (923995, 32), (928427, 36), (548865, 35), (491011, 31), (993627, 32), (567979, 34), (502443, 34), (503811, 31), (976675, 32), (540673, 35), (576171, 35), (112911, 29)], []⟩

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
def stepSource : Source := ⟨18, 15, 13, [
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
    .act 3,
    .act 0,
    .bin .sub 14 15,
    .bin .mul 5 16,
    .act 6,
    .bin .sub 18 15,
    .bin .mul 8 19,
    .bin .add 17 20,
    .act 9,
    .bin .sub 22 15,
    .bin .mul 11 23,
    .bin .add 21 24,
    .bin .mul 6 16,
    .bin .mul 9 19,
    .bin .add 26 27,
    .bin .mul 12 23,
    .bin .add 28 29,
    .bin .mul 7 16,
    .bin .mul 10 19,
    .bin .add 31 32,
    .bin .mul 13 23,
    .bin .add 33 34,
    .act 4,
    .act 1,
    .bin .sub 36 37,
    .bin .mul 5 38,
    .act 7,
    .bin .sub 40 37,
    .bin .mul 8 41,
    .bin .add 39 42,
    .act 10,
    .bin .sub 44 37,
    .bin .mul 11 45,
    .bin .add 43 46,
    .bin .mul 6 38,
    .bin .mul 9 41,
    .bin .add 48 49,
    .bin .mul 12 45,
    .bin .add 50 51,
    .bin .mul 7 38,
    .bin .mul 10 41,
    .bin .add 53 54,
    .bin .mul 13 45,
    .bin .add 55 56,
    .act 5,
    .act 2,
    .bin .sub 58 59,
    .bin .mul 5 60,
    .act 8,
    .bin .sub 62 59,
    .bin .mul 8 63,
    .bin .add 61 64,
    .act 11,
    .bin .sub 66 59,
    .bin .mul 11 67,
    .bin .add 65 68,
    .bin .mul 6 60,
    .bin .mul 9 63,
    .bin .add 70 71,
    .bin .mul 12 67,
    .bin .add 72 73,
    .bin .mul 7 60,
    .bin .mul 10 63,
    .bin .add 75 76,
    .bin .mul 13 67,
    .bin .add 77 78,
    .bin .add 25 25,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 80 82,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 83 84,
    .bin .add 52 52,
    .bin .mul 82 86,
    .bin .sub 87 84,
    .bin .add 79 79,
    .bin .mul 82 89,
    .bin .sub 90 84,
    .bin .add 30 47,
    .bin .mul 82 92,
    .bin .add 57 74,
    .bin .mul 82 94,
    .bin .add 35 69,
    .bin .mul 82 96,
    .act 12,
    .bin .add 85 88,
    .bin .add 91 99,
    .lit 0x3fd5555555555555 (1) 3,
    .bin .mul 100 101,
    .bin .add 1 84,
    .una .rcp 103,
    .bin .mul 0 104,
    .bin .sub 102 98,
    .bin .mul 0 106,
    .bin .mul 1 81,
    .bin .sub 84 108,
    .una .rcp 109,
    .bin .mul 107 110,
    .bin .sub 85 102,
    .bin .mul 105 112,
    .bin .sub 88 102,
    .bin .mul 105 114,
    .bin .sub 91 102,
    .bin .mul 105 116,
    .bin .mul 93 105,
    .bin .mul 95 105,
    .bin .mul 97 105,
    .bin .add 111 113,
    .bin .add 111 115,
    .bin .add 111 117,
    .inp 14,
    .una .neg 124,
    .bin .mul 2 121,
    .bin .mul 3 118,
    .bin .add 126 127,
    .bin .mul 4 120,
    .bin .add 128 129,
    .bin .mul 125 130,
    .bin .mul 2 118,
    .bin .mul 3 122,
    .bin .add 132 133,
    .bin .mul 4 119,
    .bin .add 134 135,
    .bin .mul 125 136,
    .bin .mul 2 120,
    .bin .mul 3 119,
    .bin .add 138 139,
    .bin .mul 4 123,
    .bin .add 140 141,
    .bin .mul 125 142,
    .bin .mul 5 121,
    .bin .mul 6 118,
    .bin .add 144 145,
    .bin .mul 7 120,
    .bin .add 146 147,
    .bin .mul 125 148,
    .bin .mul 5 118,
    .bin .mul 6 122,
    .bin .add 150 151,
    .bin .mul 7 119,
    .bin .add 152 153,
    .bin .mul 125 154,
    .bin .mul 5 120,
    .bin .mul 6 119,
    .bin .add 156 157,
    .bin .mul 7 123,
    .bin .add 158 159,
    .bin .mul 125 160,
    .bin .mul 8 121,
    .bin .mul 9 118,
    .bin .add 162 163,
    .bin .mul 10 120,
    .bin .add 164 165,
    .bin .mul 125 166,
    .bin .mul 8 118,
    .bin .mul 9 122,
    .bin .add 168 169,
    .bin .mul 10 119,
    .bin .add 170 171,
    .bin .mul 125 172,
    .bin .mul 8 120,
    .bin .mul 9 119,
    .bin .add 174 175,
    .bin .mul 10 123,
    .bin .add 176 177,
    .bin .mul 125 178,
    .bin .mul 11 121,
    .bin .mul 12 118,
    .bin .add 180 181,
    .bin .mul 13 120,
    .bin .add 182 183,
    .bin .mul 125 184,
    .bin .mul 11 118,
    .bin .mul 12 122,
    .bin .add 186 187,
    .bin .mul 13 119,
    .bin .add 188 189,
    .bin .mul 125 190,
    .bin .mul 11 120,
    .bin .mul 12 119,
    .bin .add 192 193,
    .bin .mul 13 123,
    .bin .add 194 195,
    .bin .mul 125 196,
    .lit 0x41d0000000000000 (1073741824) 1,
    .lit 0x4250000000000000 (274877906944) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fd8000000000000 (3) 8,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3fc5555555555555 (6004799503160661) 36028797018963968,
    .lit 0xbf90000000000000 (-1) 64,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3fef800000000000 (63) 64,
    .lit 0x3ff0400000000000 (65) 64,
    .lit 0xbfa0000000000000 (-1) 32,
    .lit 0x3fa0000000000000 (1) 32],
  [121, 122, 123, 118, 119, 120, 131, 137, 143, 149, 155, 161, 167, 173, 179, 185, 191, 197], [⟨.ge, 0, 198⟩, ⟨.le, 0, 199⟩, ⟨.ge, 1, 200⟩, ⟨.le, 1, 201⟩, ⟨.ge, 2, 202⟩, ⟨.le, 2, 202⟩, ⟨.ge, 3, 200⟩, ⟨.le, 3, 200⟩, ⟨.ge, 4, 200⟩, ⟨.le, 4, 200⟩, ⟨.ge, 5, 84⟩, ⟨.le, 5, 84⟩, ⟨.ge, 6, 202⟩, ⟨.le, 6, 202⟩, ⟨.ge, 7, 200⟩, ⟨.le, 7, 200⟩, ⟨.ge, 8, 200⟩, ⟨.le, 8, 200⟩, ⟨.ge, 9, 84⟩, ⟨.le, 9, 84⟩, ⟨.ge, 10, 202⟩, ⟨.le, 10, 202⟩, ⟨.ge, 11, 200⟩, ⟨.le, 11, 200⟩, ⟨.ge, 12, 200⟩, ⟨.le, 12, 200⟩, ⟨.ge, 13, 84⟩, ⟨.le, 13, 84⟩, ⟨.ge, 124, 203⟩, ⟨.le, 124, 203⟩, ⟨.ge, 15, 204⟩, ⟨.le, 15, 205⟩, ⟨.ge, 37, 204⟩, ⟨.le, 37, 205⟩, ⟨.ge, 59, 204⟩, ⟨.le, 59, 205⟩, ⟨.ge, 14, 206⟩, ⟨.le, 14, 207⟩, ⟨.ge, 36, 204⟩, ⟨.le, 36, 205⟩, ⟨.ge, 58, 204⟩, ⟨.le, 58, 205⟩, ⟨.ge, 18, 206⟩, ⟨.le, 18, 207⟩, ⟨.ge, 40, 206⟩, ⟨.le, 40, 207⟩, ⟨.ge, 62, 204⟩, ⟨.le, 62, 205⟩, ⟨.ge, 22, 206⟩, ⟨.le, 22, 207⟩, ⟨.ge, 44, 206⟩, ⟨.le, 44, 207⟩, ⟨.ge, 66, 206⟩, ⟨.le, 66, 207⟩, ⟨.ge, 98, 208⟩, ⟨.le, 98, 209⟩]⟩
def stepIds : List Nat := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 33, 46, 47, 39, 48, 49, 50, 42, 51, 52, 53, 104, 105, 106, 107, 108, 130, 131, 132, 133, 134, 37, 34, 54, 109, 40, 55, 110, 111, 43, 56, 112, 113, 57, 58, 59, 60, 61, 117, 118, 119, 120, 121, 38, 35, 62, 135, 41, 63, 136, 137, 44, 64, 138, 139, 122, 123, 124, 125, 126, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 114, 115, 127, 128, 140, 141, 45, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 101, 102, 116, 129, 142, 97, 100, 103, 32, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
