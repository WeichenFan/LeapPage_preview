import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨19, 2, [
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
    .una .rcp 40,
    .una .neg 5,
    .bin .add 6 42,
    .una .neg 11,
    .bin .add 43 44,
    .una .neg 12,
    .bin .add 45 46,
    .una .neg 13,
    .bin .add 47 48,
    .una .neg 14,
    .bin .add 49 50,
    .bin .add 15 51,
    .bin .add 16 52,
    .bin .add 17 53,
    .bin .add 18 54,
    .una .neg 3,
    .bin .add 4 56,
    .una .neg 7,
    .bin .add 57 58,
    .una .neg 8,
    .bin .add 59 60,
    .bin .add 9 61,
    .bin .add 10 62,
    .bin .add 48 63,
    .bin .add 14 64,
    .una .neg 17,
    .bin .add 65 66,
    .bin .add 18 67,
    .una .neg 1,
    .bin .add 2 69,
    .bin .add 58 70,
    .bin .add 8 71,
    .una .neg 9,
    .bin .add 72 73,
    .bin .add 10 74,
    .bin .add 44 75,
    .bin .add 12 76,
    .una .neg 15,
    .bin .add 77 78,
    .bin .add 16 79,
    .bin .mul 55 55,
    .bin .mul 41 81,
    .bin .add 5 6,
    .bin .add 11 83,
    .bin .add 12 84,
    .bin .add 13 85,
    .bin .add 14 86,
    .bin .add 15 87,
    .bin .add 16 88,
    .bin .add 17 89,
    .bin .add 18 90,
    .lit 0x3fd5555555555555 (1) 3,
    .bin .mul 38 92,
    .bin .sub 91 93,
    .bin .sub 94 82,
    .bin .mul 55 68,
    .bin .mul 41 96,
    .bin .add 13 50,
    .bin .add 66 98,
    .bin .add 18 99,
    .bin .sub 100 97,
    .bin .mul 55 80,
    .bin .mul 41 102,
    .bin .add 11 46,
    .bin .add 78 104,
    .bin .add 16 105,
    .bin .sub 106 103,
    .bin .mul 68 68,
    .bin .mul 41 108,
    .bin .add 3 4,
    .bin .add 7 110,
    .bin .add 8 111,
    .bin .add 9 112,
    .bin .add 10 113,
    .bin .add 13 114,
    .bin .add 14 115,
    .bin .add 17 116,
    .bin .add 18 117,
    .bin .sub 118 93,
    .bin .sub 119 109,
    .bin .mul 68 80,
    .bin .mul 41 121,
    .bin .add 7 60,
    .bin .add 73 123,
    .bin .add 10 124,
    .bin .sub 125 122,
    .bin .mul 80 80,
    .bin .mul 41 127,
    .bin .add 1 2,
    .bin .add 7 129,
    .bin .add 8 130,
    .bin .add 9 131,
    .bin .add 10 132,
    .bin .add 11 133,
    .bin .add 12 134,
    .bin .add 15 135,
    .bin .add 16 136,
    .bin .sub 137 93,
    .bin .sub 138 128,
    .bin .mul 95 95,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 140 141,
    .bin .mul 101 101,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 143 144,
    .bin .add 142 145,
    .bin .mul 107 107,
    .bin .mul 144 147,
    .bin .add 146 148,
    .bin .mul 120 120,
    .bin .mul 141 150,
    .bin .add 149 151,
    .bin .mul 126 126,
    .bin .mul 144 153,
    .bin .add 152 154,
    .bin .mul 139 139,
    .bin .mul 141 156,
    .bin .add 155 157,
    .una .sqrt 158,
    .bin .mul 19 19,
    .bin .mul 20 20,
    .lit 0x4032000000000000 (18) 1,
    .bin .mul 161 162,
    .bin .mul 159 163,
    .bin .mul 41 164,
    .bin .add 160 165,
    .una .sqrt 166,
    .bin .add 19 167,
    .una .rcp 168,
    .bin .mul 141 169,
    .bin .sub 39 170,
    .bin .mul 95 171,
    .bin .add 82 172,
    .bin .mul 120 171,
    .bin .add 109 174,
    .bin .mul 139 171,
    .bin .add 128 176,
    .bin .add 173 175,
    .bin .add 177 178,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .mul 179 180,
    .bin .sub 38 181,
    .bin .mul 92 182,
    .lit 0x4008000000000000 (3) 1,
    .lit 0x4012000000000000 (9) 2,
    .una .neg 80,
    .bin .mul 184 186,
    .bin .add 182 187,
    .bin .mul 177 185,
    .bin .add 188 189,
    .lit 0x3fac71c71c71c71c (1) 18,
    .bin .mul 190 191,
    .bin .mul 80 184,
    .bin .add 182 193,
    .bin .add 189 194,
    .bin .mul 191 195,
    .una .neg 68,
    .bin .mul 184 197,
    .bin .add 182 198,
    .bin .mul 175 185,
    .bin .add 199 200,
    .bin .mul 191 201,
    .bin .mul 68 184,
    .bin .add 182 203,
    .bin .add 200 204,
    .bin .mul 191 205,
    .una .neg 55,
    .bin .mul 184 207,
    .bin .add 182 208,
    .bin .mul 173 185,
    .bin .add 209 210,
    .bin .mul 191 211,
    .bin .mul 55 184,
    .bin .add 182 213,
    .bin .add 210 214,
    .bin .mul 191 215,
    .bin .mul 126 171,
    .bin .add 122 217,
    .bin .add 186 197,
    .bin .mul 141 218,
    .bin .add 175 220,
    .bin .add 177 221,
    .bin .mul 184 219,
    .bin .add 182 223,
    .bin .mul 185 222,
    .bin .add 224 225,
    .lit 0x3f9c71c71c71c71c (1) 36,
    .bin .mul 226 227,
    .bin .add 80 197,
    .lit 0xc000000000000000 (-2) 1,
    .bin .mul 218 230,
    .bin .add 175 231,
    .bin .add 177 232,
    .bin .mul 184 229,
    .bin .add 182 234,
    .bin .mul 185 233,
    .bin .add 235 236,
    .bin .mul 227 237,
    .bin .add 68 186,
    .bin .mul 184 239,
    .bin .add 182 240,
    .bin .add 236 241,
    .bin .mul 227 242,
    .bin .add 68 80,
    .bin .mul 184 244,
    .bin .add 182 245,
    .bin .add 225 246,
    .bin .mul 227 247,
    .bin .mul 107 171,
    .bin .add 103 249,
    .bin .add 186 207,
    .bin .mul 141 250,
    .bin .add 173 252,
    .bin .add 177 253,
    .bin .mul 184 251,
    .bin .add 182 255,
    .bin .mul 185 254,
    .bin .add 256 257,
    .bin .mul 227 258,
    .bin .add 80 207,
    .bin .mul 230 250,
    .bin .add 173 261,
    .bin .add 177 262,
    .bin .mul 184 260,
    .bin .add 182 264,
    .bin .mul 185 263,
    .bin .add 265 266,
    .bin .mul 227 267,
    .bin .mul 101 171,
    .bin .add 97 269,
    .bin .add 197 207,
    .bin .mul 141 270,
    .bin .add 173 272,
    .bin .add 175 273,
    .bin .mul 184 271,
    .bin .add 182 275,
    .bin .mul 185 274,
    .bin .add 276 277,
    .bin .mul 227 278,
    .bin .add 68 207,
    .bin .mul 230 270,
    .bin .add 173 281,
    .bin .add 175 282,
    .bin .mul 184 280,
    .bin .add 182 284,
    .bin .mul 185 283,
    .bin .add 285 286,
    .bin .mul 227 287,
    .bin .add 55 186,
    .bin .mul 184 289,
    .bin .add 182 290,
    .bin .add 266 291,
    .bin .mul 227 292,
    .bin .add 55 80,
    .bin .mul 184 294,
    .bin .add 182 295,
    .bin .add 257 296,
    .bin .mul 227 297,
    .bin .add 55 197,
    .bin .mul 184 299,
    .bin .add 182 300,
    .bin .add 286 301,
    .bin .mul 227 302,
    .bin .add 55 68,
    .bin .mul 184 304,
    .bin .add 182 305,
    .bin .add 277 306,
    .bin .mul 227 307,
    .lit 0xbf90000000000000 (-1) 64,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x0000000000000000 (0) 1],
  [183, 192, 196, 202, 206, 212, 216, 228, 238, 243, 248, 259, 268, 279, 288, 293, 298, 303, 308], [⟨.ge, 0, 309⟩, ⟨.le, 0, 310⟩, ⟨.ge, 1, 309⟩, ⟨.le, 1, 310⟩, ⟨.ge, 2, 309⟩, ⟨.le, 2, 310⟩, ⟨.ge, 3, 309⟩, ⟨.le, 3, 310⟩, ⟨.ge, 4, 309⟩, ⟨.le, 4, 310⟩, ⟨.ge, 5, 309⟩, ⟨.le, 5, 310⟩, ⟨.ge, 6, 309⟩, ⟨.le, 6, 310⟩, ⟨.ge, 7, 309⟩, ⟨.le, 7, 310⟩, ⟨.ge, 8, 309⟩, ⟨.le, 8, 310⟩, ⟨.ge, 9, 309⟩, ⟨.le, 9, 310⟩, ⟨.ge, 10, 309⟩, ⟨.le, 10, 310⟩, ⟨.ge, 11, 309⟩, ⟨.le, 11, 310⟩, ⟨.ge, 12, 309⟩, ⟨.le, 12, 310⟩, ⟨.ge, 13, 309⟩, ⟨.le, 13, 310⟩, ⟨.ge, 14, 309⟩, ⟨.le, 14, 310⟩, ⟨.ge, 15, 309⟩, ⟨.le, 15, 310⟩, ⟨.ge, 16, 309⟩, ⟨.le, 16, 310⟩, ⟨.ge, 17, 309⟩, ⟨.le, 17, 310⟩, ⟨.ge, 18, 309⟩, ⟨.le, 18, 310⟩, ⟨.ge, 19, 311⟩, ⟨.le, 19, 144⟩, ⟨.ge, 20, 312⟩, ⟨.le, 20, 39⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 199, 1054, 64, [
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
    .madw 7 1 152 5,
    .ldF 1043 7 0,
    .ldF 1042 7 8,
    .ldF 1041 7 16,
    .ldF 1040 7 24,
    .ldF 1039 7 32,
    .ldF 1038 7 40,
    .ldF 1037 7 48,
    .ldF 1036 7 56,
    .ldF 1035 7 64,
    .ldF 1044 7 72,
    .ldF 1045 7 80,
    .ldF 1046 7 88,
    .ldF 1047 7 96,
    .ldF 1048 7 104,
    .ldF 1049 7 112,
    .ldF 1050 7 120,
    .ldF 1051 7 128,
    .ldF 1052 7 136,
    .ldF 1053 7 144,
    .cvta 28 2,
    .madw 30 1 16 28,
    .ldF 99 30 0,
    .ldF 100 30 8,
    .bin .mul 101 99 99,
    .bin .mul 104 100 100,
    .immF 109 4625759767262920704,
    .bin .mul 107 104 109,
    .immF 111 4602678819172646912,
    .bit .ge 15 99 111,
    .imm32 198 1,
    .and32 16 198 15,
    .immF 113 4616189618054758400,
    .bit .le 19 99 113,
    .and32 20 16 19,
    .immF 115 0,
    .bit .ge 23 100 115,
    .and32 24 20 23,
    .immF 117 4607182418800017408,
    .bit .le 27 100 117,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 198 1,
    .imm32 196 0,
    .movF 1016 1053,
    .movF 1017 1052,
    .movF 1018 1051,
    .movF 1019 1050,
    .movF 1020 1049,
    .movF 1021 1048,
    .movF 1022 1047,
    .movF 1023 1046,
    .movF 1024 1045,
    .movF 1025 1044,
    .movF 1026 1043,
    .movF 1027 1042,
    .movF 1028 1041,
    .movF 1029 1040,
    .movF 1030 1039,
    .movF 1031 1038,
    .movF 1032 1037,
    .movF 1033 1036,
    .movF 1034 1035], .next⟩,
  ⟨some 3, true, [
    .and32 34 198 28,
    .bin .add 118 1026 1027,
    .bin .add 121 1028 118,
    .bin .add 124 1029 121,
    .bin .add 127 1030 124,
    .bin .add 130 1031 127,
    .bin .add 133 1032 130,
    .bin .add 136 1033 133,
    .bin .add 139 1034 136,
    .bin .add 142 1025 139,
    .bin .add 145 1024 142,
    .bin .add 148 1023 145,
    .bin .add 151 1022 148,
    .bin .add 154 1021 151,
    .bin .add 157 1020 154,
    .bin .add 160 1019 157,
    .bin .add 163 1018 160,
    .bin .add 166 1017 163,
    .bin .add 169 1016 166,
    .immF 529 4607182418800017408,
    .bin .add 172 169 529,
    .una .rcp 175 172,
    .una .neg 177 1031,
    .bin .add 179 1032 177,
    .una .neg 182 1023,
    .bin .add 184 179 182,
    .una .neg 187 1022,
    .bin .add 189 184 187,
    .una .neg 192 1021,
    .bin .add 194 189 192,
    .una .neg 197 1020,
    .bin .add 199 194 197,
    .bin .add 202 1019 199,
    .bin .add 205 1018 202,
    .bin .add 208 1017 205,
    .bin .add 211 1016 208,
    .una .neg 214 1029,
    .bin .add 216 1030 214,
    .una .neg 219 1033,
    .bin .add 221 216 219,
    .una .neg 224 1034,
    .bin .add 226 221 224,
    .bin .add 229 1025 226,
    .bin .add 232 1024 229,
    .bin .add 235 192 232,
    .bin .add 238 1020 235,
    .una .neg 241 1017,
    .bin .add 243 238 241,
    .bin .add 246 1016 243,
    .una .neg 249 1027,
    .bin .add 251 1028 249,
    .bin .add 254 219 251,
    .bin .add 257 1034 254,
    .una .neg 260 1025,
    .bin .add 262 257 260,
    .bin .add 265 1024 262,
    .bin .add 268 182 265,
    .bin .add 271 1022 268,
    .una .neg 274 1019,
    .bin .add 276 271 274,
    .bin .add 279 1018 276,
    .bin .mul 282 211 211,
    .bin .mul 285 175 282,
    .bin .add 288 1031 1032,
    .bin .add 291 1023 288,
    .bin .add 294 1022 291,
    .bin .add 297 1021 294,
    .bin .add 300 1020 297,
    .bin .add 303 1019 300,
    .bin .add 306 1018 303,
    .bin .add 309 1017 306,
    .bin .add 312 1016 309,
    .immF 562 4599676419421066581,
    .bin .mul 315 169 562,
    .bin .sub 318 312 315,
    .bin .sub 321 318 285,
    .bin .mul 324 211 246,
    .bin .mul 327 175 324,
    .bin .add 330 1021 197,
    .bin .add 333 241 330,
    .bin .add 336 1016 333,
    .bin .sub 339 336 327,
    .bin .mul 342 211 279,
    .bin .mul 345 175 342,
    .bin .add 348 1023 187,
    .bin .add 351 274 348,
    .bin .add 354 1018 351,
    .bin .sub 357 354 345,
    .bin .mul 360 246 246,
    .bin .mul 363 175 360,
    .bin .add 366 1029 1030,
    .bin .add 369 1033 366,
    .bin .add 372 1034 369,
    .bin .add 375 1025 372,
    .bin .add 378 1024 375,
    .bin .add 381 1021 378,
    .bin .add 384 1020 381,
    .bin .add 387 1017 384,
    .bin .add 390 1016 387,
    .bin .sub 393 390 315,
    .bin .sub 396 393 363,
    .bin .mul 399 246 279,
    .bin .mul 402 175 399,
    .bin .add 405 1033 224,
    .bin .add 408 260 405,
    .bin .add 411 1024 408,
    .bin .sub 414 411 402,
    .bin .mul 417 279 279,
    .bin .mul 420 175 417,
    .bin .add 423 1027 1028,
    .bin .add 426 1033 423,
    .bin .add 429 1034 426,
    .bin .add 432 1025 429,
    .bin .add 435 1024 432,
    .bin .add 438 1023 435,
    .bin .add 441 1022 438,
    .bin .add 444 1019 441,
    .bin .add 447 1018 444,
    .bin .sub 450 447 315,
    .bin .sub 453 450 420,
    .bin .mul 456 321 321,
    .immF 811 4611686018427387904,
    .bin .mul 459 456 811,
    .bin .mul 462 339 339,
    .immF 493 4616189618054758400,
    .bin .mul 465 462 493,
    .bin .add 468 459 465,
    .bin .mul 471 357 357,
    .bin .mul 474 493 471,
    .bin .add 477 468 474,
    .bin .mul 480 396 396,
    .bin .mul 483 811 480,
    .bin .add 486 477 483,
    .bin .mul 489 414 414,
    .bin .mul 492 493 489,
    .bin .add 495 486 492,
    .bin .mul 498 453 453,
    .bin .mul 501 811 498,
    .bin .add 504 495 501,
    .una .sqrt 507 504,
    .bin .mul 509 507 107,
    .bin .mul 512 175 509,
    .bin .add 515 101 512,
    .una .sqrt 518 515,
    .bin .add 520 99 518,
    .una .rcp 523 520,
    .bin .mul 525 811 523,
    .bin .sub 528 529 525,
    .bin .mul 531 321 528,
    .bin .add 534 285 531,
    .bin .mul 537 396 528,
    .bin .add 540 363 537,
    .bin .mul 543 453 528,
    .bin .add 546 420 543,
    .bin .add 549 534 540,
    .bin .add 552 546 549,
    .immF 557 4609434218613702656,
    .bin .mul 555 552 557,
    .bin .sub 558 169 555,
    .bin .mul 1043 562 558,
    .una .neg 564 279,
    .immF 910 4613937818241073152,
    .bin .mul 566 910 564,
    .bin .add 569 558 566,
    .immF 853 4616752568008179712,
    .bin .mul 572 546 853,
    .bin .add 575 569 572,
    .immF 649 4588167220373341980,
    .bin .mul 1042 575 649,
    .bin .mul 581 279 910,
    .bin .add 584 558 581,
    .bin .add 587 572 584,
    .bin .mul 1041 649 587,
    .una .neg 593 246,
    .bin .mul 595 910 593,
    .bin .add 598 558 595,
    .bin .mul 601 540 853,
    .bin .add 604 598 601,
    .bin .mul 1040 649 604,
    .bin .mul 610 246 910,
    .bin .add 613 558 610,
    .bin .add 616 601 613,
    .bin .mul 1039 649 616,
    .una .neg 622 211,
    .bin .mul 624 910 622,
    .bin .add 627 558 624,
    .bin .mul 630 534 853,
    .bin .add 633 627 630,
    .bin .mul 1038 649 633,
    .bin .mul 639 211 910,
    .bin .add 642 558 639,
    .bin .add 645 630 642,
    .bin .mul 1037 649 645,
    .bin .mul 651 414 528,
    .bin .add 654 402 651,
    .bin .add 657 564 593,
    .bin .mul 660 811 654,
    .bin .add 663 540 660,
    .bin .add 666 546 663,
    .bin .mul 669 910 657,
    .bin .add 672 558 669,
    .bin .mul 675 853 666,
    .bin .add 678 672 675,
    .immF 919 4583663620745971484,
    .bin .mul 1036 678 919,
    .bin .add 684 279 593,
    .immF 838 13835058055282163712,
    .bin .mul 687 654 838,
    .bin .add 690 540 687,
    .bin .add 693 546 690,
    .bin .mul 696 910 684,
    .bin .add 699 558 696,
    .bin .mul 702 853 693,
    .bin .add 705 699 702,
    .bin .mul 1035 919 705,
    .bin .add 711 246 564,
    .bin .mul 714 910 711,
    .bin .add 717 558 714,
    .bin .add 720 702 717,
    .bin .mul 1044 919 720,
    .bin .add 726 246 279,
    .bin .mul 729 910 726,
    .bin .add 732 558 729,
    .bin .add 735 675 732,
    .bin .mul 1045 919 735,
    .bin .mul 741 357 528,
    .bin .add 744 345 741,
    .bin .add 747 564 622,
    .bin .mul 750 811 744,
    .bin .add 753 534 750,
    .bin .add 756 546 753,
    .bin .mul 759 910 747,
    .bin .add 762 558 759,
    .bin .mul 765 853 756,
    .bin .add 768 762 765,
    .bin .mul 1046 919 768,
    .bin .add 774 279 622,
    .bin .mul 777 838 744,
    .bin .add 780 534 777,
    .bin .add 783 546 780,
    .bin .mul 786 910 774,
    .bin .add 789 558 786,
    .bin .mul 792 853 783,
    .bin .add 795 789 792,
    .bin .mul 1047 919 795,
    .bin .mul 801 339 528,
    .bin .add 804 327 801,
    .bin .add 807 593 622,
    .bin .mul 810 811 804,
    .bin .add 813 534 810,
    .bin .add 816 540 813,
    .bin .mul 819 910 807,
    .bin .add 822 558 819,
    .bin .mul 825 853 816,
    .bin .add 828 822 825,
    .bin .mul 1048 919 828,
    .bin .add 834 246 622,
    .bin .mul 837 838 804,
    .bin .add 840 534 837,
    .bin .add 843 540 840,
    .bin .mul 846 910 834,
    .bin .add 849 558 846,
    .bin .mul 852 853 843,
    .bin .add 855 849 852,
    .bin .mul 1049 919 855,
    .bin .add 861 211 564,
    .bin .mul 864 910 861,
    .bin .add 867 558 864,
    .bin .add 870 792 867,
    .bin .mul 1050 919 870,
    .bin .add 876 211 279,
    .bin .mul 879 910 876,
    .bin .add 882 558 879,
    .bin .add 885 765 882,
    .bin .mul 1051 919 885,
    .bin .add 891 211 593,
    .bin .mul 894 910 891,
    .bin .add 897 558 894,
    .bin .add 900 852 897,
    .bin .mul 1052 919 900,
    .bin .add 906 211 246,
    .bin .mul 909 910 906,
    .bin .add 912 558 909,
    .bin .add 915 825 912,
    .bin .mul 1053 919 915,
    .immF 994 13803532857890570240,
    .bit .ge 37 1026 994,
    .and32 38 34 37,
    .immF 996 4580160821035794432,
    .bit .le 41 1026 996,
    .and32 42 38 41,
    .bit .ge 45 1027 994,
    .and32 46 42 45,
    .bit .le 49 1027 996,
    .and32 50 46 49,
    .bit .ge 53 1028 994,
    .and32 54 50 53,
    .bit .le 57 1028 996,
    .and32 58 54 57,
    .bit .ge 61 1029 994,
    .and32 62 58 61,
    .bit .le 65 1029 996,
    .and32 66 62 65,
    .bit .ge 69 1030 994,
    .and32 70 66 69,
    .bit .le 73 1030 996,
    .and32 74 70 73,
    .bit .ge 77 1031 994,
    .and32 78 74 77,
    .bit .le 81 1031 996,
    .and32 82 78 81,
    .bit .ge 85 1032 994,
    .and32 86 82 85,
    .bit .le 89 1032 996,
    .and32 90 86 89,
    .bit .ge 93 1033 994,
    .and32 94 90 93,
    .bit .le 97 1033 996,
    .and32 98 94 97,
    .bit .ge 101 1034 994,
    .and32 102 98 101,
    .bit .le 105 1034 996,
    .and32 106 102 105,
    .bit .ge 109 1025 994,
    .and32 110 106 109,
    .bit .le 113 1025 996,
    .and32 114 110 113,
    .bit .ge 117 1024 994,
    .and32 118 114 117,
    .bit .le 121 1024 996,
    .and32 122 118 121,
    .bit .ge 125 1023 994,
    .and32 126 122 125,
    .bit .le 129 1023 996,
    .and32 130 126 129,
    .bit .ge 133 1022 994,
    .and32 134 130 133,
    .bit .le 137 1022 996,
    .and32 138 134 137,
    .bit .ge 141 1021 994,
    .and32 142 138 141,
    .bit .le 145 1021 996,
    .and32 146 142 145,
    .bit .ge 149 1020 994,
    .and32 150 146 149,
    .bit .le 153 1020 996,
    .and32 154 150 153,
    .bit .ge 157 1019 994,
    .and32 158 154 157,
    .bit .le 161 1019 996,
    .and32 162 158 161,
    .bit .ge 165 1018 994,
    .and32 166 162 165,
    .bit .le 169 1018 996,
    .and32 170 166 169,
    .bit .ge 173 1017 994,
    .and32 174 170 173,
    .bit .le 177 1017 996,
    .and32 178 174 177,
    .bit .ge 181 1016 994,
    .and32 182 178 181,
    .bit .le 185 1016 996,
    .and32 198 182 185,
    .add32 196 196 1,
    .setpR .lt 3 196 8,
    .movF 1016 1053,
    .movF 1017 1052,
    .movF 1018 1051,
    .movF 1019 1050,
    .movF 1020 1049,
    .movF 1021 1048,
    .movF 1022 1047,
    .movF 1023 1046,
    .movF 1024 1045,
    .movF 1025 1044,
    .movF 1026 1043,
    .movF 1027 1042,
    .movF 1028 1041,
    .movF 1029 1040,
    .movF 1030 1039,
    .movF 1031 1038,
    .movF 1032 1037,
    .movF 1033 1036,
    .movF 1034 1035], .bra 3 3⟩,
  ⟨some 4, false, [
    .special 195 .tid,
    .special 194 .ntid,
    .special 193 .ctaid,
    .mad32 192 193 194 195,
    .param64 63 5,
    .param64 62 4,
    .cvta 34 62,
    .madw 36 192 152 34,
    .cvta 38 63,
    .madw 40 192 4 38,
    .stF 36 0 1043,
    .stF 36 8 1042,
    .stF 36 16 1041,
    .stF 36 24 1040,
    .stF 36 32 1039,
    .stF 36 40 1038,
    .stF 36 48 1037,
    .stF 36 56 1036,
    .stF 36 64 1035,
    .stF 36 72 1044,
    .stF 36 80 1045,
    .stF 36 88 1046,
    .stF 36 96 1047,
    .stF 36 104 1048,
    .stF 36 112 1049,
    .stF 36 120 1050,
    .stF 36 128 1051,
    .stF 36 136 1052,
    .stF 36 144 1053,
    .st32 40 0 198], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[19, 20, 39, 92, 141, 144, 160, 161, 162, 163, 180, 184, 185, 191, 227, 230, 309, 310, 311, 312],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 0, 0, 19, 20, 160, 161, 0, 163, 0, 38, 0, 0, 0, 39, 0, 0, 40, 0, 0, 41, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 0, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 0, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 0, 142, 143, 0, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 0, 181, 182, 183, 186, 0, 187, 188, 0, 189, 190, 0, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 0, 228, 229, 0, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(1026, (.val 0)), (1027, (.val 1)), (1028, (.val 2)), (1029, (.val 3)), (1030, (.val 4)), (1031, (.val 5)), (1032, (.val 6)), (1033, (.val 7)), (1034, (.val 8)), (1025, (.val 9)), (1024, (.val 10)), (1023, (.val 11)), (1022, (.val 12)), (1021, (.val 13)), (1020, (.val 14)), (1019, (.val 15)), (1018, (.val 16)), (1017, (.val 17)), (1016, (.val 18)), (107, (.val 163)), (101, (.val 160)), (99, (.val 19))], [(198, (.flg true 0)), (28, (.flg false 4123168604160)), (196, (.ctr 0)), (8, .TT)], []⟩,
  ⟨[(1043, (.val 0)), (1042, (.val 1)), (1041, (.val 2)), (1040, (.val 3)), (1039, (.val 4)), (1038, (.val 5)), (1037, (.val 6)), (1036, (.val 7)), (1035, (.val 8)), (1044, (.val 9)), (1045, (.val 10)), (1046, (.val 11)), (1047, (.val 12)), (1048, (.val 13)), (1049, (.val 14)), (1050, (.val 15)), (1051, (.val 16)), (1052, (.val 17)), (1053, (.val 18))], [(198, (.flg true 0))], []⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x55 x68 x80 x92 x141 x173 x175 x177 x178 x179 x180 x181 x182 x183 x184 x185 x186 x187 x188 x189 x190 x191 x192 x193 x194 x195 x196 x197 x198 x199 x200 x201 x202 x203 x204 x205 x206 x207 x208 x209 x210 x211 x212 x213 x214 x215 x216 x218 x219 x220 x221 x222 x223 x224 x225 x226 x227 x228 x229 x230 x231 x232 x233 x234 x235 x236 x237 x238 x239 x240 x241 x242 x243 x244 x245 x246 x247 x248 x250 x251 x252 x253 x254 x255 x256 x257 x258 x259 x260 x261 x262 x263 x264 x265 x266 x267 x268 x270 x271 x272 x273 x274 x275 x276 x277 x278 x279 x280 x281 x282 x283 x284 x285 x286 x287 x288 x289 x290 x291 x292 x293 x294 x295 x296 x297 x298 x299 x300 x301 x302 x303 x304 x305 x306 x307 x308 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 : ℝ)
    (ex21 : x21 = (s0 + s1))
    (ex22 : x22 = (s2 + x21))
    (ex23 : x23 = (s3 + x22))
    (ex24 : x24 = (s4 + x23))
    (ex25 : x25 = (s5 + x24))
    (ex26 : x26 = (s6 + x25))
    (ex27 : x27 = (s7 + x26))
    (ex28 : x28 = (s8 + x27))
    (ex29 : x29 = (s9 + x28))
    (ex30 : x30 = (s10 + x29))
    (ex31 : x31 = (s11 + x30))
    (ex32 : x32 = (s12 + x31))
    (ex33 : x33 = (s13 + x32))
    (ex34 : x34 = (s14 + x33))
    (ex35 : x35 = (s15 + x34))
    (ex36 : x36 = (s16 + x35))
    (ex37 : x37 = (s17 + x36))
    (ex38 : x38 = (s18 + x37))
    (ex92 : x92 = ((1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex141 : x141 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex178 : x178 = (x173 + x175))
    (ex179 : x179 = (x177 + x178))
    (ex180 : x180 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex181 : x181 = (x179 * x180))
    (ex182 : x182 = (x38 - x181))
    (ex183 : x183 = (x92 * x182))
    (ex184 : x184 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex185 : x185 = ((9:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex186 : x186 = (-x80))
    (ex187 : x187 = (x184 * x186))
    (ex188 : x188 = (x182 + x187))
    (ex189 : x189 = (x177 * x185))
    (ex190 : x190 = (x188 + x189))
    (ex191 : x191 = ((1:ℤ):ℝ)/((18:ℕ):ℝ))
    (ex192 : x192 = (x190 * x191))
    (ex193 : x193 = (x80 * x184))
    (ex194 : x194 = (x182 + x193))
    (ex195 : x195 = (x189 + x194))
    (ex196 : x196 = (x191 * x195))
    (ex197 : x197 = (-x68))
    (ex198 : x198 = (x184 * x197))
    (ex199 : x199 = (x182 + x198))
    (ex200 : x200 = (x175 * x185))
    (ex201 : x201 = (x199 + x200))
    (ex202 : x202 = (x191 * x201))
    (ex203 : x203 = (x68 * x184))
    (ex204 : x204 = (x182 + x203))
    (ex205 : x205 = (x200 + x204))
    (ex206 : x206 = (x191 * x205))
    (ex207 : x207 = (-x55))
    (ex208 : x208 = (x184 * x207))
    (ex209 : x209 = (x182 + x208))
    (ex210 : x210 = (x173 * x185))
    (ex211 : x211 = (x209 + x210))
    (ex212 : x212 = (x191 * x211))
    (ex213 : x213 = (x55 * x184))
    (ex214 : x214 = (x182 + x213))
    (ex215 : x215 = (x210 + x214))
    (ex216 : x216 = (x191 * x215))
    (ex219 : x219 = (x186 + x197))
    (ex220 : x220 = (x141 * x218))
    (ex221 : x221 = (x175 + x220))
    (ex222 : x222 = (x177 + x221))
    (ex223 : x223 = (x184 * x219))
    (ex224 : x224 = (x182 + x223))
    (ex225 : x225 = (x185 * x222))
    (ex226 : x226 = (x224 + x225))
    (ex227 : x227 = ((1:ℤ):ℝ)/((36:ℕ):ℝ))
    (ex228 : x228 = (x226 * x227))
    (ex229 : x229 = (x80 + x197))
    (ex230 : x230 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex231 : x231 = (x218 * x230))
    (ex232 : x232 = (x175 + x231))
    (ex233 : x233 = (x177 + x232))
    (ex234 : x234 = (x184 * x229))
    (ex235 : x235 = (x182 + x234))
    (ex236 : x236 = (x185 * x233))
    (ex237 : x237 = (x235 + x236))
    (ex238 : x238 = (x227 * x237))
    (ex239 : x239 = (x68 + x186))
    (ex240 : x240 = (x184 * x239))
    (ex241 : x241 = (x182 + x240))
    (ex242 : x242 = (x236 + x241))
    (ex243 : x243 = (x227 * x242))
    (ex244 : x244 = (x68 + x80))
    (ex245 : x245 = (x184 * x244))
    (ex246 : x246 = (x182 + x245))
    (ex247 : x247 = (x225 + x246))
    (ex248 : x248 = (x227 * x247))
    (ex251 : x251 = (x186 + x207))
    (ex252 : x252 = (x141 * x250))
    (ex253 : x253 = (x173 + x252))
    (ex254 : x254 = (x177 + x253))
    (ex255 : x255 = (x184 * x251))
    (ex256 : x256 = (x182 + x255))
    (ex257 : x257 = (x185 * x254))
    (ex258 : x258 = (x256 + x257))
    (ex259 : x259 = (x227 * x258))
    (ex260 : x260 = (x80 + x207))
    (ex261 : x261 = (x230 * x250))
    (ex262 : x262 = (x173 + x261))
    (ex263 : x263 = (x177 + x262))
    (ex264 : x264 = (x184 * x260))
    (ex265 : x265 = (x182 + x264))
    (ex266 : x266 = (x185 * x263))
    (ex267 : x267 = (x265 + x266))
    (ex268 : x268 = (x227 * x267))
    (ex271 : x271 = (x197 + x207))
    (ex272 : x272 = (x141 * x270))
    (ex273 : x273 = (x173 + x272))
    (ex274 : x274 = (x175 + x273))
    (ex275 : x275 = (x184 * x271))
    (ex276 : x276 = (x182 + x275))
    (ex277 : x277 = (x185 * x274))
    (ex278 : x278 = (x276 + x277))
    (ex279 : x279 = (x227 * x278))
    (ex280 : x280 = (x68 + x207))
    (ex281 : x281 = (x230 * x270))
    (ex282 : x282 = (x173 + x281))
    (ex283 : x283 = (x175 + x282))
    (ex284 : x284 = (x184 * x280))
    (ex285 : x285 = (x182 + x284))
    (ex286 : x286 = (x185 * x283))
    (ex287 : x287 = (x285 + x286))
    (ex288 : x288 = (x227 * x287))
    (ex289 : x289 = (x55 + x186))
    (ex290 : x290 = (x184 * x289))
    (ex291 : x291 = (x182 + x290))
    (ex292 : x292 = (x266 + x291))
    (ex293 : x293 = (x227 * x292))
    (ex294 : x294 = (x55 + x80))
    (ex295 : x295 = (x184 * x294))
    (ex296 : x296 = (x182 + x295))
    (ex297 : x297 = (x257 + x296))
    (ex298 : x298 = (x227 * x297))
    (ex299 : x299 = (x55 + x197))
    (ex300 : x300 = (x184 * x299))
    (ex301 : x301 = (x182 + x300))
    (ex302 : x302 = (x286 + x301))
    (ex303 : x303 = (x227 * x302))
    (ex304 : x304 = (x55 + x68))
    (ex305 : x305 = (x184 * x304))
    (ex306 : x306 = (x182 + x305))
    (ex307 : x307 = (x277 + x306))
    (ex308 : x308 = (x227 * x307))
    (ey0 : y0 = (x183 + x192))
    (ey1 : y1 = (x196 + y0))
    (ey2 : y2 = (x202 + y1))
    (ey3 : y3 = (x206 + y2))
    (ey4 : y4 = (x212 + y3))
    (ey5 : y5 = (x216 + y4))
    (ey6 : y6 = (x228 + y5))
    (ey7 : y7 = (x238 + y6))
    (ey8 : y8 = (x243 + y7))
    (ey9 : y9 = (x248 + y8))
    (ey10 : y10 = (x259 + y9))
    (ey11 : y11 = (x268 + y10))
    (ey12 : y12 = (x279 + y11))
    (ey13 : y13 = (x288 + y12))
    (ey14 : y14 = (x293 + y13))
    (ey15 : y15 = (x298 + y14))
    (ey16 : y16 = (x303 + y15))
    (ey17 : y17 = (x308 + y16))
    (ey18 : y18 = (s0 + s1))
    (ey19 : y19 = (s2 + y18))
    (ey20 : y20 = (s3 + y19))
    (ey21 : y21 = (s4 + y20))
    (ey22 : y22 = (s5 + y21))
    (ey23 : y23 = (s6 + y22))
    (ey24 : y24 = (s7 + y23))
    (ey25 : y25 = (s8 + y24))
    (ey26 : y26 = (s9 + y25))
    (ey27 : y27 = (s10 + y26))
    (ey28 : y28 = (s11 + y27))
    (ey29 : y29 = (s12 + y28))
    (ey30 : y30 = (s13 + y29))
    (ey31 : y31 = (s14 + y30))
    (ey32 : y32 = (s15 + y31))
    (ey33 : y33 = (s16 + y32))
    (ey34 : y34 = (s17 + y33))
    (ey35 : y35 = (s18 + y34))
    : y17 = y35 := by
  norm_num at ex141 ex180 ex184 ex185 ex191 ex227 ex230 ex92
  linear_combination (-1) * ey35 + (-1) * ey34 + (-1) * ey33 + (-1) * ey32 + (-1) * ey31 + (-1) * ey30 + (-1) * ey29 + (-1) * ey28 + (-1) * ey27 + (-1) * ey26 + (-1) * ey25 + (-1) * ey24 + (-1) * ey23 + (-1) * ey22 + (-1) * ey21 + (-1) * ey20 + (-1) * ey19 + (-1) * ey18 + ey17 + ey16 + ey15 + ey14 + ey13 + ey12 + ey11 + ey10 + ey9 + ey8 + ey7 + ey6 + ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + ex308 + (x226 + x237 + x242 + x247 + x258 + x267 + x278 + x287 + x292 + x297 + x302 + x307) * ex227 + (1/36) * ex307 + (1/36) * ex306 + (1/36) * ex305 + (1/18*x186 + 1/18*x197 + 1/18*x207 + 1/36*x219 + 1/36*x229 + 1/36*x239 + 1/36*x244 + 1/36*x251 + 1/36*x260 + 1/36*x271 + 1/36*x280 + 1/36*x289 + 1/36*x294 + 1/36*x299 + 1/36*x304 + 1/18*x55 + 1/18*x68 + 1/18*x80) * ex184 + (1/12) * ex304 + ex303 + (1/36) * ex302 + (1/36) * ex301 + (1/36) * ex300 + (1/12) * ex299 + ex298 + (1/36) * ex297 + (1/36) * ex296 + (1/36) * ex295 + (1/12) * ex294 + ex293 + (1/36) * ex292 + (1/36) * ex291 + (1/36) * ex290 + (1/12) * ex289 + ex288 + (1/36) * ex287 + (1/18) * ex286 + (1/9*x173 + 1/9*x175 + 1/9*x177 + 1/18*x222 + 1/18*x233 + 1/18*x254 + 1/18*x263 + 1/18*x274 + 1/18*x283) * ex185 + (1/36) * ex285 + (1/36) * ex284 + (1/4) * ex283 + (1/4) * ex282 + (1/4) * ex281 + (1/4*x218 + 1/4*x250 + 1/4*x270) * ex230 + (1/12) * ex280 + ex279 + (1/36) * ex278 + (1/18) * ex277 + (1/36) * ex276 + (1/36) * ex275 + (1/4) * ex274 + (1/4) * ex273 + (1/4) * ex272 + (1/4*x218 + 1/4*x250 + 1/4*x270) * ex141 + (1/12) * ex271 + ex268 + (1/36) * ex267 + (1/18) * ex266 + (1/36) * ex265 + (1/36) * ex264 + (1/4) * ex263 + (1/4) * ex262 + (1/4) * ex261 + (1/12) * ex260 + ex259 + (1/36) * ex258 + (1/18) * ex257 + (1/36) * ex256 + (1/36) * ex255 + (1/4) * ex254 + (1/4) * ex253 + (1/4) * ex252 + (1/12) * ex251 + ex248 + (1/36) * ex247 + (1/36) * ex246 + (1/36) * ex245 + (1/12) * ex244 + ex243 + (1/36) * ex242 + (1/36) * ex241 + (1/36) * ex240 + (1/12) * ex239 + ex238 + (1/36) * ex237 + (1/18) * ex236 + (1/36) * ex235 + (1/36) * ex234 + (1/4) * ex233 + (1/4) * ex232 + (1/4) * ex231 + (1/12) * ex229 + ex228 + (1/36) * ex226 + (1/18) * ex225 + (1/36) * ex224 + (1/36) * ex223 + (1/4) * ex222 + (1/4) * ex221 + (1/4) * ex220 + (1/12) * ex219 + ex216 + (x190 + x195 + x201 + x205 + x211 + x215) * ex191 + (1/18) * ex215 + (1/18) * ex214 + (1/18) * ex213 + ex212 + (1/18) * ex211 + (1/9) * ex210 + (1/18) * ex209 + (1/18) * ex208 + (1/2) * ex207 + ex206 + (1/18) * ex205 + (1/18) * ex204 + (1/18) * ex203 + ex202 + (1/18) * ex201 + (1/9) * ex200 + (1/18) * ex199 + (1/18) * ex198 + (1/2) * ex197 + ex196 + (1/18) * ex195 + (1/18) * ex194 + (1/18) * ex193 + ex192 + (1/18) * ex190 + (1/9) * ex189 + (1/18) * ex188 + (1/18) * ex187 + (1/2) * ex186 + ex183 + (x182) * ex92 + ex182 + (-1) * ex181 + (-x179) * ex180 + (-3/2) * ex179 + (-3/2) * ex178 + ex38 + ex37 + ex36 + ex35 + ex34 + ex33 + ex32 + ex31 + ex30 + ex29 + ex28 + ex27 + ex26 + ex25 + ex24 + ex23 + ex22 + ex21

/-- mass conservation -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 18) + ((n 17) + ((n 16) + ((n 15) + ((n 14) + ((n 13) + ((n 12) + ((n 11) + ((n 10) + ((n 9) + ((n 8) + ((n 7) + ((n 6) + ((n 5) + ((n 4) + ((n 3) + ((n 2) + ((n 0) + (n 1))))))))))))))))))) = ((s 18) + ((s 17) + ((s 16) + ((s 15) + ((s 14) + ((s 13) + ((s 12) + ((s 11) + ((s 10) + ((s 9) + ((s 8) + ((s 7) + ((s 6) + ((s 5) + ((s 4) + ((s 3) + ((s 2) + ((s 0) + (s 1)))))))))))))))))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 18 rfl), ← (Graph.state wf s u 17 rfl), ← (Graph.state wf s u 16 rfl), ← (Graph.state wf s u 15 rfl), ← (Graph.state wf s u 14 rfl), ← (Graph.state wf s u 13 rfl), ← (Graph.state wf s u 12 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 55) (g.valR s u 68) (g.valR s u 80) (g.valR s u 92) (g.valR s u 141) (g.valR s u 173) (g.valR s u 175) (g.valR s u 177) (g.valR s u 178) (g.valR s u 179) (g.valR s u 180) (g.valR s u 181) (g.valR s u 182) (g.valR s u 183) (g.valR s u 184) (g.valR s u 185) (g.valR s u 186) (g.valR s u 187) (g.valR s u 188) (g.valR s u 189) (g.valR s u 190) (g.valR s u 191) (g.valR s u 192) (g.valR s u 193) (g.valR s u 194) (g.valR s u 195) (g.valR s u 196) (g.valR s u 197) (g.valR s u 198) (g.valR s u 199) (g.valR s u 200) (g.valR s u 201) (g.valR s u 202) (g.valR s u 203) (g.valR s u 204) (g.valR s u 205) (g.valR s u 206) (g.valR s u 207) (g.valR s u 208) (g.valR s u 209) (g.valR s u 210) (g.valR s u 211) (g.valR s u 212) (g.valR s u 213) (g.valR s u 214) (g.valR s u 215) (g.valR s u 216) (g.valR s u 218) (g.valR s u 219) (g.valR s u 220) (g.valR s u 221) (g.valR s u 222) (g.valR s u 223) (g.valR s u 224) (g.valR s u 225) (g.valR s u 226) (g.valR s u 227) (g.valR s u 228) (g.valR s u 229) (g.valR s u 230) (g.valR s u 231) (g.valR s u 232) (g.valR s u 233) (g.valR s u 234) (g.valR s u 235) (g.valR s u 236) (g.valR s u 237) (g.valR s u 238) (g.valR s u 239) (g.valR s u 240) (g.valR s u 241) (g.valR s u 242) (g.valR s u 243) (g.valR s u 244) (g.valR s u 245) (g.valR s u 246) (g.valR s u 247) (g.valR s u 248) (g.valR s u 250) (g.valR s u 251) (g.valR s u 252) (g.valR s u 253) (g.valR s u 254) (g.valR s u 255) (g.valR s u 256) (g.valR s u 257) (g.valR s u 258) (g.valR s u 259) (g.valR s u 260) (g.valR s u 261) (g.valR s u 262) (g.valR s u 263) (g.valR s u 264) (g.valR s u 265) (g.valR s u 266) (g.valR s u 267) (g.valR s u 268) (g.valR s u 270) (g.valR s u 271) (g.valR s u 272) (g.valR s u 273) (g.valR s u 274) (g.valR s u 275) (g.valR s u 276) (g.valR s u 277) (g.valR s u 278) (g.valR s u 279) (g.valR s u 280) (g.valR s u 281) (g.valR s u 282) (g.valR s u 283) (g.valR s u 284) (g.valR s u 285) (g.valR s u 286) (g.valR s u 287) (g.valR s u 288) (g.valR s u 289) (g.valR s u 290) (g.valR s u 291) (g.valR s u 292) (g.valR s u 293) (g.valR s u 294) (g.valR s u 295) (g.valR s u 296) (g.valR s u 297) (g.valR s u 298) (g.valR s u 299) (g.valR s u 300) (g.valR s u 301) (g.valR s u 302) (g.valR s u 303) (g.valR s u 304) (g.valR s u 305) (g.valR s u 306) (g.valR s u 307) (g.valR s u 308) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 21 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 1 22 (.bin .add 2 21) rfl rfl) (Graph.row wf s u 2 23 (.bin .add 3 22) rfl rfl) (Graph.row wf s u 3 24 (.bin .add 4 23) rfl rfl) (Graph.row wf s u 4 25 (.bin .add 5 24) rfl rfl) (Graph.row wf s u 5 26 (.bin .add 6 25) rfl rfl) (Graph.row wf s u 6 27 (.bin .add 7 26) rfl rfl) (Graph.row wf s u 7 28 (.bin .add 8 27) rfl rfl) (Graph.row wf s u 8 29 (.bin .add 9 28) rfl rfl) (Graph.row wf s u 9 30 (.bin .add 10 29) rfl rfl) (Graph.row wf s u 10 31 (.bin .add 11 30) rfl rfl) (Graph.row wf s u 11 32 (.bin .add 12 31) rfl rfl) (Graph.row wf s u 12 33 (.bin .add 13 32) rfl rfl) (Graph.row wf s u 13 34 (.bin .add 14 33) rfl rfl) (Graph.row wf s u 14 35 (.bin .add 15 34) rfl rfl) (Graph.row wf s u 15 36 (.bin .add 16 35) rfl rfl) (Graph.row wf s u 16 37 (.bin .add 17 36) rfl rfl) (Graph.row wf s u 17 38 (.bin .add 18 37) rfl rfl) (Graph.row wf s u 71 92 (.lit 0x3fd5555555555555 (1) 3) rfl rfl) (Graph.row wf s u 120 141 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 157 178 (.bin .add 173 175) rfl rfl) (Graph.row wf s u 158 179 (.bin .add 177 178) rfl rfl) (Graph.row wf s u 159 180 (.lit 0x3ff8000000000000 (3) 2) rfl rfl) (Graph.row wf s u 160 181 (.bin .mul 179 180) rfl rfl) (Graph.row wf s u 161 182 (.bin .sub 38 181) rfl rfl) (Graph.row wf s u 162 183 (.bin .mul 92 182) rfl rfl) (Graph.row wf s u 163 184 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 164 185 (.lit 0x4012000000000000 (9) 2) rfl rfl) (Graph.row wf s u 165 186 (.una .neg 80) rfl rfl) (Graph.row wf s u 166 187 (.bin .mul 184 186) rfl rfl) (Graph.row wf s u 167 188 (.bin .add 182 187) rfl rfl) (Graph.row wf s u 168 189 (.bin .mul 177 185) rfl rfl) (Graph.row wf s u 169 190 (.bin .add 188 189) rfl rfl) (Graph.row wf s u 170 191 (.lit 0x3fac71c71c71c71c (1) 18) rfl rfl) (Graph.row wf s u 171 192 (.bin .mul 190 191) rfl rfl) (Graph.row wf s u 172 193 (.bin .mul 80 184) rfl rfl) (Graph.row wf s u 173 194 (.bin .add 182 193) rfl rfl) (Graph.row wf s u 174 195 (.bin .add 189 194) rfl rfl) (Graph.row wf s u 175 196 (.bin .mul 191 195) rfl rfl) (Graph.row wf s u 176 197 (.una .neg 68) rfl rfl) (Graph.row wf s u 177 198 (.bin .mul 184 197) rfl rfl) (Graph.row wf s u 178 199 (.bin .add 182 198) rfl rfl) (Graph.row wf s u 179 200 (.bin .mul 175 185) rfl rfl) (Graph.row wf s u 180 201 (.bin .add 199 200) rfl rfl) (Graph.row wf s u 181 202 (.bin .mul 191 201) rfl rfl) (Graph.row wf s u 182 203 (.bin .mul 68 184) rfl rfl) (Graph.row wf s u 183 204 (.bin .add 182 203) rfl rfl) (Graph.row wf s u 184 205 (.bin .add 200 204) rfl rfl) (Graph.row wf s u 185 206 (.bin .mul 191 205) rfl rfl) (Graph.row wf s u 186 207 (.una .neg 55) rfl rfl) (Graph.row wf s u 187 208 (.bin .mul 184 207) rfl rfl) (Graph.row wf s u 188 209 (.bin .add 182 208) rfl rfl) (Graph.row wf s u 189 210 (.bin .mul 173 185) rfl rfl) (Graph.row wf s u 190 211 (.bin .add 209 210) rfl rfl) (Graph.row wf s u 191 212 (.bin .mul 191 211) rfl rfl) (Graph.row wf s u 192 213 (.bin .mul 55 184) rfl rfl) (Graph.row wf s u 193 214 (.bin .add 182 213) rfl rfl) (Graph.row wf s u 194 215 (.bin .add 210 214) rfl rfl) (Graph.row wf s u 195 216 (.bin .mul 191 215) rfl rfl) (Graph.row wf s u 198 219 (.bin .add 186 197) rfl rfl) (Graph.row wf s u 199 220 (.bin .mul 141 218) rfl rfl) (Graph.row wf s u 200 221 (.bin .add 175 220) rfl rfl) (Graph.row wf s u 201 222 (.bin .add 177 221) rfl rfl) (Graph.row wf s u 202 223 (.bin .mul 184 219) rfl rfl) (Graph.row wf s u 203 224 (.bin .add 182 223) rfl rfl) (Graph.row wf s u 204 225 (.bin .mul 185 222) rfl rfl) (Graph.row wf s u 205 226 (.bin .add 224 225) rfl rfl) (Graph.row wf s u 206 227 (.lit 0x3f9c71c71c71c71c (1) 36) rfl rfl) (Graph.row wf s u 207 228 (.bin .mul 226 227) rfl rfl) (Graph.row wf s u 208 229 (.bin .add 80 197) rfl rfl) (Graph.row wf s u 209 230 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 210 231 (.bin .mul 218 230) rfl rfl) (Graph.row wf s u 211 232 (.bin .add 175 231) rfl rfl) (Graph.row wf s u 212 233 (.bin .add 177 232) rfl rfl) (Graph.row wf s u 213 234 (.bin .mul 184 229) rfl rfl) (Graph.row wf s u 214 235 (.bin .add 182 234) rfl rfl) (Graph.row wf s u 215 236 (.bin .mul 185 233) rfl rfl) (Graph.row wf s u 216 237 (.bin .add 235 236) rfl rfl) (Graph.row wf s u 217 238 (.bin .mul 227 237) rfl rfl) (Graph.row wf s u 218 239 (.bin .add 68 186) rfl rfl) (Graph.row wf s u 219 240 (.bin .mul 184 239) rfl rfl) (Graph.row wf s u 220 241 (.bin .add 182 240) rfl rfl) (Graph.row wf s u 221 242 (.bin .add 236 241) rfl rfl) (Graph.row wf s u 222 243 (.bin .mul 227 242) rfl rfl) (Graph.row wf s u 223 244 (.bin .add 68 80) rfl rfl) (Graph.row wf s u 224 245 (.bin .mul 184 244) rfl rfl) (Graph.row wf s u 225 246 (.bin .add 182 245) rfl rfl) (Graph.row wf s u 226 247 (.bin .add 225 246) rfl rfl) (Graph.row wf s u 227 248 (.bin .mul 227 247) rfl rfl) (Graph.row wf s u 230 251 (.bin .add 186 207) rfl rfl) (Graph.row wf s u 231 252 (.bin .mul 141 250) rfl rfl) (Graph.row wf s u 232 253 (.bin .add 173 252) rfl rfl) (Graph.row wf s u 233 254 (.bin .add 177 253) rfl rfl) (Graph.row wf s u 234 255 (.bin .mul 184 251) rfl rfl) (Graph.row wf s u 235 256 (.bin .add 182 255) rfl rfl) (Graph.row wf s u 236 257 (.bin .mul 185 254) rfl rfl) (Graph.row wf s u 237 258 (.bin .add 256 257) rfl rfl) (Graph.row wf s u 238 259 (.bin .mul 227 258) rfl rfl) (Graph.row wf s u 239 260 (.bin .add 80 207) rfl rfl) (Graph.row wf s u 240 261 (.bin .mul 230 250) rfl rfl) (Graph.row wf s u 241 262 (.bin .add 173 261) rfl rfl) (Graph.row wf s u 242 263 (.bin .add 177 262) rfl rfl) (Graph.row wf s u 243 264 (.bin .mul 184 260) rfl rfl) (Graph.row wf s u 244 265 (.bin .add 182 264) rfl rfl) (Graph.row wf s u 245 266 (.bin .mul 185 263) rfl rfl) (Graph.row wf s u 246 267 (.bin .add 265 266) rfl rfl) (Graph.row wf s u 247 268 (.bin .mul 227 267) rfl rfl) (Graph.row wf s u 250 271 (.bin .add 197 207) rfl rfl) (Graph.row wf s u 251 272 (.bin .mul 141 270) rfl rfl) (Graph.row wf s u 252 273 (.bin .add 173 272) rfl rfl) (Graph.row wf s u 253 274 (.bin .add 175 273) rfl rfl) (Graph.row wf s u 254 275 (.bin .mul 184 271) rfl rfl) (Graph.row wf s u 255 276 (.bin .add 182 275) rfl rfl) (Graph.row wf s u 256 277 (.bin .mul 185 274) rfl rfl) (Graph.row wf s u 257 278 (.bin .add 276 277) rfl rfl) (Graph.row wf s u 258 279 (.bin .mul 227 278) rfl rfl) (Graph.row wf s u 259 280 (.bin .add 68 207) rfl rfl) (Graph.row wf s u 260 281 (.bin .mul 230 270) rfl rfl) (Graph.row wf s u 261 282 (.bin .add 173 281) rfl rfl) (Graph.row wf s u 262 283 (.bin .add 175 282) rfl rfl) (Graph.row wf s u 263 284 (.bin .mul 184 280) rfl rfl) (Graph.row wf s u 264 285 (.bin .add 182 284) rfl rfl) (Graph.row wf s u 265 286 (.bin .mul 185 283) rfl rfl) (Graph.row wf s u 266 287 (.bin .add 285 286) rfl rfl) (Graph.row wf s u 267 288 (.bin .mul 227 287) rfl rfl) (Graph.row wf s u 268 289 (.bin .add 55 186) rfl rfl) (Graph.row wf s u 269 290 (.bin .mul 184 289) rfl rfl) (Graph.row wf s u 270 291 (.bin .add 182 290) rfl rfl) (Graph.row wf s u 271 292 (.bin .add 266 291) rfl rfl) (Graph.row wf s u 272 293 (.bin .mul 227 292) rfl rfl) (Graph.row wf s u 273 294 (.bin .add 55 80) rfl rfl) (Graph.row wf s u 274 295 (.bin .mul 184 294) rfl rfl) (Graph.row wf s u 275 296 (.bin .add 182 295) rfl rfl) (Graph.row wf s u 276 297 (.bin .add 257 296) rfl rfl) (Graph.row wf s u 277 298 (.bin .mul 227 297) rfl rfl) (Graph.row wf s u 278 299 (.bin .add 55 197) rfl rfl) (Graph.row wf s u 279 300 (.bin .mul 184 299) rfl rfl) (Graph.row wf s u 280 301 (.bin .add 182 300) rfl rfl) (Graph.row wf s u 281 302 (.bin .add 286 301) rfl rfl) (Graph.row wf s u 282 303 (.bin .mul 227 302) rfl rfl) (Graph.row wf s u 283 304 (.bin .add 55 68) rfl rfl) (Graph.row wf s u 284 305 (.bin .mul 184 304) rfl rfl) (Graph.row wf s u 285 306 (.bin .add 182 305) rfl rfl) (Graph.row wf s u 286 307 (.bin .add 277 306) rfl rfl) (Graph.row wf s u 287 308 (.bin .mul 227 307) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s5 s6 s11 s12 s13 s14 s15 s16 s17 s18 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x68 x80 x182 x184 x186 x191 x197 x207 x208 x209 x210 x211 x212 x213 x214 x215 x216 x227 x251 x255 x256 x257 x258 x259 x260 x264 x265 x266 x267 x268 x271 x275 x276 x277 x278 x279 x280 x284 x285 x286 x287 x288 x289 x290 x291 x292 x293 x294 x295 x296 x297 x298 x299 x300 x301 x302 x303 x304 x305 x306 x307 x308 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 : ℝ)
    (ex42 : x42 = (-s5))
    (ex43 : x43 = (s6 + x42))
    (ex44 : x44 = (-s11))
    (ex45 : x45 = (x43 + x44))
    (ex46 : x46 = (-s12))
    (ex47 : x47 = (x45 + x46))
    (ex48 : x48 = (-s13))
    (ex49 : x49 = (x47 + x48))
    (ex50 : x50 = (-s14))
    (ex51 : x51 = (x49 + x50))
    (ex52 : x52 = (s15 + x51))
    (ex53 : x53 = (s16 + x52))
    (ex54 : x54 = (s17 + x53))
    (ex55 : x55 = (s18 + x54))
    (ex184 : x184 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex191 : x191 = ((1:ℤ):ℝ)/((18:ℕ):ℝ))
    (ex207 : x207 = (-x55))
    (ex208 : x208 = (x184 * x207))
    (ex209 : x209 = (x182 + x208))
    (ex211 : x211 = (x209 + x210))
    (ex212 : x212 = (x191 * x211))
    (ex213 : x213 = (x55 * x184))
    (ex214 : x214 = (x182 + x213))
    (ex215 : x215 = (x210 + x214))
    (ex216 : x216 = (x191 * x215))
    (ex227 : x227 = ((1:ℤ):ℝ)/((36:ℕ):ℝ))
    (ex251 : x251 = (x186 + x207))
    (ex255 : x255 = (x184 * x251))
    (ex256 : x256 = (x182 + x255))
    (ex258 : x258 = (x256 + x257))
    (ex259 : x259 = (x227 * x258))
    (ex260 : x260 = (x80 + x207))
    (ex264 : x264 = (x184 * x260))
    (ex265 : x265 = (x182 + x264))
    (ex267 : x267 = (x265 + x266))
    (ex268 : x268 = (x227 * x267))
    (ex271 : x271 = (x197 + x207))
    (ex275 : x275 = (x184 * x271))
    (ex276 : x276 = (x182 + x275))
    (ex278 : x278 = (x276 + x277))
    (ex279 : x279 = (x227 * x278))
    (ex280 : x280 = (x68 + x207))
    (ex284 : x284 = (x184 * x280))
    (ex285 : x285 = (x182 + x284))
    (ex287 : x287 = (x285 + x286))
    (ex288 : x288 = (x227 * x287))
    (ex289 : x289 = (x55 + x186))
    (ex290 : x290 = (x184 * x289))
    (ex291 : x291 = (x182 + x290))
    (ex292 : x292 = (x266 + x291))
    (ex293 : x293 = (x227 * x292))
    (ex294 : x294 = (x55 + x80))
    (ex295 : x295 = (x184 * x294))
    (ex296 : x296 = (x182 + x295))
    (ex297 : x297 = (x257 + x296))
    (ex298 : x298 = (x227 * x297))
    (ex299 : x299 = (x55 + x197))
    (ex300 : x300 = (x184 * x299))
    (ex301 : x301 = (x182 + x300))
    (ex302 : x302 = (x286 + x301))
    (ex303 : x303 = (x227 * x302))
    (ex304 : x304 = (x55 + x68))
    (ex305 : x305 = (x184 * x304))
    (ex306 : x306 = (x182 + x305))
    (ex307 : x307 = (x277 + x306))
    (ex308 : x308 = (x227 * x307))
    (ey0 : y0 = (-x212))
    (ey1 : y1 = (x216 + y0))
    (ey2 : y2 = (-x259))
    (ey3 : y3 = (y1 + y2))
    (ey4 : y4 = (-x268))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (-x279))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (-x288))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (x293 + y9))
    (ey11 : y11 = (x298 + y10))
    (ey12 : y12 = (x303 + y11))
    (ey13 : y13 = (x308 + y12))
    (ey14 : y14 = (-s5))
    (ey15 : y15 = (s6 + y14))
    (ey16 : y16 = (-s11))
    (ey17 : y17 = (y15 + y16))
    (ey18 : y18 = (-s12))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (-s13))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (-s14))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (s15 + y23))
    (ey25 : y25 = (s16 + y24))
    (ey26 : y26 = (s17 + y25))
    (ey27 : y27 = (s18 + y26))
    : y13 = y27 := by
  norm_num at ex184 ex191 ex227
  linear_combination (-1) * ey27 + (-1) * ey26 + (-1) * ey25 + (-1) * ey24 + (-1) * ey23 + (-1) * ey22 + (-1) * ey21 + (-1) * ey20 + (-1) * ey19 + (-1) * ey18 + (-1) * ey17 + (-1) * ey16 + (-1) * ey15 + (-1) * ey14 + ey13 + ey12 + ey11 + ey10 + ey9 + ey8 + ey7 + ey6 + ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + ex308 + (-x258 - x267 - x278 - x287 + x292 + x297 + x302 + x307) * ex227 + (1/36) * ex307 + (1/36) * ex306 + (1/36) * ex305 + (-1/18*x207 - 1/36*x251 - 1/36*x260 - 1/36*x271 - 1/36*x280 + 1/36*x289 + 1/36*x294 + 1/36*x299 + 1/36*x304 + 1/18*x55) * ex184 + (1/12) * ex304 + ex303 + (1/36) * ex302 + (1/36) * ex301 + (1/36) * ex300 + (1/12) * ex299 + ex298 + (1/36) * ex297 + (1/36) * ex296 + (1/36) * ex295 + (1/12) * ex294 + ex293 + (1/36) * ex292 + (1/36) * ex291 + (1/36) * ex290 + (1/12) * ex289 + (-1) * ex288 + (-1/36) * ex287 + (-1/36) * ex285 + (-1/36) * ex284 + (-1/12) * ex280 + (-1) * ex279 + (-1/36) * ex278 + (-1/36) * ex276 + (-1/36) * ex275 + (-1/12) * ex271 + (-1) * ex268 + (-1/36) * ex267 + (-1/36) * ex265 + (-1/36) * ex264 + (-1/12) * ex260 + (-1) * ex259 + (-1/36) * ex258 + (-1/36) * ex256 + (-1/36) * ex255 + (-1/12) * ex251 + ex216 + (-x211 + x215) * ex191 + (1/18) * ex215 + (1/18) * ex214 + (1/18) * ex213 + (-1) * ex212 + (-1/18) * ex211 + (-1/18) * ex209 + (-1/18) * ex208 + (-1/2) * ex207 + ex55 + ex54 + ex53 + ex52 + ex51 + ex50 + ex49 + ex48 + ex47 + ex46 + ex45 + ex44 + ex43 + ex42

/-- momentum x conservation -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 18) + ((n 17) + ((n 16) + ((n 15) + ((((((n 6) + (-(n 5))) + (-(n 11))) + (-(n 12))) + (-(n 13))) + (-(n 14))))))) = ((s 18) + ((s 17) + ((s 16) + ((s 15) + ((((((s 6) + (-(s 5))) + (-(s 11))) + (-(s 12))) + (-(s 13))) + (-(s 14)))))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 18 rfl), ← (Graph.state wf s u 17 rfl), ← (Graph.state wf s u 16 rfl), ← (Graph.state wf s u 15 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 12 rfl), ← (Graph.state wf s u 13 rfl), ← (Graph.state wf s u 14 rfl)]
  exact core1 (g.valR s u 5) (g.valR s u 6) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 68) (g.valR s u 80) (g.valR s u 182) (g.valR s u 184) (g.valR s u 186) (g.valR s u 191) (g.valR s u 197) (g.valR s u 207) (g.valR s u 208) (g.valR s u 209) (g.valR s u 210) (g.valR s u 211) (g.valR s u 212) (g.valR s u 213) (g.valR s u 214) (g.valR s u 215) (g.valR s u 216) (g.valR s u 227) (g.valR s u 251) (g.valR s u 255) (g.valR s u 256) (g.valR s u 257) (g.valR s u 258) (g.valR s u 259) (g.valR s u 260) (g.valR s u 264) (g.valR s u 265) (g.valR s u 266) (g.valR s u 267) (g.valR s u 268) (g.valR s u 271) (g.valR s u 275) (g.valR s u 276) (g.valR s u 277) (g.valR s u 278) (g.valR s u 279) (g.valR s u 280) (g.valR s u 284) (g.valR s u 285) (g.valR s u 286) (g.valR s u 287) (g.valR s u 288) (g.valR s u 289) (g.valR s u 290) (g.valR s u 291) (g.valR s u 292) (g.valR s u 293) (g.valR s u 294) (g.valR s u 295) (g.valR s u 296) (g.valR s u 297) (g.valR s u 298) (g.valR s u 299) (g.valR s u 300) (g.valR s u 301) (g.valR s u 302) (g.valR s u 303) (g.valR s u 304) (g.valR s u 305) (g.valR s u 306) (g.valR s u 307) (g.valR s u 308) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 21 42 (.una .neg 5) rfl rfl) (Graph.row wf s u 22 43 (.bin .add 6 42) rfl rfl) (Graph.row wf s u 23 44 (.una .neg 11) rfl rfl) (Graph.row wf s u 24 45 (.bin .add 43 44) rfl rfl) (Graph.row wf s u 25 46 (.una .neg 12) rfl rfl) (Graph.row wf s u 26 47 (.bin .add 45 46) rfl rfl) (Graph.row wf s u 27 48 (.una .neg 13) rfl rfl) (Graph.row wf s u 28 49 (.bin .add 47 48) rfl rfl) (Graph.row wf s u 29 50 (.una .neg 14) rfl rfl) (Graph.row wf s u 30 51 (.bin .add 49 50) rfl rfl) (Graph.row wf s u 31 52 (.bin .add 15 51) rfl rfl) (Graph.row wf s u 32 53 (.bin .add 16 52) rfl rfl) (Graph.row wf s u 33 54 (.bin .add 17 53) rfl rfl) (Graph.row wf s u 34 55 (.bin .add 18 54) rfl rfl) (Graph.row wf s u 163 184 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 170 191 (.lit 0x3fac71c71c71c71c (1) 18) rfl rfl) (Graph.row wf s u 186 207 (.una .neg 55) rfl rfl) (Graph.row wf s u 187 208 (.bin .mul 184 207) rfl rfl) (Graph.row wf s u 188 209 (.bin .add 182 208) rfl rfl) (Graph.row wf s u 190 211 (.bin .add 209 210) rfl rfl) (Graph.row wf s u 191 212 (.bin .mul 191 211) rfl rfl) (Graph.row wf s u 192 213 (.bin .mul 55 184) rfl rfl) (Graph.row wf s u 193 214 (.bin .add 182 213) rfl rfl) (Graph.row wf s u 194 215 (.bin .add 210 214) rfl rfl) (Graph.row wf s u 195 216 (.bin .mul 191 215) rfl rfl) (Graph.row wf s u 206 227 (.lit 0x3f9c71c71c71c71c (1) 36) rfl rfl) (Graph.row wf s u 230 251 (.bin .add 186 207) rfl rfl) (Graph.row wf s u 234 255 (.bin .mul 184 251) rfl rfl) (Graph.row wf s u 235 256 (.bin .add 182 255) rfl rfl) (Graph.row wf s u 237 258 (.bin .add 256 257) rfl rfl) (Graph.row wf s u 238 259 (.bin .mul 227 258) rfl rfl) (Graph.row wf s u 239 260 (.bin .add 80 207) rfl rfl) (Graph.row wf s u 243 264 (.bin .mul 184 260) rfl rfl) (Graph.row wf s u 244 265 (.bin .add 182 264) rfl rfl) (Graph.row wf s u 246 267 (.bin .add 265 266) rfl rfl) (Graph.row wf s u 247 268 (.bin .mul 227 267) rfl rfl) (Graph.row wf s u 250 271 (.bin .add 197 207) rfl rfl) (Graph.row wf s u 254 275 (.bin .mul 184 271) rfl rfl) (Graph.row wf s u 255 276 (.bin .add 182 275) rfl rfl) (Graph.row wf s u 257 278 (.bin .add 276 277) rfl rfl) (Graph.row wf s u 258 279 (.bin .mul 227 278) rfl rfl) (Graph.row wf s u 259 280 (.bin .add 68 207) rfl rfl) (Graph.row wf s u 263 284 (.bin .mul 184 280) rfl rfl) (Graph.row wf s u 264 285 (.bin .add 182 284) rfl rfl) (Graph.row wf s u 266 287 (.bin .add 285 286) rfl rfl) (Graph.row wf s u 267 288 (.bin .mul 227 287) rfl rfl) (Graph.row wf s u 268 289 (.bin .add 55 186) rfl rfl) (Graph.row wf s u 269 290 (.bin .mul 184 289) rfl rfl) (Graph.row wf s u 270 291 (.bin .add 182 290) rfl rfl) (Graph.row wf s u 271 292 (.bin .add 266 291) rfl rfl) (Graph.row wf s u 272 293 (.bin .mul 227 292) rfl rfl) (Graph.row wf s u 273 294 (.bin .add 55 80) rfl rfl) (Graph.row wf s u 274 295 (.bin .mul 184 294) rfl rfl) (Graph.row wf s u 275 296 (.bin .add 182 295) rfl rfl) (Graph.row wf s u 276 297 (.bin .add 257 296) rfl rfl) (Graph.row wf s u 277 298 (.bin .mul 227 297) rfl rfl) (Graph.row wf s u 278 299 (.bin .add 55 197) rfl rfl) (Graph.row wf s u 279 300 (.bin .mul 184 299) rfl rfl) (Graph.row wf s u 280 301 (.bin .add 182 300) rfl rfl) (Graph.row wf s u 281 302 (.bin .add 286 301) rfl rfl) (Graph.row wf s u 282 303 (.bin .mul 227 302) rfl rfl) (Graph.row wf s u 283 304 (.bin .add 55 68) rfl rfl) (Graph.row wf s u 284 305 (.bin .mul 184 304) rfl rfl) (Graph.row wf s u 285 306 (.bin .add 182 305) rfl rfl) (Graph.row wf s u 286 307 (.bin .add 277 306) rfl rfl) (Graph.row wf s u 287 308 (.bin .mul 227 307) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s3 s4 s7 s8 s9 s10 s13 s14 s17 s18 x48 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x80 x182 x184 x186 x191 x197 x198 x199 x200 x201 x202 x203 x204 x205 x206 x207 x219 x223 x224 x225 x226 x227 x228 x229 x234 x235 x236 x237 x238 x239 x240 x241 x242 x243 x244 x245 x246 x247 x248 x271 x275 x276 x277 x278 x279 x280 x284 x285 x286 x287 x288 x299 x300 x301 x302 x303 x304 x305 x306 x307 x308 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 : ℝ)
    (ex48 : x48 = (-s13))
    (ex56 : x56 = (-s3))
    (ex57 : x57 = (s4 + x56))
    (ex58 : x58 = (-s7))
    (ex59 : x59 = (x57 + x58))
    (ex60 : x60 = (-s8))
    (ex61 : x61 = (x59 + x60))
    (ex62 : x62 = (s9 + x61))
    (ex63 : x63 = (s10 + x62))
    (ex64 : x64 = (x48 + x63))
    (ex65 : x65 = (s14 + x64))
    (ex66 : x66 = (-s17))
    (ex67 : x67 = (x65 + x66))
    (ex68 : x68 = (s18 + x67))
    (ex184 : x184 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex191 : x191 = ((1:ℤ):ℝ)/((18:ℕ):ℝ))
    (ex197 : x197 = (-x68))
    (ex198 : x198 = (x184 * x197))
    (ex199 : x199 = (x182 + x198))
    (ex201 : x201 = (x199 + x200))
    (ex202 : x202 = (x191 * x201))
    (ex203 : x203 = (x68 * x184))
    (ex204 : x204 = (x182 + x203))
    (ex205 : x205 = (x200 + x204))
    (ex206 : x206 = (x191 * x205))
    (ex219 : x219 = (x186 + x197))
    (ex223 : x223 = (x184 * x219))
    (ex224 : x224 = (x182 + x223))
    (ex226 : x226 = (x224 + x225))
    (ex227 : x227 = ((1:ℤ):ℝ)/((36:ℕ):ℝ))
    (ex228 : x228 = (x226 * x227))
    (ex229 : x229 = (x80 + x197))
    (ex234 : x234 = (x184 * x229))
    (ex235 : x235 = (x182 + x234))
    (ex237 : x237 = (x235 + x236))
    (ex238 : x238 = (x227 * x237))
    (ex239 : x239 = (x68 + x186))
    (ex240 : x240 = (x184 * x239))
    (ex241 : x241 = (x182 + x240))
    (ex242 : x242 = (x236 + x241))
    (ex243 : x243 = (x227 * x242))
    (ex244 : x244 = (x68 + x80))
    (ex245 : x245 = (x184 * x244))
    (ex246 : x246 = (x182 + x245))
    (ex247 : x247 = (x225 + x246))
    (ex248 : x248 = (x227 * x247))
    (ex271 : x271 = (x197 + x207))
    (ex275 : x275 = (x184 * x271))
    (ex276 : x276 = (x182 + x275))
    (ex278 : x278 = (x276 + x277))
    (ex279 : x279 = (x227 * x278))
    (ex280 : x280 = (x68 + x207))
    (ex284 : x284 = (x184 * x280))
    (ex285 : x285 = (x182 + x284))
    (ex287 : x287 = (x285 + x286))
    (ex288 : x288 = (x227 * x287))
    (ex299 : x299 = (x55 + x197))
    (ex300 : x300 = (x184 * x299))
    (ex301 : x301 = (x182 + x300))
    (ex302 : x302 = (x286 + x301))
    (ex303 : x303 = (x227 * x302))
    (ex304 : x304 = (x55 + x68))
    (ex305 : x305 = (x184 * x304))
    (ex306 : x306 = (x182 + x305))
    (ex307 : x307 = (x277 + x306))
    (ex308 : x308 = (x227 * x307))
    (ey0 : y0 = (-x279))
    (ey1 : y1 = (-x202))
    (ey2 : y2 = (x206 + y1))
    (ey3 : y3 = (-x228))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (-x238))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (x243 + y6))
    (ey8 : y8 = (x248 + y7))
    (ey9 : y9 = (y0 + y8))
    (ey10 : y10 = (x288 + y9))
    (ey11 : y11 = (-x303))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (x308 + y12))
    (ey14 : y14 = (-s13))
    (ey15 : y15 = (-s3))
    (ey16 : y16 = (s4 + y15))
    (ey17 : y17 = (-s7))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (-s8))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (s9 + y20))
    (ey22 : y22 = (s10 + y21))
    (ey23 : y23 = (y14 + y22))
    (ey24 : y24 = (s14 + y23))
    (ey25 : y25 = (-s17))
    (ey26 : y26 = (y24 + y25))
    (ey27 : y27 = (s18 + y26))
    : y13 = y27 := by
  norm_num at ex184 ex191 ex227
  linear_combination (-1) * ey27 + (-1) * ey26 + (-1) * ey25 + (-1) * ey24 + (-1) * ey23 + (-1) * ey22 + (-1) * ey21 + (-1) * ey20 + (-1) * ey19 + (-1) * ey18 + (-1) * ey17 + (-1) * ey16 + (-1) * ey15 + (-1) * ey14 + ey13 + ey12 + ey11 + ey10 + ey9 + ey8 + ey7 + ey6 + ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + ex308 + (-x226 - x237 + x242 + x247 - x278 + x287 - x302 + x307) * ex227 + (1/36) * ex307 + (1/36) * ex306 + (1/36) * ex305 + (-1/18*x197 - 1/36*x219 - 1/36*x229 + 1/36*x239 + 1/36*x244 - 1/36*x271 + 1/36*x280 - 1/36*x299 + 1/36*x304 + 1/18*x68) * ex184 + (1/12) * ex304 + (-1) * ex303 + (-1/36) * ex302 + (-1/36) * ex301 + (-1/36) * ex300 + (-1/12) * ex299 + ex288 + (1/36) * ex287 + (1/36) * ex285 + (1/36) * ex284 + (1/12) * ex280 + (-1) * ex279 + (-1/36) * ex278 + (-1/36) * ex276 + (-1/36) * ex275 + (-1/12) * ex271 + ex248 + (1/36) * ex247 + (1/36) * ex246 + (1/36) * ex245 + (1/12) * ex244 + ex243 + (1/36) * ex242 + (1/36) * ex241 + (1/36) * ex240 + (1/12) * ex239 + (-1) * ex238 + (-1/36) * ex237 + (-1/36) * ex235 + (-1/36) * ex234 + (-1/12) * ex229 + (-1) * ex228 + (-1/36) * ex226 + (-1/36) * ex224 + (-1/36) * ex223 + (-1/12) * ex219 + ex206 + (-x201 + x205) * ex191 + (1/18) * ex205 + (1/18) * ex204 + (1/18) * ex203 + (-1) * ex202 + (-1/18) * ex201 + (-1/18) * ex199 + (-1/18) * ex198 + (-1/2) * ex197 + ex68 + ex67 + ex66 + ex65 + ex64 + ex63 + ex62 + ex61 + ex60 + ex59 + ex58 + ex57 + ex56 + ex48

/-- momentum y conservation -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 18) + (((n 14) + ((-(n 13)) + ((n 10) + ((n 9) + ((((n 4) + (-(n 3))) + (-(n 7))) + (-(n 8))))))) + (-(n 17)))) = ((s 18) + (((s 14) + ((-(s 13)) + ((s 10) + ((s 9) + ((((s 4) + (-(s 3))) + (-(s 7))) + (-(s 8))))))) + (-(s 17))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 18 rfl), ← (Graph.state wf s u 14 rfl), ← (Graph.state wf s u 13 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 17 rfl)]
  exact core2 (g.valR s u 3) (g.valR s u 4) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 13) (g.valR s u 14) (g.valR s u 17) (g.valR s u 18) (g.valR s u 48) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 80) (g.valR s u 182) (g.valR s u 184) (g.valR s u 186) (g.valR s u 191) (g.valR s u 197) (g.valR s u 198) (g.valR s u 199) (g.valR s u 200) (g.valR s u 201) (g.valR s u 202) (g.valR s u 203) (g.valR s u 204) (g.valR s u 205) (g.valR s u 206) (g.valR s u 207) (g.valR s u 219) (g.valR s u 223) (g.valR s u 224) (g.valR s u 225) (g.valR s u 226) (g.valR s u 227) (g.valR s u 228) (g.valR s u 229) (g.valR s u 234) (g.valR s u 235) (g.valR s u 236) (g.valR s u 237) (g.valR s u 238) (g.valR s u 239) (g.valR s u 240) (g.valR s u 241) (g.valR s u 242) (g.valR s u 243) (g.valR s u 244) (g.valR s u 245) (g.valR s u 246) (g.valR s u 247) (g.valR s u 248) (g.valR s u 271) (g.valR s u 275) (g.valR s u 276) (g.valR s u 277) (g.valR s u 278) (g.valR s u 279) (g.valR s u 280) (g.valR s u 284) (g.valR s u 285) (g.valR s u 286) (g.valR s u 287) (g.valR s u 288) (g.valR s u 299) (g.valR s u 300) (g.valR s u 301) (g.valR s u 302) (g.valR s u 303) (g.valR s u 304) (g.valR s u 305) (g.valR s u 306) (g.valR s u 307) (g.valR s u 308) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 27 48 (.una .neg 13) rfl rfl) (Graph.row wf s u 35 56 (.una .neg 3) rfl rfl) (Graph.row wf s u 36 57 (.bin .add 4 56) rfl rfl) (Graph.row wf s u 37 58 (.una .neg 7) rfl rfl) (Graph.row wf s u 38 59 (.bin .add 57 58) rfl rfl) (Graph.row wf s u 39 60 (.una .neg 8) rfl rfl) (Graph.row wf s u 40 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s u 41 62 (.bin .add 9 61) rfl rfl) (Graph.row wf s u 42 63 (.bin .add 10 62) rfl rfl) (Graph.row wf s u 43 64 (.bin .add 48 63) rfl rfl) (Graph.row wf s u 44 65 (.bin .add 14 64) rfl rfl) (Graph.row wf s u 45 66 (.una .neg 17) rfl rfl) (Graph.row wf s u 46 67 (.bin .add 65 66) rfl rfl) (Graph.row wf s u 47 68 (.bin .add 18 67) rfl rfl) (Graph.row wf s u 163 184 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 170 191 (.lit 0x3fac71c71c71c71c (1) 18) rfl rfl) (Graph.row wf s u 176 197 (.una .neg 68) rfl rfl) (Graph.row wf s u 177 198 (.bin .mul 184 197) rfl rfl) (Graph.row wf s u 178 199 (.bin .add 182 198) rfl rfl) (Graph.row wf s u 180 201 (.bin .add 199 200) rfl rfl) (Graph.row wf s u 181 202 (.bin .mul 191 201) rfl rfl) (Graph.row wf s u 182 203 (.bin .mul 68 184) rfl rfl) (Graph.row wf s u 183 204 (.bin .add 182 203) rfl rfl) (Graph.row wf s u 184 205 (.bin .add 200 204) rfl rfl) (Graph.row wf s u 185 206 (.bin .mul 191 205) rfl rfl) (Graph.row wf s u 198 219 (.bin .add 186 197) rfl rfl) (Graph.row wf s u 202 223 (.bin .mul 184 219) rfl rfl) (Graph.row wf s u 203 224 (.bin .add 182 223) rfl rfl) (Graph.row wf s u 205 226 (.bin .add 224 225) rfl rfl) (Graph.row wf s u 206 227 (.lit 0x3f9c71c71c71c71c (1) 36) rfl rfl) (Graph.row wf s u 207 228 (.bin .mul 226 227) rfl rfl) (Graph.row wf s u 208 229 (.bin .add 80 197) rfl rfl) (Graph.row wf s u 213 234 (.bin .mul 184 229) rfl rfl) (Graph.row wf s u 214 235 (.bin .add 182 234) rfl rfl) (Graph.row wf s u 216 237 (.bin .add 235 236) rfl rfl) (Graph.row wf s u 217 238 (.bin .mul 227 237) rfl rfl) (Graph.row wf s u 218 239 (.bin .add 68 186) rfl rfl) (Graph.row wf s u 219 240 (.bin .mul 184 239) rfl rfl) (Graph.row wf s u 220 241 (.bin .add 182 240) rfl rfl) (Graph.row wf s u 221 242 (.bin .add 236 241) rfl rfl) (Graph.row wf s u 222 243 (.bin .mul 227 242) rfl rfl) (Graph.row wf s u 223 244 (.bin .add 68 80) rfl rfl) (Graph.row wf s u 224 245 (.bin .mul 184 244) rfl rfl) (Graph.row wf s u 225 246 (.bin .add 182 245) rfl rfl) (Graph.row wf s u 226 247 (.bin .add 225 246) rfl rfl) (Graph.row wf s u 227 248 (.bin .mul 227 247) rfl rfl) (Graph.row wf s u 250 271 (.bin .add 197 207) rfl rfl) (Graph.row wf s u 254 275 (.bin .mul 184 271) rfl rfl) (Graph.row wf s u 255 276 (.bin .add 182 275) rfl rfl) (Graph.row wf s u 257 278 (.bin .add 276 277) rfl rfl) (Graph.row wf s u 258 279 (.bin .mul 227 278) rfl rfl) (Graph.row wf s u 259 280 (.bin .add 68 207) rfl rfl) (Graph.row wf s u 263 284 (.bin .mul 184 280) rfl rfl) (Graph.row wf s u 264 285 (.bin .add 182 284) rfl rfl) (Graph.row wf s u 266 287 (.bin .add 285 286) rfl rfl) (Graph.row wf s u 267 288 (.bin .mul 227 287) rfl rfl) (Graph.row wf s u 278 299 (.bin .add 55 197) rfl rfl) (Graph.row wf s u 279 300 (.bin .mul 184 299) rfl rfl) (Graph.row wf s u 280 301 (.bin .add 182 300) rfl rfl) (Graph.row wf s u 281 302 (.bin .add 286 301) rfl rfl) (Graph.row wf s u 282 303 (.bin .mul 227 302) rfl rfl) (Graph.row wf s u 283 304 (.bin .add 55 68) rfl rfl) (Graph.row wf s u 284 305 (.bin .mul 184 304) rfl rfl) (Graph.row wf s u 285 306 (.bin .add 182 305) rfl rfl) (Graph.row wf s u 286 307 (.bin .add 277 306) rfl rfl) (Graph.row wf s u 287 308 (.bin .mul 227 307) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s1 s2 s7 s8 s9 s10 s11 s12 s15 s16 x44 x55 x58 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x182 x184 x186 x187 x188 x189 x190 x191 x192 x193 x194 x195 x196 x197 x207 x219 x223 x224 x225 x226 x227 x228 x229 x234 x235 x236 x237 x238 x239 x240 x241 x242 x243 x244 x245 x246 x247 x248 x251 x255 x256 x257 x258 x259 x260 x264 x265 x266 x267 x268 x289 x290 x291 x292 x293 x294 x295 x296 x297 x298 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 : ℝ)
    (ex44 : x44 = (-s11))
    (ex58 : x58 = (-s7))
    (ex69 : x69 = (-s1))
    (ex70 : x70 = (s2 + x69))
    (ex71 : x71 = (x58 + x70))
    (ex72 : x72 = (s8 + x71))
    (ex73 : x73 = (-s9))
    (ex74 : x74 = (x72 + x73))
    (ex75 : x75 = (s10 + x74))
    (ex76 : x76 = (x44 + x75))
    (ex77 : x77 = (s12 + x76))
    (ex78 : x78 = (-s15))
    (ex79 : x79 = (x77 + x78))
    (ex80 : x80 = (s16 + x79))
    (ex184 : x184 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex186 : x186 = (-x80))
    (ex187 : x187 = (x184 * x186))
    (ex188 : x188 = (x182 + x187))
    (ex190 : x190 = (x188 + x189))
    (ex191 : x191 = ((1:ℤ):ℝ)/((18:ℕ):ℝ))
    (ex192 : x192 = (x190 * x191))
    (ex193 : x193 = (x80 * x184))
    (ex194 : x194 = (x182 + x193))
    (ex195 : x195 = (x189 + x194))
    (ex196 : x196 = (x191 * x195))
    (ex219 : x219 = (x186 + x197))
    (ex223 : x223 = (x184 * x219))
    (ex224 : x224 = (x182 + x223))
    (ex226 : x226 = (x224 + x225))
    (ex227 : x227 = ((1:ℤ):ℝ)/((36:ℕ):ℝ))
    (ex228 : x228 = (x226 * x227))
    (ex229 : x229 = (x80 + x197))
    (ex234 : x234 = (x184 * x229))
    (ex235 : x235 = (x182 + x234))
    (ex237 : x237 = (x235 + x236))
    (ex238 : x238 = (x227 * x237))
    (ex239 : x239 = (x68 + x186))
    (ex240 : x240 = (x184 * x239))
    (ex241 : x241 = (x182 + x240))
    (ex242 : x242 = (x236 + x241))
    (ex243 : x243 = (x227 * x242))
    (ex244 : x244 = (x68 + x80))
    (ex245 : x245 = (x184 * x244))
    (ex246 : x246 = (x182 + x245))
    (ex247 : x247 = (x225 + x246))
    (ex248 : x248 = (x227 * x247))
    (ex251 : x251 = (x186 + x207))
    (ex255 : x255 = (x184 * x251))
    (ex256 : x256 = (x182 + x255))
    (ex258 : x258 = (x256 + x257))
    (ex259 : x259 = (x227 * x258))
    (ex260 : x260 = (x80 + x207))
    (ex264 : x264 = (x184 * x260))
    (ex265 : x265 = (x182 + x264))
    (ex267 : x267 = (x265 + x266))
    (ex268 : x268 = (x227 * x267))
    (ex289 : x289 = (x55 + x186))
    (ex290 : x290 = (x184 * x289))
    (ex291 : x291 = (x182 + x290))
    (ex292 : x292 = (x266 + x291))
    (ex293 : x293 = (x227 * x292))
    (ex294 : x294 = (x55 + x80))
    (ex295 : x295 = (x184 * x294))
    (ex296 : x296 = (x182 + x295))
    (ex297 : x297 = (x257 + x296))
    (ex298 : x298 = (x227 * x297))
    (ey0 : y0 = (-x259))
    (ey1 : y1 = (-x228))
    (ey2 : y2 = (-x192))
    (ey3 : y3 = (x196 + y2))
    (ey4 : y4 = (y1 + y3))
    (ey5 : y5 = (x238 + y4))
    (ey6 : y6 = (-x243))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (x248 + y7))
    (ey9 : y9 = (y0 + y8))
    (ey10 : y10 = (x268 + y9))
    (ey11 : y11 = (-x293))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (x298 + y12))
    (ey14 : y14 = (-s11))
    (ey15 : y15 = (-s7))
    (ey16 : y16 = (-s1))
    (ey17 : y17 = (s2 + y16))
    (ey18 : y18 = (y15 + y17))
    (ey19 : y19 = (s8 + y18))
    (ey20 : y20 = (-s9))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (s10 + y21))
    (ey23 : y23 = (y14 + y22))
    (ey24 : y24 = (s12 + y23))
    (ey25 : y25 = (-s15))
    (ey26 : y26 = (y24 + y25))
    (ey27 : y27 = (s16 + y26))
    : y13 = y27 := by
  norm_num at ex184 ex191 ex227
  linear_combination (-1) * ey27 + (-1) * ey26 + (-1) * ey25 + (-1) * ey24 + (-1) * ey23 + (-1) * ey22 + (-1) * ey21 + (-1) * ey20 + (-1) * ey19 + (-1) * ey18 + (-1) * ey17 + (-1) * ey16 + (-1) * ey15 + (-1) * ey14 + ey13 + ey12 + ey11 + ey10 + ey9 + ey8 + ey7 + ey6 + ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + ex298 + (-x226 + x237 - x242 + x247 - x258 + x267 - x292 + x297) * ex227 + (1/36) * ex297 + (1/36) * ex296 + (1/36) * ex295 + (-1/18*x186 - 1/36*x219 + 1/36*x229 - 1/36*x239 + 1/36*x244 - 1/36*x251 + 1/36*x260 - 1/36*x289 + 1/36*x294 + 1/18*x80) * ex184 + (1/12) * ex294 + (-1) * ex293 + (-1/36) * ex292 + (-1/36) * ex291 + (-1/36) * ex290 + (-1/12) * ex289 + ex268 + (1/36) * ex267 + (1/36) * ex265 + (1/36) * ex264 + (1/12) * ex260 + (-1) * ex259 + (-1/36) * ex258 + (-1/36) * ex256 + (-1/36) * ex255 + (-1/12) * ex251 + ex248 + (1/36) * ex247 + (1/36) * ex246 + (1/36) * ex245 + (1/12) * ex244 + (-1) * ex243 + (-1/36) * ex242 + (-1/36) * ex241 + (-1/36) * ex240 + (-1/12) * ex239 + ex238 + (1/36) * ex237 + (1/36) * ex235 + (1/36) * ex234 + (1/12) * ex229 + (-1) * ex228 + (-1/36) * ex226 + (-1/36) * ex224 + (-1/36) * ex223 + (-1/12) * ex219 + ex196 + (-x190 + x195) * ex191 + (1/18) * ex195 + (1/18) * ex194 + (1/18) * ex193 + (-1) * ex192 + (-1/18) * ex190 + (-1/18) * ex188 + (-1/18) * ex187 + (-1/2) * ex186 + ex80 + ex79 + ex78 + ex77 + ex76 + ex75 + ex74 + ex73 + ex72 + ex71 + ex70 + ex69 + ex58 + ex44

/-- momentum z conservation -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 16) + (((n 12) + ((-(n 11)) + ((n 10) + (((n 8) + ((-(n 7)) + ((n 2) + (-(n 1))))) + (-(n 9)))))) + (-(n 15)))) = ((s 16) + (((s 12) + ((-(s 11)) + ((s 10) + (((s 8) + ((-(s 7)) + ((s 2) + (-(s 1))))) + (-(s 9)))))) + (-(s 15))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 16 rfl), ← (Graph.state wf s u 12 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 15 rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) (g.valR s u 16) (g.valR s u 44) (g.valR s u 55) (g.valR s u 58) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 182) (g.valR s u 184) (g.valR s u 186) (g.valR s u 187) (g.valR s u 188) (g.valR s u 189) (g.valR s u 190) (g.valR s u 191) (g.valR s u 192) (g.valR s u 193) (g.valR s u 194) (g.valR s u 195) (g.valR s u 196) (g.valR s u 197) (g.valR s u 207) (g.valR s u 219) (g.valR s u 223) (g.valR s u 224) (g.valR s u 225) (g.valR s u 226) (g.valR s u 227) (g.valR s u 228) (g.valR s u 229) (g.valR s u 234) (g.valR s u 235) (g.valR s u 236) (g.valR s u 237) (g.valR s u 238) (g.valR s u 239) (g.valR s u 240) (g.valR s u 241) (g.valR s u 242) (g.valR s u 243) (g.valR s u 244) (g.valR s u 245) (g.valR s u 246) (g.valR s u 247) (g.valR s u 248) (g.valR s u 251) (g.valR s u 255) (g.valR s u 256) (g.valR s u 257) (g.valR s u 258) (g.valR s u 259) (g.valR s u 260) (g.valR s u 264) (g.valR s u 265) (g.valR s u 266) (g.valR s u 267) (g.valR s u 268) (g.valR s u 289) (g.valR s u 290) (g.valR s u 291) (g.valR s u 292) (g.valR s u 293) (g.valR s u 294) (g.valR s u 295) (g.valR s u 296) (g.valR s u 297) (g.valR s u 298) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 23 44 (.una .neg 11) rfl rfl) (Graph.row wf s u 37 58 (.una .neg 7) rfl rfl) (Graph.row wf s u 48 69 (.una .neg 1) rfl rfl) (Graph.row wf s u 49 70 (.bin .add 2 69) rfl rfl) (Graph.row wf s u 50 71 (.bin .add 58 70) rfl rfl) (Graph.row wf s u 51 72 (.bin .add 8 71) rfl rfl) (Graph.row wf s u 52 73 (.una .neg 9) rfl rfl) (Graph.row wf s u 53 74 (.bin .add 72 73) rfl rfl) (Graph.row wf s u 54 75 (.bin .add 10 74) rfl rfl) (Graph.row wf s u 55 76 (.bin .add 44 75) rfl rfl) (Graph.row wf s u 56 77 (.bin .add 12 76) rfl rfl) (Graph.row wf s u 57 78 (.una .neg 15) rfl rfl) (Graph.row wf s u 58 79 (.bin .add 77 78) rfl rfl) (Graph.row wf s u 59 80 (.bin .add 16 79) rfl rfl) (Graph.row wf s u 163 184 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 165 186 (.una .neg 80) rfl rfl) (Graph.row wf s u 166 187 (.bin .mul 184 186) rfl rfl) (Graph.row wf s u 167 188 (.bin .add 182 187) rfl rfl) (Graph.row wf s u 169 190 (.bin .add 188 189) rfl rfl) (Graph.row wf s u 170 191 (.lit 0x3fac71c71c71c71c (1) 18) rfl rfl) (Graph.row wf s u 171 192 (.bin .mul 190 191) rfl rfl) (Graph.row wf s u 172 193 (.bin .mul 80 184) rfl rfl) (Graph.row wf s u 173 194 (.bin .add 182 193) rfl rfl) (Graph.row wf s u 174 195 (.bin .add 189 194) rfl rfl) (Graph.row wf s u 175 196 (.bin .mul 191 195) rfl rfl) (Graph.row wf s u 198 219 (.bin .add 186 197) rfl rfl) (Graph.row wf s u 202 223 (.bin .mul 184 219) rfl rfl) (Graph.row wf s u 203 224 (.bin .add 182 223) rfl rfl) (Graph.row wf s u 205 226 (.bin .add 224 225) rfl rfl) (Graph.row wf s u 206 227 (.lit 0x3f9c71c71c71c71c (1) 36) rfl rfl) (Graph.row wf s u 207 228 (.bin .mul 226 227) rfl rfl) (Graph.row wf s u 208 229 (.bin .add 80 197) rfl rfl) (Graph.row wf s u 213 234 (.bin .mul 184 229) rfl rfl) (Graph.row wf s u 214 235 (.bin .add 182 234) rfl rfl) (Graph.row wf s u 216 237 (.bin .add 235 236) rfl rfl) (Graph.row wf s u 217 238 (.bin .mul 227 237) rfl rfl) (Graph.row wf s u 218 239 (.bin .add 68 186) rfl rfl) (Graph.row wf s u 219 240 (.bin .mul 184 239) rfl rfl) (Graph.row wf s u 220 241 (.bin .add 182 240) rfl rfl) (Graph.row wf s u 221 242 (.bin .add 236 241) rfl rfl) (Graph.row wf s u 222 243 (.bin .mul 227 242) rfl rfl) (Graph.row wf s u 223 244 (.bin .add 68 80) rfl rfl) (Graph.row wf s u 224 245 (.bin .mul 184 244) rfl rfl) (Graph.row wf s u 225 246 (.bin .add 182 245) rfl rfl) (Graph.row wf s u 226 247 (.bin .add 225 246) rfl rfl) (Graph.row wf s u 227 248 (.bin .mul 227 247) rfl rfl) (Graph.row wf s u 230 251 (.bin .add 186 207) rfl rfl) (Graph.row wf s u 234 255 (.bin .mul 184 251) rfl rfl) (Graph.row wf s u 235 256 (.bin .add 182 255) rfl rfl) (Graph.row wf s u 237 258 (.bin .add 256 257) rfl rfl) (Graph.row wf s u 238 259 (.bin .mul 227 258) rfl rfl) (Graph.row wf s u 239 260 (.bin .add 80 207) rfl rfl) (Graph.row wf s u 243 264 (.bin .mul 184 260) rfl rfl) (Graph.row wf s u 244 265 (.bin .add 182 264) rfl rfl) (Graph.row wf s u 246 267 (.bin .add 265 266) rfl rfl) (Graph.row wf s u 247 268 (.bin .mul 227 267) rfl rfl) (Graph.row wf s u 268 289 (.bin .add 55 186) rfl rfl) (Graph.row wf s u 269 290 (.bin .mul 184 289) rfl rfl) (Graph.row wf s u 270 291 (.bin .add 182 290) rfl rfl) (Graph.row wf s u 271 292 (.bin .add 266 291) rfl rfl) (Graph.row wf s u 272 293 (.bin .mul 227 292) rfl rfl) (Graph.row wf s u 273 294 (.bin .add 55 80) rfl rfl) (Graph.row wf s u 274 295 (.bin .mul 184 294) rfl rfl) (Graph.row wf s u 275 296 (.bin .add 182 295) rfl rfl) (Graph.row wf s u 276 297 (.bin .add 257 296) rfl rfl) (Graph.row wf s u 277 298 (.bin .mul 227 297) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 21 292])
def gStep : StepCert := ⟨100, gPlan, [(0, 890925, 40), (1, 296975, 40), (2, 296975, 40), (3, 296975, 40), (4, 296975, 40), (5, 296975, 40), (6, 296975, 40), (7, 545047, 41), (8, 545047, 41), (9, 545047, 41), (10, 545047, 41), (11, 545047, 41), (12, 545047, 41), (13, 545047, 41), (14, 545047, 41), (15, 545047, 41), (16, 545047, 41), (17, 545047, 41), (18, 545047, 41)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(890925, 40), (296975, 40), (296975, 40), (296975, 40), (296975, 40), (296975, 40), (296975, 40), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41)], [], 1, [(890925, 40), (296975, 40), (296975, 40), (296975, 40), (296975, 40), (296975, 40), (296975, 40), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41), (545047, 41)], []⟩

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
def stepSource : Source := ⟨19, 2, 0, [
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
    .state 12,
    .state 13,
    .state 14,
    .state 15,
    .state 16,
    .state 17,
    .state 18,
    .inp 0,
    .inp 1,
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
    .una .rcp 40,
    .una .neg 5,
    .bin .add 6 42,
    .una .neg 11,
    .bin .add 43 44,
    .una .neg 12,
    .bin .add 45 46,
    .una .neg 13,
    .bin .add 47 48,
    .una .neg 14,
    .bin .add 49 50,
    .bin .add 15 51,
    .bin .add 16 52,
    .bin .add 17 53,
    .bin .add 18 54,
    .una .neg 3,
    .bin .add 4 56,
    .una .neg 7,
    .bin .add 57 58,
    .una .neg 8,
    .bin .add 59 60,
    .bin .add 9 61,
    .bin .add 10 62,
    .bin .add 48 63,
    .bin .add 14 64,
    .una .neg 17,
    .bin .add 65 66,
    .bin .add 18 67,
    .una .neg 1,
    .bin .add 2 69,
    .bin .add 58 70,
    .bin .add 8 71,
    .una .neg 9,
    .bin .add 72 73,
    .bin .add 10 74,
    .bin .add 44 75,
    .bin .add 12 76,
    .una .neg 15,
    .bin .add 77 78,
    .bin .add 16 79,
    .bin .mul 55 55,
    .bin .mul 41 81,
    .bin .add 5 6,
    .bin .add 11 83,
    .bin .add 12 84,
    .bin .add 13 85,
    .bin .add 14 86,
    .bin .add 15 87,
    .bin .add 16 88,
    .bin .add 17 89,
    .bin .add 18 90,
    .lit 0x4008000000000000 (3) 1,
    .lit 0x3fd5555555555555 (1) 3,
    .bin .mul 38 93,
    .bin .sub 91 94,
    .bin .sub 95 82,
    .bin .mul 55 68,
    .bin .mul 41 97,
    .bin .add 13 50,
    .bin .add 66 99,
    .bin .add 18 100,
    .bin .sub 101 98,
    .bin .mul 55 80,
    .bin .mul 41 103,
    .bin .add 11 46,
    .bin .add 78 105,
    .bin .add 16 106,
    .bin .sub 107 104,
    .bin .mul 68 68,
    .bin .mul 41 109,
    .bin .add 3 4,
    .bin .add 7 111,
    .bin .add 8 112,
    .bin .add 9 113,
    .bin .add 10 114,
    .bin .add 13 115,
    .bin .add 14 116,
    .bin .add 17 117,
    .bin .add 18 118,
    .bin .sub 119 94,
    .bin .sub 120 110,
    .bin .mul 68 80,
    .bin .mul 41 122,
    .bin .add 7 60,
    .bin .add 73 124,
    .bin .add 10 125,
    .bin .sub 126 123,
    .bin .mul 80 80,
    .bin .mul 41 128,
    .bin .add 1 2,
    .bin .add 7 130,
    .bin .add 8 131,
    .bin .add 9 132,
    .bin .add 10 133,
    .bin .add 11 134,
    .bin .add 12 135,
    .bin .add 15 136,
    .bin .add 16 137,
    .bin .sub 138 94,
    .bin .sub 139 129,
    .bin .mul 96 96,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 141 142,
    .bin .mul 102 102,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 144 145,
    .bin .add 143 146,
    .bin .mul 108 108,
    .bin .mul 145 148,
    .bin .add 147 149,
    .bin .mul 121 121,
    .bin .mul 142 151,
    .bin .add 150 152,
    .bin .mul 127 127,
    .bin .mul 145 154,
    .bin .add 153 155,
    .bin .mul 140 140,
    .bin .mul 142 157,
    .bin .add 156 158,
    .una .sqrt 159,
    .bin .mul 19 19,
    .bin .mul 20 20,
    .lit 0x4032000000000000 (18) 1,
    .bin .mul 162 163,
    .bin .mul 160 164,
    .bin .mul 41 165,
    .bin .add 161 166,
    .una .sqrt 167,
    .bin .add 19 168,
    .una .rcp 169,
    .bin .mul 142 170,
    .bin .sub 39 171,
    .bin .mul 96 172,
    .bin .add 82 173,
    .bin .mul 102 172,
    .bin .add 98 175,
    .bin .mul 108 172,
    .bin .add 104 177,
    .bin .mul 121 172,
    .bin .add 110 179,
    .bin .mul 127 172,
    .bin .add 123 181,
    .bin .mul 140 172,
    .bin .add 129 183,
    .bin .add 174 180,
    .bin .add 184 185,
    .lit 0x3ff8000000000000 (3) 2,
    .bin .mul 186 187,
    .bin .sub 38 188,
    .lit 0x4012000000000000 (9) 2,
    .bin .mul 93 189,
    .una .neg 80,
    .bin .mul 92 192,
    .bin .add 189 193,
    .bin .mul 184 190,
    .bin .add 194 195,
    .lit 0x3fac71c71c71c71c (1) 18,
    .bin .mul 196 197,
    .bin .mul 80 92,
    .bin .add 189 199,
    .bin .add 195 200,
    .bin .mul 197 201,
    .una .neg 68,
    .bin .mul 92 203,
    .bin .add 189 204,
    .bin .mul 180 190,
    .bin .add 205 206,
    .bin .mul 197 207,
    .bin .mul 68 92,
    .bin .add 189 209,
    .bin .add 206 210,
    .bin .mul 197 211,
    .una .neg 55,
    .bin .mul 92 213,
    .bin .add 189 214,
    .bin .mul 174 190,
    .bin .add 215 216,
    .bin .mul 197 217,
    .bin .mul 55 92,
    .bin .add 189 219,
    .bin .add 216 220,
    .bin .mul 197 221,
    .bin .add 192 203,
    .bin .mul 142 182,
    .bin .add 180 224,
    .bin .add 184 225,
    .bin .mul 92 223,
    .bin .add 189 227,
    .bin .mul 190 226,
    .bin .add 228 229,
    .lit 0x3f9c71c71c71c71c (1) 36,
    .bin .mul 230 231,
    .bin .add 80 203,
    .lit 0xc000000000000000 (-2) 1,
    .bin .mul 182 234,
    .bin .add 180 235,
    .bin .add 184 236,
    .bin .mul 92 233,
    .bin .add 189 238,
    .bin .mul 190 237,
    .bin .add 239 240,
    .bin .mul 231 241,
    .bin .add 68 192,
    .bin .mul 92 243,
    .bin .add 189 244,
    .bin .add 240 245,
    .bin .mul 231 246,
    .bin .add 68 80,
    .bin .mul 92 248,
    .bin .add 189 249,
    .bin .add 229 250,
    .bin .mul 231 251,
    .bin .add 192 213,
    .bin .mul 142 178,
    .bin .add 174 254,
    .bin .add 184 255,
    .bin .mul 92 253,
    .bin .add 189 257,
    .bin .mul 190 256,
    .bin .add 258 259,
    .bin .mul 231 260,
    .bin .add 80 213,
    .bin .mul 178 234,
    .bin .add 174 263,
    .bin .add 184 264,
    .bin .mul 92 262,
    .bin .add 189 266,
    .bin .mul 190 265,
    .bin .add 267 268,
    .bin .mul 231 269,
    .bin .add 203 213,
    .bin .mul 142 176,
    .bin .add 174 272,
    .bin .add 180 273,
    .bin .mul 92 271,
    .bin .add 189 275,
    .bin .mul 190 274,
    .bin .add 276 277,
    .bin .mul 231 278,
    .bin .add 68 213,
    .bin .mul 176 234,
    .bin .add 174 281,
    .bin .add 180 282,
    .bin .mul 92 280,
    .bin .add 189 284,
    .bin .mul 190 283,
    .bin .add 285 286,
    .bin .mul 231 287,
    .bin .add 55 192,
    .bin .mul 92 289,
    .bin .add 189 290,
    .bin .add 268 291,
    .bin .mul 231 292,
    .bin .add 55 80,
    .bin .mul 92 294,
    .bin .add 189 295,
    .bin .add 259 296,
    .bin .mul 231 297,
    .bin .add 55 203,
    .bin .mul 92 299,
    .bin .add 189 300,
    .bin .add 286 301,
    .bin .mul 231 302,
    .bin .add 55 68,
    .bin .mul 92 304,
    .bin .add 189 305,
    .bin .add 277 306,
    .bin .mul 231 307,
    .lit 0xbf90000000000000 (-1) 64,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x0000000000000000 (0) 1],
  [191, 198, 202, 208, 212, 218, 222, 232, 242, 247, 252, 261, 270, 279, 288, 293, 298, 303, 308], [⟨.ge, 0, 309⟩, ⟨.le, 0, 310⟩, ⟨.ge, 1, 309⟩, ⟨.le, 1, 310⟩, ⟨.ge, 2, 309⟩, ⟨.le, 2, 310⟩, ⟨.ge, 3, 309⟩, ⟨.le, 3, 310⟩, ⟨.ge, 4, 309⟩, ⟨.le, 4, 310⟩, ⟨.ge, 5, 309⟩, ⟨.le, 5, 310⟩, ⟨.ge, 6, 309⟩, ⟨.le, 6, 310⟩, ⟨.ge, 7, 309⟩, ⟨.le, 7, 310⟩, ⟨.ge, 8, 309⟩, ⟨.le, 8, 310⟩, ⟨.ge, 9, 309⟩, ⟨.le, 9, 310⟩, ⟨.ge, 10, 309⟩, ⟨.le, 10, 310⟩, ⟨.ge, 11, 309⟩, ⟨.le, 11, 310⟩, ⟨.ge, 12, 309⟩, ⟨.le, 12, 310⟩, ⟨.ge, 13, 309⟩, ⟨.le, 13, 310⟩, ⟨.ge, 14, 309⟩, ⟨.le, 14, 310⟩, ⟨.ge, 15, 309⟩, ⟨.le, 15, 310⟩, ⟨.ge, 16, 309⟩, ⟨.le, 16, 310⟩, ⟨.ge, 17, 309⟩, ⟨.le, 17, 310⟩, ⟨.ge, 18, 309⟩, ⟨.le, 18, 310⟩, ⟨.ge, 19, 311⟩, ⟨.le, 19, 145⟩, ⟨.ge, 20, 312⟩, ⟨.le, 20, 39⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 184, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 269, 270, 249, 250, 174, 175, 217, 218, 176, 177, 178, 179, 180, 181, 182, 185, 183, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
