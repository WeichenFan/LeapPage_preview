import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨60, 0, [
    .lit 0x4020000000000000 (8) 1,
    .bin .mul 0 60,
    .bin .sub 6 61,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 3 63,
    .bin .sub 62 64,
    .lit 0x4028000000000000 (12) 1,
    .bin .mul 1 66,
    .bin .sub 7 67,
    .lit 0x4008000000000000 (3) 1,
    .bin .mul 4 69,
    .bin .sub 68 70,
    .lit 0x4030000000000000 (16) 1,
    .bin .mul 2 72,
    .bin .sub 8 73,
    .lit 0x4014000000000000 (5) 1,
    .bin .mul 5 75,
    .bin .sub 74 76,
    .bin .sub 0 1,
    .una .neg 4,
    .bin .add 3 79,
    .lit 0xc010000000000000 (-4) 1,
    .bin .mul 80 81,
    .bin .mul 66 78,
    .bin .sub 82 83,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3ff5555555555555 (4) 3,
    .bin .sub 1 2,
    .una .neg 5,
    .bin .add 4 88,
    .lit 0xc030000000000000 (-16) 1,
    .bin .mul 89 90,
    .lit 0x4040000000000000 (32) 1,
    .bin .mul 87 92,
    .bin .sub 91 93,
    .bin .mul 63 84,
    .bin .add 65 95,
    .una .neg 84,
    .bin .mul 63 97,
    .bin .mul 86 94,
    .bin .add 98 99,
    .bin .add 71 100,
    .una .neg 94,
    .bin .mul 86 102,
    .bin .add 77 103,
    .lit 0x3fd5555555555555 (1) 3,
    .lit 0xbfe5555555555555 (-2) 3,
    .bin .mul 96 106,
    .bin .sub 101 107,
    .lit 0xbfd5555555555555 (-1) 3,
    .bin .mul 108 109,
    .bin .sub 104 110,
    .lit 0x3fca2e8ba2e8ba2f (9) 44,
    .bin .mul 111 112,
    .bin .mul 85 108,
    .bin .mul 109 113,
    .bin .sub 114 115,
    .bin .mul 96 105,
    .bin .mul 106 116,
    .bin .sub 117 118,
    .una .neg 116,
    .bin .add 119 120,
    .bin .sub 121 84,
    .una .neg 122,
    .bin .mul 63 123,
    .bin .add 65 124,
    .lit 0x3fef07c1f07c1f08 (32) 33,
    .bin .mul 125 126,
    .lit 0x3f90000000000000 (1) 64,
    .bin .mul 127 128,
    .bin .add 3 129,
    .bin .mul 128 130,
    .bin .add 0 131,
    .una .neg 113,
    .bin .add 116 133,
    .bin .sub 134 94,
    .una .neg 135,
    .bin .mul 86 136,
    .una .neg 124,
    .bin .add 137 138,
    .bin .add 71 139,
    .lit 0x3fdf44659e4a4271 (64) 131,
    .bin .mul 140 141,
    .bin .mul 128 142,
    .bin .add 4 143,
    .bin .mul 128 144,
    .bin .add 1 145,
    .una .neg 137,
    .bin .add 77 147,
    .lit 0x3fcf6310aca0dbb5 (64) 261,
    .bin .mul 148 149,
    .bin .mul 128 150,
    .bin .add 5 151,
    .bin .mul 128 152,
    .bin .add 2 153,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x40138e38e38e38e4 (44) 9,
    .bin .sub 119 65,
    .bin .sub 162 124,
    .bin .mul 63 116,
    .bin .sub 164 71,
    .bin .sub 165 139,
    .bin .mul 113 160,
    .bin .sub 167 77,
    .bin .sub 168 147,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0xc008000000000000 (-3) 1,
    .lit 0xc014000000000000 (-5) 1,
    .lit 0x3ff0800000000000 (33) 32,
    .lit 0x4000600000000000 (131) 64,
    .lit 0x4010500000000000 (261) 64,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0xc020000000000000 (-8) 1],
  [132, 146, 154, 130, 144, 152, 6, 7, 8, 0, 1, 2, 3, 4, 5, 65, 71, 77, 78, 87, 155, 156, 157, 157, 155, 156, 158, 159, 84, 94, 156, 156, 69, 160, 161, 119, 116, 113, 122, 135, 124, 137, 124, 139, 147, 163, 166, 169, 170, 171, 172, 173, 174, 175, 125, 140, 148, 127, 142, 150], [⟨.ge, 0, 176⟩, ⟨.le, 0, 158⟩, ⟨.ge, 1, 176⟩, ⟨.le, 1, 158⟩, ⟨.ge, 2, 176⟩, ⟨.le, 2, 158⟩, ⟨.ge, 3, 170⟩, ⟨.le, 3, 63⟩, ⟨.ge, 4, 170⟩, ⟨.le, 4, 63⟩, ⟨.ge, 5, 170⟩, ⟨.le, 5, 63⟩, ⟨.ge, 6, 177⟩, ⟨.le, 6, 60⟩, ⟨.ge, 7, 177⟩, ⟨.le, 7, 60⟩, ⟨.ge, 8, 177⟩, ⟨.le, 8, 60⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 102, 635, 139, [
  ⟨none, false, [
    .param32 9 0,
    .param32 8 1,
    .param64 1 2,
    .special 10 .ctaid,
    .special 11 .ntid,
    .special 12 .tid,
    .mad32 1 10 11 12,
    .setpR .ge 1 1 9], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 4 1,
    .madw 6 1 480 4,
    .ldF 624 6 0,
    .ldF 623 6 8,
    .ldF 622 6 16,
    .ldF 621 6 24,
    .ldF 620 6 32,
    .ldF 619 6 40,
    .ldF 161 6 48,
    .ldF 162 6 56,
    .ldF 163 6 64,
    .ldF 615 6 72,
    .ldF 614 6 80,
    .ldF 613 6 88,
    .ldF 612 6 96,
    .ldF 611 6 104,
    .ldF 610 6 112,
    .ldF 609 6 120,
    .ldF 608 6 128,
    .ldF 607 6 136,
    .ldF 606 6 144,
    .ldF 605 6 152,
    .ldF 604 6 160,
    .ldF 603 6 168,
    .ldF 602 6 176,
    .ldF 601 6 184,
    .ldF 600 6 192,
    .ldF 599 6 200,
    .ldF 598 6 208,
    .ldF 597 6 216,
    .ldF 596 6 224,
    .ldF 595 6 232,
    .ldF 594 6 240,
    .ldF 593 6 248,
    .ldF 592 6 256,
    .ldF 591 6 264,
    .ldF 590 6 272,
    .ldF 589 6 280,
    .ldF 588 6 288,
    .ldF 587 6 296,
    .ldF 586 6 304,
    .ldF 585 6 312,
    .ldF 584 6 320,
    .ldF 583 6 328,
    .ldF 582 6 336,
    .ldF 581 6 344,
    .ldF 580 6 352,
    .ldF 579 6 360,
    .ldF 578 6 368,
    .ldF 616 6 376,
    .ldF 617 6 384,
    .ldF 618 6 392,
    .ldF 625 6 400,
    .ldF 626 6 408,
    .ldF 627 6 416,
    .ldF 628 6 424,
    .ldF 629 6 432,
    .ldF 630 6 440,
    .ldF 631 6 448,
    .ldF 632 6 456,
    .ldF 633 6 464,
    .ldF 634 6 472,
    .immF 224 13844065254536904704,
    .bit .ge 14 161 224,
    .imm32 101 1,
    .and32 15 101 14,
    .immF 226 4620693217682128896,
    .bit .le 18 161 226,
    .and32 19 15 18,
    .bit .ge 22 162 224,
    .and32 23 19 22,
    .bit .le 26 162 226,
    .and32 27 23 26,
    .bit .ge 30 163 224,
    .and32 31 27 30,
    .bit .le 34 163 226,
    .and32 35 31 34,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 101 1,
    .imm32 99 0], .next⟩,
  ⟨some 3, true, [
    .movF 610 619,
    .movF 611 620,
    .movF 612 621,
    .movF 613 622,
    .movF 614 623,
    .movF 615 624,
    .and32 41 101 35,
    .immF 229 4620693217682128896,
    .bin .mul 227 615 229,
    .bin .sub 230 161 227,
    .immF 492 4611686018427387904,
    .bin .mul 233 612 492,
    .bin .sub 609 230 233,
    .immF 275 4622945017495814144,
    .bin .mul 239 614 275,
    .bin .sub 242 162 239,
    .immF 592 4613937818241073152,
    .bin .mul 245 611 592,
    .bin .sub 608 242 245,
    .immF 253 4625196817309499392,
    .bin .mul 251 613 253,
    .bin .sub 254 163 251,
    .immF 259 4617315517961601024,
    .bin .mul 257 610 259,
    .bin .sub 607 254 257,
    .bin .sub 606 615 614,
    .una .neg 266 611,
    .bin .add 268 612 266,
    .immF 273 13839561654909534208,
    .bin .mul 271 268 273,
    .bin .mul 274 275 606,
    .bin .sub 596 271 274,
    .bin .sub 605 614 613,
    .una .neg 283 610,
    .bin .add 285 611 283,
    .immF 290 13848568854164275200,
    .bin .mul 288 285 290,
    .immF 293 4629700416936869888,
    .bin .mul 291 605 293,
    .bin .sub 595 288 291,
    .bin .mul 297 492 596,
    .bin .add 300 609 297,
    .una .neg 303 596,
    .bin .mul 305 492 303,
    .immF 400 4608683618675807573,
    .bin .mul 308 400 595,
    .bin .add 311 305 308,
    .bin .add 314 608 311,
    .una .neg 317 595,
    .bin .mul 319 400 317,
    .bin .add 322 607 319,
    .immF 353 13827552055903212885,
    .bin .mul 325 300 353,
    .bin .sub 328 314 325,
    .immF 344 13823048456275842389,
    .bin .mul 331 328 344,
    .bin .sub 334 322 331,
    .immF 339 4596537546953505327,
    .bin .mul 587 334 339,
    .immF 341 4598175219545276416,
    .bin .mul 340 341 328,
    .bin .mul 343 344 587,
    .bin .sub 588 340 343,
    .immF 351 4599676419421066581,
    .bin .mul 349 300 351,
    .bin .mul 352 353 588,
    .bin .sub 589 349 352,
    .una .neg 358 588,
    .bin .add 360 589 358,
    .bin .sub 586 360 596,
    .una .neg 366 586,
    .bin .mul 582 492 366,
    .bin .add 629 609 582,
    .immF 376 4606909473368055560,
    .bin .mul 632 629 376,
    .immF 440 4580160821035794432,
    .bin .mul 377 632 440,
    .bin .add 621 612 377,
    .bin .mul 383 440 621,
    .bin .add 624 615 383,
    .una .neg 389 587,
    .bin .add 391 588 389,
    .bin .sub 585 391 595,
    .una .neg 397 585,
    .bin .mul 583 400 397,
    .una .neg 402 582,
    .bin .add 581 583 402,
    .bin .add 630 608 581,
    .immF 412 4602472547433988721,
    .bin .mul 633 630 412,
    .bin .mul 413 440 633,
    .bin .add 620 611 413,
    .bin .mul 419 440 620,
    .bin .add 623 614 419,
    .una .neg 580 583,
    .bin .add 631 607 580,
    .immF 432 4598002667835415477,
    .bin .mul 634 631 432,
    .bin .mul 433 440 634,
    .bin .add 619 610 433,
    .bin .mul 439 440 619,
    .bin .add 622 613 439,
    .bin .sub 445 589 609,
    .bin .sub 579 445 582,
    .bin .mul 451 492 588,
    .bin .sub 454 451 608,
    .bin .sub 578 454 581,
    .immF 591 4616189618054758400,
    .bin .mul 460 587 591,
    .bin .sub 463 460 607,
    .bin .sub 616 463 580,
    .immF 478 13826050856027422720,
    .bit .ge 44 615 478,
    .and32 45 41 44,
    .immF 598 4602678819172646912,
    .bit .le 48 615 598,
    .and32 49 45 48,
    .bit .ge 52 614 478,
    .and32 53 49 52,
    .bit .le 56 614 598,
    .and32 57 53 56,
    .bit .ge 60 613 478,
    .and32 61 57 60,
    .bit .le 64 613 598,
    .and32 65 61 64,
    .immF 617 13835058055282163712,
    .bit .ge 68 612 617,
    .and32 69 65 68,
    .bit .le 72 612 492,
    .and32 73 69 72,
    .bit .ge 76 611 617,
    .and32 77 73 76,
    .bit .le 80 611 492,
    .and32 81 77 80,
    .bit .ge 84 610 617,
    .and32 85 81 84,
    .bit .le 88 610 492,
    .and32 101 85 88,
    .add32 99 99 1,
    .setpR .lt 3 99 8,
    .immF 628 4616277578984980480,
    .immF 627 4611791571543654400,
    .immF 626 4607323156288372736,
    .immF 625 13840687554816376832,
    .immF 618 13837309855095848960,
    .immF 600 4607182418800017408,
    .immF 593 13830554455654793216,
    .immF 601 0,
    .immF 597 4604930618986332160,
    .immF 590 4617190417971951844,
    .movF 584 582,
    .movF 594 593,
    .movF 599 593,
    .movF 602 601,
    .movF 603 593,
    .movF 604 600], .bra 3 3⟩,
  ⟨some 4, false, [
    .special 98 .tid,
    .special 97 .ntid,
    .special 96 .ctaid,
    .mad32 95 96 97 98,
    .param64 138 5,
    .param64 137 4,
    .cvta 68 137,
    .madw 70 95 480 68,
    .cvta 72 138,
    .madw 74 95 4 72,
    .stF 70 0 624,
    .stF 70 8 623,
    .stF 70 16 622,
    .stF 70 24 621,
    .stF 70 32 620,
    .stF 70 40 619,
    .stF 70 48 161,
    .stF 70 56 162,
    .stF 70 64 163,
    .stF 70 72 615,
    .stF 70 80 614,
    .stF 70 88 613,
    .stF 70 96 612,
    .stF 70 104 611,
    .stF 70 112 610,
    .stF 70 120 609,
    .stF 70 128 608,
    .stF 70 136 607,
    .stF 70 144 606,
    .stF 70 152 605,
    .stF 70 160 604,
    .stF 70 168 603,
    .stF 70 176 602,
    .stF 70 184 601,
    .stF 70 192 600,
    .stF 70 200 599,
    .stF 70 208 598,
    .stF 70 216 597,
    .stF 70 224 596,
    .stF 70 232 595,
    .stF 70 240 594,
    .stF 70 248 593,
    .stF 70 256 592,
    .stF 70 264 591,
    .stF 70 272 590,
    .stF 70 280 589,
    .stF 70 288 588,
    .stF 70 296 587,
    .stF 70 304 586,
    .stF 70 312 585,
    .stF 70 320 584,
    .stF 70 328 583,
    .stF 70 336 582,
    .stF 70 344 581,
    .stF 70 352 580,
    .stF 70 360 579,
    .stF 70 368 578,
    .stF 70 376 616,
    .stF 70 384 617,
    .stF 70 392 618,
    .stF 70 400 625,
    .stF 70 408 626,
    .stF 70 416 627,
    .stF 70 424 628,
    .stF 70 432 629,
    .stF 70 440 630,
    .stF 70 448 631,
    .stF 70 456 632,
    .stF 70 464 633,
    .stF 70 472 634,
    .st32 74 0 101], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[6, 7, 8, 60, 63, 66, 69, 72, 75, 81, 85, 86, 90, 92, 105, 106, 109, 112, 126, 128, 141, 149, 155, 156, 157, 158, 159, 160, 161, 170, 171, 172, 173, 174, 175, 176, 177],
  [[0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 0, 12, 0, 0, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 61, 62, 0, 64, 65, 0, 67, 68, 0, 70, 71, 0, 73, 74, 0, 76, 77, 78, 79, 80, 0, 82, 83, 84, 87, 88, 89, 0, 91, 0, 93, 94, 95, 96, 97, 98, 0, 99, 100, 101, 102, 103, 104, 0, 107, 108, 0, 110, 111, 0, 113, 0, 114, 115, 116, 0, 117, 118, 119, 120, 121, 122, 123, 124, 125, 0, 127, 0, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 0, 142, 143, 144, 145, 146, 147, 148, 0, 150, 151, 152, 153, 154, 162, 163, 164, 165, 166, 0, 167, 168, 169, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(619, (.val 5)), (620, (.val 4)), (621, (.val 3)), (622, (.val 2)), (623, (.val 1)), (624, (.val 0)), (161, (.val 6)), (162, (.val 7)), (163, (.val 8))], [(101, (.flg true 0)), (35, (.flg false 258048)), (99, (.ctr 0)), (8, .TT)], []⟩,
  ⟨[(624, (.val 0)), (623, (.val 1)), (622, (.val 2)), (621, (.val 3)), (620, (.val 4)), (619, (.val 5)), (161, (.val 6)), (162, (.val 7)), (163, (.val 8)), (615, (.val 9)), (614, (.val 10)), (613, (.val 11)), (612, (.val 12)), (611, (.val 13)), (610, (.val 14)), (609, (.val 15)), (608, (.val 16)), (607, (.val 17)), (606, (.val 18)), (605, (.val 19)), (604, (.val 20)), (603, (.val 21)), (602, (.val 22)), (601, (.val 23)), (600, (.val 24)), (599, (.val 25)), (598, (.val 26)), (597, (.val 27)), (596, (.val 28)), (595, (.val 29)), (594, (.val 30)), (593, (.val 31)), (592, (.val 32)), (591, (.val 33)), (590, (.val 34)), (589, (.val 35)), (588, (.val 36)), (587, (.val 37)), (586, (.val 38)), (585, (.val 39)), (584, (.val 40)), (583, (.val 41)), (582, (.val 42)), (581, (.val 43)), (580, (.val 44)), (579, (.val 45)), (578, (.val 46)), (616, (.val 47)), (617, (.val 48)), (618, (.val 49)), (625, (.val 50)), (626, (.val 51)), (627, (.val 52)), (628, (.val 53)), (629, (.val 54)), (630, (.val 55)), (631, (.val 56)), (632, (.val 57)), (633, (.val 58)), (634, (.val 59))], [(101, (.flg true 0))], []⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x133 x134 x135 x136 x137 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 : ℝ)
    (ex60 : x60 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = (s0 * x60))
    (ex62 : x62 = (s6 - x61))
    (ex63 : x63 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex64 : x64 = (s3 * x63))
    (ex65 : x65 = (x62 - x64))
    (ex66 : x66 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex67 : x67 = (s1 * x66))
    (ex68 : x68 = (s7 - x67))
    (ex69 : x69 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (s4 * x69))
    (ex71 : x71 = (x68 - x70))
    (ex72 : x72 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex73 : x73 = (s2 * x72))
    (ex74 : x74 = (s8 - x73))
    (ex75 : x75 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex76 : x76 = (s5 * x75))
    (ex77 : x77 = (x74 - x76))
    (ex78 : x78 = (s0 - s1))
    (ex79 : x79 = (-s4))
    (ex80 : x80 = (s3 + x79))
    (ex81 : x81 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex82 : x82 = (x80 * x81))
    (ex83 : x83 = (x66 * x78))
    (ex84 : x84 = (x82 - x83))
    (ex85 : x85 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex86 : x86 = ((4:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex87 : x87 = (s1 - s2))
    (ex88 : x88 = (-s5))
    (ex89 : x89 = (s4 + x88))
    (ex90 : x90 = ((-16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex91 : x91 = (x89 * x90))
    (ex92 : x92 = ((32:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex93 : x93 = (x87 * x92))
    (ex94 : x94 = (x91 - x93))
    (ex95 : x95 = (x63 * x84))
    (ex96 : x96 = (x65 + x95))
    (ex97 : x97 = (-x84))
    (ex98 : x98 = (x63 * x97))
    (ex99 : x99 = (x86 * x94))
    (ex100 : x100 = (x98 + x99))
    (ex101 : x101 = (x71 + x100))
    (ex102 : x102 = (-x94))
    (ex103 : x103 = (x86 * x102))
    (ex104 : x104 = (x77 + x103))
    (ex105 : x105 = ((1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex106 : x106 = ((-2:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex107 : x107 = (x96 * x106))
    (ex108 : x108 = (x101 - x107))
    (ex109 : x109 = ((-1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex110 : x110 = (x108 * x109))
    (ex111 : x111 = (x104 - x110))
    (ex112 : x112 = ((9:ℤ):ℝ)/((44:ℕ):ℝ))
    (ex113 : x113 = (x111 * x112))
    (ex114 : x114 = (x85 * x108))
    (ex115 : x115 = (x109 * x113))
    (ex116 : x116 = (x114 - x115))
    (ex117 : x117 = (x96 * x105))
    (ex118 : x118 = (x106 * x116))
    (ex119 : x119 = (x117 - x118))
    (ex120 : x120 = (-x116))
    (ex121 : x121 = (x119 + x120))
    (ex122 : x122 = (x121 - x84))
    (ex123 : x123 = (-x122))
    (ex124 : x124 = (x63 * x123))
    (ex133 : x133 = (-x113))
    (ex134 : x134 = (x116 + x133))
    (ex135 : x135 = (x134 - x94))
    (ex136 : x136 = (-x135))
    (ex137 : x137 = (x86 * x136))
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x124 * y0))
    (ey2 : y2 = (y1 - x137))
    (ey3 : y3 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (s0 * y3))
    (ey5 : y5 = (s6 - y4))
    (ey6 : y6 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey7 : y7 = (s3 * y6))
    (ey8 : y8 = (y5 - y7))
    (ey9 : y9 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey10 : y10 = (s1 * y9))
    (ey11 : y11 = (s7 - y10))
    (ey12 : y12 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey13 : y13 = (s4 * y12))
    (ey14 : y14 = (y11 - y13))
    (ey15 : y15 = (s0 - s1))
    (ey16 : y16 = ((-12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey17 : y17 = (y15 * y16))
    (ey18 : y18 = (s3 - s4))
    (ey19 : y19 = (y0 * y18))
    (ey20 : y20 = (y17 - y19))
    (ey21 : y21 = (y20 - y8))
    (ey22 : y22 = (y6 * y21))
    (ey23 : y23 = (y14 + y22))
    : y2 = y23 := by
  have h18 : x80 = s3 - s4 := by linear_combination ex80 + ex79
  have h19 : x82 = -4*s3 + 4*s4 := by linear_combination ex82 + (x81)*h18 + (s3 - s4)*ex81
  have h20 : x83 = 12*s0 - 12*s1 := by linear_combination ex83 + (x78)*ex66 + (12)*ex78
  have h21 : x84 = -12*s0 + 12*s1 - 4*s3 + 4*s4 := by linear_combination ex84 + h19 - h20
  have h22 : x95 = -24*s0 + 24*s1 - 8*s3 + 8*s4 := by linear_combination ex95 + (x84)*ex63 + (2)*h21
  have h23 : x61 = 8*s0 := by linear_combination ex61 + (s0)*ex60
  have h24 : x62 = -8*s0 + s6 := by linear_combination ex62 - h23
  have h25 : x64 = 2*s3 := by linear_combination ex64 + (s3)*ex63
  have h26 : x65 = -8*s0 - 2*s3 + s6 := by linear_combination ex65 + h24 - h25
  have h27 : x96 = -32*s0 + 24*s1 - 10*s3 + 8*s4 + s6 := by linear_combination ex96 + h26 + h22
  have h28 : x97 = 12*s0 - 12*s1 + 4*s3 - 4*s4 := by linear_combination ex97 - h21
  have h29 : x98 = 24*s0 - 24*s1 + 8*s3 - 8*s4 := by linear_combination ex98 + (x97)*ex63 + (2)*h28
  have h30 : x89 = s4 - s5 := by linear_combination ex89 + ex88
  have h31 : x91 = -16*s4 + 16*s5 := by linear_combination ex91 + (x90)*h30 + (s4 - s5)*ex90
  have h32 : x93 = 32*s1 - 32*s2 := by linear_combination ex93 + (x92)*ex87 + (s1 - s2)*ex92
  have h33 : x94 = -32*s1 + 32*s2 - 16*s4 + 16*s5 := by linear_combination ex94 + h31 - h32
  have h34 : x99 = -128/3*s1 + 128/3*s2 - 64/3*s4 + 64/3*s5 := by linear_combination ex99 + (x94)*ex86 + (4/3)*h33
  have h35 : x100 = 24*s0 - 200/3*s1 + 128/3*s2 + 8*s3 - 88/3*s4 + 64/3*s5 := by linear_combination ex100 + h29 + h34
  have h36 : x67 = 12*s1 := by linear_combination ex67 + (s1)*ex66
  have h37 : x68 = -12*s1 + s7 := by linear_combination ex68 - h36
  have h38 : x70 = 3*s4 := by linear_combination ex70 + (s4)*ex69
  have h39 : x71 = -12*s1 - 3*s4 + s7 := by linear_combination ex71 + h37 - h38
  have h40 : x101 = 24*s0 - 236/3*s1 + 128/3*s2 + 8*s3 - 97/3*s4 + 64/3*s5 + s7 := by linear_combination ex101 + h39 + h35
  have h41 : x107 = 64/3*s0 - 16*s1 + 20/3*s3 - 16/3*s4 - 2/3*s6 := by linear_combination ex107 + (x106)*h27 + (-32*s0 + 24*s1 - 10*s3 + 8*s4 + s6)*ex106
  have h42 : x108 = 8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + 2/3*s6 + s7 := by linear_combination ex108 + h40 - h41
  have h43 : x114 = 2/3*s0 - 47/3*s1 + 32/3*s2 + 1/3*s3 - 27/4*s4 + 16/3*s5 + 1/6*s6 + 1/4*s7 := by linear_combination ex114 + (x108)*ex85 + (1/4)*h42
  have h44 : x73 = 16*s2 := by linear_combination ex73 + (s2)*ex72
  have h45 : x74 = -16*s2 + s8 := by linear_combination ex74 - h44
  have h46 : x76 = 5*s5 := by linear_combination ex76 + (s5)*ex75
  have h47 : x77 = -16*s2 - 5*s5 + s8 := by linear_combination ex77 + h45 - h46
  have h48 : x102 = 32*s1 - 32*s2 + 16*s4 - 16*s5 := by linear_combination ex102 - h33
  have h49 : x103 = 128/3*s1 - 128/3*s2 + 64/3*s4 - 64/3*s5 := by linear_combination ex103 + (x102)*ex86 + (4/3)*h48
  have h50 : x104 = 128/3*s1 - 176/3*s2 + 64/3*s4 - 79/3*s5 + s8 := by linear_combination ex104 + h47 + h49
  have h51 : x110 = -8/9*s0 + 188/9*s1 - 128/9*s2 - 4/9*s3 + 9*s4 - 64/9*s5 - 2/9*s6 - 1/3*s7 := by linear_combination ex110 + (x109)*h42 + (8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + 2/3*s6 + s7)*ex109
  have h52 : x111 = 8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 2/9*s6 + 1/3*s7 + s8 := by linear_combination ex111 + h50 - h51
  have h53 : x113 = 2/11*s0 + 49/11*s1 - 100/11*s2 + 1/11*s3 + 111/44*s4 - 173/44*s5 + 1/22*s6 + 3/44*s7 + 9/44*s8 := by linear_combination ex113 + (x112)*h52 + (8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 2/9*s6 + 1/3*s7 + s8)*ex112
  have h54 : x115 = -2/33*s0 - 49/33*s1 + 100/33*s2 - 1/33*s3 - 37/44*s4 + 173/132*s5 - 1/66*s6 - 1/44*s7 - 3/44*s8 := by linear_combination ex115 + (x113)*ex109 + (-1/3)*h53
  have h55 : x116 = 8/11*s0 - 156/11*s1 + 84/11*s2 + 4/11*s3 - 65/11*s4 + 177/44*s5 + 2/11*s6 + 3/11*s7 + 3/44*s8 := by linear_combination ex116 + h43 - h54
  have h56 : x117 = -32/3*s0 + 8*s1 - 10/3*s3 + 8/3*s4 + 1/3*s6 := by linear_combination ex117 + (x105)*h27 + (-32*s0 + 24*s1 - 10*s3 + 8*s4 + s6)*ex105
  have h57 : x118 = -16/33*s0 + 104/11*s1 - 56/11*s2 - 8/33*s3 + 130/33*s4 - 59/22*s5 - 4/33*s6 - 2/11*s7 - 1/22*s8 := by linear_combination ex118 + (x116)*ex106 + (-2/3)*h55
  have h58 : x119 = -112/11*s0 - 16/11*s1 + 56/11*s2 - 34/11*s3 - 14/11*s4 + 59/22*s5 + 5/11*s6 + 2/11*s7 + 1/22*s8 := by linear_combination ex119 + h56 - h57
  have h59 : x120 = -8/11*s0 + 156/11*s1 - 84/11*s2 - 4/11*s3 + 65/11*s4 - 177/44*s5 - 2/11*s6 - 3/11*s7 - 3/44*s8 := by linear_combination ex120 - h55
  have h60 : x121 = -120/11*s0 + 140/11*s1 - 28/11*s2 - 38/11*s3 + 51/11*s4 - 59/44*s5 + 3/11*s6 - 1/11*s7 - 1/44*s8 := by linear_combination ex121 + h58 + h59
  have h61 : x122 = 12/11*s0 + 8/11*s1 - 28/11*s2 + 6/11*s3 + 7/11*s4 - 59/44*s5 + 3/11*s6 - 1/11*s7 - 1/44*s8 := by linear_combination ex122 + h60 - h21
  have h62 : x123 = -12/11*s0 - 8/11*s1 + 28/11*s2 - 6/11*s3 - 7/11*s4 + 59/44*s5 - 3/11*s6 + 1/11*s7 + 1/44*s8 := by linear_combination ex123 - h61
  have h63 : x124 = -24/11*s0 - 16/11*s1 + 56/11*s2 - 12/11*s3 - 14/11*s4 + 59/22*s5 - 6/11*s6 + 2/11*s7 + 1/22*s8 := by linear_combination ex124 + (x123)*ex63 + (2)*h62
  have h64 : x133 = -2/11*s0 - 49/11*s1 + 100/11*s2 - 1/11*s3 - 111/44*s4 + 173/44*s5 - 1/22*s6 - 3/44*s7 - 9/44*s8 := by linear_combination ex133 - h53
  have h65 : x134 = 6/11*s0 - 205/11*s1 + 184/11*s2 + 3/11*s3 - 371/44*s4 + 175/22*s5 + 3/22*s6 + 9/44*s7 - 3/22*s8 := by linear_combination ex134 + h55 + h64
  have h66 : x135 = 6/11*s0 + 147/11*s1 - 168/11*s2 + 3/11*s3 + 333/44*s4 - 177/22*s5 + 3/22*s6 + 9/44*s7 - 3/22*s8 := by linear_combination ex135 + h65 - h33
  have h67 : x136 = -6/11*s0 - 147/11*s1 + 168/11*s2 - 3/11*s3 - 333/44*s4 + 177/22*s5 - 3/22*s6 - 9/44*s7 + 3/22*s8 := by linear_combination ex136 - h66
  have h68 : x137 = -8/11*s0 - 196/11*s1 + 224/11*s2 - 4/11*s3 - 111/11*s4 + 118/11*s5 - 2/11*s6 - 3/11*s7 + 2/11*s8 := by linear_combination ex137 + (x136)*ex86 + (4/3)*h67
  have h69 : y1 = -96/11*s0 - 64/11*s1 + 224/11*s2 - 48/11*s3 - 56/11*s4 + 118/11*s5 - 24/11*s6 + 8/11*s7 + 2/11*s8 := by linear_combination ey1 + (y0)*h63 + (-24/11*s0 - 16/11*s1 + 56/11*s2 - 12/11*s3 - 14/11*s4 + 59/22*s5 - 6/11*s6 + 2/11*s7 + 1/22*s8)*ey0
  have h70 : y17 = -12*s0 + 12*s1 := by linear_combination ey17 + (y16)*ey15 + (s0 - s1)*ey16
  have h71 : y19 = 4*s3 - 4*s4 := by linear_combination ey19 + (y18)*ey0 + (4)*ey18
  have h72 : y20 = -12*s0 + 12*s1 - 4*s3 + 4*s4 := by linear_combination ey20 + h70 - h71
  have h73 : y4 = 8*s0 := by linear_combination ey4 + (s0)*ey3
  have h74 : y5 = -8*s0 + s6 := by linear_combination ey5 - h73
  have h75 : y7 = 2*s3 := by linear_combination ey7 + (s3)*ey6
  have h76 : y8 = -8*s0 - 2*s3 + s6 := by linear_combination ey8 + h74 - h75
  have h77 : y21 = -4*s0 + 12*s1 - 2*s3 + 4*s4 - s6 := by linear_combination ey21 + h72 - h76
  have h78 : y22 = -8*s0 + 24*s1 - 4*s3 + 8*s4 - 2*s6 := by linear_combination ey22 + (y21)*ey6 + (2)*h77
  have h79 : y2 = -8*s0 + 12*s1 - 4*s3 + 5*s4 - 2*s6 + s7 := by linear_combination ey2 + h69 - h68
  have h80 : y10 = 12*s1 := by linear_combination ey10 + (s1)*ey9
  have h81 : y11 = -12*s1 + s7 := by linear_combination ey11 - h80
  have h82 : y13 = 3*s4 := by linear_combination ey13 + (s4)*ey12
  have h83 : y14 = -12*s1 - 3*s4 + s7 := by linear_combination ey14 + h81 - h82
  have h84 : y23 = -8*s0 + 12*s1 - 4*s3 + 5*s4 - 2*s6 + s7 := by linear_combination ey23 + h83 + h78
  have h85 : y2 = y23 := by linear_combination h79 - h84
  exact h85

/-- first coupled force equation -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 40) * (4:ℝ)) - (n 41)) = ((((s 7) - ((s 1) * (12:ℝ))) - ((s 4) * (3:ℝ))) + ((2:ℝ) * (((((s 0) - (s 1)) * (-12:ℝ)) - ((4:ℝ) * ((s 3) - (s 4)))) - (((s 6) - ((s 0) * (8:ℝ))) - ((s 3) * (2:ℝ))))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 6 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 136) (g.valR s u 137) (4:ℝ) _ _ (8:ℝ) _ _ (2:ℝ) _ _ (12:ℝ) _ _ (3:ℝ) _ _ _ (-12:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 0 60 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 1 61 (.bin .mul 0 60) rfl rfl) (Graph.row wf s u 2 62 (.bin .sub 6 61) rfl rfl) (Graph.row wf s u 3 63 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 4 64 (.bin .mul 3 63) rfl rfl) (Graph.row wf s u 5 65 (.bin .sub 62 64) rfl rfl) (Graph.row wf s u 6 66 (.lit 0x4028000000000000 (12) 1) rfl rfl) (Graph.row wf s u 7 67 (.bin .mul 1 66) rfl rfl) (Graph.row wf s u 8 68 (.bin .sub 7 67) rfl rfl) (Graph.row wf s u 9 69 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 10 70 (.bin .mul 4 69) rfl rfl) (Graph.row wf s u 11 71 (.bin .sub 68 70) rfl rfl) (Graph.row wf s u 12 72 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 13 73 (.bin .mul 2 72) rfl rfl) (Graph.row wf s u 14 74 (.bin .sub 8 73) rfl rfl) (Graph.row wf s u 15 75 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 16 76 (.bin .mul 5 75) rfl rfl) (Graph.row wf s u 17 77 (.bin .sub 74 76) rfl rfl) (Graph.row wf s u 18 78 (.bin .sub 0 1) rfl rfl) (Graph.row wf s u 19 79 (.una .neg 4) rfl rfl) (Graph.row wf s u 20 80 (.bin .add 3 79) rfl rfl) (Graph.row wf s u 21 81 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 22 82 (.bin .mul 80 81) rfl rfl) (Graph.row wf s u 23 83 (.bin .mul 66 78) rfl rfl) (Graph.row wf s u 24 84 (.bin .sub 82 83) rfl rfl) (Graph.row wf s u 25 85 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 26 86 (.lit 0x3ff5555555555555 (4) 3) rfl rfl) (Graph.row wf s u 27 87 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 28 88 (.una .neg 5) rfl rfl) (Graph.row wf s u 29 89 (.bin .add 4 88) rfl rfl) (Graph.row wf s u 30 90 (.lit 0xc030000000000000 (-16) 1) rfl rfl) (Graph.row wf s u 31 91 (.bin .mul 89 90) rfl rfl) (Graph.row wf s u 32 92 (.lit 0x4040000000000000 (32) 1) rfl rfl) (Graph.row wf s u 33 93 (.bin .mul 87 92) rfl rfl) (Graph.row wf s u 34 94 (.bin .sub 91 93) rfl rfl) (Graph.row wf s u 35 95 (.bin .mul 63 84) rfl rfl) (Graph.row wf s u 36 96 (.bin .add 65 95) rfl rfl) (Graph.row wf s u 37 97 (.una .neg 84) rfl rfl) (Graph.row wf s u 38 98 (.bin .mul 63 97) rfl rfl) (Graph.row wf s u 39 99 (.bin .mul 86 94) rfl rfl) (Graph.row wf s u 40 100 (.bin .add 98 99) rfl rfl) (Graph.row wf s u 41 101 (.bin .add 71 100) rfl rfl) (Graph.row wf s u 42 102 (.una .neg 94) rfl rfl) (Graph.row wf s u 43 103 (.bin .mul 86 102) rfl rfl) (Graph.row wf s u 44 104 (.bin .add 77 103) rfl rfl) (Graph.row wf s u 45 105 (.lit 0x3fd5555555555555 (1) 3) rfl rfl) (Graph.row wf s u 46 106 (.lit 0xbfe5555555555555 (-2) 3) rfl rfl) (Graph.row wf s u 47 107 (.bin .mul 96 106) rfl rfl) (Graph.row wf s u 48 108 (.bin .sub 101 107) rfl rfl) (Graph.row wf s u 49 109 (.lit 0xbfd5555555555555 (-1) 3) rfl rfl) (Graph.row wf s u 50 110 (.bin .mul 108 109) rfl rfl) (Graph.row wf s u 51 111 (.bin .sub 104 110) rfl rfl) (Graph.row wf s u 52 112 (.lit 0x3fca2e8ba2e8ba2f (9) 44) rfl rfl) (Graph.row wf s u 53 113 (.bin .mul 111 112) rfl rfl) (Graph.row wf s u 54 114 (.bin .mul 85 108) rfl rfl) (Graph.row wf s u 55 115 (.bin .mul 109 113) rfl rfl) (Graph.row wf s u 56 116 (.bin .sub 114 115) rfl rfl) (Graph.row wf s u 57 117 (.bin .mul 96 105) rfl rfl) (Graph.row wf s u 58 118 (.bin .mul 106 116) rfl rfl) (Graph.row wf s u 59 119 (.bin .sub 117 118) rfl rfl) (Graph.row wf s u 60 120 (.una .neg 116) rfl rfl) (Graph.row wf s u 61 121 (.bin .add 119 120) rfl rfl) (Graph.row wf s u 62 122 (.bin .sub 121 84) rfl rfl) (Graph.row wf s u 63 123 (.una .neg 122) rfl rfl) (Graph.row wf s u 64 124 (.bin .mul 63 123) rfl rfl) (Graph.row wf s u 73 133 (.una .neg 113) rfl rfl) (Graph.row wf s u 74 134 (.bin .add 116 133) rfl rfl) (Graph.row wf s u 75 135 (.bin .sub 134 94) rfl rfl) (Graph.row wf s u 76 136 (.una .neg 135) rfl rfl) (Graph.row wf s u 77 137 (.bin .mul 86 136) rfl rfl) (by norm_num) rfl rfl (by norm_num) rfl rfl (by norm_num) rfl rfl (by norm_num) rfl rfl (by norm_num) rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x133 x134 x135 x136 x137 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 : ℝ)
    (ex60 : x60 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = (s0 * x60))
    (ex62 : x62 = (s6 - x61))
    (ex63 : x63 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex64 : x64 = (s3 * x63))
    (ex65 : x65 = (x62 - x64))
    (ex66 : x66 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex67 : x67 = (s1 * x66))
    (ex68 : x68 = (s7 - x67))
    (ex69 : x69 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (s4 * x69))
    (ex71 : x71 = (x68 - x70))
    (ex72 : x72 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex73 : x73 = (s2 * x72))
    (ex74 : x74 = (s8 - x73))
    (ex75 : x75 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex76 : x76 = (s5 * x75))
    (ex77 : x77 = (x74 - x76))
    (ex78 : x78 = (s0 - s1))
    (ex79 : x79 = (-s4))
    (ex80 : x80 = (s3 + x79))
    (ex81 : x81 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex82 : x82 = (x80 * x81))
    (ex83 : x83 = (x66 * x78))
    (ex84 : x84 = (x82 - x83))
    (ex85 : x85 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex86 : x86 = ((4:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex87 : x87 = (s1 - s2))
    (ex88 : x88 = (-s5))
    (ex89 : x89 = (s4 + x88))
    (ex90 : x90 = ((-16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex91 : x91 = (x89 * x90))
    (ex92 : x92 = ((32:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex93 : x93 = (x87 * x92))
    (ex94 : x94 = (x91 - x93))
    (ex95 : x95 = (x63 * x84))
    (ex96 : x96 = (x65 + x95))
    (ex97 : x97 = (-x84))
    (ex98 : x98 = (x63 * x97))
    (ex99 : x99 = (x86 * x94))
    (ex100 : x100 = (x98 + x99))
    (ex101 : x101 = (x71 + x100))
    (ex102 : x102 = (-x94))
    (ex103 : x103 = (x86 * x102))
    (ex104 : x104 = (x77 + x103))
    (ex105 : x105 = ((1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex106 : x106 = ((-2:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex107 : x107 = (x96 * x106))
    (ex108 : x108 = (x101 - x107))
    (ex109 : x109 = ((-1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex110 : x110 = (x108 * x109))
    (ex111 : x111 = (x104 - x110))
    (ex112 : x112 = ((9:ℤ):ℝ)/((44:ℕ):ℝ))
    (ex113 : x113 = (x111 * x112))
    (ex114 : x114 = (x85 * x108))
    (ex115 : x115 = (x109 * x113))
    (ex116 : x116 = (x114 - x115))
    (ex117 : x117 = (x96 * x105))
    (ex118 : x118 = (x106 * x116))
    (ex119 : x119 = (x117 - x118))
    (ex120 : x120 = (-x116))
    (ex121 : x121 = (x119 + x120))
    (ex122 : x122 = (x121 - x84))
    (ex123 : x123 = (-x122))
    (ex124 : x124 = (x63 * x123))
    (ex133 : x133 = (-x113))
    (ex134 : x134 = (x116 + x133))
    (ex135 : x135 = (x134 - x94))
    (ex136 : x136 = (-x135))
    (ex137 : x137 = (x86 * x136))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (x137 * y1))
    (ey3 : y3 = (x124 * y0))
    (ey4 : y4 = (y2 - y3))
    (ey5 : y5 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (s1 * y5))
    (ey7 : y7 = (s7 - y6))
    (ey8 : y8 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9 : y9 = (s4 * y8))
    (ey10 : y10 = (y7 - y9))
    (ey11 : y11 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (s2 * y11))
    (ey13 : y13 = (s8 - y12))
    (ey14 : y14 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey15 : y15 = (s5 * y14))
    (ey16 : y16 = (y13 - y15))
    (ey17 : y17 = (s1 - s2))
    (ey18 : y18 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey19 : y19 = ((-32:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey20 : y20 = (y17 * y19))
    (ey21 : y21 = (s4 - s5))
    (ey22 : y22 = (y11 * y21))
    (ey23 : y23 = (y20 - y22))
    (ey24 : y24 = (y18 * y23))
    (ey25 : y25 = (y0 * y10))
    (ey26 : y26 = (y24 - y25))
    (ey27 : y27 = (y16 + y26))
    : y4 = y27 := by
  have h18 : x80 = s3 - s4 := by linear_combination ex80 + ex79
  have h19 : x82 = -4*s3 + 4*s4 := by linear_combination ex82 + (x81)*h18 + (s3 - s4)*ex81
  have h20 : x83 = 12*s0 - 12*s1 := by linear_combination ex83 + (x78)*ex66 + (12)*ex78
  have h21 : x84 = -12*s0 + 12*s1 - 4*s3 + 4*s4 := by linear_combination ex84 + h19 - h20
  have h22 : x97 = 12*s0 - 12*s1 + 4*s3 - 4*s4 := by linear_combination ex97 - h21
  have h23 : x98 = 24*s0 - 24*s1 + 8*s3 - 8*s4 := by linear_combination ex98 + (x97)*ex63 + (2)*h22
  have h24 : x89 = s4 - s5 := by linear_combination ex89 + ex88
  have h25 : x91 = -16*s4 + 16*s5 := by linear_combination ex91 + (x90)*h24 + (s4 - s5)*ex90
  have h26 : x93 = 32*s1 - 32*s2 := by linear_combination ex93 + (x92)*ex87 + (s1 - s2)*ex92
  have h27 : x94 = -32*s1 + 32*s2 - 16*s4 + 16*s5 := by linear_combination ex94 + h25 - h26
  have h28 : x99 = -128/3*s1 + 128/3*s2 - 64/3*s4 + 64/3*s5 := by linear_combination ex99 + (x94)*ex86 + (4/3)*h27
  have h29 : x100 = 24*s0 - 200/3*s1 + 128/3*s2 + 8*s3 - 88/3*s4 + 64/3*s5 := by linear_combination ex100 + h23 + h28
  have h30 : x67 = 12*s1 := by linear_combination ex67 + (s1)*ex66
  have h31 : x68 = -12*s1 + s7 := by linear_combination ex68 - h30
  have h32 : x70 = 3*s4 := by linear_combination ex70 + (s4)*ex69
  have h33 : x71 = -12*s1 - 3*s4 + s7 := by linear_combination ex71 + h31 - h32
  have h34 : x101 = 24*s0 - 236/3*s1 + 128/3*s2 + 8*s3 - 97/3*s4 + 64/3*s5 + s7 := by linear_combination ex101 + h33 + h29
  have h35 : x102 = 32*s1 - 32*s2 + 16*s4 - 16*s5 := by linear_combination ex102 - h27
  have h36 : x103 = 128/3*s1 - 128/3*s2 + 64/3*s4 - 64/3*s5 := by linear_combination ex103 + (x102)*ex86 + (4/3)*h35
  have h37 : x73 = 16*s2 := by linear_combination ex73 + (s2)*ex72
  have h38 : x74 = -16*s2 + s8 := by linear_combination ex74 - h37
  have h39 : x76 = 5*s5 := by linear_combination ex76 + (s5)*ex75
  have h40 : x77 = -16*s2 - 5*s5 + s8 := by linear_combination ex77 + h38 - h39
  have h41 : x104 = 128/3*s1 - 176/3*s2 + 64/3*s4 - 79/3*s5 + s8 := by linear_combination ex104 + h40 + h36
  have h42 : x61 = 8*s0 := by linear_combination ex61 + (s0)*ex60
  have h43 : x62 = -8*s0 + s6 := by linear_combination ex62 - h42
  have h44 : x64 = 2*s3 := by linear_combination ex64 + (s3)*ex63
  have h45 : x65 = -8*s0 - 2*s3 + s6 := by linear_combination ex65 + h43 - h44
  have h46 : x95 = -24*s0 + 24*s1 - 8*s3 + 8*s4 := by linear_combination ex95 + (x84)*ex63 + (2)*h21
  have h47 : x96 = -32*s0 + 24*s1 - 10*s3 + 8*s4 + s6 := by linear_combination ex96 + h45 + h46
  have h48 : x107 = 64/3*s0 - 16*s1 + 20/3*s3 - 16/3*s4 - 2/3*s6 := by linear_combination ex107 + (x106)*h47 + (-32*s0 + 24*s1 - 10*s3 + 8*s4 + s6)*ex106
  have h49 : x108 = 8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + 2/3*s6 + s7 := by linear_combination ex108 + h34 - h48
  have h50 : x110 = -8/9*s0 + 188/9*s1 - 128/9*s2 - 4/9*s3 + 9*s4 - 64/9*s5 - 2/9*s6 - 1/3*s7 := by linear_combination ex110 + (x109)*h49 + (8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + 2/3*s6 + s7)*ex109
  have h51 : x111 = 8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 2/9*s6 + 1/3*s7 + s8 := by linear_combination ex111 + h41 - h50
  have h52 : x113 = 2/11*s0 + 49/11*s1 - 100/11*s2 + 1/11*s3 + 111/44*s4 - 173/44*s5 + 1/22*s6 + 3/44*s7 + 9/44*s8 := by linear_combination ex113 + (x112)*h51 + (8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 2/9*s6 + 1/3*s7 + s8)*ex112
  have h53 : x114 = 2/3*s0 - 47/3*s1 + 32/3*s2 + 1/3*s3 - 27/4*s4 + 16/3*s5 + 1/6*s6 + 1/4*s7 := by linear_combination ex114 + (x108)*ex85 + (1/4)*h49
  have h54 : x115 = -2/33*s0 - 49/33*s1 + 100/33*s2 - 1/33*s3 - 37/44*s4 + 173/132*s5 - 1/66*s6 - 1/44*s7 - 3/44*s8 := by linear_combination ex115 + (x113)*ex109 + (-1/3)*h52
  have h55 : x116 = 8/11*s0 - 156/11*s1 + 84/11*s2 + 4/11*s3 - 65/11*s4 + 177/44*s5 + 2/11*s6 + 3/11*s7 + 3/44*s8 := by linear_combination ex116 + h53 - h54
  have h56 : x117 = -32/3*s0 + 8*s1 - 10/3*s3 + 8/3*s4 + 1/3*s6 := by linear_combination ex117 + (x105)*h47 + (-32*s0 + 24*s1 - 10*s3 + 8*s4 + s6)*ex105
  have h57 : x118 = -16/33*s0 + 104/11*s1 - 56/11*s2 - 8/33*s3 + 130/33*s4 - 59/22*s5 - 4/33*s6 - 2/11*s7 - 1/22*s8 := by linear_combination ex118 + (x116)*ex106 + (-2/3)*h55
  have h58 : x119 = -112/11*s0 - 16/11*s1 + 56/11*s2 - 34/11*s3 - 14/11*s4 + 59/22*s5 + 5/11*s6 + 2/11*s7 + 1/22*s8 := by linear_combination ex119 + h56 - h57
  have h59 : x120 = -8/11*s0 + 156/11*s1 - 84/11*s2 - 4/11*s3 + 65/11*s4 - 177/44*s5 - 2/11*s6 - 3/11*s7 - 3/44*s8 := by linear_combination ex120 - h55
  have h60 : x121 = -120/11*s0 + 140/11*s1 - 28/11*s2 - 38/11*s3 + 51/11*s4 - 59/44*s5 + 3/11*s6 - 1/11*s7 - 1/44*s8 := by linear_combination ex121 + h58 + h59
  have h61 : x122 = 12/11*s0 + 8/11*s1 - 28/11*s2 + 6/11*s3 + 7/11*s4 - 59/44*s5 + 3/11*s6 - 1/11*s7 - 1/44*s8 := by linear_combination ex122 + h60 - h21
  have h62 : x123 = -12/11*s0 - 8/11*s1 + 28/11*s2 - 6/11*s3 - 7/11*s4 + 59/44*s5 - 3/11*s6 + 1/11*s7 + 1/44*s8 := by linear_combination ex123 - h61
  have h63 : x124 = -24/11*s0 - 16/11*s1 + 56/11*s2 - 12/11*s3 - 14/11*s4 + 59/22*s5 - 6/11*s6 + 2/11*s7 + 1/22*s8 := by linear_combination ex124 + (x123)*ex63 + (2)*h62
  have h64 : x133 = -2/11*s0 - 49/11*s1 + 100/11*s2 - 1/11*s3 - 111/44*s4 + 173/44*s5 - 1/22*s6 - 3/44*s7 - 9/44*s8 := by linear_combination ex133 - h52
  have h65 : x134 = 6/11*s0 - 205/11*s1 + 184/11*s2 + 3/11*s3 - 371/44*s4 + 175/22*s5 + 3/22*s6 + 9/44*s7 - 3/22*s8 := by linear_combination ex134 + h55 + h64
  have h66 : x135 = 6/11*s0 + 147/11*s1 - 168/11*s2 + 3/11*s3 + 333/44*s4 - 177/22*s5 + 3/22*s6 + 9/44*s7 - 3/22*s8 := by linear_combination ex135 + h65 - h27
  have h67 : x136 = -6/11*s0 - 147/11*s1 + 168/11*s2 - 3/11*s3 - 333/44*s4 + 177/22*s5 - 3/22*s6 - 9/44*s7 + 3/22*s8 := by linear_combination ex136 - h66
  have h68 : x137 = -8/11*s0 - 196/11*s1 + 224/11*s2 - 4/11*s3 - 111/11*s4 + 118/11*s5 - 2/11*s6 - 3/11*s7 + 2/11*s8 := by linear_combination ex137 + (x136)*ex86 + (4/3)*h67
  have h69 : y2 = -48/11*s0 - 1176/11*s1 + 1344/11*s2 - 24/11*s3 - 666/11*s4 + 708/11*s5 - 12/11*s6 - 18/11*s7 + 12/11*s8 := by linear_combination ey2 + (y1)*h68 + (-8/11*s0 - 196/11*s1 + 224/11*s2 - 4/11*s3 - 111/11*s4 + 118/11*s5 - 2/11*s6 - 3/11*s7 + 2/11*s8)*ey1
  have h70 : y3 = -48/11*s0 - 32/11*s1 + 112/11*s2 - 24/11*s3 - 28/11*s4 + 59/11*s5 - 12/11*s6 + 4/11*s7 + 1/11*s8 := by linear_combination ey3 + (y0)*h63 + (-24/11*s0 - 16/11*s1 + 56/11*s2 - 12/11*s3 - 14/11*s4 + 59/22*s5 - 6/11*s6 + 2/11*s7 + 1/22*s8)*ey0
  have h71 : y20 = -32*s1 + 32*s2 := by linear_combination ey20 + (y19)*ey17 + (s1 - s2)*ey19
  have h72 : y22 = 16*s4 - 16*s5 := by linear_combination ey22 + (y21)*ey11 + (16)*ey21
  have h73 : y23 = -32*s1 + 32*s2 - 16*s4 + 16*s5 := by linear_combination ey23 + h71 - h72
  have h74 : y24 = -128*s1 + 128*s2 - 64*s4 + 64*s5 := by linear_combination ey24 + (y23)*ey18 + (4)*h73
  have h75 : y6 = 12*s1 := by linear_combination ey6 + (s1)*ey5
  have h76 : y7 = -12*s1 + s7 := by linear_combination ey7 - h75
  have h77 : y9 = 3*s4 := by linear_combination ey9 + (s4)*ey8
  have h78 : y10 = -12*s1 - 3*s4 + s7 := by linear_combination ey10 + h76 - h77
  have h79 : y25 = -24*s1 - 6*s4 + 2*s7 := by linear_combination ey25 + (y10)*ey0 + (2)*h78
  have h80 : y26 = -104*s1 + 128*s2 - 58*s4 + 64*s5 - 2*s7 := by linear_combination ey26 + h74 - h79
  have h81 : y4 = -104*s1 + 112*s2 - 58*s4 + 59*s5 - 2*s7 + s8 := by linear_combination ey4 + h69 - h70
  have h82 : y12 = 16*s2 := by linear_combination ey12 + (s2)*ey11
  have h83 : y13 = -16*s2 + s8 := by linear_combination ey13 - h82
  have h84 : y15 = 5*s5 := by linear_combination ey15 + (s5)*ey14
  have h85 : y16 = -16*s2 - 5*s5 + s8 := by linear_combination ey16 + h83 - h84
  have h86 : y27 = -104*s1 + 112*s2 - 58*s4 + 59*s5 - 2*s7 + s8 := by linear_combination ey27 + h85 + h80
  have h87 : y4 = y27 := by linear_combination h81 - h86
  exact h87

/-- second coupled force equation -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((n 41) * (6:ℝ)) - ((n 40) * (2:ℝ))) = ((((s 8) - ((s 2) * (16:ℝ))) - ((s 5) * (5:ℝ))) + (((4:ℝ) * ((((s 1) - (s 2)) * (-32:ℝ)) - ((16:ℝ) * ((s 4) - (s 5))))) - ((2:ℝ) * (((s 7) - ((s 1) * (12:ℝ))) - ((s 4) * (3:ℝ))))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 7 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 136) (g.valR s u 137) (2:ℝ) (6:ℝ) _ _ _ (12:ℝ) _ _ (3:ℝ) _ _ (16:ℝ) _ _ (5:ℝ) _ _ _ (4:ℝ) (-32:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 60 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 1 61 (.bin .mul 0 60) rfl rfl) (Graph.row wf s u 2 62 (.bin .sub 6 61) rfl rfl) (Graph.row wf s u 3 63 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 4 64 (.bin .mul 3 63) rfl rfl) (Graph.row wf s u 5 65 (.bin .sub 62 64) rfl rfl) (Graph.row wf s u 6 66 (.lit 0x4028000000000000 (12) 1) rfl rfl) (Graph.row wf s u 7 67 (.bin .mul 1 66) rfl rfl) (Graph.row wf s u 8 68 (.bin .sub 7 67) rfl rfl) (Graph.row wf s u 9 69 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 10 70 (.bin .mul 4 69) rfl rfl) (Graph.row wf s u 11 71 (.bin .sub 68 70) rfl rfl) (Graph.row wf s u 12 72 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 13 73 (.bin .mul 2 72) rfl rfl) (Graph.row wf s u 14 74 (.bin .sub 8 73) rfl rfl) (Graph.row wf s u 15 75 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 16 76 (.bin .mul 5 75) rfl rfl) (Graph.row wf s u 17 77 (.bin .sub 74 76) rfl rfl) (Graph.row wf s u 18 78 (.bin .sub 0 1) rfl rfl) (Graph.row wf s u 19 79 (.una .neg 4) rfl rfl) (Graph.row wf s u 20 80 (.bin .add 3 79) rfl rfl) (Graph.row wf s u 21 81 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 22 82 (.bin .mul 80 81) rfl rfl) (Graph.row wf s u 23 83 (.bin .mul 66 78) rfl rfl) (Graph.row wf s u 24 84 (.bin .sub 82 83) rfl rfl) (Graph.row wf s u 25 85 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 26 86 (.lit 0x3ff5555555555555 (4) 3) rfl rfl) (Graph.row wf s u 27 87 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 28 88 (.una .neg 5) rfl rfl) (Graph.row wf s u 29 89 (.bin .add 4 88) rfl rfl) (Graph.row wf s u 30 90 (.lit 0xc030000000000000 (-16) 1) rfl rfl) (Graph.row wf s u 31 91 (.bin .mul 89 90) rfl rfl) (Graph.row wf s u 32 92 (.lit 0x4040000000000000 (32) 1) rfl rfl) (Graph.row wf s u 33 93 (.bin .mul 87 92) rfl rfl) (Graph.row wf s u 34 94 (.bin .sub 91 93) rfl rfl) (Graph.row wf s u 35 95 (.bin .mul 63 84) rfl rfl) (Graph.row wf s u 36 96 (.bin .add 65 95) rfl rfl) (Graph.row wf s u 37 97 (.una .neg 84) rfl rfl) (Graph.row wf s u 38 98 (.bin .mul 63 97) rfl rfl) (Graph.row wf s u 39 99 (.bin .mul 86 94) rfl rfl) (Graph.row wf s u 40 100 (.bin .add 98 99) rfl rfl) (Graph.row wf s u 41 101 (.bin .add 71 100) rfl rfl) (Graph.row wf s u 42 102 (.una .neg 94) rfl rfl) (Graph.row wf s u 43 103 (.bin .mul 86 102) rfl rfl) (Graph.row wf s u 44 104 (.bin .add 77 103) rfl rfl) (Graph.row wf s u 45 105 (.lit 0x3fd5555555555555 (1) 3) rfl rfl) (Graph.row wf s u 46 106 (.lit 0xbfe5555555555555 (-2) 3) rfl rfl) (Graph.row wf s u 47 107 (.bin .mul 96 106) rfl rfl) (Graph.row wf s u 48 108 (.bin .sub 101 107) rfl rfl) (Graph.row wf s u 49 109 (.lit 0xbfd5555555555555 (-1) 3) rfl rfl) (Graph.row wf s u 50 110 (.bin .mul 108 109) rfl rfl) (Graph.row wf s u 51 111 (.bin .sub 104 110) rfl rfl) (Graph.row wf s u 52 112 (.lit 0x3fca2e8ba2e8ba2f (9) 44) rfl rfl) (Graph.row wf s u 53 113 (.bin .mul 111 112) rfl rfl) (Graph.row wf s u 54 114 (.bin .mul 85 108) rfl rfl) (Graph.row wf s u 55 115 (.bin .mul 109 113) rfl rfl) (Graph.row wf s u 56 116 (.bin .sub 114 115) rfl rfl) (Graph.row wf s u 57 117 (.bin .mul 96 105) rfl rfl) (Graph.row wf s u 58 118 (.bin .mul 106 116) rfl rfl) (Graph.row wf s u 59 119 (.bin .sub 117 118) rfl rfl) (Graph.row wf s u 60 120 (.una .neg 116) rfl rfl) (Graph.row wf s u 61 121 (.bin .add 119 120) rfl rfl) (Graph.row wf s u 62 122 (.bin .sub 121 84) rfl rfl) (Graph.row wf s u 63 123 (.una .neg 122) rfl rfl) (Graph.row wf s u 64 124 (.bin .mul 63 123) rfl rfl) (Graph.row wf s u 73 133 (.una .neg 113) rfl rfl) (Graph.row wf s u 74 134 (.bin .add 116 133) rfl rfl) (Graph.row wf s u 75 135 (.bin .sub 134 94) rfl rfl) (Graph.row wf s u 76 136 (.una .neg 135) rfl rfl) (Graph.row wf s u 77 137 (.bin .mul 86 136) rfl rfl) (by norm_num) (by norm_num) rfl rfl rfl (by norm_num) rfl rfl (by norm_num) rfl rfl (by norm_num) rfl rfl (by norm_num) rfl rfl rfl (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x133 x134 x135 x136 x137 x138 x139 x140 x141 x142 x143 x144 x147 x148 x149 x150 x151 x152 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : ℝ)
    (ex60 : x60 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = (s0 * x60))
    (ex62 : x62 = (s6 - x61))
    (ex63 : x63 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex64 : x64 = (s3 * x63))
    (ex65 : x65 = (x62 - x64))
    (ex66 : x66 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex67 : x67 = (s1 * x66))
    (ex68 : x68 = (s7 - x67))
    (ex69 : x69 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (s4 * x69))
    (ex71 : x71 = (x68 - x70))
    (ex72 : x72 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex73 : x73 = (s2 * x72))
    (ex74 : x74 = (s8 - x73))
    (ex75 : x75 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex76 : x76 = (s5 * x75))
    (ex77 : x77 = (x74 - x76))
    (ex78 : x78 = (s0 - s1))
    (ex79 : x79 = (-s4))
    (ex80 : x80 = (s3 + x79))
    (ex81 : x81 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex82 : x82 = (x80 * x81))
    (ex83 : x83 = (x66 * x78))
    (ex84 : x84 = (x82 - x83))
    (ex85 : x85 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex86 : x86 = ((4:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex87 : x87 = (s1 - s2))
    (ex88 : x88 = (-s5))
    (ex89 : x89 = (s4 + x88))
    (ex90 : x90 = ((-16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex91 : x91 = (x89 * x90))
    (ex92 : x92 = ((32:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex93 : x93 = (x87 * x92))
    (ex94 : x94 = (x91 - x93))
    (ex95 : x95 = (x63 * x84))
    (ex96 : x96 = (x65 + x95))
    (ex97 : x97 = (-x84))
    (ex98 : x98 = (x63 * x97))
    (ex99 : x99 = (x86 * x94))
    (ex100 : x100 = (x98 + x99))
    (ex101 : x101 = (x71 + x100))
    (ex102 : x102 = (-x94))
    (ex103 : x103 = (x86 * x102))
    (ex104 : x104 = (x77 + x103))
    (ex105 : x105 = ((1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex106 : x106 = ((-2:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex107 : x107 = (x96 * x106))
    (ex108 : x108 = (x101 - x107))
    (ex109 : x109 = ((-1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex110 : x110 = (x108 * x109))
    (ex111 : x111 = (x104 - x110))
    (ex112 : x112 = ((9:ℤ):ℝ)/((44:ℕ):ℝ))
    (ex113 : x113 = (x111 * x112))
    (ex114 : x114 = (x85 * x108))
    (ex115 : x115 = (x109 * x113))
    (ex116 : x116 = (x114 - x115))
    (ex117 : x117 = (x96 * x105))
    (ex118 : x118 = (x106 * x116))
    (ex119 : x119 = (x117 - x118))
    (ex120 : x120 = (-x116))
    (ex121 : x121 = (x119 + x120))
    (ex122 : x122 = (x121 - x84))
    (ex123 : x123 = (-x122))
    (ex124 : x124 = (x63 * x123))
    (ex125 : x125 = (x65 + x124))
    (ex126 : x126 = ((32:ℤ):ℝ)/((33:ℕ):ℝ))
    (ex127 : x127 = (x125 * x126))
    (ex128 : x128 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    (ex129 : x129 = (x127 * x128))
    (ex130 : x130 = (s3 + x129))
    (ex133 : x133 = (-x113))
    (ex134 : x134 = (x116 + x133))
    (ex135 : x135 = (x134 - x94))
    (ex136 : x136 = (-x135))
    (ex137 : x137 = (x86 * x136))
    (ex138 : x138 = (-x124))
    (ex139 : x139 = (x137 + x138))
    (ex140 : x140 = (x71 + x139))
    (ex141 : x141 = ((64:ℤ):ℝ)/((131:ℕ):ℝ))
    (ex142 : x142 = (x140 * x141))
    (ex143 : x143 = (x128 * x142))
    (ex144 : x144 = (s4 + x143))
    (ex147 : x147 = (-x137))
    (ex148 : x148 = (x77 + x147))
    (ex149 : x149 = ((64:ℤ):ℝ)/((261:ℕ):ℝ))
    (ex150 : x150 = (x148 * x149))
    (ex151 : x151 = (x128 * x150))
    (ex152 : x152 = (s5 + x151))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (x144 * y0))
    (ey3 : y3 = (x130 + y2))
    (ey4 : y4 = (x152 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (s4 * y0))
    (ey7 : y7 = (s3 + y6))
    (ey8 : y8 = (s5 * y1))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (y5 - y9))
    (ey11 : y11 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (s0 * y11))
    (ey13 : y13 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey14 : y14 = (s1 * y13))
    (ey15 : y15 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey16 : y16 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey17 : y17 = (s2 * y16))
    (ey18 : y18 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey19 : y19 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    (ey20 : y20 = (s6 + s7))
    (ey21 : y21 = (s8 + y20))
    (ey22 : y22 = (y12 + y14))
    (ey23 : y23 = (y17 + y22))
    (ey24 : y24 = (y21 - y23))
    (ey25 : y25 = (x130 * y0))
    (ey26 : y26 = (x144 * y15))
    (ey27 : y27 = (y25 + y26))
    (ey28 : y28 = (x152 * y18))
    (ey29 : y29 = (y27 + y28))
    (ey30 : y30 = (y24 - y29))
    (ey31 : y31 = (y19 * y30))
    : y10 = y31 := by
  have h18 : x61 = 8*s0 := by linear_combination ex61 + (s0)*ex60
  have h19 : x62 = -8*s0 + s6 := by linear_combination ex62 - h18
  have h20 : x64 = 2*s3 := by linear_combination ex64 + (s3)*ex63
  have h21 : x65 = -8*s0 - 2*s3 + s6 := by linear_combination ex65 + h19 - h20
  have h22 : x67 = 12*s1 := by linear_combination ex67 + (s1)*ex66
  have h23 : x68 = -12*s1 + s7 := by linear_combination ex68 - h22
  have h24 : x70 = 3*s4 := by linear_combination ex70 + (s4)*ex69
  have h25 : x71 = -12*s1 - 3*s4 + s7 := by linear_combination ex71 + h23 - h24
  have h26 : x73 = 16*s2 := by linear_combination ex73 + (s2)*ex72
  have h27 : x74 = -16*s2 + s8 := by linear_combination ex74 - h26
  have h28 : x76 = 5*s5 := by linear_combination ex76 + (s5)*ex75
  have h29 : x77 = -16*s2 - 5*s5 + s8 := by linear_combination ex77 + h27 - h28
  have h30 : x80 = s3 - s4 := by linear_combination ex80 + ex79
  have h31 : x82 = -4*s3 + 4*s4 := by linear_combination ex82 + (x81)*h30 + (s3 - s4)*ex81
  have h32 : x83 = 12*s0 - 12*s1 := by linear_combination ex83 + (x78)*ex66 + (12)*ex78
  have h33 : x84 = -12*s0 + 12*s1 - 4*s3 + 4*s4 := by linear_combination ex84 + h31 - h32
  have h34 : x95 = -24*s0 + 24*s1 - 8*s3 + 8*s4 := by linear_combination ex95 + (x84)*ex63 + (2)*h33
  have h35 : x96 = -32*s0 + 24*s1 - 10*s3 + 8*s4 + s6 := by linear_combination ex96 + h21 + h34
  have h36 : x117 = -32/3*s0 + 8*s1 - 10/3*s3 + 8/3*s4 + 1/3*s6 := by linear_combination ex117 + (x105)*h35 + (-32*s0 + 24*s1 - 10*s3 + 8*s4 + s6)*ex105
  have h37 : x97 = 12*s0 - 12*s1 + 4*s3 - 4*s4 := by linear_combination ex97 - h33
  have h38 : x98 = 24*s0 - 24*s1 + 8*s3 - 8*s4 := by linear_combination ex98 + (x97)*ex63 + (2)*h37
  have h39 : x89 = s4 - s5 := by linear_combination ex89 + ex88
  have h40 : x91 = -16*s4 + 16*s5 := by linear_combination ex91 + (x90)*h39 + (s4 - s5)*ex90
  have h41 : x93 = 32*s1 - 32*s2 := by linear_combination ex93 + (x92)*ex87 + (s1 - s2)*ex92
  have h42 : x94 = -32*s1 + 32*s2 - 16*s4 + 16*s5 := by linear_combination ex94 + h40 - h41
  have h43 : x99 = -128/3*s1 + 128/3*s2 - 64/3*s4 + 64/3*s5 := by linear_combination ex99 + (x94)*ex86 + (4/3)*h42
  have h44 : x100 = 24*s0 - 200/3*s1 + 128/3*s2 + 8*s3 - 88/3*s4 + 64/3*s5 := by linear_combination ex100 + h38 + h43
  have h45 : x101 = 24*s0 - 236/3*s1 + 128/3*s2 + 8*s3 - 97/3*s4 + 64/3*s5 + s7 := by linear_combination ex101 + h25 + h44
  have h46 : x107 = 64/3*s0 - 16*s1 + 20/3*s3 - 16/3*s4 - 2/3*s6 := by linear_combination ex107 + (x106)*h35 + (-32*s0 + 24*s1 - 10*s3 + 8*s4 + s6)*ex106
  have h47 : x108 = 8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + 2/3*s6 + s7 := by linear_combination ex108 + h45 - h46
  have h48 : x114 = 2/3*s0 - 47/3*s1 + 32/3*s2 + 1/3*s3 - 27/4*s4 + 16/3*s5 + 1/6*s6 + 1/4*s7 := by linear_combination ex114 + (x108)*ex85 + (1/4)*h47
  have h49 : x102 = 32*s1 - 32*s2 + 16*s4 - 16*s5 := by linear_combination ex102 - h42
  have h50 : x103 = 128/3*s1 - 128/3*s2 + 64/3*s4 - 64/3*s5 := by linear_combination ex103 + (x102)*ex86 + (4/3)*h49
  have h51 : x104 = 128/3*s1 - 176/3*s2 + 64/3*s4 - 79/3*s5 + s8 := by linear_combination ex104 + h29 + h50
  have h52 : x110 = -8/9*s0 + 188/9*s1 - 128/9*s2 - 4/9*s3 + 9*s4 - 64/9*s5 - 2/9*s6 - 1/3*s7 := by linear_combination ex110 + (x109)*h47 + (8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + 2/3*s6 + s7)*ex109
  have h53 : x111 = 8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 2/9*s6 + 1/3*s7 + s8 := by linear_combination ex111 + h51 - h52
  have h54 : x113 = 2/11*s0 + 49/11*s1 - 100/11*s2 + 1/11*s3 + 111/44*s4 - 173/44*s5 + 1/22*s6 + 3/44*s7 + 9/44*s8 := by linear_combination ex113 + (x112)*h53 + (8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 2/9*s6 + 1/3*s7 + s8)*ex112
  have h55 : x115 = -2/33*s0 - 49/33*s1 + 100/33*s2 - 1/33*s3 - 37/44*s4 + 173/132*s5 - 1/66*s6 - 1/44*s7 - 3/44*s8 := by linear_combination ex115 + (x113)*ex109 + (-1/3)*h54
  have h56 : x116 = 8/11*s0 - 156/11*s1 + 84/11*s2 + 4/11*s3 - 65/11*s4 + 177/44*s5 + 2/11*s6 + 3/11*s7 + 3/44*s8 := by linear_combination ex116 + h48 - h55
  have h57 : x118 = -16/33*s0 + 104/11*s1 - 56/11*s2 - 8/33*s3 + 130/33*s4 - 59/22*s5 - 4/33*s6 - 2/11*s7 - 1/22*s8 := by linear_combination ex118 + (x116)*ex106 + (-2/3)*h56
  have h58 : x119 = -112/11*s0 - 16/11*s1 + 56/11*s2 - 34/11*s3 - 14/11*s4 + 59/22*s5 + 5/11*s6 + 2/11*s7 + 1/22*s8 := by linear_combination ex119 + h36 - h57
  have h59 : x120 = -8/11*s0 + 156/11*s1 - 84/11*s2 - 4/11*s3 + 65/11*s4 - 177/44*s5 - 2/11*s6 - 3/11*s7 - 3/44*s8 := by linear_combination ex120 - h56
  have h60 : x121 = -120/11*s0 + 140/11*s1 - 28/11*s2 - 38/11*s3 + 51/11*s4 - 59/44*s5 + 3/11*s6 - 1/11*s7 - 1/44*s8 := by linear_combination ex121 + h58 + h59
  have h61 : x122 = 12/11*s0 + 8/11*s1 - 28/11*s2 + 6/11*s3 + 7/11*s4 - 59/44*s5 + 3/11*s6 - 1/11*s7 - 1/44*s8 := by linear_combination ex122 + h60 - h33
  have h62 : x123 = -12/11*s0 - 8/11*s1 + 28/11*s2 - 6/11*s3 - 7/11*s4 + 59/44*s5 - 3/11*s6 + 1/11*s7 + 1/44*s8 := by linear_combination ex123 - h61
  have h63 : x124 = -24/11*s0 - 16/11*s1 + 56/11*s2 - 12/11*s3 - 14/11*s4 + 59/22*s5 - 6/11*s6 + 2/11*s7 + 1/22*s8 := by linear_combination ex124 + (x123)*ex63 + (2)*h62
  have h64 : x125 = -112/11*s0 - 16/11*s1 + 56/11*s2 - 34/11*s3 - 14/11*s4 + 59/22*s5 + 5/11*s6 + 2/11*s7 + 1/22*s8 := by linear_combination ex125 + h21 + h63
  have h65 : x127 = -3584/363*s0 - 512/363*s1 + 1792/363*s2 - 1088/363*s3 - 448/363*s4 + 944/363*s5 + 160/363*s6 + 64/363*s7 + 16/363*s8 := by linear_combination ex127 + (x126)*h64 + (-112/11*s0 - 16/11*s1 + 56/11*s2 - 34/11*s3 - 14/11*s4 + 59/22*s5 + 5/11*s6 + 2/11*s7 + 1/22*s8)*ex126
  have h66 : x129 = -56/363*s0 - 8/363*s1 + 28/363*s2 - 17/363*s3 - 7/363*s4 + 59/1452*s5 + 5/726*s6 + 1/363*s7 + 1/1452*s8 := by linear_combination ex129 + (x128)*h65 + (-3584/363*s0 - 512/363*s1 + 1792/363*s2 - 1088/363*s3 - 448/363*s4 + 944/363*s5 + 160/363*s6 + 64/363*s7 + 16/363*s8)*ex128
  have h67 : x130 = -56/363*s0 - 8/363*s1 + 28/363*s2 + 346/363*s3 - 7/363*s4 + 59/1452*s5 + 5/726*s6 + 1/363*s7 + 1/1452*s8 := by linear_combination ex130 + h66
  have h68 : x138 = 24/11*s0 + 16/11*s1 - 56/11*s2 + 12/11*s3 + 14/11*s4 - 59/22*s5 + 6/11*s6 - 2/11*s7 - 1/22*s8 := by linear_combination ex138 - h63
  have h69 : x133 = -2/11*s0 - 49/11*s1 + 100/11*s2 - 1/11*s3 - 111/44*s4 + 173/44*s5 - 1/22*s6 - 3/44*s7 - 9/44*s8 := by linear_combination ex133 - h54
  have h70 : x134 = 6/11*s0 - 205/11*s1 + 184/11*s2 + 3/11*s3 - 371/44*s4 + 175/22*s5 + 3/22*s6 + 9/44*s7 - 3/22*s8 := by linear_combination ex134 + h56 + h69
  have h71 : x135 = 6/11*s0 + 147/11*s1 - 168/11*s2 + 3/11*s3 + 333/44*s4 - 177/22*s5 + 3/22*s6 + 9/44*s7 - 3/22*s8 := by linear_combination ex135 + h70 - h42
  have h72 : x136 = -6/11*s0 - 147/11*s1 + 168/11*s2 - 3/11*s3 - 333/44*s4 + 177/22*s5 - 3/22*s6 - 9/44*s7 + 3/22*s8 := by linear_combination ex136 - h71
  have h73 : x137 = -8/11*s0 - 196/11*s1 + 224/11*s2 - 4/11*s3 - 111/11*s4 + 118/11*s5 - 2/11*s6 - 3/11*s7 + 2/11*s8 := by linear_combination ex137 + (x136)*ex86 + (4/3)*h72
  have h74 : x139 = 16/11*s0 - 180/11*s1 + 168/11*s2 + 8/11*s3 - 97/11*s4 + 177/22*s5 + 4/11*s6 - 5/11*s7 + 3/22*s8 := by linear_combination ex139 + h73 + h68
  have h75 : x140 = 16/11*s0 - 312/11*s1 + 168/11*s2 + 8/11*s3 - 130/11*s4 + 177/22*s5 + 4/11*s6 + 6/11*s7 + 3/22*s8 := by linear_combination ex140 + h25 + h74
  have h76 : x142 = 1024/1441*s0 - 19968/1441*s1 + 10752/1441*s2 + 512/1441*s3 - 8320/1441*s4 + 5664/1441*s5 + 256/1441*s6 + 384/1441*s7 + 96/1441*s8 := by linear_combination ex142 + (x141)*h75 + (16/11*s0 - 312/11*s1 + 168/11*s2 + 8/11*s3 - 130/11*s4 + 177/22*s5 + 4/11*s6 + 6/11*s7 + 3/22*s8)*ex141
  have h77 : x143 = 16/1441*s0 - 312/1441*s1 + 168/1441*s2 + 8/1441*s3 - 130/1441*s4 + 177/2882*s5 + 4/1441*s6 + 6/1441*s7 + 3/2882*s8 := by linear_combination ex143 + (x142)*ex128 + (1/64)*h76
  have h78 : x144 = 16/1441*s0 - 312/1441*s1 + 168/1441*s2 + 8/1441*s3 + 1311/1441*s4 + 177/2882*s5 + 4/1441*s6 + 6/1441*s7 + 3/2882*s8 := by linear_combination ex144 + h77
  have h79 : x147 = 8/11*s0 + 196/11*s1 - 224/11*s2 + 4/11*s3 + 111/11*s4 - 118/11*s5 + 2/11*s6 + 3/11*s7 - 2/11*s8 := by linear_combination ex147 - h73
  have h80 : x148 = 8/11*s0 + 196/11*s1 - 400/11*s2 + 4/11*s3 + 111/11*s4 - 173/11*s5 + 2/11*s6 + 3/11*s7 + 9/11*s8 := by linear_combination ex148 + h29 + h79
  have h81 : x150 = 512/2871*s0 + 12544/2871*s1 - 25600/2871*s2 + 256/2871*s3 + 2368/957*s4 - 11072/2871*s5 + 128/2871*s6 + 64/957*s7 + 64/319*s8 := by linear_combination ex150 + (x149)*h80 + (8/11*s0 + 196/11*s1 - 400/11*s2 + 4/11*s3 + 111/11*s4 - 173/11*s5 + 2/11*s6 + 3/11*s7 + 9/11*s8)*ex149
  have h82 : x151 = 8/2871*s0 + 196/2871*s1 - 400/2871*s2 + 4/2871*s3 + 37/957*s4 - 173/2871*s5 + 2/2871*s6 + 1/957*s7 + 1/319*s8 := by linear_combination ex151 + (x150)*ex128 + (1/64)*h81
  have h83 : x152 = 8/2871*s0 + 196/2871*s1 - 400/2871*s2 + 4/2871*s3 + 37/957*s4 + 2698/2871*s5 + 2/2871*s6 + 1/957*s7 + 1/319*s8 := by linear_combination ex152 + h82
  have h84 : y2 = 32/1441*s0 - 624/1441*s1 + 336/1441*s2 + 16/1441*s3 + 2622/1441*s4 + 177/1441*s5 + 8/1441*s6 + 12/1441*s7 + 3/1441*s8 := by linear_combination ey2 + (y0)*h78 + (16/1441*s0 - 312/1441*s1 + 168/1441*s2 + 8/1441*s3 + 1311/1441*s4 + 177/2882*s5 + 4/1441*s6 + 6/1441*s7 + 3/2882*s8)*ey0
  have h85 : y3 = -6280/47553*s0 - 21640/47553*s1 + 14756/47553*s2 + 45854/47553*s3 + 85609/47553*s4 + 31093/190212*s5 + 1183/95106*s6 + 527/47553*s7 + 527/190212*s8 := by linear_combination ey3 + h67 + h84
  have h86 : y4 = 32/2871*s0 + 784/2871*s1 - 1600/2871*s2 + 16/2871*s3 + 148/957*s4 + 10792/2871*s5 + 8/2871*s6 + 4/957*s7 + 4/319*s8 := by linear_combination ey4 + (y1)*h83 + (8/2871*s0 + 196/2871*s1 - 400/2871*s2 + 4/2871*s3 + 37/957*s4 + 2698/2871*s5 + 2/2871*s6 + 1/957*s7 + 1/319*s8)*ey1
  have h87 : y5 = -500248/4137111*s0 - 752936/4137111*s1 - 1021828/4137111*s2 + 4012354/4137111*s3 + 898643/459679*s4 + 64910179/16548444*s5 + 125977/8274222*s6 + 21047/1379037*s7 + 84451/5516148*s8 := by linear_combination ey5 + h85 + h86
  have h88 : y6 = 2*s4 := by linear_combination ey6 + (s4)*ey0
  have h89 : y7 = s3 + 2*s4 := by linear_combination ey7 + h88
  have h90 : y8 = 4*s5 := by linear_combination ey8 + (s5)*ey1
  have h91 : y9 = s3 + 2*s4 + 4*s5 := by linear_combination ey9 + h89 + h90
  have h92 : y21 = s6 + s7 + s8 := by linear_combination ey21 + ey20
  have h93 : y12 = 8*s0 := by linear_combination ey12 + (s0)*ey11
  have h94 : y14 = 12*s1 := by linear_combination ey14 + (s1)*ey13
  have h95 : y22 = 8*s0 + 12*s1 := by linear_combination ey22 + h93 + h94
  have h96 : y17 = 16*s2 := by linear_combination ey17 + (s2)*ey16
  have h97 : y23 = 8*s0 + 12*s1 + 16*s2 := by linear_combination ey23 + h96 + h95
  have h98 : y24 = -8*s0 - 12*s1 - 16*s2 + s6 + s7 + s8 := by linear_combination ey24 + h92 - h97
  have h99 : y25 = -112/363*s0 - 16/363*s1 + 56/363*s2 + 692/363*s3 - 14/363*s4 + 59/726*s5 + 5/363*s6 + 2/363*s7 + 1/726*s8 := by linear_combination ey25 + (y0)*h67 + (-56/363*s0 - 8/363*s1 + 28/363*s2 + 346/363*s3 - 7/363*s4 + 59/1452*s5 + 5/726*s6 + 1/363*s7 + 1/1452*s8)*ey0
  have h100 : y26 = 48/1441*s0 - 936/1441*s1 + 504/1441*s2 + 24/1441*s3 + 3933/1441*s4 + 531/2882*s5 + 12/1441*s6 + 18/1441*s7 + 9/2882*s8 := by linear_combination ey26 + (y15)*h78 + (16/1441*s0 - 312/1441*s1 + 168/1441*s2 + 8/1441*s3 + 1311/1441*s4 + 177/2882*s5 + 4/1441*s6 + 6/1441*s7 + 3/2882*s8)*ey15
  have h101 : y27 = -13088/47553*s0 - 32984/47553*s1 + 23968/47553*s2 + 91444/47553*s3 + 127955/47553*s4 + 12626/47553*s5 + 1051/47553*s6 + 856/47553*s7 + 214/47553*s8 := by linear_combination ey27 + h99 + h100
  have h102 : y28 = 40/2871*s0 + 980/2871*s1 - 2000/2871*s2 + 20/2871*s3 + 185/957*s4 + 13490/2871*s5 + 10/2871*s6 + 5/957*s7 + 5/319*s8 := by linear_combination ey28 + (y18)*h83 + (8/2871*s0 + 196/2871*s1 - 400/2871*s2 + 4/2871*s3 + 37/957*s4 + 2698/2871*s5 + 2/2871*s6 + 1/957*s7 + 1/319*s8)*ey18
  have h103 : y29 = -1081016/4137111*s0 - 1457428/4137111*s1 - 796784/4137111*s2 + 7984448/4137111*s3 + 1325760/459679*s4 + 20537552/4137111*s5 + 105847/4137111*s6 + 32029/1379037*s7 + 27821/1379037*s8 := by linear_combination ey29 + h101 + h102
  have h104 : y30 = -32015872/4137111*s0 - 48187904/4137111*s1 - 65396992/4137111*s2 - 7984448/4137111*s3 - 1325760/459679*s4 - 20537552/4137111*s5 + 4031264/4137111*s6 + 1347008/1379037*s7 + 1351216/1379037*s8 := by linear_combination ey30 + h98 - h103
  have h105 : y10 = -500248/4137111*s0 - 752936/4137111*s1 - 1021828/4137111*s2 - 124757/4137111*s3 - 20715/459679*s4 - 1283597/16548444*s5 + 125977/8274222*s6 + 21047/1379037*s7 + 84451/5516148*s8 := by linear_combination ey10 + h87 - h91
  have h106 : y31 = -500248/4137111*s0 - 752936/4137111*s1 - 1021828/4137111*s2 - 124757/4137111*s3 - 20715/459679*s4 - 1283597/16548444*s5 + 125977/8274222*s6 + 21047/1379037*s7 + 84451/5516148*s8 := by linear_combination ey31 + (y30)*ey19 + (1/64)*h104
  have h107 : y10 = y31 := by linear_combination h105 - h106
  exact h107

/-- total impulse with implicit damping -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((((n 3) + ((n 4) * (2:ℝ))) + ((n 5) * (4:ℝ))) - (((s 3) + ((s 4) * (2:ℝ))) + ((s 5) * (4:ℝ)))) = ((1/64:ℝ) * ((((s 8) + ((s 6) + (s 7))) - (((s 2) * (16:ℝ)) + (((s 0) * (8:ℝ)) + ((s 1) * (12:ℝ))))) - ((((n 3) * (2:ℝ)) + ((n 4) * (3:ℝ))) + ((n 5) * (5:ℝ)))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 130) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 136) (g.valR s u 137) (g.valR s u 138) (g.valR s u 139) (g.valR s u 140) (g.valR s u 141) (g.valR s u 142) (g.valR s u 143) (g.valR s u 144) (g.valR s u 147) (g.valR s u 148) (g.valR s u 149) (g.valR s u 150) (g.valR s u 151) (g.valR s u 152) (2:ℝ) (4:ℝ) _ _ _ _ _ _ _ _ _ (8:ℝ) _ (12:ℝ) _ (3:ℝ) (16:ℝ) _ (5:ℝ) (1/64:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 60 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 1 61 (.bin .mul 0 60) rfl rfl) (Graph.row wf s u 2 62 (.bin .sub 6 61) rfl rfl) (Graph.row wf s u 3 63 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 4 64 (.bin .mul 3 63) rfl rfl) (Graph.row wf s u 5 65 (.bin .sub 62 64) rfl rfl) (Graph.row wf s u 6 66 (.lit 0x4028000000000000 (12) 1) rfl rfl) (Graph.row wf s u 7 67 (.bin .mul 1 66) rfl rfl) (Graph.row wf s u 8 68 (.bin .sub 7 67) rfl rfl) (Graph.row wf s u 9 69 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 10 70 (.bin .mul 4 69) rfl rfl) (Graph.row wf s u 11 71 (.bin .sub 68 70) rfl rfl) (Graph.row wf s u 12 72 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 13 73 (.bin .mul 2 72) rfl rfl) (Graph.row wf s u 14 74 (.bin .sub 8 73) rfl rfl) (Graph.row wf s u 15 75 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 16 76 (.bin .mul 5 75) rfl rfl) (Graph.row wf s u 17 77 (.bin .sub 74 76) rfl rfl) (Graph.row wf s u 18 78 (.bin .sub 0 1) rfl rfl) (Graph.row wf s u 19 79 (.una .neg 4) rfl rfl) (Graph.row wf s u 20 80 (.bin .add 3 79) rfl rfl) (Graph.row wf s u 21 81 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 22 82 (.bin .mul 80 81) rfl rfl) (Graph.row wf s u 23 83 (.bin .mul 66 78) rfl rfl) (Graph.row wf s u 24 84 (.bin .sub 82 83) rfl rfl) (Graph.row wf s u 25 85 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 26 86 (.lit 0x3ff5555555555555 (4) 3) rfl rfl) (Graph.row wf s u 27 87 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 28 88 (.una .neg 5) rfl rfl) (Graph.row wf s u 29 89 (.bin .add 4 88) rfl rfl) (Graph.row wf s u 30 90 (.lit 0xc030000000000000 (-16) 1) rfl rfl) (Graph.row wf s u 31 91 (.bin .mul 89 90) rfl rfl) (Graph.row wf s u 32 92 (.lit 0x4040000000000000 (32) 1) rfl rfl) (Graph.row wf s u 33 93 (.bin .mul 87 92) rfl rfl) (Graph.row wf s u 34 94 (.bin .sub 91 93) rfl rfl) (Graph.row wf s u 35 95 (.bin .mul 63 84) rfl rfl) (Graph.row wf s u 36 96 (.bin .add 65 95) rfl rfl) (Graph.row wf s u 37 97 (.una .neg 84) rfl rfl) (Graph.row wf s u 38 98 (.bin .mul 63 97) rfl rfl) (Graph.row wf s u 39 99 (.bin .mul 86 94) rfl rfl) (Graph.row wf s u 40 100 (.bin .add 98 99) rfl rfl) (Graph.row wf s u 41 101 (.bin .add 71 100) rfl rfl) (Graph.row wf s u 42 102 (.una .neg 94) rfl rfl) (Graph.row wf s u 43 103 (.bin .mul 86 102) rfl rfl) (Graph.row wf s u 44 104 (.bin .add 77 103) rfl rfl) (Graph.row wf s u 45 105 (.lit 0x3fd5555555555555 (1) 3) rfl rfl) (Graph.row wf s u 46 106 (.lit 0xbfe5555555555555 (-2) 3) rfl rfl) (Graph.row wf s u 47 107 (.bin .mul 96 106) rfl rfl) (Graph.row wf s u 48 108 (.bin .sub 101 107) rfl rfl) (Graph.row wf s u 49 109 (.lit 0xbfd5555555555555 (-1) 3) rfl rfl) (Graph.row wf s u 50 110 (.bin .mul 108 109) rfl rfl) (Graph.row wf s u 51 111 (.bin .sub 104 110) rfl rfl) (Graph.row wf s u 52 112 (.lit 0x3fca2e8ba2e8ba2f (9) 44) rfl rfl) (Graph.row wf s u 53 113 (.bin .mul 111 112) rfl rfl) (Graph.row wf s u 54 114 (.bin .mul 85 108) rfl rfl) (Graph.row wf s u 55 115 (.bin .mul 109 113) rfl rfl) (Graph.row wf s u 56 116 (.bin .sub 114 115) rfl rfl) (Graph.row wf s u 57 117 (.bin .mul 96 105) rfl rfl) (Graph.row wf s u 58 118 (.bin .mul 106 116) rfl rfl) (Graph.row wf s u 59 119 (.bin .sub 117 118) rfl rfl) (Graph.row wf s u 60 120 (.una .neg 116) rfl rfl) (Graph.row wf s u 61 121 (.bin .add 119 120) rfl rfl) (Graph.row wf s u 62 122 (.bin .sub 121 84) rfl rfl) (Graph.row wf s u 63 123 (.una .neg 122) rfl rfl) (Graph.row wf s u 64 124 (.bin .mul 63 123) rfl rfl) (Graph.row wf s u 65 125 (.bin .add 65 124) rfl rfl) (Graph.row wf s u 66 126 (.lit 0x3fef07c1f07c1f08 (32) 33) rfl rfl) (Graph.row wf s u 67 127 (.bin .mul 125 126) rfl rfl) (Graph.row wf s u 68 128 (.lit 0x3f90000000000000 (1) 64) rfl rfl) (Graph.row wf s u 69 129 (.bin .mul 127 128) rfl rfl) (Graph.row wf s u 70 130 (.bin .add 3 129) rfl rfl) (Graph.row wf s u 73 133 (.una .neg 113) rfl rfl) (Graph.row wf s u 74 134 (.bin .add 116 133) rfl rfl) (Graph.row wf s u 75 135 (.bin .sub 134 94) rfl rfl) (Graph.row wf s u 76 136 (.una .neg 135) rfl rfl) (Graph.row wf s u 77 137 (.bin .mul 86 136) rfl rfl) (Graph.row wf s u 78 138 (.una .neg 124) rfl rfl) (Graph.row wf s u 79 139 (.bin .add 137 138) rfl rfl) (Graph.row wf s u 80 140 (.bin .add 71 139) rfl rfl) (Graph.row wf s u 81 141 (.lit 0x3fdf44659e4a4271 (64) 131) rfl rfl) (Graph.row wf s u 82 142 (.bin .mul 140 141) rfl rfl) (Graph.row wf s u 83 143 (.bin .mul 128 142) rfl rfl) (Graph.row wf s u 84 144 (.bin .add 4 143) rfl rfl) (Graph.row wf s u 87 147 (.una .neg 137) rfl rfl) (Graph.row wf s u 88 148 (.bin .add 77 147) rfl rfl) (Graph.row wf s u 89 149 (.lit 0x3fcf6310aca0dbb5 (64) 261) rfl rfl) (Graph.row wf s u 90 150 (.bin .mul 148 149) rfl rfl) (Graph.row wf s u 91 151 (.bin .mul 128 150) rfl rfl) (Graph.row wf s u 92 152 (.bin .add 5 151) rfl rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s0 s1 s2 s3 s4 s5 s6 s7 s8 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 x132 x133 x134 x135 x136 x137 x138 x139 x140 x141 x142 x143 x144 x145 x146 x147 x148 x149 x150 x151 x152 x153 x154 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 : ℝ)
    (ex60 : x60 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = (s0 * x60))
    (ex62 : x62 = (s6 - x61))
    (ex63 : x63 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex64 : x64 = (s3 * x63))
    (ex65 : x65 = (x62 - x64))
    (ex66 : x66 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex67 : x67 = (s1 * x66))
    (ex68 : x68 = (s7 - x67))
    (ex69 : x69 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (s4 * x69))
    (ex71 : x71 = (x68 - x70))
    (ex72 : x72 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex73 : x73 = (s2 * x72))
    (ex74 : x74 = (s8 - x73))
    (ex75 : x75 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex76 : x76 = (s5 * x75))
    (ex77 : x77 = (x74 - x76))
    (ex78 : x78 = (s0 - s1))
    (ex79 : x79 = (-s4))
    (ex80 : x80 = (s3 + x79))
    (ex81 : x81 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex82 : x82 = (x80 * x81))
    (ex83 : x83 = (x66 * x78))
    (ex84 : x84 = (x82 - x83))
    (ex85 : x85 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex86 : x86 = ((4:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex87 : x87 = (s1 - s2))
    (ex88 : x88 = (-s5))
    (ex89 : x89 = (s4 + x88))
    (ex90 : x90 = ((-16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex91 : x91 = (x89 * x90))
    (ex92 : x92 = ((32:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex93 : x93 = (x87 * x92))
    (ex94 : x94 = (x91 - x93))
    (ex95 : x95 = (x63 * x84))
    (ex96 : x96 = (x65 + x95))
    (ex97 : x97 = (-x84))
    (ex98 : x98 = (x63 * x97))
    (ex99 : x99 = (x86 * x94))
    (ex100 : x100 = (x98 + x99))
    (ex101 : x101 = (x71 + x100))
    (ex102 : x102 = (-x94))
    (ex103 : x103 = (x86 * x102))
    (ex104 : x104 = (x77 + x103))
    (ex105 : x105 = ((1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex106 : x106 = ((-2:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex107 : x107 = (x96 * x106))
    (ex108 : x108 = (x101 - x107))
    (ex109 : x109 = ((-1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex110 : x110 = (x108 * x109))
    (ex111 : x111 = (x104 - x110))
    (ex112 : x112 = ((9:ℤ):ℝ)/((44:ℕ):ℝ))
    (ex113 : x113 = (x111 * x112))
    (ex114 : x114 = (x85 * x108))
    (ex115 : x115 = (x109 * x113))
    (ex116 : x116 = (x114 - x115))
    (ex117 : x117 = (x96 * x105))
    (ex118 : x118 = (x106 * x116))
    (ex119 : x119 = (x117 - x118))
    (ex120 : x120 = (-x116))
    (ex121 : x121 = (x119 + x120))
    (ex122 : x122 = (x121 - x84))
    (ex123 : x123 = (-x122))
    (ex124 : x124 = (x63 * x123))
    (ex125 : x125 = (x65 + x124))
    (ex126 : x126 = ((32:ℤ):ℝ)/((33:ℕ):ℝ))
    (ex127 : x127 = (x125 * x126))
    (ex128 : x128 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    (ex129 : x129 = (x127 * x128))
    (ex130 : x130 = (s3 + x129))
    (ex131 : x131 = (x128 * x130))
    (ex132 : x132 = (s0 + x131))
    (ex133 : x133 = (-x113))
    (ex134 : x134 = (x116 + x133))
    (ex135 : x135 = (x134 - x94))
    (ex136 : x136 = (-x135))
    (ex137 : x137 = (x86 * x136))
    (ex138 : x138 = (-x124))
    (ex139 : x139 = (x137 + x138))
    (ex140 : x140 = (x71 + x139))
    (ex141 : x141 = ((64:ℤ):ℝ)/((131:ℕ):ℝ))
    (ex142 : x142 = (x140 * x141))
    (ex143 : x143 = (x128 * x142))
    (ex144 : x144 = (s4 + x143))
    (ex145 : x145 = (x128 * x144))
    (ex146 : x146 = (s1 + x145))
    (ex147 : x147 = (-x137))
    (ex148 : x148 = (x77 + x147))
    (ex149 : x149 = ((64:ℤ):ℝ)/((261:ℕ):ℝ))
    (ex150 : x150 = (x148 * x149))
    (ex151 : x151 = (x128 * x150))
    (ex152 : x152 = (s5 + x151))
    (ex153 : x153 = (x128 * x152))
    (ex154 : x154 = (s2 + x153))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (x146 * y0))
    (ey3 : y3 = (x132 + y2))
    (ey4 : y4 = (x154 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (s1 * y0))
    (ey7 : y7 = (s0 + y6))
    (ey8 : y8 = (s2 * y1))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (y5 - y9))
    (ey11 : y11 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    (ey12 : y12 = (x144 * y0))
    (ey13 : y13 = (x130 + y12))
    (ey14 : y14 = (x152 * y1))
    (ey15 : y15 = (y13 + y14))
    (ey16 : y16 = (y11 * y15))
    : y10 = y16 := by
  have h18 : x61 = 8*s0 := by linear_combination ex61 + (s0)*ex60
  have h19 : x62 = -8*s0 + s6 := by linear_combination ex62 - h18
  have h20 : x64 = 2*s3 := by linear_combination ex64 + (s3)*ex63
  have h21 : x65 = -8*s0 - 2*s3 + s6 := by linear_combination ex65 + h19 - h20
  have h22 : x80 = s3 - s4 := by linear_combination ex80 + ex79
  have h23 : x82 = -4*s3 + 4*s4 := by linear_combination ex82 + (x81)*h22 + (s3 - s4)*ex81
  have h24 : x83 = 12*s0 - 12*s1 := by linear_combination ex83 + (x78)*ex66 + (12)*ex78
  have h25 : x84 = -12*s0 + 12*s1 - 4*s3 + 4*s4 := by linear_combination ex84 + h23 - h24
  have h26 : x95 = -24*s0 + 24*s1 - 8*s3 + 8*s4 := by linear_combination ex95 + (x84)*ex63 + (2)*h25
  have h27 : x96 = -32*s0 + 24*s1 - 10*s3 + 8*s4 + s6 := by linear_combination ex96 + h21 + h26
  have h28 : x117 = -32/3*s0 + 8*s1 - 10/3*s3 + 8/3*s4 + 1/3*s6 := by linear_combination ex117 + (x105)*h27 + (-32*s0 + 24*s1 - 10*s3 + 8*s4 + s6)*ex105
  have h29 : x67 = 12*s1 := by linear_combination ex67 + (s1)*ex66
  have h30 : x68 = -12*s1 + s7 := by linear_combination ex68 - h29
  have h31 : x70 = 3*s4 := by linear_combination ex70 + (s4)*ex69
  have h32 : x71 = -12*s1 - 3*s4 + s7 := by linear_combination ex71 + h30 - h31
  have h33 : x97 = 12*s0 - 12*s1 + 4*s3 - 4*s4 := by linear_combination ex97 - h25
  have h34 : x98 = 24*s0 - 24*s1 + 8*s3 - 8*s4 := by linear_combination ex98 + (x97)*ex63 + (2)*h33
  have h35 : x89 = s4 - s5 := by linear_combination ex89 + ex88
  have h36 : x91 = -16*s4 + 16*s5 := by linear_combination ex91 + (x90)*h35 + (s4 - s5)*ex90
  have h37 : x93 = 32*s1 - 32*s2 := by linear_combination ex93 + (x92)*ex87 + (s1 - s2)*ex92
  have h38 : x94 = -32*s1 + 32*s2 - 16*s4 + 16*s5 := by linear_combination ex94 + h36 - h37
  have h39 : x99 = -128/3*s1 + 128/3*s2 - 64/3*s4 + 64/3*s5 := by linear_combination ex99 + (x94)*ex86 + (4/3)*h38
  have h40 : x100 = 24*s0 - 200/3*s1 + 128/3*s2 + 8*s3 - 88/3*s4 + 64/3*s5 := by linear_combination ex100 + h34 + h39
  have h41 : x101 = 24*s0 - 236/3*s1 + 128/3*s2 + 8*s3 - 97/3*s4 + 64/3*s5 + s7 := by linear_combination ex101 + h32 + h40
  have h42 : x107 = 64/3*s0 - 16*s1 + 20/3*s3 - 16/3*s4 - 2/3*s6 := by linear_combination ex107 + (x106)*h27 + (-32*s0 + 24*s1 - 10*s3 + 8*s4 + s6)*ex106
  have h43 : x108 = 8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + 2/3*s6 + s7 := by linear_combination ex108 + h41 - h42
  have h44 : x114 = 2/3*s0 - 47/3*s1 + 32/3*s2 + 1/3*s3 - 27/4*s4 + 16/3*s5 + 1/6*s6 + 1/4*s7 := by linear_combination ex114 + (x108)*ex85 + (1/4)*h43
  have h45 : x73 = 16*s2 := by linear_combination ex73 + (s2)*ex72
  have h46 : x74 = -16*s2 + s8 := by linear_combination ex74 - h45
  have h47 : x76 = 5*s5 := by linear_combination ex76 + (s5)*ex75
  have h48 : x77 = -16*s2 - 5*s5 + s8 := by linear_combination ex77 + h46 - h47
  have h49 : x102 = 32*s1 - 32*s2 + 16*s4 - 16*s5 := by linear_combination ex102 - h38
  have h50 : x103 = 128/3*s1 - 128/3*s2 + 64/3*s4 - 64/3*s5 := by linear_combination ex103 + (x102)*ex86 + (4/3)*h49
  have h51 : x104 = 128/3*s1 - 176/3*s2 + 64/3*s4 - 79/3*s5 + s8 := by linear_combination ex104 + h48 + h50
  have h52 : x110 = -8/9*s0 + 188/9*s1 - 128/9*s2 - 4/9*s3 + 9*s4 - 64/9*s5 - 2/9*s6 - 1/3*s7 := by linear_combination ex110 + (x109)*h43 + (8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + 2/3*s6 + s7)*ex109
  have h53 : x111 = 8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 2/9*s6 + 1/3*s7 + s8 := by linear_combination ex111 + h51 - h52
  have h54 : x113 = 2/11*s0 + 49/11*s1 - 100/11*s2 + 1/11*s3 + 111/44*s4 - 173/44*s5 + 1/22*s6 + 3/44*s7 + 9/44*s8 := by linear_combination ex113 + (x112)*h53 + (8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 2/9*s6 + 1/3*s7 + s8)*ex112
  have h55 : x115 = -2/33*s0 - 49/33*s1 + 100/33*s2 - 1/33*s3 - 37/44*s4 + 173/132*s5 - 1/66*s6 - 1/44*s7 - 3/44*s8 := by linear_combination ex115 + (x113)*ex109 + (-1/3)*h54
  have h56 : x116 = 8/11*s0 - 156/11*s1 + 84/11*s2 + 4/11*s3 - 65/11*s4 + 177/44*s5 + 2/11*s6 + 3/11*s7 + 3/44*s8 := by linear_combination ex116 + h44 - h55
  have h57 : x118 = -16/33*s0 + 104/11*s1 - 56/11*s2 - 8/33*s3 + 130/33*s4 - 59/22*s5 - 4/33*s6 - 2/11*s7 - 1/22*s8 := by linear_combination ex118 + (x116)*ex106 + (-2/3)*h56
  have h58 : x119 = -112/11*s0 - 16/11*s1 + 56/11*s2 - 34/11*s3 - 14/11*s4 + 59/22*s5 + 5/11*s6 + 2/11*s7 + 1/22*s8 := by linear_combination ex119 + h28 - h57
  have h59 : x120 = -8/11*s0 + 156/11*s1 - 84/11*s2 - 4/11*s3 + 65/11*s4 - 177/44*s5 - 2/11*s6 - 3/11*s7 - 3/44*s8 := by linear_combination ex120 - h56
  have h60 : x121 = -120/11*s0 + 140/11*s1 - 28/11*s2 - 38/11*s3 + 51/11*s4 - 59/44*s5 + 3/11*s6 - 1/11*s7 - 1/44*s8 := by linear_combination ex121 + h58 + h59
  have h61 : x122 = 12/11*s0 + 8/11*s1 - 28/11*s2 + 6/11*s3 + 7/11*s4 - 59/44*s5 + 3/11*s6 - 1/11*s7 - 1/44*s8 := by linear_combination ex122 + h60 - h25
  have h62 : x123 = -12/11*s0 - 8/11*s1 + 28/11*s2 - 6/11*s3 - 7/11*s4 + 59/44*s5 - 3/11*s6 + 1/11*s7 + 1/44*s8 := by linear_combination ex123 - h61
  have h63 : x124 = -24/11*s0 - 16/11*s1 + 56/11*s2 - 12/11*s3 - 14/11*s4 + 59/22*s5 - 6/11*s6 + 2/11*s7 + 1/22*s8 := by linear_combination ex124 + (x123)*ex63 + (2)*h62
  have h64 : x125 = -112/11*s0 - 16/11*s1 + 56/11*s2 - 34/11*s3 - 14/11*s4 + 59/22*s5 + 5/11*s6 + 2/11*s7 + 1/22*s8 := by linear_combination ex125 + h21 + h63
  have h65 : x127 = -3584/363*s0 - 512/363*s1 + 1792/363*s2 - 1088/363*s3 - 448/363*s4 + 944/363*s5 + 160/363*s6 + 64/363*s7 + 16/363*s8 := by linear_combination ex127 + (x126)*h64 + (-112/11*s0 - 16/11*s1 + 56/11*s2 - 34/11*s3 - 14/11*s4 + 59/22*s5 + 5/11*s6 + 2/11*s7 + 1/22*s8)*ex126
  have h66 : x129 = -56/363*s0 - 8/363*s1 + 28/363*s2 - 17/363*s3 - 7/363*s4 + 59/1452*s5 + 5/726*s6 + 1/363*s7 + 1/1452*s8 := by linear_combination ex129 + (x128)*h65 + (-3584/363*s0 - 512/363*s1 + 1792/363*s2 - 1088/363*s3 - 448/363*s4 + 944/363*s5 + 160/363*s6 + 64/363*s7 + 16/363*s8)*ex128
  have h67 : x130 = -56/363*s0 - 8/363*s1 + 28/363*s2 + 346/363*s3 - 7/363*s4 + 59/1452*s5 + 5/726*s6 + 1/363*s7 + 1/1452*s8 := by linear_combination ex130 + h66
  have h68 : x131 = -7/2904*s0 - 1/2904*s1 + 7/5808*s2 + 173/11616*s3 - 7/23232*s4 + 59/92928*s5 + 5/46464*s6 + 1/23232*s7 + 1/92928*s8 := by linear_combination ex131 + (x130)*ex128 + (1/64)*h67
  have h69 : x132 = 2897/2904*s0 - 1/2904*s1 + 7/5808*s2 + 173/11616*s3 - 7/23232*s4 + 59/92928*s5 + 5/46464*s6 + 1/23232*s7 + 1/92928*s8 := by linear_combination ex132 + h68
  have h70 : x133 = -2/11*s0 - 49/11*s1 + 100/11*s2 - 1/11*s3 - 111/44*s4 + 173/44*s5 - 1/22*s6 - 3/44*s7 - 9/44*s8 := by linear_combination ex133 - h54
  have h71 : x134 = 6/11*s0 - 205/11*s1 + 184/11*s2 + 3/11*s3 - 371/44*s4 + 175/22*s5 + 3/22*s6 + 9/44*s7 - 3/22*s8 := by linear_combination ex134 + h56 + h70
  have h72 : x135 = 6/11*s0 + 147/11*s1 - 168/11*s2 + 3/11*s3 + 333/44*s4 - 177/22*s5 + 3/22*s6 + 9/44*s7 - 3/22*s8 := by linear_combination ex135 + h71 - h38
  have h73 : x136 = -6/11*s0 - 147/11*s1 + 168/11*s2 - 3/11*s3 - 333/44*s4 + 177/22*s5 - 3/22*s6 - 9/44*s7 + 3/22*s8 := by linear_combination ex136 - h72
  have h74 : x137 = -8/11*s0 - 196/11*s1 + 224/11*s2 - 4/11*s3 - 111/11*s4 + 118/11*s5 - 2/11*s6 - 3/11*s7 + 2/11*s8 := by linear_combination ex137 + (x136)*ex86 + (4/3)*h73
  have h75 : x138 = 24/11*s0 + 16/11*s1 - 56/11*s2 + 12/11*s3 + 14/11*s4 - 59/22*s5 + 6/11*s6 - 2/11*s7 - 1/22*s8 := by linear_combination ex138 - h63
  have h76 : x139 = 16/11*s0 - 180/11*s1 + 168/11*s2 + 8/11*s3 - 97/11*s4 + 177/22*s5 + 4/11*s6 - 5/11*s7 + 3/22*s8 := by linear_combination ex139 + h74 + h75
  have h77 : x140 = 16/11*s0 - 312/11*s1 + 168/11*s2 + 8/11*s3 - 130/11*s4 + 177/22*s5 + 4/11*s6 + 6/11*s7 + 3/22*s8 := by linear_combination ex140 + h32 + h76
  have h78 : x142 = 1024/1441*s0 - 19968/1441*s1 + 10752/1441*s2 + 512/1441*s3 - 8320/1441*s4 + 5664/1441*s5 + 256/1441*s6 + 384/1441*s7 + 96/1441*s8 := by linear_combination ex142 + (x141)*h77 + (16/11*s0 - 312/11*s1 + 168/11*s2 + 8/11*s3 - 130/11*s4 + 177/22*s5 + 4/11*s6 + 6/11*s7 + 3/22*s8)*ex141
  have h79 : x143 = 16/1441*s0 - 312/1441*s1 + 168/1441*s2 + 8/1441*s3 - 130/1441*s4 + 177/2882*s5 + 4/1441*s6 + 6/1441*s7 + 3/2882*s8 := by linear_combination ex143 + (x142)*ex128 + (1/64)*h78
  have h80 : x144 = 16/1441*s0 - 312/1441*s1 + 168/1441*s2 + 8/1441*s3 + 1311/1441*s4 + 177/2882*s5 + 4/1441*s6 + 6/1441*s7 + 3/2882*s8 := by linear_combination ex144 + h79
  have h81 : x145 = 1/5764*s0 - 39/11528*s1 + 21/11528*s2 + 1/11528*s3 + 1311/92224*s4 + 177/184448*s5 + 1/23056*s6 + 3/46112*s7 + 3/184448*s8 := by linear_combination ex145 + (x144)*ex128 + (1/64)*h80
  have h82 : x146 = 1/5764*s0 + 11489/11528*s1 + 21/11528*s2 + 1/11528*s3 + 1311/92224*s4 + 177/184448*s5 + 1/23056*s6 + 3/46112*s7 + 3/184448*s8 := by linear_combination ex146 + h81
  have h83 : x147 = 8/11*s0 + 196/11*s1 - 224/11*s2 + 4/11*s3 + 111/11*s4 - 118/11*s5 + 2/11*s6 + 3/11*s7 - 2/11*s8 := by linear_combination ex147 - h74
  have h84 : x148 = 8/11*s0 + 196/11*s1 - 400/11*s2 + 4/11*s3 + 111/11*s4 - 173/11*s5 + 2/11*s6 + 3/11*s7 + 9/11*s8 := by linear_combination ex148 + h48 + h83
  have h85 : x150 = 512/2871*s0 + 12544/2871*s1 - 25600/2871*s2 + 256/2871*s3 + 2368/957*s4 - 11072/2871*s5 + 128/2871*s6 + 64/957*s7 + 64/319*s8 := by linear_combination ex150 + (x149)*h84 + (8/11*s0 + 196/11*s1 - 400/11*s2 + 4/11*s3 + 111/11*s4 - 173/11*s5 + 2/11*s6 + 3/11*s7 + 9/11*s8)*ex149
  have h86 : x151 = 8/2871*s0 + 196/2871*s1 - 400/2871*s2 + 4/2871*s3 + 37/957*s4 - 173/2871*s5 + 2/2871*s6 + 1/957*s7 + 1/319*s8 := by linear_combination ex151 + (x150)*ex128 + (1/64)*h85
  have h87 : x152 = 8/2871*s0 + 196/2871*s1 - 400/2871*s2 + 4/2871*s3 + 37/957*s4 + 2698/2871*s5 + 2/2871*s6 + 1/957*s7 + 1/319*s8 := by linear_combination ex152 + h86
  have h88 : x153 = 1/22968*s0 + 49/45936*s1 - 25/11484*s2 + 1/45936*s3 + 37/61248*s4 + 1349/91872*s5 + 1/91872*s6 + 1/61248*s7 + 1/20416*s8 := by linear_combination ex153 + (x152)*ex128 + (1/64)*h87
  have h89 : x154 = 1/22968*s0 + 49/45936*s1 + 11459/11484*s2 + 1/45936*s3 + 37/61248*s4 + 1349/91872*s5 + 1/91872*s6 + 1/61248*s7 + 1/20416*s8 := by linear_combination ex154 + h88
  have h90 : y2 = 1/2882*s0 + 11489/5764*s1 + 21/5764*s2 + 1/5764*s3 + 1311/46112*s4 + 177/92224*s5 + 1/11528*s6 + 3/23056*s7 + 3/92224*s8 := by linear_combination ey2 + (y0)*h82 + (1/5764*s0 + 11489/11528*s1 + 21/11528*s2 + 1/11528*s3 + 1311/92224*s4 + 177/184448*s5 + 1/23056*s6 + 3/46112*s7 + 3/184448*s8)*ey0
  have h91 : y3 = 379639/380424*s0 + 758143/380424*s1 + 3689/760848*s2 + 22927/1521696*s3 + 85609/3043392*s4 + 31093/12173568*s5 + 1183/6086784*s6 + 527/3043392*s7 + 527/12173568*s8 := by linear_combination ey3 + h69 + h90
  have h92 : y4 = 1/5742*s0 + 49/11484*s1 + 11459/2871*s2 + 1/11484*s3 + 37/15312*s4 + 1349/22968*s5 + 1/22968*s6 + 1/15312*s7 + 1/5104*s8 := by linear_combination ey4 + (y1)*h89 + (1/22968*s0 + 49/45936*s1 + 11459/11484*s2 + 1/45936*s3 + 37/61248*s4 + 1349/91872*s5 + 1/91872*s6 + 1/61248*s7 + 1/20416*s8)*ey1
  have h93 : y5 = 33034357/33096888*s0 + 66099659/33096888*s1 + 264519647/66193776*s2 + 2006177/132387552*s3 + 898643/29419456*s4 + 64910179/1059100416*s5 + 125977/529550208*s6 + 21047/88258368*s7 + 84451/353033472*s8 := by linear_combination ey5 + h91 + h92
  have h94 : y6 = 2*s1 := by linear_combination ey6 + (s1)*ey0
  have h95 : y7 = s0 + 2*s1 := by linear_combination ey7 + h94
  have h96 : y8 = 4*s2 := by linear_combination ey8 + (s2)*ey1
  have h97 : y9 = s0 + 2*s1 + 4*s2 := by linear_combination ey9 + h95 + h96
  have h98 : y12 = 32/1441*s0 - 624/1441*s1 + 336/1441*s2 + 16/1441*s3 + 2622/1441*s4 + 177/1441*s5 + 8/1441*s6 + 12/1441*s7 + 3/1441*s8 := by linear_combination ey12 + (y0)*h80 + (16/1441*s0 - 312/1441*s1 + 168/1441*s2 + 8/1441*s3 + 1311/1441*s4 + 177/2882*s5 + 4/1441*s6 + 6/1441*s7 + 3/2882*s8)*ey0
  have h99 : y13 = -6280/47553*s0 - 21640/47553*s1 + 14756/47553*s2 + 45854/47553*s3 + 85609/47553*s4 + 31093/190212*s5 + 1183/95106*s6 + 527/47553*s7 + 527/190212*s8 := by linear_combination ey13 + h67 + h98
  have h100 : y14 = 32/2871*s0 + 784/2871*s1 - 1600/2871*s2 + 16/2871*s3 + 148/957*s4 + 10792/2871*s5 + 8/2871*s6 + 4/957*s7 + 4/319*s8 := by linear_combination ey14 + (y1)*h87 + (8/2871*s0 + 196/2871*s1 - 400/2871*s2 + 4/2871*s3 + 37/957*s4 + 2698/2871*s5 + 2/2871*s6 + 1/957*s7 + 1/319*s8)*ey1
  have h101 : y15 = -500248/4137111*s0 - 752936/4137111*s1 - 1021828/4137111*s2 + 4012354/4137111*s3 + 898643/459679*s4 + 64910179/16548444*s5 + 125977/8274222*s6 + 21047/1379037*s7 + 84451/5516148*s8 := by linear_combination ey15 + h99 + h100
  have h102 : y10 = -62531/33096888*s0 - 94117/33096888*s1 - 255457/66193776*s2 + 2006177/132387552*s3 + 898643/29419456*s4 + 64910179/1059100416*s5 + 125977/529550208*s6 + 21047/88258368*s7 + 84451/353033472*s8 := by linear_combination ey10 + h93 - h97
  have h103 : y16 = -62531/33096888*s0 - 94117/33096888*s1 - 255457/66193776*s2 + 2006177/132387552*s3 + 898643/29419456*s4 + 64910179/1059100416*s5 + 125977/529550208*s6 + 21047/88258368*s7 + 84451/353033472*s8 := by linear_combination ey16 + (y15)*ey11 + (1/64)*h101
  have h104 : y10 = y16 := by linear_combination h102 - h103
  exact h104

/-- center of mass displacement -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((((n 0) + ((n 1) * (2:ℝ))) + ((n 2) * (4:ℝ))) - (((s 0) + ((s 1) * (2:ℝ))) + ((s 2) * (4:ℝ)))) = ((1/64:ℝ) * (((n 3) + ((n 4) * (2:ℝ))) + ((n 5) * (4:ℝ))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 117) (g.valR s u 118) (g.valR s u 119) (g.valR s u 120) (g.valR s u 121) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 130) (g.valR s u 131) (g.valR s u 132) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 136) (g.valR s u 137) (g.valR s u 138) (g.valR s u 139) (g.valR s u 140) (g.valR s u 141) (g.valR s u 142) (g.valR s u 143) (g.valR s u 144) (g.valR s u 145) (g.valR s u 146) (g.valR s u 147) (g.valR s u 148) (g.valR s u 149) (g.valR s u 150) (g.valR s u 151) (g.valR s u 152) (g.valR s u 153) (g.valR s u 154) (2:ℝ) (4:ℝ) _ _ _ _ _ _ _ _ _ (1/64:ℝ) _ _ _ _ _ (Graph.row wf s u 0 60 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 1 61 (.bin .mul 0 60) rfl rfl) (Graph.row wf s u 2 62 (.bin .sub 6 61) rfl rfl) (Graph.row wf s u 3 63 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 4 64 (.bin .mul 3 63) rfl rfl) (Graph.row wf s u 5 65 (.bin .sub 62 64) rfl rfl) (Graph.row wf s u 6 66 (.lit 0x4028000000000000 (12) 1) rfl rfl) (Graph.row wf s u 7 67 (.bin .mul 1 66) rfl rfl) (Graph.row wf s u 8 68 (.bin .sub 7 67) rfl rfl) (Graph.row wf s u 9 69 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 10 70 (.bin .mul 4 69) rfl rfl) (Graph.row wf s u 11 71 (.bin .sub 68 70) rfl rfl) (Graph.row wf s u 12 72 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 13 73 (.bin .mul 2 72) rfl rfl) (Graph.row wf s u 14 74 (.bin .sub 8 73) rfl rfl) (Graph.row wf s u 15 75 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 16 76 (.bin .mul 5 75) rfl rfl) (Graph.row wf s u 17 77 (.bin .sub 74 76) rfl rfl) (Graph.row wf s u 18 78 (.bin .sub 0 1) rfl rfl) (Graph.row wf s u 19 79 (.una .neg 4) rfl rfl) (Graph.row wf s u 20 80 (.bin .add 3 79) rfl rfl) (Graph.row wf s u 21 81 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 22 82 (.bin .mul 80 81) rfl rfl) (Graph.row wf s u 23 83 (.bin .mul 66 78) rfl rfl) (Graph.row wf s u 24 84 (.bin .sub 82 83) rfl rfl) (Graph.row wf s u 25 85 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 26 86 (.lit 0x3ff5555555555555 (4) 3) rfl rfl) (Graph.row wf s u 27 87 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 28 88 (.una .neg 5) rfl rfl) (Graph.row wf s u 29 89 (.bin .add 4 88) rfl rfl) (Graph.row wf s u 30 90 (.lit 0xc030000000000000 (-16) 1) rfl rfl) (Graph.row wf s u 31 91 (.bin .mul 89 90) rfl rfl) (Graph.row wf s u 32 92 (.lit 0x4040000000000000 (32) 1) rfl rfl) (Graph.row wf s u 33 93 (.bin .mul 87 92) rfl rfl) (Graph.row wf s u 34 94 (.bin .sub 91 93) rfl rfl) (Graph.row wf s u 35 95 (.bin .mul 63 84) rfl rfl) (Graph.row wf s u 36 96 (.bin .add 65 95) rfl rfl) (Graph.row wf s u 37 97 (.una .neg 84) rfl rfl) (Graph.row wf s u 38 98 (.bin .mul 63 97) rfl rfl) (Graph.row wf s u 39 99 (.bin .mul 86 94) rfl rfl) (Graph.row wf s u 40 100 (.bin .add 98 99) rfl rfl) (Graph.row wf s u 41 101 (.bin .add 71 100) rfl rfl) (Graph.row wf s u 42 102 (.una .neg 94) rfl rfl) (Graph.row wf s u 43 103 (.bin .mul 86 102) rfl rfl) (Graph.row wf s u 44 104 (.bin .add 77 103) rfl rfl) (Graph.row wf s u 45 105 (.lit 0x3fd5555555555555 (1) 3) rfl rfl) (Graph.row wf s u 46 106 (.lit 0xbfe5555555555555 (-2) 3) rfl rfl) (Graph.row wf s u 47 107 (.bin .mul 96 106) rfl rfl) (Graph.row wf s u 48 108 (.bin .sub 101 107) rfl rfl) (Graph.row wf s u 49 109 (.lit 0xbfd5555555555555 (-1) 3) rfl rfl) (Graph.row wf s u 50 110 (.bin .mul 108 109) rfl rfl) (Graph.row wf s u 51 111 (.bin .sub 104 110) rfl rfl) (Graph.row wf s u 52 112 (.lit 0x3fca2e8ba2e8ba2f (9) 44) rfl rfl) (Graph.row wf s u 53 113 (.bin .mul 111 112) rfl rfl) (Graph.row wf s u 54 114 (.bin .mul 85 108) rfl rfl) (Graph.row wf s u 55 115 (.bin .mul 109 113) rfl rfl) (Graph.row wf s u 56 116 (.bin .sub 114 115) rfl rfl) (Graph.row wf s u 57 117 (.bin .mul 96 105) rfl rfl) (Graph.row wf s u 58 118 (.bin .mul 106 116) rfl rfl) (Graph.row wf s u 59 119 (.bin .sub 117 118) rfl rfl) (Graph.row wf s u 60 120 (.una .neg 116) rfl rfl) (Graph.row wf s u 61 121 (.bin .add 119 120) rfl rfl) (Graph.row wf s u 62 122 (.bin .sub 121 84) rfl rfl) (Graph.row wf s u 63 123 (.una .neg 122) rfl rfl) (Graph.row wf s u 64 124 (.bin .mul 63 123) rfl rfl) (Graph.row wf s u 65 125 (.bin .add 65 124) rfl rfl) (Graph.row wf s u 66 126 (.lit 0x3fef07c1f07c1f08 (32) 33) rfl rfl) (Graph.row wf s u 67 127 (.bin .mul 125 126) rfl rfl) (Graph.row wf s u 68 128 (.lit 0x3f90000000000000 (1) 64) rfl rfl) (Graph.row wf s u 69 129 (.bin .mul 127 128) rfl rfl) (Graph.row wf s u 70 130 (.bin .add 3 129) rfl rfl) (Graph.row wf s u 71 131 (.bin .mul 128 130) rfl rfl) (Graph.row wf s u 72 132 (.bin .add 0 131) rfl rfl) (Graph.row wf s u 73 133 (.una .neg 113) rfl rfl) (Graph.row wf s u 74 134 (.bin .add 116 133) rfl rfl) (Graph.row wf s u 75 135 (.bin .sub 134 94) rfl rfl) (Graph.row wf s u 76 136 (.una .neg 135) rfl rfl) (Graph.row wf s u 77 137 (.bin .mul 86 136) rfl rfl) (Graph.row wf s u 78 138 (.una .neg 124) rfl rfl) (Graph.row wf s u 79 139 (.bin .add 137 138) rfl rfl) (Graph.row wf s u 80 140 (.bin .add 71 139) rfl rfl) (Graph.row wf s u 81 141 (.lit 0x3fdf44659e4a4271 (64) 131) rfl rfl) (Graph.row wf s u 82 142 (.bin .mul 140 141) rfl rfl) (Graph.row wf s u 83 143 (.bin .mul 128 142) rfl rfl) (Graph.row wf s u 84 144 (.bin .add 4 143) rfl rfl) (Graph.row wf s u 85 145 (.bin .mul 128 144) rfl rfl) (Graph.row wf s u 86 146 (.bin .add 1 145) rfl rfl) (Graph.row wf s u 87 147 (.una .neg 137) rfl rfl) (Graph.row wf s u 88 148 (.bin .add 77 147) rfl rfl) (Graph.row wf s u 89 149 (.lit 0x3fcf6310aca0dbb5 (64) 261) rfl rfl) (Graph.row wf s u 90 150 (.bin .mul 148 149) rfl rfl) (Graph.row wf s u 91 151 (.bin .mul 128 150) rfl rfl) (Graph.row wf s u 92 152 (.bin .add 5 151) rfl rfl) (Graph.row wf s u 93 153 (.bin .mul 128 152) rfl rfl) (Graph.row wf s u 94 154 (.bin .add 2 153) rfl rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core4 (s0 s1 s2 s3 s4 s5 s6 s7 s8 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x128 x133 x134 x135 x136 x137 x147 x148 x149 x150 x151 x152 S0 S1 S2 S3 S4 S5 S6 S7 S8 X60 X61 X62 X63 X64 X65 X66 X67 X68 X69 X70 X71 X72 X73 X74 X75 X76 X77 X78 X79 X80 X81 X82 X83 X84 X85 X86 X87 X88 X89 X90 X91 X92 X93 X94 X95 X96 X97 X98 X99 X100 X101 X102 X103 X104 X106 X107 X108 X109 X110 X111 X112 X113 X114 X115 X116 X128 X133 X134 X135 X136 X137 X147 X148 X149 X150 X151 X152 : ℝ)
    (ex60 : x60 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = (s0 * x60))
    (ex62 : x62 = (s6 - x61))
    (ex63 : x63 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex64 : x64 = (s3 * x63))
    (ex65 : x65 = (x62 - x64))
    (ex66 : x66 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex67 : x67 = (s1 * x66))
    (ex68 : x68 = (s7 - x67))
    (ex69 : x69 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (s4 * x69))
    (ex71 : x71 = (x68 - x70))
    (ex72 : x72 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex73 : x73 = (s2 * x72))
    (ex74 : x74 = (s8 - x73))
    (ex75 : x75 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex76 : x76 = (s5 * x75))
    (ex77 : x77 = (x74 - x76))
    (ex78 : x78 = (s0 - s1))
    (ex79 : x79 = (-s4))
    (ex80 : x80 = (s3 + x79))
    (ex81 : x81 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex82 : x82 = (x80 * x81))
    (ex83 : x83 = (x66 * x78))
    (ex84 : x84 = (x82 - x83))
    (ex85 : x85 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex86 : x86 = ((4:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex87 : x87 = (s1 - s2))
    (ex88 : x88 = (-s5))
    (ex89 : x89 = (s4 + x88))
    (ex90 : x90 = ((-16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex91 : x91 = (x89 * x90))
    (ex92 : x92 = ((32:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex93 : x93 = (x87 * x92))
    (ex94 : x94 = (x91 - x93))
    (ex95 : x95 = (x63 * x84))
    (ex96 : x96 = (x65 + x95))
    (ex97 : x97 = (-x84))
    (ex98 : x98 = (x63 * x97))
    (ex99 : x99 = (x86 * x94))
    (ex100 : x100 = (x98 + x99))
    (ex101 : x101 = (x71 + x100))
    (ex102 : x102 = (-x94))
    (ex103 : x103 = (x86 * x102))
    (ex104 : x104 = (x77 + x103))
    (ex106 : x106 = ((-2:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex107 : x107 = (x96 * x106))
    (ex108 : x108 = (x101 - x107))
    (ex109 : x109 = ((-1:ℤ):ℝ)/((3:ℕ):ℝ))
    (ex110 : x110 = (x108 * x109))
    (ex111 : x111 = (x104 - x110))
    (ex112 : x112 = ((9:ℤ):ℝ)/((44:ℕ):ℝ))
    (ex113 : x113 = (x111 * x112))
    (ex114 : x114 = (x85 * x108))
    (ex115 : x115 = (x109 * x113))
    (ex116 : x116 = (x114 - x115))
    (ex128 : x128 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    (ex133 : x133 = (-x113))
    (ex134 : x134 = (x116 + x133))
    (ex135 : x135 = (x134 - x94))
    (ex136 : x136 = (-x135))
    (ex137 : x137 = (x86 * x136))
    (ex147 : x147 = (-x137))
    (ex148 : x148 = (x77 + x147))
    (ex149 : x149 = ((64:ℤ):ℝ)/((261:ℕ):ℝ))
    (ex150 : x150 = (x148 * x149))
    (ex151 : x151 = (x128 * x150))
    (ex152 : x152 = (s5 + x151))
    (eS0 : S0 = s0)
    (eS1 : S1 = s1)
    (eS2 : S2 = s2)
    (eS3 : S3 = s3)
    (eS4 : S4 = s4)
    (eS5 : S5 = s5)
    (eS7 : S7 = s7)
    (eS8 : S8 = s8)
    (eX60 : X60 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX61 : X61 = (S0 * X60))
    (eX62 : X62 = (S6 - X61))
    (eX63 : X63 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX64 : X64 = (S3 * X63))
    (eX65 : X65 = (X62 - X64))
    (eX66 : X66 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX67 : X67 = (S1 * X66))
    (eX68 : X68 = (S7 - X67))
    (eX69 : X69 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX70 : X70 = (S4 * X69))
    (eX71 : X71 = (X68 - X70))
    (eX72 : X72 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX73 : X73 = (S2 * X72))
    (eX74 : X74 = (S8 - X73))
    (eX75 : X75 = ((5:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX76 : X76 = (S5 * X75))
    (eX77 : X77 = (X74 - X76))
    (eX78 : X78 = (S0 - S1))
    (eX79 : X79 = (-S4))
    (eX80 : X80 = (S3 + X79))
    (eX81 : X81 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX82 : X82 = (X80 * X81))
    (eX83 : X83 = (X66 * X78))
    (eX84 : X84 = (X82 - X83))
    (eX85 : X85 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (eX86 : X86 = ((4:ℤ):ℝ)/((3:ℕ):ℝ))
    (eX87 : X87 = (S1 - S2))
    (eX88 : X88 = (-S5))
    (eX89 : X89 = (S4 + X88))
    (eX90 : X90 = ((-16:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX91 : X91 = (X89 * X90))
    (eX92 : X92 = ((32:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX93 : X93 = (X87 * X92))
    (eX94 : X94 = (X91 - X93))
    (eX95 : X95 = (X63 * X84))
    (eX96 : X96 = (X65 + X95))
    (eX97 : X97 = (-X84))
    (eX98 : X98 = (X63 * X97))
    (eX99 : X99 = (X86 * X94))
    (eX100 : X100 = (X98 + X99))
    (eX101 : X101 = (X71 + X100))
    (eX102 : X102 = (-X94))
    (eX103 : X103 = (X86 * X102))
    (eX104 : X104 = (X77 + X103))
    (eX106 : X106 = ((-2:ℤ):ℝ)/((3:ℕ):ℝ))
    (eX107 : X107 = (X96 * X106))
    (eX108 : X108 = (X101 - X107))
    (eX109 : X109 = ((-1:ℤ):ℝ)/((3:ℕ):ℝ))
    (eX110 : X110 = (X108 * X109))
    (eX111 : X111 = (X104 - X110))
    (eX112 : X112 = ((9:ℤ):ℝ)/((44:ℕ):ℝ))
    (eX113 : X113 = (X111 * X112))
    (eX114 : X114 = (X85 * X108))
    (eX115 : X115 = (X109 * X113))
    (eX116 : X116 = (X114 - X115))
    (eX128 : X128 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    (eX133 : X133 = (-X113))
    (eX134 : X134 = (X116 + X133))
    (eX135 : X135 = (X134 - X94))
    (eX136 : X136 = (-X135))
    (eX137 : X137 = (X86 * X136))
    (eX147 : X147 = (-X137))
    (eX148 : X148 = (X77 + X147))
    (eX149 : X149 = ((64:ℤ):ℝ)/((261:ℕ):ℝ))
    (eX150 : X150 = (X148 * X149))
    (eX151 : X151 = (X128 * X150))
    (eX152 : X152 = (S5 + X151))
    (hl : s6 ≤ S6)
    : x152 ≤ X152 := by
  have h20 : (0:ℝ) ≤ S6 - s6 := by linear_combination hl
  have h21 : x73 = 16*s2 := by linear_combination ex73 + (s2)*ex72
  have h22 : x74 = -16*s2 + s8 := by linear_combination ex74 - h21
  have h23 : x76 = 5*s5 := by linear_combination ex76 + (s5)*ex75
  have h24 : x77 = -16*s2 - 5*s5 + s8 := by linear_combination ex77 + h22 - h23
  have h25 : x67 = 12*s1 := by linear_combination ex67 + (s1)*ex66
  have h26 : x68 = -12*s1 + s7 := by linear_combination ex68 - h25
  have h27 : x70 = 3*s4 := by linear_combination ex70 + (s4)*ex69
  have h28 : x71 = -12*s1 - 3*s4 + s7 := by linear_combination ex71 + h26 - h27
  have h29 : x80 = s3 - s4 := by linear_combination ex80 + ex79
  have h30 : x82 = -4*s3 + 4*s4 := by linear_combination ex82 + (x81)*h29 + (s3 - s4)*ex81
  have h31 : x83 = 12*s0 - 12*s1 := by linear_combination ex83 + (x78)*ex66 + (12)*ex78
  have h32 : x84 = -12*s0 + 12*s1 - 4*s3 + 4*s4 := by linear_combination ex84 + h30 - h31
  have h33 : x97 = 12*s0 - 12*s1 + 4*s3 - 4*s4 := by linear_combination ex97 - h32
  have h34 : x98 = 24*s0 - 24*s1 + 8*s3 - 8*s4 := by linear_combination ex98 + (x97)*ex63 + (2)*h33
  have h35 : x89 = s4 - s5 := by linear_combination ex89 + ex88
  have h36 : x91 = -16*s4 + 16*s5 := by linear_combination ex91 + (x90)*h35 + (s4 - s5)*ex90
  have h37 : x93 = 32*s1 - 32*s2 := by linear_combination ex93 + (x92)*ex87 + (s1 - s2)*ex92
  have h38 : x94 = -32*s1 + 32*s2 - 16*s4 + 16*s5 := by linear_combination ex94 + h36 - h37
  have h39 : x99 = -128/3*s1 + 128/3*s2 - 64/3*s4 + 64/3*s5 := by linear_combination ex99 + (x94)*ex86 + (4/3)*h38
  have h40 : x100 = 24*s0 - 200/3*s1 + 128/3*s2 + 8*s3 - 88/3*s4 + 64/3*s5 := by linear_combination ex100 + h34 + h39
  have h41 : x101 = 24*s0 - 236/3*s1 + 128/3*s2 + 8*s3 - 97/3*s4 + 64/3*s5 + s7 := by linear_combination ex101 + h28 + h40
  have h42 : x61 = 8*s0 := by linear_combination ex61 + (s0)*ex60
  have h43 : x62 = -8*s0 + s6 := by linear_combination ex62 - h42
  have h44 : x64 = 2*s3 := by linear_combination ex64 + (s3)*ex63
  have h45 : x65 = -8*s0 - 2*s3 + s6 := by linear_combination ex65 + h43 - h44
  have h46 : x95 = -24*s0 + 24*s1 - 8*s3 + 8*s4 := by linear_combination ex95 + (x84)*ex63 + (2)*h32
  have h47 : x96 = -32*s0 + 24*s1 - 10*s3 + 8*s4 + s6 := by linear_combination ex96 + h45 + h46
  have h48 : x107 = 64/3*s0 - 16*s1 + 20/3*s3 - 16/3*s4 - 2/3*s6 := by linear_combination ex107 + (x106)*h47 + (-32*s0 + 24*s1 - 10*s3 + 8*s4 + s6)*ex106
  have h49 : x108 = 8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + 2/3*s6 + s7 := by linear_combination ex108 + h41 - h48
  have h50 : x114 = 2/3*s0 - 47/3*s1 + 32/3*s2 + 1/3*s3 - 27/4*s4 + 16/3*s5 + 1/6*s6 + 1/4*s7 := by linear_combination ex114 + (x108)*ex85 + (1/4)*h49
  have h51 : x102 = 32*s1 - 32*s2 + 16*s4 - 16*s5 := by linear_combination ex102 - h38
  have h52 : x103 = 128/3*s1 - 128/3*s2 + 64/3*s4 - 64/3*s5 := by linear_combination ex103 + (x102)*ex86 + (4/3)*h51
  have h53 : x104 = 128/3*s1 - 176/3*s2 + 64/3*s4 - 79/3*s5 + s8 := by linear_combination ex104 + h24 + h52
  have h54 : x110 = -8/9*s0 + 188/9*s1 - 128/9*s2 - 4/9*s3 + 9*s4 - 64/9*s5 - 2/9*s6 - 1/3*s7 := by linear_combination ex110 + (x109)*h49 + (8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + 2/3*s6 + s7)*ex109
  have h55 : x111 = 8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 2/9*s6 + 1/3*s7 + s8 := by linear_combination ex111 + h53 - h54
  have h56 : x113 = 2/11*s0 + 49/11*s1 - 100/11*s2 + 1/11*s3 + 111/44*s4 - 173/44*s5 + 1/22*s6 + 3/44*s7 + 9/44*s8 := by linear_combination ex113 + (x112)*h55 + (8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 2/9*s6 + 1/3*s7 + s8)*ex112
  have h57 : x115 = -2/33*s0 - 49/33*s1 + 100/33*s2 - 1/33*s3 - 37/44*s4 + 173/132*s5 - 1/66*s6 - 1/44*s7 - 3/44*s8 := by linear_combination ex115 + (x113)*ex109 + (-1/3)*h56
  have h58 : x116 = 8/11*s0 - 156/11*s1 + 84/11*s2 + 4/11*s3 - 65/11*s4 + 177/44*s5 + 2/11*s6 + 3/11*s7 + 3/44*s8 := by linear_combination ex116 + h50 - h57
  have h59 : x133 = -2/11*s0 - 49/11*s1 + 100/11*s2 - 1/11*s3 - 111/44*s4 + 173/44*s5 - 1/22*s6 - 3/44*s7 - 9/44*s8 := by linear_combination ex133 - h56
  have h60 : x134 = 6/11*s0 - 205/11*s1 + 184/11*s2 + 3/11*s3 - 371/44*s4 + 175/22*s5 + 3/22*s6 + 9/44*s7 - 3/22*s8 := by linear_combination ex134 + h58 + h59
  have h61 : x135 = 6/11*s0 + 147/11*s1 - 168/11*s2 + 3/11*s3 + 333/44*s4 - 177/22*s5 + 3/22*s6 + 9/44*s7 - 3/22*s8 := by linear_combination ex135 + h60 - h38
  have h62 : x136 = -6/11*s0 - 147/11*s1 + 168/11*s2 - 3/11*s3 - 333/44*s4 + 177/22*s5 - 3/22*s6 - 9/44*s7 + 3/22*s8 := by linear_combination ex136 - h61
  have h63 : x137 = -8/11*s0 - 196/11*s1 + 224/11*s2 - 4/11*s3 - 111/11*s4 + 118/11*s5 - 2/11*s6 - 3/11*s7 + 2/11*s8 := by linear_combination ex137 + (x136)*ex86 + (4/3)*h62
  have h64 : x147 = 8/11*s0 + 196/11*s1 - 224/11*s2 + 4/11*s3 + 111/11*s4 - 118/11*s5 + 2/11*s6 + 3/11*s7 - 2/11*s8 := by linear_combination ex147 - h63
  have h65 : x148 = 8/11*s0 + 196/11*s1 - 400/11*s2 + 4/11*s3 + 111/11*s4 - 173/11*s5 + 2/11*s6 + 3/11*s7 + 9/11*s8 := by linear_combination ex148 + h24 + h64
  have h66 : x150 = 512/2871*s0 + 12544/2871*s1 - 25600/2871*s2 + 256/2871*s3 + 2368/957*s4 - 11072/2871*s5 + 128/2871*s6 + 64/957*s7 + 64/319*s8 := by linear_combination ex150 + (x149)*h65 + (8/11*s0 + 196/11*s1 - 400/11*s2 + 4/11*s3 + 111/11*s4 - 173/11*s5 + 2/11*s6 + 3/11*s7 + 9/11*s8)*ex149
  have h67 : x151 = 8/2871*s0 + 196/2871*s1 - 400/2871*s2 + 4/2871*s3 + 37/957*s4 - 173/2871*s5 + 2/2871*s6 + 1/957*s7 + 1/319*s8 := by linear_combination ex151 + (x150)*ex128 + (1/64)*h66
  have h68 : x152 = 8/2871*s0 + 196/2871*s1 - 400/2871*s2 + 4/2871*s3 + 37/957*s4 + 2698/2871*s5 + 2/2871*s6 + 1/957*s7 + 1/319*s8 := by linear_combination ex152 + h67
  have h69 : X73 = 16*s2 := by linear_combination eX73 + (X72)*eS2 + (s2)*eX72
  have h70 : X74 = -16*s2 + s8 := by linear_combination eX74 + eS8 - h69
  have h71 : X76 = 5*s5 := by linear_combination eX76 + (X75)*eS5 + (s5)*eX75
  have h72 : X77 = -16*s2 - 5*s5 + s8 := by linear_combination eX77 + h70 - h71
  have h73 : X67 = 12*s1 := by linear_combination eX67 + (X66)*eS1 + (s1)*eX66
  have h74 : X68 = -12*s1 + s7 := by linear_combination eX68 + eS7 - h73
  have h75 : X70 = 3*s4 := by linear_combination eX70 + (X69)*eS4 + (s4)*eX69
  have h76 : X71 = -12*s1 - 3*s4 + s7 := by linear_combination eX71 + h74 - h75
  have h77 : X79 = -s4 := by linear_combination eX79 - eS4
  have h78 : X80 = s3 - s4 := by linear_combination eX80 + eS3 + h77
  have h79 : X82 = -4*s3 + 4*s4 := by linear_combination eX82 + (X81)*h78 + (s3 - s4)*eX81
  have h80 : X78 = s0 - s1 := by linear_combination eX78 + eS0 - eS1
  have h81 : X83 = 12*s0 - 12*s1 := by linear_combination eX83 + (X78)*eX66 + (12)*h80
  have h82 : X84 = -12*s0 + 12*s1 - 4*s3 + 4*s4 := by linear_combination eX84 + h79 - h81
  have h83 : X97 = 12*s0 - 12*s1 + 4*s3 - 4*s4 := by linear_combination eX97 - h82
  have h84 : X98 = 24*s0 - 24*s1 + 8*s3 - 8*s4 := by linear_combination eX98 + (X97)*eX63 + (2)*h83
  have h85 : X88 = -s5 := by linear_combination eX88 - eS5
  have h86 : X89 = s4 - s5 := by linear_combination eX89 + eS4 + h85
  have h87 : X91 = -16*s4 + 16*s5 := by linear_combination eX91 + (X90)*h86 + (s4 - s5)*eX90
  have h88 : X87 = s1 - s2 := by linear_combination eX87 + eS1 - eS2
  have h89 : X93 = 32*s1 - 32*s2 := by linear_combination eX93 + (X92)*h88 + (s1 - s2)*eX92
  have h90 : X94 = -32*s1 + 32*s2 - 16*s4 + 16*s5 := by linear_combination eX94 + h87 - h89
  have h91 : X99 = -128/3*s1 + 128/3*s2 - 64/3*s4 + 64/3*s5 := by linear_combination eX99 + (X94)*eX86 + (4/3)*h90
  have h92 : X100 = 24*s0 - 200/3*s1 + 128/3*s2 + 8*s3 - 88/3*s4 + 64/3*s5 := by linear_combination eX100 + h84 + h91
  have h93 : X101 = 24*s0 - 236/3*s1 + 128/3*s2 + 8*s3 - 97/3*s4 + 64/3*s5 + s7 := by linear_combination eX101 + h76 + h92
  have h94 : X61 = 8*s0 := by linear_combination eX61 + (X60)*eS0 + (s0)*eX60
  have h95 : X62 = S6 - 8*s0 := by linear_combination eX62 - h94
  have h96 : X64 = 2*s3 := by linear_combination eX64 + (X63)*eS3 + (s3)*eX63
  have h97 : X65 = S6 - 8*s0 - 2*s3 := by linear_combination eX65 + h95 - h96
  have h98 : X95 = -24*s0 + 24*s1 - 8*s3 + 8*s4 := by linear_combination eX95 + (X84)*eX63 + (2)*h82
  have h99 : X96 = S6 - 32*s0 + 24*s1 - 10*s3 + 8*s4 := by linear_combination eX96 + h97 + h98
  have h100 : X107 = -2/3*S6 + 64/3*s0 - 16*s1 + 20/3*s3 - 16/3*s4 := by linear_combination eX107 + (X106)*h99 + (S6 - 32*s0 + 24*s1 - 10*s3 + 8*s4)*eX106
  have h101 : X108 = 2/3*S6 + 8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + s7 := by linear_combination eX108 + h93 - h100
  have h102 : X114 = 1/6*S6 + 2/3*s0 - 47/3*s1 + 32/3*s2 + 1/3*s3 - 27/4*s4 + 16/3*s5 + 1/4*s7 := by linear_combination eX114 + (X108)*eX85 + (1/4)*h101
  have h103 : X102 = 32*s1 - 32*s2 + 16*s4 - 16*s5 := by linear_combination eX102 - h90
  have h104 : X103 = 128/3*s1 - 128/3*s2 + 64/3*s4 - 64/3*s5 := by linear_combination eX103 + (X102)*eX86 + (4/3)*h103
  have h105 : X104 = 128/3*s1 - 176/3*s2 + 64/3*s4 - 79/3*s5 + s8 := by linear_combination eX104 + h72 + h104
  have h106 : X110 = -2/9*S6 - 8/9*s0 + 188/9*s1 - 128/9*s2 - 4/9*s3 + 9*s4 - 64/9*s5 - 1/3*s7 := by linear_combination eX110 + (X109)*h101 + (2/3*S6 + 8/3*s0 - 188/3*s1 + 128/3*s2 + 4/3*s3 - 27*s4 + 64/3*s5 + s7)*eX109
  have h107 : X111 = 2/9*S6 + 8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 1/3*s7 + s8 := by linear_combination eX111 + h105 - h106
  have h108 : X113 = 1/22*S6 + 2/11*s0 + 49/11*s1 - 100/11*s2 + 1/11*s3 + 111/44*s4 - 173/44*s5 + 3/44*s7 + 9/44*s8 := by linear_combination eX113 + (X112)*h107 + (2/9*S6 + 8/9*s0 + 196/9*s1 - 400/9*s2 + 4/9*s3 + 37/3*s4 - 173/9*s5 + 1/3*s7 + s8)*eX112
  have h109 : X115 = -1/66*S6 - 2/33*s0 - 49/33*s1 + 100/33*s2 - 1/33*s3 - 37/44*s4 + 173/132*s5 - 1/44*s7 - 3/44*s8 := by linear_combination eX115 + (X113)*eX109 + (-1/3)*h108
  have h110 : X116 = 2/11*S6 + 8/11*s0 - 156/11*s1 + 84/11*s2 + 4/11*s3 - 65/11*s4 + 177/44*s5 + 3/11*s7 + 3/44*s8 := by linear_combination eX116 + h102 - h109
  have h111 : X133 = -1/22*S6 - 2/11*s0 - 49/11*s1 + 100/11*s2 - 1/11*s3 - 111/44*s4 + 173/44*s5 - 3/44*s7 - 9/44*s8 := by linear_combination eX133 - h108
  have h112 : X134 = 3/22*S6 + 6/11*s0 - 205/11*s1 + 184/11*s2 + 3/11*s3 - 371/44*s4 + 175/22*s5 + 9/44*s7 - 3/22*s8 := by linear_combination eX134 + h110 + h111
  have h113 : X135 = 3/22*S6 + 6/11*s0 + 147/11*s1 - 168/11*s2 + 3/11*s3 + 333/44*s4 - 177/22*s5 + 9/44*s7 - 3/22*s8 := by linear_combination eX135 + h112 - h90
  have h114 : X136 = -3/22*S6 - 6/11*s0 - 147/11*s1 + 168/11*s2 - 3/11*s3 - 333/44*s4 + 177/22*s5 - 9/44*s7 + 3/22*s8 := by linear_combination eX136 - h113
  have h115 : X137 = -2/11*S6 - 8/11*s0 - 196/11*s1 + 224/11*s2 - 4/11*s3 - 111/11*s4 + 118/11*s5 - 3/11*s7 + 2/11*s8 := by linear_combination eX137 + (X136)*eX86 + (4/3)*h114
  have h116 : X147 = 2/11*S6 + 8/11*s0 + 196/11*s1 - 224/11*s2 + 4/11*s3 + 111/11*s4 - 118/11*s5 + 3/11*s7 - 2/11*s8 := by linear_combination eX147 - h115
  have h117 : X148 = 2/11*S6 + 8/11*s0 + 196/11*s1 - 400/11*s2 + 4/11*s3 + 111/11*s4 - 173/11*s5 + 3/11*s7 + 9/11*s8 := by linear_combination eX148 + h72 + h116
  have h118 : X150 = 128/2871*S6 + 512/2871*s0 + 12544/2871*s1 - 25600/2871*s2 + 256/2871*s3 + 2368/957*s4 - 11072/2871*s5 + 64/957*s7 + 64/319*s8 := by linear_combination eX150 + (X149)*h117 + (2/11*S6 + 8/11*s0 + 196/11*s1 - 400/11*s2 + 4/11*s3 + 111/11*s4 - 173/11*s5 + 3/11*s7 + 9/11*s8)*eX149
  have h119 : X151 = 2/2871*S6 + 8/2871*s0 + 196/2871*s1 - 400/2871*s2 + 4/2871*s3 + 37/957*s4 - 173/2871*s5 + 1/957*s7 + 1/319*s8 := by linear_combination eX151 + (X150)*eX128 + (1/64)*h118
  have h120 : X152 = 2/2871*S6 + 8/2871*s0 + 196/2871*s1 - 400/2871*s2 + 4/2871*s3 + 37/957*s4 + 2698/2871*s5 + 1/957*s7 + 1/319*s8 := by linear_combination eX152 + eS5 + h119
  have h121 : (0:ℝ) ≤ 2/2871*S6 - 2/2871*s6 := by linear_combination 2/2871*h20
  have h122 : x152 ≤ X152 := by linear_combination h121 + h68 - h120
  exact h122

/-- last velocity with first applied force -/
def Fact4 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 6 → s' i = s i) → (∀ i, u' i = u i) → s 6 ≤ s' 6 → (n 5) ≤ (n' 5)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact4 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact4
  intro hs hu le
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 114) (g.valR s u 115) (g.valR s u 116) (g.valR s u 128) (g.valR s u 133) (g.valR s u 134) (g.valR s u 135) (g.valR s u 136) (g.valR s u 137) (g.valR s u 147) (g.valR s u 148) (g.valR s u 149) (g.valR s u 150) (g.valR s u 151) (g.valR s u 152) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 60) (g.valR s' u' 61) (g.valR s' u' 62) (g.valR s' u' 63) (g.valR s' u' 64) (g.valR s' u' 65) (g.valR s' u' 66) (g.valR s' u' 67) (g.valR s' u' 68) (g.valR s' u' 69) (g.valR s' u' 70) (g.valR s' u' 71) (g.valR s' u' 72) (g.valR s' u' 73) (g.valR s' u' 74) (g.valR s' u' 75) (g.valR s' u' 76) (g.valR s' u' 77) (g.valR s' u' 78) (g.valR s' u' 79) (g.valR s' u' 80) (g.valR s' u' 81) (g.valR s' u' 82) (g.valR s' u' 83) (g.valR s' u' 84) (g.valR s' u' 85) (g.valR s' u' 86) (g.valR s' u' 87) (g.valR s' u' 88) (g.valR s' u' 89) (g.valR s' u' 90) (g.valR s' u' 91) (g.valR s' u' 92) (g.valR s' u' 93) (g.valR s' u' 94) (g.valR s' u' 95) (g.valR s' u' 96) (g.valR s' u' 97) (g.valR s' u' 98) (g.valR s' u' 99) (g.valR s' u' 100) (g.valR s' u' 101) (g.valR s' u' 102) (g.valR s' u' 103) (g.valR s' u' 104) (g.valR s' u' 106) (g.valR s' u' 107) (g.valR s' u' 108) (g.valR s' u' 109) (g.valR s' u' 110) (g.valR s' u' 111) (g.valR s' u' 112) (g.valR s' u' 113) (g.valR s' u' 114) (g.valR s' u' 115) (g.valR s' u' 116) (g.valR s' u' 128) (g.valR s' u' 133) (g.valR s' u' 134) (g.valR s' u' 135) (g.valR s' u' 136) (g.valR s' u' 137) (g.valR s' u' 147) (g.valR s' u' 148) (g.valR s' u' 149) (g.valR s' u' 150) (g.valR s' u' 151) (g.valR s' u' 152) (Graph.row wf s u 0 60 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 1 61 (.bin .mul 0 60) rfl rfl) (Graph.row wf s u 2 62 (.bin .sub 6 61) rfl rfl) (Graph.row wf s u 3 63 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 4 64 (.bin .mul 3 63) rfl rfl) (Graph.row wf s u 5 65 (.bin .sub 62 64) rfl rfl) (Graph.row wf s u 6 66 (.lit 0x4028000000000000 (12) 1) rfl rfl) (Graph.row wf s u 7 67 (.bin .mul 1 66) rfl rfl) (Graph.row wf s u 8 68 (.bin .sub 7 67) rfl rfl) (Graph.row wf s u 9 69 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 10 70 (.bin .mul 4 69) rfl rfl) (Graph.row wf s u 11 71 (.bin .sub 68 70) rfl rfl) (Graph.row wf s u 12 72 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 13 73 (.bin .mul 2 72) rfl rfl) (Graph.row wf s u 14 74 (.bin .sub 8 73) rfl rfl) (Graph.row wf s u 15 75 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s u 16 76 (.bin .mul 5 75) rfl rfl) (Graph.row wf s u 17 77 (.bin .sub 74 76) rfl rfl) (Graph.row wf s u 18 78 (.bin .sub 0 1) rfl rfl) (Graph.row wf s u 19 79 (.una .neg 4) rfl rfl) (Graph.row wf s u 20 80 (.bin .add 3 79) rfl rfl) (Graph.row wf s u 21 81 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 22 82 (.bin .mul 80 81) rfl rfl) (Graph.row wf s u 23 83 (.bin .mul 66 78) rfl rfl) (Graph.row wf s u 24 84 (.bin .sub 82 83) rfl rfl) (Graph.row wf s u 25 85 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 26 86 (.lit 0x3ff5555555555555 (4) 3) rfl rfl) (Graph.row wf s u 27 87 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 28 88 (.una .neg 5) rfl rfl) (Graph.row wf s u 29 89 (.bin .add 4 88) rfl rfl) (Graph.row wf s u 30 90 (.lit 0xc030000000000000 (-16) 1) rfl rfl) (Graph.row wf s u 31 91 (.bin .mul 89 90) rfl rfl) (Graph.row wf s u 32 92 (.lit 0x4040000000000000 (32) 1) rfl rfl) (Graph.row wf s u 33 93 (.bin .mul 87 92) rfl rfl) (Graph.row wf s u 34 94 (.bin .sub 91 93) rfl rfl) (Graph.row wf s u 35 95 (.bin .mul 63 84) rfl rfl) (Graph.row wf s u 36 96 (.bin .add 65 95) rfl rfl) (Graph.row wf s u 37 97 (.una .neg 84) rfl rfl) (Graph.row wf s u 38 98 (.bin .mul 63 97) rfl rfl) (Graph.row wf s u 39 99 (.bin .mul 86 94) rfl rfl) (Graph.row wf s u 40 100 (.bin .add 98 99) rfl rfl) (Graph.row wf s u 41 101 (.bin .add 71 100) rfl rfl) (Graph.row wf s u 42 102 (.una .neg 94) rfl rfl) (Graph.row wf s u 43 103 (.bin .mul 86 102) rfl rfl) (Graph.row wf s u 44 104 (.bin .add 77 103) rfl rfl) (Graph.row wf s u 46 106 (.lit 0xbfe5555555555555 (-2) 3) rfl rfl) (Graph.row wf s u 47 107 (.bin .mul 96 106) rfl rfl) (Graph.row wf s u 48 108 (.bin .sub 101 107) rfl rfl) (Graph.row wf s u 49 109 (.lit 0xbfd5555555555555 (-1) 3) rfl rfl) (Graph.row wf s u 50 110 (.bin .mul 108 109) rfl rfl) (Graph.row wf s u 51 111 (.bin .sub 104 110) rfl rfl) (Graph.row wf s u 52 112 (.lit 0x3fca2e8ba2e8ba2f (9) 44) rfl rfl) (Graph.row wf s u 53 113 (.bin .mul 111 112) rfl rfl) (Graph.row wf s u 54 114 (.bin .mul 85 108) rfl rfl) (Graph.row wf s u 55 115 (.bin .mul 109 113) rfl rfl) (Graph.row wf s u 56 116 (.bin .sub 114 115) rfl rfl) (Graph.row wf s u 68 128 (.lit 0x3f90000000000000 (1) 64) rfl rfl) (Graph.row wf s u 73 133 (.una .neg 113) rfl rfl) (Graph.row wf s u 74 134 (.bin .add 116 133) rfl rfl) (Graph.row wf s u 75 135 (.bin .sub 134 94) rfl rfl) (Graph.row wf s u 76 136 (.una .neg 135) rfl rfl) (Graph.row wf s u 77 137 (.bin .mul 86 136) rfl rfl) (Graph.row wf s u 87 147 (.una .neg 137) rfl rfl) (Graph.row wf s u 88 148 (.bin .add 77 147) rfl rfl) (Graph.row wf s u 89 149 (.lit 0x3fcf6310aca0dbb5 (64) 261) rfl rfl) (Graph.row wf s u 90 150 (.bin .mul 148 149) rfl rfl) (Graph.row wf s u 91 151 (.bin .mul 128 150) rfl rfl) (Graph.row wf s u 92 152 (.bin .add 5 151) rfl rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0 (by decide)).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.state wf s' u' 1 rfl).trans ((hs 1 (by decide)).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.state wf s' u' 2 rfl).trans ((hs 2 (by decide)).trans (Graph.state wf s u 2 rfl).symm)) ((Graph.state wf s' u' 3 rfl).trans ((hs 3 (by decide)).trans (Graph.state wf s u 3 rfl).symm)) ((Graph.state wf s' u' 4 rfl).trans ((hs 4 (by decide)).trans (Graph.state wf s u 4 rfl).symm)) ((Graph.state wf s' u' 5 rfl).trans ((hs 5 (by decide)).trans (Graph.state wf s u 5 rfl).symm)) ((Graph.state wf s' u' 7 rfl).trans ((hs 7 (by decide)).trans (Graph.state wf s u 7 rfl).symm)) ((Graph.state wf s' u' 8 rfl).trans ((hs 8 (by decide)).trans (Graph.state wf s u 8 rfl).symm)) (Graph.row wf s' u' 0 60 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s' u' 1 61 (.bin .mul 0 60) rfl rfl) (Graph.row wf s' u' 2 62 (.bin .sub 6 61) rfl rfl) (Graph.row wf s' u' 3 63 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 4 64 (.bin .mul 3 63) rfl rfl) (Graph.row wf s' u' 5 65 (.bin .sub 62 64) rfl rfl) (Graph.row wf s' u' 6 66 (.lit 0x4028000000000000 (12) 1) rfl rfl) (Graph.row wf s' u' 7 67 (.bin .mul 1 66) rfl rfl) (Graph.row wf s' u' 8 68 (.bin .sub 7 67) rfl rfl) (Graph.row wf s' u' 9 69 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s' u' 10 70 (.bin .mul 4 69) rfl rfl) (Graph.row wf s' u' 11 71 (.bin .sub 68 70) rfl rfl) (Graph.row wf s' u' 12 72 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s' u' 13 73 (.bin .mul 2 72) rfl rfl) (Graph.row wf s' u' 14 74 (.bin .sub 8 73) rfl rfl) (Graph.row wf s' u' 15 75 (.lit 0x4014000000000000 (5) 1) rfl rfl) (Graph.row wf s' u' 16 76 (.bin .mul 5 75) rfl rfl) (Graph.row wf s' u' 17 77 (.bin .sub 74 76) rfl rfl) (Graph.row wf s' u' 18 78 (.bin .sub 0 1) rfl rfl) (Graph.row wf s' u' 19 79 (.una .neg 4) rfl rfl) (Graph.row wf s' u' 20 80 (.bin .add 3 79) rfl rfl) (Graph.row wf s' u' 21 81 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s' u' 22 82 (.bin .mul 80 81) rfl rfl) (Graph.row wf s' u' 23 83 (.bin .mul 66 78) rfl rfl) (Graph.row wf s' u' 24 84 (.bin .sub 82 83) rfl rfl) (Graph.row wf s' u' 25 85 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s' u' 26 86 (.lit 0x3ff5555555555555 (4) 3) rfl rfl) (Graph.row wf s' u' 27 87 (.bin .sub 1 2) rfl rfl) (Graph.row wf s' u' 28 88 (.una .neg 5) rfl rfl) (Graph.row wf s' u' 29 89 (.bin .add 4 88) rfl rfl) (Graph.row wf s' u' 30 90 (.lit 0xc030000000000000 (-16) 1) rfl rfl) (Graph.row wf s' u' 31 91 (.bin .mul 89 90) rfl rfl) (Graph.row wf s' u' 32 92 (.lit 0x4040000000000000 (32) 1) rfl rfl) (Graph.row wf s' u' 33 93 (.bin .mul 87 92) rfl rfl) (Graph.row wf s' u' 34 94 (.bin .sub 91 93) rfl rfl) (Graph.row wf s' u' 35 95 (.bin .mul 63 84) rfl rfl) (Graph.row wf s' u' 36 96 (.bin .add 65 95) rfl rfl) (Graph.row wf s' u' 37 97 (.una .neg 84) rfl rfl) (Graph.row wf s' u' 38 98 (.bin .mul 63 97) rfl rfl) (Graph.row wf s' u' 39 99 (.bin .mul 86 94) rfl rfl) (Graph.row wf s' u' 40 100 (.bin .add 98 99) rfl rfl) (Graph.row wf s' u' 41 101 (.bin .add 71 100) rfl rfl) (Graph.row wf s' u' 42 102 (.una .neg 94) rfl rfl) (Graph.row wf s' u' 43 103 (.bin .mul 86 102) rfl rfl) (Graph.row wf s' u' 44 104 (.bin .add 77 103) rfl rfl) (Graph.row wf s' u' 46 106 (.lit 0xbfe5555555555555 (-2) 3) rfl rfl) (Graph.row wf s' u' 47 107 (.bin .mul 96 106) rfl rfl) (Graph.row wf s' u' 48 108 (.bin .sub 101 107) rfl rfl) (Graph.row wf s' u' 49 109 (.lit 0xbfd5555555555555 (-1) 3) rfl rfl) (Graph.row wf s' u' 50 110 (.bin .mul 108 109) rfl rfl) (Graph.row wf s' u' 51 111 (.bin .sub 104 110) rfl rfl) (Graph.row wf s' u' 52 112 (.lit 0x3fca2e8ba2e8ba2f (9) 44) rfl rfl) (Graph.row wf s' u' 53 113 (.bin .mul 111 112) rfl rfl) (Graph.row wf s' u' 54 114 (.bin .mul 85 108) rfl rfl) (Graph.row wf s' u' 55 115 (.bin .mul 109 113) rfl rfl) (Graph.row wf s' u' 56 116 (.bin .sub 114 115) rfl rfl) (Graph.row wf s' u' 68 128 (.lit 0x3f90000000000000 (1) 64) rfl rfl) (Graph.row wf s' u' 73 133 (.una .neg 113) rfl rfl) (Graph.row wf s' u' 74 134 (.bin .add 116 133) rfl rfl) (Graph.row wf s' u' 75 135 (.bin .sub 134 94) rfl rfl) (Graph.row wf s' u' 76 136 (.una .neg 135) rfl rfl) (Graph.row wf s' u' 77 137 (.bin .mul 86 136) rfl rfl) (Graph.row wf s' u' 87 147 (.una .neg 137) rfl rfl) (Graph.row wf s' u' 88 148 (.bin .add 77 147) rfl rfl) (Graph.row wf s' u' 89 149 (.lit 0x3fcf6310aca0dbb5 (64) 261) rfl rfl) (Graph.row wf s' u' 90 150 (.bin .mul 148 149) rfl rfl) (Graph.row wf s' u' 91 151 (.bin .mul 128 150) rfl rfl) (Graph.row wf s' u' 92 152 (.bin .add 5 151) rfl rfl) ((Graph.state wf s u 6 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 6 rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact4 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fun _ _ h' => fact4 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 60 118])
def gStep : StepCert := ⟨100, gPlan, [(0, 576315, 71), (1, 540313, 71), (2, 469645, 72), (3, 381185, 65), (4, 174959, 64), (5, 19295, 63), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 589825, 67), (16, 753665, 67), (17, 983041, 67), (18, 524289, 72), (19, 524289, 72), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 688129, 66), (29, 589825, 64), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 116665, 68), (35, 826053, 63), (36, 773999, 63), (37, 887179, 64), (38, 1017161, 62), (39, 936381, 62), (40, 34731, 56), (41, 369485, 60), (42, 34731, 56), (43, 1010511, 60), (44, 369485, 60), (45, 367219, 59), (46, 680597, 59), (47, 718605, 60), (48, 0, 0), (49, 0, 0), (50, 0, 0), (51, 0, 0), (52, 0, 0), (53, 0, 0), (54, 152367, 58), (55, 34509, 55), (56, 418707, 60), (57, 325319, 59), (58, 74697, 57), (59, 117603, 60)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(576315, 71), (540313, 71), (469645, 72), (381185, 65), (174959, 64), (19295, 63), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (589825, 67), (753665, 67), (983041, 67), (524289, 72), (524289, 72), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (688129, 66), (589825, 64), (0, 0), (0, 0), (0, 0), (0, 0), (116665, 68), (826053, 63), (773999, 63), (887179, 64), (1017161, 62), (936381, 62), (34731, 56), (369485, 60), (34731, 56), (1010511, 60), (369485, 60), (367219, 59), (680597, 59), (718605, 60), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (152367, 58), (34509, 55), (418707, 60), (325319, 59), (74697, 57), (117603, 60)], [], 1, [(576315, 71), (540313, 71), (469645, 72), (381185, 65), (174959, 64), (19295, 63), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (589825, 67), (753665, 67), (983041, 67), (524289, 72), (524289, 72), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (688129, 66), (589825, 64), (0, 0), (0, 0), (0, 0), (0, 0), (116665, 68), (826053, 63), (773999, 63), (887179, 64), (1017161, 62), (936381, 62), (34731, 56), (369485, 60), (34731, 56), (1010511, 60), (369485, 60), (367219, 59), (680597, 59), (718605, 60), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (152367, 58), (34509, 55), (418707, 60), (325319, 59), (74697, 57), (117603, 60)], []⟩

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
def stepSource : Source := ⟨60, 0, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .state 8,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4020000000000000 (8) 1,
    .bin .mul 0 10,
    .bin .sub 6 11,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 3 13,
    .bin .sub 12 14,
    .lit 0x4028000000000000 (12) 1,
    .bin .mul 1 16,
    .bin .sub 7 17,
    .lit 0x4008000000000000 (3) 1,
    .bin .mul 4 19,
    .bin .sub 18 20,
    .lit 0x4030000000000000 (16) 1,
    .bin .mul 2 22,
    .bin .sub 8 23,
    .lit 0x4014000000000000 (5) 1,
    .bin .mul 5 25,
    .bin .sub 24 26,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 0 1,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0xbff0000000000000 (-1) 1,
    .una .neg 4,
    .bin .add 3 32,
    .lit 0xc010000000000000 (-4) 1,
    .bin .mul 33 34,
    .bin .mul 16 29,
    .bin .sub 35 36,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3ff5555555555555 (4) 3,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 1 2,
    .una .neg 5,
    .bin .add 4 42,
    .lit 0xc030000000000000 (-16) 1,
    .bin .mul 43 44,
    .lit 0x4040000000000000 (32) 1,
    .bin .mul 41 46,
    .bin .sub 45 47,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 13 37,
    .bin .add 15 51,
    .una .neg 37,
    .bin .mul 13 53,
    .bin .mul 39 48,
    .bin .add 54 55,
    .bin .add 21 56,
    .una .neg 48,
    .bin .mul 39 58,
    .bin .add 27 59,
    .lit 0x3fd5555555555555 (1) 3,
    .lit 0xbfe5555555555555 (-2) 3,
    .bin .mul 52 62,
    .bin .sub 57 63,
    .lit 0xbfd5555555555555 (-1) 3,
    .lit 0x40138e38e38e38e4 (44) 9,
    .bin .mul 64 65,
    .bin .sub 60 67,
    .lit 0x3fca2e8ba2e8ba2f (9) 44,
    .bin .mul 68 69,
    .bin .mul 38 64,
    .bin .mul 65 70,
    .bin .sub 71 72,
    .bin .mul 52 61,
    .bin .mul 62 73,
    .bin .sub 74 75,
    .una .neg 73,
    .bin .add 76 77,
    .bin .sub 78 37,
    .una .neg 70,
    .bin .add 73 80,
    .bin .sub 81 48,
    .una .neg 79,
    .bin .mul 13 83,
    .una .neg 82,
    .bin .mul 39 85,
    .una .neg 84,
    .bin .add 86 87,
    .una .neg 86,
    .bin .sub 76 15,
    .bin .sub 90 84,
    .bin .mul 13 73,
    .bin .sub 92 21,
    .bin .sub 93 88,
    .bin .mul 50 70,
    .bin .sub 95 27,
    .bin .sub 96 89,
    .bin .add 15 84,
    .bin .add 21 88,
    .bin .add 27 89,
    .lit 0x3ff0800000000000 (33) 32,
    .lit 0x3fef07c1f07c1f08 (32) 33,
    .bin .mul 98 102,
    .lit 0x4000600000000000 (131) 64,
    .lit 0x3fdf44659e4a4271 (64) 131,
    .bin .mul 99 105,
    .lit 0x4010500000000000 (261) 64,
    .lit 0x3fcf6310aca0dbb5 (64) 261,
    .bin .mul 100 108,
    .lit 0x3f90000000000000 (1) 64,
    .bin .mul 103 110,
    .bin .add 3 111,
    .bin .mul 106 110,
    .bin .add 4 113,
    .bin .mul 109 110,
    .bin .add 5 115,
    .bin .mul 110 112,
    .bin .add 0 117,
    .bin .mul 110 114,
    .bin .add 1 119,
    .bin .mul 110 116,
    .bin .add 2 121,
    .lit 0xc008000000000000 (-3) 1,
    .lit 0xc014000000000000 (-5) 1,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0xc020000000000000 (-8) 1],
  [118, 120, 122, 112, 114, 116, 6, 7, 8, 0, 1, 2, 3, 4, 5, 15, 21, 27, 29, 41, 28, 31, 9, 9, 28, 31, 40, 30, 37, 48, 31, 31, 19, 50, 66, 76, 73, 70, 79, 82, 84, 86, 84, 88, 89, 91, 94, 97, 49, 123, 124, 101, 104, 107, 98, 99, 100, 103, 106, 109], [⟨.ge, 0, 125⟩, ⟨.le, 0, 40⟩, ⟨.ge, 1, 125⟩, ⟨.le, 1, 40⟩, ⟨.ge, 2, 125⟩, ⟨.le, 2, 40⟩, ⟨.ge, 3, 49⟩, ⟨.le, 3, 13⟩, ⟨.ge, 4, 49⟩, ⟨.le, 4, 13⟩, ⟨.ge, 5, 49⟩, ⟨.le, 5, 13⟩, ⟨.ge, 6, 126⟩, ⟨.le, 6, 10⟩, ⟨.ge, 7, 126⟩, ⟨.le, 7, 10⟩, ⟨.ge, 8, 126⟩, ⟨.le, 8, 10⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 157, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 155, 78, 159, 156, 79, 80, 81, 82, 83, 84, 85, 86, 158, 87, 88, 89, 90, 91, 92, 93, 94, 170, 160, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 161, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 133, 134, 135, 123, 124, 136, 137, 138, 139, 147, 162, 163, 164, 165, 166, 167, 168, 169, 125, 140, 148, 173, 126, 127, 174, 141, 142, 175, 149, 150, 128, 129, 130, 143, 144, 151, 152, 131, 132, 145, 146, 153, 154, 171, 172, 176, 177]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
