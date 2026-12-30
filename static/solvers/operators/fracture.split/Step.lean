import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨48, 2, [
    .bin .mul 6 7,
    .bin .mul 48 50,
    .bin .sub 51 0,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 52 53 53 54,
    .bin .mul 51 55,
    .bin .sub 0 56,
    .bin .add 54 55,
    .ite .gt 55 53 53 54,
    .ite .gt 55 53 53 4,
    .ite .gt 55 53 53 5,
    .ite .gt 55 53 53 6,
    .ite .gt 55 53 53 7,
    .ite .gt 55 53 53 8,
    .ite .gt 55 53 53 9,
    .ite .gt 55 53 53 10,
    .ite .gt 55 53 53 11,
    .ite .gt 55 53 53 12,
    .ite .gt 55 53 53 13,
    .ite .gt 55 53 53 14,
    .ite .gt 55 53 53 15,
    .ite .gt 55 53 53 16,
    .ite .gt 55 53 53 17,
    .ite .gt 55 53 54 53,
    .bin .mul 4 49,
    .ite .gt 55 53 75 53,
    .bin .mul 5 49,
    .ite .gt 55 53 77 53,
    .ite .gt 55 53 6 53,
    .ite .gt 55 53 7 53,
    .bin .sub 54 49,
    .una .neg 81,
    .bin .mul 5 82,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 83 84,
    .bin .add 8 85,
    .ite .gt 55 53 86 53,
    .ite .gt 55 53 9 53,
    .ite .gt 55 53 10 53,
    .ite .gt 55 53 11 53,
    .bin .mul 16 85,
    .bin .add 12 91,
    .ite .gt 55 53 92 53,
    .bin .mul 15 85,
    .bin .sub 13 94,
    .ite .gt 55 53 95 53,
    .ite .gt 55 53 14 53,
    .ite .gt 55 53 15 53,
    .ite .gt 55 53 16 53,
    .ite .gt 55 53 17 53,
    .bin .mul 4 81,
    .ite .gt 55 53 101 53,
    .bin .mul 5 81,
    .ite .gt 55 53 103 53,
    .bin .mul 77 84,
    .bin .add 8 105,
    .ite .gt 55 53 106 53,
    .bin .mul 16 105,
    .bin .add 12 108,
    .ite .gt 55 53 109 53,
    .bin .mul 15 105,
    .bin .sub 13 111,
    .ite .gt 55 53 112 53,
    .lit 0x40b0000000000000 (4096) 1,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x4050000000000000 (64) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc050000000000000 (-64) 1,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fee000000000000 (15) 16],
  [57, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 87, 88, 89, 90, 93, 96, 97, 98, 99, 100, 74, 102, 104, 79, 80, 107, 88, 89, 90, 110, 113, 97, 98, 99, 100], [⟨.ge, 0, 53⟩, ⟨.le, 0, 114⟩, ⟨.ge, 4, 115⟩, ⟨.le, 4, 116⟩, ⟨.ge, 5, 115⟩, ⟨.le, 5, 117⟩, ⟨.ge, 6, 115⟩, ⟨.le, 6, 117⟩, ⟨.ge, 7, 115⟩, ⟨.le, 7, 117⟩, ⟨.ge, 8, 118⟩, ⟨.le, 8, 116⟩, ⟨.ge, 9, 118⟩, ⟨.le, 9, 116⟩, ⟨.ge, 10, 118⟩, ⟨.le, 10, 116⟩, ⟨.ge, 11, 118⟩, ⟨.le, 11, 116⟩, ⟨.ge, 12, 118⟩, ⟨.le, 12, 116⟩, ⟨.ge, 13, 118⟩, ⟨.le, 13, 116⟩, ⟨.ge, 14, 118⟩, ⟨.le, 14, 116⟩, ⟨.ge, 15, 118⟩, ⟨.le, 15, 116⟩, ⟨.ge, 16, 118⟩, ⟨.le, 16, 116⟩, ⟨.ge, 17, 54⟩, ⟨.le, 17, 119⟩, ⟨.ge, 48, 115⟩, ⟨.le, 48, 116⟩, ⟨.ge, 49, 120⟩, ⟨.le, 49, 121⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 163, 637, 120, [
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
    .madw 7 1 384 5,
    .ldF 626 7 0,
    .ldF 625 7 8,
    .ldF 624 7 16,
    .ldF 623 7 24,
    .ldF 622 7 32,
    .ldF 621 7 40,
    .ldF 620 7 48,
    .ldF 619 7 56,
    .ldF 618 7 64,
    .ldF 617 7 72,
    .ldF 616 7 80,
    .ldF 615 7 88,
    .ldF 614 7 96,
    .ldF 613 7 104,
    .ldF 612 7 112,
    .ldF 611 7 120,
    .ldF 610 7 128,
    .ldF 609 7 136,
    .ldF 608 7 144,
    .ldF 607 7 152,
    .ldF 606 7 160,
    .ldF 605 7 168,
    .ldF 604 7 176,
    .ldF 603 7 184,
    .ldF 602 7 192,
    .ldF 601 7 200,
    .ldF 600 7 208,
    .ldF 599 7 216,
    .ldF 598 7 224,
    .ldF 597 7 232,
    .ldF 596 7 240,
    .ldF 595 7 248,
    .ldF 594 7 256,
    .ldF 593 7 264,
    .ldF 592 7 272,
    .ldF 591 7 280,
    .ldF 590 7 288,
    .ldF 589 7 296,
    .ldF 627 7 304,
    .ldF 628 7 312,
    .ldF 629 7 320,
    .ldF 630 7 328,
    .ldF 631 7 336,
    .ldF 632 7 344,
    .ldF 633 7 352,
    .ldF 634 7 360,
    .ldF 635 7 368,
    .ldF 636 7 376,
    .cvta 57 2,
    .madw 59 1 16 57,
    .ldF 202 59 0,
    .ldF 203 59 8,
    .immF 205 4607182418800017408,
    .bin .sub 204 205 203,
    .una .neg 207 204,
    .immF 210 4593671619917905920,
    .bit .ge 15 202 210,
    .imm32 162 1,
    .and32 16 162 15,
    .immF 212 4634204016564240384,
    .bit .le 19 202 212,
    .and32 20 16 19,
    .immF 214 4589168020290535424,
    .bit .ge 23 203 214,
    .and32 24 20 23,
    .immF 216 4606619468846596096,
    .bit .le 27 203 216,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 162 1,
    .imm32 160 0,
    .movF 574 626,
    .movF 575 622,
    .movF 576 621,
    .movF 577 620,
    .movF 578 619,
    .movF 579 618,
    .movF 580 617,
    .movF 581 616,
    .movF 582 615,
    .movF 583 614,
    .movF 584 613,
    .movF 585 612,
    .movF 586 611,
    .movF 587 610,
    .movF 588 609], .next⟩,
  ⟨some 3, true, [
    .and32 34 162 28,
    .bin .mul 217 577 578,
    .bin .mul 220 202 217,
    .bin .sub 223 220 574,
    .immF 467 0,
    .immF 523 4607182418800017408,
    .sel .gt 226 223 467 467 523,
    .bin .mul 625 220 226,
    .bin .sub 626 574 625,
    .bin .add 624 523 226,
    .sel .gt 623 226 467 467 523,
    .sel .gt 622 226 467 467 575,
    .sel .gt 621 226 467 467 576,
    .sel .gt 620 226 467 467 577,
    .sel .gt 619 226 467 467 578,
    .sel .gt 618 226 467 467 579,
    .sel .gt 617 226 467 467 580,
    .sel .gt 616 226 467 467 581,
    .sel .gt 615 226 467 467 582,
    .sel .gt 614 226 467 467 583,
    .sel .gt 613 226 467 467 584,
    .sel .gt 612 226 467 467 585,
    .sel .gt 611 226 467 467 586,
    .sel .gt 610 226 467 467 587,
    .sel .gt 609 226 467 467 588,
    .sel .gt 593 226 467 523 467,
    .bin .mul 320 575 203,
    .sel .gt 607 226 467 320 467,
    .bin .mul 328 576 203,
    .sel .gt 606 226 467 328 467,
    .sel .gt 590 226 467 577 467,
    .sel .gt 589 226 467 578 467,
    .bin .mul 346 576 207,
    .immF 435 4602678819172646912,
    .bin .mul 349 346 435,
    .bin .add 352 579 349,
    .sel .gt 603 226 467 352 467,
    .sel .gt 602 226 467 580 467,
    .sel .gt 601 226 467 581 467,
    .sel .gt 600 226 467 582 467,
    .bin .mul 375 587 349,
    .bin .add 378 583 375,
    .sel .gt 599 226 467 378 467,
    .bin .mul 386 586 349,
    .bin .sub 389 584 386,
    .sel .gt 598 226 467 389 467,
    .sel .gt 597 226 467 585 467,
    .sel .gt 596 226 467 586 467,
    .sel .gt 595 226 467 587 467,
    .sel .gt 594 226 467 588 467,
    .bin .mul 417 575 204,
    .sel .gt 592 226 467 417 467,
    .bin .mul 425 576 204,
    .sel .gt 591 226 467 425 467,
    .bin .mul 433 328 435,
    .bin .add 436 579 433,
    .sel .gt 627 226 467 436 467,
    .bin .mul 444 587 433,
    .bin .add 447 583 444,
    .sel .gt 631 226 467 447 467,
    .bin .mul 455 586 433,
    .bin .sub 458 584 455,
    .sel .gt 632 226 467 458 467,
    .bit .ge 37 574 467,
    .and32 38 34 37,
    .immF 469 4661225614328463360,
    .bit .le 41 574 469,
    .and32 42 38 41,
    .immF 483 4593671619917905920,
    .bit .ge 45 575 483,
    .and32 46 42 45,
    .immF 521 4634204016564240384,
    .bit .le 49 575 521,
    .and32 50 46 49,
    .bit .ge 53 576 483,
    .and32 54 50 53,
    .immF 485 4620693217682128896,
    .bit .le 57 576 485,
    .and32 58 54 57,
    .bit .ge 61 577 483,
    .and32 62 58 61,
    .bit .le 65 577 485,
    .and32 66 62 65,
    .bit .ge 69 578 483,
    .and32 70 66 69,
    .bit .le 73 578 485,
    .and32 74 70 73,
    .immF 519 13857576053419016192,
    .bit .ge 77 579 519,
    .and32 78 74 77,
    .bit .le 81 579 521,
    .and32 82 78 81,
    .bit .ge 85 580 519,
    .and32 86 82 85,
    .bit .le 89 580 521,
    .and32 90 86 89,
    .bit .ge 93 581 519,
    .and32 94 90 93,
    .bit .le 97 581 521,
    .and32 98 94 97,
    .bit .ge 101 582 519,
    .and32 102 98 101,
    .bit .le 105 582 521,
    .and32 106 102 105,
    .bit .ge 109 583 519,
    .and32 110 106 109,
    .bit .le 113 583 521,
    .and32 114 110 113,
    .bit .ge 117 584 519,
    .and32 118 114 117,
    .bit .le 121 584 521,
    .and32 122 118 121,
    .bit .ge 125 585 519,
    .and32 126 122 125,
    .bit .le 129 585 521,
    .and32 130 126 129,
    .bit .ge 133 586 519,
    .and32 134 130 133,
    .bit .le 137 586 521,
    .and32 138 134 137,
    .bit .ge 141 587 519,
    .and32 142 138 141,
    .bit .le 145 587 521,
    .and32 146 142 145,
    .bit .ge 149 588 523,
    .and32 150 146 149,
    .immF 525 4652218415073722368,
    .bit .le 153 588 525,
    .and32 162 150 153,
    .add32 160 160 1,
    .setpR .lt 3 160 8,
    .movF 574 626,
    .movF 575 622,
    .movF 576 621,
    .movF 577 620,
    .movF 578 619,
    .movF 579 618,
    .movF 580 617,
    .movF 581 616,
    .movF 582 615,
    .movF 583 614,
    .movF 584 613,
    .movF 585 612,
    .movF 586 611,
    .movF 587 610,
    .movF 588 609,
    .movF 604 589,
    .movF 605 590,
    .movF 608 593,
    .movF 628 602,
    .movF 629 601,
    .movF 630 600,
    .movF 633 597,
    .movF 634 596,
    .movF 635 595,
    .movF 636 594], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 63 3,
    .madw 65 1 384 63,
    .cvta 67 4,
    .madw 69 1 4 67,
    .stF 65 0 626,
    .stF 65 8 625,
    .stF 65 16 624,
    .stF 65 24 623,
    .stF 65 32 622,
    .stF 65 40 621,
    .stF 65 48 620,
    .stF 65 56 619,
    .stF 65 64 618,
    .stF 65 72 617,
    .stF 65 80 616,
    .stF 65 88 615,
    .stF 65 96 614,
    .stF 65 104 613,
    .stF 65 112 612,
    .stF 65 120 611,
    .stF 65 128 610,
    .stF 65 136 609,
    .stF 65 144 608,
    .stF 65 152 607,
    .stF 65 160 606,
    .stF 65 168 605,
    .stF 65 176 604,
    .stF 65 184 603,
    .stF 65 192 602,
    .stF 65 200 601,
    .stF 65 208 600,
    .stF 65 216 599,
    .stF 65 224 598,
    .stF 65 232 597,
    .stF 65 240 596,
    .stF 65 248 595,
    .stF 65 256 594,
    .stF 65 264 593,
    .stF 65 272 592,
    .stF 65 280 591,
    .stF 65 288 590,
    .stF 65 296 589,
    .stF 65 304 627,
    .stF 65 312 628,
    .stF 65 320 629,
    .stF 65 328 630,
    .stF 65 336 631,
    .stF 65 344 632,
    .stF 65 352 633,
    .stF 65 360 634,
    .stF 65 368 635,
    .stF 65 376 636,
    .st32 69 0 162], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[48, 49, 53, 54, 81, 82, 84, 114, 115, 116, 117, 118, 119, 120, 121],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 0, 0, 48, 49, 0, 81, 82, 0, 30, 0, 0, 0, 31, 0, 0, 32, 0, 0, 33, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 50, 51, 52, 0, 0, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 0, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(577, (.val 6)), (578, (.val 7)), (202, (.val 48)), (574, (.val 0)), (575, (.val 4)), (576, (.val 5)), (579, (.val 8)), (580, (.val 9)), (581, (.val 10)), (582, (.val 11)), (583, (.val 12)), (584, (.val 13)), (585, (.val 14)), (586, (.val 15)), (587, (.val 16)), (588, (.val 17)), (203, (.val 49)), (207, (.val 82)), (204, (.val 81))], [(162, (.flg true 0)), (28, (.flg false 16106127360)), (160, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(626, (.val 0)), (625, (.val 1)), (624, (.val 2)), (623, (.val 3)), (622, (.val 4)), (621, (.val 5)), (620, (.val 6)), (619, (.val 7)), (618, (.val 8)), (617, (.val 9)), (616, (.val 10)), (615, (.val 11)), (614, (.val 12)), (613, (.val 13)), (612, (.val 14)), (611, (.val 15)), (610, (.val 16)), (609, (.val 17)), (608, (.val 18)), (607, (.val 19)), (606, (.val 20)), (605, (.val 21)), (604, (.val 22)), (603, (.val 23)), (602, (.val 24)), (601, (.val 25)), (600, (.val 26)), (599, (.val 27)), (598, (.val 28)), (597, (.val 29)), (596, (.val 30)), (595, (.val 31)), (594, (.val 32)), (593, (.val 33)), (592, (.val 34)), (591, (.val 35)), (590, (.val 36)), (589, (.val 37)), (627, (.val 38)), (628, (.val 39)), (629, (.val 40)), (630, (.val 41)), (631, (.val 42)), (632, (.val 43)), (633, (.val 44)), (634, (.val 45)), (635, (.val 46)), (636, (.val 47))], [(1, .env), (162, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (x52 x53 x54 x55 x58 y0 y1 y2 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex58 : x58 = (x54 + x55))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x58 - y0))
    (ey2 : y2 = (y1 * y1))
    : y2 = y1 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h11 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h12 : x58 = 1 := by linear_combination ex58 + ex54 + h11
    have h13 : y1 = 0 := by linear_combination ey1 + h12 - ey0
    have h14 : y2 = 0 := by linear_combination ey2 + (y1)*h13 + (0)*h13
    have h15 : y2 = y1 := by linear_combination h14 - h13
    exact h15
  · have h11 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h12 : x58 = 2 := by linear_combination ex58 + ex54 + h11
    have h13 : y1 = 1 := by linear_combination ey1 + h12 - ey0
    have h14 : y2 = 1 := by linear_combination ey2 + (y1)*h13 + (1)*h13
    have h15 : y2 = y1 := by linear_combination h14 - h13
    exact h15

/-- binary split event -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 2) - (1:ℝ)) * ((n 2) - (1:ℝ))) = ((n 2) - (1:ℝ))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 58) (1:ℝ) _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 8 58 (.bin .add 54 55) rfl rfl) (by norm_num) rfl rfl

theorem core1 (x52 x53 x54 x55 x58 x59 y0 y1 y2 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex58 : x58 = (x54 + x55))
    (ex59a : x53 < x55 → x59 = x53)
    (ex59b : x55 ≤ x53 → x59 = x54)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x58 - y0))
    (ey2 : y2 = (x59 + y1))
    : y2 = y0 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h11 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h12 : (0:ℝ) ≤ 0 := by norm_num
    have h13 : x55 ≤ x53 := by linear_combination h12 + h11 - ex53
    have h14 : x58 = 1 := by linear_combination ex58 + ex54 + h11
    have h15 : x59 = 1 := by linear_combination (ex59b h13) + ex54
    have h16 : y1 = 0 := by linear_combination ey1 + h14 - ey0
    have h17 : y2 = 1 := by linear_combination ey2 + h15 + h16
    have h18 : y2 = y0 := by linear_combination h17 - ey0
    exact h18
  · have h11 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h12 : (0:ℝ) < 1 := by norm_num
    have h13 : x53 < x55 := by linear_combination h12 + ex53 - h11
    have h14 : x58 = 2 := by linear_combination ex58 + ex54 + h11
    have h15 : x59 = 0 := by linear_combination (ex59a h13) + ex53
    have h16 : y1 = 1 := by linear_combination ey1 + h14 - ey0
    have h17 : y2 = 1 := by linear_combination ey2 + h15 + h16
    have h18 : y2 = y0 := by linear_combination h17 - ey0
    exact h18

/-- root retirement -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 3) + ((n 2) - (1:ℝ))) = (1:ℝ)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 58) (g.valR s u 59) (1:ℝ) _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 8 58 (.bin .add 54 55) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 59 (.ite .gt 55 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 9 59 (.ite .gt 55 53 53 54) rfl rfl) (not_lt.2 h)) (by norm_num) rfl rfl

theorem core2 (x52 x53 x54 x55 x58 x74 y0 y1 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex58 : x58 = (x54 + x55))
    (ex74a : x53 < x55 → x74 = x54)
    (ex74b : x55 ≤ x53 → x74 = x53)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x58 - y0))
    : x74 = y1 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h11 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h12 : (0:ℝ) ≤ 0 := by norm_num
    have h13 : x55 ≤ x53 := by linear_combination h12 + h11 - ex53
    have h14 : x58 = 1 := by linear_combination ex58 + ex54 + h11
    have h15 : x74 = 0 := by linear_combination (ex74b h13) + ex53
    have h16 : y1 = 0 := by linear_combination ey1 + h14 - ey0
    have h17 : x74 = y1 := by linear_combination h15 - h16
    exact h17
  · have h11 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h12 : (0:ℝ) < 1 := by norm_num
    have h13 : x53 < x55 := by linear_combination h12 + ex53 - h11
    have h14 : x58 = 2 := by linear_combination ex58 + ex54 + h11
    have h15 : x74 = 1 := by linear_combination (ex74a h13) + ex54
    have h16 : y1 = 1 := by linear_combination ey1 + h14 - ey0
    have h17 : x74 = y1 := by linear_combination h15 - h16
    exact h17

/-- left child activation -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 18) = ((n 2) - (1:ℝ))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 58) (g.valR s u 74) (1:ℝ) _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 8 58 (.bin .add 54 55) rfl rfl) (fun h => ite_yes (Graph.row wf s u 24 74 (.ite .gt 55 53 54 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 24 74 (.ite .gt 55 53 54 53) rfl rfl) (not_lt.2 h)) (by norm_num) rfl

theorem core3 (x52 x53 x54 x55 x58 x74 y0 y1 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex58 : x58 = (x54 + x55))
    (ex74a : x53 < x55 → x74 = x54)
    (ex74b : x55 ≤ x53 → x74 = x53)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x58 - y0))
    : x74 = y1 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h11 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h12 : (0:ℝ) ≤ 0 := by norm_num
    have h13 : x55 ≤ x53 := by linear_combination h12 + h11 - ex53
    have h14 : x58 = 1 := by linear_combination ex58 + ex54 + h11
    have h15 : x74 = 0 := by linear_combination (ex74b h13) + ex53
    have h16 : y1 = 0 := by linear_combination ey1 + h14 - ey0
    have h17 : x74 = y1 := by linear_combination h15 - h16
    exact h17
  · have h11 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h12 : (0:ℝ) < 1 := by norm_num
    have h13 : x53 < x55 := by linear_combination h12 + ex53 - h11
    have h14 : x58 = 2 := by linear_combination ex58 + ex54 + h11
    have h15 : x74 = 1 := by linear_combination (ex74a h13) + ex54
    have h16 : y1 = 1 := by linear_combination ey1 + h14 - ey0
    have h17 : x74 = y1 := by linear_combination h15 - h16
    exact h17

/-- right child activation -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 33) = ((n 2) - (1:ℝ))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 58) (g.valR s u 74) (1:ℝ) _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 8 58 (.bin .add 54 55) rfl rfl) (fun h => ite_yes (Graph.row wf s u 24 74 (.ite .gt 55 53 54 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 24 74 (.ite .gt 55 53 54 53) rfl rfl) (not_lt.2 h)) (by norm_num) rfl

theorem core4 (x52 x53 x54 x55 x58 x59 x74 y0 y1 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex58 : x58 = (x54 + x55))
    (ex59a : x53 < x55 → x59 = x53)
    (ex59b : x55 ≤ x53 → x59 = x54)
    (ex74a : x53 < x55 → x74 = x54)
    (ex74b : x55 ≤ x53 → x74 = x53)
    (ey0 : y0 = (x59 + x74))
    (ey1 : y1 = (x74 + y0))
    : y1 = x58 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h11 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h12 : (0:ℝ) ≤ 0 := by norm_num
    have h13 : x55 ≤ x53 := by linear_combination h12 + h11 - ex53
    have h14 : x58 = 1 := by linear_combination ex58 + ex54 + h11
    have h15 : x59 = 1 := by linear_combination (ex59b h13) + ex54
    have h16 : x74 = 0 := by linear_combination (ex74b h13) + ex53
    have h17 : y0 = 1 := by linear_combination ey0 + h15 + h16
    have h18 : y1 = 1 := by linear_combination ey1 + h16 + h17
    have h19 : y1 = x58 := by linear_combination h18 - h14
    exact h19
  · have h11 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h12 : (0:ℝ) < 1 := by norm_num
    have h13 : x53 < x55 := by linear_combination h12 + ex53 - h11
    have h14 : x58 = 2 := by linear_combination ex58 + ex54 + h11
    have h15 : x59 = 0 := by linear_combination (ex59a h13) + ex53
    have h16 : x74 = 1 := by linear_combination (ex74a h13) + ex54
    have h17 : y0 = 1 := by linear_combination ey0 + h15 + h16
    have h18 : y1 = 2 := by linear_combination ey1 + h16 + h17
    have h19 : y1 = x58 := by linear_combination h18 - h14
    exact h19

/-- active slot count -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 33) + ((n 3) + (n 18))) = (n 2)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 58) (g.valR s u 59) (g.valR s u 74) _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 8 58 (.bin .add 54 55) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 59 (.ite .gt 55 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 9 59 (.ite .gt 55 53 53 54) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 24 74 (.ite .gt 55 53 54 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 24 74 (.ite .gt 55 53 54 53) rfl rfl) (not_lt.2 h)) rfl rfl

theorem core5 (s0 x56 x57 y0 : ℝ)
    (ex57 : x57 = (s0 - x56))
    (ey0 : y0 = (x57 + x56))
    : y0 = s0 := by
  exact by linear_combination ey0 + ex57

/-- energy balance -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((n 0) + (n 1)) = (s 0)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 0 rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 56) (g.valR s u 57) _ (Graph.row wf s u 7 57 (.bin .sub 0 56) rfl rfl) rfl

theorem core6 (s6 s7 u0 x50 x51 x54 x55 x56 x58 y0 y1 y2 y3 y4 : ℝ)
    (ex50 : x50 = (s6 * s7))
    (ex51 : x51 = (u0 * x50))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex56 : x56 = (x51 * x55))
    (ex58 : x58 = (x54 + x55))
    (ey0 : y0 = (s6 * s7))
    (ey1 : y1 = (u0 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (x58 - y2))
    (ey4 : y4 = (y1 * y3))
    : x56 = y4 := by
  norm_num at ex54 ey2
  linear_combination (-1) * ey4 + (-y1) * ey3 + (y1) * ey2 + (1 - x58) * ey1 + (u0 - u0*x58) * ey0 + (-s6*s7*u0) * ex58 + (-s6*s7*u0) * ex54 + ex56 + (x55) * ex51 + (u0*x55) * ex50

/-- one plane per added piece -/
def Fact6 (s u n : Nat → ℝ) : Prop := (n 1) = (((u 0) * ((s 6) * (s 7))) * ((n 2) - (1:ℝ)))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 0 48 rfl rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 7 rfl)]
  exact core6 (g.valR s u 6) (g.valR s u 7) (g.valR s u 48) (g.valR s u 50) (g.valR s u 51) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 58) _ _ (1:ℝ) _ _ (Graph.row wf s u 0 50 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 1 51 (.bin .mul 48 50) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 6 56 (.bin .mul 51 55) rfl rfl) (Graph.row wf s u 8 58 (.bin .add 54 55) rfl rfl) rfl rfl (by norm_num) rfl rfl

theorem core7 (s0 s6 s7 u0 x50 x51 x52 x53 x54 x55 x56 x57 y0 : ℝ)
    (ex50 : x50 = (s6 * s7))
    (ex51 : x51 = (u0 * x50))
    (ex52 : x52 = (x51 - s0))
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex56 : x56 = (x51 * x55))
    (ex57 : x57 = (s0 - x56))
    (g0 : x53 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x57 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex53
    have h8 : x51 = s6*s7*u0 := by linear_combination ex51 + (u0)*ex50
    have h11 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h12 : x56 = 0 := by linear_combination ex56 + (x55)*h8 + (s6*s7*u0)*h11
    have h13 : x57 = s0 := by linear_combination ex57 - h12
    have h14 : y0 ≤ x57 := by linear_combination h0 + ey0 - h13
    exact h14
  · have h8 : x51 = s6*s7*u0 := by linear_combination ex51 + (u0)*ex50
    have h9 : x52 = -s0 + s6*s7*u0 := by linear_combination ex52 + h8
    have h10 : (0:ℝ) ≤ s0 - s6*s7*u0 := by linear_combination c0 - h9 + ex53
    have h11 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h12 : x56 = s6*s7*u0 := by linear_combination ex56 + (x55)*h8 + (s6*s7*u0)*h11
    have h13 : x57 = s0 - s6*s7*u0 := by linear_combination ex57 - h12
    have h14 : y0 ≤ x57 := by linear_combination h10 + ey0 - h13
    exact h14

/-- nonnegative stored energy -/
def Fact7 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 0) (g.valR s u 6) (g.valR s u 7) (g.valR s u 48) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (0:ℝ) (Graph.row wf s u 0 50 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 1 51 (.bin .mul 48 50) rfl rfl) (Graph.row wf s u 2 52 (.bin .sub 51 0) rfl rfl) (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 56 (.bin .mul 51 55) rfl rfl) (Graph.row wf s u 7 57 (.bin .sub 0 56) rfl rfl) (h.get 0 ⟨.ge, 0, 53⟩ rfl) (by norm_num)

theorem core8 (s6 s7 u0 x50 x51 x52 x53 x54 x55 x56 x115 y0 : ℝ)
    (ex50 : x50 = (s6 * s7))
    (ex51 : x51 = (u0 * x50))
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex56 : x56 = (x51 * x55))
    (ex115 : x115 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g6 : x115 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g8 : x115 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (g30 : x115 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x56 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h8 : x51 = s6*s7*u0 := by linear_combination ex51 + (u0)*ex50
    have h11 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h12 : x56 = 0 := by linear_combination ex56 + (x55)*h8 + (s6*s7*u0)*h11
    have h13 : (0:ℝ) ≤ 0 := by norm_num
    have h14 : y0 ≤ x56 := by linear_combination h13 + ey0 - h12
    exact h14
  · have h2 : (0:ℝ) ≤ -1/8 + s6 := by linear_combination g6 - ex115
    have h4 : (0:ℝ) ≤ -1/8 + s7 := by linear_combination g8 - ex115
    have h6 : (0:ℝ) ≤ -1/8 + u0 := by linear_combination g30 - ex115
    have h8 : x51 = s6*s7*u0 := by linear_combination ex51 + (u0)*ex50
    have h11 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h12 : x56 = s6*s7*u0 := by linear_combination ex56 + (x55)*h8 + (s6*s7*u0)*h11
    have h13 : (0:ℝ) < s6 := by linear_combination h2
    have h14 : (0:ℝ) < s7 := by linear_combination h4
    have h15 : (0:ℝ) < u0 := by linear_combination h6
    have h16 : (0:ℝ) ≤ s6*s7*u0 := by linear_combination (mul_pos (mul_pos h13 h14) h15)
    have h17 : y0 ≤ x56 := by linear_combination h16 + ey0 - h12
    exact h17

/-- work cannot decrease from zero -/
def Fact8 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 1)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  exact core8 (g.valR s u 6) (g.valR s u 7) (g.valR s u 48) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 115) (0:ℝ) (Graph.row wf s u 0 50 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 1 51 (.bin .mul 48 50) rfl rfl) (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 56 (.bin .mul 51 55) rfl rfl) (Graph.row wf s u 65 115 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 6 ⟨.ge, 6, 115⟩ rfl) (h.get 8 ⟨.ge, 7, 115⟩ rfl) (h.get 30 ⟨.ge, 48, 115⟩ rfl) (by norm_num)

theorem core9 (s0 s6 s7 u0 x50 x51 x52 x53 x54 x55 x56 : ℝ)
    (ex50 : x50 = (s6 * s7))
    (ex51 : x51 = (u0 * x50))
    (ex52 : x52 = (x51 - s0))
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex56 : x56 = (x51 * x55))
    (g0 : x53 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    : x56 ≤ s0 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex53
    have h8 : x51 = s6*s7*u0 := by linear_combination ex51 + (u0)*ex50
    have h11 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h12 : x56 = 0 := by linear_combination ex56 + (x55)*h8 + (s6*s7*u0)*h11
    have h13 : x56 ≤ s0 := by linear_combination h0 + h12
    exact h13
  · have h8 : x51 = s6*s7*u0 := by linear_combination ex51 + (u0)*ex50
    have h9 : x52 = -s0 + s6*s7*u0 := by linear_combination ex52 + h8
    have h10 : (0:ℝ) ≤ s0 - s6*s7*u0 := by linear_combination c0 - h9 + ex53
    have h11 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h12 : x56 = s6*s7*u0 := by linear_combination ex56 + (x55)*h8 + (s6*s7*u0)*h11
    have h13 : x56 ≤ s0 := by linear_combination h10 + h12
    exact h13

/-- work fits the initial budget -/
def Fact9 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (s 0)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.state wf s u 0 rfl)]
  exact core9 (g.valR s u 0) (g.valR s u 6) (g.valR s u 7) (g.valR s u 48) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (Graph.row wf s u 0 50 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 1 51 (.bin .mul 48 50) rfl rfl) (Graph.row wf s u 2 52 (.bin .sub 51 0) rfl rfl) (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 56 (.bin .mul 51 55) rfl rfl) (h.get 0 ⟨.ge, 0, 53⟩ rfl)

theorem core10 (s0 s6 s7 u0 x50 x51 x52 x53 x54 x55 x59 x115 y0 y1 y2 : ℝ)
    (ex50 : x50 = (s6 * s7))
    (ex51 : x51 = (u0 * x50))
    (ex52 : x52 = (x51 - s0))
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex59a : x53 < x55 → x59 = x53)
    (ex59b : x55 ≤ x53 → x59 = x54)
    (ex115 : x115 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g6 : x115 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g8 : x115 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (g30 : x115 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 * x59))
    (ey1 : y1 = (s6 * s7))
    (ey2 : y2 = (u0 * y1))
    : y0 < y2 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h8 : x51 = s6*s7*u0 := by linear_combination ex51 + (u0)*ex50
    have h9 : x52 = -s0 + s6*s7*u0 := by linear_combination ex52 + h8
    have h10 : (0:ℝ) < -s0 + s6*s7*u0 := by linear_combination c0 - ex53 + h9
    have h11 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h12 : (0:ℝ) ≤ 0 := by norm_num
    have h13 : x55 ≤ x53 := by linear_combination h12 + h11 - ex53
    have h14 : x59 = 1 := by linear_combination (ex59b h13) + ex54
    have h15 : y0 = s0 := by linear_combination ey0 + (s0)*h14
    have h16 : y2 = s6*s7*u0 := by linear_combination ey2 + (u0)*ey1
    have h17 : y0 < y2 := by linear_combination h10 + h15 - h16
    exact h17
  · have h2 : (0:ℝ) ≤ -1/8 + s6 := by linear_combination g6 - ex115
    have h4 : (0:ℝ) ≤ -1/8 + s7 := by linear_combination g8 - ex115
    have h6 : (0:ℝ) ≤ -1/8 + u0 := by linear_combination g30 - ex115
    have h11 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h12 : (0:ℝ) < 1 := by norm_num
    have h13 : x53 < x55 := by linear_combination h12 + ex53 - h11
    have h14 : x59 = 0 := by linear_combination (ex59a h13) + ex53
    have h15 : y0 = 0 := by linear_combination ey0 + (s0)*h14
    have h16 : y2 = s6*s7*u0 := by linear_combination ey2 + (u0)*ey1
    have h17 : (0:ℝ) < s6 := by linear_combination h2
    have h18 : (0:ℝ) < s7 := by linear_combination h4
    have h19 : (0:ℝ) < u0 := by linear_combination h6
    have h20 : (0:ℝ) < s6*s7*u0 := by linear_combination (mul_pos (mul_pos h17 h18) h19)
    have h21 : y0 < y2 := by linear_combination h20 + h15 - h16
    exact h21

/-- an intact root has insufficient energy -/
def Fact10 (s u n : Nat → ℝ) : Prop := ((s 0) * (n 3)) < ((u 0) * ((s 6) * (s 7)))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 48 rfl rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 7 rfl)]
  exact core10 (g.valR s u 0) (g.valR s u 6) (g.valR s u 7) (g.valR s u 48) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 59) (g.valR s u 115) _ _ _ (Graph.row wf s u 0 50 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 1 51 (.bin .mul 48 50) rfl rfl) (Graph.row wf s u 2 52 (.bin .sub 51 0) rfl rfl) (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 9 59 (.ite .gt 55 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 9 59 (.ite .gt 55 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 65 115 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 6 ⟨.ge, 6, 115⟩ rfl) (h.get 8 ⟨.ge, 7, 115⟩ rfl) (h.get 30 ⟨.ge, 48, 115⟩ rfl) rfl rfl rfl

theorem core11 (s4 u1 x52 x53 x54 x55 x60 x75 x76 x81 x101 x102 y0 y1 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex60a : x53 < x55 → x60 = x53)
    (ex60b : x55 ≤ x53 → x60 = s4)
    (ex75 : x75 = (s4 * u1))
    (ex76a : x53 < x55 → x76 = x75)
    (ex76b : x55 ≤ x53 → x76 = x53)
    (ex81 : x81 = (x54 - u1))
    (ex101 : x101 = (s4 * x81))
    (ex102a : x53 < x55 → x102 = x101)
    (ex102b : x55 ≤ x53 → x102 = x53)
    (ey0 : y0 = (x60 + x76))
    (ey1 : y1 = (x102 + y0))
    : y1 = s4 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h15 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h16 : (0:ℝ) ≤ 0 := by norm_num
    have h17 : x55 ≤ x53 := by linear_combination h16 + h15 - ex53
    have h18 : x76 = 0 := by linear_combination (ex76b h17) + ex53
    have h19 : x102 = 0 := by linear_combination (ex102b h17) + ex53
    have h20 : y0 = s4 := by linear_combination ey0 + (ex60b h17) + h18
    have h21 : y1 = s4 := by linear_combination ey1 + h19 + h20
    exact h21
  · have h15 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h16 : (0:ℝ) < 1 := by norm_num
    have h17 : x53 < x55 := by linear_combination h16 + ex53 - h15
    have h18 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h19 : x101 = s4 - s4*u1 := by linear_combination ex101 + (s4)*h18
    have h20 : x60 = 0 := by linear_combination (ex60a h17) + ex53
    have h21 : x76 = s4*u1 := by linear_combination (ex76a h17) + ex75
    have h22 : x102 = s4 - s4*u1 := by linear_combination (ex102a h17) + h19
    have h23 : y0 = s4*u1 := by linear_combination ey0 + h20 + h21
    have h24 : y1 = s4 := by linear_combination ey1 + h22 + h23
    exact h24

/-- mass balance -/
def Fact11 (s u n : Nat → ℝ) : Prop := ((n 34) + ((n 4) + (n 19))) = (s 4)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 4 rfl)]
  exact core11 (g.valR s u 4) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 60) (g.valR s u 75) (g.valR s u 76) (g.valR s u 81) (g.valR s u 101) (g.valR s u 102) _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 10 60 (.ite .gt 55 53 53 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 10 60 (.ite .gt 55 53 53 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 25 75 (.bin .mul 4 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 51 101 (.bin .mul 4 81) rfl rfl) (fun h => ite_yes (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) (not_lt.2 h)) rfl rfl

theorem core12 (s4 u1 x52 x53 x54 x55 x58 x75 x76 x81 x101 x102 y0 y1 y2 y3 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex58 : x58 = (x54 + x55))
    (ex75 : x75 = (s4 * u1))
    (ex76a : x53 < x55 → x76 = x75)
    (ex76b : x55 ≤ x53 → x76 = x53)
    (ex81 : x81 = (x54 - u1))
    (ex101 : x101 = (s4 * x81))
    (ex102a : x53 < x55 → x102 = x101)
    (ex102b : x55 ≤ x53 → x102 = x53)
    (ey0 : y0 = (x76 + x102))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (x58 - y1))
    (ey3 : y3 = (s4 * y2))
    : y0 = y3 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h15 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h16 : (0:ℝ) ≤ 0 := by norm_num
    have h17 : x55 ≤ x53 := by linear_combination h16 + h15 - ex53
    have h18 : x58 = 1 := by linear_combination ex58 + ex54 + h15
    have h19 : x76 = 0 := by linear_combination (ex76b h17) + ex53
    have h20 : x102 = 0 := by linear_combination (ex102b h17) + ex53
    have h21 : y0 = 0 := by linear_combination ey0 + h19 + h20
    have h22 : y2 = 0 := by linear_combination ey2 + h18 - ey1
    have h23 : y3 = 0 := by linear_combination ey3 + (s4)*h22
    have h24 : y0 = y3 := by linear_combination h21 - h23
    exact h24
  · have h15 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h16 : (0:ℝ) < 1 := by norm_num
    have h17 : x53 < x55 := by linear_combination h16 + ex53 - h15
    have h18 : x58 = 2 := by linear_combination ex58 + ex54 + h15
    have h19 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h20 : x101 = s4 - s4*u1 := by linear_combination ex101 + (s4)*h19
    have h21 : x76 = s4*u1 := by linear_combination (ex76a h17) + ex75
    have h22 : x102 = s4 - s4*u1 := by linear_combination (ex102a h17) + h20
    have h23 : y0 = s4 := by linear_combination ey0 + h21 + h22
    have h24 : y2 = 1 := by linear_combination ey2 + h18 - ey1
    have h25 : y3 = s4 := by linear_combination ey3 + (s4)*h24
    have h26 : y0 = y3 := by linear_combination h23 - h25
    exact h26

/-- child mass -/
def Fact12 (s u n : Nat → ℝ) : Prop := ((n 19) + (n 34)) = ((s 4) * ((n 2) - (1:ℝ)))

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.state wf s u 4 rfl)]
  exact core12 (g.valR s u 4) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 58) (g.valR s u 75) (g.valR s u 76) (g.valR s u 81) (g.valR s u 101) (g.valR s u 102) _ (1:ℝ) _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 8 58 (.bin .add 54 55) rfl rfl) (Graph.row wf s u 25 75 (.bin .mul 4 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 51 101 (.bin .mul 4 81) rfl rfl) (fun h => ite_yes (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) (not_lt.2 h)) rfl (by norm_num) rfl rfl

theorem core13 (s4 u1 x52 x53 x54 x55 x75 x76 x81 x101 x102 y0 y1 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex75 : x75 = (s4 * u1))
    (ex76a : x53 < x55 → x76 = x75)
    (ex76b : x55 ≤ x53 → x76 = x53)
    (ex81 : x81 = (x54 - u1))
    (ex101 : x101 = (s4 * x81))
    (ex102a : x53 < x55 → x102 = x101)
    (ex102b : x55 ≤ x53 → x102 = x53)
    (ey0 : y0 = (x76 + x102))
    (ey1 : y1 = (u1 * y0))
    : x76 = y1 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h15 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h16 : (0:ℝ) ≤ 0 := by norm_num
    have h17 : x55 ≤ x53 := by linear_combination h16 + h15 - ex53
    have h18 : x76 = 0 := by linear_combination (ex76b h17) + ex53
    have h19 : x102 = 0 := by linear_combination (ex102b h17) + ex53
    have h20 : y0 = 0 := by linear_combination ey0 + h18 + h19
    have h21 : y1 = 0 := by linear_combination ey1 + (u1)*h20
    have h22 : x76 = y1 := by linear_combination h18 - h21
    exact h22
  · have h15 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h16 : (0:ℝ) < 1 := by norm_num
    have h17 : x53 < x55 := by linear_combination h16 + ex53 - h15
    have h18 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h19 : x101 = s4 - s4*u1 := by linear_combination ex101 + (s4)*h18
    have h20 : x76 = s4*u1 := by linear_combination (ex76a h17) + ex75
    have h21 : x102 = s4 - s4*u1 := by linear_combination (ex102a h17) + h19
    have h22 : y0 = s4 := by linear_combination ey0 + h20 + h21
    have h23 : y1 = s4*u1 := by linear_combination ey1 + (u1)*h22
    have h24 : x76 = y1 := by linear_combination h20 - h23
    exact h24

/-- left mass share -/
def Fact13 (s u n : Nat → ℝ) : Prop := (n 19) = ((u 1) * ((n 19) + (n 34)))

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  rw [← (Graph.input wf s u 1 49 rfl rfl)]
  exact core13 (g.valR s u 4) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 75) (g.valR s u 76) (g.valR s u 81) (g.valR s u 101) (g.valR s u 102) _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 25 75 (.bin .mul 4 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 51 101 (.bin .mul 4 81) rfl rfl) (fun h => ite_yes (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) (not_lt.2 h)) rfl rfl

theorem core14 (s5 u1 x52 x53 x54 x55 x61 x77 x78 x81 x103 x104 y0 y1 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex61a : x53 < x55 → x61 = x53)
    (ex61b : x55 ≤ x53 → x61 = s5)
    (ex77 : x77 = (s5 * u1))
    (ex78a : x53 < x55 → x78 = x77)
    (ex78b : x55 ≤ x53 → x78 = x53)
    (ex81 : x81 = (x54 - u1))
    (ex103 : x103 = (s5 * x81))
    (ex104a : x53 < x55 → x104 = x103)
    (ex104b : x55 ≤ x53 → x104 = x53)
    (ey0 : y0 = (x61 + x78))
    (ey1 : y1 = (x104 + y0))
    : y1 = s5 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h15 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h16 : (0:ℝ) ≤ 0 := by norm_num
    have h17 : x55 ≤ x53 := by linear_combination h16 + h15 - ex53
    have h18 : x78 = 0 := by linear_combination (ex78b h17) + ex53
    have h19 : x104 = 0 := by linear_combination (ex104b h17) + ex53
    have h20 : y0 = s5 := by linear_combination ey0 + (ex61b h17) + h18
    have h21 : y1 = s5 := by linear_combination ey1 + h19 + h20
    exact h21
  · have h15 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h16 : (0:ℝ) < 1 := by norm_num
    have h17 : x53 < x55 := by linear_combination h16 + ex53 - h15
    have h18 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h19 : x103 = s5 - s5*u1 := by linear_combination ex103 + (s5)*h18
    have h20 : x61 = 0 := by linear_combination (ex61a h17) + ex53
    have h21 : x78 = s5*u1 := by linear_combination (ex78a h17) + ex77
    have h22 : x104 = s5 - s5*u1 := by linear_combination (ex104a h17) + h19
    have h23 : y0 = s5*u1 := by linear_combination ey0 + h20 + h21
    have h24 : y1 = s5 := by linear_combination ey1 + h22 + h23
    exact h24

/-- length balance -/
def Fact14 (s u n : Nat → ℝ) : Prop := ((n 35) + ((n 5) + (n 20))) = (s 5)

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  rw [← (Graph.state wf s u 5 rfl)]
  exact core14 (g.valR s u 5) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 61) (g.valR s u 77) (g.valR s u 78) (g.valR s u 81) (g.valR s u 103) (g.valR s u 104) _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 11 61 (.ite .gt 55 53 53 5) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 11 61 (.ite .gt 55 53 53 5) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 77 (.bin .mul 5 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 78 (.ite .gt 55 53 77 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 78 (.ite .gt 55 53 77 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 53 103 (.bin .mul 5 81) rfl rfl) (fun h => ite_yes (Graph.row wf s u 54 104 (.ite .gt 55 53 103 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 54 104 (.ite .gt 55 53 103 53) rfl rfl) (not_lt.2 h)) rfl rfl

theorem core15 (s5 u1 x52 x53 x54 x55 x58 x77 x78 x81 x103 x104 y0 y1 y2 y3 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex58 : x58 = (x54 + x55))
    (ex77 : x77 = (s5 * u1))
    (ex78a : x53 < x55 → x78 = x77)
    (ex78b : x55 ≤ x53 → x78 = x53)
    (ex81 : x81 = (x54 - u1))
    (ex103 : x103 = (s5 * x81))
    (ex104a : x53 < x55 → x104 = x103)
    (ex104b : x55 ≤ x53 → x104 = x53)
    (ey0 : y0 = (x78 + x104))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (x58 - y1))
    (ey3 : y3 = (s5 * y2))
    : y0 = y3 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h15 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h16 : (0:ℝ) ≤ 0 := by norm_num
    have h17 : x55 ≤ x53 := by linear_combination h16 + h15 - ex53
    have h18 : x58 = 1 := by linear_combination ex58 + ex54 + h15
    have h19 : x78 = 0 := by linear_combination (ex78b h17) + ex53
    have h20 : x104 = 0 := by linear_combination (ex104b h17) + ex53
    have h21 : y0 = 0 := by linear_combination ey0 + h19 + h20
    have h22 : y2 = 0 := by linear_combination ey2 + h18 - ey1
    have h23 : y3 = 0 := by linear_combination ey3 + (s5)*h22
    have h24 : y0 = y3 := by linear_combination h21 - h23
    exact h24
  · have h15 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h16 : (0:ℝ) < 1 := by norm_num
    have h17 : x53 < x55 := by linear_combination h16 + ex53 - h15
    have h18 : x58 = 2 := by linear_combination ex58 + ex54 + h15
    have h19 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h20 : x103 = s5 - s5*u1 := by linear_combination ex103 + (s5)*h19
    have h21 : x78 = s5*u1 := by linear_combination (ex78a h17) + ex77
    have h22 : x104 = s5 - s5*u1 := by linear_combination (ex104a h17) + h20
    have h23 : y0 = s5 := by linear_combination ey0 + h21 + h22
    have h24 : y2 = 1 := by linear_combination ey2 + h18 - ey1
    have h25 : y3 = s5 := by linear_combination ey3 + (s5)*h24
    have h26 : y0 = y3 := by linear_combination h23 - h25
    exact h26

/-- child length -/
def Fact15 (s u n : Nat → ℝ) : Prop := ((n 20) + (n 35)) = ((s 5) * ((n 2) - (1:ℝ)))

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  rw [← (Graph.state wf s u 5 rfl)]
  exact core15 (g.valR s u 5) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 58) (g.valR s u 77) (g.valR s u 78) (g.valR s u 81) (g.valR s u 103) (g.valR s u 104) _ (1:ℝ) _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 8 58 (.bin .add 54 55) rfl rfl) (Graph.row wf s u 27 77 (.bin .mul 5 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 78 (.ite .gt 55 53 77 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 78 (.ite .gt 55 53 77 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 53 103 (.bin .mul 5 81) rfl rfl) (fun h => ite_yes (Graph.row wf s u 54 104 (.ite .gt 55 53 103 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 54 104 (.ite .gt 55 53 103 53) rfl rfl) (not_lt.2 h)) rfl (by norm_num) rfl rfl

theorem core16 (s5 u1 x52 x53 x54 x55 x77 x78 x81 x103 x104 y0 y1 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex77 : x77 = (s5 * u1))
    (ex78a : x53 < x55 → x78 = x77)
    (ex78b : x55 ≤ x53 → x78 = x53)
    (ex81 : x81 = (x54 - u1))
    (ex103 : x103 = (s5 * x81))
    (ex104a : x53 < x55 → x104 = x103)
    (ex104b : x55 ≤ x53 → x104 = x53)
    (ey0 : y0 = (x78 + x104))
    (ey1 : y1 = (u1 * y0))
    : x78 = y1 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h15 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h16 : (0:ℝ) ≤ 0 := by norm_num
    have h17 : x55 ≤ x53 := by linear_combination h16 + h15 - ex53
    have h18 : x78 = 0 := by linear_combination (ex78b h17) + ex53
    have h19 : x104 = 0 := by linear_combination (ex104b h17) + ex53
    have h20 : y0 = 0 := by linear_combination ey0 + h18 + h19
    have h21 : y1 = 0 := by linear_combination ey1 + (u1)*h20
    have h22 : x78 = y1 := by linear_combination h18 - h21
    exact h22
  · have h15 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h16 : (0:ℝ) < 1 := by norm_num
    have h17 : x53 < x55 := by linear_combination h16 + ex53 - h15
    have h18 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h19 : x103 = s5 - s5*u1 := by linear_combination ex103 + (s5)*h18
    have h20 : x78 = s5*u1 := by linear_combination (ex78a h17) + ex77
    have h21 : x104 = s5 - s5*u1 := by linear_combination (ex104a h17) + h19
    have h22 : y0 = s5 := by linear_combination ey0 + h20 + h21
    have h23 : y1 = s5*u1 := by linear_combination ey1 + (u1)*h22
    have h24 : x78 = y1 := by linear_combination h20 - h23
    exact h24

/-- left length share -/
def Fact16 (s u n : Nat → ℝ) : Prop := (n 20) = ((u 1) * ((n 20) + (n 35)))

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  rw [← (Graph.input wf s u 1 49 rfl rfl)]
  exact core16 (g.valR s u 5) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 77) (g.valR s u 78) (g.valR s u 81) (g.valR s u 103) (g.valR s u 104) _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 77 (.bin .mul 5 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 78 (.ite .gt 55 53 77 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 78 (.ite .gt 55 53 77 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 53 103 (.bin .mul 5 81) rfl rfl) (fun h => ite_yes (Graph.row wf s u 54 104 (.ite .gt 55 53 103 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 54 104 (.ite .gt 55 53 103 53) rfl rfl) (not_lt.2 h)) rfl rfl

theorem core17 (s5 s8 u1 x52 x53 x54 x55 x77 x78 x81 x82 x83 x84 x85 x86 x87 x103 x104 x105 x106 x107 y0 y1 y2 y3 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex77 : x77 = (s5 * u1))
    (ex78a : x53 < x55 → x78 = x77)
    (ex78b : x55 ≤ x53 → x78 = x53)
    (ex81 : x81 = (x54 - u1))
    (ex82 : x82 = (-x81))
    (ex83 : x83 = (s5 * x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex85 : x85 = (x83 * x84))
    (ex86 : x86 = (s8 + x85))
    (ex87a : x53 < x55 → x87 = x86)
    (ex87b : x55 ≤ x53 → x87 = x53)
    (ex103 : x103 = (s5 * x81))
    (ex104a : x53 < x55 → x104 = x103)
    (ex104b : x55 ≤ x53 → x104 = x53)
    (ex105 : x105 = (x77 * x84))
    (ex106 : x106 = (s8 + x105))
    (ex107a : x53 < x55 → x107 = x106)
    (ex107b : x55 ≤ x53 → x107 = x53)
    (ey0 : y0 = (x107 - x87))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (x78 + x104))
    : y2 = y3 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h17 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h18 : (0:ℝ) ≤ 0 := by norm_num
    have h19 : x55 ≤ x53 := by linear_combination h18 + h17 - ex53
    have h20 : x78 = 0 := by linear_combination (ex78b h19) + ex53
    have h21 : x87 = 0 := by linear_combination (ex87b h19) + ex53
    have h22 : x104 = 0 := by linear_combination (ex104b h19) + ex53
    have h23 : x107 = 0 := by linear_combination (ex107b h19) + ex53
    have h24 : y0 = 0 := by linear_combination ey0 + h23 - h21
    have h25 : y2 = 0 := by linear_combination ey2 + (y1)*h24 + (0)*ey1
    have h26 : y3 = 0 := by linear_combination ey3 + h20 + h22
    have h27 : y2 = y3 := by linear_combination h25 - h26
    exact h27
  · have h17 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h18 : (0:ℝ) < 1 := by norm_num
    have h19 : x53 < x55 := by linear_combination h18 + ex53 - h17
    have h20 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h21 : x82 = -1 + u1 := by linear_combination ex82 - h20
    have h22 : x83 = -s5 + s5*u1 := by linear_combination ex83 + (s5)*h21
    have h23 : x85 = -1/2*s5 + 1/2*s5*u1 := by linear_combination ex85 + (x84)*h22 + (-s5 + s5*u1)*ex84
    have h24 : x86 = -1/2*s5 + 1/2*s5*u1 + s8 := by linear_combination ex86 + h23
    have h25 : x103 = s5 - s5*u1 := by linear_combination ex103 + (s5)*h20
    have h26 : x105 = 1/2*s5*u1 := by linear_combination ex105 + (x84)*ex77 + (s5*u1)*ex84
    have h27 : x106 = 1/2*s5*u1 + s8 := by linear_combination ex106 + h26
    have h28 : x107 = 1/2*s5*u1 + s8 := by linear_combination (ex107a h19) + h27
    have h29 : x87 = -1/2*s5 + 1/2*s5*u1 + s8 := by linear_combination (ex87a h19) + h24
    have h30 : y0 = 1/2*s5 := by linear_combination ey0 + h28 - h29
    have h31 : x78 = s5*u1 := by linear_combination (ex78a h19) + ex77
    have h32 : x104 = s5 - s5*u1 := by linear_combination (ex104a h19) + h25
    have h33 : y2 = s5 := by linear_combination ey2 + (y1)*h30 + (1/2*s5)*ey1
    have h34 : y3 = s5 := by linear_combination ey3 + h31 + h32
    have h35 : y2 = y3 := by linear_combination h33 - h34
    exact h35

/-- matching cut faces -/
def Fact17 (s u n : Nat → ℝ) : Prop := (((n 38) - (n 23)) * (2:ℝ)) = ((n 20) + (n 35))

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  exact core17 (g.valR s u 5) (g.valR s u 8) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 77) (g.valR s u 78) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) _ (2:ℝ) _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 77 (.bin .mul 5 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 78 (.ite .gt 55 53 77 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 78 (.ite .gt 55 53 77 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 32 82 (.una .neg 81) rfl rfl) (Graph.row wf s u 33 83 (.bin .mul 5 82) rfl rfl) (Graph.row wf s u 34 84 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 85 (.bin .mul 83 84) rfl rfl) (Graph.row wf s u 36 86 (.bin .add 8 85) rfl rfl) (fun h => ite_yes (Graph.row wf s u 37 87 (.ite .gt 55 53 86 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 37 87 (.ite .gt 55 53 86 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 53 103 (.bin .mul 5 81) rfl rfl) (fun h => ite_yes (Graph.row wf s u 54 104 (.ite .gt 55 53 103 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 54 104 (.ite .gt 55 53 103 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 55 105 (.bin .mul 77 84) rfl rfl) (Graph.row wf s u 56 106 (.bin .add 8 105) rfl rfl) (fun h => ite_yes (Graph.row wf s u 57 107 (.ite .gt 55 53 106 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 57 107 (.ite .gt 55 53 106 53) rfl rfl) (not_lt.2 h)) rfl (by norm_num) rfl rfl

theorem core18 (s5 s8 s12 s16 u1 x52 x53 x54 x55 x77 x81 x82 x83 x84 x85 x86 x87 x91 x92 x93 x105 x106 x107 x108 x109 x110 y0 y1 y2 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex77 : x77 = (s5 * u1))
    (ex81 : x81 = (x54 - u1))
    (ex82 : x82 = (-x81))
    (ex83 : x83 = (s5 * x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex85 : x85 = (x83 * x84))
    (ex86 : x86 = (s8 + x85))
    (ex87a : x53 < x55 → x87 = x86)
    (ex87b : x55 ≤ x53 → x87 = x53)
    (ex91 : x91 = (s16 * x85))
    (ex92 : x92 = (s12 + x91))
    (ex93a : x53 < x55 → x93 = x92)
    (ex93b : x55 ≤ x53 → x93 = x53)
    (ex105 : x105 = (x77 * x84))
    (ex106 : x106 = (s8 + x105))
    (ex107a : x53 < x55 → x107 = x106)
    (ex107b : x55 ≤ x53 → x107 = x53)
    (ex108 : x108 = (s16 * x105))
    (ex109 : x109 = (s12 + x108))
    (ex110a : x53 < x55 → x110 = x109)
    (ex110b : x55 ≤ x53 → x110 = x53)
    (ey0 : y0 = (x110 - x93))
    (ey1 : y1 = (x107 - x87))
    (ey2 : y2 = (s16 * y1))
    : y0 = y2 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h21 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h22 : (0:ℝ) ≤ 0 := by norm_num
    have h23 : x55 ≤ x53 := by linear_combination h22 + h21 - ex53
    have h24 : x87 = 0 := by linear_combination (ex87b h23) + ex53
    have h25 : x93 = 0 := by linear_combination (ex93b h23) + ex53
    have h26 : x107 = 0 := by linear_combination (ex107b h23) + ex53
    have h27 : x110 = 0 := by linear_combination (ex110b h23) + ex53
    have h28 : y0 = 0 := by linear_combination ey0 + h27 - h25
    have h29 : y1 = 0 := by linear_combination ey1 + h26 - h24
    have h30 : y2 = 0 := by linear_combination ey2 + (s16)*h29
    have h31 : y0 = y2 := by linear_combination h28 - h30
    exact h31
  · have h21 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h22 : (0:ℝ) < 1 := by norm_num
    have h23 : x53 < x55 := by linear_combination h22 + ex53 - h21
    have h24 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h25 : x82 = -1 + u1 := by linear_combination ex82 - h24
    have h26 : x83 = -s5 + s5*u1 := by linear_combination ex83 + (s5)*h25
    have h27 : x85 = -1/2*s5 + 1/2*s5*u1 := by linear_combination ex85 + (x84)*h26 + (-s5 + s5*u1)*ex84
    have h28 : x86 = -1/2*s5 + 1/2*s5*u1 + s8 := by linear_combination ex86 + h27
    have h29 : x91 = -1/2*s16*s5 + 1/2*s16*s5*u1 := by linear_combination ex91 + (s16)*h27
    have h30 : x92 = s12 - 1/2*s16*s5 + 1/2*s16*s5*u1 := by linear_combination ex92 + h29
    have h31 : x105 = 1/2*s5*u1 := by linear_combination ex105 + (x84)*ex77 + (s5*u1)*ex84
    have h32 : x106 = 1/2*s5*u1 + s8 := by linear_combination ex106 + h31
    have h33 : x108 = 1/2*s16*s5*u1 := by linear_combination ex108 + (s16)*h31
    have h34 : x109 = s12 + 1/2*s16*s5*u1 := by linear_combination ex109 + h33
    have h35 : x107 = 1/2*s5*u1 + s8 := by linear_combination (ex107a h23) + h32
    have h36 : x87 = -1/2*s5 + 1/2*s5*u1 + s8 := by linear_combination (ex87a h23) + h28
    have h37 : y1 = 1/2*s5 := by linear_combination ey1 + h35 - h36
    have h38 : x93 = s12 - 1/2*s16*s5 + 1/2*s16*s5*u1 := by linear_combination (ex93a h23) + h30
    have h39 : x110 = s12 + 1/2*s16*s5*u1 := by linear_combination (ex110a h23) + h34
    have h40 : y0 = 1/2*s16*s5 := by linear_combination ey0 + h39 - h38
    have h41 : y2 = 1/2*s16*s5 := by linear_combination ey2 + (s16)*h37
    have h42 : y0 = y2 := by linear_combination h40 - h41
    exact h42

/-- rigid y velocity difference -/
def Fact18 (s u n : Nat → ℝ) : Prop := ((n 42) - (n 27)) = ((s 16) * ((n 38) - (n 23)))

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.state wf s u 16 rfl)]
  exact core18 (g.valR s u 5) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 77) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) _ _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 77 (.bin .mul 5 49) rfl rfl) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 32 82 (.una .neg 81) rfl rfl) (Graph.row wf s u 33 83 (.bin .mul 5 82) rfl rfl) (Graph.row wf s u 34 84 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 85 (.bin .mul 83 84) rfl rfl) (Graph.row wf s u 36 86 (.bin .add 8 85) rfl rfl) (fun h => ite_yes (Graph.row wf s u 37 87 (.ite .gt 55 53 86 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 37 87 (.ite .gt 55 53 86 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 41 91 (.bin .mul 16 85) rfl rfl) (Graph.row wf s u 42 92 (.bin .add 12 91) rfl rfl) (fun h => ite_yes (Graph.row wf s u 43 93 (.ite .gt 55 53 92 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 43 93 (.ite .gt 55 53 92 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 55 105 (.bin .mul 77 84) rfl rfl) (Graph.row wf s u 56 106 (.bin .add 8 105) rfl rfl) (fun h => ite_yes (Graph.row wf s u 57 107 (.ite .gt 55 53 106 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 57 107 (.ite .gt 55 53 106 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 58 108 (.bin .mul 16 105) rfl rfl) (Graph.row wf s u 59 109 (.bin .add 12 108) rfl rfl) (fun h => ite_yes (Graph.row wf s u 60 110 (.ite .gt 55 53 109 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 60 110 (.ite .gt 55 53 109 53) rfl rfl) (not_lt.2 h)) rfl rfl rfl

theorem core19 (s5 s8 s13 s15 u1 x52 x53 x54 x55 x77 x81 x82 x83 x84 x85 x86 x87 x94 x95 x96 x105 x106 x107 x111 x112 x113 y0 y1 y2 y3 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex77 : x77 = (s5 * u1))
    (ex81 : x81 = (x54 - u1))
    (ex82 : x82 = (-x81))
    (ex83 : x83 = (s5 * x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex85 : x85 = (x83 * x84))
    (ex86 : x86 = (s8 + x85))
    (ex87a : x53 < x55 → x87 = x86)
    (ex87b : x55 ≤ x53 → x87 = x53)
    (ex94 : x94 = (s15 * x85))
    (ex95 : x95 = (s13 - x94))
    (ex96a : x53 < x55 → x96 = x95)
    (ex96b : x55 ≤ x53 → x96 = x53)
    (ex105 : x105 = (x77 * x84))
    (ex106 : x106 = (s8 + x105))
    (ex107a : x53 < x55 → x107 = x106)
    (ex107b : x55 ≤ x53 → x107 = x53)
    (ex111 : x111 = (s15 * x105))
    (ex112 : x112 = (s13 - x111))
    (ex113a : x53 < x55 → x113 = x112)
    (ex113b : x55 ≤ x53 → x113 = x53)
    (ey0 : y0 = (x113 - x96))
    (ey1 : y1 = (x107 - x87))
    (ey2 : y2 = (-s15))
    (ey3 : y3 = (y1 * y2))
    : y0 = y3 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h21 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h22 : (0:ℝ) ≤ 0 := by norm_num
    have h23 : x55 ≤ x53 := by linear_combination h22 + h21 - ex53
    have h24 : x87 = 0 := by linear_combination (ex87b h23) + ex53
    have h25 : x96 = 0 := by linear_combination (ex96b h23) + ex53
    have h26 : x107 = 0 := by linear_combination (ex107b h23) + ex53
    have h27 : x113 = 0 := by linear_combination (ex113b h23) + ex53
    have h28 : y0 = 0 := by linear_combination ey0 + h27 - h25
    have h29 : y1 = 0 := by linear_combination ey1 + h26 - h24
    have h30 : y3 = 0 := by linear_combination ey3 + (y2)*h29 + (0)*ey2
    have h31 : y0 = y3 := by linear_combination h28 - h30
    exact h31
  · have h21 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h22 : (0:ℝ) < 1 := by norm_num
    have h23 : x53 < x55 := by linear_combination h22 + ex53 - h21
    have h24 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h25 : x82 = -1 + u1 := by linear_combination ex82 - h24
    have h26 : x83 = -s5 + s5*u1 := by linear_combination ex83 + (s5)*h25
    have h27 : x85 = -1/2*s5 + 1/2*s5*u1 := by linear_combination ex85 + (x84)*h26 + (-s5 + s5*u1)*ex84
    have h28 : x86 = -1/2*s5 + 1/2*s5*u1 + s8 := by linear_combination ex86 + h27
    have h29 : x94 = -1/2*s15*s5 + 1/2*s15*s5*u1 := by linear_combination ex94 + (s15)*h27
    have h30 : x95 = s13 + 1/2*s15*s5 - 1/2*s15*s5*u1 := by linear_combination ex95 - h29
    have h31 : x105 = 1/2*s5*u1 := by linear_combination ex105 + (x84)*ex77 + (s5*u1)*ex84
    have h32 : x106 = 1/2*s5*u1 + s8 := by linear_combination ex106 + h31
    have h33 : x111 = 1/2*s15*s5*u1 := by linear_combination ex111 + (s15)*h31
    have h34 : x112 = s13 - 1/2*s15*s5*u1 := by linear_combination ex112 - h33
    have h35 : x107 = 1/2*s5*u1 + s8 := by linear_combination (ex107a h23) + h32
    have h36 : x87 = -1/2*s5 + 1/2*s5*u1 + s8 := by linear_combination (ex87a h23) + h28
    have h37 : y1 = 1/2*s5 := by linear_combination ey1 + h35 - h36
    have h38 : x96 = s13 + 1/2*s15*s5 - 1/2*s15*s5*u1 := by linear_combination (ex96a h23) + h30
    have h39 : x113 = s13 - 1/2*s15*s5*u1 := by linear_combination (ex113a h23) + h34
    have h40 : y0 = -1/2*s15*s5 := by linear_combination ey0 + h39 - h38
    have h41 : y3 = -1/2*s15*s5 := by linear_combination ey3 + (y2)*h37 + (1/2*s5)*ey2
    have h42 : y0 = y3 := by linear_combination h40 - h41
    exact h42

/-- rigid z velocity difference -/
def Fact19 (s u n : Nat → ℝ) : Prop := ((n 43) - (n 28)) = (((n 38) - (n 23)) * (-(s 15)))

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  rw [← (Graph.state wf s u 15 rfl)]
  exact core19 (g.valR s u 5) (g.valR s u 8) (g.valR s u 13) (g.valR s u 15) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 77) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) _ _ _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 77 (.bin .mul 5 49) rfl rfl) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 32 82 (.una .neg 81) rfl rfl) (Graph.row wf s u 33 83 (.bin .mul 5 82) rfl rfl) (Graph.row wf s u 34 84 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 85 (.bin .mul 83 84) rfl rfl) (Graph.row wf s u 36 86 (.bin .add 8 85) rfl rfl) (fun h => ite_yes (Graph.row wf s u 37 87 (.ite .gt 55 53 86 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 37 87 (.ite .gt 55 53 86 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 44 94 (.bin .mul 15 85) rfl rfl) (Graph.row wf s u 45 95 (.bin .sub 13 94) rfl rfl) (fun h => ite_yes (Graph.row wf s u 46 96 (.ite .gt 55 53 95 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 46 96 (.ite .gt 55 53 95 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 55 105 (.bin .mul 77 84) rfl rfl) (Graph.row wf s u 56 106 (.bin .add 8 105) rfl rfl) (fun h => ite_yes (Graph.row wf s u 57 107 (.ite .gt 55 53 106 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 57 107 (.ite .gt 55 53 106 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 61 111 (.bin .mul 15 105) rfl rfl) (Graph.row wf s u 62 112 (.bin .sub 13 111) rfl rfl) (fun h => ite_yes (Graph.row wf s u 63 113 (.ite .gt 55 53 112 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 63 113 (.ite .gt 55 53 112 53) rfl rfl) (not_lt.2 h)) rfl rfl rfl rfl

theorem core20 (s4 s5 s8 u1 x52 x53 x54 x55 x60 x64 x75 x76 x77 x81 x82 x83 x84 x85 x86 x87 x101 x102 x105 x106 x107 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex60a : x53 < x55 → x60 = x53)
    (ex60b : x55 ≤ x53 → x60 = s4)
    (ex64a : x53 < x55 → x64 = x53)
    (ex64b : x55 ≤ x53 → x64 = s8)
    (ex75 : x75 = (s4 * u1))
    (ex76a : x53 < x55 → x76 = x75)
    (ex76b : x55 ≤ x53 → x76 = x53)
    (ex77 : x77 = (s5 * u1))
    (ex81 : x81 = (x54 - u1))
    (ex82 : x82 = (-x81))
    (ex83 : x83 = (s5 * x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex85 : x85 = (x83 * x84))
    (ex86 : x86 = (s8 + x85))
    (ex87a : x53 < x55 → x87 = x86)
    (ex87b : x55 ≤ x53 → x87 = x53)
    (ex101 : x101 = (s4 * x81))
    (ex102a : x53 < x55 → x102 = x101)
    (ex102b : x55 ≤ x53 → x102 = x53)
    (ex105 : x105 = (x77 * x84))
    (ex106 : x106 = (s8 + x105))
    (ex107a : x53 < x55 → x107 = x106)
    (ex107b : x55 ≤ x53 → x107 = x53)
    (ey0 : y0 = (x60 * x64))
    (ey1 : y1 = (x76 * x87))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x102 * x107))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s4 * s8))
    : y4 = y5 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h19 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h20 : (0:ℝ) ≤ 0 := by norm_num
    have h21 : x55 ≤ x53 := by linear_combination h20 + h19 - ex53
    have h22 : x76 = 0 := by linear_combination (ex76b h21) + ex53
    have h23 : x87 = 0 := by linear_combination (ex87b h21) + ex53
    have h24 : x102 = 0 := by linear_combination (ex102b h21) + ex53
    have h25 : x107 = 0 := by linear_combination (ex107b h21) + ex53
    have h26 : y0 = s4*s8 := by linear_combination ey0 + (x64)*(ex60b h21) + (s4)*(ex64b h21)
    have h27 : y1 = 0 := by linear_combination ey1 + (x87)*h22 + (0)*h23
    have h28 : y2 = s4*s8 := by linear_combination ey2 + h26 + h27
    have h29 : y3 = 0 := by linear_combination ey3 + (x107)*h24 + (0)*h25
    have h30 : y4 = s4*s8 := by linear_combination ey4 + h28 + h29
    have h31 : y4 = y5 := by linear_combination h30 - ey5
    exact h31
  · have h19 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h20 : (0:ℝ) < 1 := by norm_num
    have h21 : x53 < x55 := by linear_combination h20 + ex53 - h19
    have h22 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h23 : x82 = -1 + u1 := by linear_combination ex82 - h22
    have h24 : x83 = -s5 + s5*u1 := by linear_combination ex83 + (s5)*h23
    have h25 : x85 = -1/2*s5 + 1/2*s5*u1 := by linear_combination ex85 + (x84)*h24 + (-s5 + s5*u1)*ex84
    have h26 : x86 = -1/2*s5 + 1/2*s5*u1 + s8 := by linear_combination ex86 + h25
    have h27 : x101 = s4 - s4*u1 := by linear_combination ex101 + (s4)*h22
    have h28 : x105 = 1/2*s5*u1 := by linear_combination ex105 + (x84)*ex77 + (s5*u1)*ex84
    have h29 : x106 = 1/2*s5*u1 + s8 := by linear_combination ex106 + h28
    have h30 : x76 = s4*u1 := by linear_combination (ex76a h21) + ex75
    have h31 : x87 = -1/2*s5 + 1/2*s5*u1 + s8 := by linear_combination (ex87a h21) + h26
    have h32 : y1 = -1/2*s4*s5*u1 + 1/2*s4*s5*u1^(2:ℕ) + s4*s8*u1 := by linear_combination ey1 + (x87)*h30 + (s4*u1)*h31
    have h33 : x102 = s4 - s4*u1 := by linear_combination (ex102a h21) + h27
    have h34 : x107 = 1/2*s5*u1 + s8 := by linear_combination (ex107a h21) + h29
    have h35 : y3 = 1/2*s4*s5*u1 - 1/2*s4*s5*u1^(2:ℕ) + s4*s8 - s4*s8*u1 := by linear_combination ey3 + (x107)*h33 + (s4 - s4*u1)*h34
    have h36 : x60 = 0 := by linear_combination (ex60a h21) + ex53
    have h37 : x64 = 0 := by linear_combination (ex64a h21) + ex53
    have h38 : y0 = 0 := by linear_combination ey0 + (x64)*h36 + (0)*h37
    have h39 : y2 = -1/2*s4*s5*u1 + 1/2*s4*s5*u1^(2:ℕ) + s4*s8*u1 := by linear_combination ey2 + h38 + h32
    have h40 : y4 = s4*s8 := by linear_combination ey4 + h39 + h35
    have h41 : y4 = y5 := by linear_combination h40 - ey5
    exact h41

/-- first mass moment along x -/
def Fact20 (s u n : Nat → ℝ) : Prop := ((((n 4) * (n 8)) + ((n 19) * (n 23))) + ((n 34) * (n 38))) = ((s 4) * (s 8))

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 8 rfl)]
  exact core20 (g.valR s u 4) (g.valR s u 5) (g.valR s u 8) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 60) (g.valR s u 64) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 101) (g.valR s u 102) (g.valR s u 105) (g.valR s u 106) (g.valR s u 107) _ _ _ _ _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 10 60 (.ite .gt 55 53 53 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 10 60 (.ite .gt 55 53 53 4) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 14 64 (.ite .gt 55 53 53 8) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 64 (.ite .gt 55 53 53 8) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 25 75 (.bin .mul 4 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 77 (.bin .mul 5 49) rfl rfl) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 32 82 (.una .neg 81) rfl rfl) (Graph.row wf s u 33 83 (.bin .mul 5 82) rfl rfl) (Graph.row wf s u 34 84 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 85 (.bin .mul 83 84) rfl rfl) (Graph.row wf s u 36 86 (.bin .add 8 85) rfl rfl) (fun h => ite_yes (Graph.row wf s u 37 87 (.ite .gt 55 53 86 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 37 87 (.ite .gt 55 53 86 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 51 101 (.bin .mul 4 81) rfl rfl) (fun h => ite_yes (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 55 105 (.bin .mul 77 84) rfl rfl) (Graph.row wf s u 56 106 (.bin .add 8 105) rfl rfl) (fun h => ite_yes (Graph.row wf s u 57 107 (.ite .gt 55 53 106 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 57 107 (.ite .gt 55 53 106 53) rfl rfl) (not_lt.2 h)) rfl rfl rfl rfl rfl rfl

theorem core21 (s4 s11 u1 x52 x53 x54 x55 x60 x67 x75 x76 x81 x90 x101 x102 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex60a : x53 < x55 → x60 = x53)
    (ex60b : x55 ≤ x53 → x60 = s4)
    (ex67a : x53 < x55 → x67 = x53)
    (ex67b : x55 ≤ x53 → x67 = s11)
    (ex75 : x75 = (s4 * u1))
    (ex76a : x53 < x55 → x76 = x75)
    (ex76b : x55 ≤ x53 → x76 = x53)
    (ex81 : x81 = (x54 - u1))
    (ex90a : x53 < x55 → x90 = s11)
    (ex90b : x55 ≤ x53 → x90 = x53)
    (ex101 : x101 = (s4 * x81))
    (ex102a : x53 < x55 → x102 = x101)
    (ex102b : x55 ≤ x53 → x102 = x53)
    (ey0 : y0 = (x60 * x67))
    (ey1 : y1 = (x76 * x90))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x102 * x90))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s4 * s11))
    : y4 = y5 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h17 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h18 : (0:ℝ) ≤ 0 := by norm_num
    have h19 : x55 ≤ x53 := by linear_combination h18 + h17 - ex53
    have h20 : x76 = 0 := by linear_combination (ex76b h19) + ex53
    have h21 : x90 = 0 := by linear_combination (ex90b h19) + ex53
    have h22 : x102 = 0 := by linear_combination (ex102b h19) + ex53
    have h23 : y0 = s11*s4 := by linear_combination ey0 + (x67)*(ex60b h19) + (s4)*(ex67b h19)
    have h24 : y1 = 0 := by linear_combination ey1 + (x90)*h20 + (0)*h21
    have h25 : y2 = s11*s4 := by linear_combination ey2 + h23 + h24
    have h26 : y3 = 0 := by linear_combination ey3 + (x90)*h22 + (0)*h21
    have h27 : y4 = s11*s4 := by linear_combination ey4 + h25 + h26
    have h28 : y4 = y5 := by linear_combination h27 - ey5
    exact h28
  · have h17 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h18 : (0:ℝ) < 1 := by norm_num
    have h19 : x53 < x55 := by linear_combination h18 + ex53 - h17
    have h20 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h21 : x101 = s4 - s4*u1 := by linear_combination ex101 + (s4)*h20
    have h22 : x76 = s4*u1 := by linear_combination (ex76a h19) + ex75
    have h23 : y1 = s11*s4*u1 := by linear_combination ey1 + (x90)*h22 + (s4*u1)*(ex90a h19)
    have h24 : x102 = s4 - s4*u1 := by linear_combination (ex102a h19) + h21
    have h25 : y3 = s11*s4 - s11*s4*u1 := by linear_combination ey3 + (x90)*h24 + (s4 - s4*u1)*(ex90a h19)
    have h26 : x60 = 0 := by linear_combination (ex60a h19) + ex53
    have h27 : x67 = 0 := by linear_combination (ex67a h19) + ex53
    have h28 : y0 = 0 := by linear_combination ey0 + (x67)*h26 + (0)*h27
    have h29 : y2 = s11*s4*u1 := by linear_combination ey2 + h28 + h23
    have h30 : y4 = s11*s4 := by linear_combination ey4 + h29 + h25
    have h31 : y4 = y5 := by linear_combination h30 - ey5
    exact h31

/-- x momentum -/
def Fact21 (s u n : Nat → ℝ) : Prop := ((((n 4) * (n 11)) + ((n 19) * (n 26))) + ((n 34) * (n 41))) = ((s 4) * (s 11))

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 11 rfl)]
  exact core21 (g.valR s u 4) (g.valR s u 11) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 60) (g.valR s u 67) (g.valR s u 75) (g.valR s u 76) (g.valR s u 81) (g.valR s u 90) (g.valR s u 101) (g.valR s u 102) _ _ _ _ _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 10 60 (.ite .gt 55 53 53 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 10 60 (.ite .gt 55 53 53 4) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 17 67 (.ite .gt 55 53 53 11) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 67 (.ite .gt 55 53 53 11) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 25 75 (.bin .mul 4 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 40 90 (.ite .gt 55 53 11 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 40 90 (.ite .gt 55 53 11 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 51 101 (.bin .mul 4 81) rfl rfl) (fun h => ite_yes (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) (not_lt.2 h)) rfl rfl rfl rfl rfl rfl

theorem core22 (s4 s5 s12 s16 u1 x52 x53 x54 x55 x60 x68 x75 x76 x77 x81 x82 x83 x84 x85 x91 x92 x93 x101 x102 x105 x108 x109 x110 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex60a : x53 < x55 → x60 = x53)
    (ex60b : x55 ≤ x53 → x60 = s4)
    (ex68a : x53 < x55 → x68 = x53)
    (ex68b : x55 ≤ x53 → x68 = s12)
    (ex75 : x75 = (s4 * u1))
    (ex76a : x53 < x55 → x76 = x75)
    (ex76b : x55 ≤ x53 → x76 = x53)
    (ex77 : x77 = (s5 * u1))
    (ex81 : x81 = (x54 - u1))
    (ex82 : x82 = (-x81))
    (ex83 : x83 = (s5 * x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex85 : x85 = (x83 * x84))
    (ex91 : x91 = (s16 * x85))
    (ex92 : x92 = (s12 + x91))
    (ex93a : x53 < x55 → x93 = x92)
    (ex93b : x55 ≤ x53 → x93 = x53)
    (ex101 : x101 = (s4 * x81))
    (ex102a : x53 < x55 → x102 = x101)
    (ex102b : x55 ≤ x53 → x102 = x53)
    (ex105 : x105 = (x77 * x84))
    (ex108 : x108 = (s16 * x105))
    (ex109 : x109 = (s12 + x108))
    (ex110a : x53 < x55 → x110 = x109)
    (ex110b : x55 ≤ x53 → x110 = x53)
    (ey0 : y0 = (x60 * x68))
    (ey1 : y1 = (x76 * x93))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x102 * x110))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s4 * s12))
    : y4 = y5 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h21 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h22 : (0:ℝ) ≤ 0 := by norm_num
    have h23 : x55 ≤ x53 := by linear_combination h22 + h21 - ex53
    have h24 : x76 = 0 := by linear_combination (ex76b h23) + ex53
    have h25 : x93 = 0 := by linear_combination (ex93b h23) + ex53
    have h26 : x102 = 0 := by linear_combination (ex102b h23) + ex53
    have h27 : x110 = 0 := by linear_combination (ex110b h23) + ex53
    have h28 : y0 = s12*s4 := by linear_combination ey0 + (x68)*(ex60b h23) + (s4)*(ex68b h23)
    have h29 : y1 = 0 := by linear_combination ey1 + (x93)*h24 + (0)*h25
    have h30 : y2 = s12*s4 := by linear_combination ey2 + h28 + h29
    have h31 : y3 = 0 := by linear_combination ey3 + (x110)*h26 + (0)*h27
    have h32 : y4 = s12*s4 := by linear_combination ey4 + h30 + h31
    have h33 : y4 = y5 := by linear_combination h32 - ey5
    exact h33
  · have h21 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h22 : (0:ℝ) < 1 := by norm_num
    have h23 : x53 < x55 := by linear_combination h22 + ex53 - h21
    have h24 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h25 : x82 = -1 + u1 := by linear_combination ex82 - h24
    have h26 : x83 = -s5 + s5*u1 := by linear_combination ex83 + (s5)*h25
    have h27 : x85 = -1/2*s5 + 1/2*s5*u1 := by linear_combination ex85 + (x84)*h26 + (-s5 + s5*u1)*ex84
    have h28 : x91 = -1/2*s16*s5 + 1/2*s16*s5*u1 := by linear_combination ex91 + (s16)*h27
    have h29 : x92 = s12 - 1/2*s16*s5 + 1/2*s16*s5*u1 := by linear_combination ex92 + h28
    have h30 : x101 = s4 - s4*u1 := by linear_combination ex101 + (s4)*h24
    have h31 : x105 = 1/2*s5*u1 := by linear_combination ex105 + (x84)*ex77 + (s5*u1)*ex84
    have h32 : x108 = 1/2*s16*s5*u1 := by linear_combination ex108 + (s16)*h31
    have h33 : x109 = s12 + 1/2*s16*s5*u1 := by linear_combination ex109 + h32
    have h34 : x76 = s4*u1 := by linear_combination (ex76a h23) + ex75
    have h35 : x93 = s12 - 1/2*s16*s5 + 1/2*s16*s5*u1 := by linear_combination (ex93a h23) + h29
    have h36 : y1 = s12*s4*u1 - 1/2*s16*s4*s5*u1 + 1/2*s16*s4*s5*u1^(2:ℕ) := by linear_combination ey1 + (x93)*h34 + (s4*u1)*h35
    have h37 : x102 = s4 - s4*u1 := by linear_combination (ex102a h23) + h30
    have h38 : x110 = s12 + 1/2*s16*s5*u1 := by linear_combination (ex110a h23) + h33
    have h39 : y3 = s12*s4 - s12*s4*u1 + 1/2*s16*s4*s5*u1 - 1/2*s16*s4*s5*u1^(2:ℕ) := by linear_combination ey3 + (x110)*h37 + (s4 - s4*u1)*h38
    have h40 : x60 = 0 := by linear_combination (ex60a h23) + ex53
    have h41 : x68 = 0 := by linear_combination (ex68a h23) + ex53
    have h42 : y0 = 0 := by linear_combination ey0 + (x68)*h40 + (0)*h41
    have h43 : y2 = s12*s4*u1 - 1/2*s16*s4*s5*u1 + 1/2*s16*s4*s5*u1^(2:ℕ) := by linear_combination ey2 + h42 + h36
    have h44 : y4 = s12*s4 := by linear_combination ey4 + h43 + h39
    have h45 : y4 = y5 := by linear_combination h44 - ey5
    exact h45

/-- y momentum -/
def Fact22 (s u n : Nat → ℝ) : Prop := ((((n 4) * (n 12)) + ((n 19) * (n 27))) + ((n 34) * (n 42))) = ((s 4) * (s 12))

theorem fact22 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact22 s u (g.stepR u s) := by
  unfold Fact22
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 12 rfl)]
  exact core22 (g.valR s u 4) (g.valR s u 5) (g.valR s u 12) (g.valR s u 16) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 60) (g.valR s u 68) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 101) (g.valR s u 102) (g.valR s u 105) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) _ _ _ _ _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 10 60 (.ite .gt 55 53 53 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 10 60 (.ite .gt 55 53 53 4) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 18 68 (.ite .gt 55 53 53 12) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 18 68 (.ite .gt 55 53 53 12) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 25 75 (.bin .mul 4 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 77 (.bin .mul 5 49) rfl rfl) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 32 82 (.una .neg 81) rfl rfl) (Graph.row wf s u 33 83 (.bin .mul 5 82) rfl rfl) (Graph.row wf s u 34 84 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 85 (.bin .mul 83 84) rfl rfl) (Graph.row wf s u 41 91 (.bin .mul 16 85) rfl rfl) (Graph.row wf s u 42 92 (.bin .add 12 91) rfl rfl) (fun h => ite_yes (Graph.row wf s u 43 93 (.ite .gt 55 53 92 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 43 93 (.ite .gt 55 53 92 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 51 101 (.bin .mul 4 81) rfl rfl) (fun h => ite_yes (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 55 105 (.bin .mul 77 84) rfl rfl) (Graph.row wf s u 58 108 (.bin .mul 16 105) rfl rfl) (Graph.row wf s u 59 109 (.bin .add 12 108) rfl rfl) (fun h => ite_yes (Graph.row wf s u 60 110 (.ite .gt 55 53 109 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 60 110 (.ite .gt 55 53 109 53) rfl rfl) (not_lt.2 h)) rfl rfl rfl rfl rfl rfl

theorem core23 (s4 s5 s13 s15 u1 x52 x53 x54 x55 x60 x69 x75 x76 x77 x81 x82 x83 x84 x85 x94 x95 x96 x101 x102 x105 x111 x112 x113 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex53 : x53 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55a : x53 < x52 → x55 = x53)
    (ex55b : x52 ≤ x53 → x55 = x54)
    (ex60a : x53 < x55 → x60 = x53)
    (ex60b : x55 ≤ x53 → x60 = s4)
    (ex69a : x53 < x55 → x69 = x53)
    (ex69b : x55 ≤ x53 → x69 = s13)
    (ex75 : x75 = (s4 * u1))
    (ex76a : x53 < x55 → x76 = x75)
    (ex76b : x55 ≤ x53 → x76 = x53)
    (ex77 : x77 = (s5 * u1))
    (ex81 : x81 = (x54 - u1))
    (ex82 : x82 = (-x81))
    (ex83 : x83 = (s5 * x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex85 : x85 = (x83 * x84))
    (ex94 : x94 = (s15 * x85))
    (ex95 : x95 = (s13 - x94))
    (ex96a : x53 < x55 → x96 = x95)
    (ex96b : x55 ≤ x53 → x96 = x53)
    (ex101 : x101 = (s4 * x81))
    (ex102a : x53 < x55 → x102 = x101)
    (ex102b : x55 ≤ x53 → x102 = x53)
    (ex105 : x105 = (x77 * x84))
    (ex111 : x111 = (s15 * x105))
    (ex112 : x112 = (s13 - x111))
    (ex113a : x53 < x55 → x113 = x112)
    (ex113b : x55 ≤ x53 → x113 = x53)
    (ey0 : y0 = (x60 * x69))
    (ey1 : y1 = (x76 * x96))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x102 * x113))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s4 * s13))
    : y4 = y5 := by
  rcases lt_or_ge x53 x52 with c0 | c0
  · have h21 : x55 = 0 := by linear_combination (ex55a c0) + ex53
    have h22 : (0:ℝ) ≤ 0 := by norm_num
    have h23 : x55 ≤ x53 := by linear_combination h22 + h21 - ex53
    have h24 : x76 = 0 := by linear_combination (ex76b h23) + ex53
    have h25 : x96 = 0 := by linear_combination (ex96b h23) + ex53
    have h26 : x102 = 0 := by linear_combination (ex102b h23) + ex53
    have h27 : x113 = 0 := by linear_combination (ex113b h23) + ex53
    have h28 : y0 = s13*s4 := by linear_combination ey0 + (x69)*(ex60b h23) + (s4)*(ex69b h23)
    have h29 : y1 = 0 := by linear_combination ey1 + (x96)*h24 + (0)*h25
    have h30 : y2 = s13*s4 := by linear_combination ey2 + h28 + h29
    have h31 : y3 = 0 := by linear_combination ey3 + (x113)*h26 + (0)*h27
    have h32 : y4 = s13*s4 := by linear_combination ey4 + h30 + h31
    have h33 : y4 = y5 := by linear_combination h32 - ey5
    exact h33
  · have h21 : x55 = 1 := by linear_combination (ex55b c0) + ex54
    have h22 : (0:ℝ) < 1 := by norm_num
    have h23 : x53 < x55 := by linear_combination h22 + ex53 - h21
    have h24 : x81 = 1 - u1 := by linear_combination ex81 + ex54
    have h25 : x82 = -1 + u1 := by linear_combination ex82 - h24
    have h26 : x83 = -s5 + s5*u1 := by linear_combination ex83 + (s5)*h25
    have h27 : x85 = -1/2*s5 + 1/2*s5*u1 := by linear_combination ex85 + (x84)*h26 + (-s5 + s5*u1)*ex84
    have h28 : x94 = -1/2*s15*s5 + 1/2*s15*s5*u1 := by linear_combination ex94 + (s15)*h27
    have h29 : x95 = s13 + 1/2*s15*s5 - 1/2*s15*s5*u1 := by linear_combination ex95 - h28
    have h30 : x101 = s4 - s4*u1 := by linear_combination ex101 + (s4)*h24
    have h31 : x105 = 1/2*s5*u1 := by linear_combination ex105 + (x84)*ex77 + (s5*u1)*ex84
    have h32 : x111 = 1/2*s15*s5*u1 := by linear_combination ex111 + (s15)*h31
    have h33 : x112 = s13 - 1/2*s15*s5*u1 := by linear_combination ex112 - h32
    have h34 : x76 = s4*u1 := by linear_combination (ex76a h23) + ex75
    have h35 : x96 = s13 + 1/2*s15*s5 - 1/2*s15*s5*u1 := by linear_combination (ex96a h23) + h29
    have h36 : y1 = s13*s4*u1 + 1/2*s15*s4*s5*u1 - 1/2*s15*s4*s5*u1^(2:ℕ) := by linear_combination ey1 + (x96)*h34 + (s4*u1)*h35
    have h37 : x102 = s4 - s4*u1 := by linear_combination (ex102a h23) + h30
    have h38 : x113 = s13 - 1/2*s15*s5*u1 := by linear_combination (ex113a h23) + h33
    have h39 : y3 = s13*s4 - s13*s4*u1 - 1/2*s15*s4*s5*u1 + 1/2*s15*s4*s5*u1^(2:ℕ) := by linear_combination ey3 + (x113)*h37 + (s4 - s4*u1)*h38
    have h40 : x60 = 0 := by linear_combination (ex60a h23) + ex53
    have h41 : x69 = 0 := by linear_combination (ex69a h23) + ex53
    have h42 : y0 = 0 := by linear_combination ey0 + (x69)*h40 + (0)*h41
    have h43 : y2 = s13*s4*u1 + 1/2*s15*s4*s5*u1 - 1/2*s15*s4*s5*u1^(2:ℕ) := by linear_combination ey2 + h42 + h36
    have h44 : y4 = s13*s4 := by linear_combination ey4 + h43 + h39
    have h45 : y4 = y5 := by linear_combination h44 - ey5
    exact h45

/-- z momentum -/
def Fact23 (s u n : Nat → ℝ) : Prop := ((((n 4) * (n 13)) + ((n 19) * (n 28))) + ((n 34) * (n 43))) = ((s 4) * (s 13))

theorem fact23 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact23 s u (g.stepR u s) := by
  unfold Fact23
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 13 rfl)]
  exact core23 (g.valR s u 4) (g.valR s u 5) (g.valR s u 13) (g.valR s u 15) (g.valR s u 49) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 60) (g.valR s u 69) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 101) (g.valR s u 102) (g.valR s u 105) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) _ _ _ _ _ _ (Graph.row wf s u 3 53 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 54 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 55 (.ite .gt 52 53 53 54) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 10 60 (.ite .gt 55 53 53 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 10 60 (.ite .gt 55 53 53 4) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 19 69 (.ite .gt 55 53 53 13) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 19 69 (.ite .gt 55 53 53 13) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 25 75 (.bin .mul 4 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 26 76 (.ite .gt 55 53 75 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 77 (.bin .mul 5 49) rfl rfl) (Graph.row wf s u 31 81 (.bin .sub 54 49) rfl rfl) (Graph.row wf s u 32 82 (.una .neg 81) rfl rfl) (Graph.row wf s u 33 83 (.bin .mul 5 82) rfl rfl) (Graph.row wf s u 34 84 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 85 (.bin .mul 83 84) rfl rfl) (Graph.row wf s u 44 94 (.bin .mul 15 85) rfl rfl) (Graph.row wf s u 45 95 (.bin .sub 13 94) rfl rfl) (fun h => ite_yes (Graph.row wf s u 46 96 (.ite .gt 55 53 95 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 46 96 (.ite .gt 55 53 95 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 51 101 (.bin .mul 4 81) rfl rfl) (fun h => ite_yes (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 52 102 (.ite .gt 55 53 101 53) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 55 105 (.bin .mul 77 84) rfl rfl) (Graph.row wf s u 61 111 (.bin .mul 15 105) rfl rfl) (Graph.row wf s u 62 112 (.bin .sub 13 111) rfl rfl) (fun h => ite_yes (Graph.row wf s u 63 113 (.ite .gt 55 53 112 53) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 63 113 (.ite .gt 55 53 112 53) rfl rfl) (not_lt.2 h)) rfl rfl rfl rfl rfl rfl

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

def gPlan : Near.Plan := (.leaf [.fwd 50 72])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 58), (1, 786433, 59), (2, 524289, 71), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 983041, 67), (20, 983041, 70), (21, 0, 0), (22, 0, 0), (23, 647169, 66), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 647169, 62), (28, 647169, 62), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 983041, 66), (35, 983041, 69), (36, 0, 0), (37, 0, 0), (38, 616449, 66), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 524289, 62), (43, 524289, 62), (44, 0, 0), (45, 0, 0), (46, 0, 0), (47, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0)], [(5, 786433, 59), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (26, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (43, 0, 0), (46, 0, 0), (47, 0, 0), (48, 0, 0), (49, 0, 0), (50, 0, 0), (52, 0, 0), (54, 0, 0), (57, 0, 0), (60, 0, 0), (63, 0, 0)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(524289, 58), (786433, 59), (524289, 71), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (983041, 67), (983041, 70), (0, 0), (0, 0), (647169, 66), (0, 0), (0, 0), (0, 0), (647169, 62), (647169, 62), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (983041, 66), (983041, 69), (0, 0), (0, 0), (616449, 66), (0, 0), (0, 0), (0, 0), (524289, 62), (524289, 62), (0, 0), (0, 0), (0, 0), (0, 0)], [(5, 786433, 59), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (26, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (43, 0, 0), (46, 0, 0), (47, 0, 0), (48, 0, 0), (49, 0, 0), (50, 0, 0), (52, 0, 0), (54, 0, 0), (57, 0, 0), (60, 0, 0), (63, 0, 0)], 1, [(524289, 58), (786433, 59), (524289, 71), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (983041, 67), (983041, 70), (0, 0), (0, 0), (647169, 66), (0, 0), (0, 0), (0, 0), (647169, 62), (647169, 62), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (983041, 66), (983041, 69), (0, 0), (0, 0), (616449, 66), (0, 0), (0, 0), (0, 0), (524289, 62), (524289, 62), (0, 0), (0, 0), (0, 0), (0, 0)], [(5, 786433, 59), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (26, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (43, 0, 0), (46, 0, 0), (47, 0, 0), (48, 0, 0), (49, 0, 0), (50, 0, 0), (52, 0, 0), (54, 0, 0), (57, 0, 0), (60, 0, 0), (63, 0, 0)]⟩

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
def stepSource : Source := ⟨48, 2, 0, [
    .state 0,
    .state 6,
    .state 7,
    .inp 0,
    .inp 1,
    .bin .mul 1 2,
    .bin .mul 3 5,
    .bin .sub 6 0,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 7 8 8 9,
    .state 4,
    .state 5,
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
    .bin .sub 9 4,
    .una .neg 23,
    .bin .mul 12 24,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 25 26,
    .bin .mul 4 12,
    .bin .mul 26 28,
    .bin .mul 4 11,
    .bin .add 13 27,
    .bin .mul 21 27,
    .bin .add 17 32,
    .bin .mul 20 27,
    .bin .sub 18 34,
    .bin .mul 11 23,
    .bin .mul 12 23,
    .bin .add 13 29,
    .bin .mul 21 29,
    .bin .add 17 39,
    .bin .mul 20 29,
    .bin .sub 18 41,
    .bin .mul 6 10,
    .bin .sub 0 43,
    .bin .add 9 10,
    .ite .gt 10 8 8 9,
    .ite .gt 10 8 8 11,
    .ite .gt 10 8 8 12,
    .ite .gt 10 8 8 1,
    .ite .gt 10 8 8 2,
    .ite .gt 10 8 8 13,
    .ite .gt 10 8 8 14,
    .ite .gt 10 8 8 15,
    .ite .gt 10 8 8 16,
    .ite .gt 10 8 8 17,
    .ite .gt 10 8 8 18,
    .ite .gt 10 8 8 19,
    .ite .gt 10 8 8 20,
    .ite .gt 10 8 8 21,
    .ite .gt 10 8 8 22,
    .ite .gt 10 8 9 8,
    .ite .gt 10 8 30 8,
    .ite .gt 10 8 28 8,
    .ite .gt 10 8 1 8,
    .ite .gt 10 8 2 8,
    .ite .gt 10 8 31 8,
    .ite .gt 10 8 14 8,
    .ite .gt 10 8 15 8,
    .ite .gt 10 8 16 8,
    .ite .gt 10 8 33 8,
    .ite .gt 10 8 35 8,
    .ite .gt 10 8 19 8,
    .ite .gt 10 8 20 8,
    .ite .gt 10 8 21 8,
    .ite .gt 10 8 22 8,
    .ite .gt 10 8 36 8,
    .ite .gt 10 8 37 8,
    .ite .gt 10 8 38 8,
    .ite .gt 10 8 40 8,
    .ite .gt 10 8 42 8,
    .lit 0x40b0000000000000 (4096) 1,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x4050000000000000 (64) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc050000000000000 (-64) 1,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fee000000000000 (15) 16],
  [44, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 61, 76, 77, 64, 65, 78, 67, 68, 69, 79, 80, 72, 73, 74, 75], [⟨.ge, 0, 8⟩, ⟨.le, 0, 81⟩, ⟨.ge, 11, 82⟩, ⟨.le, 11, 83⟩, ⟨.ge, 12, 82⟩, ⟨.le, 12, 84⟩, ⟨.ge, 1, 82⟩, ⟨.le, 1, 84⟩, ⟨.ge, 2, 82⟩, ⟨.le, 2, 84⟩, ⟨.ge, 13, 85⟩, ⟨.le, 13, 83⟩, ⟨.ge, 14, 85⟩, ⟨.le, 14, 83⟩, ⟨.ge, 15, 85⟩, ⟨.le, 15, 83⟩, ⟨.ge, 16, 85⟩, ⟨.le, 16, 83⟩, ⟨.ge, 17, 85⟩, ⟨.le, 17, 83⟩, ⟨.ge, 18, 85⟩, ⟨.le, 18, 83⟩, ⟨.ge, 19, 85⟩, ⟨.le, 19, 83⟩, ⟨.ge, 20, 85⟩, ⟨.le, 20, 83⟩, ⟨.ge, 21, 85⟩, ⟨.le, 21, 83⟩, ⟨.ge, 22, 9⟩, ⟨.le, 22, 86⟩, ⟨.ge, 3, 82⟩, ⟨.le, 3, 83⟩, ⟨.ge, 4, 87⟩, ⟨.le, 4, 88⟩]⟩
def stepIds : List Nat := [0, 6, 7, 48, 49, 50, 51, 52, 53, 54, 55, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 81, 82, 83, 84, 85, 77, 105, 75, 86, 91, 92, 94, 95, 101, 103, 106, 108, 109, 111, 112, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 80, 87, 88, 89, 90, 93, 96, 97, 98, 99, 100, 102, 104, 107, 110, 113, 114, 115, 116, 117, 118, 119, 120, 121]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
