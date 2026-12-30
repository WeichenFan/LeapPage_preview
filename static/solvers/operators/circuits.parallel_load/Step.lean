import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨30, 4, [
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 33 34 35 34,
    .bin .mul 30 36,
    .una .abs 0,
    .ite .gt 38 34 35 34,
    .una .abs 1,
    .ite .gt 40 34 35 34,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 35 30,
    .bin .mul 31 43,
    .bin .sub 35 44,
    .bin .mul 2 45,
    .una .abs 46,
    .ite .gt 47 34 35 34,
    .bin .sub 35 48,
    .bin .mul 37 49,
    .lit 0x4078000000000000 (384) 1,
    .bin .sub 51 32,
    .ite .gt 52 34 35 34,
    .bin .sub 35 53,
    .lit 0x4060000000000000 (128) 1,
    .bin .sub 55 33,
    .ite .gt 56 34 35 34,
    .bin .sub 35 57,
    .bin .mul 41 58,
    .lit 0x4050000000000000 (64) 1,
    .bin .sub 60 33,
    .ite .gt 61 34 35 34,
    .bin .sub 35 62,
    .bin .sub 63 58,
    .bin .mul 41 64,
    .bin .add 58 65,
    .bin .sub 66 59,
    .bin .mul 39 67,
    .bin .add 59 68,
    .bin .mul 42 54,
    .bin .sub 35 54,
    .bin .mul 69 71,
    .bin .add 70 72,
    .bin .mul 50 73,
    .bin .add 46 74,
    .bin .mul 33 33,
    .lit 0x3fc0000000000000 (1) 8,
    .bin .mul 76 77,
    .bin .mul 39 78,
    .lit 0x3fb0000000000000 (1) 16,
    .bin .mul 76 80,
    .bin .mul 41 81,
    .bin .add 79 82,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 83 84,
    .bin .sub 85 3,
    .ite .gt 86 34 35 34,
    .una .abs 3,
    .ite .gt 88 34 35 34,
    .bin .sub 35 89,
    .una .abs 83,
    .ite .gt 91 34 35 34,
    .bin .sub 35 92,
    .bin .mul 90 93,
    .bin .add 87 94,
    .una .abs 75,
    .ite .gt 96 34 35 34,
    .bin .sub 35 97,
    .bin .mul 37 98,
    .bin .sub 35 95,
    .bin .mul 99 100,
    .bin .mul 83 101,
    .bin .mul 84 102,
    .bin .sub 3 103,
    .bin .add 4 103,
    .bin .mul 33 101,
    .bin .mul 33 77,
    .bin .mul 39 107,
    .bin .mul 33 80,
    .bin .mul 42 109,
    .bin .mul 41 110,
    .bin .add 108 111,
    .bin .mul 101 112,
    .bin .mul 50 95,
    .bin .mul 39 101,
    .bin .mul 33 115,
    .bin .mul 101 108,
    .bin .mul 79 101,
    .bin .mul 41 101,
    .bin .mul 33 119,
    .bin .mul 101 111,
    .bin .mul 82 101,
    .lit 0x3fe8000000000000 (3) 4,
    .bin .mul 118 123,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 84 118,
    .bin .mul 122 125,
    .bin .add 126 127,
    .bin .add 124 128,
    .bin .add 127 129,
    .bin .sub 102 130,
    .bin .mul 84 127,
    .bin .add 29 132,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x40b0000000000000 (4096) 1,
    .lit 0x4070000000000000 (256) 1,
    .lit 0x4080000000000000 (512) 1,
    .bin .sub 35 0,
    .bin .mul 0 138,
    .bin .sub 35 1,
    .bin .mul 1 140,
    .bin .mul 30 43,
    .bin .sub 35 31,
    .bin .mul 31 143,
    .bin .sub 2 35,
    .bin .mul 2 145,
    .bin .sub 2 42,
    .bin .mul 146 147],
  [0, 1, 75, 104, 105, 0, 1, 106, 113, 102, 114, 115, 116, 117, 118, 75, 119, 120, 121, 122, 75, 124, 34, 128, 34, 34, 34, 127, 131, 133], [⟨.ge, 0, 34⟩, ⟨.le, 0, 35⟩, ⟨.ge, 1, 34⟩, ⟨.le, 1, 35⟩, ⟨.ge, 2, 34⟩, ⟨.le, 2, 42⟩, ⟨.ge, 3, 34⟩, ⟨.le, 3, 134⟩, ⟨.ge, 4, 34⟩, ⟨.le, 4, 135⟩, ⟨.ge, 29, 34⟩, ⟨.le, 29, 135⟩, ⟨.ge, 30, 34⟩, ⟨.le, 30, 35⟩, ⟨.ge, 31, 34⟩, ⟨.le, 31, 35⟩, ⟨.ge, 32, 136⟩, ⟨.le, 32, 137⟩, ⟨.ge, 33, 34⟩, ⟨.le, 33, 136⟩, ⟨.ge, 139, 34⟩, ⟨.le, 139, 34⟩, ⟨.ge, 141, 34⟩, ⟨.le, 141, 34⟩, ⟨.ge, 142, 34⟩, ⟨.le, 142, 34⟩, ⟨.ge, 144, 34⟩, ⟨.le, 144, 34⟩, ⟨.ge, 148, 34⟩, ⟨.le, 148, 34⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 151, 573, 88, [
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
    .madw 7 1 240 5,
    .ldF 97 7 0,
    .ldF 98 7 8,
    .ldF 542 7 16,
    .ldF 559 7 24,
    .ldF 558 7 32,
    .ldF 557 7 40,
    .ldF 556 7 48,
    .ldF 555 7 56,
    .ldF 554 7 64,
    .ldF 553 7 72,
    .ldF 552 7 80,
    .ldF 551 7 88,
    .ldF 550 7 96,
    .ldF 549 7 104,
    .ldF 548 7 112,
    .ldF 547 7 120,
    .ldF 546 7 128,
    .ldF 545 7 136,
    .ldF 561 7 144,
    .ldF 562 7 152,
    .ldF 563 7 160,
    .ldF 564 7 168,
    .ldF 565 7 176,
    .ldF 566 7 184,
    .ldF 567 7 192,
    .ldF 568 7 200,
    .ldF 569 7 208,
    .ldF 570 7 216,
    .ldF 571 7 224,
    .ldF 572 7 232,
    .cvta 39 2,
    .madw 41 1 32 39,
    .ldF 127 41 0,
    .ldF 128 41 8,
    .ldF 129 41 16,
    .ldF 130 41 24,
    .immF 313 4607182418800017408,
    .immF 337 0,
    .sel .gt 131 130 337 313 337,
    .bin .mul 136 127 131,
    .una .abs 139 97,
    .sel .gt 141 139 337 313 337,
    .una .abs 146 98,
    .sel .gt 148 146 337 313 337,
    .bin .sub 153 313 127,
    .bin .mul 156 128 153,
    .bin .sub 159 313 156,
    .immF 163 4645463015632666624,
    .bin .sub 162 163 129,
    .sel .gt 165 162 337 313 337,
    .bin .sub 170 313 165,
    .immF 174 4638707616191610880,
    .bin .sub 173 174 130,
    .sel .gt 176 173 337 313 337,
    .bin .sub 181 313 176,
    .bin .mul 184 148 181,
    .immF 188 4634204016564240384,
    .bin .sub 187 188 130,
    .sel .gt 190 187 337 313 337,
    .bin .sub 195 313 190,
    .bin .sub 198 195 181,
    .bin .mul 201 148 198,
    .bin .add 204 181 201,
    .bin .sub 207 204 184,
    .bin .mul 210 141 207,
    .bin .add 213 184 210,
    .immF 269 4611686018427387904,
    .bin .mul 216 269 170,
    .bin .sub 219 313 170,
    .bin .mul 222 213 219,
    .bin .add 225 216 222,
    .bin .mul 228 130 130,
    .immF 261 4593671619917905920,
    .bin .mul 231 228 261,
    .bin .mul 234 141 231,
    .immF 267 4589168020290535424,
    .bin .mul 237 228 267,
    .bin .mul 240 148 237,
    .bin .add 243 234 240,
    .immF 248 4598175219545276416,
    .bin .mul 246 243 248,
    .una .abs 249 243,
    .sel .gt 251 249 337 313 337,
    .bin .sub 256 313 251,
    .bin .mul 259 130 261,
    .bin .mul 262 141 259,
    .bin .mul 265 130 267,
    .bin .mul 268 269 265,
    .bin .mul 271 148 268,
    .bin .add 274 262 271,
    .bin .sub 277 313 97,
    .bin .mul 280 97 277,
    .bin .sub 283 313 98,
    .bin .mul 286 98 283,
    .bin .mul 289 127 153,
    .bin .sub 292 313 128,
    .bin .mul 295 128 292,
    .bit .ge 15 97 337,
    .imm32 150 1,
    .and32 16 150 15,
    .bit .le 19 97 313,
    .and32 20 16 19,
    .bit .ge 23 98 337,
    .and32 24 20 23,
    .bit .le 27 98 313,
    .and32 28 24 27,
    .bit .ge 31 127 337,
    .and32 32 28 31,
    .bit .le 35 127 313,
    .and32 36 32 35,
    .bit .ge 39 128 337,
    .and32 40 36 39,
    .bit .le 43 128 313,
    .and32 44 40 43,
    .immF 321 4643211215818981376,
    .bit .ge 47 129 321,
    .and32 48 44 47,
    .immF 317 4647714815446351872,
    .bit .le 51 129 317,
    .and32 52 48 51,
    .bit .ge 55 130 337,
    .and32 56 52 55,
    .bit .le 59 130 321,
    .and32 60 56 59,
    .bit .ge 63 280 337,
    .and32 64 60 63,
    .bit .le 67 280 337,
    .and32 68 64 67,
    .bit .ge 71 286 337,
    .and32 72 68 71,
    .bit .le 75 286 337,
    .and32 76 72 75,
    .bit .ge 79 289 337,
    .and32 80 76 79,
    .bit .le 83 289 337,
    .and32 84 80 83,
    .bit .ge 87 295 337,
    .and32 88 84 87,
    .bit .le 91 295 337,
    .and32 92 88 91,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 150 1,
    .imm32 148 0,
    .movF 541 572,
    .movF 543 559,
    .movF 544 558], .next⟩,
  ⟨some 3, true, [
    .and32 98 150 92,
    .bin .mul 338 542 159,
    .una .abs 341 338,
    .immF 477 4607182418800017408,
    .immF 565 0,
    .sel .gt 343 341 565 477 565,
    .bin .sub 348 477 343,
    .bin .mul 351 136 348,
    .bin .mul 354 351 225,
    .bin .add 547 338 354,
    .bin .sub 360 246 543,
    .sel .gt 363 360 565 477 565,
    .una .abs 368 543,
    .sel .gt 370 368 565 477 565,
    .bin .sub 375 477 370,
    .bin .mul 378 375 256,
    .bin .add 381 363 378,
    .una .abs 384 547,
    .sel .gt 386 384 565 477 565,
    .bin .sub 391 477 386,
    .bin .mul 394 136 391,
    .bin .sub 397 477 381,
    .bin .mul 400 394 397,
    .bin .mul 553 243 400,
    .immF 470 4598175219545276416,
    .bin .mul 406 470 553,
    .bin .sub 559 543 406,
    .bin .add 558 544 406,
    .bin .mul 555 130 400,
    .bin .mul 554 400 274,
    .bin .mul 552 351 381,
    .bin .mul 551 141 400,
    .bin .mul 550 130 551,
    .bin .mul 549 400 262,
    .bin .mul 548 234 400,
    .bin .mul 546 148 400,
    .bin .mul 545 130 546,
    .bin .mul 561 400 271,
    .bin .mul 562 240 400,
    .immF 450 4604930618986332160,
    .bin .mul 564 548 450,
    .bin .mul 451 470 548,
    .immF 456 4602678819172646912,
    .bin .mul 570 562 456,
    .bin .add 566 451 570,
    .bin .add 460 564 566,
    .bin .add 463 570 460,
    .bin .sub 571 553 463,
    .bin .mul 469 470 570,
    .bin .add 572 541 469,
    .bin .sub 475 542 477,
    .bin .mul 478 542 475,
    .immF 490 4611686018427387904,
    .bin .sub 481 542 490,
    .bin .mul 484 478 481,
    .bit .ge 101 542 565,
    .and32 102 98 101,
    .bit .le 105 542 490,
    .and32 106 102 105,
    .bit .ge 109 543 565,
    .and32 110 106 109,
    .immF 494 4652218415073722368,
    .bit .le 113 543 494,
    .and32 114 110 113,
    .bit .ge 117 544 565,
    .and32 118 114 117,
    .immF 502 4661225614328463360,
    .bit .le 121 544 502,
    .and32 122 118 121,
    .bit .ge 125 541 565,
    .and32 126 122 125,
    .bit .le 129 541 502,
    .and32 130 126 129,
    .bit .ge 133 484 565,
    .and32 134 130 133,
    .bit .le 137 484 565,
    .and32 150 134 137,
    .add32 148 148 1,
    .setpR .lt 3 148 8,
    .movF 541 572,
    .movF 542 547,
    .movF 543 559,
    .movF 544 558,
    .movF 556 98,
    .movF 557 97,
    .movF 563 547,
    .movF 567 565,
    .movF 568 565,
    .movF 569 565], .bra 3 3⟩,
  ⟨some 4, false, [
    .special 147 .tid,
    .special 146 .ntid,
    .special 145 .ctaid,
    .mad32 144 145 146 147,
    .param64 87 5,
    .param64 86 4,
    .cvta 47 86,
    .madw 49 144 240 47,
    .cvta 51 87,
    .madw 53 144 4 51,
    .stF 49 0 97,
    .stF 49 8 98,
    .stF 49 16 542,
    .stF 49 24 559,
    .stF 49 32 558,
    .stF 49 40 557,
    .stF 49 48 556,
    .stF 49 56 555,
    .stF 49 64 554,
    .stF 49 72 553,
    .stF 49 80 552,
    .stF 49 88 551,
    .stF 49 96 550,
    .stF 49 104 549,
    .stF 49 112 548,
    .stF 49 120 547,
    .stF 49 128 546,
    .stF 49 136 545,
    .stF 49 144 561,
    .stF 49 152 562,
    .stF 49 160 563,
    .stF 49 168 564,
    .stF 49 176 565,
    .stF 49 184 566,
    .stF 49 192 567,
    .stF 49 200 568,
    .stF 49 208 569,
    .stF 49 216 570,
    .stF 49 224 571,
    .stF 49 232 572,
    .st32 53 0 150], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[0, 1, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 91, 92, 93, 107, 108, 109, 110, 111, 112, 123, 125, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 0, 0, 30, 31, 32, 33, 0, 0, 36, 37, 38, 39, 40, 41, 43, 44, 45, 0, 52, 53, 54, 0, 56, 57, 58, 59, 0, 61, 62, 63, 64, 65, 66, 67, 68, 69, 0, 70, 71, 72, 73, 76, 0, 78, 79, 0, 81, 82, 83, 0, 85, 91, 92, 93, 107, 108, 109, 110, 111, 112, 138, 139, 140, 141, 142, 143, 144, 0, 0, 0, 1, 0, 2, 0, 3, 0, 12, 0, 13, 0, 14, 0, 15, 0, 0, 16, 0, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 46, 47, 0, 0, 48, 49, 50, 74, 75, 86, 87, 88, 89, 90, 94, 95, 96, 97, 98, 99, 100, 101, 102, 0, 103, 104, 105, 106, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 0, 124, 126, 0, 127, 128, 129, 130, 131, 132, 133, 145, 146, 0, 147, 148, 4, 0, 5, 0, 6, 0, 0, 7, 0, 8, 0, 0, 9, 0, 10, 0, 11, 0, 28, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(542, (.val 2)), (159, (.val 45)), (136, (.val 37)), (225, (.val 73)), (246, (.val 85)), (543, (.val 3)), (256, (.val 93)), (243, (.val 83)), (544, (.val 4)), (130, (.val 33)), (274, (.val 112)), (141, (.val 39)), (262, (.val 108)), (234, (.val 79)), (148, (.val 41)), (271, (.val 111)), (240, (.val 82)), (541, (.val 29)), (98, (.val 1)), (97, (.val 0))], [(150, (.flg true 0)), (92, (.flg false 268431375)), (148, (.ctr 0)), (8, .TT)], []⟩,
  ⟨[(97, (.val 0)), (98, (.val 1)), (542, (.val 2)), (559, (.val 3)), (558, (.val 4)), (557, (.val 5)), (556, (.val 6)), (555, (.val 7)), (554, (.val 8)), (553, (.val 9)), (552, (.val 10)), (551, (.val 11)), (550, (.val 12)), (549, (.val 13)), (548, (.val 14)), (547, (.val 15)), (546, (.val 16)), (545, (.val 17)), (561, (.val 18)), (562, (.val 19)), (563, (.val 20)), (564, (.val 21)), (565, (.val 22)), (566, (.val 23)), (567, (.val 24)), (568, (.val 25)), (569, (.val 26)), (570, (.val 27)), (571, (.val 28)), (572, (.val 29))], [(150, (.flg true 0))], []⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 639), (3, 639), (3, 639), (3, 639), (3, 639), (3, 639), (3, 639), (3, 639), (11, 639), (11, 639)]

theorem core0 (s3 s4 x103 x104 x105 y0 y1 : ℝ)
    (ex104 : x104 = (s3 - x103))
    (ex105 : x105 = (s4 + x103))
    (ey0 : y0 = (s3 - x104))
    (ey1 : y1 = (x105 - s4))
    : y0 = y1 := by
  exact by linear_combination -ey1 + ey0 - ex105 - ex104

/-- Battery and meter conserve energy -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((s 3) - (n 3)) = ((n 4) - (s 4))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 4 rfl)]
  exact core0 (g.valR s u 3) (g.valR s u 4) (g.valR s u 103) (g.valR s u 104) (g.valR s u 105) _ _ (Graph.row wf s u 70 104 (.bin .sub 3 103) rfl rfl) (Graph.row wf s u 71 105 (.bin .add 4 103) rfl rfl) rfl rfl

theorem core1 (s4 x35 x37 x79 x82 x83 x84 x87 x89 x90 x92 x93 x94 x95 x97 x98 x99 x100 x101 x102 x103 x105 x118 x122 y0 y1 y2 y3 : ℝ)
    (ex35 : x35 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = (x79 + x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex90 : x90 = (x35 - x89))
    (ex93 : x93 = (x35 - x92))
    (ex94 : x94 = (x90 * x93))
    (ex95 : x95 = (x87 + x94))
    (ex98 : x98 = (x35 - x97))
    (ex99 : x99 = (x37 * x98))
    (ex100 : x100 = (x35 - x95))
    (ex101 : x101 = (x99 * x100))
    (ex102 : x102 = (x83 * x101))
    (ex103 : x103 = (x84 * x102))
    (ex105 : x105 = (s4 + x103))
    (ex118 : x118 = (x79 * x101))
    (ex122 : x122 = (x82 * x101))
    (ey0 : y0 = (x105 - s4))
    (ey1 : y1 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (x118 + x122))
    : y2 = y3 := by
  norm_num at ex35 ex84 ey1
  linear_combination (-1) * ey3 + ey2 + (y0) * ey1 + (4) * ey0 + (-1) * ex122 + (-1) * ex118 + (4) * ex105 + (4) * ex103 + (4*x102) * ex84 + ex102 + (-x79 - x82 + x83) * ex101 + (-x79*x99 - x82*x99 + x83*x99) * ex100 + (x37*x79*x90 - x37*x79*x90*x97 - x37*x79*x92 + x37*x79*x92*x97 + x37*x79*x95 - x37*x79*x97 + x37*x82*x90 - x37*x82*x90*x97 - x37*x82*x92 + x37*x82*x92*x97 + x37*x82*x95 - x37*x82*x97 - x37*x83*x90 + x37*x83*x90*x97 + x37*x83*x92 - x37*x83*x92*x97 - x37*x83*x95 + x37*x83*x97 - x79*x99 - x82*x99 + x83*x99) * ex35 + (-x79 + x79*x95 - x82 + x82*x95 + x83 - x83*x95) * ex99 + (-x37*x79 + x37*x79*x95 - x37*x82 + x37*x82*x95 + x37*x83 - x37*x83*x95) * ex98 + (x37*x79 - x37*x79*x97 + x37*x82 - x37*x82*x97 - x37*x83 + x37*x83*x97) * ex95 + (x37*x79 - x37*x79*x97 + x37*x82 - x37*x82*x97 - x37*x83 + x37*x83*x97) * ex94 + (x37*x79*x90 - x37*x79*x90*x97 + x37*x82*x90 - x37*x82*x90*x97 - x37*x83*x90 + x37*x83*x90*x97) * ex93 + (x37*x79 - x37*x79*x92 + x37*x79*x92*x97 - x37*x79*x97 + x37*x82 - x37*x82*x92 + x37*x82*x92*x97 - x37*x82*x97 - x37*x83 + x37*x83*x92 - x37*x83*x92*x97 + x37*x83*x97) * ex90 + (-x37*x87 + x37*x87*x97 + x37*x89 - x37*x89*x92 + x37*x89*x92*x97 - x37*x89*x97 + x37*x92 - x37*x92*x97) * ex83

/-- Meter integrates both branch powers -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((n 4) - (s 4)) * (4:ℝ)) = ((n 14) + (n 19))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 4 rfl)]
  exact core1 (g.valR s u 4) (g.valR s u 35) (g.valR s u 37) (g.valR s u 79) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 87) (g.valR s u 89) (g.valR s u 90) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 105) (g.valR s u 118) (g.valR s u 122) _ (4:ℝ) _ _ (Graph.row wf s u 1 35 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 49 83 (.bin .add 79 82) rfl rfl) (Graph.row wf s u 50 84 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 56 90 (.bin .sub 35 89) rfl rfl) (Graph.row wf s u 59 93 (.bin .sub 35 92) rfl rfl) (Graph.row wf s u 60 94 (.bin .mul 90 93) rfl rfl) (Graph.row wf s u 61 95 (.bin .add 87 94) rfl rfl) (Graph.row wf s u 64 98 (.bin .sub 35 97) rfl rfl) (Graph.row wf s u 65 99 (.bin .mul 37 98) rfl rfl) (Graph.row wf s u 66 100 (.bin .sub 35 95) rfl rfl) (Graph.row wf s u 67 101 (.bin .mul 99 100) rfl rfl) (Graph.row wf s u 68 102 (.bin .mul 83 101) rfl rfl) (Graph.row wf s u 69 103 (.bin .mul 84 102) rfl rfl) (Graph.row wf s u 71 105 (.bin .add 4 103) rfl rfl) (Graph.row wf s u 84 118 (.bin .mul 79 101) rfl rfl) (Graph.row wf s u 88 122 (.bin .mul 82 101) rfl rfl) rfl (by norm_num) rfl rfl

theorem core2 (s29 x84 x122 x125 x127 x132 x133 y0 y1 y2 : ℝ)
    (ex84 : x84 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex125 : x125 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex127 : x127 = (x122 * x125))
    (ex132 : x132 = (x84 * x127))
    (ex133 : x133 = (s29 + x132))
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x133 - s29))
    (ey2 : y2 = (y0 * y1))
    : y2 = x122 := by
  norm_num at ex125 ex84 ey0
  linear_combination ey2 + (y1) * ey0 + (8) * ey1 + (8) * ex133 + (8) * ex132 + (8*x127) * ex84 + (2) * ex127 + (2*x122) * ex125

/-- Charger stores half its input energy -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((8:ℝ) * ((n 29) - (s 29))) = (n 19)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 29 rfl)]
  exact core2 (g.valR s u 29) (g.valR s u 84) (g.valR s u 122) (g.valR s u 125) (g.valR s u 127) (g.valR s u 132) (g.valR s u 133) (8:ℝ) _ _ (Graph.row wf s u 50 84 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 91 125 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 93 127 (.bin .mul 122 125) rfl rfl) (Graph.row wf s u 98 132 (.bin .mul 84 127) rfl rfl) (Graph.row wf s u 99 133 (.bin .add 29 132) rfl rfl) (by norm_num) rfl rfl

theorem core3 (s3 s29 x35 x37 x79 x82 x83 x84 x87 x89 x90 x92 x93 x94 x95 x97 x98 x99 x100 x101 x102 x103 x104 x118 x122 x123 x124 x125 x126 x127 x128 x132 x133 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex35 : x35 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = (x79 + x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex90 : x90 = (x35 - x89))
    (ex93 : x93 = (x35 - x92))
    (ex94 : x94 = (x90 * x93))
    (ex95 : x95 = (x87 + x94))
    (ex98 : x98 = (x35 - x97))
    (ex99 : x99 = (x37 * x98))
    (ex100 : x100 = (x35 - x95))
    (ex101 : x101 = (x99 * x100))
    (ex102 : x102 = (x83 * x101))
    (ex103 : x103 = (x84 * x102))
    (ex104 : x104 = (s3 - x103))
    (ex118 : x118 = (x79 * x101))
    (ex122 : x122 = (x82 * x101))
    (ex123 : x123 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex124 : x124 = (x118 * x123))
    (ex125 : x125 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex126 : x126 = (x84 * x118))
    (ex127 : x127 = (x122 * x125))
    (ex128 : x128 = (x126 + x127))
    (ex132 : x132 = (x84 * x127))
    (ex133 : x133 = (s29 + x132))
    (ey0 : y0 = (x133 - s29))
    (ey1 : y1 = (s3 - x104))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 - y0))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = (x124 + x128))
    : y4 = y5 := by
  norm_num at ex123 ex125 ex35 ex84 ey2
  linear_combination (-1) * ey5 + ey4 + (y3) * ey2 + (4) * ey3 + (4) * ey1 + (-4) * ey0 + (-4) * ex133 + (-4) * ex132 + (4*x102 - x118 - 4*x127) * ex84 + (-1) * ex128 + (-2) * ex127 + (-2*x122) * ex125 + (-1) * ex126 + (-1) * ex124 + (-x118) * ex123 + (-1) * ex122 + (-1) * ex118 + (-4) * ex104 + (4) * ex103 + ex102 + (-x79 - x82 + x83) * ex101 + (-x79*x99 - x82*x99 + x83*x99) * ex100 + (x37*x79*x90 - x37*x79*x90*x97 - x37*x79*x92 + x37*x79*x92*x97 + x37*x79*x95 - x37*x79*x97 + x37*x82*x90 - x37*x82*x90*x97 - x37*x82*x92 + x37*x82*x92*x97 + x37*x82*x95 - x37*x82*x97 - x37*x83*x90 + x37*x83*x90*x97 + x37*x83*x92 - x37*x83*x92*x97 - x37*x83*x95 + x37*x83*x97 - x79*x99 - x82*x99 + x83*x99) * ex35 + (-x79 + x79*x95 - x82 + x82*x95 + x83 - x83*x95) * ex99 + (-x37*x79 + x37*x79*x95 - x37*x82 + x37*x82*x95 + x37*x83 - x37*x83*x95) * ex98 + (x37*x79 - x37*x79*x97 + x37*x82 - x37*x82*x97 - x37*x83 + x37*x83*x97) * ex95 + (x37*x79 - x37*x79*x97 + x37*x82 - x37*x82*x97 - x37*x83 + x37*x83*x97) * ex94 + (x37*x79*x90 - x37*x79*x90*x97 + x37*x82*x90 - x37*x82*x90*x97 - x37*x83*x90 + x37*x83*x90*x97) * ex93 + (x37*x79 - x37*x79*x92 + x37*x79*x92*x97 - x37*x79*x97 + x37*x82 - x37*x82*x92 + x37*x82*x92*x97 - x37*x82*x97 - x37*x83 + x37*x83*x92 - x37*x83*x92*x97 + x37*x83*x97) * ex90 + (-x37*x87 + x37*x87*x97 + x37*x89 - x37*x89*x92 + x37*x89*x92*x97 - x37*x89*x97 + x37*x92 - x37*x92*x97) * ex83

/-- Battery covers heat  losses and storage -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((4:ℝ) * (((s 3) - (n 3)) - ((n 29) - (s 29)))) = ((n 21) + (n 23))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 29 rfl)]
  exact core3 (g.valR s u 3) (g.valR s u 29) (g.valR s u 35) (g.valR s u 37) (g.valR s u 79) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 87) (g.valR s u 89) (g.valR s u 90) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (g.valR s u 118) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 132) (g.valR s u 133) _ _ (4:ℝ) _ _ _ (Graph.row wf s u 1 35 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 49 83 (.bin .add 79 82) rfl rfl) (Graph.row wf s u 50 84 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 56 90 (.bin .sub 35 89) rfl rfl) (Graph.row wf s u 59 93 (.bin .sub 35 92) rfl rfl) (Graph.row wf s u 60 94 (.bin .mul 90 93) rfl rfl) (Graph.row wf s u 61 95 (.bin .add 87 94) rfl rfl) (Graph.row wf s u 64 98 (.bin .sub 35 97) rfl rfl) (Graph.row wf s u 65 99 (.bin .mul 37 98) rfl rfl) (Graph.row wf s u 66 100 (.bin .sub 35 95) rfl rfl) (Graph.row wf s u 67 101 (.bin .mul 99 100) rfl rfl) (Graph.row wf s u 68 102 (.bin .mul 83 101) rfl rfl) (Graph.row wf s u 69 103 (.bin .mul 84 102) rfl rfl) (Graph.row wf s u 70 104 (.bin .sub 3 103) rfl rfl) (Graph.row wf s u 84 118 (.bin .mul 79 101) rfl rfl) (Graph.row wf s u 88 122 (.bin .mul 82 101) rfl rfl) (Graph.row wf s u 89 123 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 90 124 (.bin .mul 118 123) rfl rfl) (Graph.row wf s u 91 125 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 92 126 (.bin .mul 84 118) rfl rfl) (Graph.row wf s u 93 127 (.bin .mul 122 125) rfl rfl) (Graph.row wf s u 94 128 (.bin .add 126 127) rfl rfl) (Graph.row wf s u 98 132 (.bin .mul 84 127) rfl rfl) (Graph.row wf s u 99 133 (.bin .add 29 132) rfl rfl) rfl rfl (by norm_num) rfl rfl rfl

theorem core4 (u3 x35 x37 x39 x41 x42 x76 x77 x78 x79 x80 x81 x82 x83 x87 x89 x90 x92 x93 x94 x95 x97 x98 x99 x100 x101 x102 x107 x108 x109 x110 x111 x112 x113 x121 y0 y1 y2 y3 y4 : ℝ)
    (ex35 : x35 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex42 : x42 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex76 : x76 = (u3 * u3))
    (ex77 : x77 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex78 : x78 = (x76 * x77))
    (ex79 : x79 = (x39 * x78))
    (ex80 : x80 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex81 : x81 = (x76 * x80))
    (ex82 : x82 = (x41 * x81))
    (ex83 : x83 = (x79 + x82))
    (ex90 : x90 = (x35 - x89))
    (ex93 : x93 = (x35 - x92))
    (ex94 : x94 = (x90 * x93))
    (ex95 : x95 = (x87 + x94))
    (ex98 : x98 = (x35 - x97))
    (ex99 : x99 = (x37 * x98))
    (ex100 : x100 = (x35 - x95))
    (ex101 : x101 = (x99 * x100))
    (ex102 : x102 = (x83 * x101))
    (ex107 : x107 = (u3 * x77))
    (ex108 : x108 = (x39 * x107))
    (ex109 : x109 = (u3 * x80))
    (ex110 : x110 = (x42 * x109))
    (ex111 : x111 = (x41 * x110))
    (ex112 : x112 = (x108 + x111))
    (ex113 : x113 = (x101 * x112))
    (ex121 : x121 = (x101 * x111))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x102 * y0))
    (ey2 : y2 = (x113 * y0))
    (ey3 : y3 = (y2 - x121))
    (ey4 : y4 = (u3 * y3))
    : y1 = y4 := by
  norm_num at ex35 ex42 ex77 ex80 ey0
  linear_combination (-1) * ey4 + (-u3) * ey3 + (-u3) * ey2 + (-u3*x113 + x102) * ey0 + ey1 + (u3) * ex121 + (-2*u3) * ex113 + (-2*u3*x101) * ex112 + (-u3*x101) * ex111 + (-u3*x101*x41) * ex110 + (-u3*x101*x109*x41) * ex42 + (-2*u3*x101*x41) * ex109 + (-2*u3^(2:ℕ)*x101*x41 - 2*x37*x41*x76*x87 + 2*x37*x41*x76*x87*x97 + 2*x37*x41*x76*x89 - 2*x37*x41*x76*x89*x92 + 2*x37*x41*x76*x89*x92*x97 - 2*x37*x41*x76*x89*x97 + 2*x37*x41*x76*x92 - 2*x37*x41*x76*x92*x97) * ex80 + (-2*u3*x101) * ex108 + (-2*u3*x101*x39) * ex107 + (-2*u3^(2:ℕ)*x101*x39 - 2*x37*x39*x76*x87 + 2*x37*x39*x76*x87*x97 + 2*x37*x39*x76*x89 - 2*x37*x39*x76*x89*x92 + 2*x37*x39*x76*x89*x92*x97 - 2*x37*x39*x76*x89*x97 + 2*x37*x39*x76*x92 - 2*x37*x39*x76*x92*x97) * ex77 + (2) * ex102 + (-1/4*u3^(2:ℕ)*x39 - 1/8*u3^(2:ℕ)*x41 + 2*x83) * ex101 + (-1/4*u3^(2:ℕ)*x39*x99 - 1/8*u3^(2:ℕ)*x41*x99 + 2*x83*x99) * ex100 + (1/4*u3^(2:ℕ)*x37*x39*x90 - 1/4*u3^(2:ℕ)*x37*x39*x90*x97 - 1/4*u3^(2:ℕ)*x37*x39*x92 + 1/4*u3^(2:ℕ)*x37*x39*x92*x97 + 1/4*u3^(2:ℕ)*x37*x39*x95 - 1/4*u3^(2:ℕ)*x37*x39*x97 + 1/8*u3^(2:ℕ)*x37*x41*x90 - 1/8*u3^(2:ℕ)*x37*x41*x90*x97 - 1/8*u3^(2:ℕ)*x37*x41*x92 + 1/8*u3^(2:ℕ)*x37*x41*x92*x97 + 1/8*u3^(2:ℕ)*x37*x41*x95 - 1/8*u3^(2:ℕ)*x37*x41*x97 - 1/4*u3^(2:ℕ)*x39*x99 - 1/8*u3^(2:ℕ)*x41*x99 - 2*x37*x83*x90 + 2*x37*x83*x90*x97 + 2*x37*x83*x92 - 2*x37*x83*x92*x97 - 2*x37*x83*x95 + 2*x37*x83*x97 + 2*x83*x99) * ex35 + (-1/4*u3^(2:ℕ)*x39 + 1/4*u3^(2:ℕ)*x39*x95 - 1/8*u3^(2:ℕ)*x41 + 1/8*u3^(2:ℕ)*x41*x95 + 2*x83 - 2*x83*x95) * ex99 + (-1/4*u3^(2:ℕ)*x37*x39 + 1/4*u3^(2:ℕ)*x37*x39*x95 - 1/8*u3^(2:ℕ)*x37*x41 + 1/8*u3^(2:ℕ)*x37*x41*x95 + 2*x37*x83 - 2*x37*x83*x95) * ex98 + (1/4*u3^(2:ℕ)*x37*x39 - 1/4*u3^(2:ℕ)*x37*x39*x97 + 1/8*u3^(2:ℕ)*x37*x41 - 1/8*u3^(2:ℕ)*x37*x41*x97 - 2*x37*x83 + 2*x37*x83*x97) * ex95 + (1/4*u3^(2:ℕ)*x37*x39 - 1/4*u3^(2:ℕ)*x37*x39*x97 + 1/8*u3^(2:ℕ)*x37*x41 - 1/8*u3^(2:ℕ)*x37*x41*x97 - 2*x37*x83 + 2*x37*x83*x97) * ex94 + (1/4*u3^(2:ℕ)*x37*x39*x90 - 1/4*u3^(2:ℕ)*x37*x39*x90*x97 + 1/8*u3^(2:ℕ)*x37*x41*x90 - 1/8*u3^(2:ℕ)*x37*x41*x90*x97 - 2*x37*x83*x90 + 2*x37*x83*x90*x97) * ex93 + (1/4*u3^(2:ℕ)*x37*x39 - 1/4*u3^(2:ℕ)*x37*x39*x92 + 1/4*u3^(2:ℕ)*x37*x39*x92*x97 - 1/4*u3^(2:ℕ)*x37*x39*x97 + 1/8*u3^(2:ℕ)*x37*x41 - 1/8*u3^(2:ℕ)*x37*x41*x92 + 1/8*u3^(2:ℕ)*x37*x41*x92*x97 - 1/8*u3^(2:ℕ)*x37*x41*x97 - 2*x37*x83 + 2*x37*x83*x92 - 2*x37*x83*x92*x97 + 2*x37*x83*x97) * ex90 + (-2*x37*x87 + 2*x37*x87*x97 + 2*x37*x89 - 2*x37*x89*x92 + 2*x37*x89*x92*x97 - 2*x37*x89*x97 + 2*x37*x92 - 2*x37*x92*x97) * ex83 + (-2*x37*x87 + 2*x37*x87*x97 + 2*x37*x89 - 2*x37*x89*x92 + 2*x37*x89*x92*x97 - 2*x37*x89*x97 + 2*x37*x92 - 2*x37*x92*x97) * ex82 + (-2*x37*x41*x87 + 2*x37*x41*x87*x97 + 2*x37*x41*x89 - 2*x37*x41*x89*x92 + 2*x37*x41*x89*x92*x97 - 2*x37*x41*x89*x97 + 2*x37*x41*x92 - 2*x37*x41*x92*x97) * ex81 + (-2*x37*x87 + 2*x37*x87*x97 + 2*x37*x89 - 2*x37*x89*x92 + 2*x37*x89*x92*x97 - 2*x37*x89*x97 + 2*x37*x92 - 2*x37*x92*x97) * ex79 + (-2*x37*x39*x87 + 2*x37*x39*x87*x97 + 2*x37*x39*x89 - 2*x37*x39*x89*x92 + 2*x37*x39*x89*x92*x97 - 2*x37*x39*x89*x97 + 2*x37*x39*x92 - 2*x37*x39*x92*x97) * ex78 + (-1/4*x37*x39*x87 + 1/4*x37*x39*x87*x97 + 1/4*x37*x39*x89 - 1/4*x37*x39*x89*x92 + 1/4*x37*x39*x89*x92*x97 - 1/4*x37*x39*x89*x97 + 1/4*x37*x39*x92 - 1/4*x37*x39*x92*x97 - 1/8*x37*x41*x87 + 1/8*x37*x41*x87*x97 + 1/8*x37*x41*x89 - 1/8*x37*x41*x89*x92 + 1/8*x37*x41*x89*x92*x97 - 1/8*x37*x41*x89*x97 + 1/8*x37*x41*x92 - 1/8*x37*x41*x92*x97) * ex76

/-- Branch power factors account for real power -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 9) * (2:ℝ)) = ((u 3) * (((n 8) * (2:ℝ)) - (n 18)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 3 33 rfl rfl)]
  exact core4 (g.valR s u 33) (g.valR s u 35) (g.valR s u 37) (g.valR s u 39) (g.valR s u 41) (g.valR s u 42) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 87) (g.valR s u 89) (g.valR s u 90) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (g.valR s u 121) (2:ℝ) _ _ _ _ (Graph.row wf s u 1 35 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 42 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 42 76 (.bin .mul 33 33) rfl rfl) (Graph.row wf s u 43 77 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 44 78 (.bin .mul 76 77) rfl rfl) (Graph.row wf s u 45 79 (.bin .mul 39 78) rfl rfl) (Graph.row wf s u 46 80 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 47 81 (.bin .mul 76 80) rfl rfl) (Graph.row wf s u 48 82 (.bin .mul 41 81) rfl rfl) (Graph.row wf s u 49 83 (.bin .add 79 82) rfl rfl) (Graph.row wf s u 56 90 (.bin .sub 35 89) rfl rfl) (Graph.row wf s u 59 93 (.bin .sub 35 92) rfl rfl) (Graph.row wf s u 60 94 (.bin .mul 90 93) rfl rfl) (Graph.row wf s u 61 95 (.bin .add 87 94) rfl rfl) (Graph.row wf s u 64 98 (.bin .sub 35 97) rfl rfl) (Graph.row wf s u 65 99 (.bin .mul 37 98) rfl rfl) (Graph.row wf s u 66 100 (.bin .sub 35 95) rfl rfl) (Graph.row wf s u 67 101 (.bin .mul 99 100) rfl rfl) (Graph.row wf s u 68 102 (.bin .mul 83 101) rfl rfl) (Graph.row wf s u 73 107 (.bin .mul 33 77) rfl rfl) (Graph.row wf s u 74 108 (.bin .mul 39 107) rfl rfl) (Graph.row wf s u 75 109 (.bin .mul 33 80) rfl rfl) (Graph.row wf s u 76 110 (.bin .mul 42 109) rfl rfl) (Graph.row wf s u 77 111 (.bin .mul 41 110) rfl rfl) (Graph.row wf s u 78 112 (.bin .add 108 111) rfl rfl) (Graph.row wf s u 79 113 (.bin .mul 101 112) rfl rfl) (Graph.row wf s u 87 121 (.bin .mul 101 111) rfl rfl) (by norm_num) rfl rfl rfl rfl

theorem core5 (x35 x37 x79 x82 x83 x84 x87 x89 x90 x92 x93 x94 x95 x97 x98 x99 x100 x101 x102 x118 x122 x123 x124 x125 x126 x127 x128 x129 x130 x131 y0 : ℝ)
    (ex35 : x35 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = (x79 + x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex90 : x90 = (x35 - x89))
    (ex93 : x93 = (x35 - x92))
    (ex94 : x94 = (x90 * x93))
    (ex95 : x95 = (x87 + x94))
    (ex98 : x98 = (x35 - x97))
    (ex99 : x99 = (x37 * x98))
    (ex100 : x100 = (x35 - x95))
    (ex101 : x101 = (x99 * x100))
    (ex102 : x102 = (x83 * x101))
    (ex118 : x118 = (x79 * x101))
    (ex122 : x122 = (x82 * x101))
    (ex123 : x123 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex124 : x124 = (x118 * x123))
    (ex125 : x125 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex126 : x126 = (x84 * x118))
    (ex127 : x127 = (x122 * x125))
    (ex128 : x128 = (x126 + x127))
    (ex129 : x129 = (x124 + x128))
    (ex130 : x130 = (x127 + x129))
    (ex131 : x131 = (x102 - x130))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : x131 = y0 := by
  norm_num at ex123 ex125 ex35 ex84 ey0
  linear_combination (-1) * ey0 + ex131 + (-1) * ex130 + (-1) * ex129 + (-1) * ex128 + (-2) * ex127 + (-2*x122) * ex125 + (-1) * ex126 + (-x118) * ex84 + (-1) * ex124 + (-x118) * ex123 + (-1) * ex122 + (-1) * ex118 + ex102 + (-x79 - x82 + x83) * ex101 + (-x79*x99 - x82*x99 + x83*x99) * ex100 + (x37*x79*x90 - x37*x79*x90*x97 - x37*x79*x92 + x37*x79*x92*x97 + x37*x79*x95 - x37*x79*x97 + x37*x82*x90 - x37*x82*x90*x97 - x37*x82*x92 + x37*x82*x92*x97 + x37*x82*x95 - x37*x82*x97 - x37*x83*x90 + x37*x83*x90*x97 + x37*x83*x92 - x37*x83*x92*x97 - x37*x83*x95 + x37*x83*x97 - x79*x99 - x82*x99 + x83*x99) * ex35 + (-x79 + x79*x95 - x82 + x82*x95 + x83 - x83*x95) * ex99 + (-x37*x79 + x37*x79*x95 - x37*x82 + x37*x82*x95 + x37*x83 - x37*x83*x95) * ex98 + (x37*x79 - x37*x79*x97 + x37*x82 - x37*x82*x97 - x37*x83 + x37*x83*x97) * ex95 + (x37*x79 - x37*x79*x97 + x37*x82 - x37*x82*x97 - x37*x83 + x37*x83*x97) * ex94 + (x37*x79*x90 - x37*x79*x90*x97 + x37*x82*x90 - x37*x82*x90*x97 - x37*x83*x90 + x37*x83*x90*x97) * ex93 + (x37*x79 - x37*x79*x92 + x37*x79*x92*x97 - x37*x79*x97 + x37*x82 - x37*x82*x92 + x37*x82*x92*x97 - x37*x82*x97 - x37*x83 + x37*x83*x92 - x37*x83*x92*x97 + x37*x83*x97) * ex90 + (-x37*x87 + x37*x87*x97 + x37*x89 - x37*x89*x92 + x37*x89*x92*x97 - x37*x89*x97 + x37*x92 - x37*x92*x97) * ex83

/-- Conversion residual vanishes -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 28) = (0:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 35) (g.valR s u 37) (g.valR s u 79) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 87) (g.valR s u 89) (g.valR s u 90) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 118) (g.valR s u 122) (g.valR s u 123) (g.valR s u 124) (g.valR s u 125) (g.valR s u 126) (g.valR s u 127) (g.valR s u 128) (g.valR s u 129) (g.valR s u 130) (g.valR s u 131) (0:ℝ) (Graph.row wf s u 1 35 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 49 83 (.bin .add 79 82) rfl rfl) (Graph.row wf s u 50 84 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 56 90 (.bin .sub 35 89) rfl rfl) (Graph.row wf s u 59 93 (.bin .sub 35 92) rfl rfl) (Graph.row wf s u 60 94 (.bin .mul 90 93) rfl rfl) (Graph.row wf s u 61 95 (.bin .add 87 94) rfl rfl) (Graph.row wf s u 64 98 (.bin .sub 35 97) rfl rfl) (Graph.row wf s u 65 99 (.bin .mul 37 98) rfl rfl) (Graph.row wf s u 66 100 (.bin .sub 35 95) rfl rfl) (Graph.row wf s u 67 101 (.bin .mul 99 100) rfl rfl) (Graph.row wf s u 68 102 (.bin .mul 83 101) rfl rfl) (Graph.row wf s u 84 118 (.bin .mul 79 101) rfl rfl) (Graph.row wf s u 88 122 (.bin .mul 82 101) rfl rfl) (Graph.row wf s u 89 123 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 90 124 (.bin .mul 118 123) rfl rfl) (Graph.row wf s u 91 125 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 92 126 (.bin .mul 84 118) rfl rfl) (Graph.row wf s u 93 127 (.bin .mul 122 125) rfl rfl) (Graph.row wf s u 94 128 (.bin .add 126 127) rfl rfl) (Graph.row wf s u 95 129 (.bin .add 124 128) rfl rfl) (Graph.row wf s u 96 130 (.bin .add 127 129) rfl rfl) (Graph.row wf s u 97 131 (.bin .sub 102 130) rfl rfl) (by norm_num)

theorem core6 (x34 x35 x37 x75 x83 x96 x97 x98 x99 x100 x101 x102 y0 y1 : ℝ)
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex96 : x96 = |x75|)
    (ex97a : x34 < x96 → x97 = x35)
    (ex98 : x98 = (x35 - x97))
    (ex99 : x99 = (x37 * x98))
    (ex101 : x101 = (x99 * x100))
    (ex102 : x102 = (x83 * x101))
    (ey0 : y0 = (x75 * x102))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 = y1 := by
  have off : x75 * x98 = 0 := by
    by_cases hx : x75 = 0
    · simp [hx]
    · have h : x34 < x96 := by simpa [ex34, ex96] using abs_pos.mpr hx
      rw [ex98, ex97a h]; ring
  have off0 : x75 * x99 = 0 := by rw [ex99]; linear_combination x37 * off
  have off1 : x75 * x101 = 0 := by rw [ex101]; linear_combination x100 * off0
  have off2 : x75 * x102 = 0 := by rw [ex102]; linear_combination x83 * off1
  have zero : y1 = 0 := by norm_num [ey1]
  rw [ey0, zero]; linear_combination off2

/-- A fault prevents delivery -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((n 2) * (n 9)) = (0:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 34) (g.valR s u 35) (g.valR s u 37) (g.valR s u 75) (g.valR s u 83) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) _ (0:ℝ) (Graph.row wf s u 0 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 62 96 (.una .abs 75) rfl rfl) (fun h => ite_yes (Graph.row wf s u 63 97 (.ite .gt 96 34 35 34) rfl rfl) h) (Graph.row wf s u 64 98 (.bin .sub 35 97) rfl rfl) (Graph.row wf s u 65 99 (.bin .mul 37 98) rfl rfl) (Graph.row wf s u 67 101 (.bin .mul 99 100) rfl rfl) (Graph.row wf s u 68 102 (.bin .mul 83 101) rfl rfl) rfl (by norm_num)

theorem core7 (s3 u0 u3 x34 x35 x36 x37 x38 x39 x40 x41 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 y0 : ℝ)
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex36a : x34 < u3 → x36 = x35)
    (ex36b : u3 ≤ x34 → x36 = x34)
    (ex37 : x37 = (u0 * x36))
    (ex39a : x34 < x38 → x39 = x35)
    (ex39b : x38 ≤ x34 → x39 = x34)
    (ex41a : x34 < x40 → x41 = x35)
    (ex41b : x40 ≤ x34 → x41 = x34)
    (ex76 : x76 = (u3 * u3))
    (ex77 : x77 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex78 : x78 = (x76 * x77))
    (ex79 : x79 = (x39 * x78))
    (ex80 : x80 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex81 : x81 = (x76 * x80))
    (ex82 : x82 = (x41 * x81))
    (ex83 : x83 = (x79 + x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex85 : x85 = (x83 * x84))
    (ex86 : x86 = (x85 - s3))
    (ex87a : x34 < x86 → x87 = x35)
    (ex87b : x86 ≤ x34 → x87 = x34)
    (ex91 : x91 = |x83|)
    (ex92a : x34 < x91 → x92 = x35)
    (ex93 : x93 = (x35 - x92))
    (ex94 : x94 = (x90 * x93))
    (ex95 : x95 = (x87 + x94))
    (ex97a : x34 < x96 → x97 = x35)
    (ex97b : x96 ≤ x34 → x97 = x34)
    (ex98 : x98 = (x35 - x97))
    (ex99 : x99 = (x37 * x98))
    (ex100 : x100 = (x35 - x95))
    (ex101 : x101 = (x99 * x100))
    (ex102 : x102 = (x83 * x101))
    (ex103 : x103 = (x84 * x102))
    (ex104 : x104 = (s3 - x103))
    (g6 : x34 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g12 : x34 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g13 : u0 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (g18 : x34 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x104 := by
  have off : x83 * x93 = 0 := by
    by_cases hx : x83 = 0
    · simp [hx]
    · have h : x34 < x91 := by simpa [ex34, ex91] using abs_pos.mpr hx
      rw [ex93, ex92a h]; ring
  have lou0 : 0 ≤ u0 := (by simpa [ex34] using g12)
  have lox36 : 0 ≤ x36 := by
    rcases lt_or_ge x34 u3 with h | h
    · norm_num [ex36a h, ex35]
    · norm_num [ex36b h, ex34]
  have lox37 : 0 ≤ x37 := by rw [ex37]; exact mul_nonneg lou0 lox36
  have hix97 : x97 ≤ 1 := by
    rcases lt_or_ge x34 x96 with h | h
    · norm_num [ex97a h, ex35]
    · norm_num [ex97b h, ex34]
  have lox98 : 0 ≤ x98 := by simpa [ex98, ex35] using sub_nonneg.mpr hix97
  have lox99 : 0 ≤ x99 := by rw [ex99]; exact mul_nonneg lox37 lox98
  have hiu0 : u0 ≤ 1 := (by simpa [ex35] using g13)
  have hix36 : x36 ≤ 1 := by
    rcases lt_or_ge x34 u3 with h | h
    · norm_num [ex36a h, ex35]
    · norm_num [ex36b h, ex34]
  have hix37 : x37 ≤ 1 := by
    rw [ex37]
    exact (mul_le_mul_of_nonneg_left hix36 lou0).trans (by simpa using hiu0)
  have lox97 : 0 ≤ x97 := by
    rcases lt_or_ge x34 x96 with h | h
    · norm_num [ex97a h, ex35]
    · norm_num [ex97b h, ex34]
  have hix98 : x98 ≤ 1 := by simpa [ex98, ex35] using sub_le_self (1:ℝ) lox97
  have hix99 : x99 ≤ 1 := by
    rw [ex99]
    exact (mul_le_mul_of_nonneg_left hix98 lox37).trans (by simpa using hix37)
  have lox39 : 0 ≤ x39 := by
    rcases lt_or_ge x34 x38 with h | h
    · norm_num [ex39a h, ex35]
    · norm_num [ex39b h, ex34]
  have lou3 : 0 ≤ u3 := (by simpa [ex34] using g18)
  have lox76 : 0 ≤ x76 := by rw [ex76]; exact mul_nonneg lou3 lou3
  have lox77 : 0 ≤ x77 := by norm_num [ex77]
  have lox78 : 0 ≤ x78 := by rw [ex78]; exact mul_nonneg lox76 lox77
  have lox79 : 0 ≤ x79 := by rw [ex79]; exact mul_nonneg lox39 lox78
  have lox41 : 0 ≤ x41 := by
    rcases lt_or_ge x34 x40 with h | h
    · norm_num [ex41a h, ex35]
    · norm_num [ex41b h, ex34]
  have lox80 : 0 ≤ x80 := by norm_num [ex80]
  have lox81 : 0 ≤ x81 := by rw [ex81]; exact mul_nonneg lox76 lox80
  have lox82 : 0 ≤ x82 := by rw [ex82]; exact mul_nonneg lox41 lox81
  have lox83 : 0 ≤ x83 := by rw [ex83]; exact add_nonneg lox79 lox82
  have lox84 : 0 ≤ x84 := by norm_num [ex84]
  have lox85 : 0 ≤ x85 := by rw [ex85]; exact mul_nonneg lox83 lox84
  have los3 : 0 ≤ s3 := (by simpa [ex34] using g6)
  have unit : x35 = 1 := by norm_num [ex35]
  have bill : x103 = x99 * ((1 - x87) * x85) := by
    rw [ex103, ex102, ex101, ex100, ex95, ex94, ex85, unit]
    linear_combination (-x99 * x84 * x90) * off
  have paid : 0 ≤ (1 - x87) * x85 ∧ (1 - x87) * x85 ≤ s3 := by
    rcases lt_or_ge x34 x86 with h | h
    · simpa [ex87a h, ex35] using los3
    · have ok : x85 ≤ s3 := sub_nonpos.mp (by simpa [ex86, ex34] using h)
      simpa [ex87b h, ex34] using And.intro lox85 ok
  have cap : 0 ≤ x103 ∧ x103 ≤ s3 := by
    rw [bill]
    exact ⟨mul_nonneg lox99 paid.1, (mul_le_mul_of_nonneg_right hix99 paid.1).trans
      (by simpa using paid.2)⟩
  simpa [ey0, ex104] using sub_nonneg.mpr cap.2

/-- Battery energy stays nonnegative -/
def Fact7 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 3)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 3) (g.valR s u 30) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 104) (0:ℝ) (Graph.row wf s u 0 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 35 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 2 36 (.ite .gt 33 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 2 36 (.ite .gt 33 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 3 37 (.bin .mul 30 36) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 39 (.ite .gt 38 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 39 (.ite .gt 38 34 35 34) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 7 41 (.ite .gt 40 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 7 41 (.ite .gt 40 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 42 76 (.bin .mul 33 33) rfl rfl) (Graph.row wf s u 43 77 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 44 78 (.bin .mul 76 77) rfl rfl) (Graph.row wf s u 45 79 (.bin .mul 39 78) rfl rfl) (Graph.row wf s u 46 80 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 47 81 (.bin .mul 76 80) rfl rfl) (Graph.row wf s u 48 82 (.bin .mul 41 81) rfl rfl) (Graph.row wf s u 49 83 (.bin .add 79 82) rfl rfl) (Graph.row wf s u 50 84 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 51 85 (.bin .mul 83 84) rfl rfl) (Graph.row wf s u 52 86 (.bin .sub 85 3) rfl rfl) (fun h => ite_yes (Graph.row wf s u 53 87 (.ite .gt 86 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 53 87 (.ite .gt 86 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 57 91 (.una .abs 83) rfl rfl) (fun h => ite_yes (Graph.row wf s u 58 92 (.ite .gt 91 34 35 34) rfl rfl) h) (Graph.row wf s u 59 93 (.bin .sub 35 92) rfl rfl) (Graph.row wf s u 60 94 (.bin .mul 90 93) rfl rfl) (Graph.row wf s u 61 95 (.bin .add 87 94) rfl rfl) (fun h => ite_yes (Graph.row wf s u 63 97 (.ite .gt 96 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 63 97 (.ite .gt 96 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 64 98 (.bin .sub 35 97) rfl rfl) (Graph.row wf s u 65 99 (.bin .mul 37 98) rfl rfl) (Graph.row wf s u 66 100 (.bin .sub 35 95) rfl rfl) (Graph.row wf s u 67 101 (.bin .mul 99 100) rfl rfl) (Graph.row wf s u 68 102 (.bin .mul 83 101) rfl rfl) (Graph.row wf s u 69 103 (.bin .mul 84 102) rfl rfl) (Graph.row wf s u 70 104 (.bin .sub 3 103) rfl rfl) (h.get 6 ⟨.ge, 3, 34⟩ rfl) (h.get 12 ⟨.ge, 30, 34⟩ rfl) (h.get 13 ⟨.le, 30, 35⟩ rfl) (h.get 18 ⟨.ge, 33, 34⟩ rfl) (by norm_num)

theorem core8 (s3 s4 u0 u3 x34 x35 x36 x37 x38 x39 x40 x41 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x105 : ℝ)
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex36a : x34 < u3 → x36 = x35)
    (ex36b : u3 ≤ x34 → x36 = x34)
    (ex37 : x37 = (u0 * x36))
    (ex39a : x34 < x38 → x39 = x35)
    (ex39b : x38 ≤ x34 → x39 = x34)
    (ex41a : x34 < x40 → x41 = x35)
    (ex41b : x40 ≤ x34 → x41 = x34)
    (ex76 : x76 = (u3 * u3))
    (ex77 : x77 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex78 : x78 = (x76 * x77))
    (ex79 : x79 = (x39 * x78))
    (ex80 : x80 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex81 : x81 = (x76 * x80))
    (ex82 : x82 = (x41 * x81))
    (ex83 : x83 = (x79 + x82))
    (ex84 : x84 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex85 : x85 = (x83 * x84))
    (ex86 : x86 = (x85 - s3))
    (ex87a : x34 < x86 → x87 = x35)
    (ex87b : x86 ≤ x34 → x87 = x34)
    (ex91 : x91 = |x83|)
    (ex92a : x34 < x91 → x92 = x35)
    (ex93 : x93 = (x35 - x92))
    (ex94 : x94 = (x90 * x93))
    (ex95 : x95 = (x87 + x94))
    (ex97a : x34 < x96 → x97 = x35)
    (ex97b : x96 ≤ x34 → x97 = x34)
    (ex98 : x98 = (x35 - x97))
    (ex99 : x99 = (x37 * x98))
    (ex100 : x100 = (x35 - x95))
    (ex101 : x101 = (x99 * x100))
    (ex102 : x102 = (x83 * x101))
    (ex103 : x103 = (x84 * x102))
    (ex105 : x105 = (s4 + x103))
    (g6 : x34 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g12 : x34 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g13 : u0 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (g18 : x34 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    : s4 ≤ x105 := by
  have off : x83 * x93 = 0 := by
    by_cases hx : x83 = 0
    · simp [hx]
    · have h : x34 < x91 := by simpa [ex34, ex91] using abs_pos.mpr hx
      rw [ex93, ex92a h]; ring
  have lou0 : 0 ≤ u0 := (by simpa [ex34] using g12)
  have lox36 : 0 ≤ x36 := by
    rcases lt_or_ge x34 u3 with h | h
    · norm_num [ex36a h, ex35]
    · norm_num [ex36b h, ex34]
  have lox37 : 0 ≤ x37 := by rw [ex37]; exact mul_nonneg lou0 lox36
  have hix97 : x97 ≤ 1 := by
    rcases lt_or_ge x34 x96 with h | h
    · norm_num [ex97a h, ex35]
    · norm_num [ex97b h, ex34]
  have lox98 : 0 ≤ x98 := by simpa [ex98, ex35] using sub_nonneg.mpr hix97
  have lox99 : 0 ≤ x99 := by rw [ex99]; exact mul_nonneg lox37 lox98
  have hiu0 : u0 ≤ 1 := (by simpa [ex35] using g13)
  have hix36 : x36 ≤ 1 := by
    rcases lt_or_ge x34 u3 with h | h
    · norm_num [ex36a h, ex35]
    · norm_num [ex36b h, ex34]
  have hix37 : x37 ≤ 1 := by
    rw [ex37]
    exact (mul_le_mul_of_nonneg_left hix36 lou0).trans (by simpa using hiu0)
  have lox97 : 0 ≤ x97 := by
    rcases lt_or_ge x34 x96 with h | h
    · norm_num [ex97a h, ex35]
    · norm_num [ex97b h, ex34]
  have hix98 : x98 ≤ 1 := by simpa [ex98, ex35] using sub_le_self (1:ℝ) lox97
  have hix99 : x99 ≤ 1 := by
    rw [ex99]
    exact (mul_le_mul_of_nonneg_left hix98 lox37).trans (by simpa using hix37)
  have lox39 : 0 ≤ x39 := by
    rcases lt_or_ge x34 x38 with h | h
    · norm_num [ex39a h, ex35]
    · norm_num [ex39b h, ex34]
  have lou3 : 0 ≤ u3 := (by simpa [ex34] using g18)
  have lox76 : 0 ≤ x76 := by rw [ex76]; exact mul_nonneg lou3 lou3
  have lox77 : 0 ≤ x77 := by norm_num [ex77]
  have lox78 : 0 ≤ x78 := by rw [ex78]; exact mul_nonneg lox76 lox77
  have lox79 : 0 ≤ x79 := by rw [ex79]; exact mul_nonneg lox39 lox78
  have lox41 : 0 ≤ x41 := by
    rcases lt_or_ge x34 x40 with h | h
    · norm_num [ex41a h, ex35]
    · norm_num [ex41b h, ex34]
  have lox80 : 0 ≤ x80 := by norm_num [ex80]
  have lox81 : 0 ≤ x81 := by rw [ex81]; exact mul_nonneg lox76 lox80
  have lox82 : 0 ≤ x82 := by rw [ex82]; exact mul_nonneg lox41 lox81
  have lox83 : 0 ≤ x83 := by rw [ex83]; exact add_nonneg lox79 lox82
  have lox84 : 0 ≤ x84 := by norm_num [ex84]
  have lox85 : 0 ≤ x85 := by rw [ex85]; exact mul_nonneg lox83 lox84
  have los3 : 0 ≤ s3 := (by simpa [ex34] using g6)
  have unit : x35 = 1 := by norm_num [ex35]
  have bill : x103 = x99 * ((1 - x87) * x85) := by
    rw [ex103, ex102, ex101, ex100, ex95, ex94, ex85, unit]
    linear_combination (-x99 * x84 * x90) * off
  have paid : 0 ≤ (1 - x87) * x85 ∧ (1 - x87) * x85 ≤ s3 := by
    rcases lt_or_ge x34 x86 with h | h
    · simpa [ex87a h, ex35] using los3
    · have ok : x85 ≤ s3 := sub_nonpos.mp (by simpa [ex86, ex34] using h)
      simpa [ex87b h, ex34] using And.intro lox85 ok
  have cap : 0 ≤ x103 ∧ x103 ≤ s3 := by
    rw [bill]
    exact ⟨mul_nonneg lox99 paid.1, (mul_le_mul_of_nonneg_right hix99 paid.1).trans
      (by simpa using paid.2)⟩
  rw [ex105]; linarith only [cap.1]

/-- Meter never decreases -/
def Fact8 (s u n : Nat → ℝ) : Prop := (s 4) ≤ (n 4)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 4 rfl)]
  exact core8 (g.valR s u 3) (g.valR s u 4) (g.valR s u 30) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 76) (g.valR s u 77) (g.valR s u 78) (g.valR s u 79) (g.valR s u 80) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (g.valR s u 86) (g.valR s u 87) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 102) (g.valR s u 103) (g.valR s u 105) (Graph.row wf s u 0 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 35 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 2 36 (.ite .gt 33 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 2 36 (.ite .gt 33 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 3 37 (.bin .mul 30 36) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 39 (.ite .gt 38 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 39 (.ite .gt 38 34 35 34) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 7 41 (.ite .gt 40 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 7 41 (.ite .gt 40 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 42 76 (.bin .mul 33 33) rfl rfl) (Graph.row wf s u 43 77 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 44 78 (.bin .mul 76 77) rfl rfl) (Graph.row wf s u 45 79 (.bin .mul 39 78) rfl rfl) (Graph.row wf s u 46 80 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 47 81 (.bin .mul 76 80) rfl rfl) (Graph.row wf s u 48 82 (.bin .mul 41 81) rfl rfl) (Graph.row wf s u 49 83 (.bin .add 79 82) rfl rfl) (Graph.row wf s u 50 84 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 51 85 (.bin .mul 83 84) rfl rfl) (Graph.row wf s u 52 86 (.bin .sub 85 3) rfl rfl) (fun h => ite_yes (Graph.row wf s u 53 87 (.ite .gt 86 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 53 87 (.ite .gt 86 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 57 91 (.una .abs 83) rfl rfl) (fun h => ite_yes (Graph.row wf s u 58 92 (.ite .gt 91 34 35 34) rfl rfl) h) (Graph.row wf s u 59 93 (.bin .sub 35 92) rfl rfl) (Graph.row wf s u 60 94 (.bin .mul 90 93) rfl rfl) (Graph.row wf s u 61 95 (.bin .add 87 94) rfl rfl) (fun h => ite_yes (Graph.row wf s u 63 97 (.ite .gt 96 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 63 97 (.ite .gt 96 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 64 98 (.bin .sub 35 97) rfl rfl) (Graph.row wf s u 65 99 (.bin .mul 37 98) rfl rfl) (Graph.row wf s u 66 100 (.bin .sub 35 95) rfl rfl) (Graph.row wf s u 67 101 (.bin .mul 99 100) rfl rfl) (Graph.row wf s u 68 102 (.bin .mul 83 101) rfl rfl) (Graph.row wf s u 69 103 (.bin .mul 84 102) rfl rfl) (Graph.row wf s u 71 105 (.bin .add 4 103) rfl rfl) (h.get 6 ⟨.ge, 3, 34⟩ rfl) (h.get 12 ⟨.ge, 30, 34⟩ rfl) (h.get 13 ⟨.le, 30, 35⟩ rfl) (h.get 18 ⟨.ge, 33, 34⟩ rfl)

theorem core9 (u0 u3 x34 x35 x36 x37 x38 x39 x40 x41 x42 x46 x47 x48 x49 x50 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x77 x80 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x107 x108 x109 x110 x111 x112 x113 y0 : ℝ)
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex36a : x34 < u3 → x36 = x35)
    (ex36b : u3 ≤ x34 → x36 = x34)
    (ex37 : x37 = (u0 * x36))
    (ex39a : x34 < x38 → x39 = x35)
    (ex39b : x38 ≤ x34 → x39 = x34)
    (ex41a : x34 < x40 → x41 = x35)
    (ex41b : x40 ≤ x34 → x41 = x34)
    (ex42 : x42 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex47 : x47 = |x46|)
    (ex48a : x34 < x47 → x48 = x35)
    (ex48b : x47 ≤ x34 → x48 = x34)
    (ex49 : x49 = (x35 - x48))
    (ex50 : x50 = (x37 * x49))
    (ex53a : x34 < x52 → x53 = x35)
    (ex53b : x52 ≤ x34 → x53 = x34)
    (ex54 : x54 = (x35 - x53))
    (ex55 : x55 = ((128:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex56 : x56 = (x55 - u3))
    (ex57b : x56 ≤ x34 → x57 = x34)
    (ex58 : x58 = (x35 - x57))
    (ex59 : x59 = (x41 * x58))
    (ex60 : x60 = ((64:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = (x60 - u3))
    (ex62b : x61 ≤ x34 → x62 = x34)
    (ex63 : x63 = (x35 - x62))
    (ex64 : x64 = (x63 - x58))
    (ex65 : x65 = (x41 * x64))
    (ex66 : x66 = (x58 + x65))
    (ex67 : x67 = (x66 - x59))
    (ex68 : x68 = (x39 * x67))
    (ex69 : x69 = (x59 + x68))
    (ex70 : x70 = (x42 * x54))
    (ex71 : x71 = (x35 - x54))
    (ex72 : x72 = (x69 * x71))
    (ex73 : x73 = (x70 + x72))
    (ex74 : x74 = (x50 * x73))
    (ex75 : x75 = (x46 + x74))
    (ex77 : x77 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex80 : x80 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex87a : x34 < x86 → x87 = x35)
    (ex87b : x86 ≤ x34 → x87 = x34)
    (ex89a : x34 < x88 → x89 = x35)
    (ex89b : x88 ≤ x34 → x89 = x34)
    (ex90 : x90 = (x35 - x89))
    (ex92a : x34 < x91 → x92 = x35)
    (ex92b : x91 ≤ x34 → x92 = x34)
    (ex93 : x93 = (x35 - x92))
    (ex94 : x94 = (x90 * x93))
    (ex95 : x95 = (x87 + x94))
    (ex96 : x96 = |x75|)
    (ex97a : x34 < x96 → x97 = x35)
    (ex97b : x96 ≤ x34 → x97 = x34)
    (ex98 : x98 = (x35 - x97))
    (ex99 : x99 = (x37 * x98))
    (ex100 : x100 = (x35 - x95))
    (ex101 : x101 = (x99 * x100))
    (ex107 : x107 = (u3 * x77))
    (ex108 : x108 = (x39 * x107))
    (ex109 : x109 = (u3 * x80))
    (ex110 : x110 = (x42 * x109))
    (ex111 : x111 = (x41 * x110))
    (ex112 : x112 = (x108 + x111))
    (ex113 : x113 = (x101 * x112))
    (g12 : x34 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g13 : u0 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (g18 : x34 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    : x113 < y0 := by
  have table : x112 < y0 ∨ x69 = 1 := by
    have bitx39 : x39 = 0 ∨ x39 = 1 := by
      rcases lt_or_ge x34 x38 with h | h
      · right; norm_num [ex39a h, ex35]
      · left; norm_num [ex39b h, ex34]
    have bitx41 : x41 = 0 ∨ x41 = 1 := by
      rcases lt_or_ge x34 x40 with h | h
      · right; norm_num [ex41a h, ex35]
      · left; norm_num [ex41b h, ex34]
    rcases bitx39 with mx39 | mx39 <;> rcases bitx41 with mx41 | mx41
    · left; norm_num [mx39, mx41, ex107, ex108, ex109, ex110, ex111, ex112, ex35, ex42, ex58, ex59, ex63, ex64, ex65, ex66, ex67, ex68, ex69, ex77, ex80, ey0]
    · rcases lt_or_ge x34 x56 with h | h
      · left; norm_num [mx39, mx41, ex107, ex108, ex109, ex110, ex111, ex112, ex34, ex35, ex42, ex55, ex56, ex58, ex59, ex63, ex64, ex65, ex66, ex67, ex68, ex69, ex77, ex80, ey0] at h ⊢ <;> linarith only [h]
      · right; norm_num [mx39, mx41, ex107, ex108, ex109, ex110, ex111, ex112, ex34, ex35, ex42, ex55, ex56, ex58, ex59, ex63, ex64, ex65, ex66, ex67, ex68, ex69, ex77, ex80, ey0, ex57b h] <;> ring
    · rcases lt_or_ge x34 x56 with h | h
      · left; norm_num [mx39, mx41, ex107, ex108, ex109, ex110, ex111, ex112, ex34, ex35, ex42, ex55, ex56, ex58, ex59, ex63, ex64, ex65, ex66, ex67, ex68, ex69, ex77, ex80, ey0] at h ⊢ <;> linarith only [h]
      · right; norm_num [mx39, mx41, ex107, ex108, ex109, ex110, ex111, ex112, ex34, ex35, ex42, ex55, ex56, ex58, ex59, ex63, ex64, ex65, ex66, ex67, ex68, ex69, ex77, ex80, ey0, ex57b h] <;> ring
    · rcases lt_or_ge x34 x61 with h | h
      · left; norm_num [mx39, mx41, ex107, ex108, ex109, ex110, ex111, ex112, ex34, ex35, ex42, ex58, ex59, ex60, ex61, ex63, ex64, ex65, ex66, ex67, ex68, ex69, ex77, ex80, ey0] at h ⊢ <;> linarith only [h]
      · right; norm_num [mx39, mx41, ex107, ex108, ex109, ex110, ex111, ex112, ex34, ex35, ex42, ex58, ex59, ex60, ex61, ex63, ex64, ex65, ex66, ex67, ex68, ex69, ex77, ex80, ey0, ex62b h] <;> ring
  have lou0 : 0 ≤ u0 := (by simpa [ex34] using g12)
  have lox36 : 0 ≤ x36 := by
    rcases lt_or_ge x34 u3 with h | h
    · norm_num [ex36a h, ex35]
    · norm_num [ex36b h, ex34]
  have lox37 : 0 ≤ x37 := by rw [ex37]; exact mul_nonneg lou0 lox36
  have hix97 : x97 ≤ 1 := by
    rcases lt_or_ge x34 x96 with h | h
    · norm_num [ex97a h, ex35]
    · norm_num [ex97b h, ex34]
  have lox98 : 0 ≤ x98 := by simpa [ex98, ex35] using sub_nonneg.mpr hix97
  have lox99 : 0 ≤ x99 := by rw [ex99]; exact mul_nonneg lox37 lox98
  have hiu0 : u0 ≤ 1 := (by simpa [ex35] using g13)
  have hix36 : x36 ≤ 1 := by
    rcases lt_or_ge x34 u3 with h | h
    · norm_num [ex36a h, ex35]
    · norm_num [ex36b h, ex34]
  have hix37 : x37 ≤ 1 := by
    rw [ex37]
    exact (mul_le_mul_of_nonneg_left hix36 lou0).trans (by simpa using hiu0)
  have lox97 : 0 ≤ x97 := by
    rcases lt_or_ge x34 x96 with h | h
    · norm_num [ex97a h, ex35]
    · norm_num [ex97b h, ex34]
  have hix98 : x98 ≤ 1 := by simpa [ex98, ex35] using sub_le_self (1:ℝ) lox97
  have hix99 : x99 ≤ 1 := by
    rw [ex99]
    exact (mul_le_mul_of_nonneg_left hix98 lox37).trans (by simpa using hix37)
  have lox87 : 0 ≤ x87 := by
    rcases lt_or_ge x34 x86 with h | h
    · norm_num [ex87a h, ex35]
    · norm_num [ex87b h, ex34]
  have hix89 : x89 ≤ 1 := by
    rcases lt_or_ge x34 x88 with h | h
    · norm_num [ex89a h, ex35]
    · norm_num [ex89b h, ex34]
  have lox90 : 0 ≤ x90 := by simpa [ex90, ex35] using sub_nonneg.mpr hix89
  have hix92 : x92 ≤ 1 := by
    rcases lt_or_ge x34 x91 with h | h
    · norm_num [ex92a h, ex35]
    · norm_num [ex92b h, ex34]
  have lox93 : 0 ≤ x93 := by simpa [ex93, ex35] using sub_nonneg.mpr hix92
  have lox94 : 0 ≤ x94 := by rw [ex94]; exact mul_nonneg lox90 lox93
  have lox95 : 0 ≤ x95 := by rw [ex95]; exact add_nonneg lox87 lox94
  have hix100 : x100 ≤ 1 := by simpa [ex100, ex35] using sub_le_self (1:ℝ) lox95
  have lox39 : 0 ≤ x39 := by
    rcases lt_or_ge x34 x38 with h | h
    · norm_num [ex39a h, ex35]
    · norm_num [ex39b h, ex34]
  have lou3 : 0 ≤ u3 := (by simpa [ex34] using g18)
  have lox77 : 0 ≤ x77 := by norm_num [ex77]
  have lox107 : 0 ≤ x107 := by rw [ex107]; exact mul_nonneg lou3 lox77
  have lox108 : 0 ≤ x108 := by rw [ex108]; exact mul_nonneg lox39 lox107
  have lox41 : 0 ≤ x41 := by
    rcases lt_or_ge x34 x40 with h | h
    · norm_num [ex41a h, ex35]
    · norm_num [ex41b h, ex34]
  have lox42 : 0 ≤ x42 := by norm_num [ex42]
  have lox80 : 0 ≤ x80 := by norm_num [ex80]
  have lox109 : 0 ≤ x109 := by rw [ex109]; exact mul_nonneg lou3 lox80
  have lox110 : 0 ≤ x110 := by rw [ex110]; exact mul_nonneg lox42 lox109
  have lox111 : 0 ≤ x111 := by rw [ex111]; exact mul_nonneg lox41 lox110
  have lox112 : 0 ≤ x112 := by rw [ex112]; exact add_nonneg lox108 lox111
  have hix53 : x53 ≤ 1 := by
    rcases lt_or_ge x34 x52 with h | h
    · norm_num [ex53a h, ex35]
    · norm_num [ex53b h, ex34]
  have lox54 : 0 ≤ x54 := by simpa [ex54, ex35] using sub_nonneg.mpr hix53
  have dead : x75 * x98 = 0 := by
    by_cases hx : x75 = 0
    · simp [hx]
    · have h : x34 < x96 := by simpa [ex34, ex96] using abs_pos.mpr hx
      rw [ex98, ex97a h]; ring
  have held : x46 * x49 = 0 := by
    by_cases hx : x46 = 0
    · simp [hx]
    · have h : x34 < x47 := by simpa [ex34, ex47] using abs_pos.mpr hx
      rw [ex49, ex48a h]; ring
  have bound : x101 ≤ 1 := by
    have eq : x101 = x99 * x100 := by rw [ex101] <;> ring
    rw [eq]; exact (mul_le_mul_of_nonneg_left hix100 lox99).trans (by simpa using hix99)
  rcases table with small | tripped
  · have eq : x113 = x101 * x112 := by rw [ex113] <;> ring
    rw [eq]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound lox112) (by simpa using small)
  · have triggered : 0 < x73 := by
      norm_num [ex73, ex70, ex72, ex71, ex42, ex35, tripped] <;> linarith only [lox54]
    have blocked : x99 = 0 := by
      by_cases hf : x75 = 0
      · have hp : x46 = 0 := by
          by_contra hn
          have no := (mul_eq_zero.mp held).resolve_left hn
          exact hn (by simpa [ex75, ex74, ex50, no] using hf)
        have silent : x47 ≤ x34 := by norm_num [ex47, hp, ex34]
        have ready : x49 = 1 := by norm_num [ex49, ex48b silent, ex35, ex34]
        have off : x37 * x73 = 0 := by
          rw [ex75, hp, ex74, ex50, ready] at hf
          simpa only [zero_add, one_mul, mul_one, mul_comm] using hf
        have no := (mul_eq_zero.mp off).resolve_right triggered.ne'
        simp [ex99, no]
      · have no := (mul_eq_zero.mp dead).resolve_left hf
        simp [ex99, no]
    norm_num [ex113, ex101, blocked, ey0]

/-- Delivered current stays below the fuse limit -/
def Fact9 (s u n : Nat → ℝ) : Prop := (n 8) < (16:ℝ)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  exact core9 (g.valR s u 30) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 77) (g.valR s u 80) (g.valR s u 86) (g.valR s u 87) (g.valR s u 88) (g.valR s u 89) (g.valR s u 90) (g.valR s u 91) (g.valR s u 92) (g.valR s u 93) (g.valR s u 94) (g.valR s u 95) (g.valR s u 96) (g.valR s u 97) (g.valR s u 98) (g.valR s u 99) (g.valR s u 100) (g.valR s u 101) (g.valR s u 107) (g.valR s u 108) (g.valR s u 109) (g.valR s u 110) (g.valR s u 111) (g.valR s u 112) (g.valR s u 113) (16:ℝ) (Graph.row wf s u 0 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 35 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 2 36 (.ite .gt 33 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 2 36 (.ite .gt 33 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 3 37 (.bin .mul 30 36) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 39 (.ite .gt 38 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 39 (.ite .gt 38 34 35 34) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 7 41 (.ite .gt 40 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 7 41 (.ite .gt 40 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 8 42 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 13 47 (.una .abs 46) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 48 (.ite .gt 47 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 48 (.ite .gt 47 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 49 (.bin .sub 35 48) rfl rfl) (Graph.row wf s u 16 50 (.bin .mul 37 49) rfl rfl) (fun h => ite_yes (Graph.row wf s u 19 53 (.ite .gt 52 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 19 53 (.ite .gt 52 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 20 54 (.bin .sub 35 53) rfl rfl) (Graph.row wf s u 21 55 (.lit 0x4060000000000000 (128) 1) rfl rfl) (Graph.row wf s u 22 56 (.bin .sub 55 33) rfl rfl) (fun h => ite_no (Graph.row wf s u 23 57 (.ite .gt 56 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 24 58 (.bin .sub 35 57) rfl rfl) (Graph.row wf s u 25 59 (.bin .mul 41 58) rfl rfl) (Graph.row wf s u 26 60 (.lit 0x4050000000000000 (64) 1) rfl rfl) (Graph.row wf s u 27 61 (.bin .sub 60 33) rfl rfl) (fun h => ite_no (Graph.row wf s u 28 62 (.ite .gt 61 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 63 (.bin .sub 35 62) rfl rfl) (Graph.row wf s u 30 64 (.bin .sub 63 58) rfl rfl) (Graph.row wf s u 31 65 (.bin .mul 41 64) rfl rfl) (Graph.row wf s u 32 66 (.bin .add 58 65) rfl rfl) (Graph.row wf s u 33 67 (.bin .sub 66 59) rfl rfl) (Graph.row wf s u 34 68 (.bin .mul 39 67) rfl rfl) (Graph.row wf s u 35 69 (.bin .add 59 68) rfl rfl) (Graph.row wf s u 36 70 (.bin .mul 42 54) rfl rfl) (Graph.row wf s u 37 71 (.bin .sub 35 54) rfl rfl) (Graph.row wf s u 38 72 (.bin .mul 69 71) rfl rfl) (Graph.row wf s u 39 73 (.bin .add 70 72) rfl rfl) (Graph.row wf s u 40 74 (.bin .mul 50 73) rfl rfl) (Graph.row wf s u 41 75 (.bin .add 46 74) rfl rfl) (Graph.row wf s u 43 77 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 46 80 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (fun h => ite_yes (Graph.row wf s u 53 87 (.ite .gt 86 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 53 87 (.ite .gt 86 34 35 34) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 55 89 (.ite .gt 88 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 55 89 (.ite .gt 88 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 56 90 (.bin .sub 35 89) rfl rfl) (fun h => ite_yes (Graph.row wf s u 58 92 (.ite .gt 91 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 58 92 (.ite .gt 91 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 59 93 (.bin .sub 35 92) rfl rfl) (Graph.row wf s u 60 94 (.bin .mul 90 93) rfl rfl) (Graph.row wf s u 61 95 (.bin .add 87 94) rfl rfl) (Graph.row wf s u 62 96 (.una .abs 75) rfl rfl) (fun h => ite_yes (Graph.row wf s u 63 97 (.ite .gt 96 34 35 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 63 97 (.ite .gt 96 34 35 34) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 64 98 (.bin .sub 35 97) rfl rfl) (Graph.row wf s u 65 99 (.bin .mul 37 98) rfl rfl) (Graph.row wf s u 66 100 (.bin .sub 35 95) rfl rfl) (Graph.row wf s u 67 101 (.bin .mul 99 100) rfl rfl) (Graph.row wf s u 73 107 (.bin .mul 33 77) rfl rfl) (Graph.row wf s u 74 108 (.bin .mul 39 107) rfl rfl) (Graph.row wf s u 75 109 (.bin .mul 33 80) rfl rfl) (Graph.row wf s u 76 110 (.bin .mul 42 109) rfl rfl) (Graph.row wf s u 77 111 (.bin .mul 41 110) rfl rfl) (Graph.row wf s u 78 112 (.bin .add 108 111) rfl rfl) (Graph.row wf s u 79 113 (.bin .mul 101 112) rfl rfl) (h.get 12 ⟨.ge, 30, 34⟩ rfl) (h.get 13 ⟨.le, 30, 35⟩ rfl) (h.get 18 ⟨.ge, 33, 34⟩ rfl) (by norm_num)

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
    Fact9 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 34 115, .test 20, .test 21, .test 22, .test 23, .test 24, .test 25, .test 26, .test 27, .test 28, .test 29])
def gStep : StepCert := ⟨640, gPlan, [(0, 0, 0), (1, 0, 0), (2, 581633, 66), (3, 851969, 57), (4, 901121, 57), (5, 0, 0), (6, 0, 0), (7, 720897, 61), (8, 983041, 63), (9, 737281, 55), (10, 851969, 69), (11, 720897, 69), (12, 786433, 61), (13, 851969, 64), (14, 917505, 56), (15, 581633, 66), (16, 720897, 69), (17, 786433, 61), (18, 917505, 64), (19, 917505, 57), (20, 581633, 66), (21, 737281, 56), (22, 0, 0), (23, 524289, 56), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 983041, 58), (28, 839681, 54), (29, 819201, 59)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 3, 639), (21, 3, 639), (22, 3, 639), (23, 3, 639), (24, 3, 639), (25, 3, 639), (26, 3, 639), (27, 3, 639), (28, 11, 639), (29, 11, 639)], [(2, 0, 0), (5, 0, 0), (7, 0, 0), (14, 524289, 69), (19, 524289, 65), (23, 524289, 65), (28, 786433, 65), (53, 589825, 58), (55, 0, 0), (58, 786433, 57), (63, 581633, 66)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 639), (3, 639), (3, 639), (3, 639), (3, 639), (3, 639), (3, 639), (3, 639), (11, 639), (11, 639)], [(0, 0), (0, 0), (581633, 66), (851969, 57), (901121, 57), (0, 0), (0, 0), (720897, 61), (983041, 63), (737281, 55), (851969, 69), (720897, 69), (786433, 61), (851969, 64), (917505, 56), (581633, 66), (720897, 69), (786433, 61), (917505, 64), (917505, 57), (581633, 66), (737281, 56), (0, 0), (524289, 56), (0, 0), (0, 0), (0, 0), (983041, 58), (839681, 54), (819201, 59)], [(2, 0, 0), (5, 0, 0), (7, 0, 0), (14, 524289, 69), (19, 524289, 65), (23, 524289, 65), (28, 786433, 65), (53, 589825, 58), (55, 0, 0), (58, 786433, 57), (63, 581633, 66)], 1, [(0, 0), (0, 0), (581633, 66), (851969, 57), (901121, 57), (0, 0), (0, 0), (720897, 61), (983041, 63), (737281, 55), (851969, 69), (720897, 69), (786433, 61), (851969, 64), (917505, 56), (581633, 66), (720897, 69), (786433, 61), (917505, 64), (917505, 57), (581633, 66), (737281, 56), (0, 0), (524289, 56), (0, 0), (0, 0), (0, 0), (983041, 58), (839681, 54), (819201, 59)], [(2, 0, 0), (5, 0, 0), (7, 0, 0), (14, 524289, 69), (19, 524289, 65), (23, 524289, 65), (28, 786433, 65), (53, 589825, 58), (55, 0, 0), (58, 786433, 57), (63, 581633, 66)]⟩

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
def stepSource : Source := ⟨30, 0, 4, [
    .state 0,
    .state 1,
    .act 0,
    .act 1,
    .act 2,
    .act 3,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 5 6 7 6,
    .bin .mul 2 8,
    .state 2,
    .state 3,
    .state 4,
    .una .abs 0,
    .ite .gt 13 6 7 6,
    .bin .mul 5 5,
    .lit 0x3fc0000000000000 (1) 8,
    .bin .mul 15 16,
    .bin .mul 5 16,
    .bin .mul 14 17,
    .bin .mul 14 18,
    .una .abs 1,
    .ite .gt 21 6 7 6,
    .lit 0x3fb0000000000000 (1) 16,
    .bin .mul 15 23,
    .bin .mul 5 23,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 25 27,
    .bin .mul 22 24,
    .bin .mul 22 28,
    .bin .add 19 29,
    .bin .add 20 30,
    .bin .sub 7 2,
    .bin .mul 3 33,
    .bin .sub 7 34,
    .bin .mul 10 35,
    .una .abs 36,
    .ite .gt 37 6 7 6,
    .bin .sub 7 38,
    .bin .mul 9 39,
    .lit 0x4078000000000000 (384) 1,
    .bin .sub 41 4,
    .ite .gt 42 6 7 6,
    .bin .sub 7 43,
    .lit 0x4060000000000000 (128) 1,
    .bin .sub 45 5,
    .ite .gt 46 6 7 6,
    .bin .sub 7 47,
    .bin .mul 22 48,
    .lit 0x4050000000000000 (64) 1,
    .bin .sub 50 5,
    .ite .gt 51 6 7 6,
    .bin .sub 7 52,
    .bin .sub 53 48,
    .bin .mul 22 54,
    .bin .add 48 55,
    .bin .sub 56 49,
    .bin .mul 14 57,
    .bin .add 49 58,
    .bin .mul 27 44,
    .bin .sub 7 44,
    .bin .mul 59 61,
    .bin .add 60 62,
    .bin .mul 40 63,
    .bin .add 36 64,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 31 66,
    .bin .sub 67 11,
    .ite .gt 68 6 7 6,
    .una .abs 11,
    .ite .gt 70 6 7 6,
    .bin .sub 7 71,
    .una .abs 31,
    .ite .gt 73 6 7 6,
    .bin .sub 7 74,
    .bin .mul 72 75,
    .bin .add 69 76,
    .una .abs 65,
    .ite .gt 78 6 7 6,
    .bin .sub 7 79,
    .bin .mul 9 80,
    .bin .sub 7 77,
    .bin .mul 81 82,
    .bin .mul 31 83,
    .bin .mul 66 84,
    .bin .sub 11 85,
    .bin .add 12 85,
    .bin .mul 5 83,
    .bin .mul 32 83,
    .bin .mul 40 77,
    .bin .mul 19 83,
    .bin .mul 14 83,
    .bin .mul 5 92,
    .bin .mul 20 83,
    .lit 0x3fe8000000000000 (3) 4,
    .bin .mul 91 95,
    .bin .mul 66 91,
    .bin .mul 29 83,
    .bin .mul 22 83,
    .bin .mul 5 99,
    .bin .mul 30 83,
    .bin .mul 26 98,
    .bin .add 97 102,
    .bin .add 96 103,
    .bin .add 102 104,
    .bin .sub 84 105,
    .state 29,
    .bin .mul 66 102,
    .bin .add 107 108,
    .bin .sub 7 0,
    .bin .mul 0 110,
    .bin .sub 7 1,
    .bin .mul 1 112,
    .bin .mul 2 33,
    .bin .sub 7 3,
    .bin .mul 3 115,
    .bin .sub 10 7,
    .bin .mul 10 117,
    .bin .sub 10 27,
    .bin .mul 118 119,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x40b0000000000000 (4096) 1,
    .lit 0x4070000000000000 (256) 1,
    .lit 0x4080000000000000 (512) 1],
  [0, 1, 65, 86, 87, 0, 1, 88, 89, 84, 90, 92, 93, 94, 91, 65, 99, 100, 101, 98, 65, 96, 6, 103, 6, 6, 6, 102, 106, 109], [⟨.ge, 0, 6⟩, ⟨.le, 0, 7⟩, ⟨.ge, 1, 6⟩, ⟨.le, 1, 7⟩, ⟨.ge, 10, 6⟩, ⟨.le, 10, 27⟩, ⟨.ge, 11, 6⟩, ⟨.le, 11, 121⟩, ⟨.ge, 12, 6⟩, ⟨.le, 12, 122⟩, ⟨.ge, 107, 6⟩, ⟨.le, 107, 122⟩, ⟨.ge, 2, 6⟩, ⟨.le, 2, 7⟩, ⟨.ge, 3, 6⟩, ⟨.le, 3, 7⟩, ⟨.ge, 4, 123⟩, ⟨.le, 4, 124⟩, ⟨.ge, 5, 6⟩, ⟨.le, 5, 123⟩, ⟨.ge, 111, 6⟩, ⟨.le, 111, 6⟩, ⟨.ge, 113, 6⟩, ⟨.le, 113, 6⟩, ⟨.ge, 114, 6⟩, ⟨.le, 114, 6⟩, ⟨.ge, 116, 6⟩, ⟨.le, 116, 6⟩, ⟨.ge, 120, 6⟩, ⟨.le, 120, 6⟩]⟩
def stepIds : List Nat := [0, 1, 30, 31, 32, 33, 34, 35, 36, 37, 2, 3, 4, 38, 39, 76, 77, 78, 107, 79, 108, 40, 41, 80, 81, 109, 125, 42, 110, 82, 111, 83, 112, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 113, 114, 118, 115, 116, 117, 123, 124, 126, 122, 119, 120, 121, 127, 128, 129, 130, 131, 29, 132, 133, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 134, 135, 136, 137]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
