import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨13, 10, [
    .bin .sub 17 16,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 23 24,
    .bin .mul 25 25,
    .bin .mul 18 18,
    .bin .add 26 27,
    .bin .mul 13 22,
    .bin .mul 25 29,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 25 24 31 24,
    .bin .mul 21 32,
    .bin .sub 16 0,
    .ite .gt 34 24 24 31,
    .bin .mul 33 35,
    .bin .sub 15 19,
    .ite .gt 37 24 24 31,
    .bin .mul 36 38,
    .bin .sub 17 14,
    .ite .gt 40 24 14 17,
    .bin .sub 41 0,
    .una .rcp 29,
    .bin .mul 20 43,
    .bin .add 0 44,
    .lit 0x3d00000000000000 (1) 140737488355328,
    .bin .max 28 46,
    .lit 0x4024000000000000 (10) 1,
    .bin .min 47 48,
    .una .rcp 49,
    .ite .gt 28 24 50 31,
    .bin .mul 30 51,
    .bin .mul 25 52,
    .bin .sub 53 19,
    .ite .gt 54 24 24 31,
    .bin .mul 39 55,
    .bin .mul 42 56,
    .ite .gt 57 24 41 0,
    .bin .sub 58 0,
    .bin .mul 29 59,
    .bin .sub 60 20,
    .ite .gt 61 24 45 58,
    .bin .sub 62 0,
    .bin .mul 29 63,
    .bin .add 1 64,
    .bin .mul 13 62,
    .ite .gt 63 24 31 24,
    .bin .mul 53 67,
    .bin .mul 18 52,
    .bin .mul 67 69,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 14 62,
    .ite .gt 72 24 31 24,
    .bin .sub 71 73,
    .lit 0x3cc0000000000000 (1) 2251799813685248,
    .bin .max 25 75,
    .lit 0x4008000000000000 (3) 1,
    .bin .min 76 77,
    .una .rcp 78,
    .ite .gt 25 24 79 31,
    .bin .mul 18 63,
    .bin .mul 80 81,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .add 0 62,
    .bin .mul 83 84,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 14 86,
    .bin .sub 87 62,
    .ite .gt 88 24 31 24,
    .lit 0x3fe8000000000000 (3) 4,
    .bin .mul 14 90,
    .bin .sub 91 62,
    .ite .gt 92 24 31 24,
    .lit 0x4034000000000000 (20) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x4010000000000000 (4) 1,
    .bin .max 28 24,
    .bin .min 97 46,
    .lit 0x42e0000000000000 (140737488355328) 1,
    .bin .mul 98 99,
    .bin .sub 31 100,
    .bin .mul 100 101,
    .bin .max 25 24,
    .bin .min 103 75,
    .lit 0x4320000000000000 (2251799813685248) 1,
    .bin .mul 104 105,
    .bin .sub 31 106,
    .bin .mul 106 107,
    .bin .mul 18 101,
    .bin .sub 31 21,
    .bin .mul 21 110],
  [62, 65, 66, 64, 68, 70, 63, 74, 82, 85, 89, 93, 73], [⟨.ge, 0, 24⟩, ⟨.le, 0, 31⟩, ⟨.ge, 1, 24⟩, ⟨.le, 1, 94⟩, ⟨.ge, 13, 31⟩, ⟨.le, 13, 71⟩, ⟨.ge, 14, 31⟩, ⟨.le, 14, 71⟩, ⟨.ge, 15, 24⟩, ⟨.le, 15, 48⟩, ⟨.ge, 16, 24⟩, ⟨.le, 16, 77⟩, ⟨.ge, 17, 24⟩, ⟨.le, 17, 77⟩, ⟨.ge, 18, 95⟩, ⟨.le, 18, 31⟩, ⟨.ge, 19, 24⟩, ⟨.le, 19, 94⟩, ⟨.ge, 20, 24⟩, ⟨.le, 20, 94⟩, ⟨.ge, 21, 24⟩, ⟨.le, 21, 31⟩, ⟨.ge, 22, 83⟩, ⟨.le, 22, 71⟩, ⟨.ge, 29, 83⟩, ⟨.le, 29, 96⟩, ⟨.ge, 49, 46⟩, ⟨.le, 49, 48⟩, ⟨.ge, 78, 75⟩, ⟨.le, 78, 77⟩, ⟨.ge, 102, 24⟩, ⟨.le, 102, 24⟩, ⟨.ge, 108, 24⟩, ⟨.le, 108, 24⟩, ⟨.ge, 109, 24⟩, ⟨.le, 109, 24⟩, ⟨.ge, 111, 24⟩, ⟨.le, 111, 24⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 183, 430, 60, [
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
    .madw 7 1 104 5,
    .ldF 419 7 0,
    .ldF 418 7 8,
    .ldF 417 7 16,
    .ldF 420 7 24,
    .ldF 421 7 32,
    .ldF 422 7 40,
    .ldF 423 7 48,
    .ldF 424 7 56,
    .ldF 425 7 64,
    .ldF 426 7 72,
    .ldF 427 7 80,
    .ldF 428 7 88,
    .ldF 429 7 96,
    .cvta 22 2,
    .madw 24 1 80 22,
    .ldF 71 24 0,
    .ldF 72 24 8,
    .ldF 73 24 16,
    .ldF 74 24 24,
    .ldF 75 24 32,
    .ldF 76 24 40,
    .ldF 77 24 48,
    .ldF 78 24 56,
    .ldF 79 24 64,
    .ldF 80 24 72,
    .bin .sub 81 75 74,
    .immF 286 0,
    .bin .max 84 81 286,
    .bin .mul 87 84 84,
    .bin .mul 90 76 76,
    .bin .add 93 87 90,
    .bin .mul 96 71 80,
    .bin .mul 99 84 96,
    .immF 254 4607182418800017408,
    .sel .gt 102 84 286 254 286,
    .bin .mul 107 79 102,
    .bin .sub 110 73 77,
    .sel .gt 113 110 286 286 254,
    .bin .sub 118 75 72,
    .sel .gt 121 118 286 72 75,
    .una .rcp 126 96,
    .bin .mul 128 78 126,
    .immF 264 4395513236313604096,
    .bin .max 131 93 264,
    .immF 266 4621819117588971520,
    .bin .min 134 131 266,
    .una .rcp 137 134,
    .sel .gt 139 93 286 137 254,
    .bin .mul 144 99 139,
    .bin .mul 147 84 144,
    .bin .sub 150 147 77,
    .sel .gt 153 150 286 286 254,
    .bin .mul 158 76 144,
    .immF 268 4377498837804122112,
    .bin .max 161 84 268,
    .immF 270 4613937818241073152,
    .bin .min 164 161 270,
    .una .rcp 167 164,
    .sel .gt 169 84 286 167 254,
    .immF 176 4598175219545276416,
    .bin .mul 174 72 176,
    .immF 179 4604930618986332160,
    .bin .mul 177 72 179,
    .bin .max 180 93 286,
    .bin .min 183 180 264,
    .immF 188 4818851601286430720,
    .bin .mul 186 183 188,
    .bin .sub 189 254 186,
    .bin .mul 192 186 189,
    .bin .max 195 84 286,
    .bin .min 198 195 268,
    .immF 203 4836865999795912704,
    .bin .mul 201 198 203,
    .bin .sub 204 254 201,
    .bin .mul 207 201 204,
    .bin .mul 210 76 189,
    .bin .sub 213 254 79,
    .bin .mul 216 79 213,
    .bit .ge 15 71 254,
    .imm32 182 1,
    .and32 16 182 15,
    .immF 258 4611686018427387904,
    .bit .le 19 71 258,
    .and32 20 16 19,
    .bit .ge 23 72 254,
    .and32 24 20 23,
    .bit .le 27 72 258,
    .and32 28 24 27,
    .bit .ge 31 73 286,
    .and32 32 28 31,
    .bit .le 35 73 266,
    .and32 36 32 35,
    .bit .ge 39 74 286,
    .and32 40 36 39,
    .bit .le 43 74 270,
    .and32 44 40 43,
    .bit .ge 47 75 286,
    .and32 48 44 47,
    .bit .le 51 75 270,
    .and32 52 48 51,
    .immF 240 13830554455654793216,
    .bit .ge 55 76 240,
    .and32 56 52 55,
    .bit .le 59 76 254,
    .and32 60 56 59,
    .bit .ge 63 77 286,
    .and32 64 60 63,
    .immF 250 4626322717216342016,
    .bit .le 67 77 250,
    .and32 68 64 67,
    .bit .ge 71 78 286,
    .and32 72 68 71,
    .bit .le 75 78 250,
    .and32 76 72 75,
    .bit .ge 79 79 286,
    .and32 80 76 79,
    .bit .le 83 79 254,
    .and32 84 80 83,
    .immF 260 4602678819172646912,
    .bit .ge 87 80 260,
    .and32 88 84 87,
    .bit .le 91 80 258,
    .and32 92 88 91,
    .bit .ge 95 96 260,
    .and32 96 92 95,
    .immF 262 4616189618054758400,
    .bit .le 99 96 262,
    .and32 100 96 99,
    .bit .ge 103 134 264,
    .and32 104 100 103,
    .bit .le 107 134 266,
    .and32 108 104 107,
    .bit .ge 111 164 268,
    .and32 112 108 111,
    .bit .le 115 164 270,
    .and32 116 112 115,
    .bit .ge 119 192 286,
    .and32 120 116 119,
    .bit .le 123 192 286,
    .and32 124 120 123,
    .bit .ge 127 207 286,
    .and32 128 124 127,
    .bit .le 131 207 286,
    .and32 132 128 131,
    .bit .ge 135 210 286,
    .and32 136 132 135,
    .bit .le 139 210 286,
    .and32 140 136 139,
    .bit .ge 143 216 286,
    .and32 144 140 143,
    .bit .le 147 216 286,
    .and32 148 144 147,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 182 1,
    .imm32 180 0,
    .movF 415 419,
    .movF 416 418], .next⟩,
  ⟨some 3, true, [
    .and32 154 182 148,
    .bin .sub 287 74 415,
    .immF 399 0,
    .immF 397 4607182418800017408,
    .sel .gt 290 287 399 399 397,
    .bin .mul 295 107 290,
    .bin .mul 298 295 113,
    .bin .sub 301 121 415,
    .bin .add 304 415 128,
    .bin .mul 307 298 153,
    .bin .mul 310 301 307,
    .sel .gt 313 310 399 121 415,
    .bin .sub 318 313 415,
    .bin .mul 321 96 318,
    .bin .sub 324 321 78,
    .sel .gt 419 324 399 304 313,
    .bin .sub 423 419 415,
    .bin .mul 420 96 423,
    .bin .add 418 416 420,
    .bin .mul 417 71 419,
    .sel .gt 344 423 399 397 399,
    .bin .mul 421 147 344,
    .bin .mul 422 344 158,
    .bin .sub 355 72 419,
    .sel .gt 429 355 399 397 399,
    .immF 364 4611686018427387904,
    .bin .sub 424 364 429,
    .bin .mul 366 76 423,
    .bin .mul 425 169 366,
    .bin .add 372 415 419,
    .immF 376 4602678819172646912,
    .bin .mul 426 376 372,
    .bin .sub 378 174 419,
    .sel .gt 427 378 399 397 399,
    .bin .sub 386 177 419,
    .sel .gt 428 386 399 397 399,
    .bit .ge 157 415 399,
    .and32 158 154 157,
    .bit .le 161 415 397,
    .and32 162 158 161,
    .bit .ge 165 416 399,
    .and32 166 162 165,
    .immF 401 4626322717216342016,
    .bit .le 169 416 401,
    .and32 182 166 169,
    .add32 180 180 1,
    .setpR .lt 3 180 8,
    .movF 415 419,
    .movF 416 418], .bra 3 3⟩,
  ⟨some 4, false, [
    .special 179 .tid,
    .special 178 .ntid,
    .special 177 .ctaid,
    .mad32 176 177 178 179,
    .param64 59 5,
    .param64 58 4,
    .cvta 36 58,
    .madw 38 176 104 36,
    .cvta 40 59,
    .madw 42 176 4 40,
    .stF 38 0 419,
    .stF 38 8 418,
    .stF 38 16 417,
    .stF 38 24 420,
    .stF 38 32 421,
    .stF 38 40 422,
    .stF 38 48 423,
    .stF 38 56 424,
    .stF 38 64 425,
    .stF 38 72 426,
    .stF 38 80 427,
    .stF 38 88 428,
    .stF 38 96 429,
    .st32 42 0 182], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 38, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 69, 71, 75, 76, 77, 78, 79, 80, 83, 86, 87, 90, 91, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 0, 25, 26, 27, 28, 29, 30, 0, 32, 33, 37, 38, 40, 41, 43, 44, 0, 47, 0, 49, 50, 51, 52, 53, 54, 55, 69, 0, 76, 0, 78, 79, 80, 0, 87, 0, 91, 97, 98, 0, 100, 101, 102, 103, 104, 0, 106, 107, 108, 109, 110, 111, 4, 0, 0, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 0, 14, 0, 15, 0, 16, 0, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 0, 22, 0, 23, 0, 24, 0, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 0],
  [0, 0, 0, 0],
  [0, 34, 0, 0, 35, 36, 39, 42, 45, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 0, 74, 81, 82, 84, 0, 85, 88, 89, 92, 93, 0, 0, 1, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(74, (.val 16)), (415, (.val 0)), (107, (.val 33)), (113, (.val 38)), (121, (.val 41)), (128, (.val 44)), (153, (.val 55)), (96, (.val 29)), (78, (.val 20)), (416, (.val 1)), (71, (.val 13)), (147, (.val 53)), (158, (.val 69)), (72, (.val 14)), (76, (.val 18)), (169, (.val 80)), (174, (.val 87)), (177, (.val 91))], [(182, (.flg true 0)), (148, (.flg false 274877906928)), (180, (.ctr 0)), (8, .TT)], []⟩,
  ⟨[(419, (.val 0)), (418, (.val 1)), (417, (.val 2)), (420, (.val 3)), (421, (.val 4)), (422, (.val 5)), (423, (.val 6)), (424, (.val 7)), (425, (.val 8)), (426, (.val 9)), (427, (.val 10)), (428, (.val 11)), (429, (.val 12))], [(182, (.flg true 0))], []⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 70), (524289, 70), (655361, 67), (655361, 67), (786433, 71), (786433, 71), (655361, 70), (655361, 70), (524289, 71), (524289, 71), (655361, 70), (655361, 70), (3, 639), (3, 639)]

theorem core0 (s0 x62 x63 y0 : ℝ)
    (ex63 : x63 = (x62 - s0))
    (ey0 : y0 = (x62 - s0))
    : x63 = y0 := by
  exact by linear_combination -ey0 + ex63

/-- front residual -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 6) = ((n 0) - (s 0))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 62) (g.valR s u 63) _ (Graph.row wf s u 40 63 (.bin .sub 62 0) rfl rfl) rfl

theorem core1 (s1 x64 x65 y0 : ℝ)
    (ex65 : x65 = (s1 + x64))
    (ey0 : y0 = (s1 + x64))
    : x65 = y0 := by
  exact by linear_combination -ey0 + ex65

/-- paid work balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 1) = ((s 1) + (n 3))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 64) (g.valR s u 65) _ (Graph.row wf s u 42 65 (.bin .add 1 64) rfl rfl) rfl

theorem core2 (s0 u0 u9 x29 x62 x63 x64 y0 y1 : ℝ)
    (ex29 : x29 = (u0 * u9))
    (ex63 : x63 = (x62 - s0))
    (ex64 : x64 = (x29 * x63))
    (ey0 : y0 = (u0 * u9))
    (ey1 : y1 = (x63 * y0))
    : x64 = y1 := by
  linear_combination (-1) * ey1 + (-x63) * ey0 + ex64 + (-u0*u9 + x29) * ex63 + (-s0 + x62) * ex29

/-- fracture work -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 3) = ((n 6) * ((u 0) * (u 9)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 13 rfl rfl), ← (Graph.input wf s u 9 22 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 13) (g.valR s u 22) (g.valR s u 29) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) _ _ (Graph.row wf s u 6 29 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 40 63 (.bin .sub 62 0) rfl rfl) (Graph.row wf s u 41 64 (.bin .mul 29 63) rfl rfl) rfl rfl

theorem core3 (u0 x62 x66 y0 : ℝ)
    (ex66 : x66 = (u0 * x62))
    (ey0 : y0 = (x62 * u0))
    : x66 = y0 := by
  linear_combination (-1) * ey0 + ex66

/-- area from front -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 2) = ((n 0) * (u 0))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 13 rfl rfl)]
  exact core3 (g.valR s u 13) (g.valR s u 62) (g.valR s u 66) _ (Graph.row wf s u 43 66 (.bin .mul 13 62) rfl rfl) rfl

theorem core4 (s0 s1 u0 u9 x29 x62 x63 x64 x65 x66 y0 y1 y2 y3 : ℝ)
    (ex29 : x29 = (u0 * u9))
    (ex63 : x63 = (x62 - s0))
    (ex64 : x64 = (x29 * x63))
    (ex65 : x65 = (s1 + x64))
    (ex66 : x66 = (u0 * x62))
    (ey0 : y0 = (x65 - s1))
    (ey1 : y1 = (s0 * u0))
    (ey2 : y2 = (x66 - y1))
    (ey3 : y3 = (u9 * y2))
    : y0 = y3 := by
  linear_combination (-1) * ey3 + (-u9) * ey2 + (u9) * ey1 + ey0 + (-u9) * ex66 + ex65 + ex64 + (x29) * ex63 + (-s0 + x62) * ex29

/-- payment for newly cut area -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 1) - (s 1)) = ((u 9) * ((n 2) - ((s 0) * (u 0))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 9 22 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 13 rfl rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 13) (g.valR s u 22) (g.valR s u 29) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) _ _ _ _ (Graph.row wf s u 6 29 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 40 63 (.bin .sub 62 0) rfl rfl) (Graph.row wf s u 41 64 (.bin .mul 29 63) rfl rfl) (Graph.row wf s u 42 65 (.bin .add 1 64) rfl rfl) (Graph.row wf s u 43 66 (.bin .mul 13 62) rfl rfl) rfl rfl rfl rfl

theorem core5 (u0 u3 u4 u5 u9 x23 x24 x25 x29 x30 x51 x52 x53 x67 x68 x69 x70 y0 y1 y2 y3 y4 : ℝ)
    (ex23 : x23 = (u4 - u3))
    (ex24 : x24 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (max x23 x24))
    (ex29 : x29 = (u0 * u9))
    (ex30 : x30 = (x25 * x29))
    (ex52 : x52 = (x30 * x51))
    (ex53 : x53 = (x25 * x52))
    (ex68 : x68 = (x53 * x67))
    (ex69 : x69 = (u5 * x52))
    (ex70 : x70 = (x67 * x69))
    (ey0 : y0 = (x68 * u5))
    (ey1 : y1 = (u4 - u3))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (max y1 y2))
    (ey4 : y4 = (x70 * y3))
    : y0 = y4 := by
  have h44 : x30 = u0*u9*x25 := by linear_combination ex30 + (x25)*ex29
  have h45 : x52 = u0*u9*x25*x51 := by linear_combination ex52 + (x51)*h44
  have h46 : x53 = u0*u9*x25^(2:ℕ)*x51 := by linear_combination ex53 + (x25)*h45
  have h47 : x68 = u0*u9*x25^(2:ℕ)*x51*x67 := by linear_combination ex68 + (x67)*h46
  have h48 : x69 = u0*u5*u9*x25*x51 := by linear_combination ex69 + (u5)*h45
  have h49 : x70 = u0*u5*u9*x25*x51*x67 := by linear_combination ex70 + (x67)*h48
  have h58 : y0 = u0*u5*u9*x25^(2:ℕ)*x51*x67 := by linear_combination ey0 + (u5)*h47
  have h59 : y1 = x23 := by linear_combination ey1 - ex23
  have h60 : y2 = x24 := by linear_combination ey2 - ex24
  have h61 : y3 = x25 := ey3.trans ((congrArg₂ max h59 h60).trans ex25.symm)
  have h62 : y4 = u0*u5*u9*x25^(2:ℕ)*x51*x67 := by linear_combination ey4 + (y3)*h49 + (u0*u5*u9*x25*x51*x67)*h61
  have h63 : y0 = y4 := by linear_combination h58 - h62
  exact h63

/-- resistance follows the stroke -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((n 4) * (u 5)) = ((n 5) * (max ((u 4) - (u 3)) (0:ℝ)))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 5 18 rfl rfl), ← (Graph.input wf s u 4 17 rfl rfl), ← (Graph.input wf s u 3 16 rfl rfl)]
  exact core5 (g.valR s u 13) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 29) (g.valR s u 30) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) _ _ (0:ℝ) _ _ (Graph.row wf s u 0 23 (.bin .sub 17 16) rfl rfl) (Graph.row wf s u 1 24 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 25 (.bin .max 23 24) rfl rfl) (Graph.row wf s u 6 29 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 7 30 (.bin .mul 25 29) rfl rfl) (Graph.row wf s u 29 52 (.bin .mul 30 51) rfl rfl) (Graph.row wf s u 30 53 (.bin .mul 25 52) rfl rfl) (Graph.row wf s u 45 68 (.bin .mul 53 67) rfl rfl) (Graph.row wf s u 46 69 (.bin .mul 18 52) rfl rfl) (Graph.row wf s u 47 70 (.bin .mul 67 69) rfl rfl) rfl rfl (by norm_num) rfl rfl

theorem core6 (s0 x62 x83 x84 x85 y0 y1 y2 : ℝ)
    (ex83 : x83 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex84 : x84 = (s0 + x62))
    (ex85 : x85 = (x83 * x84))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x85 * y0))
    (ey2 : y2 = (s0 + x62))
    : y1 = y2 := by
  norm_num at ex83 ey0
  linear_combination (-1) * ey2 + ey1 + (x85) * ey0 + (2) * ex85 + (2*x84) * ex83 + ex84

/-- contact midpoint -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((n 9) * (2:ℝ)) = ((s 0) + (n 0))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 0 rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 62) (g.valR s u 83) (g.valR s u 84) (g.valR s u 85) (2:ℝ) _ _ (Graph.row wf s u 60 83 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 61 84 (.bin .add 0 62) rfl rfl) (Graph.row wf s u 62 85 (.bin .mul 83 84) rfl rfl) (by norm_num) rfl rfl

theorem core7 (x71 x73 x74 y0 y1 : ℝ)
    (ex71 : x71 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex74 : x74 = (x71 - x73))
    (ey0 : y0 = (x74 + x73))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 = y1 := by
  norm_num at ex71 ey1
  linear_combination (-1) * ey1 + ey0 + ex74 + ex71

/-- pieces and final weld -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((n 7) + (n 12)) = (2:ℝ)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 71) (g.valR s u 73) (g.valR s u 74) _ (2:ℝ) (Graph.row wf s u 48 71 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 51 74 (.bin .sub 71 73) rfl rfl) rfl (by norm_num)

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

def gPlan : Near.Plan := (.branch [.fwd 23 89, .test 30, .test 31, .test 32, .test 33, .test 34, .test 35, .test 36, .test 37] (55) (.leaf [.fwd 55 14, .fwd 70 1, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1]) (.cut [.back 54, .fwd 54 2, .fwd 68 1] (28) (2175541218577478036232553294038911497542013410209922757424923190068852981190050786259609609278379154099770693575665668158859588967025488852621393833027941793561932885341770625153958412288) (.cut [.back 28, .back 27, .back 26, .back 25, .fwd 26 1, .fwd 28 1, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 5, .fwd 97 2, .fwd 100 1, .fwd 103 1, .fwd 109 1] (28) (265568996408383549344794103276234313664796558863515961599722069100201779930426121369581251132614642834444664743123250507673289668826353619704759989383293675971915635417696609515864064) (.cut [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 2, .fwd 52 2, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1] (28) (4149515568880992958512407863691161151012446232242436899995657329690652811412908146399707048947103794288197886611300789182395151075411775307886874834113963687061181803401509523685376) (.branch [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 2, .fwd 52 2, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1] (62) (.cut [.back 61, .back 60, .fwd 44 2, .fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1] (28) (259344723055062059907025491480697571938277889515152306249728583105665800713306759149981690559193987143012367913206299323899696942213235956742929677132122730441323862712594345230336) (.leaf [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 2, .fwd 52 2, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1]) (.leaf [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 2, .fwd 100 3, .fwd 109 1])) (.cut [.fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1] (28) (259344723055062059907025491480697571938277889515152306249728583105665800713306759149981690559193987143012367913206299323899696942213235956742929677132122730441323862712594345230336) (.leaf [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 2, .fwd 52 2, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1]) (.leaf [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 2, .fwd 100 3, .fwd 109 1]))) (.leaf [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 2, .fwd 100 3, .fwd 109 1])) (.cut [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 2, .fwd 100 3, .fwd 109 1] (28) (33992831540273094316133645219357992149093959534530043084764424844825827831094543535306400144974674282808917087119776064982181077609773263322209278641061590524405201333465166018030600192) (.branch [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1] (62) (.cut [.back 61, .back 60, .fwd 44 2, .fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1] (28) (4249103942534136789516705652419749018636744941816255385595553105603228478886817941913300018121834285351114635889972008122772634701221657915276159830132698815550650166683145752253825024) (.leaf [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1]) (.leaf [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 1])) (.cut [.fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1] (28) (4249103942534136789516705652419749018636744941816255385595553105603228478886817941913300018121834285351114635889972008122772634701221657915276159830132698815550650166683145752253825024) (.leaf [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1]) (.leaf [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 1]))) (.branch [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 1] (62) (.leaf [.back 61, .back 60, .fwd 44 2, .fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1]) (.leaf [.fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1])))) (.cut [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 2, .fwd 100 3, .fwd 109 1] (28) (17822033662586700072817076584766762987864173856439687228824970773044043621908896041038721919208482030385321521771853153557377752817872804680674458280164899172859354196719784961261227313463296) (.cut [.back 28, .back 27, .back 26, .back 25, .fwd 26 1, .fwd 28 1, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 5, .fwd 97 1, .fwd 103 1, .fwd 109 1] (28) (278469275977917188637766821636980671685377716506870112950390168328813181592326500641230029987632531724770648777685205524334027387779262573135538410627576549575927409323746640019706676772864) (.branch [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1] (62) (.cut [.back 61, .back 60, .fwd 44 2, .fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1] (28) (34808659497239648579720852704622583960672214563358764118798771041101647699040812580153753748454066465596331097210650690541753423472407821641942301328447068696990926165468330002463334596608) (.leaf [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1]) (.leaf [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 1])) (.cut [.fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1] (28) (34808659497239648579720852704622583960672214563358764118798771041101647699040812580153753748454066465596331097210650690541753423472407821641942301328447068696990926165468330002463334596608) (.leaf [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1]) (.leaf [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 1]))) (.branch [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 1] (62) (.cut [.back 61, .back 60, .fwd 44 2, .fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1] (28) (2227754207823337509102134573095845373483021732054960903603121346630505452738612005129840239901060253798165190221481644194672219102234100585084307285020612396607419274589973120157653414182912) (.leaf [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1]) (.leaf [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 1])) (.cut [.fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1] (28) (2227754207823337509102134573095845373483021732054960903603121346630505452738612005129840239901060253798165190221481644194672219102234100585084307285020612396607419274589973120157653414182912) (.leaf [.back 28, .back 27, .back 26, .back 25, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 2, .fwd 81 2, .fwd 97 1, .fwd 103 1, .fwd 109 1]) (.leaf [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 1])))) (.branch [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 1] (62) (.cut [.back 61, .back 60, .fwd 44 2, .fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1] (28) (570305077202774402330146450712536415611653563406069991322399064737409395901084673313239101414671424972330288696699300913836088090171929749781582664965276773531499334295033118760359274030825472) (.leaf [.back 28, .back 27, .back 26, .back 25, .fwd 26 1, .fwd 28 1, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 5, .fwd 97 1, .fwd 103 1, .fwd 109 1]) (.leaf [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 1])) (.cut [.fwd 62 5, .fwd 72 1, .fwd 81 2, .fwd 84 2, .fwd 88 1, .fwd 92 1] (28) (570305077202774402330146450712536415611653563406069991322399064737409395901084673313239101414671424972330288696699300913836088090171929749781582664965276773531499334295033118760359274030825472) (.leaf [.back 28, .back 27, .back 26, .back 25, .fwd 26 1, .fwd 28 1, .fwd 30 1, .fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 76 1, .fwd 78 5, .fwd 97 1, .fwd 103 1, .fwd 109 1]) (.leaf [.fwd 47 1, .fwd 49 5, .fwd 68 3, .fwd 97 1]))))))
def gStep : StepCert := ⟨640, gPlan, [(0, 671745, 65), (1, 681985, 62), (2, 839681, 64), (3, 587777, 62), (4, 983041, 65), (5, 720897, 61), (6, 839681, 65), (7, 524289, 71), (8, 921601, 14), (9, 1032193, 66), (10, 0, 0), (11, 0, 0), (12, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 524289, 70), (25, 524289, 70), (26, 655361, 67), (27, 655361, 67), (28, 786433, 71), (29, 786433, 71), (30, 655361, 70), (31, 655361, 70), (32, 524289, 71), (33, 524289, 71), (34, 655361, 70), (35, 655361, 70), (36, 3, 639), (37, 3, 639)], [(9, 786433, 71), (12, 786433, 71), (15, 655361, 68), (18, 524289, 71), (28, 655361, 67), (32, 884737, 17), (35, 589825, 68), (39, 983041, 67), (44, 839681, 65), (50, 835585, 65), (57, 786433, 71), (66, 840705, 65), (70, 842753, 65)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 70), (524289, 70), (655361, 67), (655361, 67), (786433, 71), (786433, 71), (655361, 70), (655361, 70), (524289, 71), (524289, 71), (655361, 70), (655361, 70), (3, 639), (3, 639)], [(671745, 65), (681985, 62), (839681, 64), (587777, 62), (983041, 65), (720897, 61), (839681, 65), (524289, 71), (921601, 14), (1032193, 66), (0, 0), (0, 0), (0, 0)], [(9, 786433, 71), (12, 786433, 71), (15, 655361, 68), (18, 524289, 71), (28, 655361, 67), (32, 884737, 17), (35, 589825, 68), (39, 983041, 67), (44, 839681, 65), (50, 835585, 65), (57, 786433, 71), (66, 840705, 65), (70, 842753, 65)], 1, [(671745, 65), (681985, 62), (839681, 64), (587777, 62), (983041, 65), (720897, 61), (839681, 65), (524289, 71), (921601, 14), (1032193, 66), (0, 0), (0, 0), (0, 0)], [(9, 786433, 71), (12, 786433, 71), (15, 655361, 68), (18, 524289, 71), (28, 655361, 67), (32, 884737, 17), (35, 589825, 68), (39, 983041, 67), (44, 839681, 65), (50, 835585, 65), (57, 786433, 71), (66, 840705, 65), (70, 842753, 65)]⟩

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
def stepSource : Source := ⟨13, 3, 7, [
    .inp 0,
    .inp 1,
    .inp 2,
    .act 0,
    .act 1,
    .act 2,
    .act 3,
    .act 4,
    .act 5,
    .act 6,
    .state 0,
    .state 1,
    .bin .sub 4 3,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 12 13,
    .bin .mul 14 14,
    .bin .mul 5 5,
    .bin .add 15 16,
    .bin .mul 0 9,
    .bin .mul 14 18,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 14 13 20 13,
    .bin .mul 8 21,
    .bin .sub 3 10,
    .ite .gt 23 13 13 20,
    .bin .mul 22 24,
    .bin .sub 2 6,
    .ite .gt 26 13 13 20,
    .bin .mul 25 27,
    .bin .sub 4 1,
    .ite .gt 29 13 1 4,
    .bin .sub 30 10,
    .una .rcp 18,
    .bin .mul 7 32,
    .bin .add 10 33,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 1 35,
    .lit 0x3fe8000000000000 (3) 4,
    .bin .mul 1 37,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3d00000000000000 (1) 140737488355328,
    .bin .max 17 41,
    .lit 0x4024000000000000 (10) 1,
    .bin .min 42 43,
    .lit 0x3cc0000000000000 (1) 2251799813685248,
    .bin .max 14 45,
    .lit 0x4008000000000000 (3) 1,
    .bin .min 46 47,
    .una .rcp 44,
    .ite .gt 17 13 49 20,
    .una .rcp 48,
    .ite .gt 14 13 51 20,
    .bin .mul 19 50,
    .bin .mul 14 53,
    .bin .mul 5 53,
    .bin .sub 54 6,
    .ite .gt 56 13 13 20,
    .bin .mul 28 57,
    .bin .mul 31 58,
    .ite .gt 59 13 30 10,
    .bin .sub 60 10,
    .bin .mul 18 61,
    .bin .sub 62 7,
    .ite .gt 63 13 34 60,
    .bin .sub 64 10,
    .ite .gt 65 13 20 13,
    .bin .mul 18 65,
    .bin .sub 36 64,
    .ite .gt 68 13 20 13,
    .bin .sub 38 64,
    .ite .gt 70 13 20 13,
    .bin .sub 1 64,
    .ite .gt 72 13 20 13,
    .bin .add 11 67,
    .bin .mul 0 64,
    .bin .mul 54 66,
    .bin .mul 55 66,
    .bin .sub 39 73,
    .bin .mul 5 65,
    .bin .mul 52 79,
    .bin .add 10 64,
    .bin .mul 40 81,
    .bin .max 17 13,
    .bin .min 83 41,
    .lit 0x42e0000000000000 (140737488355328) 1,
    .bin .mul 84 85,
    .bin .max 14 13,
    .bin .min 87 45,
    .lit 0x4320000000000000 (2251799813685248) 1,
    .bin .mul 88 89,
    .bin .sub 20 86,
    .bin .mul 86 91,
    .bin .sub 20 90,
    .bin .mul 90 93,
    .bin .mul 5 91,
    .bin .sub 20 8,
    .bin .mul 8 96,
    .lit 0x4034000000000000 (20) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x4010000000000000 (4) 1],
  [64, 74, 75, 67, 76, 77, 65, 78, 80, 82, 69, 71, 73], [⟨.ge, 10, 13⟩, ⟨.le, 10, 20⟩, ⟨.ge, 11, 13⟩, ⟨.le, 11, 98⟩, ⟨.ge, 0, 20⟩, ⟨.le, 0, 39⟩, ⟨.ge, 1, 20⟩, ⟨.le, 1, 39⟩, ⟨.ge, 2, 13⟩, ⟨.le, 2, 43⟩, ⟨.ge, 3, 13⟩, ⟨.le, 3, 47⟩, ⟨.ge, 4, 13⟩, ⟨.le, 4, 47⟩, ⟨.ge, 5, 99⟩, ⟨.le, 5, 20⟩, ⟨.ge, 6, 13⟩, ⟨.le, 6, 98⟩, ⟨.ge, 7, 13⟩, ⟨.le, 7, 98⟩, ⟨.ge, 8, 13⟩, ⟨.le, 8, 20⟩, ⟨.ge, 9, 40⟩, ⟨.le, 9, 39⟩, ⟨.ge, 18, 40⟩, ⟨.le, 18, 100⟩, ⟨.ge, 44, 41⟩, ⟨.le, 44, 43⟩, ⟨.ge, 48, 45⟩, ⟨.le, 48, 47⟩, ⟨.ge, 92, 13⟩, ⟨.le, 92, 13⟩, ⟨.ge, 94, 13⟩, ⟨.le, 94, 13⟩, ⟨.ge, 95, 13⟩, ⟨.le, 95, 13⟩, ⟨.ge, 97, 13⟩, ⟨.le, 97, 13⟩]⟩
def stepIds : List Nat := [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 0, 1, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 86, 87, 90, 91, 71, 83, 46, 47, 48, 49, 75, 76, 77, 78, 50, 51, 79, 80, 52, 53, 69, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 67, 64, 88, 89, 92, 93, 72, 73, 65, 66, 68, 70, 74, 81, 82, 84, 85, 97, 98, 99, 100, 103, 104, 105, 106, 101, 102, 107, 108, 109, 110, 111, 94, 95, 96]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
