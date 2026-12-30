import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨12, 1, [
    .lit 0x3fc0000000000000 (1) 8,
    .bin .mul 12 13,
    .bin .sub 8 14,
    .bin .sub 11 14,
    .bin .mul 6 13,
    .bin .mul 7 13,
    .bin .mul 13 15,
    .bin .mul 9 13,
    .bin .mul 10 13,
    .bin .mul 13 16,
    .bin .sub 0 3,
    .bin .sub 17 20,
    .bin .add 23 24,
    .bin .sub 1 4,
    .bin .sub 18 21,
    .bin .add 26 27,
    .bin .sub 2 5,
    .bin .sub 19 22,
    .bin .add 29 30,
    .bin .mul 25 25,
    .bin .mul 28 28,
    .bin .add 32 33,
    .bin .mul 31 31,
    .bin .add 34 35,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .sub 36 37,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 38 39,
    .bin .add 37 40,
    .una .sqrt 41,
    .lit 0x3ff0000000000000 (1) 1,
    .una .rcp 42,
    .bin .sub 44 43,
    .bin .max 45 39,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 46 47,
    .bin .mul 25 48,
    .bin .add 17 49,
    .bin .add 0 50,
    .bin .mul 28 48,
    .bin .add 18 52,
    .bin .add 1 53,
    .bin .mul 31 48,
    .bin .add 19 55,
    .bin .add 2 56,
    .bin .sub 20 49,
    .bin .add 3 58,
    .bin .sub 21 52,
    .bin .add 4 60,
    .bin .sub 22 55,
    .bin .add 5 62,
    .lit 0x4020000000000000 (8) 1,
    .bin .mul 50 64,
    .bin .mul 53 64,
    .bin .mul 56 64,
    .bin .mul 58 64,
    .bin .mul 60 64,
    .bin .mul 62 64,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0xbfb0000000000000 (-1) 16,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fea000000000000 (13) 16,
    .lit 0x3ff1000000000000 (17) 16,
    .lit 0x4030000000000000 (16) 1],
  [51, 54, 57, 59, 61, 63, 65, 66, 67, 68, 69, 70], [⟨.ge, 0, 71⟩, ⟨.le, 0, 37⟩, ⟨.ge, 1, 72⟩, ⟨.le, 1, 73⟩, ⟨.ge, 2, 72⟩, ⟨.le, 2, 73⟩, ⟨.ge, 3, 74⟩, ⟨.le, 3, 75⟩, ⟨.ge, 4, 72⟩, ⟨.le, 4, 73⟩, ⟨.ge, 5, 72⟩, ⟨.le, 5, 73⟩, ⟨.ge, 6, 71⟩, ⟨.le, 6, 37⟩, ⟨.ge, 7, 71⟩, ⟨.le, 7, 37⟩, ⟨.ge, 8, 71⟩, ⟨.le, 8, 37⟩, ⟨.ge, 9, 71⟩, ⟨.le, 9, 37⟩, ⟨.ge, 10, 71⟩, ⟨.le, 10, 37⟩, ⟨.ge, 11, 71⟩, ⟨.le, 11, 37⟩, ⟨.ge, 12, 39⟩, ⟨.le, 12, 76⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 134, 305, 47, [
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
    .ldF 294 7 0,
    .ldF 293 7 8,
    .ldF 295 7 16,
    .ldF 296 7 24,
    .ldF 297 7 32,
    .ldF 298 7 40,
    .ldF 299 7 48,
    .ldF 300 7 56,
    .ldF 301 7 64,
    .ldF 302 7 72,
    .ldF 303 7 80,
    .ldF 304 7 88,
    .cvta 21 2,
    .madw 23 1 8 21,
    .ldF 62 23 0,
    .immF 65 4593671619917905920,
    .bin .mul 63 62 65,
    .immF 67 0,
    .bit .ge 15 62 67,
    .imm32 133 1,
    .and32 16 133 15,
    .immF 69 4625196817309499392,
    .bit .le 19 62 69,
    .and32 20 16 19,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 133 1,
    .imm32 131 0,
    .movF 281 304,
    .movF 282 303,
    .movF 283 302,
    .movF 284 301,
    .movF 285 300,
    .movF 286 299,
    .movF 287 298,
    .movF 288 297,
    .movF 289 296,
    .movF 290 295,
    .movF 291 294,
    .movF 292 293], .next⟩,
  ⟨some 3, true, [
    .and32 26 133 20,
    .bin .sub 70 284 63,
    .bin .sub 73 281 63,
    .immF 92 4593671619917905920,
    .bin .mul 76 286 92,
    .bin .mul 79 285 92,
    .bin .mul 82 92 70,
    .bin .mul 85 283 92,
    .bin .mul 88 282 92,
    .bin .mul 91 92 73,
    .bin .sub 94 291 289,
    .bin .sub 97 76 85,
    .bin .add 100 94 97,
    .bin .sub 103 292 288,
    .bin .sub 106 79 88,
    .bin .add 109 103 106,
    .bin .sub 112 290 287,
    .bin .sub 115 82 91,
    .bin .add 118 112 115,
    .bin .mul 121 100 100,
    .bin .mul 124 109 109,
    .bin .add 127 121 124,
    .bin .mul 130 118 118,
    .bin .add 133 127 130,
    .immF 268 4598175219545276416,
    .bin .sub 136 133 268,
    .immF 154 0,
    .bin .max 139 136 154,
    .bin .add 142 268 139,
    .una .sqrt 145 142,
    .una .rcp 147 145,
    .immF 151 4607182418800017408,
    .bin .sub 149 147 151,
    .bin .max 152 149 154,
    .immF 157 4602678819172646912,
    .bin .mul 155 152 157,
    .bin .mul 158 100 155,
    .bin .add 161 76 158,
    .bin .add 294 291 161,
    .bin .mul 167 109 155,
    .bin .add 170 79 167,
    .bin .add 293 292 170,
    .bin .mul 176 118 155,
    .bin .add 179 82 176,
    .bin .add 295 290 179,
    .bin .sub 185 85 158,
    .bin .add 296 289 185,
    .bin .sub 191 88 167,
    .bin .add 297 288 191,
    .bin .sub 197 91 176,
    .bin .add 298 287 197,
    .immF 220 4620693217682128896,
    .bin .mul 299 161 220,
    .bin .mul 300 170 220,
    .bin .mul 301 179 220,
    .bin .mul 302 185 220,
    .bin .mul 303 191 220,
    .bin .mul 304 197 220,
    .immF 266 13821547256400052224,
    .bit .ge 29 291 266,
    .and32 30 26 29,
    .bit .le 33 291 268,
    .and32 34 30 33,
    .immF 242 13812540057145311232,
    .bit .ge 37 292 242,
    .and32 38 34 37,
    .immF 244 4589168020290535424,
    .bit .le 41 292 244,
    .and32 42 38 41,
    .bit .ge 45 290 242,
    .and32 46 42 45,
    .bit .le 49 290 244,
    .and32 50 46 49,
    .immF 234 4605493568939753472,
    .bit .ge 53 289 234,
    .and32 54 50 53,
    .immF 236 4607463893776728064,
    .bit .le 57 289 236,
    .and32 58 54 57,
    .bit .ge 61 288 242,
    .and32 62 58 61,
    .bit .le 65 288 244,
    .and32 66 62 65,
    .bit .ge 69 287 242,
    .and32 70 66 69,
    .bit .le 73 287 244,
    .and32 74 70 73,
    .bit .ge 77 286 266,
    .and32 78 74 77,
    .bit .le 81 286 268,
    .and32 82 78 81,
    .bit .ge 85 285 266,
    .and32 86 82 85,
    .bit .le 89 285 268,
    .and32 90 86 89,
    .bit .ge 93 284 266,
    .and32 94 90 93,
    .bit .le 97 284 268,
    .and32 98 94 97,
    .bit .ge 101 283 266,
    .and32 102 98 101,
    .bit .le 105 283 268,
    .and32 106 102 105,
    .bit .ge 109 282 266,
    .and32 110 106 109,
    .bit .le 113 282 268,
    .and32 114 110 113,
    .bit .ge 117 281 266,
    .and32 118 114 117,
    .bit .le 121 281 268,
    .and32 133 118 121,
    .add32 131 131 1,
    .setpR .lt 3 131 8,
    .movF 281 304,
    .movF 282 303,
    .movF 283 302,
    .movF 284 301,
    .movF 285 300,
    .movF 286 299,
    .movF 287 298,
    .movF 288 297,
    .movF 289 296,
    .movF 290 295,
    .movF 291 294,
    .movF 292 293], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 26 3,
    .madw 28 1 96 26,
    .cvta 30 4,
    .madw 32 1 4 30,
    .stF 28 0 294,
    .stF 28 8 293,
    .stF 28 16 295,
    .stF 28 24 296,
    .stF 28 32 297,
    .stF 28 40 298,
    .stF 28 48 299,
    .stF 28 56 300,
    .stF 28 64 301,
    .stF 28 72 302,
    .stF 28 80 303,
    .stF 28 88 304,
    .st32 32 0 133], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[12, 13, 14, 37, 39, 43, 47, 64, 71, 72, 73, 74, 75, 76],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 12, 0, 14, 0, 24, 0, 0, 0, 25, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 15, 16, 0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 0, 38, 0, 40, 41, 42, 44, 0, 45, 46, 0, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 0, 65, 66, 67, 68, 69, 70, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 0, 6, 0, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(284, (.val 8)), (63, (.val 14)), (281, (.val 11)), (286, (.val 6)), (285, (.val 7)), (283, (.val 9)), (282, (.val 10)), (291, (.val 0)), (289, (.val 3)), (292, (.val 1)), (288, (.val 4)), (290, (.val 2)), (287, (.val 5))], [(133, (.flg true 0)), (20, (.flg false 50331648)), (131, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(294, (.val 0)), (293, (.val 1)), (295, (.val 2)), (296, (.val 3)), (297, (.val 4)), (298, (.val 5)), (299, (.val 6)), (300, (.val 7)), (301, (.val 8)), (302, (.val 9)), (303, (.val 10)), (304, (.val 11))], [(1, .env), (133, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s3 s6 s9 x13 x17 x20 x23 x24 x25 x46 x47 x48 x49 x50 x58 x64 x65 x68 y0 y1 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex17 : x17 = (s6 * x13))
    (ex20 : x20 = (s9 * x13))
    (ex23 : x23 = (s0 - s3))
    (ex24 : x24 = (x17 - x20))
    (ex25 : x25 = (x23 + x24))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (x25 * x48))
    (ex50 : x50 = (x17 + x49))
    (ex58 : x58 = (x20 - x49))
    (ex64 : x64 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex65 : x65 = (x50 * x64))
    (ex68 : x68 = (x58 * x64))
    (ey0 : y0 = (x65 + x68))
    (ey1 : y1 = (s6 + s9))
    : y0 = y1 := by
  have h26 : x17 = 1/8*s6 := by linear_combination ex17 + (s6)*ex13
  have h27 : x20 = 1/8*s9 := by linear_combination ex20 + (s9)*ex13
  have h28 : x24 = 1/8*s6 - 1/8*s9 := by linear_combination ex24 + h26 - h27
  have h29 : x25 = s0 - s3 + 1/8*s6 - 1/8*s9 := by linear_combination ex25 + ex23 + h28
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x49 = 1/2*s0*x46 - 1/2*s3*x46 + 1/16*s6*x46 - 1/16*s9*x46 := by linear_combination ex49 + (x48)*h29 + (s0 - s3 + 1/8*s6 - 1/8*s9)*h54
  have h56 : x50 = 1/2*s0*x46 - 1/2*s3*x46 + 1/8*s6 + 1/16*s6*x46 - 1/16*s9*x46 := by linear_combination ex50 + h26 + h55
  have h57 : x58 = -1/2*s0*x46 + 1/2*s3*x46 - 1/16*s6*x46 + 1/8*s9 + 1/16*s9*x46 := by linear_combination ex58 + h27 - h55
  have h58 : x65 = 4*s0*x46 - 4*s3*x46 + s6 + 1/2*s6*x46 - 1/2*s9*x46 := by linear_combination ex65 + (x64)*h56 + (1/2*s0*x46 - 1/2*s3*x46 + 1/8*s6 + 1/16*s6*x46 - 1/16*s9*x46)*ex64
  have h59 : x68 = -4*s0*x46 + 4*s3*x46 - 1/2*s6*x46 + s9 + 1/2*s9*x46 := by linear_combination ex68 + (x64)*h57 + (-1/2*s0*x46 + 1/2*s3*x46 - 1/16*s6*x46 + 1/8*s9 + 1/16*s9*x46)*ex64
  have h60 : y0 = s6 + s9 := by linear_combination ey0 + h58 + h59
  have h61 : y0 = y1 := by linear_combination h60 - ey1
  exact h61

/-- velocity balance x -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 6) + (n 9)) = ((s 6) + (s 9))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 9 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 3) (g.valR s u 6) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 58) (g.valR s u 64) (g.valR s u 65) (g.valR s u 68) _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 4 17 (.bin .mul 6 13) rfl rfl) (Graph.row wf s u 7 20 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 10 23 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 11 24 (.bin .sub 17 20) rfl rfl) (Graph.row wf s u 12 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 36 49 (.bin .mul 25 48) rfl rfl) (Graph.row wf s u 37 50 (.bin .add 17 49) rfl rfl) (Graph.row wf s u 45 58 (.bin .sub 20 49) rfl rfl) (Graph.row wf s u 51 64 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 52 65 (.bin .mul 50 64) rfl rfl) (Graph.row wf s u 55 68 (.bin .mul 58 64) rfl rfl) rfl rfl

theorem core1 (s0 s3 s6 s9 x13 x17 x20 x23 x24 x25 x46 x47 x48 x49 x50 x51 x58 x59 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex17 : x17 = (s6 * x13))
    (ex20 : x20 = (s9 * x13))
    (ex23 : x23 = (s0 - s3))
    (ex24 : x24 = (x17 - x20))
    (ex25 : x25 = (x23 + x24))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (x25 * x48))
    (ex50 : x50 = (x17 + x49))
    (ex51 : x51 = (s0 + x50))
    (ex58 : x58 = (x20 - x49))
    (ex59 : x59 = (s3 + x58))
    (ey0 : y0 = (x51 + x59))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey2 : y2 = (s6 + s9))
    (ey3 : y3 = (s0 + s3))
    (ey4 : y4 = (y1 * y2))
    (ey5 : y5 = (y3 + y4))
    : y0 = y5 := by
  have h26 : x17 = 1/8*s6 := by linear_combination ex17 + (s6)*ex13
  have h27 : x20 = 1/8*s9 := by linear_combination ex20 + (s9)*ex13
  have h28 : x24 = 1/8*s6 - 1/8*s9 := by linear_combination ex24 + h26 - h27
  have h29 : x25 = s0 - s3 + 1/8*s6 - 1/8*s9 := by linear_combination ex25 + ex23 + h28
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x49 = 1/2*s0*x46 - 1/2*s3*x46 + 1/16*s6*x46 - 1/16*s9*x46 := by linear_combination ex49 + (x48)*h29 + (s0 - s3 + 1/8*s6 - 1/8*s9)*h54
  have h56 : x50 = 1/2*s0*x46 - 1/2*s3*x46 + 1/8*s6 + 1/16*s6*x46 - 1/16*s9*x46 := by linear_combination ex50 + h26 + h55
  have h57 : x51 = s0 + 1/2*s0*x46 - 1/2*s3*x46 + 1/8*s6 + 1/16*s6*x46 - 1/16*s9*x46 := by linear_combination ex51 + h56
  have h58 : x58 = -1/2*s0*x46 + 1/2*s3*x46 - 1/16*s6*x46 + 1/8*s9 + 1/16*s9*x46 := by linear_combination ex58 + h27 - h55
  have h59 : x59 = -1/2*s0*x46 + s3 + 1/2*s3*x46 - 1/16*s6*x46 + 1/8*s9 + 1/16*s9*x46 := by linear_combination ex59 + h58
  have h60 : y4 = 1/8*s6 + 1/8*s9 := by linear_combination ey4 + (y2)*ey1 + (1/8)*ey2
  have h61 : y0 = s0 + s3 + 1/8*s6 + 1/8*s9 := by linear_combination ey0 + h57 + h59
  have h62 : y5 = s0 + s3 + 1/8*s6 + 1/8*s9 := by linear_combination ey5 + ey3 + h60
  have h63 : y0 = y5 := by linear_combination h61 - h62
  exact h63

/-- position balance x -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 0) + (n 3)) = (((s 0) + (s 3)) + ((1/8:ℝ) * ((s 6) + (s 9))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 9 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 3) (g.valR s u 6) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 58) (g.valR s u 59) _ (1/8:ℝ) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 4 17 (.bin .mul 6 13) rfl rfl) (Graph.row wf s u 7 20 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 10 23 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 11 24 (.bin .sub 17 20) rfl rfl) (Graph.row wf s u 12 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 36 49 (.bin .mul 25 48) rfl rfl) (Graph.row wf s u 37 50 (.bin .add 17 49) rfl rfl) (Graph.row wf s u 38 51 (.bin .add 0 50) rfl rfl) (Graph.row wf s u 45 58 (.bin .sub 20 49) rfl rfl) (Graph.row wf s u 46 59 (.bin .add 3 58) rfl rfl) rfl (by norm_num) rfl rfl rfl rfl

theorem core2 (s1 s4 s7 s10 x13 x18 x21 x26 x27 x28 x46 x47 x48 x52 x53 x60 x64 x66 x69 y0 y1 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex18 : x18 = (s7 * x13))
    (ex21 : x21 = (s10 * x13))
    (ex26 : x26 = (s1 - s4))
    (ex27 : x27 = (x18 - x21))
    (ex28 : x28 = (x26 + x27))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex52 : x52 = (x28 * x48))
    (ex53 : x53 = (x18 + x52))
    (ex60 : x60 = (x21 - x52))
    (ex64 : x64 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex66 : x66 = (x53 * x64))
    (ex69 : x69 = (x60 * x64))
    (ey0 : y0 = (x66 + x69))
    (ey1 : y1 = (s7 + s10))
    : y0 = y1 := by
  have h31 : x18 = 1/8*s7 := by linear_combination ex18 + (s7)*ex13
  have h32 : x21 = 1/8*s10 := by linear_combination ex21 + (s10)*ex13
  have h33 : x27 = -1/8*s10 + 1/8*s7 := by linear_combination ex27 + h31 - h32
  have h34 : x28 = s1 - 1/8*s10 - s4 + 1/8*s7 := by linear_combination ex28 + ex26 + h33
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x52 = 1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/16*s7*x46 := by linear_combination ex52 + (x48)*h34 + (s1 - 1/8*s10 - s4 + 1/8*s7)*h54
  have h56 : x53 = 1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/8*s7 + 1/16*s7*x46 := by linear_combination ex53 + h31 + h55
  have h57 : x60 = -1/2*s1*x46 + 1/8*s10 + 1/16*s10*x46 + 1/2*s4*x46 - 1/16*s7*x46 := by linear_combination ex60 + h32 - h55
  have h58 : x66 = 4*s1*x46 - 1/2*s10*x46 - 4*s4*x46 + s7 + 1/2*s7*x46 := by linear_combination ex66 + (x64)*h56 + (1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/8*s7 + 1/16*s7*x46)*ex64
  have h59 : x69 = -4*s1*x46 + s10 + 1/2*s10*x46 + 4*s4*x46 - 1/2*s7*x46 := by linear_combination ex69 + (x64)*h57 + (-1/2*s1*x46 + 1/8*s10 + 1/16*s10*x46 + 1/2*s4*x46 - 1/16*s7*x46)*ex64
  have h60 : y0 = s10 + s7 := by linear_combination ey0 + h58 + h59
  have h61 : y0 = y1 := by linear_combination h60 - ey1
  exact h61

/-- velocity balance y -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 7) + (n 10)) = ((s 7) + (s 10))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 10 rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 4) (g.valR s u 7) (g.valR s u 10) (g.valR s u 13) (g.valR s u 18) (g.valR s u 21) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 52) (g.valR s u 53) (g.valR s u 60) (g.valR s u 64) (g.valR s u 66) (g.valR s u 69) _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 5 18 (.bin .mul 7 13) rfl rfl) (Graph.row wf s u 8 21 (.bin .mul 10 13) rfl rfl) (Graph.row wf s u 13 26 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 14 27 (.bin .sub 18 21) rfl rfl) (Graph.row wf s u 15 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 39 52 (.bin .mul 28 48) rfl rfl) (Graph.row wf s u 40 53 (.bin .add 18 52) rfl rfl) (Graph.row wf s u 47 60 (.bin .sub 21 52) rfl rfl) (Graph.row wf s u 51 64 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 53 66 (.bin .mul 53 64) rfl rfl) (Graph.row wf s u 56 69 (.bin .mul 60 64) rfl rfl) rfl rfl

theorem core3 (s1 s4 s7 s10 x13 x18 x21 x26 x27 x28 x46 x47 x48 x52 x53 x54 x60 x61 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex18 : x18 = (s7 * x13))
    (ex21 : x21 = (s10 * x13))
    (ex26 : x26 = (s1 - s4))
    (ex27 : x27 = (x18 - x21))
    (ex28 : x28 = (x26 + x27))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex52 : x52 = (x28 * x48))
    (ex53 : x53 = (x18 + x52))
    (ex54 : x54 = (s1 + x53))
    (ex60 : x60 = (x21 - x52))
    (ex61 : x61 = (s4 + x60))
    (ey0 : y0 = (x54 + x61))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey2 : y2 = (s7 + s10))
    (ey3 : y3 = (s1 + s4))
    (ey4 : y4 = (y1 * y2))
    (ey5 : y5 = (y3 + y4))
    : y0 = y5 := by
  have h31 : x18 = 1/8*s7 := by linear_combination ex18 + (s7)*ex13
  have h32 : x21 = 1/8*s10 := by linear_combination ex21 + (s10)*ex13
  have h33 : x27 = -1/8*s10 + 1/8*s7 := by linear_combination ex27 + h31 - h32
  have h34 : x28 = s1 - 1/8*s10 - s4 + 1/8*s7 := by linear_combination ex28 + ex26 + h33
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x52 = 1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/16*s7*x46 := by linear_combination ex52 + (x48)*h34 + (s1 - 1/8*s10 - s4 + 1/8*s7)*h54
  have h56 : x53 = 1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/8*s7 + 1/16*s7*x46 := by linear_combination ex53 + h31 + h55
  have h57 : x54 = s1 + 1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/8*s7 + 1/16*s7*x46 := by linear_combination ex54 + h56
  have h58 : x60 = -1/2*s1*x46 + 1/8*s10 + 1/16*s10*x46 + 1/2*s4*x46 - 1/16*s7*x46 := by linear_combination ex60 + h32 - h55
  have h59 : x61 = -1/2*s1*x46 + 1/8*s10 + 1/16*s10*x46 + s4 + 1/2*s4*x46 - 1/16*s7*x46 := by linear_combination ex61 + h58
  have h60 : y4 = 1/8*s10 + 1/8*s7 := by linear_combination ey4 + (y2)*ey1 + (1/8)*ey2
  have h61 : y0 = s1 + 1/8*s10 + s4 + 1/8*s7 := by linear_combination ey0 + h57 + h59
  have h62 : y5 = s1 + 1/8*s10 + s4 + 1/8*s7 := by linear_combination ey5 + ey3 + h60
  have h63 : y0 = y5 := by linear_combination h61 - h62
  exact h63

/-- position balance y -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 1) + (n 4)) = (((s 1) + (s 4)) + ((1/8:ℝ) * ((s 7) + (s 10))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 10 rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 4) (g.valR s u 7) (g.valR s u 10) (g.valR s u 13) (g.valR s u 18) (g.valR s u 21) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 60) (g.valR s u 61) _ (1/8:ℝ) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 5 18 (.bin .mul 7 13) rfl rfl) (Graph.row wf s u 8 21 (.bin .mul 10 13) rfl rfl) (Graph.row wf s u 13 26 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 14 27 (.bin .sub 18 21) rfl rfl) (Graph.row wf s u 15 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 39 52 (.bin .mul 28 48) rfl rfl) (Graph.row wf s u 40 53 (.bin .add 18 52) rfl rfl) (Graph.row wf s u 41 54 (.bin .add 1 53) rfl rfl) (Graph.row wf s u 47 60 (.bin .sub 21 52) rfl rfl) (Graph.row wf s u 48 61 (.bin .add 4 60) rfl rfl) rfl (by norm_num) rfl rfl rfl rfl

theorem core4 (s2 s5 s8 s11 u0 x13 x14 x15 x16 x19 x22 x29 x30 x31 x46 x47 x48 x55 x56 x62 x64 x67 x70 y0 y1 y2 y3 y4 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex14 : x14 = (u0 * x13))
    (ex15 : x15 = (s8 - x14))
    (ex16 : x16 = (s11 - x14))
    (ex19 : x19 = (x13 * x15))
    (ex22 : x22 = (x13 * x16))
    (ex29 : x29 = (s2 - s5))
    (ex30 : x30 = (x19 - x22))
    (ex31 : x31 = (x29 + x30))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex55 : x55 = (x31 * x48))
    (ex56 : x56 = (x19 + x55))
    (ex62 : x62 = (x22 - x55))
    (ex64 : x64 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex67 : x67 = (x56 * x64))
    (ex70 : x70 = (x62 * x64))
    (ey0 : y0 = (x67 + x70))
    (ey1 : y1 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ey2 : y2 = (u0 * y1))
    (ey3 : y3 = (s8 + s11))
    (ey4 : y4 = (y3 - y2))
    : y0 = y4 := by
  have h37 : x14 = 1/8*u0 := by linear_combination ex14 + (u0)*ex13
  have h38 : x15 = s8 - 1/8*u0 := by linear_combination ex15 - h37
  have h39 : x19 = 1/8*s8 - 1/64*u0 := by linear_combination ex19 + (x15)*ex13 + (1/8)*h38
  have h40 : x16 = s11 - 1/8*u0 := by linear_combination ex16 - h37
  have h41 : x22 = 1/8*s11 - 1/64*u0 := by linear_combination ex22 + (x16)*ex13 + (1/8)*h40
  have h42 : x30 = -1/8*s11 + 1/8*s8 := by linear_combination ex30 + h39 - h41
  have h43 : x31 = -1/8*s11 + s2 - s5 + 1/8*s8 := by linear_combination ex31 + ex29 + h42
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x55 = -1/16*s11*x46 + 1/2*s2*x46 - 1/2*s5*x46 + 1/16*s8*x46 := by linear_combination ex55 + (x48)*h43 + (-1/8*s11 + s2 - s5 + 1/8*s8)*h54
  have h56 : x56 = -1/16*s11*x46 + 1/2*s2*x46 - 1/2*s5*x46 + 1/8*s8 + 1/16*s8*x46 - 1/64*u0 := by linear_combination ex56 + h39 + h55
  have h57 : x62 = 1/8*s11 + 1/16*s11*x46 - 1/2*s2*x46 + 1/2*s5*x46 - 1/16*s8*x46 - 1/64*u0 := by linear_combination ex62 + h41 - h55
  have h58 : x67 = -1/2*s11*x46 + 4*s2*x46 - 4*s5*x46 + s8 + 1/2*s8*x46 - 1/8*u0 := by linear_combination ex67 + (x64)*h56 + (-1/16*s11*x46 + 1/2*s2*x46 - 1/2*s5*x46 + 1/8*s8 + 1/16*s8*x46 - 1/64*u0)*ex64
  have h59 : x70 = s11 + 1/2*s11*x46 - 4*s2*x46 + 4*s5*x46 - 1/2*s8*x46 - 1/8*u0 := by linear_combination ex70 + (x64)*h57 + (1/8*s11 + 1/16*s11*x46 - 1/2*s2*x46 + 1/2*s5*x46 - 1/16*s8*x46 - 1/64*u0)*ex64
  have h60 : y2 = 1/4*u0 := by linear_combination ey2 + (u0)*ey1
  have h61 : y0 = s11 + s8 - 1/4*u0 := by linear_combination ey0 + h58 + h59
  have h62 : y4 = s11 + s8 - 1/4*u0 := by linear_combination ey4 + ey3 - h60
  have h63 : y0 = y4 := by linear_combination h61 - h62
  exact h63

/-- velocity balance z -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 8) + (n 11)) = (((s 8) + (s 11)) - ((u 0) * (1/4:ℝ)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.input wf s u 0 12 rfl rfl)]
  exact core4 (g.valR s u 2) (g.valR s u 5) (g.valR s u 8) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 19) (g.valR s u 22) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 55) (g.valR s u 56) (g.valR s u 62) (g.valR s u 64) (g.valR s u 67) (g.valR s u 70) _ (1/4:ℝ) _ _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 1 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 2 15 (.bin .sub 8 14) rfl rfl) (Graph.row wf s u 3 16 (.bin .sub 11 14) rfl rfl) (Graph.row wf s u 6 19 (.bin .mul 13 15) rfl rfl) (Graph.row wf s u 9 22 (.bin .mul 13 16) rfl rfl) (Graph.row wf s u 16 29 (.bin .sub 2 5) rfl rfl) (Graph.row wf s u 17 30 (.bin .sub 19 22) rfl rfl) (Graph.row wf s u 18 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 42 55 (.bin .mul 31 48) rfl rfl) (Graph.row wf s u 43 56 (.bin .add 19 55) rfl rfl) (Graph.row wf s u 49 62 (.bin .sub 22 55) rfl rfl) (Graph.row wf s u 51 64 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 54 67 (.bin .mul 56 64) rfl rfl) (Graph.row wf s u 57 70 (.bin .mul 62 64) rfl rfl) rfl (by norm_num) rfl rfl rfl

theorem core5 (s2 s5 s8 s11 u0 x13 x14 x15 x16 x19 x22 x29 x30 x31 x46 x47 x48 x55 x56 x57 x62 x63 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex14 : x14 = (u0 * x13))
    (ex15 : x15 = (s8 - x14))
    (ex16 : x16 = (s11 - x14))
    (ex19 : x19 = (x13 * x15))
    (ex22 : x22 = (x13 * x16))
    (ex29 : x29 = (s2 - s5))
    (ex30 : x30 = (x19 - x22))
    (ex31 : x31 = (x29 + x30))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex55 : x55 = (x31 * x48))
    (ex56 : x56 = (x19 + x55))
    (ex57 : x57 = (s2 + x56))
    (ex62 : x62 = (x22 - x55))
    (ex63 : x63 = (s5 + x62))
    (ey0 : y0 = (x57 + x63))
    (ey1 : y1 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey2 : y2 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ey3 : y3 = (u0 * y2))
    (ey4 : y4 = (s8 + s11))
    (ey5 : y5 = (y4 - y3))
    (ey6 : y6 = (s2 + s5))
    (ey7 : y7 = (y1 * y5))
    (ey8 : y8 = (y6 + y7))
    : y0 = y8 := by
  have h37 : x14 = 1/8*u0 := by linear_combination ex14 + (u0)*ex13
  have h38 : x15 = s8 - 1/8*u0 := by linear_combination ex15 - h37
  have h39 : x19 = 1/8*s8 - 1/64*u0 := by linear_combination ex19 + (x15)*ex13 + (1/8)*h38
  have h40 : x16 = s11 - 1/8*u0 := by linear_combination ex16 - h37
  have h41 : x22 = 1/8*s11 - 1/64*u0 := by linear_combination ex22 + (x16)*ex13 + (1/8)*h40
  have h42 : x30 = -1/8*s11 + 1/8*s8 := by linear_combination ex30 + h39 - h41
  have h43 : x31 = -1/8*s11 + s2 - s5 + 1/8*s8 := by linear_combination ex31 + ex29 + h42
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x55 = -1/16*s11*x46 + 1/2*s2*x46 - 1/2*s5*x46 + 1/16*s8*x46 := by linear_combination ex55 + (x48)*h43 + (-1/8*s11 + s2 - s5 + 1/8*s8)*h54
  have h56 : x56 = -1/16*s11*x46 + 1/2*s2*x46 - 1/2*s5*x46 + 1/8*s8 + 1/16*s8*x46 - 1/64*u0 := by linear_combination ex56 + h39 + h55
  have h57 : x57 = -1/16*s11*x46 + s2 + 1/2*s2*x46 - 1/2*s5*x46 + 1/8*s8 + 1/16*s8*x46 - 1/64*u0 := by linear_combination ex57 + h56
  have h58 : x62 = 1/8*s11 + 1/16*s11*x46 - 1/2*s2*x46 + 1/2*s5*x46 - 1/16*s8*x46 - 1/64*u0 := by linear_combination ex62 + h41 - h55
  have h59 : x63 = 1/8*s11 + 1/16*s11*x46 - 1/2*s2*x46 + s5 + 1/2*s5*x46 - 1/16*s8*x46 - 1/64*u0 := by linear_combination ex63 + h58
  have h60 : y3 = 1/4*u0 := by linear_combination ey3 + (u0)*ey2
  have h61 : y5 = s11 + s8 - 1/4*u0 := by linear_combination ey5 + ey4 - h60
  have h62 : y7 = 1/8*s11 + 1/8*s8 - 1/32*u0 := by linear_combination ey7 + (y5)*ey1 + (1/8)*h61
  have h63 : y0 = 1/8*s11 + s2 + s5 + 1/8*s8 - 1/32*u0 := by linear_combination ey0 + h57 + h59
  have h64 : y8 = 1/8*s11 + s2 + s5 + 1/8*s8 - 1/32*u0 := by linear_combination ey8 + ey6 + h62
  have h65 : y0 = y8 := by linear_combination h63 - h64
  exact h65

/-- position balance z -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((n 2) + (n 5)) = (((s 2) + (s 5)) + ((1/8:ℝ) * (((s 8) + (s 11)) - ((u 0) * (1/4:ℝ)))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.input wf s u 0 12 rfl rfl)]
  exact core5 (g.valR s u 2) (g.valR s u 5) (g.valR s u 8) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 19) (g.valR s u 22) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 62) (g.valR s u 63) _ (1/8:ℝ) (1/4:ℝ) _ _ _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 1 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 2 15 (.bin .sub 8 14) rfl rfl) (Graph.row wf s u 3 16 (.bin .sub 11 14) rfl rfl) (Graph.row wf s u 6 19 (.bin .mul 13 15) rfl rfl) (Graph.row wf s u 9 22 (.bin .mul 13 16) rfl rfl) (Graph.row wf s u 16 29 (.bin .sub 2 5) rfl rfl) (Graph.row wf s u 17 30 (.bin .sub 19 22) rfl rfl) (Graph.row wf s u 18 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 42 55 (.bin .mul 31 48) rfl rfl) (Graph.row wf s u 43 56 (.bin .add 19 55) rfl rfl) (Graph.row wf s u 44 57 (.bin .add 2 56) rfl rfl) (Graph.row wf s u 49 62 (.bin .sub 22 55) rfl rfl) (Graph.row wf s u 50 63 (.bin .add 5 62) rfl rfl) rfl (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl

theorem core6 (s0 s3 s6 s9 x13 x17 x20 x23 x24 x25 x46 x47 x48 x49 x50 x51 x64 x65 y0 y1 y2 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex17 : x17 = (s6 * x13))
    (ex20 : x20 = (s9 * x13))
    (ex23 : x23 = (s0 - s3))
    (ex24 : x24 = (x17 - x20))
    (ex25 : x25 = (x23 + x24))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (x25 * x48))
    (ex50 : x50 = (x17 + x49))
    (ex51 : x51 = (s0 + x50))
    (ex64 : x64 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex65 : x65 = (x50 * x64))
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x51 - s0))
    (ey2 : y2 = (y0 * y1))
    : x65 = y2 := by
  have h26 : x17 = 1/8*s6 := by linear_combination ex17 + (s6)*ex13
  have h27 : x20 = 1/8*s9 := by linear_combination ex20 + (s9)*ex13
  have h28 : x24 = 1/8*s6 - 1/8*s9 := by linear_combination ex24 + h26 - h27
  have h29 : x25 = s0 - s3 + 1/8*s6 - 1/8*s9 := by linear_combination ex25 + ex23 + h28
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x49 = 1/2*s0*x46 - 1/2*s3*x46 + 1/16*s6*x46 - 1/16*s9*x46 := by linear_combination ex49 + (x48)*h29 + (s0 - s3 + 1/8*s6 - 1/8*s9)*h54
  have h56 : x50 = 1/2*s0*x46 - 1/2*s3*x46 + 1/8*s6 + 1/16*s6*x46 - 1/16*s9*x46 := by linear_combination ex50 + h26 + h55
  have h57 : x51 = s0 + 1/2*s0*x46 - 1/2*s3*x46 + 1/8*s6 + 1/16*s6*x46 - 1/16*s9*x46 := by linear_combination ex51 + h56
  have h58 : x65 = 4*s0*x46 - 4*s3*x46 + s6 + 1/2*s6*x46 - 1/2*s9*x46 := by linear_combination ex65 + (x64)*h56 + (1/2*s0*x46 - 1/2*s3*x46 + 1/8*s6 + 1/16*s6*x46 - 1/16*s9*x46)*ex64
  have h59 : y1 = 1/2*s0*x46 - 1/2*s3*x46 + 1/8*s6 + 1/16*s6*x46 - 1/16*s9*x46 := by linear_combination ey1 + h57
  have h60 : y2 = 4*s0*x46 - 4*s3*x46 + s6 + 1/2*s6*x46 - 1/2*s9*x46 := by linear_combination ey2 + (y1)*ey0 + (8)*h59
  have h61 : x65 = y2 := by linear_combination h58 - h60
  exact h61

/-- velocity from displacement 0 x -/
def Fact6 (s u n : Nat → ℝ) : Prop := (n 6) = ((8:ℝ) * ((n 0) - (s 0)))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 0 rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 3) (g.valR s u 6) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 64) (g.valR s u 65) (8:ℝ) _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 4 17 (.bin .mul 6 13) rfl rfl) (Graph.row wf s u 7 20 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 10 23 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 11 24 (.bin .sub 17 20) rfl rfl) (Graph.row wf s u 12 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 36 49 (.bin .mul 25 48) rfl rfl) (Graph.row wf s u 37 50 (.bin .add 17 49) rfl rfl) (Graph.row wf s u 38 51 (.bin .add 0 50) rfl rfl) (Graph.row wf s u 51 64 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 52 65 (.bin .mul 50 64) rfl rfl) (by norm_num) rfl rfl

theorem core7 (s1 s4 s7 s10 x13 x18 x21 x26 x27 x28 x46 x47 x48 x52 x53 x54 x64 x66 y0 y1 y2 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex18 : x18 = (s7 * x13))
    (ex21 : x21 = (s10 * x13))
    (ex26 : x26 = (s1 - s4))
    (ex27 : x27 = (x18 - x21))
    (ex28 : x28 = (x26 + x27))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex52 : x52 = (x28 * x48))
    (ex53 : x53 = (x18 + x52))
    (ex54 : x54 = (s1 + x53))
    (ex64 : x64 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex66 : x66 = (x53 * x64))
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x54 - s1))
    (ey2 : y2 = (y0 * y1))
    : x66 = y2 := by
  have h31 : x18 = 1/8*s7 := by linear_combination ex18 + (s7)*ex13
  have h32 : x21 = 1/8*s10 := by linear_combination ex21 + (s10)*ex13
  have h33 : x27 = -1/8*s10 + 1/8*s7 := by linear_combination ex27 + h31 - h32
  have h34 : x28 = s1 - 1/8*s10 - s4 + 1/8*s7 := by linear_combination ex28 + ex26 + h33
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x52 = 1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/16*s7*x46 := by linear_combination ex52 + (x48)*h34 + (s1 - 1/8*s10 - s4 + 1/8*s7)*h54
  have h56 : x53 = 1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/8*s7 + 1/16*s7*x46 := by linear_combination ex53 + h31 + h55
  have h57 : x54 = s1 + 1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/8*s7 + 1/16*s7*x46 := by linear_combination ex54 + h56
  have h58 : x66 = 4*s1*x46 - 1/2*s10*x46 - 4*s4*x46 + s7 + 1/2*s7*x46 := by linear_combination ex66 + (x64)*h56 + (1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/8*s7 + 1/16*s7*x46)*ex64
  have h59 : y1 = 1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/8*s7 + 1/16*s7*x46 := by linear_combination ey1 + h57
  have h60 : y2 = 4*s1*x46 - 1/2*s10*x46 - 4*s4*x46 + s7 + 1/2*s7*x46 := by linear_combination ey2 + (y1)*ey0 + (8)*h59
  have h61 : x66 = y2 := by linear_combination h58 - h60
  exact h61

/-- velocity from displacement 0 y -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 7) = ((8:ℝ) * ((n 1) - (s 1)))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 1 rfl)]
  exact core7 (g.valR s u 1) (g.valR s u 4) (g.valR s u 7) (g.valR s u 10) (g.valR s u 13) (g.valR s u 18) (g.valR s u 21) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 64) (g.valR s u 66) (8:ℝ) _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 5 18 (.bin .mul 7 13) rfl rfl) (Graph.row wf s u 8 21 (.bin .mul 10 13) rfl rfl) (Graph.row wf s u 13 26 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 14 27 (.bin .sub 18 21) rfl rfl) (Graph.row wf s u 15 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 39 52 (.bin .mul 28 48) rfl rfl) (Graph.row wf s u 40 53 (.bin .add 18 52) rfl rfl) (Graph.row wf s u 41 54 (.bin .add 1 53) rfl rfl) (Graph.row wf s u 51 64 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 53 66 (.bin .mul 53 64) rfl rfl) (by norm_num) rfl rfl

theorem core8 (s2 s5 s8 s11 u0 x13 x14 x15 x16 x19 x22 x29 x30 x31 x46 x47 x48 x55 x56 x57 x64 x67 y0 y1 y2 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex14 : x14 = (u0 * x13))
    (ex15 : x15 = (s8 - x14))
    (ex16 : x16 = (s11 - x14))
    (ex19 : x19 = (x13 * x15))
    (ex22 : x22 = (x13 * x16))
    (ex29 : x29 = (s2 - s5))
    (ex30 : x30 = (x19 - x22))
    (ex31 : x31 = (x29 + x30))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex55 : x55 = (x31 * x48))
    (ex56 : x56 = (x19 + x55))
    (ex57 : x57 = (s2 + x56))
    (ex64 : x64 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex67 : x67 = (x56 * x64))
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x57 - s2))
    (ey2 : y2 = (y0 * y1))
    : x67 = y2 := by
  have h37 : x14 = 1/8*u0 := by linear_combination ex14 + (u0)*ex13
  have h38 : x15 = s8 - 1/8*u0 := by linear_combination ex15 - h37
  have h39 : x19 = 1/8*s8 - 1/64*u0 := by linear_combination ex19 + (x15)*ex13 + (1/8)*h38
  have h40 : x16 = s11 - 1/8*u0 := by linear_combination ex16 - h37
  have h41 : x22 = 1/8*s11 - 1/64*u0 := by linear_combination ex22 + (x16)*ex13 + (1/8)*h40
  have h42 : x30 = -1/8*s11 + 1/8*s8 := by linear_combination ex30 + h39 - h41
  have h43 : x31 = -1/8*s11 + s2 - s5 + 1/8*s8 := by linear_combination ex31 + ex29 + h42
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x55 = -1/16*s11*x46 + 1/2*s2*x46 - 1/2*s5*x46 + 1/16*s8*x46 := by linear_combination ex55 + (x48)*h43 + (-1/8*s11 + s2 - s5 + 1/8*s8)*h54
  have h56 : x56 = -1/16*s11*x46 + 1/2*s2*x46 - 1/2*s5*x46 + 1/8*s8 + 1/16*s8*x46 - 1/64*u0 := by linear_combination ex56 + h39 + h55
  have h57 : x57 = -1/16*s11*x46 + s2 + 1/2*s2*x46 - 1/2*s5*x46 + 1/8*s8 + 1/16*s8*x46 - 1/64*u0 := by linear_combination ex57 + h56
  have h58 : x67 = -1/2*s11*x46 + 4*s2*x46 - 4*s5*x46 + s8 + 1/2*s8*x46 - 1/8*u0 := by linear_combination ex67 + (x64)*h56 + (-1/16*s11*x46 + 1/2*s2*x46 - 1/2*s5*x46 + 1/8*s8 + 1/16*s8*x46 - 1/64*u0)*ex64
  have h59 : y1 = -1/16*s11*x46 + 1/2*s2*x46 - 1/2*s5*x46 + 1/8*s8 + 1/16*s8*x46 - 1/64*u0 := by linear_combination ey1 + h57
  have h60 : y2 = -1/2*s11*x46 + 4*s2*x46 - 4*s5*x46 + s8 + 1/2*s8*x46 - 1/8*u0 := by linear_combination ey2 + (y1)*ey0 + (8)*h59
  have h61 : x67 = y2 := by linear_combination h58 - h60
  exact h61

/-- velocity from displacement 0 z -/
def Fact8 (s u n : Nat → ℝ) : Prop := (n 8) = ((8:ℝ) * ((n 2) - (s 2)))

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 2 rfl)]
  exact core8 (g.valR s u 2) (g.valR s u 5) (g.valR s u 8) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 19) (g.valR s u 22) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 64) (g.valR s u 67) (8:ℝ) _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 1 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 2 15 (.bin .sub 8 14) rfl rfl) (Graph.row wf s u 3 16 (.bin .sub 11 14) rfl rfl) (Graph.row wf s u 6 19 (.bin .mul 13 15) rfl rfl) (Graph.row wf s u 9 22 (.bin .mul 13 16) rfl rfl) (Graph.row wf s u 16 29 (.bin .sub 2 5) rfl rfl) (Graph.row wf s u 17 30 (.bin .sub 19 22) rfl rfl) (Graph.row wf s u 18 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 42 55 (.bin .mul 31 48) rfl rfl) (Graph.row wf s u 43 56 (.bin .add 19 55) rfl rfl) (Graph.row wf s u 44 57 (.bin .add 2 56) rfl rfl) (Graph.row wf s u 51 64 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 54 67 (.bin .mul 56 64) rfl rfl) (by norm_num) rfl rfl

theorem core9 (s0 s3 s6 s9 x13 x17 x20 x23 x24 x25 x46 x47 x48 x49 x58 x59 x64 x68 y0 y1 y2 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex17 : x17 = (s6 * x13))
    (ex20 : x20 = (s9 * x13))
    (ex23 : x23 = (s0 - s3))
    (ex24 : x24 = (x17 - x20))
    (ex25 : x25 = (x23 + x24))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (x25 * x48))
    (ex58 : x58 = (x20 - x49))
    (ex59 : x59 = (s3 + x58))
    (ex64 : x64 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex68 : x68 = (x58 * x64))
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x59 - s3))
    (ey2 : y2 = (y0 * y1))
    : x68 = y2 := by
  have h26 : x17 = 1/8*s6 := by linear_combination ex17 + (s6)*ex13
  have h27 : x20 = 1/8*s9 := by linear_combination ex20 + (s9)*ex13
  have h28 : x24 = 1/8*s6 - 1/8*s9 := by linear_combination ex24 + h26 - h27
  have h29 : x25 = s0 - s3 + 1/8*s6 - 1/8*s9 := by linear_combination ex25 + ex23 + h28
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x49 = 1/2*s0*x46 - 1/2*s3*x46 + 1/16*s6*x46 - 1/16*s9*x46 := by linear_combination ex49 + (x48)*h29 + (s0 - s3 + 1/8*s6 - 1/8*s9)*h54
  have h56 : x58 = -1/2*s0*x46 + 1/2*s3*x46 - 1/16*s6*x46 + 1/8*s9 + 1/16*s9*x46 := by linear_combination ex58 + h27 - h55
  have h57 : x59 = -1/2*s0*x46 + s3 + 1/2*s3*x46 - 1/16*s6*x46 + 1/8*s9 + 1/16*s9*x46 := by linear_combination ex59 + h56
  have h58 : x68 = -4*s0*x46 + 4*s3*x46 - 1/2*s6*x46 + s9 + 1/2*s9*x46 := by linear_combination ex68 + (x64)*h56 + (-1/2*s0*x46 + 1/2*s3*x46 - 1/16*s6*x46 + 1/8*s9 + 1/16*s9*x46)*ex64
  have h59 : y1 = -1/2*s0*x46 + 1/2*s3*x46 - 1/16*s6*x46 + 1/8*s9 + 1/16*s9*x46 := by linear_combination ey1 + h57
  have h60 : y2 = -4*s0*x46 + 4*s3*x46 - 1/2*s6*x46 + s9 + 1/2*s9*x46 := by linear_combination ey2 + (y1)*ey0 + (8)*h59
  have h61 : x68 = y2 := by linear_combination h58 - h60
  exact h61

/-- velocity from displacement 1 x -/
def Fact9 (s u n : Nat → ℝ) : Prop := (n 9) = ((8:ℝ) * ((n 3) - (s 3)))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.state wf s u 3 rfl)]
  exact core9 (g.valR s u 0) (g.valR s u 3) (g.valR s u 6) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 58) (g.valR s u 59) (g.valR s u 64) (g.valR s u 68) (8:ℝ) _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 4 17 (.bin .mul 6 13) rfl rfl) (Graph.row wf s u 7 20 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 10 23 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 11 24 (.bin .sub 17 20) rfl rfl) (Graph.row wf s u 12 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 36 49 (.bin .mul 25 48) rfl rfl) (Graph.row wf s u 45 58 (.bin .sub 20 49) rfl rfl) (Graph.row wf s u 46 59 (.bin .add 3 58) rfl rfl) (Graph.row wf s u 51 64 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 55 68 (.bin .mul 58 64) rfl rfl) (by norm_num) rfl rfl

theorem core10 (s1 s4 s7 s10 x13 x18 x21 x26 x27 x28 x46 x47 x48 x52 x60 x61 x64 x69 y0 y1 y2 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex18 : x18 = (s7 * x13))
    (ex21 : x21 = (s10 * x13))
    (ex26 : x26 = (s1 - s4))
    (ex27 : x27 = (x18 - x21))
    (ex28 : x28 = (x26 + x27))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex52 : x52 = (x28 * x48))
    (ex60 : x60 = (x21 - x52))
    (ex61 : x61 = (s4 + x60))
    (ex64 : x64 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex69 : x69 = (x60 * x64))
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x61 - s4))
    (ey2 : y2 = (y0 * y1))
    : x69 = y2 := by
  have h31 : x18 = 1/8*s7 := by linear_combination ex18 + (s7)*ex13
  have h32 : x21 = 1/8*s10 := by linear_combination ex21 + (s10)*ex13
  have h33 : x27 = -1/8*s10 + 1/8*s7 := by linear_combination ex27 + h31 - h32
  have h34 : x28 = s1 - 1/8*s10 - s4 + 1/8*s7 := by linear_combination ex28 + ex26 + h33
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x52 = 1/2*s1*x46 - 1/16*s10*x46 - 1/2*s4*x46 + 1/16*s7*x46 := by linear_combination ex52 + (x48)*h34 + (s1 - 1/8*s10 - s4 + 1/8*s7)*h54
  have h56 : x60 = -1/2*s1*x46 + 1/8*s10 + 1/16*s10*x46 + 1/2*s4*x46 - 1/16*s7*x46 := by linear_combination ex60 + h32 - h55
  have h57 : x61 = -1/2*s1*x46 + 1/8*s10 + 1/16*s10*x46 + s4 + 1/2*s4*x46 - 1/16*s7*x46 := by linear_combination ex61 + h56
  have h58 : x69 = -4*s1*x46 + s10 + 1/2*s10*x46 + 4*s4*x46 - 1/2*s7*x46 := by linear_combination ex69 + (x64)*h56 + (-1/2*s1*x46 + 1/8*s10 + 1/16*s10*x46 + 1/2*s4*x46 - 1/16*s7*x46)*ex64
  have h59 : y1 = -1/2*s1*x46 + 1/8*s10 + 1/16*s10*x46 + 1/2*s4*x46 - 1/16*s7*x46 := by linear_combination ey1 + h57
  have h60 : y2 = -4*s1*x46 + s10 + 1/2*s10*x46 + 4*s4*x46 - 1/2*s7*x46 := by linear_combination ey2 + (y1)*ey0 + (8)*h59
  have h61 : x69 = y2 := by linear_combination h58 - h60
  exact h61

/-- velocity from displacement 1 y -/
def Fact10 (s u n : Nat → ℝ) : Prop := (n 10) = ((8:ℝ) * ((n 4) - (s 4)))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.state wf s u 4 rfl)]
  exact core10 (g.valR s u 1) (g.valR s u 4) (g.valR s u 7) (g.valR s u 10) (g.valR s u 13) (g.valR s u 18) (g.valR s u 21) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 52) (g.valR s u 60) (g.valR s u 61) (g.valR s u 64) (g.valR s u 69) (8:ℝ) _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 5 18 (.bin .mul 7 13) rfl rfl) (Graph.row wf s u 8 21 (.bin .mul 10 13) rfl rfl) (Graph.row wf s u 13 26 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 14 27 (.bin .sub 18 21) rfl rfl) (Graph.row wf s u 15 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 39 52 (.bin .mul 28 48) rfl rfl) (Graph.row wf s u 47 60 (.bin .sub 21 52) rfl rfl) (Graph.row wf s u 48 61 (.bin .add 4 60) rfl rfl) (Graph.row wf s u 51 64 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 56 69 (.bin .mul 60 64) rfl rfl) (by norm_num) rfl rfl

theorem core11 (s2 s5 s8 s11 u0 x13 x14 x15 x16 x19 x22 x29 x30 x31 x46 x47 x48 x55 x62 x63 x64 x70 y0 y1 y2 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex14 : x14 = (u0 * x13))
    (ex15 : x15 = (s8 - x14))
    (ex16 : x16 = (s11 - x14))
    (ex19 : x19 = (x13 * x15))
    (ex22 : x22 = (x13 * x16))
    (ex29 : x29 = (s2 - s5))
    (ex30 : x30 = (x19 - x22))
    (ex31 : x31 = (x29 + x30))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex55 : x55 = (x31 * x48))
    (ex62 : x62 = (x22 - x55))
    (ex63 : x63 = (s5 + x62))
    (ex64 : x64 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (x62 * x64))
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x63 - s5))
    (ey2 : y2 = (y0 * y1))
    : x70 = y2 := by
  have h37 : x14 = 1/8*u0 := by linear_combination ex14 + (u0)*ex13
  have h38 : x15 = s8 - 1/8*u0 := by linear_combination ex15 - h37
  have h39 : x19 = 1/8*s8 - 1/64*u0 := by linear_combination ex19 + (x15)*ex13 + (1/8)*h38
  have h40 : x16 = s11 - 1/8*u0 := by linear_combination ex16 - h37
  have h41 : x22 = 1/8*s11 - 1/64*u0 := by linear_combination ex22 + (x16)*ex13 + (1/8)*h40
  have h42 : x30 = -1/8*s11 + 1/8*s8 := by linear_combination ex30 + h39 - h41
  have h43 : x31 = -1/8*s11 + s2 - s5 + 1/8*s8 := by linear_combination ex31 + ex29 + h42
  have h54 : x48 = 1/2*x46 := by linear_combination ex48 + (x46)*ex47
  have h55 : x55 = -1/16*s11*x46 + 1/2*s2*x46 - 1/2*s5*x46 + 1/16*s8*x46 := by linear_combination ex55 + (x48)*h43 + (-1/8*s11 + s2 - s5 + 1/8*s8)*h54
  have h56 : x62 = 1/8*s11 + 1/16*s11*x46 - 1/2*s2*x46 + 1/2*s5*x46 - 1/16*s8*x46 - 1/64*u0 := by linear_combination ex62 + h41 - h55
  have h57 : x63 = 1/8*s11 + 1/16*s11*x46 - 1/2*s2*x46 + s5 + 1/2*s5*x46 - 1/16*s8*x46 - 1/64*u0 := by linear_combination ex63 + h56
  have h58 : x70 = s11 + 1/2*s11*x46 - 4*s2*x46 + 4*s5*x46 - 1/2*s8*x46 - 1/8*u0 := by linear_combination ex70 + (x64)*h56 + (1/8*s11 + 1/16*s11*x46 - 1/2*s2*x46 + 1/2*s5*x46 - 1/16*s8*x46 - 1/64*u0)*ex64
  have h59 : y1 = 1/8*s11 + 1/16*s11*x46 - 1/2*s2*x46 + 1/2*s5*x46 - 1/16*s8*x46 - 1/64*u0 := by linear_combination ey1 + h57
  have h60 : y2 = s11 + 1/2*s11*x46 - 4*s2*x46 + 4*s5*x46 - 1/2*s8*x46 - 1/8*u0 := by linear_combination ey2 + (y1)*ey0 + (8)*h59
  have h61 : x70 = y2 := by linear_combination h58 - h60
  exact h61

/-- velocity from displacement 1 z -/
def Fact11 (s u n : Nat → ℝ) : Prop := (n 11) = ((8:ℝ) * ((n 5) - (s 5)))

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 5 rfl)]
  exact core11 (g.valR s u 2) (g.valR s u 5) (g.valR s u 8) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 19) (g.valR s u 22) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 55) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 70) (8:ℝ) _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 1 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 2 15 (.bin .sub 8 14) rfl rfl) (Graph.row wf s u 3 16 (.bin .sub 11 14) rfl rfl) (Graph.row wf s u 6 19 (.bin .mul 13 15) rfl rfl) (Graph.row wf s u 9 22 (.bin .mul 13 16) rfl rfl) (Graph.row wf s u 16 29 (.bin .sub 2 5) rfl rfl) (Graph.row wf s u 17 30 (.bin .sub 19 22) rfl rfl) (Graph.row wf s u 18 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 42 55 (.bin .mul 31 48) rfl rfl) (Graph.row wf s u 49 62 (.bin .sub 22 55) rfl rfl) (Graph.row wf s u 50 63 (.bin .add 5 62) rfl rfl) (Graph.row wf s u 51 64 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 57 70 (.bin .mul 62 64) rfl rfl) (by norm_num) rfl rfl

theorem core12 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u0 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x71 x72 x73 x74 x75 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex14 : x14 = (u0 * x13))
    (ex15 : x15 = (s8 - x14))
    (ex16 : x16 = (s11 - x14))
    (ex17 : x17 = (s6 * x13))
    (ex18 : x18 = (s7 * x13))
    (ex19 : x19 = (x13 * x15))
    (ex20 : x20 = (s9 * x13))
    (ex21 : x21 = (s10 * x13))
    (ex22 : x22 = (x13 * x16))
    (ex23 : x23 = (s0 - s3))
    (ex24 : x24 = (x17 - x20))
    (ex25 : x25 = (x23 + x24))
    (ex26 : x26 = (s1 - s4))
    (ex27 : x27 = (x18 - x21))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (s2 - s5))
    (ex30 : x30 = (x19 - x22))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (x25 * x25))
    (ex33 : x33 = (x28 * x28))
    (ex34 : x34 = (x32 + x33))
    (ex35 : x35 = (x31 * x31))
    (ex36 : x36 = (x34 + x35))
    (ex37 : x37 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex38 : x38 = (x36 - x37))
    (ex39 : x39 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = (max x38 x39))
    (ex41 : x41 = (x37 + x40))
    (ex42 : x42 = √x41)
    (ex43 : x43 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = x42⁻¹)
    (ex45 : x45 = (x44 - x43))
    (ex46 : x46 = (max x45 x39))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (x25 * x48))
    (ex50 : x50 = (x17 + x49))
    (ex51 : x51 = (s0 + x50))
    (ex52 : x52 = (x28 * x48))
    (ex53 : x53 = (x18 + x52))
    (ex54 : x54 = (s1 + x53))
    (ex55 : x55 = (x31 * x48))
    (ex56 : x56 = (x19 + x55))
    (ex57 : x57 = (s2 + x56))
    (ex58 : x58 = (x20 - x49))
    (ex59 : x59 = (s3 + x58))
    (ex60 : x60 = (x21 - x52))
    (ex61 : x61 = (s4 + x60))
    (ex62 : x62 = (x22 - x55))
    (ex63 : x63 = (s5 + x62))
    (ex71 : x71 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex72 : x72 = ((-1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex73 : x73 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex74 : x74 = ((13:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex75 : x75 = ((17:ℤ):ℝ)/((16:ℕ):ℝ))
    (g0 : x71 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g2 : x72 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g3 : s1 ≤ x73 + ((0:ℕ):ℝ)/2^0)
    (g4 : x72 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x73 + ((0:ℕ):ℝ)/2^0)
    (g6 : x74 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x75 + ((0:ℕ):ℝ)/2^0)
    (g8 : x72 ≤ s4 + ((0:ℕ):ℝ)/2^0)
    (g9 : s4 ≤ x73 + ((0:ℕ):ℝ)/2^0)
    (g10 : x72 ≤ s5 + ((0:ℕ):ℝ)/2^0)
    (g11 : s5 ≤ x73 + ((0:ℕ):ℝ)/2^0)
    (g12 : x71 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g13 : s6 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g14 : x71 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (g15 : s7 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g16 : x71 ≤ s8 + ((0:ℕ):ℝ)/2^0)
    (g17 : s8 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g18 : x71 ≤ s9 + ((0:ℕ):ℝ)/2^0)
    (g19 : s9 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g20 : x71 ≤ s10 + ((0:ℕ):ℝ)/2^0)
    (g21 : s10 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g22 : x71 ≤ s11 + ((0:ℕ):ℝ)/2^0)
    (g23 : s11 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x51 - x59))
    (ey2 : y2 = (x54 - x61))
    (ey3 : y3 = (x57 - x63))
    (ey4 : y4 = (y1 * y1))
    (ey5 : y5 = (y2 * y2))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (y3 * y3))
    (ey8 : y8 = (y6 + y7))
    : y0 ≤ y8 := by
  have bd0 : (-1/16:ℝ) ≤ s2 := by linear_combination g4 - ex72
  have bd1 : s5 ≤ (1/16:ℝ) := by linear_combination g11 + ex73
  have bd2 : (-1/4:ℝ) ≤ s8 := by linear_combination g16 - ex71
  have bd3 : s11 ≤ (1/4:ℝ) := by linear_combination g23 + ex37
  have bd4 : s2 ≤ (1/16:ℝ) := by linear_combination g5 + ex73
  have bd5 : (-1/16:ℝ) ≤ s5 := by linear_combination g10 - ex72
  have bd6 : s8 ≤ (1/4:ℝ) := by linear_combination g17 + ex37
  have bd7 : (-1/4:ℝ) ≤ s11 := by linear_combination g22 - ex71
  have bd8 : (-1/16:ℝ) ≤ s1 := by linear_combination g2 - ex72
  have bd9 : s4 ≤ (1/16:ℝ) := by linear_combination g9 + ex73
  have bd10 : (-1/4:ℝ) ≤ s7 := by linear_combination g14 - ex71
  have bd11 : s10 ≤ (1/4:ℝ) := by linear_combination g21 + ex37
  have bd12 : s1 ≤ (1/16:ℝ) := by linear_combination g3 + ex73
  have bd13 : (-1/16:ℝ) ≤ s4 := by linear_combination g8 - ex72
  have bd14 : s7 ≤ (1/4:ℝ) := by linear_combination g15 + ex37
  have bd15 : (-1/4:ℝ) ≤ s10 := by linear_combination g20 - ex71
  have bd16 : (-1/4:ℝ) ≤ s0 := by linear_combination g0 - ex71
  have bd17 : s3 ≤ (17/16:ℝ) := by linear_combination g7 + ex75
  have bd18 : (-1/4:ℝ) ≤ s6 := by linear_combination g12 - ex71
  have bd19 : s9 ≤ (1/4:ℝ) := by linear_combination g19 + ex37
  have bd20 : s0 ≤ (1/4:ℝ) := by linear_combination g1 + ex37
  have bd21 : (13/16:ℝ) ≤ s3 := by linear_combination g6 - ex74
  have bd22 : s6 ≤ (1/4:ℝ) := by linear_combination g13 + ex37
  have bd23 : (-1/4:ℝ) ≤ s9 := by linear_combination g18 - ex71
  have bd24 : (1/2:ℝ) ≤ (-x25) := by rw [ex25, ex24, ex23, ex20, ex17, ex13]; linear_combination (1:ℝ) * bd20 + (1:ℝ) * bd21 + (1/8:ℝ) * bd22 + (1/8:ℝ) * bd23
  have bd25 : 0 ≤ (1/2:ℝ) := by norm_num
  have bd26 : (1/2:ℝ) * (1/2:ℝ) ≤ x25 * x25 := by simpa only [neg_mul_neg] using mul_le_mul bd24 bd24 bd25 (bd25.trans bd24)
  have bd27 : x37 ≤ x36 := by rw [ex37, ex36, ex35, ex34, ex33, ex32]; linear_combination bd26 + (mul_self_nonneg x31) + (mul_self_nonneg x28)
  have bd28 : 0 < x36 := lt_of_lt_of_le (by norm_num [ex37]) bd27
  have bd29 : x41 = x36 := by rw [ex41, ex40, ex38, max_eq_left (show x39 ≤ x36 - x37 by linear_combination ex39 + bd27)]; ring
  have bd30 : 0 < x42 := by rw [ex42, bd29]; exact Real.sqrt_pos.2 bd28
  have bd31 : x42 ^ 2 = x36 := by rw [ex42, bd29]; exact Real.sq_sqrt bd28.le
  have bd32 : x44 * x42 = x43 := by rw [ex44]; field_simp [bd30.ne'] <;> norm_num [ex43]
  have bd33 : x44 ≤ 1 + x46 := by rw [ex46]; linear_combination (le_max_left x45 x39) - ex45 + ex43
  have bd34 : x43 ≤ (1 + x46) * x42 := bd32.symm.trans_le (mul_le_mul_of_nonneg_right bd33 bd30.le)
  have bd35 : 0 ≤ x43 := by norm_num [ex43]
  have bd36 : y8 = (1 + x46) ^ 2 * x36 := by norm_num [ey8, ey7, ey6, ey5, ey4, ey3, ey2, ey1, ex63, ex62, ex61, ex60, ex59, ex58, ex57, ex56, ex55, ex54, ex53, ex52, ex51, ex50, ex49, ex48, ex47, ex36, ex35, ex34, ex33, ex32, ex31, ex30, ex29, ex28, ex27, ex26, ex25, ex24, ex23, ex22, ex21, ex20, ex19, ex18, ex17, ex16, ex15, ex14, ex13] <;> ring
  have bd37 : y0 = x43 * x43 := by norm_num [ey0, ex43] <;> ring
  rw [bd37, bd36, ← bd31, ← mul_pow, pow_two]
  exact mul_le_mul bd34 bd34 bd35 (bd35.trans bd34)

/-- pair squared separation after one sweep -/
def Fact12 (s u n : Nat → ℝ) : Prop := (1:ℝ) ≤ (((((n 0) - (n 3)) * ((n 0) - (n 3))) + (((n 1) - (n 4)) * ((n 1) - (n 4)))) + (((n 2) - (n 5)) * ((n 2) - (n 5))))

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  exact core12 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (1:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 1 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 2 15 (.bin .sub 8 14) rfl rfl) (Graph.row wf s u 3 16 (.bin .sub 11 14) rfl rfl) (Graph.row wf s u 4 17 (.bin .mul 6 13) rfl rfl) (Graph.row wf s u 5 18 (.bin .mul 7 13) rfl rfl) (Graph.row wf s u 6 19 (.bin .mul 13 15) rfl rfl) (Graph.row wf s u 7 20 (.bin .mul 9 13) rfl rfl) (Graph.row wf s u 8 21 (.bin .mul 10 13) rfl rfl) (Graph.row wf s u 9 22 (.bin .mul 13 16) rfl rfl) (Graph.row wf s u 10 23 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 11 24 (.bin .sub 17 20) rfl rfl) (Graph.row wf s u 12 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 13 26 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 14 27 (.bin .sub 18 21) rfl rfl) (Graph.row wf s u 15 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 16 29 (.bin .sub 2 5) rfl rfl) (Graph.row wf s u 17 30 (.bin .sub 19 22) rfl rfl) (Graph.row wf s u 18 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 19 32 (.bin .mul 25 25) rfl rfl) (Graph.row wf s u 20 33 (.bin .mul 28 28) rfl rfl) (Graph.row wf s u 21 34 (.bin .add 32 33) rfl rfl) (Graph.row wf s u 22 35 (.bin .mul 31 31) rfl rfl) (Graph.row wf s u 23 36 (.bin .add 34 35) rfl rfl) (Graph.row wf s u 24 37 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 25 38 (.bin .sub 36 37) rfl rfl) (Graph.row wf s u 26 39 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 27 40 (.bin .max 38 39) rfl rfl) (Graph.row wf s u 28 41 (.bin .add 37 40) rfl rfl) (Graph.row wf s u 29 42 (.una .sqrt 41) rfl rfl) (Graph.row wf s u 30 43 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 31 44 (.una .rcp 42) rfl rfl) (Graph.row wf s u 32 45 (.bin .sub 44 43) rfl rfl) (Graph.row wf s u 33 46 (.bin .max 45 39) rfl rfl) (Graph.row wf s u 34 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 35 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 36 49 (.bin .mul 25 48) rfl rfl) (Graph.row wf s u 37 50 (.bin .add 17 49) rfl rfl) (Graph.row wf s u 38 51 (.bin .add 0 50) rfl rfl) (Graph.row wf s u 39 52 (.bin .mul 28 48) rfl rfl) (Graph.row wf s u 40 53 (.bin .add 18 52) rfl rfl) (Graph.row wf s u 41 54 (.bin .add 1 53) rfl rfl) (Graph.row wf s u 42 55 (.bin .mul 31 48) rfl rfl) (Graph.row wf s u 43 56 (.bin .add 19 55) rfl rfl) (Graph.row wf s u 44 57 (.bin .add 2 56) rfl rfl) (Graph.row wf s u 45 58 (.bin .sub 20 49) rfl rfl) (Graph.row wf s u 46 59 (.bin .add 3 58) rfl rfl) (Graph.row wf s u 47 60 (.bin .sub 21 52) rfl rfl) (Graph.row wf s u 48 61 (.bin .add 4 60) rfl rfl) (Graph.row wf s u 49 62 (.bin .sub 22 55) rfl rfl) (Graph.row wf s u 50 63 (.bin .add 5 62) rfl rfl) (Graph.row wf s u 58 71 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 59 72 (.lit 0xbfb0000000000000 (-1) 16) rfl rfl) (Graph.row wf s u 60 73 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 61 74 (.lit 0x3fea000000000000 (13) 16) rfl rfl) (Graph.row wf s u 62 75 (.lit 0x3ff1000000000000 (17) 16) rfl rfl) (h.get 0 ⟨.ge, 0, 71⟩ rfl) (h.get 1 ⟨.le, 0, 37⟩ rfl) (h.get 2 ⟨.ge, 1, 72⟩ rfl) (h.get 3 ⟨.le, 1, 73⟩ rfl) (h.get 4 ⟨.ge, 2, 72⟩ rfl) (h.get 5 ⟨.le, 2, 73⟩ rfl) (h.get 6 ⟨.ge, 3, 74⟩ rfl) (h.get 7 ⟨.le, 3, 75⟩ rfl) (h.get 8 ⟨.ge, 4, 72⟩ rfl) (h.get 9 ⟨.le, 4, 73⟩ rfl) (h.get 10 ⟨.ge, 5, 72⟩ rfl) (h.get 11 ⟨.le, 5, 73⟩ rfl) (h.get 12 ⟨.ge, 6, 71⟩ rfl) (h.get 13 ⟨.le, 6, 37⟩ rfl) (h.get 14 ⟨.ge, 7, 71⟩ rfl) (h.get 15 ⟨.le, 7, 37⟩ rfl) (h.get 16 ⟨.ge, 8, 71⟩ rfl) (h.get 17 ⟨.le, 8, 37⟩ rfl) (h.get 18 ⟨.ge, 9, 71⟩ rfl) (h.get 19 ⟨.le, 9, 37⟩ rfl) (h.get 20 ⟨.ge, 10, 71⟩ rfl) (h.get 21 ⟨.le, 10, 37⟩ rfl) (h.get 22 ⟨.ge, 11, 71⟩ rfl) (h.get 23 ⟨.le, 11, 37⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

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
    Fact12 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h⟩

def gPlan : Near.Plan := (.cut [.fwd 13 64] (0) (158456325028528675187087900672) (.cut [.fwd 23 1, .fwd 25 1, .fwd 32 1, .fwd 34 1, .fwd 36 1, .fwd 38 1, .fwd 40 3, .fwd 44 3, .fwd 48 16, .fwd 65 6] (0) (9903520314283042199192993792) (.leaf [.fwd 23 1, .fwd 25 1, .fwd 32 1, .fwd 34 1, .fwd 36 1, .fwd 38 1, .fwd 40 3, .fwd 44 3, .fwd 48 16, .fwd 65 6]) (.leaf [.fwd 23 1, .fwd 25 1, .fwd 32 1, .fwd 34 1, .fwd 36 1, .fwd 38 1, .fwd 40 3, .fwd 44 3, .fwd 48 16, .fwd 65 6])) (.cut [.fwd 23 1, .fwd 25 1, .fwd 32 1, .fwd 34 1, .fwd 36 1, .fwd 38 1, .fwd 40 3, .fwd 44 3, .fwd 48 16, .fwd 65 6] (14) (1267650600228229401496703205376) (.leaf [.back 14, .fwd 15 2, .fwd 19 1, .fwd 22 1, .fwd 30 2, .fwd 35 2, .fwd 38 1, .fwd 40 3, .fwd 44 3, .fwd 48 16, .fwd 65 6]) (.leaf [.back 14, .fwd 15 2, .fwd 19 1, .fwd 22 1, .fwd 30 2, .fwd 35 2, .fwd 38 1, .fwd 40 3, .fwd 44 3, .fwd 48 16, .fwd 65 6])))
def gStep : StepCert := ⟨100, gPlan, [(0, 808961, 68), (1, 631297, 70), (2, 653057, 69), (3, 847873, 68), (4, 631297, 70), (5, 653057, 69), (6, 813057, 65), (7, 623105, 67), (8, 648961, 66), (9, 813057, 65), (10, 623105, 67), (11, 648961, 66)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(808961, 68), (631297, 70), (653057, 69), (847873, 68), (631297, 70), (653057, 69), (813057, 65), (623105, 67), (648961, 66), (813057, 65), (623105, 67), (648961, 66)], [], 1, [(808961, 68), (631297, 70), (653057, 69), (847873, 68), (631297, 70), (653057, 69), (813057, 65), (623105, 67), (648961, 66), (813057, 65), (623105, 67), (648961, 66)], []⟩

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
def stepSource : Source := ⟨12, 1, 0, [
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
    .lit 0x3fc0000000000000 (1) 8,
    .bin .mul 12 13,
    .bin .sub 8 14,
    .bin .sub 11 14,
    .bin .mul 6 13,
    .bin .mul 7 13,
    .bin .mul 13 15,
    .bin .mul 9 13,
    .bin .mul 10 13,
    .bin .mul 13 16,
    .bin .sub 0 3,
    .bin .sub 17 20,
    .bin .add 23 24,
    .bin .sub 1 4,
    .bin .sub 18 21,
    .bin .add 26 27,
    .bin .sub 2 5,
    .bin .sub 19 22,
    .bin .add 29 30,
    .bin .mul 25 25,
    .bin .mul 28 28,
    .bin .add 32 33,
    .bin .mul 31 31,
    .bin .add 34 35,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .sub 36 37,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 38 39,
    .bin .add 37 40,
    .una .sqrt 41,
    .lit 0x3ff0000000000000 (1) 1,
    .una .rcp 42,
    .bin .sub 44 43,
    .bin .max 45 39,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 46 47,
    .bin .mul 25 48,
    .bin .mul 28 48,
    .bin .mul 31 48,
    .bin .add 17 49,
    .bin .add 18 50,
    .bin .add 19 51,
    .bin .sub 20 49,
    .bin .sub 21 50,
    .bin .sub 22 51,
    .bin .add 0 52,
    .bin .add 1 53,
    .bin .add 2 54,
    .bin .add 3 55,
    .bin .add 4 56,
    .bin .add 5 57,
    .lit 0x4020000000000000 (8) 1,
    .bin .mul 52 64,
    .bin .mul 53 64,
    .bin .mul 54 64,
    .bin .mul 55 64,
    .bin .mul 56 64,
    .bin .mul 57 64,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0xbfb0000000000000 (-1) 16,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fea000000000000 (13) 16,
    .lit 0x3ff1000000000000 (17) 16,
    .lit 0x4030000000000000 (16) 1],
  [58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70], [⟨.ge, 0, 71⟩, ⟨.le, 0, 37⟩, ⟨.ge, 1, 72⟩, ⟨.le, 1, 73⟩, ⟨.ge, 2, 72⟩, ⟨.le, 2, 73⟩, ⟨.ge, 3, 74⟩, ⟨.le, 3, 75⟩, ⟨.ge, 4, 72⟩, ⟨.le, 4, 73⟩, ⟨.ge, 5, 72⟩, ⟨.le, 5, 73⟩, ⟨.ge, 6, 71⟩, ⟨.le, 6, 37⟩, ⟨.ge, 7, 71⟩, ⟨.le, 7, 37⟩, ⟨.ge, 8, 71⟩, ⟨.le, 8, 37⟩, ⟨.ge, 9, 71⟩, ⟨.le, 9, 37⟩, ⟨.ge, 10, 71⟩, ⟨.le, 10, 37⟩, ⟨.ge, 11, 71⟩, ⟨.le, 11, 37⟩, ⟨.ge, 12, 39⟩, ⟨.le, 12, 76⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 52, 55, 50, 53, 56, 58, 60, 62, 51, 54, 57, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
