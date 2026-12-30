import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨20, 10, [
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 20 31,
    .bin .add 10 32,
    .bin .mul 30 33,
    .bin .add 0 34,
    .bin .mul 21 31,
    .bin .add 11 36,
    .bin .mul 30 37,
    .bin .add 1 38,
    .bin .mul 22 31,
    .bin .add 12 40,
    .bin .mul 30 41,
    .bin .add 2 42,
    .bin .mul 23 31,
    .bin .add 13 44,
    .bin .mul 30 45,
    .bin .add 3 46,
    .bin .mul 24 31,
    .bin .add 14 48,
    .bin .mul 30 49,
    .bin .add 4 50,
    .bin .mul 25 31,
    .bin .add 15 52,
    .bin .mul 30 53,
    .bin .add 5 54,
    .bin .mul 26 31,
    .bin .add 16 56,
    .bin .mul 30 57,
    .bin .add 6 58,
    .bin .mul 27 31,
    .bin .add 17 60,
    .bin .mul 30 61,
    .bin .add 7 62,
    .bin .mul 28 31,
    .bin .add 18 64,
    .bin .mul 30 65,
    .bin .add 8 66,
    .bin .mul 29 31,
    .bin .add 19 68,
    .bin .mul 30 69,
    .bin .add 9 70,
    .bin .add 10 20,
    .bin .add 11 21,
    .bin .add 12 22,
    .bin .add 13 23,
    .bin .add 14 24,
    .bin .add 15 25,
    .bin .add 16 26,
    .bin .add 17 27,
    .bin .add 18 28,
    .bin .add 19 29,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4090000000000000 (1024) 1],
  [35, 39, 43, 47, 51, 55, 59, 63, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81], [⟨.ge, 0, 82⟩, ⟨.le, 0, 83⟩, ⟨.ge, 1, 82⟩, ⟨.le, 1, 83⟩, ⟨.ge, 2, 82⟩, ⟨.le, 2, 83⟩, ⟨.ge, 3, 82⟩, ⟨.le, 3, 83⟩, ⟨.ge, 4, 82⟩, ⟨.le, 4, 83⟩, ⟨.ge, 5, 82⟩, ⟨.le, 5, 83⟩, ⟨.ge, 6, 82⟩, ⟨.le, 6, 83⟩, ⟨.ge, 7, 82⟩, ⟨.le, 7, 83⟩, ⟨.ge, 8, 82⟩, ⟨.le, 8, 83⟩, ⟨.ge, 9, 82⟩, ⟨.le, 9, 83⟩, ⟨.ge, 10, 82⟩, ⟨.le, 10, 83⟩, ⟨.ge, 11, 82⟩, ⟨.le, 11, 83⟩, ⟨.ge, 12, 82⟩, ⟨.le, 12, 83⟩, ⟨.ge, 13, 82⟩, ⟨.le, 13, 83⟩, ⟨.ge, 14, 82⟩, ⟨.le, 14, 83⟩, ⟨.ge, 15, 82⟩, ⟨.le, 15, 83⟩, ⟨.ge, 16, 82⟩, ⟨.le, 16, 83⟩, ⟨.ge, 17, 82⟩, ⟨.le, 17, 83⟩, ⟨.ge, 18, 82⟩, ⟨.le, 18, 83⟩, ⟨.ge, 19, 82⟩, ⟨.le, 19, 83⟩, ⟨.ge, 20, 82⟩, ⟨.le, 20, 83⟩, ⟨.ge, 21, 82⟩, ⟨.le, 21, 83⟩, ⟨.ge, 22, 82⟩, ⟨.le, 22, 83⟩, ⟨.ge, 23, 82⟩, ⟨.le, 23, 83⟩, ⟨.ge, 24, 82⟩, ⟨.le, 24, 83⟩, ⟨.ge, 25, 82⟩, ⟨.le, 25, 83⟩, ⟨.ge, 26, 82⟩, ⟨.le, 26, 83⟩, ⟨.ge, 27, 82⟩, ⟨.le, 27, 83⟩, ⟨.ge, 28, 82⟩, ⟨.le, 28, 83⟩, ⟨.ge, 29, 82⟩, ⟨.le, 29, 83⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 267, 461, 74, [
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
    .madw 7 1 160 5,
    .ldF 450 7 0,
    .ldF 449 7 8,
    .ldF 448 7 16,
    .ldF 447 7 24,
    .ldF 446 7 32,
    .ldF 445 7 40,
    .ldF 444 7 48,
    .ldF 443 7 56,
    .ldF 442 7 64,
    .ldF 441 7 72,
    .ldF 451 7 80,
    .ldF 452 7 88,
    .ldF 453 7 96,
    .ldF 454 7 104,
    .ldF 455 7 112,
    .ldF 456 7 120,
    .ldF 457 7 128,
    .ldF 458 7 136,
    .ldF 459 7 144,
    .ldF 460 7 152,
    .cvta 29 2,
    .madw 31 1 80 29,
    .ldF 121 31 0,
    .ldF 122 31 8,
    .ldF 123 31 16,
    .ldF 124 31 24,
    .ldF 125 31 32,
    .ldF 126 31 40,
    .ldF 127 31 48,
    .ldF 128 31 56,
    .ldF 129 31 64,
    .ldF 130 31 72,
    .immF 160 4602678819172646912,
    .bin .mul 131 121 160,
    .bin .mul 134 122 160,
    .bin .mul 137 123 160,
    .bin .mul 140 124 160,
    .bin .mul 143 125 160,
    .bin .mul 146 126 160,
    .bin .mul 149 127 160,
    .bin .mul 152 128 160,
    .bin .mul 155 129 160,
    .bin .mul 158 130 160,
    .immF 198 13875590451928498176,
    .bit .ge 15 121 198,
    .imm32 266 1,
    .and32 16 266 15,
    .immF 200 4652218415073722368,
    .bit .le 19 121 200,
    .and32 20 16 19,
    .bit .ge 23 122 198,
    .and32 24 20 23,
    .bit .le 27 122 200,
    .and32 28 24 27,
    .bit .ge 31 123 198,
    .and32 32 28 31,
    .bit .le 35 123 200,
    .and32 36 32 35,
    .bit .ge 39 124 198,
    .and32 40 36 39,
    .bit .le 43 124 200,
    .and32 44 40 43,
    .bit .ge 47 125 198,
    .and32 48 44 47,
    .bit .le 51 125 200,
    .and32 52 48 51,
    .bit .ge 55 126 198,
    .and32 56 52 55,
    .bit .le 59 126 200,
    .and32 60 56 59,
    .bit .ge 63 127 198,
    .and32 64 60 63,
    .bit .le 67 127 200,
    .and32 68 64 67,
    .bit .ge 71 128 198,
    .and32 72 68 71,
    .bit .le 75 128 200,
    .and32 76 72 75,
    .bit .ge 79 129 198,
    .and32 80 76 79,
    .bit .le 83 129 200,
    .and32 84 80 83,
    .bit .ge 87 130 198,
    .and32 88 84 87,
    .bit .le 91 130 200,
    .and32 92 88 91,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 266 1,
    .imm32 264 0,
    .movF 421 460,
    .movF 422 459,
    .movF 423 458,
    .movF 424 457,
    .movF 425 456,
    .movF 426 455,
    .movF 427 454,
    .movF 428 453,
    .movF 429 452,
    .movF 430 451,
    .movF 431 450,
    .movF 432 449,
    .movF 433 448,
    .movF 434 447,
    .movF 435 446,
    .movF 436 445,
    .movF 437 444,
    .movF 438 443,
    .movF 439 442,
    .movF 440 441], .next⟩,
  ⟨some 3, true, [
    .and32 98 266 92,
    .bin .add 201 430 131,
    .immF 286 4562146422526312448,
    .bin .mul 204 286 201,
    .bin .add 450 431 204,
    .bin .add 210 429 134,
    .bin .mul 213 286 210,
    .bin .add 449 432 213,
    .bin .add 219 428 137,
    .bin .mul 222 286 219,
    .bin .add 448 433 222,
    .bin .add 228 427 140,
    .bin .mul 231 286 228,
    .bin .add 447 434 231,
    .bin .add 237 426 143,
    .bin .mul 240 286 237,
    .bin .add 446 435 240,
    .bin .add 246 425 146,
    .bin .mul 249 286 246,
    .bin .add 445 436 249,
    .bin .add 255 424 149,
    .bin .mul 258 286 255,
    .bin .add 444 437 258,
    .bin .add 264 423 152,
    .bin .mul 267 286 264,
    .bin .add 443 438 267,
    .bin .add 273 422 155,
    .bin .mul 276 286 273,
    .bin .add 442 439 276,
    .bin .add 282 421 158,
    .bin .mul 285 286 282,
    .bin .add 441 440 285,
    .bin .add 451 430 121,
    .bin .add 452 429 122,
    .bin .add 453 428 123,
    .bin .add 454 427 124,
    .bin .add 455 426 125,
    .bin .add 456 425 126,
    .bin .add 457 424 127,
    .bin .add 458 423 128,
    .bin .add 459 422 129,
    .bin .add 460 421 130,
    .immF 398 13875590451928498176,
    .bit .ge 101 431 398,
    .and32 102 98 101,
    .immF 400 4652218415073722368,
    .bit .le 105 431 400,
    .and32 106 102 105,
    .bit .ge 109 432 398,
    .and32 110 106 109,
    .bit .le 113 432 400,
    .and32 114 110 113,
    .bit .ge 117 433 398,
    .and32 118 114 117,
    .bit .le 121 433 400,
    .and32 122 118 121,
    .bit .ge 125 434 398,
    .and32 126 122 125,
    .bit .le 129 434 400,
    .and32 130 126 129,
    .bit .ge 133 435 398,
    .and32 134 130 133,
    .bit .le 137 435 400,
    .and32 138 134 137,
    .bit .ge 141 436 398,
    .and32 142 138 141,
    .bit .le 145 436 400,
    .and32 146 142 145,
    .bit .ge 149 437 398,
    .and32 150 146 149,
    .bit .le 153 437 400,
    .and32 154 150 153,
    .bit .ge 157 438 398,
    .and32 158 154 157,
    .bit .le 161 438 400,
    .and32 162 158 161,
    .bit .ge 165 439 398,
    .and32 166 162 165,
    .bit .le 169 439 400,
    .and32 170 166 169,
    .bit .ge 173 440 398,
    .and32 174 170 173,
    .bit .le 177 440 400,
    .and32 178 174 177,
    .bit .ge 181 430 398,
    .and32 182 178 181,
    .bit .le 185 430 400,
    .and32 186 182 185,
    .bit .ge 189 429 398,
    .and32 190 186 189,
    .bit .le 193 429 400,
    .and32 194 190 193,
    .bit .ge 197 428 398,
    .and32 198 194 197,
    .bit .le 201 428 400,
    .and32 202 198 201,
    .bit .ge 205 427 398,
    .and32 206 202 205,
    .bit .le 209 427 400,
    .and32 210 206 209,
    .bit .ge 213 426 398,
    .and32 214 210 213,
    .bit .le 217 426 400,
    .and32 218 214 217,
    .bit .ge 221 425 398,
    .and32 222 218 221,
    .bit .le 225 425 400,
    .and32 226 222 225,
    .bit .ge 229 424 398,
    .and32 230 226 229,
    .bit .le 233 424 400,
    .and32 234 230 233,
    .bit .ge 237 423 398,
    .and32 238 234 237,
    .bit .le 241 423 400,
    .and32 242 238 241,
    .bit .ge 245 422 398,
    .and32 246 242 245,
    .bit .le 249 422 400,
    .and32 250 246 249,
    .bit .ge 253 421 398,
    .and32 254 250 253,
    .bit .le 257 421 400,
    .and32 266 254 257,
    .add32 264 264 1,
    .setpR .lt 3 264 8,
    .movF 421 460,
    .movF 422 459,
    .movF 423 458,
    .movF 424 457,
    .movF 425 456,
    .movF 426 455,
    .movF 427 454,
    .movF 428 453,
    .movF 429 452,
    .movF 430 451,
    .movF 431 450,
    .movF 432 449,
    .movF 433 448,
    .movF 434 447,
    .movF 435 446,
    .movF 436 445,
    .movF 437 444,
    .movF 438 443,
    .movF 439 442,
    .movF 440 441], .bra 3 3⟩,
  ⟨some 4, false, [
    .param64 73 5,
    .param64 72 4,
    .cvta 43 72,
    .madw 45 1 160 43,
    .cvta 47 73,
    .madw 49 1 4 47,
    .stF 45 0 450,
    .stF 45 8 449,
    .stF 45 16 448,
    .stF 45 24 447,
    .stF 45 32 446,
    .stF 45 40 445,
    .stF 45 48 444,
    .stF 45 56 443,
    .stF 45 64 442,
    .stF 45 72 441,
    .stF 45 80 451,
    .stF 45 88 452,
    .stF 45 96 453,
    .stF 45 104 454,
    .stF 45 112 455,
    .stF 45 120 456,
    .stF 45 128 457,
    .stF 45 136 458,
    .stF 45 144 459,
    .stF 45 152 460,
    .st32 49 0 266], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 82, 83],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0, 0, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 0, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 0, 40, 0, 0, 0, 41, 0, 42, 0, 43, 0, 44, 0, 45, 0, 46, 0, 47, 0, 48, 0, 49, 0, 50, 0, 51, 0, 52, 0, 53, 0, 54, 0, 55, 0, 56, 0, 57, 0, 58, 0, 59, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 33, 0, 34, 35, 37, 38, 39, 41, 42, 43, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 58, 59, 61, 62, 63, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(430, (.val 10)), (131, (.val 32)), (431, (.val 0)), (429, (.val 11)), (134, (.val 36)), (432, (.val 1)), (428, (.val 12)), (137, (.val 40)), (433, (.val 2)), (427, (.val 13)), (140, (.val 44)), (434, (.val 3)), (426, (.val 14)), (143, (.val 48)), (435, (.val 4)), (425, (.val 15)), (146, (.val 52)), (436, (.val 5)), (424, (.val 16)), (149, (.val 56)), (437, (.val 6)), (423, (.val 17)), (152, (.val 60)), (438, (.val 7)), (422, (.val 18)), (155, (.val 64)), (439, (.val 8)), (421, (.val 19)), (158, (.val 68)), (440, (.val 9)), (121, (.val 20)), (122, (.val 21)), (123, (.val 22)), (124, (.val 23)), (125, (.val 24)), (126, (.val 25)), (127, (.val 26)), (128, (.val 27)), (129, (.val 28)), (130, (.val 29))], [(266, (.flg true 0)), (92, (.flg false 1152920405095219200)), (264, (.ctr 0)), (8, .TT), (1, .env)], []⟩,
  ⟨[(450, (.val 0)), (449, (.val 1)), (448, (.val 2)), (447, (.val 3)), (446, (.val 4)), (445, (.val 5)), (444, (.val 6)), (443, (.val 7)), (442, (.val 8)), (441, (.val 9)), (451, (.val 10)), (452, (.val 11)), (453, (.val 12)), (454, (.val 13)), (455, (.val 14)), (456, (.val 15)), (457, (.val 16)), (458, (.val 17)), (459, (.val 18)), (460, (.val 19))], [(1, .env), (266, (.flg true 0))], []⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s10 u0 x72 y0 : ℝ)
    (ex72 : x72 = (s10 + u0))
    (ey0 : y0 = (s10 + u0))
    : x72 = y0 := by
  have h4 : x72 = y0 := by linear_combination ex72 - ey0
  exact h4

/-- velocity increment 0 -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 10) = ((s 10) + (u 0))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 10 rfl), ← (Graph.input wf s u 0 20 rfl rfl)]
  exact core0 (g.valR s u 10) (g.valR s u 20) (g.valR s u 72) _ (Graph.row wf s u 42 72 (.bin .add 10 20) rfl rfl) rfl

theorem core1 (s0 s10 u0 x30 x31 x32 x33 x34 x35 x72 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex32 : x32 = (u0 * x31))
    (ex33 : x33 = (s10 + x32))
    (ex34 : x34 = (x30 * x33))
    (ex35 : x35 = (s0 + x34))
    (ex72 : x72 = (s10 + u0))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2048:ℕ):ℝ))
    (ey1 : y1 = (s10 + x72))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s0 + y2))
    : x35 = y3 := by
  have h6 : x32 = 1/2*u0 := by linear_combination ex32 + (u0)*ex31
  have h7 : x33 = s10 + 1/2*u0 := by linear_combination ex33 + h6
  have h8 : x34 = 1/1024*s10 + 1/2048*u0 := by linear_combination ex34 + (x33)*ex30 + (1/1024)*h7
  have h9 : x35 = s0 + 1/1024*s10 + 1/2048*u0 := by linear_combination ex35 + h8
  have h10 : y1 = 2*s10 + u0 := by linear_combination ey1 + ex72
  have h11 : y2 = 1/1024*s10 + 1/2048*u0 := by linear_combination ey2 + (y1)*ey0 + (1/2048)*h10
  have h12 : y3 = s0 + 1/1024*s10 + 1/2048*u0 := by linear_combination ey3 + h11
  have h13 : x35 = y3 := by linear_combination h9 - h12
  exact h13

/-- midpoint position 0 -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 0) = ((s 0) + ((1/2048:ℝ) * ((s 10) + (n 10))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 10 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 10) (g.valR s u 20) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 72) (1/2048:ℝ) _ _ _ (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 32 (.bin .mul 20 31) rfl rfl) (Graph.row wf s u 3 33 (.bin .add 10 32) rfl rfl) (Graph.row wf s u 4 34 (.bin .mul 30 33) rfl rfl) (Graph.row wf s u 5 35 (.bin .add 0 34) rfl rfl) (Graph.row wf s u 42 72 (.bin .add 10 20) rfl rfl) (by norm_num) rfl rfl rfl

theorem core2 (s0 s10 u0 x30 x31 x32 x33 x34 x35 x82 x83 y0 y1 y2 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex32 : x32 = (u0 * x31))
    (ex33 : x33 = (s10 + x32))
    (ex34 : x34 = (x30 * x33))
    (ex35 : x35 = (s0 + x34))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g20 : x82 ≤ s10 + ((0:ℕ):ℝ)/2^0)
    (g21 : s10 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (g40 : x82 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g41 : u0 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x35 - s0))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + s10 := by linear_combination g20 - ex82
    have h4 : (0:ℝ) ≤ 1024 + u0 := by linear_combination g40 - ex82
    have h6 : x32 = 1/2*u0 := by linear_combination ex32 + (u0)*ex31
    have h7 : x33 = s10 + 1/2*u0 := by linear_combination ex33 + h6
    have h8 : x34 = 1/1024*s10 + 1/2048*u0 := by linear_combination ex34 + (x33)*ex30 + (1/1024)*h7
    have h9 : x35 = s0 + 1/1024*s10 + 1/2048*u0 := by linear_combination ex35 + h8
    have h10 : y0 = 1/1024*s10 + 1/2048*u0 := by linear_combination ey0 + h9
    have h12 : y1 = -1/1024*s10 - 1/2048*u0 := by linear_combination (abs_no ey1 c0.le) - h10
    have h13 : (0:ℝ) ≤ 3/2 + 1/1024*s10 + 1/2048*u0 := by linear_combination 1/1024*h2 + 1/2048*h4
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14
  · have h3 : (0:ℝ) ≤ 1024 - s10 := by linear_combination g21 + ex83
    have h5 : (0:ℝ) ≤ 1024 - u0 := by linear_combination g41 + ex83
    have h6 : x32 = 1/2*u0 := by linear_combination ex32 + (u0)*ex31
    have h7 : x33 = s10 + 1/2*u0 := by linear_combination ex33 + h6
    have h8 : x34 = 1/1024*s10 + 1/2048*u0 := by linear_combination ex34 + (x33)*ex30 + (1/1024)*h7
    have h9 : x35 = s0 + 1/1024*s10 + 1/2048*u0 := by linear_combination ex35 + h8
    have h10 : y0 = 1/1024*s10 + 1/2048*u0 := by linear_combination ey0 + h9
    have h12 : y1 = 1/1024*s10 + 1/2048*u0 := by linear_combination (abs_yes ey1 c0) + h10
    have h13 : (0:ℝ) ≤ 3/2 - 1/1024*s10 - 1/2048*u0 := by linear_combination 1/1024*h3 + 1/2048*h5
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14

/-- position displacement bound 0 -/
def Fact2 (s u n : Nat → ℝ) : Prop := |((n 0) - (s 0))| ≤ (3/2:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 10) (g.valR s u 20) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 82) (g.valR s u 83) _ _ (3/2:ℝ) (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 2 32 (.bin .mul 20 31) rfl rfl) (Graph.row wf s u 3 33 (.bin .add 10 32) rfl rfl) (Graph.row wf s u 4 34 (.bin .mul 30 33) rfl rfl) (Graph.row wf s u 5 35 (.bin .add 0 34) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 20 ⟨.ge, 10, 82⟩ rfl) (h.get 21 ⟨.le, 10, 83⟩ rfl) (h.get 40 ⟨.ge, 20, 82⟩ rfl) (h.get 41 ⟨.le, 20, 83⟩ rfl) rfl rfl (by norm_num)

theorem core3 (s10 u0 x72 x82 x83 y0 y1 y2 : ℝ)
    (ex72 : x72 = (s10 + u0))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g40 : x82 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g41 : u0 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x72 - s10))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + u0 := by linear_combination g40 - ex82
    have h4 : y0 = u0 := by linear_combination ey0 + ex72
    have h6 : y1 = -u0 := by linear_combination (abs_no ey1 c0.le) - h4
    have h7 : y1 ≤ y2 := by linear_combination h2 + h6 - ey2
    exact h7
  · have h3 : (0:ℝ) ≤ 1024 - u0 := by linear_combination g41 + ex83
    have h4 : y0 = u0 := by linear_combination ey0 + ex72
    have h6 : y1 = u0 := by linear_combination (abs_yes ey1 c0) + h4
    have h7 : y1 ≤ y2 := by linear_combination h3 + h6 - ey2
    exact h7

/-- velocity increment bound 0 -/
def Fact3 (s u n : Nat → ℝ) : Prop := |((n 10) - (s 10))| ≤ (1024:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 10 rfl)]
  exact core3 (g.valR s u 10) (g.valR s u 20) (g.valR s u 72) (g.valR s u 82) (g.valR s u 83) _ _ (1024:ℝ) (Graph.row wf s u 42 72 (.bin .add 10 20) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 40 ⟨.ge, 20, 82⟩ rfl) (h.get 41 ⟨.le, 20, 83⟩ rfl) rfl rfl (by norm_num)

theorem core4 (s11 u1 x73 y0 : ℝ)
    (ex73 : x73 = (s11 + u1))
    (ey0 : y0 = (s11 + u1))
    : x73 = y0 := by
  have h4 : x73 = y0 := by linear_combination ex73 - ey0
  exact h4

/-- velocity increment 1 -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 11) = ((s 11) + (u 1))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 11 rfl), ← (Graph.input wf s u 1 21 rfl rfl)]
  exact core4 (g.valR s u 11) (g.valR s u 21) (g.valR s u 73) _ (Graph.row wf s u 43 73 (.bin .add 11 21) rfl rfl) rfl

theorem core5 (s1 s11 u1 x30 x31 x36 x37 x38 x39 x73 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex36 : x36 = (u1 * x31))
    (ex37 : x37 = (s11 + x36))
    (ex38 : x38 = (x30 * x37))
    (ex39 : x39 = (s1 + x38))
    (ex73 : x73 = (s11 + u1))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2048:ℕ):ℝ))
    (ey1 : y1 = (s11 + x73))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s1 + y2))
    : x39 = y3 := by
  have h6 : x36 = 1/2*u1 := by linear_combination ex36 + (u1)*ex31
  have h7 : x37 = s11 + 1/2*u1 := by linear_combination ex37 + h6
  have h8 : x38 = 1/1024*s11 + 1/2048*u1 := by linear_combination ex38 + (x37)*ex30 + (1/1024)*h7
  have h9 : x39 = s1 + 1/1024*s11 + 1/2048*u1 := by linear_combination ex39 + h8
  have h10 : y1 = 2*s11 + u1 := by linear_combination ey1 + ex73
  have h11 : y2 = 1/1024*s11 + 1/2048*u1 := by linear_combination ey2 + (y1)*ey0 + (1/2048)*h10
  have h12 : y3 = s1 + 1/1024*s11 + 1/2048*u1 := by linear_combination ey3 + h11
  have h13 : x39 = y3 := by linear_combination h9 - h12
  exact h13

/-- midpoint position 1 -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 1) = ((s 1) + ((1/2048:ℝ) * ((s 11) + (n 11))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 11 rfl)]
  exact core5 (g.valR s u 1) (g.valR s u 11) (g.valR s u 21) (g.valR s u 30) (g.valR s u 31) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 73) (1/2048:ℝ) _ _ _ (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 36 (.bin .mul 21 31) rfl rfl) (Graph.row wf s u 7 37 (.bin .add 11 36) rfl rfl) (Graph.row wf s u 8 38 (.bin .mul 30 37) rfl rfl) (Graph.row wf s u 9 39 (.bin .add 1 38) rfl rfl) (Graph.row wf s u 43 73 (.bin .add 11 21) rfl rfl) (by norm_num) rfl rfl rfl

theorem core6 (s1 s11 u1 x30 x31 x36 x37 x38 x39 x82 x83 y0 y1 y2 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex36 : x36 = (u1 * x31))
    (ex37 : x37 = (s11 + x36))
    (ex38 : x38 = (x30 * x37))
    (ex39 : x39 = (s1 + x38))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g22 : x82 ≤ s11 + ((0:ℕ):ℝ)/2^0)
    (g23 : s11 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (g42 : x82 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g43 : u1 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x39 - s1))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + s11 := by linear_combination g22 - ex82
    have h4 : (0:ℝ) ≤ 1024 + u1 := by linear_combination g42 - ex82
    have h6 : x36 = 1/2*u1 := by linear_combination ex36 + (u1)*ex31
    have h7 : x37 = s11 + 1/2*u1 := by linear_combination ex37 + h6
    have h8 : x38 = 1/1024*s11 + 1/2048*u1 := by linear_combination ex38 + (x37)*ex30 + (1/1024)*h7
    have h9 : x39 = s1 + 1/1024*s11 + 1/2048*u1 := by linear_combination ex39 + h8
    have h10 : y0 = 1/1024*s11 + 1/2048*u1 := by linear_combination ey0 + h9
    have h12 : y1 = -1/1024*s11 - 1/2048*u1 := by linear_combination (abs_no ey1 c0.le) - h10
    have h13 : (0:ℝ) ≤ 3/2 + 1/1024*s11 + 1/2048*u1 := by linear_combination 1/1024*h2 + 1/2048*h4
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14
  · have h3 : (0:ℝ) ≤ 1024 - s11 := by linear_combination g23 + ex83
    have h5 : (0:ℝ) ≤ 1024 - u1 := by linear_combination g43 + ex83
    have h6 : x36 = 1/2*u1 := by linear_combination ex36 + (u1)*ex31
    have h7 : x37 = s11 + 1/2*u1 := by linear_combination ex37 + h6
    have h8 : x38 = 1/1024*s11 + 1/2048*u1 := by linear_combination ex38 + (x37)*ex30 + (1/1024)*h7
    have h9 : x39 = s1 + 1/1024*s11 + 1/2048*u1 := by linear_combination ex39 + h8
    have h10 : y0 = 1/1024*s11 + 1/2048*u1 := by linear_combination ey0 + h9
    have h12 : y1 = 1/1024*s11 + 1/2048*u1 := by linear_combination (abs_yes ey1 c0) + h10
    have h13 : (0:ℝ) ≤ 3/2 - 1/1024*s11 - 1/2048*u1 := by linear_combination 1/1024*h3 + 1/2048*h5
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14

/-- position displacement bound 1 -/
def Fact6 (s u n : Nat → ℝ) : Prop := |((n 1) - (s 1))| ≤ (3/2:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 1 rfl)]
  exact core6 (g.valR s u 1) (g.valR s u 11) (g.valR s u 21) (g.valR s u 30) (g.valR s u 31) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 82) (g.valR s u 83) _ _ (3/2:ℝ) (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 36 (.bin .mul 21 31) rfl rfl) (Graph.row wf s u 7 37 (.bin .add 11 36) rfl rfl) (Graph.row wf s u 8 38 (.bin .mul 30 37) rfl rfl) (Graph.row wf s u 9 39 (.bin .add 1 38) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 22 ⟨.ge, 11, 82⟩ rfl) (h.get 23 ⟨.le, 11, 83⟩ rfl) (h.get 42 ⟨.ge, 21, 82⟩ rfl) (h.get 43 ⟨.le, 21, 83⟩ rfl) rfl rfl (by norm_num)

theorem core7 (s11 u1 x73 x82 x83 y0 y1 y2 : ℝ)
    (ex73 : x73 = (s11 + u1))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g42 : x82 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g43 : u1 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x73 - s11))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + u1 := by linear_combination g42 - ex82
    have h4 : y0 = u1 := by linear_combination ey0 + ex73
    have h6 : y1 = -u1 := by linear_combination (abs_no ey1 c0.le) - h4
    have h7 : y1 ≤ y2 := by linear_combination h2 + h6 - ey2
    exact h7
  · have h3 : (0:ℝ) ≤ 1024 - u1 := by linear_combination g43 + ex83
    have h4 : y0 = u1 := by linear_combination ey0 + ex73
    have h6 : y1 = u1 := by linear_combination (abs_yes ey1 c0) + h4
    have h7 : y1 ≤ y2 := by linear_combination h3 + h6 - ey2
    exact h7

/-- velocity increment bound 1 -/
def Fact7 (s u n : Nat → ℝ) : Prop := |((n 11) - (s 11))| ≤ (1024:ℝ)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 11 rfl)]
  exact core7 (g.valR s u 11) (g.valR s u 21) (g.valR s u 73) (g.valR s u 82) (g.valR s u 83) _ _ (1024:ℝ) (Graph.row wf s u 43 73 (.bin .add 11 21) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 42 ⟨.ge, 21, 82⟩ rfl) (h.get 43 ⟨.le, 21, 83⟩ rfl) rfl rfl (by norm_num)

theorem core8 (s12 u2 x74 y0 : ℝ)
    (ex74 : x74 = (s12 + u2))
    (ey0 : y0 = (s12 + u2))
    : x74 = y0 := by
  have h4 : x74 = y0 := by linear_combination ex74 - ey0
  exact h4

/-- velocity increment 2 -/
def Fact8 (s u n : Nat → ℝ) : Prop := (n 12) = ((s 12) + (u 2))

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 12 rfl), ← (Graph.input wf s u 2 22 rfl rfl)]
  exact core8 (g.valR s u 12) (g.valR s u 22) (g.valR s u 74) _ (Graph.row wf s u 44 74 (.bin .add 12 22) rfl rfl) rfl

theorem core9 (s2 s12 u2 x30 x31 x40 x41 x42 x43 x74 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex40 : x40 = (u2 * x31))
    (ex41 : x41 = (s12 + x40))
    (ex42 : x42 = (x30 * x41))
    (ex43 : x43 = (s2 + x42))
    (ex74 : x74 = (s12 + u2))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2048:ℕ):ℝ))
    (ey1 : y1 = (s12 + x74))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s2 + y2))
    : x43 = y3 := by
  have h6 : x40 = 1/2*u2 := by linear_combination ex40 + (u2)*ex31
  have h7 : x41 = s12 + 1/2*u2 := by linear_combination ex41 + h6
  have h8 : x42 = 1/1024*s12 + 1/2048*u2 := by linear_combination ex42 + (x41)*ex30 + (1/1024)*h7
  have h9 : x43 = 1/1024*s12 + s2 + 1/2048*u2 := by linear_combination ex43 + h8
  have h10 : y1 = 2*s12 + u2 := by linear_combination ey1 + ex74
  have h11 : y2 = 1/1024*s12 + 1/2048*u2 := by linear_combination ey2 + (y1)*ey0 + (1/2048)*h10
  have h12 : y3 = 1/1024*s12 + s2 + 1/2048*u2 := by linear_combination ey3 + h11
  have h13 : x43 = y3 := by linear_combination h9 - h12
  exact h13

/-- midpoint position 2 -/
def Fact9 (s u n : Nat → ℝ) : Prop := (n 2) = ((s 2) + ((1/2048:ℝ) * ((s 12) + (n 12))))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 12 rfl)]
  exact core9 (g.valR s u 2) (g.valR s u 12) (g.valR s u 22) (g.valR s u 30) (g.valR s u 31) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 74) (1/2048:ℝ) _ _ _ (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 40 (.bin .mul 22 31) rfl rfl) (Graph.row wf s u 11 41 (.bin .add 12 40) rfl rfl) (Graph.row wf s u 12 42 (.bin .mul 30 41) rfl rfl) (Graph.row wf s u 13 43 (.bin .add 2 42) rfl rfl) (Graph.row wf s u 44 74 (.bin .add 12 22) rfl rfl) (by norm_num) rfl rfl rfl

theorem core10 (s2 s12 u2 x30 x31 x40 x41 x42 x43 x82 x83 y0 y1 y2 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex40 : x40 = (u2 * x31))
    (ex41 : x41 = (s12 + x40))
    (ex42 : x42 = (x30 * x41))
    (ex43 : x43 = (s2 + x42))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g24 : x82 ≤ s12 + ((0:ℕ):ℝ)/2^0)
    (g25 : s12 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (g44 : x82 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g45 : u2 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x43 - s2))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + s12 := by linear_combination g24 - ex82
    have h4 : (0:ℝ) ≤ 1024 + u2 := by linear_combination g44 - ex82
    have h6 : x40 = 1/2*u2 := by linear_combination ex40 + (u2)*ex31
    have h7 : x41 = s12 + 1/2*u2 := by linear_combination ex41 + h6
    have h8 : x42 = 1/1024*s12 + 1/2048*u2 := by linear_combination ex42 + (x41)*ex30 + (1/1024)*h7
    have h9 : x43 = 1/1024*s12 + s2 + 1/2048*u2 := by linear_combination ex43 + h8
    have h10 : y0 = 1/1024*s12 + 1/2048*u2 := by linear_combination ey0 + h9
    have h12 : y1 = -1/1024*s12 - 1/2048*u2 := by linear_combination (abs_no ey1 c0.le) - h10
    have h13 : (0:ℝ) ≤ 3/2 + 1/1024*s12 + 1/2048*u2 := by linear_combination 1/1024*h2 + 1/2048*h4
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14
  · have h3 : (0:ℝ) ≤ 1024 - s12 := by linear_combination g25 + ex83
    have h5 : (0:ℝ) ≤ 1024 - u2 := by linear_combination g45 + ex83
    have h6 : x40 = 1/2*u2 := by linear_combination ex40 + (u2)*ex31
    have h7 : x41 = s12 + 1/2*u2 := by linear_combination ex41 + h6
    have h8 : x42 = 1/1024*s12 + 1/2048*u2 := by linear_combination ex42 + (x41)*ex30 + (1/1024)*h7
    have h9 : x43 = 1/1024*s12 + s2 + 1/2048*u2 := by linear_combination ex43 + h8
    have h10 : y0 = 1/1024*s12 + 1/2048*u2 := by linear_combination ey0 + h9
    have h12 : y1 = 1/1024*s12 + 1/2048*u2 := by linear_combination (abs_yes ey1 c0) + h10
    have h13 : (0:ℝ) ≤ 3/2 - 1/1024*s12 - 1/2048*u2 := by linear_combination 1/1024*h3 + 1/2048*h5
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14

/-- position displacement bound 2 -/
def Fact10 (s u n : Nat → ℝ) : Prop := |((n 2) - (s 2))| ≤ (3/2:ℝ)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.state wf s u 2 rfl)]
  exact core10 (g.valR s u 2) (g.valR s u 12) (g.valR s u 22) (g.valR s u 30) (g.valR s u 31) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 82) (g.valR s u 83) _ _ (3/2:ℝ) (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 40 (.bin .mul 22 31) rfl rfl) (Graph.row wf s u 11 41 (.bin .add 12 40) rfl rfl) (Graph.row wf s u 12 42 (.bin .mul 30 41) rfl rfl) (Graph.row wf s u 13 43 (.bin .add 2 42) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 24 ⟨.ge, 12, 82⟩ rfl) (h.get 25 ⟨.le, 12, 83⟩ rfl) (h.get 44 ⟨.ge, 22, 82⟩ rfl) (h.get 45 ⟨.le, 22, 83⟩ rfl) rfl rfl (by norm_num)

theorem core11 (s12 u2 x74 x82 x83 y0 y1 y2 : ℝ)
    (ex74 : x74 = (s12 + u2))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g44 : x82 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g45 : u2 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x74 - s12))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + u2 := by linear_combination g44 - ex82
    have h4 : y0 = u2 := by linear_combination ey0 + ex74
    have h6 : y1 = -u2 := by linear_combination (abs_no ey1 c0.le) - h4
    have h7 : y1 ≤ y2 := by linear_combination h2 + h6 - ey2
    exact h7
  · have h3 : (0:ℝ) ≤ 1024 - u2 := by linear_combination g45 + ex83
    have h4 : y0 = u2 := by linear_combination ey0 + ex74
    have h6 : y1 = u2 := by linear_combination (abs_yes ey1 c0) + h4
    have h7 : y1 ≤ y2 := by linear_combination h3 + h6 - ey2
    exact h7

/-- velocity increment bound 2 -/
def Fact11 (s u n : Nat → ℝ) : Prop := |((n 12) - (s 12))| ≤ (1024:ℝ)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 12 rfl)]
  exact core11 (g.valR s u 12) (g.valR s u 22) (g.valR s u 74) (g.valR s u 82) (g.valR s u 83) _ _ (1024:ℝ) (Graph.row wf s u 44 74 (.bin .add 12 22) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 44 ⟨.ge, 22, 82⟩ rfl) (h.get 45 ⟨.le, 22, 83⟩ rfl) rfl rfl (by norm_num)

theorem core12 (s13 u3 x75 y0 : ℝ)
    (ex75 : x75 = (s13 + u3))
    (ey0 : y0 = (s13 + u3))
    : x75 = y0 := by
  have h4 : x75 = y0 := by linear_combination ex75 - ey0
  exact h4

/-- velocity increment 3 -/
def Fact12 (s u n : Nat → ℝ) : Prop := (n 13) = ((s 13) + (u 3))

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.state wf s u 13 rfl), ← (Graph.input wf s u 3 23 rfl rfl)]
  exact core12 (g.valR s u 13) (g.valR s u 23) (g.valR s u 75) _ (Graph.row wf s u 45 75 (.bin .add 13 23) rfl rfl) rfl

theorem core13 (s3 s13 u3 x30 x31 x44 x45 x46 x47 x75 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex44 : x44 = (u3 * x31))
    (ex45 : x45 = (s13 + x44))
    (ex46 : x46 = (x30 * x45))
    (ex47 : x47 = (s3 + x46))
    (ex75 : x75 = (s13 + u3))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2048:ℕ):ℝ))
    (ey1 : y1 = (s13 + x75))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s3 + y2))
    : x47 = y3 := by
  have h6 : x44 = 1/2*u3 := by linear_combination ex44 + (u3)*ex31
  have h7 : x45 = s13 + 1/2*u3 := by linear_combination ex45 + h6
  have h8 : x46 = 1/1024*s13 + 1/2048*u3 := by linear_combination ex46 + (x45)*ex30 + (1/1024)*h7
  have h9 : x47 = 1/1024*s13 + s3 + 1/2048*u3 := by linear_combination ex47 + h8
  have h10 : y1 = 2*s13 + u3 := by linear_combination ey1 + ex75
  have h11 : y2 = 1/1024*s13 + 1/2048*u3 := by linear_combination ey2 + (y1)*ey0 + (1/2048)*h10
  have h12 : y3 = 1/1024*s13 + s3 + 1/2048*u3 := by linear_combination ey3 + h11
  have h13 : x47 = y3 := by linear_combination h9 - h12
  exact h13

/-- midpoint position 3 -/
def Fact13 (s u n : Nat → ℝ) : Prop := (n 3) = ((s 3) + ((1/2048:ℝ) * ((s 13) + (n 13))))

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 13 rfl)]
  exact core13 (g.valR s u 3) (g.valR s u 13) (g.valR s u 23) (g.valR s u 30) (g.valR s u 31) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 75) (1/2048:ℝ) _ _ _ (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 14 44 (.bin .mul 23 31) rfl rfl) (Graph.row wf s u 15 45 (.bin .add 13 44) rfl rfl) (Graph.row wf s u 16 46 (.bin .mul 30 45) rfl rfl) (Graph.row wf s u 17 47 (.bin .add 3 46) rfl rfl) (Graph.row wf s u 45 75 (.bin .add 13 23) rfl rfl) (by norm_num) rfl rfl rfl

theorem core14 (s3 s13 u3 x30 x31 x44 x45 x46 x47 x82 x83 y0 y1 y2 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex44 : x44 = (u3 * x31))
    (ex45 : x45 = (s13 + x44))
    (ex46 : x46 = (x30 * x45))
    (ex47 : x47 = (s3 + x46))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g26 : x82 ≤ s13 + ((0:ℕ):ℝ)/2^0)
    (g27 : s13 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (g46 : x82 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g47 : u3 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x47 - s3))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + s13 := by linear_combination g26 - ex82
    have h4 : (0:ℝ) ≤ 1024 + u3 := by linear_combination g46 - ex82
    have h6 : x44 = 1/2*u3 := by linear_combination ex44 + (u3)*ex31
    have h7 : x45 = s13 + 1/2*u3 := by linear_combination ex45 + h6
    have h8 : x46 = 1/1024*s13 + 1/2048*u3 := by linear_combination ex46 + (x45)*ex30 + (1/1024)*h7
    have h9 : x47 = 1/1024*s13 + s3 + 1/2048*u3 := by linear_combination ex47 + h8
    have h10 : y0 = 1/1024*s13 + 1/2048*u3 := by linear_combination ey0 + h9
    have h12 : y1 = -1/1024*s13 - 1/2048*u3 := by linear_combination (abs_no ey1 c0.le) - h10
    have h13 : (0:ℝ) ≤ 3/2 + 1/1024*s13 + 1/2048*u3 := by linear_combination 1/1024*h2 + 1/2048*h4
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14
  · have h3 : (0:ℝ) ≤ 1024 - s13 := by linear_combination g27 + ex83
    have h5 : (0:ℝ) ≤ 1024 - u3 := by linear_combination g47 + ex83
    have h6 : x44 = 1/2*u3 := by linear_combination ex44 + (u3)*ex31
    have h7 : x45 = s13 + 1/2*u3 := by linear_combination ex45 + h6
    have h8 : x46 = 1/1024*s13 + 1/2048*u3 := by linear_combination ex46 + (x45)*ex30 + (1/1024)*h7
    have h9 : x47 = 1/1024*s13 + s3 + 1/2048*u3 := by linear_combination ex47 + h8
    have h10 : y0 = 1/1024*s13 + 1/2048*u3 := by linear_combination ey0 + h9
    have h12 : y1 = 1/1024*s13 + 1/2048*u3 := by linear_combination (abs_yes ey1 c0) + h10
    have h13 : (0:ℝ) ≤ 3/2 - 1/1024*s13 - 1/2048*u3 := by linear_combination 1/1024*h3 + 1/2048*h5
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14

/-- position displacement bound 3 -/
def Fact14 (s u n : Nat → ℝ) : Prop := |((n 3) - (s 3))| ≤ (3/2:ℝ)

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  rw [← (Graph.state wf s u 3 rfl)]
  exact core14 (g.valR s u 3) (g.valR s u 13) (g.valR s u 23) (g.valR s u 30) (g.valR s u 31) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 82) (g.valR s u 83) _ _ (3/2:ℝ) (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 14 44 (.bin .mul 23 31) rfl rfl) (Graph.row wf s u 15 45 (.bin .add 13 44) rfl rfl) (Graph.row wf s u 16 46 (.bin .mul 30 45) rfl rfl) (Graph.row wf s u 17 47 (.bin .add 3 46) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 26 ⟨.ge, 13, 82⟩ rfl) (h.get 27 ⟨.le, 13, 83⟩ rfl) (h.get 46 ⟨.ge, 23, 82⟩ rfl) (h.get 47 ⟨.le, 23, 83⟩ rfl) rfl rfl (by norm_num)

theorem core15 (s13 u3 x75 x82 x83 y0 y1 y2 : ℝ)
    (ex75 : x75 = (s13 + u3))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g46 : x82 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g47 : u3 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x75 - s13))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + u3 := by linear_combination g46 - ex82
    have h4 : y0 = u3 := by linear_combination ey0 + ex75
    have h6 : y1 = -u3 := by linear_combination (abs_no ey1 c0.le) - h4
    have h7 : y1 ≤ y2 := by linear_combination h2 + h6 - ey2
    exact h7
  · have h3 : (0:ℝ) ≤ 1024 - u3 := by linear_combination g47 + ex83
    have h4 : y0 = u3 := by linear_combination ey0 + ex75
    have h6 : y1 = u3 := by linear_combination (abs_yes ey1 c0) + h4
    have h7 : y1 ≤ y2 := by linear_combination h3 + h6 - ey2
    exact h7

/-- velocity increment bound 3 -/
def Fact15 (s u n : Nat → ℝ) : Prop := |((n 13) - (s 13))| ≤ (1024:ℝ)

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  rw [← (Graph.state wf s u 13 rfl)]
  exact core15 (g.valR s u 13) (g.valR s u 23) (g.valR s u 75) (g.valR s u 82) (g.valR s u 83) _ _ (1024:ℝ) (Graph.row wf s u 45 75 (.bin .add 13 23) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 46 ⟨.ge, 23, 82⟩ rfl) (h.get 47 ⟨.le, 23, 83⟩ rfl) rfl rfl (by norm_num)

theorem core16 (s14 u4 x76 y0 : ℝ)
    (ex76 : x76 = (s14 + u4))
    (ey0 : y0 = (s14 + u4))
    : x76 = y0 := by
  have h4 : x76 = y0 := by linear_combination ex76 - ey0
  exact h4

/-- velocity increment 4 -/
def Fact16 (s u n : Nat → ℝ) : Prop := (n 14) = ((s 14) + (u 4))

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  rw [← (Graph.state wf s u 14 rfl), ← (Graph.input wf s u 4 24 rfl rfl)]
  exact core16 (g.valR s u 14) (g.valR s u 24) (g.valR s u 76) _ (Graph.row wf s u 46 76 (.bin .add 14 24) rfl rfl) rfl

theorem core17 (s4 s14 u4 x30 x31 x48 x49 x50 x51 x76 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (u4 * x31))
    (ex49 : x49 = (s14 + x48))
    (ex50 : x50 = (x30 * x49))
    (ex51 : x51 = (s4 + x50))
    (ex76 : x76 = (s14 + u4))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2048:ℕ):ℝ))
    (ey1 : y1 = (s14 + x76))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s4 + y2))
    : x51 = y3 := by
  have h6 : x48 = 1/2*u4 := by linear_combination ex48 + (u4)*ex31
  have h7 : x49 = s14 + 1/2*u4 := by linear_combination ex49 + h6
  have h8 : x50 = 1/1024*s14 + 1/2048*u4 := by linear_combination ex50 + (x49)*ex30 + (1/1024)*h7
  have h9 : x51 = 1/1024*s14 + s4 + 1/2048*u4 := by linear_combination ex51 + h8
  have h10 : y1 = 2*s14 + u4 := by linear_combination ey1 + ex76
  have h11 : y2 = 1/1024*s14 + 1/2048*u4 := by linear_combination ey2 + (y1)*ey0 + (1/2048)*h10
  have h12 : y3 = 1/1024*s14 + s4 + 1/2048*u4 := by linear_combination ey3 + h11
  have h13 : x51 = y3 := by linear_combination h9 - h12
  exact h13

/-- midpoint position 4 -/
def Fact17 (s u n : Nat → ℝ) : Prop := (n 4) = ((s 4) + ((1/2048:ℝ) * ((s 14) + (n 14))))

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 14 rfl)]
  exact core17 (g.valR s u 4) (g.valR s u 14) (g.valR s u 24) (g.valR s u 30) (g.valR s u 31) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 76) (1/2048:ℝ) _ _ _ (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 18 48 (.bin .mul 24 31) rfl rfl) (Graph.row wf s u 19 49 (.bin .add 14 48) rfl rfl) (Graph.row wf s u 20 50 (.bin .mul 30 49) rfl rfl) (Graph.row wf s u 21 51 (.bin .add 4 50) rfl rfl) (Graph.row wf s u 46 76 (.bin .add 14 24) rfl rfl) (by norm_num) rfl rfl rfl

theorem core18 (s4 s14 u4 x30 x31 x48 x49 x50 x51 x82 x83 y0 y1 y2 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (u4 * x31))
    (ex49 : x49 = (s14 + x48))
    (ex50 : x50 = (x30 * x49))
    (ex51 : x51 = (s4 + x50))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g28 : x82 ≤ s14 + ((0:ℕ):ℝ)/2^0)
    (g29 : s14 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (g48 : x82 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g49 : u4 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x51 - s4))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + s14 := by linear_combination g28 - ex82
    have h4 : (0:ℝ) ≤ 1024 + u4 := by linear_combination g48 - ex82
    have h6 : x48 = 1/2*u4 := by linear_combination ex48 + (u4)*ex31
    have h7 : x49 = s14 + 1/2*u4 := by linear_combination ex49 + h6
    have h8 : x50 = 1/1024*s14 + 1/2048*u4 := by linear_combination ex50 + (x49)*ex30 + (1/1024)*h7
    have h9 : x51 = 1/1024*s14 + s4 + 1/2048*u4 := by linear_combination ex51 + h8
    have h10 : y0 = 1/1024*s14 + 1/2048*u4 := by linear_combination ey0 + h9
    have h12 : y1 = -1/1024*s14 - 1/2048*u4 := by linear_combination (abs_no ey1 c0.le) - h10
    have h13 : (0:ℝ) ≤ 3/2 + 1/1024*s14 + 1/2048*u4 := by linear_combination 1/1024*h2 + 1/2048*h4
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14
  · have h3 : (0:ℝ) ≤ 1024 - s14 := by linear_combination g29 + ex83
    have h5 : (0:ℝ) ≤ 1024 - u4 := by linear_combination g49 + ex83
    have h6 : x48 = 1/2*u4 := by linear_combination ex48 + (u4)*ex31
    have h7 : x49 = s14 + 1/2*u4 := by linear_combination ex49 + h6
    have h8 : x50 = 1/1024*s14 + 1/2048*u4 := by linear_combination ex50 + (x49)*ex30 + (1/1024)*h7
    have h9 : x51 = 1/1024*s14 + s4 + 1/2048*u4 := by linear_combination ex51 + h8
    have h10 : y0 = 1/1024*s14 + 1/2048*u4 := by linear_combination ey0 + h9
    have h12 : y1 = 1/1024*s14 + 1/2048*u4 := by linear_combination (abs_yes ey1 c0) + h10
    have h13 : (0:ℝ) ≤ 3/2 - 1/1024*s14 - 1/2048*u4 := by linear_combination 1/1024*h3 + 1/2048*h5
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14

/-- position displacement bound 4 -/
def Fact18 (s u n : Nat → ℝ) : Prop := |((n 4) - (s 4))| ≤ (3/2:ℝ)

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.state wf s u 4 rfl)]
  exact core18 (g.valR s u 4) (g.valR s u 14) (g.valR s u 24) (g.valR s u 30) (g.valR s u 31) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 82) (g.valR s u 83) _ _ (3/2:ℝ) (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 18 48 (.bin .mul 24 31) rfl rfl) (Graph.row wf s u 19 49 (.bin .add 14 48) rfl rfl) (Graph.row wf s u 20 50 (.bin .mul 30 49) rfl rfl) (Graph.row wf s u 21 51 (.bin .add 4 50) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 28 ⟨.ge, 14, 82⟩ rfl) (h.get 29 ⟨.le, 14, 83⟩ rfl) (h.get 48 ⟨.ge, 24, 82⟩ rfl) (h.get 49 ⟨.le, 24, 83⟩ rfl) rfl rfl (by norm_num)

theorem core19 (s14 u4 x76 x82 x83 y0 y1 y2 : ℝ)
    (ex76 : x76 = (s14 + u4))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g48 : x82 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g49 : u4 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x76 - s14))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + u4 := by linear_combination g48 - ex82
    have h4 : y0 = u4 := by linear_combination ey0 + ex76
    have h6 : y1 = -u4 := by linear_combination (abs_no ey1 c0.le) - h4
    have h7 : y1 ≤ y2 := by linear_combination h2 + h6 - ey2
    exact h7
  · have h3 : (0:ℝ) ≤ 1024 - u4 := by linear_combination g49 + ex83
    have h4 : y0 = u4 := by linear_combination ey0 + ex76
    have h6 : y1 = u4 := by linear_combination (abs_yes ey1 c0) + h4
    have h7 : y1 ≤ y2 := by linear_combination h3 + h6 - ey2
    exact h7

/-- velocity increment bound 4 -/
def Fact19 (s u n : Nat → ℝ) : Prop := |((n 14) - (s 14))| ≤ (1024:ℝ)

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  rw [← (Graph.state wf s u 14 rfl)]
  exact core19 (g.valR s u 14) (g.valR s u 24) (g.valR s u 76) (g.valR s u 82) (g.valR s u 83) _ _ (1024:ℝ) (Graph.row wf s u 46 76 (.bin .add 14 24) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 48 ⟨.ge, 24, 82⟩ rfl) (h.get 49 ⟨.le, 24, 83⟩ rfl) rfl rfl (by norm_num)

theorem core20 (s15 u5 x77 y0 : ℝ)
    (ex77 : x77 = (s15 + u5))
    (ey0 : y0 = (s15 + u5))
    : x77 = y0 := by
  have h4 : x77 = y0 := by linear_combination ex77 - ey0
  exact h4

/-- velocity increment 5 -/
def Fact20 (s u n : Nat → ℝ) : Prop := (n 15) = ((s 15) + (u 5))

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  rw [← (Graph.state wf s u 15 rfl), ← (Graph.input wf s u 5 25 rfl rfl)]
  exact core20 (g.valR s u 15) (g.valR s u 25) (g.valR s u 77) _ (Graph.row wf s u 47 77 (.bin .add 15 25) rfl rfl) rfl

theorem core21 (s5 s15 u5 x30 x31 x52 x53 x54 x55 x77 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex52 : x52 = (u5 * x31))
    (ex53 : x53 = (s15 + x52))
    (ex54 : x54 = (x30 * x53))
    (ex55 : x55 = (s5 + x54))
    (ex77 : x77 = (s15 + u5))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2048:ℕ):ℝ))
    (ey1 : y1 = (s15 + x77))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s5 + y2))
    : x55 = y3 := by
  have h6 : x52 = 1/2*u5 := by linear_combination ex52 + (u5)*ex31
  have h7 : x53 = s15 + 1/2*u5 := by linear_combination ex53 + h6
  have h8 : x54 = 1/1024*s15 + 1/2048*u5 := by linear_combination ex54 + (x53)*ex30 + (1/1024)*h7
  have h9 : x55 = 1/1024*s15 + s5 + 1/2048*u5 := by linear_combination ex55 + h8
  have h10 : y1 = 2*s15 + u5 := by linear_combination ey1 + ex77
  have h11 : y2 = 1/1024*s15 + 1/2048*u5 := by linear_combination ey2 + (y1)*ey0 + (1/2048)*h10
  have h12 : y3 = 1/1024*s15 + s5 + 1/2048*u5 := by linear_combination ey3 + h11
  have h13 : x55 = y3 := by linear_combination h9 - h12
  exact h13

/-- midpoint position 5 -/
def Fact21 (s u n : Nat → ℝ) : Prop := (n 5) = ((s 5) + ((1/2048:ℝ) * ((s 15) + (n 15))))

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 15 rfl)]
  exact core21 (g.valR s u 5) (g.valR s u 15) (g.valR s u 25) (g.valR s u 30) (g.valR s u 31) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 77) (1/2048:ℝ) _ _ _ (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 22 52 (.bin .mul 25 31) rfl rfl) (Graph.row wf s u 23 53 (.bin .add 15 52) rfl rfl) (Graph.row wf s u 24 54 (.bin .mul 30 53) rfl rfl) (Graph.row wf s u 25 55 (.bin .add 5 54) rfl rfl) (Graph.row wf s u 47 77 (.bin .add 15 25) rfl rfl) (by norm_num) rfl rfl rfl

theorem core22 (s5 s15 u5 x30 x31 x52 x53 x54 x55 x82 x83 y0 y1 y2 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex52 : x52 = (u5 * x31))
    (ex53 : x53 = (s15 + x52))
    (ex54 : x54 = (x30 * x53))
    (ex55 : x55 = (s5 + x54))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g30 : x82 ≤ s15 + ((0:ℕ):ℝ)/2^0)
    (g31 : s15 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (g50 : x82 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g51 : u5 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x55 - s5))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + s15 := by linear_combination g30 - ex82
    have h4 : (0:ℝ) ≤ 1024 + u5 := by linear_combination g50 - ex82
    have h6 : x52 = 1/2*u5 := by linear_combination ex52 + (u5)*ex31
    have h7 : x53 = s15 + 1/2*u5 := by linear_combination ex53 + h6
    have h8 : x54 = 1/1024*s15 + 1/2048*u5 := by linear_combination ex54 + (x53)*ex30 + (1/1024)*h7
    have h9 : x55 = 1/1024*s15 + s5 + 1/2048*u5 := by linear_combination ex55 + h8
    have h10 : y0 = 1/1024*s15 + 1/2048*u5 := by linear_combination ey0 + h9
    have h12 : y1 = -1/1024*s15 - 1/2048*u5 := by linear_combination (abs_no ey1 c0.le) - h10
    have h13 : (0:ℝ) ≤ 3/2 + 1/1024*s15 + 1/2048*u5 := by linear_combination 1/1024*h2 + 1/2048*h4
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14
  · have h3 : (0:ℝ) ≤ 1024 - s15 := by linear_combination g31 + ex83
    have h5 : (0:ℝ) ≤ 1024 - u5 := by linear_combination g51 + ex83
    have h6 : x52 = 1/2*u5 := by linear_combination ex52 + (u5)*ex31
    have h7 : x53 = s15 + 1/2*u5 := by linear_combination ex53 + h6
    have h8 : x54 = 1/1024*s15 + 1/2048*u5 := by linear_combination ex54 + (x53)*ex30 + (1/1024)*h7
    have h9 : x55 = 1/1024*s15 + s5 + 1/2048*u5 := by linear_combination ex55 + h8
    have h10 : y0 = 1/1024*s15 + 1/2048*u5 := by linear_combination ey0 + h9
    have h12 : y1 = 1/1024*s15 + 1/2048*u5 := by linear_combination (abs_yes ey1 c0) + h10
    have h13 : (0:ℝ) ≤ 3/2 - 1/1024*s15 - 1/2048*u5 := by linear_combination 1/1024*h3 + 1/2048*h5
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14

/-- position displacement bound 5 -/
def Fact22 (s u n : Nat → ℝ) : Prop := |((n 5) - (s 5))| ≤ (3/2:ℝ)

theorem fact22 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact22 s u (g.stepR u s) := by
  unfold Fact22
  rw [← (Graph.state wf s u 5 rfl)]
  exact core22 (g.valR s u 5) (g.valR s u 15) (g.valR s u 25) (g.valR s u 30) (g.valR s u 31) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 82) (g.valR s u 83) _ _ (3/2:ℝ) (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 22 52 (.bin .mul 25 31) rfl rfl) (Graph.row wf s u 23 53 (.bin .add 15 52) rfl rfl) (Graph.row wf s u 24 54 (.bin .mul 30 53) rfl rfl) (Graph.row wf s u 25 55 (.bin .add 5 54) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 30 ⟨.ge, 15, 82⟩ rfl) (h.get 31 ⟨.le, 15, 83⟩ rfl) (h.get 50 ⟨.ge, 25, 82⟩ rfl) (h.get 51 ⟨.le, 25, 83⟩ rfl) rfl rfl (by norm_num)

theorem core23 (s15 u5 x77 x82 x83 y0 y1 y2 : ℝ)
    (ex77 : x77 = (s15 + u5))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g50 : x82 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g51 : u5 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x77 - s15))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + u5 := by linear_combination g50 - ex82
    have h4 : y0 = u5 := by linear_combination ey0 + ex77
    have h6 : y1 = -u5 := by linear_combination (abs_no ey1 c0.le) - h4
    have h7 : y1 ≤ y2 := by linear_combination h2 + h6 - ey2
    exact h7
  · have h3 : (0:ℝ) ≤ 1024 - u5 := by linear_combination g51 + ex83
    have h4 : y0 = u5 := by linear_combination ey0 + ex77
    have h6 : y1 = u5 := by linear_combination (abs_yes ey1 c0) + h4
    have h7 : y1 ≤ y2 := by linear_combination h3 + h6 - ey2
    exact h7

/-- velocity increment bound 5 -/
def Fact23 (s u n : Nat → ℝ) : Prop := |((n 15) - (s 15))| ≤ (1024:ℝ)

theorem fact23 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact23 s u (g.stepR u s) := by
  unfold Fact23
  rw [← (Graph.state wf s u 15 rfl)]
  exact core23 (g.valR s u 15) (g.valR s u 25) (g.valR s u 77) (g.valR s u 82) (g.valR s u 83) _ _ (1024:ℝ) (Graph.row wf s u 47 77 (.bin .add 15 25) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 50 ⟨.ge, 25, 82⟩ rfl) (h.get 51 ⟨.le, 25, 83⟩ rfl) rfl rfl (by norm_num)

theorem core24 (s16 u6 x78 y0 : ℝ)
    (ex78 : x78 = (s16 + u6))
    (ey0 : y0 = (s16 + u6))
    : x78 = y0 := by
  have h4 : x78 = y0 := by linear_combination ex78 - ey0
  exact h4

/-- velocity increment 6 -/
def Fact24 (s u n : Nat → ℝ) : Prop := (n 16) = ((s 16) + (u 6))

theorem fact24 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact24 s u (g.stepR u s) := by
  unfold Fact24
  rw [← (Graph.state wf s u 16 rfl), ← (Graph.input wf s u 6 26 rfl rfl)]
  exact core24 (g.valR s u 16) (g.valR s u 26) (g.valR s u 78) _ (Graph.row wf s u 48 78 (.bin .add 16 26) rfl rfl) rfl

theorem core25 (s6 s16 u6 x30 x31 x56 x57 x58 x59 x78 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex56 : x56 = (u6 * x31))
    (ex57 : x57 = (s16 + x56))
    (ex58 : x58 = (x30 * x57))
    (ex59 : x59 = (s6 + x58))
    (ex78 : x78 = (s16 + u6))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2048:ℕ):ℝ))
    (ey1 : y1 = (s16 + x78))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s6 + y2))
    : x59 = y3 := by
  have h6 : x56 = 1/2*u6 := by linear_combination ex56 + (u6)*ex31
  have h7 : x57 = s16 + 1/2*u6 := by linear_combination ex57 + h6
  have h8 : x58 = 1/1024*s16 + 1/2048*u6 := by linear_combination ex58 + (x57)*ex30 + (1/1024)*h7
  have h9 : x59 = 1/1024*s16 + s6 + 1/2048*u6 := by linear_combination ex59 + h8
  have h10 : y1 = 2*s16 + u6 := by linear_combination ey1 + ex78
  have h11 : y2 = 1/1024*s16 + 1/2048*u6 := by linear_combination ey2 + (y1)*ey0 + (1/2048)*h10
  have h12 : y3 = 1/1024*s16 + s6 + 1/2048*u6 := by linear_combination ey3 + h11
  have h13 : x59 = y3 := by linear_combination h9 - h12
  exact h13

/-- midpoint position 6 -/
def Fact25 (s u n : Nat → ℝ) : Prop := (n 6) = ((s 6) + ((1/2048:ℝ) * ((s 16) + (n 16))))

theorem fact25 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact25 s u (g.stepR u s) := by
  unfold Fact25
  rw [← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 16 rfl)]
  exact core25 (g.valR s u 6) (g.valR s u 16) (g.valR s u 26) (g.valR s u 30) (g.valR s u 31) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 78) (1/2048:ℝ) _ _ _ (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 26 56 (.bin .mul 26 31) rfl rfl) (Graph.row wf s u 27 57 (.bin .add 16 56) rfl rfl) (Graph.row wf s u 28 58 (.bin .mul 30 57) rfl rfl) (Graph.row wf s u 29 59 (.bin .add 6 58) rfl rfl) (Graph.row wf s u 48 78 (.bin .add 16 26) rfl rfl) (by norm_num) rfl rfl rfl

theorem core26 (s6 s16 u6 x30 x31 x56 x57 x58 x59 x82 x83 y0 y1 y2 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex56 : x56 = (u6 * x31))
    (ex57 : x57 = (s16 + x56))
    (ex58 : x58 = (x30 * x57))
    (ex59 : x59 = (s6 + x58))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g32 : x82 ≤ s16 + ((0:ℕ):ℝ)/2^0)
    (g33 : s16 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (g52 : x82 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g53 : u6 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x59 - s6))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + s16 := by linear_combination g32 - ex82
    have h4 : (0:ℝ) ≤ 1024 + u6 := by linear_combination g52 - ex82
    have h6 : x56 = 1/2*u6 := by linear_combination ex56 + (u6)*ex31
    have h7 : x57 = s16 + 1/2*u6 := by linear_combination ex57 + h6
    have h8 : x58 = 1/1024*s16 + 1/2048*u6 := by linear_combination ex58 + (x57)*ex30 + (1/1024)*h7
    have h9 : x59 = 1/1024*s16 + s6 + 1/2048*u6 := by linear_combination ex59 + h8
    have h10 : y0 = 1/1024*s16 + 1/2048*u6 := by linear_combination ey0 + h9
    have h12 : y1 = -1/1024*s16 - 1/2048*u6 := by linear_combination (abs_no ey1 c0.le) - h10
    have h13 : (0:ℝ) ≤ 3/2 + 1/1024*s16 + 1/2048*u6 := by linear_combination 1/1024*h2 + 1/2048*h4
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14
  · have h3 : (0:ℝ) ≤ 1024 - s16 := by linear_combination g33 + ex83
    have h5 : (0:ℝ) ≤ 1024 - u6 := by linear_combination g53 + ex83
    have h6 : x56 = 1/2*u6 := by linear_combination ex56 + (u6)*ex31
    have h7 : x57 = s16 + 1/2*u6 := by linear_combination ex57 + h6
    have h8 : x58 = 1/1024*s16 + 1/2048*u6 := by linear_combination ex58 + (x57)*ex30 + (1/1024)*h7
    have h9 : x59 = 1/1024*s16 + s6 + 1/2048*u6 := by linear_combination ex59 + h8
    have h10 : y0 = 1/1024*s16 + 1/2048*u6 := by linear_combination ey0 + h9
    have h12 : y1 = 1/1024*s16 + 1/2048*u6 := by linear_combination (abs_yes ey1 c0) + h10
    have h13 : (0:ℝ) ≤ 3/2 - 1/1024*s16 - 1/2048*u6 := by linear_combination 1/1024*h3 + 1/2048*h5
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14

/-- position displacement bound 6 -/
def Fact26 (s u n : Nat → ℝ) : Prop := |((n 6) - (s 6))| ≤ (3/2:ℝ)

theorem fact26 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact26 s u (g.stepR u s) := by
  unfold Fact26
  rw [← (Graph.state wf s u 6 rfl)]
  exact core26 (g.valR s u 6) (g.valR s u 16) (g.valR s u 26) (g.valR s u 30) (g.valR s u 31) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 82) (g.valR s u 83) _ _ (3/2:ℝ) (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 26 56 (.bin .mul 26 31) rfl rfl) (Graph.row wf s u 27 57 (.bin .add 16 56) rfl rfl) (Graph.row wf s u 28 58 (.bin .mul 30 57) rfl rfl) (Graph.row wf s u 29 59 (.bin .add 6 58) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 32 ⟨.ge, 16, 82⟩ rfl) (h.get 33 ⟨.le, 16, 83⟩ rfl) (h.get 52 ⟨.ge, 26, 82⟩ rfl) (h.get 53 ⟨.le, 26, 83⟩ rfl) rfl rfl (by norm_num)

theorem core27 (s16 u6 x78 x82 x83 y0 y1 y2 : ℝ)
    (ex78 : x78 = (s16 + u6))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g52 : x82 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g53 : u6 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x78 - s16))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + u6 := by linear_combination g52 - ex82
    have h4 : y0 = u6 := by linear_combination ey0 + ex78
    have h6 : y1 = -u6 := by linear_combination (abs_no ey1 c0.le) - h4
    have h7 : y1 ≤ y2 := by linear_combination h2 + h6 - ey2
    exact h7
  · have h3 : (0:ℝ) ≤ 1024 - u6 := by linear_combination g53 + ex83
    have h4 : y0 = u6 := by linear_combination ey0 + ex78
    have h6 : y1 = u6 := by linear_combination (abs_yes ey1 c0) + h4
    have h7 : y1 ≤ y2 := by linear_combination h3 + h6 - ey2
    exact h7

/-- velocity increment bound 6 -/
def Fact27 (s u n : Nat → ℝ) : Prop := |((n 16) - (s 16))| ≤ (1024:ℝ)

theorem fact27 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact27 s u (g.stepR u s) := by
  unfold Fact27
  rw [← (Graph.state wf s u 16 rfl)]
  exact core27 (g.valR s u 16) (g.valR s u 26) (g.valR s u 78) (g.valR s u 82) (g.valR s u 83) _ _ (1024:ℝ) (Graph.row wf s u 48 78 (.bin .add 16 26) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 52 ⟨.ge, 26, 82⟩ rfl) (h.get 53 ⟨.le, 26, 83⟩ rfl) rfl rfl (by norm_num)

theorem core28 (s17 u7 x79 y0 : ℝ)
    (ex79 : x79 = (s17 + u7))
    (ey0 : y0 = (s17 + u7))
    : x79 = y0 := by
  have h4 : x79 = y0 := by linear_combination ex79 - ey0
  exact h4

/-- velocity increment 7 -/
def Fact28 (s u n : Nat → ℝ) : Prop := (n 17) = ((s 17) + (u 7))

theorem fact28 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact28 s u (g.stepR u s) := by
  unfold Fact28
  rw [← (Graph.state wf s u 17 rfl), ← (Graph.input wf s u 7 27 rfl rfl)]
  exact core28 (g.valR s u 17) (g.valR s u 27) (g.valR s u 79) _ (Graph.row wf s u 49 79 (.bin .add 17 27) rfl rfl) rfl

theorem core29 (s7 s17 u7 x30 x31 x60 x61 x62 x63 x79 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex60 : x60 = (u7 * x31))
    (ex61 : x61 = (s17 + x60))
    (ex62 : x62 = (x30 * x61))
    (ex63 : x63 = (s7 + x62))
    (ex79 : x79 = (s17 + u7))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2048:ℕ):ℝ))
    (ey1 : y1 = (s17 + x79))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s7 + y2))
    : x63 = y3 := by
  have h6 : x60 = 1/2*u7 := by linear_combination ex60 + (u7)*ex31
  have h7 : x61 = s17 + 1/2*u7 := by linear_combination ex61 + h6
  have h8 : x62 = 1/1024*s17 + 1/2048*u7 := by linear_combination ex62 + (x61)*ex30 + (1/1024)*h7
  have h9 : x63 = 1/1024*s17 + s7 + 1/2048*u7 := by linear_combination ex63 + h8
  have h10 : y1 = 2*s17 + u7 := by linear_combination ey1 + ex79
  have h11 : y2 = 1/1024*s17 + 1/2048*u7 := by linear_combination ey2 + (y1)*ey0 + (1/2048)*h10
  have h12 : y3 = 1/1024*s17 + s7 + 1/2048*u7 := by linear_combination ey3 + h11
  have h13 : x63 = y3 := by linear_combination h9 - h12
  exact h13

/-- midpoint position 7 -/
def Fact29 (s u n : Nat → ℝ) : Prop := (n 7) = ((s 7) + ((1/2048:ℝ) * ((s 17) + (n 17))))

theorem fact29 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact29 s u (g.stepR u s) := by
  unfold Fact29
  rw [← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 17 rfl)]
  exact core29 (g.valR s u 7) (g.valR s u 17) (g.valR s u 27) (g.valR s u 30) (g.valR s u 31) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 79) (1/2048:ℝ) _ _ _ (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 30 60 (.bin .mul 27 31) rfl rfl) (Graph.row wf s u 31 61 (.bin .add 17 60) rfl rfl) (Graph.row wf s u 32 62 (.bin .mul 30 61) rfl rfl) (Graph.row wf s u 33 63 (.bin .add 7 62) rfl rfl) (Graph.row wf s u 49 79 (.bin .add 17 27) rfl rfl) (by norm_num) rfl rfl rfl

theorem core30 (s7 s17 u7 x30 x31 x60 x61 x62 x63 x82 x83 y0 y1 y2 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex60 : x60 = (u7 * x31))
    (ex61 : x61 = (s17 + x60))
    (ex62 : x62 = (x30 * x61))
    (ex63 : x63 = (s7 + x62))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g34 : x82 ≤ s17 + ((0:ℕ):ℝ)/2^0)
    (g35 : s17 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (g54 : x82 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g55 : u7 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x63 - s7))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + s17 := by linear_combination g34 - ex82
    have h4 : (0:ℝ) ≤ 1024 + u7 := by linear_combination g54 - ex82
    have h6 : x60 = 1/2*u7 := by linear_combination ex60 + (u7)*ex31
    have h7 : x61 = s17 + 1/2*u7 := by linear_combination ex61 + h6
    have h8 : x62 = 1/1024*s17 + 1/2048*u7 := by linear_combination ex62 + (x61)*ex30 + (1/1024)*h7
    have h9 : x63 = 1/1024*s17 + s7 + 1/2048*u7 := by linear_combination ex63 + h8
    have h10 : y0 = 1/1024*s17 + 1/2048*u7 := by linear_combination ey0 + h9
    have h12 : y1 = -1/1024*s17 - 1/2048*u7 := by linear_combination (abs_no ey1 c0.le) - h10
    have h13 : (0:ℝ) ≤ 3/2 + 1/1024*s17 + 1/2048*u7 := by linear_combination 1/1024*h2 + 1/2048*h4
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14
  · have h3 : (0:ℝ) ≤ 1024 - s17 := by linear_combination g35 + ex83
    have h5 : (0:ℝ) ≤ 1024 - u7 := by linear_combination g55 + ex83
    have h6 : x60 = 1/2*u7 := by linear_combination ex60 + (u7)*ex31
    have h7 : x61 = s17 + 1/2*u7 := by linear_combination ex61 + h6
    have h8 : x62 = 1/1024*s17 + 1/2048*u7 := by linear_combination ex62 + (x61)*ex30 + (1/1024)*h7
    have h9 : x63 = 1/1024*s17 + s7 + 1/2048*u7 := by linear_combination ex63 + h8
    have h10 : y0 = 1/1024*s17 + 1/2048*u7 := by linear_combination ey0 + h9
    have h12 : y1 = 1/1024*s17 + 1/2048*u7 := by linear_combination (abs_yes ey1 c0) + h10
    have h13 : (0:ℝ) ≤ 3/2 - 1/1024*s17 - 1/2048*u7 := by linear_combination 1/1024*h3 + 1/2048*h5
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14

/-- position displacement bound 7 -/
def Fact30 (s u n : Nat → ℝ) : Prop := |((n 7) - (s 7))| ≤ (3/2:ℝ)

theorem fact30 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact30 s u (g.stepR u s) := by
  unfold Fact30
  rw [← (Graph.state wf s u 7 rfl)]
  exact core30 (g.valR s u 7) (g.valR s u 17) (g.valR s u 27) (g.valR s u 30) (g.valR s u 31) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 82) (g.valR s u 83) _ _ (3/2:ℝ) (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 30 60 (.bin .mul 27 31) rfl rfl) (Graph.row wf s u 31 61 (.bin .add 17 60) rfl rfl) (Graph.row wf s u 32 62 (.bin .mul 30 61) rfl rfl) (Graph.row wf s u 33 63 (.bin .add 7 62) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 34 ⟨.ge, 17, 82⟩ rfl) (h.get 35 ⟨.le, 17, 83⟩ rfl) (h.get 54 ⟨.ge, 27, 82⟩ rfl) (h.get 55 ⟨.le, 27, 83⟩ rfl) rfl rfl (by norm_num)

theorem core31 (s17 u7 x79 x82 x83 y0 y1 y2 : ℝ)
    (ex79 : x79 = (s17 + u7))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g54 : x82 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g55 : u7 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x79 - s17))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + u7 := by linear_combination g54 - ex82
    have h4 : y0 = u7 := by linear_combination ey0 + ex79
    have h6 : y1 = -u7 := by linear_combination (abs_no ey1 c0.le) - h4
    have h7 : y1 ≤ y2 := by linear_combination h2 + h6 - ey2
    exact h7
  · have h3 : (0:ℝ) ≤ 1024 - u7 := by linear_combination g55 + ex83
    have h4 : y0 = u7 := by linear_combination ey0 + ex79
    have h6 : y1 = u7 := by linear_combination (abs_yes ey1 c0) + h4
    have h7 : y1 ≤ y2 := by linear_combination h3 + h6 - ey2
    exact h7

/-- velocity increment bound 7 -/
def Fact31 (s u n : Nat → ℝ) : Prop := |((n 17) - (s 17))| ≤ (1024:ℝ)

theorem fact31 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact31 s u (g.stepR u s) := by
  unfold Fact31
  rw [← (Graph.state wf s u 17 rfl)]
  exact core31 (g.valR s u 17) (g.valR s u 27) (g.valR s u 79) (g.valR s u 82) (g.valR s u 83) _ _ (1024:ℝ) (Graph.row wf s u 49 79 (.bin .add 17 27) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 54 ⟨.ge, 27, 82⟩ rfl) (h.get 55 ⟨.le, 27, 83⟩ rfl) rfl rfl (by norm_num)

theorem core32 (s18 u8 x80 y0 : ℝ)
    (ex80 : x80 = (s18 + u8))
    (ey0 : y0 = (s18 + u8))
    : x80 = y0 := by
  have h4 : x80 = y0 := by linear_combination ex80 - ey0
  exact h4

/-- velocity increment 8 -/
def Fact32 (s u n : Nat → ℝ) : Prop := (n 18) = ((s 18) + (u 8))

theorem fact32 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact32 s u (g.stepR u s) := by
  unfold Fact32
  rw [← (Graph.state wf s u 18 rfl), ← (Graph.input wf s u 8 28 rfl rfl)]
  exact core32 (g.valR s u 18) (g.valR s u 28) (g.valR s u 80) _ (Graph.row wf s u 50 80 (.bin .add 18 28) rfl rfl) rfl

theorem core33 (s8 s18 u8 x30 x31 x64 x65 x66 x67 x80 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex64 : x64 = (u8 * x31))
    (ex65 : x65 = (s18 + x64))
    (ex66 : x66 = (x30 * x65))
    (ex67 : x67 = (s8 + x66))
    (ex80 : x80 = (s18 + u8))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2048:ℕ):ℝ))
    (ey1 : y1 = (s18 + x80))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s8 + y2))
    : x67 = y3 := by
  have h6 : x64 = 1/2*u8 := by linear_combination ex64 + (u8)*ex31
  have h7 : x65 = s18 + 1/2*u8 := by linear_combination ex65 + h6
  have h8 : x66 = 1/1024*s18 + 1/2048*u8 := by linear_combination ex66 + (x65)*ex30 + (1/1024)*h7
  have h9 : x67 = 1/1024*s18 + s8 + 1/2048*u8 := by linear_combination ex67 + h8
  have h10 : y1 = 2*s18 + u8 := by linear_combination ey1 + ex80
  have h11 : y2 = 1/1024*s18 + 1/2048*u8 := by linear_combination ey2 + (y1)*ey0 + (1/2048)*h10
  have h12 : y3 = 1/1024*s18 + s8 + 1/2048*u8 := by linear_combination ey3 + h11
  have h13 : x67 = y3 := by linear_combination h9 - h12
  exact h13

/-- midpoint position 8 -/
def Fact33 (s u n : Nat → ℝ) : Prop := (n 8) = ((s 8) + ((1/2048:ℝ) * ((s 18) + (n 18))))

theorem fact33 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact33 s u (g.stepR u s) := by
  unfold Fact33
  rw [← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 18 rfl)]
  exact core33 (g.valR s u 8) (g.valR s u 18) (g.valR s u 28) (g.valR s u 30) (g.valR s u 31) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 80) (1/2048:ℝ) _ _ _ (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 34 64 (.bin .mul 28 31) rfl rfl) (Graph.row wf s u 35 65 (.bin .add 18 64) rfl rfl) (Graph.row wf s u 36 66 (.bin .mul 30 65) rfl rfl) (Graph.row wf s u 37 67 (.bin .add 8 66) rfl rfl) (Graph.row wf s u 50 80 (.bin .add 18 28) rfl rfl) (by norm_num) rfl rfl rfl

theorem core34 (s8 s18 u8 x30 x31 x64 x65 x66 x67 x82 x83 y0 y1 y2 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex64 : x64 = (u8 * x31))
    (ex65 : x65 = (s18 + x64))
    (ex66 : x66 = (x30 * x65))
    (ex67 : x67 = (s8 + x66))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g36 : x82 ≤ s18 + ((0:ℕ):ℝ)/2^0)
    (g37 : s18 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (g56 : x82 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g57 : u8 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x67 - s8))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + s18 := by linear_combination g36 - ex82
    have h4 : (0:ℝ) ≤ 1024 + u8 := by linear_combination g56 - ex82
    have h6 : x64 = 1/2*u8 := by linear_combination ex64 + (u8)*ex31
    have h7 : x65 = s18 + 1/2*u8 := by linear_combination ex65 + h6
    have h8 : x66 = 1/1024*s18 + 1/2048*u8 := by linear_combination ex66 + (x65)*ex30 + (1/1024)*h7
    have h9 : x67 = 1/1024*s18 + s8 + 1/2048*u8 := by linear_combination ex67 + h8
    have h10 : y0 = 1/1024*s18 + 1/2048*u8 := by linear_combination ey0 + h9
    have h12 : y1 = -1/1024*s18 - 1/2048*u8 := by linear_combination (abs_no ey1 c0.le) - h10
    have h13 : (0:ℝ) ≤ 3/2 + 1/1024*s18 + 1/2048*u8 := by linear_combination 1/1024*h2 + 1/2048*h4
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14
  · have h3 : (0:ℝ) ≤ 1024 - s18 := by linear_combination g37 + ex83
    have h5 : (0:ℝ) ≤ 1024 - u8 := by linear_combination g57 + ex83
    have h6 : x64 = 1/2*u8 := by linear_combination ex64 + (u8)*ex31
    have h7 : x65 = s18 + 1/2*u8 := by linear_combination ex65 + h6
    have h8 : x66 = 1/1024*s18 + 1/2048*u8 := by linear_combination ex66 + (x65)*ex30 + (1/1024)*h7
    have h9 : x67 = 1/1024*s18 + s8 + 1/2048*u8 := by linear_combination ex67 + h8
    have h10 : y0 = 1/1024*s18 + 1/2048*u8 := by linear_combination ey0 + h9
    have h12 : y1 = 1/1024*s18 + 1/2048*u8 := by linear_combination (abs_yes ey1 c0) + h10
    have h13 : (0:ℝ) ≤ 3/2 - 1/1024*s18 - 1/2048*u8 := by linear_combination 1/1024*h3 + 1/2048*h5
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14

/-- position displacement bound 8 -/
def Fact34 (s u n : Nat → ℝ) : Prop := |((n 8) - (s 8))| ≤ (3/2:ℝ)

theorem fact34 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact34 s u (g.stepR u s) := by
  unfold Fact34
  rw [← (Graph.state wf s u 8 rfl)]
  exact core34 (g.valR s u 8) (g.valR s u 18) (g.valR s u 28) (g.valR s u 30) (g.valR s u 31) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 82) (g.valR s u 83) _ _ (3/2:ℝ) (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 34 64 (.bin .mul 28 31) rfl rfl) (Graph.row wf s u 35 65 (.bin .add 18 64) rfl rfl) (Graph.row wf s u 36 66 (.bin .mul 30 65) rfl rfl) (Graph.row wf s u 37 67 (.bin .add 8 66) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 36 ⟨.ge, 18, 82⟩ rfl) (h.get 37 ⟨.le, 18, 83⟩ rfl) (h.get 56 ⟨.ge, 28, 82⟩ rfl) (h.get 57 ⟨.le, 28, 83⟩ rfl) rfl rfl (by norm_num)

theorem core35 (s18 u8 x80 x82 x83 y0 y1 y2 : ℝ)
    (ex80 : x80 = (s18 + u8))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g56 : x82 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g57 : u8 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x80 - s18))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + u8 := by linear_combination g56 - ex82
    have h4 : y0 = u8 := by linear_combination ey0 + ex80
    have h6 : y1 = -u8 := by linear_combination (abs_no ey1 c0.le) - h4
    have h7 : y1 ≤ y2 := by linear_combination h2 + h6 - ey2
    exact h7
  · have h3 : (0:ℝ) ≤ 1024 - u8 := by linear_combination g57 + ex83
    have h4 : y0 = u8 := by linear_combination ey0 + ex80
    have h6 : y1 = u8 := by linear_combination (abs_yes ey1 c0) + h4
    have h7 : y1 ≤ y2 := by linear_combination h3 + h6 - ey2
    exact h7

/-- velocity increment bound 8 -/
def Fact35 (s u n : Nat → ℝ) : Prop := |((n 18) - (s 18))| ≤ (1024:ℝ)

theorem fact35 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact35 s u (g.stepR u s) := by
  unfold Fact35
  rw [← (Graph.state wf s u 18 rfl)]
  exact core35 (g.valR s u 18) (g.valR s u 28) (g.valR s u 80) (g.valR s u 82) (g.valR s u 83) _ _ (1024:ℝ) (Graph.row wf s u 50 80 (.bin .add 18 28) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 56 ⟨.ge, 28, 82⟩ rfl) (h.get 57 ⟨.le, 28, 83⟩ rfl) rfl rfl (by norm_num)

theorem core36 (s19 u9 x81 y0 : ℝ)
    (ex81 : x81 = (s19 + u9))
    (ey0 : y0 = (s19 + u9))
    : x81 = y0 := by
  have h4 : x81 = y0 := by linear_combination ex81 - ey0
  exact h4

/-- velocity increment 9 -/
def Fact36 (s u n : Nat → ℝ) : Prop := (n 19) = ((s 19) + (u 9))

theorem fact36 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact36 s u (g.stepR u s) := by
  unfold Fact36
  rw [← (Graph.state wf s u 19 rfl), ← (Graph.input wf s u 9 29 rfl rfl)]
  exact core36 (g.valR s u 19) (g.valR s u 29) (g.valR s u 81) _ (Graph.row wf s u 51 81 (.bin .add 19 29) rfl rfl) rfl

theorem core37 (s9 s19 u9 x30 x31 x68 x69 x70 x71 x81 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex68 : x68 = (u9 * x31))
    (ex69 : x69 = (s19 + x68))
    (ex70 : x70 = (x30 * x69))
    (ex71 : x71 = (s9 + x70))
    (ex81 : x81 = (s19 + u9))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2048:ℕ):ℝ))
    (ey1 : y1 = (s19 + x81))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s9 + y2))
    : x71 = y3 := by
  have h6 : x68 = 1/2*u9 := by linear_combination ex68 + (u9)*ex31
  have h7 : x69 = s19 + 1/2*u9 := by linear_combination ex69 + h6
  have h8 : x70 = 1/1024*s19 + 1/2048*u9 := by linear_combination ex70 + (x69)*ex30 + (1/1024)*h7
  have h9 : x71 = 1/1024*s19 + s9 + 1/2048*u9 := by linear_combination ex71 + h8
  have h10 : y1 = 2*s19 + u9 := by linear_combination ey1 + ex81
  have h11 : y2 = 1/1024*s19 + 1/2048*u9 := by linear_combination ey2 + (y1)*ey0 + (1/2048)*h10
  have h12 : y3 = 1/1024*s19 + s9 + 1/2048*u9 := by linear_combination ey3 + h11
  have h13 : x71 = y3 := by linear_combination h9 - h12
  exact h13

/-- midpoint position 9 -/
def Fact37 (s u n : Nat → ℝ) : Prop := (n 9) = ((s 9) + ((1/2048:ℝ) * ((s 19) + (n 19))))

theorem fact37 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact37 s u (g.stepR u s) := by
  unfold Fact37
  rw [← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 19 rfl)]
  exact core37 (g.valR s u 9) (g.valR s u 19) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 81) (1/2048:ℝ) _ _ _ (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 38 68 (.bin .mul 29 31) rfl rfl) (Graph.row wf s u 39 69 (.bin .add 19 68) rfl rfl) (Graph.row wf s u 40 70 (.bin .mul 30 69) rfl rfl) (Graph.row wf s u 41 71 (.bin .add 9 70) rfl rfl) (Graph.row wf s u 51 81 (.bin .add 19 29) rfl rfl) (by norm_num) rfl rfl rfl

theorem core38 (s9 s19 u9 x30 x31 x68 x69 x70 x71 x82 x83 y0 y1 y2 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex68 : x68 = (u9 * x31))
    (ex69 : x69 = (s19 + x68))
    (ex70 : x70 = (x30 * x69))
    (ex71 : x71 = (s9 + x70))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g38 : x82 ≤ s19 + ((0:ℕ):ℝ)/2^0)
    (g39 : s19 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (g58 : x82 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g59 : u9 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x71 - s9))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + s19 := by linear_combination g38 - ex82
    have h4 : (0:ℝ) ≤ 1024 + u9 := by linear_combination g58 - ex82
    have h6 : x68 = 1/2*u9 := by linear_combination ex68 + (u9)*ex31
    have h7 : x69 = s19 + 1/2*u9 := by linear_combination ex69 + h6
    have h8 : x70 = 1/1024*s19 + 1/2048*u9 := by linear_combination ex70 + (x69)*ex30 + (1/1024)*h7
    have h9 : x71 = 1/1024*s19 + s9 + 1/2048*u9 := by linear_combination ex71 + h8
    have h10 : y0 = 1/1024*s19 + 1/2048*u9 := by linear_combination ey0 + h9
    have h12 : y1 = -1/1024*s19 - 1/2048*u9 := by linear_combination (abs_no ey1 c0.le) - h10
    have h13 : (0:ℝ) ≤ 3/2 + 1/1024*s19 + 1/2048*u9 := by linear_combination 1/1024*h2 + 1/2048*h4
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14
  · have h3 : (0:ℝ) ≤ 1024 - s19 := by linear_combination g39 + ex83
    have h5 : (0:ℝ) ≤ 1024 - u9 := by linear_combination g59 + ex83
    have h6 : x68 = 1/2*u9 := by linear_combination ex68 + (u9)*ex31
    have h7 : x69 = s19 + 1/2*u9 := by linear_combination ex69 + h6
    have h8 : x70 = 1/1024*s19 + 1/2048*u9 := by linear_combination ex70 + (x69)*ex30 + (1/1024)*h7
    have h9 : x71 = 1/1024*s19 + s9 + 1/2048*u9 := by linear_combination ex71 + h8
    have h10 : y0 = 1/1024*s19 + 1/2048*u9 := by linear_combination ey0 + h9
    have h12 : y1 = 1/1024*s19 + 1/2048*u9 := by linear_combination (abs_yes ey1 c0) + h10
    have h13 : (0:ℝ) ≤ 3/2 - 1/1024*s19 - 1/2048*u9 := by linear_combination 1/1024*h3 + 1/2048*h5
    have h14 : y1 ≤ y2 := by linear_combination h13 + h12 - ey2
    exact h14

/-- position displacement bound 9 -/
def Fact38 (s u n : Nat → ℝ) : Prop := |((n 9) - (s 9))| ≤ (3/2:ℝ)

theorem fact38 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact38 s u (g.stepR u s) := by
  unfold Fact38
  rw [← (Graph.state wf s u 9 rfl)]
  exact core38 (g.valR s u 9) (g.valR s u 19) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 82) (g.valR s u 83) _ _ (3/2:ℝ) (Graph.row wf s u 0 30 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 1 31 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 38 68 (.bin .mul 29 31) rfl rfl) (Graph.row wf s u 39 69 (.bin .add 19 68) rfl rfl) (Graph.row wf s u 40 70 (.bin .mul 30 69) rfl rfl) (Graph.row wf s u 41 71 (.bin .add 9 70) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 38 ⟨.ge, 19, 82⟩ rfl) (h.get 39 ⟨.le, 19, 83⟩ rfl) (h.get 58 ⟨.ge, 29, 82⟩ rfl) (h.get 59 ⟨.le, 29, 83⟩ rfl) rfl rfl (by norm_num)

theorem core39 (s19 u9 x81 x82 x83 y0 y1 y2 : ℝ)
    (ex81 : x81 = (s19 + u9))
    (ex82 : x82 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex83 : x83 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g58 : x82 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g59 : u9 ≤ x83 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x81 - s19))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge y0 0 with c0 | c0
  · have h2 : (0:ℝ) ≤ 1024 + u9 := by linear_combination g58 - ex82
    have h4 : y0 = u9 := by linear_combination ey0 + ex81
    have h6 : y1 = -u9 := by linear_combination (abs_no ey1 c0.le) - h4
    have h7 : y1 ≤ y2 := by linear_combination h2 + h6 - ey2
    exact h7
  · have h3 : (0:ℝ) ≤ 1024 - u9 := by linear_combination g59 + ex83
    have h4 : y0 = u9 := by linear_combination ey0 + ex81
    have h6 : y1 = u9 := by linear_combination (abs_yes ey1 c0) + h4
    have h7 : y1 ≤ y2 := by linear_combination h3 + h6 - ey2
    exact h7

/-- velocity increment bound 9 -/
def Fact39 (s u n : Nat → ℝ) : Prop := |((n 19) - (s 19))| ≤ (1024:ℝ)

theorem fact39 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact39 s u (g.stepR u s) := by
  unfold Fact39
  rw [← (Graph.state wf s u 19 rfl)]
  exact core39 (g.valR s u 19) (g.valR s u 29) (g.valR s u 81) (g.valR s u 82) (g.valR s u 83) _ _ (1024:ℝ) (Graph.row wf s u 51 81 (.bin .add 19 29) rfl rfl) (Graph.row wf s u 52 82 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (Graph.row wf s u 53 83 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (h.get 58 ⟨.ge, 29, 82⟩ rfl) (h.get 59 ⟨.le, 29, 83⟩ rfl) rfl rfl (by norm_num)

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
    Fact39 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h, fact14 h, fact15 h, fact16 h, fact17 h, fact18 h, fact19 h, fact20 h, fact21 h, fact22 h, fact23 h, fact24 h, fact25 h, fact26 h, fact27 h, fact28 h, fact29 h, fact30 h, fact31 h, fact32 h, fact33 h, fact34 h, fact35 h, fact36 h, fact37 h, fact38 h, fact39 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 30 54])
def gStep : StepCert := ⟨100, gPlan, [(0, 526849, 62), (1, 526849, 62), (2, 526849, 62), (3, 526849, 62), (4, 526849, 62), (5, 526849, 62), (6, 526849, 62), (7, 526849, 62), (8, 526849, 62), (9, 526849, 62), (10, 524289, 61), (11, 524289, 61), (12, 524289, 61), (13, 524289, 61), (14, 524289, 61), (15, 524289, 61), (16, 524289, 61), (17, 524289, 61), (18, 524289, 61), (19, 524289, 61)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0), (44, 0, 0), (45, 0, 0), (46, 0, 0), (47, 0, 0), (48, 0, 0), (49, 0, 0), (50, 0, 0), (51, 0, 0), (52, 0, 0), (53, 0, 0), (54, 0, 0), (55, 0, 0), (56, 0, 0), (57, 0, 0), (58, 0, 0), (59, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61)], [], 1, [(526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (526849, 62), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61), (524289, 61)], []⟩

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
def stepSource : Source := ⟨20, 0, 10, [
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
    .state 19,
    .act 0,
    .act 1,
    .act 2,
    .act 3,
    .act 4,
    .act 5,
    .act 6,
    .act 7,
    .act 8,
    .act 9,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 20 31,
    .bin .add 10 32,
    .bin .mul 30 33,
    .bin .add 0 34,
    .bin .mul 21 31,
    .bin .add 11 36,
    .bin .mul 30 37,
    .bin .add 1 38,
    .bin .mul 22 31,
    .bin .add 12 40,
    .bin .mul 30 41,
    .bin .add 2 42,
    .bin .mul 23 31,
    .bin .add 13 44,
    .bin .mul 30 45,
    .bin .add 3 46,
    .bin .mul 24 31,
    .bin .add 14 48,
    .bin .mul 30 49,
    .bin .add 4 50,
    .bin .mul 25 31,
    .bin .add 15 52,
    .bin .mul 30 53,
    .bin .add 5 54,
    .bin .mul 26 31,
    .bin .add 16 56,
    .bin .mul 30 57,
    .bin .add 6 58,
    .bin .mul 27 31,
    .bin .add 17 60,
    .bin .mul 30 61,
    .bin .add 7 62,
    .bin .mul 28 31,
    .bin .add 18 64,
    .bin .mul 30 65,
    .bin .add 8 66,
    .bin .mul 29 31,
    .bin .add 19 68,
    .bin .mul 30 69,
    .bin .add 9 70,
    .bin .add 10 20,
    .bin .add 11 21,
    .bin .add 12 22,
    .bin .add 13 23,
    .bin .add 14 24,
    .bin .add 15 25,
    .bin .add 16 26,
    .bin .add 17 27,
    .bin .add 18 28,
    .bin .add 19 29,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4090000000000000 (1024) 1],
  [35, 39, 43, 47, 51, 55, 59, 63, 67, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81], [⟨.ge, 0, 82⟩, ⟨.le, 0, 83⟩, ⟨.ge, 1, 82⟩, ⟨.le, 1, 83⟩, ⟨.ge, 2, 82⟩, ⟨.le, 2, 83⟩, ⟨.ge, 3, 82⟩, ⟨.le, 3, 83⟩, ⟨.ge, 4, 82⟩, ⟨.le, 4, 83⟩, ⟨.ge, 5, 82⟩, ⟨.le, 5, 83⟩, ⟨.ge, 6, 82⟩, ⟨.le, 6, 83⟩, ⟨.ge, 7, 82⟩, ⟨.le, 7, 83⟩, ⟨.ge, 8, 82⟩, ⟨.le, 8, 83⟩, ⟨.ge, 9, 82⟩, ⟨.le, 9, 83⟩, ⟨.ge, 10, 82⟩, ⟨.le, 10, 83⟩, ⟨.ge, 11, 82⟩, ⟨.le, 11, 83⟩, ⟨.ge, 12, 82⟩, ⟨.le, 12, 83⟩, ⟨.ge, 13, 82⟩, ⟨.le, 13, 83⟩, ⟨.ge, 14, 82⟩, ⟨.le, 14, 83⟩, ⟨.ge, 15, 82⟩, ⟨.le, 15, 83⟩, ⟨.ge, 16, 82⟩, ⟨.le, 16, 83⟩, ⟨.ge, 17, 82⟩, ⟨.le, 17, 83⟩, ⟨.ge, 18, 82⟩, ⟨.le, 18, 83⟩, ⟨.ge, 19, 82⟩, ⟨.le, 19, 83⟩, ⟨.ge, 20, 82⟩, ⟨.le, 20, 83⟩, ⟨.ge, 21, 82⟩, ⟨.le, 21, 83⟩, ⟨.ge, 22, 82⟩, ⟨.le, 22, 83⟩, ⟨.ge, 23, 82⟩, ⟨.le, 23, 83⟩, ⟨.ge, 24, 82⟩, ⟨.le, 24, 83⟩, ⟨.ge, 25, 82⟩, ⟨.le, 25, 83⟩, ⟨.ge, 26, 82⟩, ⟨.le, 26, 83⟩, ⟨.ge, 27, 82⟩, ⟨.le, 27, 83⟩, ⟨.ge, 28, 82⟩, ⟨.le, 28, 83⟩, ⟨.ge, 29, 82⟩, ⟨.le, 29, 83⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
