import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨8, 11, [
    .bin .sub 8 11,
    .bin .sub 9 12,
    .bin .sub 10 13,
    .bin .mul 19 19,
    .bin .mul 20 20,
    .bin .add 22 23,
    .bin .mul 21 21,
    .bin .add 24 25,
    .una .sqrt 26,
    .lit 0x3e112e0be826d695 (4835703278458517) 4835703278458516698824704,
    .bin .add 17 18,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 29 30 31 30,
    .bin .sub 28 27,
    .ite .gt 33 30 31 30,
    .bin .sub 31 34,
    .bin .mul 32 35,
    .bin .max 33 30,
    .bin .add 27 37,
    .bin .mul 16 16,
    .una .rcp 39,
    .bin .mul 15 40,
    .bin .sub 27 14,
    .una .neg 42,
    .bin .mul 7 41,
    .bin .sub 43 44,
    .bin .add 29 41,
    .una .rcp 46,
    .bin .mul 45 47,
    .bin .mul 36 48,
    .una .rcp 38,
    .bin .mul 19 50,
    .bin .mul 49 51,
    .bin .mul 17 52,
    .bin .sub 31 36,
    .bin .mul 0 54,
    .bin .add 53 55,
    .bin .mul 20 50,
    .bin .mul 49 57,
    .bin .mul 17 58,
    .bin .mul 1 54,
    .bin .add 59 60,
    .bin .mul 21 50,
    .bin .mul 49 62,
    .bin .mul 17 63,
    .bin .mul 2 54,
    .bin .add 64 65,
    .una .neg 18,
    .bin .mul 52 67,
    .bin .mul 3 54,
    .bin .add 68 69,
    .bin .mul 58 67,
    .bin .mul 4 54,
    .bin .add 71 72,
    .bin .mul 63 67,
    .bin .mul 5 54,
    .bin .add 74 75,
    .bin .add 7 49,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3fc0000000000000 (1) 8],
  [56, 61, 66, 70, 73, 76, 36, 77], [⟨.ge, 0, 78⟩, ⟨.le, 0, 79⟩, ⟨.ge, 1, 78⟩, ⟨.le, 1, 79⟩, ⟨.ge, 2, 78⟩, ⟨.le, 2, 79⟩, ⟨.ge, 3, 78⟩, ⟨.le, 3, 79⟩, ⟨.ge, 4, 78⟩, ⟨.le, 4, 79⟩, ⟨.ge, 5, 78⟩, ⟨.le, 5, 79⟩, ⟨.ge, 7, 78⟩, ⟨.le, 7, 79⟩, ⟨.ge, 8, 80⟩, ⟨.le, 8, 81⟩, ⟨.ge, 9, 80⟩, ⟨.le, 9, 81⟩, ⟨.ge, 10, 80⟩, ⟨.le, 10, 81⟩, ⟨.ge, 11, 80⟩, ⟨.le, 11, 81⟩, ⟨.ge, 12, 80⟩, ⟨.le, 12, 81⟩, ⟨.ge, 13, 80⟩, ⟨.le, 13, 81⟩, ⟨.ge, 14, 30⟩, ⟨.le, 14, 82⟩, ⟨.ge, 15, 83⟩, ⟨.le, 15, 84⟩, ⟨.ge, 16, 85⟩, ⟨.le, 16, 86⟩, ⟨.ge, 17, 30⟩, ⟨.le, 17, 82⟩, ⟨.ge, 18, 30⟩, ⟨.le, 18, 82⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 171, 321, 50, [
  ⟨none, false, [
    .param32 9 0,
    .param32 8 1,
    .param64 1 2,
    .param64 2 3,
    .param64 4 5,
    .special 10 .ctaid,
    .special 11 .ntid,
    .special 12 .tid,
    .mad32 1 10 11 12,
    .setpR .ge 1 1 9], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 5 1,
    .madw 7 1 64 5,
    .ldF 313 7 0,
    .ldF 314 7 8,
    .ldF 315 7 16,
    .ldF 316 7 24,
    .ldF 317 7 32,
    .ldF 318 7 40,
    .ldF 319 7 48,
    .ldF 320 7 56,
    .cvta 17 2,
    .madw 19 1 88 17,
    .ldF 49 19 0,
    .ldF 50 19 8,
    .ldF 51 19 16,
    .ldF 52 19 24,
    .ldF 53 19 32,
    .ldF 54 19 40,
    .ldF 55 19 48,
    .ldF 56 19 56,
    .ldF 57 19 64,
    .ldF 58 19 72,
    .ldF 59 19 80,
    .bin .sub 60 49 52,
    .bin .sub 63 50 53,
    .bin .sub 66 51 54,
    .bin .mul 69 60 60,
    .bin .mul 72 63 63,
    .bin .add 75 69 72,
    .bin .mul 78 66 66,
    .bin .add 81 75 78,
    .una .sqrt 84 81,
    .bin .add 86 58 59,
    .immF 138 4607182418800017408,
    .immF 189 0,
    .sel .gt 89 86 189 138 189,
    .immF 95 4472406533629990549,
    .bin .sub 94 95 84,
    .sel .gt 97 94 189 138 189,
    .bin .sub 102 138 97,
    .bin .mul 105 89 102,
    .bin .max 108 94 189,
    .bin .add 111 84 108,
    .bin .mul 114 57 57,
    .una .rcp 117 114,
    .bin .mul 119 56 117,
    .bin .sub 122 84 55,
    .una .neg 125 122,
    .bin .add 127 86 119,
    .una .rcp 130 127,
    .una .rcp 132 111,
    .bin .mul 134 60 132,
    .bin .sub 137 138 105,
    .bin .mul 140 63 132,
    .bin .mul 143 66 132,
    .una .neg 146 59,
    .immF 169 13835058055282163712,
    .bit .ge 15 49 169,
    .imm32 170 1,
    .and32 16 170 15,
    .immF 171 4611686018427387904,
    .bit .le 19 49 171,
    .and32 20 16 19,
    .bit .ge 23 50 169,
    .and32 24 20 23,
    .bit .le 27 50 171,
    .and32 28 24 27,
    .bit .ge 31 51 169,
    .and32 32 28 31,
    .bit .le 35 51 171,
    .and32 36 32 35,
    .bit .ge 39 52 169,
    .and32 40 36 39,
    .bit .le 43 52 171,
    .and32 44 40 43,
    .bit .ge 47 53 169,
    .and32 48 44 47,
    .bit .le 51 53 171,
    .and32 52 48 51,
    .bit .ge 55 54 169,
    .and32 56 52 55,
    .bit .le 59 54 171,
    .and32 60 56 59,
    .bit .ge 63 55 189,
    .and32 64 60 63,
    .immF 191 4616189618054758400,
    .bit .le 67 55 191,
    .and32 68 64 67,
    .immF 177 4553139223271571456,
    .bit .ge 71 56 177,
    .and32 72 68 71,
    .immF 179 4580160821035794432,
    .bit .le 75 56 179,
    .and32 76 72 75,
    .immF 181 4575657221408423936,
    .bit .ge 79 57 181,
    .and32 80 76 79,
    .immF 183 4593671619917905920,
    .bit .le 83 57 183,
    .and32 84 80 83,
    .bit .ge 87 58 189,
    .and32 88 84 87,
    .bit .le 91 58 191,
    .and32 92 88 91,
    .bit .ge 95 59 189,
    .and32 96 92 95,
    .bit .le 99 59 191,
    .and32 100 96 99,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 170 1,
    .imm32 168 0,
    .movF 306 320,
    .movF 307 318,
    .movF 308 317,
    .movF 309 316,
    .movF 310 315,
    .movF 311 314,
    .movF 312 313], .next⟩,
  ⟨some 3, true, [
    .and32 106 170 100,
    .bin .mul 192 306 119,
    .bin .sub 195 125 192,
    .bin .mul 198 195 130,
    .bin .mul 201 105 198,
    .bin .mul 204 201 134,
    .bin .mul 207 58 204,
    .bin .mul 210 312 137,
    .bin .add 313 207 210,
    .bin .mul 216 201 140,
    .bin .mul 219 58 216,
    .bin .mul 222 311 137,
    .bin .add 314 219 222,
    .bin .mul 228 201 143,
    .bin .mul 231 58 228,
    .bin .mul 234 310 137,
    .bin .add 315 231 234,
    .bin .mul 240 204 146,
    .bin .mul 243 309 137,
    .bin .add 316 240 243,
    .bin .mul 249 216 146,
    .bin .mul 252 308 137,
    .bin .add 317 249 252,
    .bin .mul 258 228 146,
    .bin .mul 261 307 137,
    .bin .add 318 258 261,
    .bin .add 320 306 201,
    .immF 295 13844065254536904704,
    .bit .ge 109 312 295,
    .and32 110 106 109,
    .immF 297 4620693217682128896,
    .bit .le 113 312 297,
    .and32 114 110 113,
    .bit .ge 117 311 295,
    .and32 118 114 117,
    .bit .le 121 311 297,
    .and32 122 118 121,
    .bit .ge 125 310 295,
    .and32 126 122 125,
    .bit .le 129 310 297,
    .and32 130 126 129,
    .bit .ge 133 309 295,
    .and32 134 130 133,
    .bit .le 137 309 297,
    .and32 138 134 137,
    .bit .ge 141 308 295,
    .and32 142 138 141,
    .bit .le 145 308 297,
    .and32 146 142 145,
    .bit .ge 149 307 295,
    .and32 150 146 149,
    .bit .le 153 307 297,
    .and32 154 150 153,
    .bit .ge 157 306 295,
    .and32 158 154 157,
    .bit .le 161 306 297,
    .and32 170 158 161,
    .add32 168 168 1,
    .setpR .lt 3 168 8,
    .movF 306 320,
    .movF 307 318,
    .movF 308 317,
    .movF 309 316,
    .movF 310 315,
    .movF 311 314,
    .movF 312 313,
    .movF 319 105], .bra 3 3⟩,
  ⟨some 4, false, [
    .param64 49 4,
    .cvta 32 49,
    .madw 34 1 64 32,
    .cvta 36 4,
    .madw 38 1 4 36,
    .stF 34 0 313,
    .stF 34 8 314,
    .stF 34 16 315,
    .stF 34 24 316,
    .stF 34 32 317,
    .stF 34 40 318,
    .stF 34 48 319,
    .stF 34 56 320,
    .st32 38 0 170], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 50, 51, 54, 57, 62, 67, 78, 79, 80, 81, 82, 83, 84, 85, 86],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 0, 0, 32, 0, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 50, 51, 54, 57, 62, 67, 0, 14, 0, 0, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 0, 27, 0, 0, 28, 0, 0, 29, 0, 0, 30, 0, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 44, 45, 48, 49, 52, 53, 55, 56, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(306, (.val 7)), (119, (.val 41)), (125, (.val 43)), (130, (.val 47)), (105, (.val 36)), (134, (.val 51)), (58, (.val 17)), (312, (.val 0)), (137, (.val 54)), (140, (.val 57)), (311, (.val 1)), (143, (.val 62)), (310, (.val 2)), (146, (.val 67)), (309, (.val 3)), (308, (.val 4)), (307, (.val 5))], [(170, (.flg true 0)), (100, (.flg false 68719460352)), (168, (.ctr 0)), (8, .TT), (1, .env)], [(4, .flag, 0)]⟩,
  ⟨[(313, (.val 0)), (314, (.val 1)), (315, (.val 2)), (316, (.val 3)), (317, (.val 4)), (318, (.val 5)), (319, (.val 6)), (320, (.val 7))], [(1, .env), (170, (.flg true 0))], [(4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (x29 x30 x31 x32 x33 x34 x35 x36 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex32a : x30 < x29 → x32 = x31)
    (ex32b : x29 ≤ x30 → x32 = x30)
    (ex34a : x30 < x33 → x34 = x31)
    (ex34b : x33 ≤ x30 → x34 = x30)
    (ex35 : x35 = (x31 - x34))
    (ex36 : x36 = (x32 * x35))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - x36))
    (ey2 : y2 = (x36 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 = y3 := by
  rcases lt_or_ge x30 x33 with c0 | c0
  · have h23 : x34 = 1 := by linear_combination (ex34a c0) + ex31
    have h24 : x35 = 0 := by linear_combination ex35 + ex31 - h23
    have h25 : x36 = 0 := by linear_combination ex36 + (x32)*h24
    have h26 : y1 = 1 := by linear_combination ey1 + ey0 - h25
    have h27 : y2 = 0 := by linear_combination ey2 + (y1)*h25 + (0)*h26
    have h28 : y2 = y3 := by linear_combination h27 - ey3
    exact h28
  · rcases lt_or_ge x30 x29 with c1 | c1
    · have h24 : x32 = 1 := by linear_combination (ex32a c1) + ex31
      have h25 : x34 = 0 := by linear_combination (ex34b c0) + ex30
      have h26 : x35 = 1 := by linear_combination ex35 + ex31 - h25
      have h27 : x36 = 1 := by linear_combination ex36 + (x35)*h24 + (1)*h26
      have h28 : y1 = 0 := by linear_combination ey1 + ey0 - h27
      have h29 : y2 = 0 := by linear_combination ey2 + (y1)*h27 + (1)*h28
      have h30 : y2 = y3 := by linear_combination h29 - ey3
      exact h30
    · have h24 : x32 = 0 := by linear_combination (ex32b c1) + ex30
      have h25 : x34 = 0 := by linear_combination (ex34b c0) + ex30
      have h26 : x35 = 1 := by linear_combination ex35 + ex31 - h25
      have h27 : x36 = 0 := by linear_combination ex36 + (x35)*h24 + (0)*h26
      have h28 : y1 = 1 := by linear_combination ey1 + ey0 - h27
      have h29 : y2 = 0 := by linear_combination ey2 + (y1)*h27 + (0)*h28
      have h30 : y2 = y3 := by linear_combination h29 - ey3
      exact h30

/-- binary activity -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 6) * ((1:ℝ) - (n 6))) = (0:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (1:ℝ) _ _ (0:ℝ) (Graph.row wf s u 11 30 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 12 31 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 13 32 (.ite .gt 29 30 31 30) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 13 32 (.ite .gt 29 30 31 30) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 15 34 (.ite .gt 33 30 31 30) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 15 34 (.ite .gt 33 30 31 30) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 16 35 (.bin .sub 31 34) rfl rfl) (Graph.row wf s u 17 36 (.bin .mul 32 35) rfl rfl) (by norm_num) rfl rfl (by norm_num)

theorem core1 (s7 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 x32 x34 x35 x36 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x77 x83 x85 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 : ℝ)
    (ex19 : x19 = (u0 - u3))
    (ex20 : x20 = (u1 - u4))
    (ex21 : x21 = (u2 - u5))
    (ex22 : x22 = (x19 * x19))
    (ex23 : x23 = (x20 * x20))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (x21 * x21))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = √x26)
    (ex29 : x29 = (u9 + u10))
    (ex30 : x30 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = (x31 - x34))
    (ex36 : x36 = (x32 * x35))
    (ex39 : x39 = (u8 * u8))
    (ex40 : x40 = x39⁻¹)
    (ex41 : x41 = (u7 * x40))
    (ex42 : x42 = (x27 - u6))
    (ex43 : x43 = (-x42))
    (ex44 : x44 = (s7 * x41))
    (ex45 : x45 = (x43 - x44))
    (ex46 : x46 = (x29 + x41))
    (ex47 : x47 = x46⁻¹)
    (ex48 : x48 = (x45 * x47))
    (ex49 : x49 = (x36 * x48))
    (ex77 : x77 = (s7 + x49))
    (ex83 : x83 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (ex85 : x85 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (g28 : x83 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g30 : x85 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g32 : x30 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g34 : x30 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u3))
    (ey1 : y1 = (u1 - u4))
    (ey2 : y2 = (u2 - u5))
    (ey3 : y3 = (y0 * y0))
    (ey4 : y4 = (y1 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (y2 * y2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = √y7)
    (ey9 : y9 = (u9 + u10))
    (ey10 : y10 = (u8 * u8))
    (ey11 : y11 = (y8 - u6))
    (ey12 : y12 = (x77 - s7))
    (ey13 : y13 = (y10 * y11))
    (ey14 : y14 = (x77 * u7))
    (ey15 : y15 = (y13 + y14))
    (ey16 : y16 = (y9 * y10))
    (ey17 : y17 = (y12 * y16))
    (ey18 : y18 = (y15 + y17))
    (ey19 : y19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey20 : y20 = (y19 - x36))
    (ey21 : y21 = (s7 * u7))
    (ey22 : y22 = (y13 + y21))
    (ey23 : y23 = (y20 * y22))
    : y18 = y23 := by
  have h16 : (0:ℝ) ≤ -1/4096 + u7 := by linear_combination g28 - ex83
  have h18 : (0:ℝ) ≤ -1/128 + u8 := by linear_combination g30 - ex85
  have h20 : (0:ℝ) ≤ u9 := by linear_combination g32 - ex30
  have h22 : (0:ℝ) ≤ u10 := by linear_combination g34 - ex30
  have h24 : x22 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex22 + (x19)*ex19 + (u0 - u3)*ex19
  have h25 : x23 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex23 + (x20)*ex20 + (u1 - u4)*ex20
  have h26 : x24 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + h24 + h25
  have h27 : x25 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex25 + (x21)*ex21 + (u2 - u5)*ex21
  have h28 : x26 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + h26 + h27
  have h42 : x43 = u6 - x27 := by linear_combination ex43 - ex42
  have h43 : x44 = s7*u7*x40 := by linear_combination ex44 + (s7)*ex41
  have h44 : x45 = -s7*u7*x40 + u6 - x27 := by linear_combination ex45 + h42 - h43
  have h45 : x46 = u10 + u7*x40 + u9 := by linear_combination ex46 + ex29 + ex41
  have h46 : x48 = -s7*u7*x40*x47 + u6*x47 - x27*x47 := by linear_combination ex48 + (x47)*h44
  have h47 : x35 = 1 - x34 := by linear_combination ex35 + ex31
  have h48 : x36 = x32 - x32*x34 := by linear_combination ex36 + (x32)*h47
  have h49 : x49 = s7*u7*x32*x34*x40*x47 - s7*u7*x32*x40*x47 - u6*x32*x34*x47 + u6*x32*x47 + x27*x32*x34*x47 - x27*x32*x47 := by linear_combination ex49 + (x48)*h48 + (x32 - x32*x34)*h46
  have h50 : x77 = s7 + s7*u7*x32*x34*x40*x47 - s7*u7*x32*x40*x47 - u6*x32*x34*x47 + u6*x32*x47 + x27*x32*x34*x47 - x27*x32*x47 := by linear_combination ex77 + h49
  have h51 : y3 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey3 + (y0)*ey0 + (u0 - u3)*ey0
  have h52 : y4 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey4 + (y1)*ey1 + (u1 - u4)*ey1
  have h53 : y5 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey5 + h51 + h52
  have h54 : y6 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey6 + (y2)*ey2 + (u2 - u5)*ey2
  have h55 : y7 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey7 + h53 + h54
  have h56 : y7 = x26 := by linear_combination h55 - h28
  have h57 : y8 = x27 := ey8.trans ((congrArg Real.sqrt h56).trans ex27.symm)
  have h58 : y11 = -u6 + x27 := by linear_combination ey11 + h57
  have h59 : y13 = -u6*u8^(2:ℕ) + u8^(2:ℕ)*x27 := by linear_combination ey13 + (y11)*ey10 + (u8^(2:ℕ))*h58
  have h60 : y14 = s7*u7 + s7*u7^(2:ℕ)*x32*x34*x40*x47 - s7*u7^(2:ℕ)*x32*x40*x47 - u6*u7*x32*x34*x47 + u6*u7*x32*x47 + u7*x27*x32*x34*x47 - u7*x27*x32*x47 := by linear_combination ey14 + (u7)*h50
  have h61 : y15 = s7*u7 + s7*u7^(2:ℕ)*x32*x34*x40*x47 - s7*u7^(2:ℕ)*x32*x40*x47 - u6*u7*x32*x34*x47 + u6*u7*x32*x47 - u6*u8^(2:ℕ) + u7*x27*x32*x34*x47 - u7*x27*x32*x47 + u8^(2:ℕ)*x27 := by linear_combination ey15 + h59 + h60
  have h62 : y16 = u10*u8^(2:ℕ) + u8^(2:ℕ)*u9 := by linear_combination ey16 + (y10)*ey9 + (u10 + u9)*ey10
  have h63 : y12 = s7*u7*x32*x34*x40*x47 - s7*u7*x32*x40*x47 - u6*x32*x34*x47 + u6*x32*x47 + x27*x32*x34*x47 - x27*x32*x47 := by linear_combination ey12 + h50
  have h64 : y17 = s7*u10*u7*u8^(2:ℕ)*x32*x34*x40*x47 - s7*u10*u7*u8^(2:ℕ)*x32*x40*x47 + s7*u7*u8^(2:ℕ)*u9*x32*x34*x40*x47 - s7*u7*u8^(2:ℕ)*u9*x32*x40*x47 - u10*u6*u8^(2:ℕ)*x32*x34*x47 + u10*u6*u8^(2:ℕ)*x32*x47 + u10*u8^(2:ℕ)*x27*x32*x34*x47 - u10*u8^(2:ℕ)*x27*x32*x47 - u6*u8^(2:ℕ)*u9*x32*x34*x47 + u6*u8^(2:ℕ)*u9*x32*x47 + u8^(2:ℕ)*u9*x27*x32*x34*x47 - u8^(2:ℕ)*u9*x27*x32*x47 := by linear_combination ey17 + (y16)*h63 + (s7*u7*x32*x34*x40*x47 - s7*u7*x32*x40*x47 - u6*x32*x34*x47 + u6*x32*x47 + x27*x32*x34*x47 - x27*x32*x47)*h62
  have h65 : y20 = 1 - x32 + x32*x34 := by linear_combination ey20 + ey19 - h48
  have h66 : y22 = s7*u7 - u6*u8^(2:ℕ) + u8^(2:ℕ)*x27 := by linear_combination ey22 + h59 + ey21
  have h67 : y18 = s7*u10*u7*u8^(2:ℕ)*x32*x34*x40*x47 - s7*u10*u7*u8^(2:ℕ)*x32*x40*x47 + s7*u7 + s7*u7*u8^(2:ℕ)*u9*x32*x34*x40*x47 - s7*u7*u8^(2:ℕ)*u9*x32*x40*x47 + s7*u7^(2:ℕ)*x32*x34*x40*x47 - s7*u7^(2:ℕ)*x32*x40*x47 - u10*u6*u8^(2:ℕ)*x32*x34*x47 + u10*u6*u8^(2:ℕ)*x32*x47 + u10*u8^(2:ℕ)*x27*x32*x34*x47 - u10*u8^(2:ℕ)*x27*x32*x47 - u6*u7*x32*x34*x47 + u6*u7*x32*x47 - u6*u8^(2:ℕ) - u6*u8^(2:ℕ)*u9*x32*x34*x47 + u6*u8^(2:ℕ)*u9*x32*x47 + u7*x27*x32*x34*x47 - u7*x27*x32*x47 + u8^(2:ℕ)*u9*x27*x32*x34*x47 - u8^(2:ℕ)*u9*x27*x32*x47 + u8^(2:ℕ)*x27 := by linear_combination ey18 + h61 + h64
  have h68 : y23 = s7*u7 - s7*u7*x32 + s7*u7*x32*x34 - u6*u8^(2:ℕ) + u6*u8^(2:ℕ)*x32 - u6*u8^(2:ℕ)*x32*x34 + u8^(2:ℕ)*x27 - u8^(2:ℕ)*x27*x32 + u8^(2:ℕ)*x27*x32*x34 := by linear_combination ey23 + (y22)*h65 + (1 - x32 + x32*x34)*h66
  have h69 : (0:ℝ) ≤ x29 := by linear_combination h20 + h22 - ex29
  have h71 : (0:ℝ) < u7 := by linear_combination h16
  have h72 : (0:ℝ) < u8 := by linear_combination h18
  have h73 : (0:ℝ) < x39 := by linear_combination (mul_pos h72 h72) - ex39
  have h74 : (0:ℝ) < x40 := rcp_pos ex40 h73
  have h75 : (0:ℝ) < x41 := by linear_combination (mul_pos h71 h74) - ex41
  have h76 : (0:ℝ) < x46 := by linear_combination h69 + h75 - ex46
  have h77 : (0:ℝ) < u10 + u7*x40 + u9 := by linear_combination h76 + h45
  have h78 : (u10 + u7*x40 + u9)*x47 = 1 := by linear_combination (rcp_rel ex47 h76.ne') + (-x47)*h45
  have h79 : (0:ℝ) < u8^(2:ℕ) := by linear_combination h73 + ex39
  have h80 : (u8^(2:ℕ))*x40 = 1 := by linear_combination (rcp_rel ex40 h73.ne') + (-x40)*ex39
  have h81 : u8^(2:ℕ)*x27*x40 - x27 = 0 := zero_of_mul (pow_pos h79 1).ne' (by linear_combination ((u8^(2:ℕ)*x27)*(u8^(2:ℕ))^(0:ℕ)*(((u8^(2:ℕ))*x40)^(0:ℕ)))*h80)
  have h82 : -u7*u8^(2:ℕ)*x27*x40 + u7*x27 = 0 := by linear_combination (-u7)*h81
  have h83 : u10*u8^(2:ℕ)*x27*x47 + u7*x27*x47 + u8^(2:ℕ)*u9*x27*x47 - u8^(2:ℕ)*x27 = 0 := zero_of_mul (pow_pos h77 1).ne' (by linear_combination h82 + ((u10*u8^(2:ℕ)*x27 + u7*x27 + u8^(2:ℕ)*u9*x27)*(u10 + u7*x40 + u9)^(0:ℕ)*(((u10 + u7*x40 + u9)*x47)^(0:ℕ)))*h78)
  have h84 : 1 - u8^(2:ℕ)*x40 = 0 := zero_of_mul (pow_pos h79 1).ne' (by linear_combination ((-u8^(2:ℕ))*(u8^(2:ℕ))^(0:ℕ)*(((u8^(2:ℕ))*x40)^(0:ℕ)))*h80)
  have h85 : u7 - u7*u8^(2:ℕ)*x40 = 0 := by linear_combination (u7)*h84
  have h86 : u10*u8^(2:ℕ)*x47 + u7*x47 - u8^(2:ℕ) + u8^(2:ℕ)*u9*x47 = 0 := zero_of_mul (pow_pos h77 1).ne' (by linear_combination h85 + ((u10*u8^(2:ℕ) + u7 + u8^(2:ℕ)*u9)*(u10 + u7*x40 + u9)^(0:ℕ)*(((u10 + u7*x40 + u9)*x47)^(0:ℕ)))*h78)
  have h87 : -u10*u7 + u10*u7*u8^(2:ℕ)*x40 + u7*u8^(2:ℕ)*u9*x40 - u7*u9 = 0 := by linear_combination (-u10*u7 - u7*u9)*h84
  have h88 : u10*u7*u8^(2:ℕ)*x40*x47 - u7 + u7*u8^(2:ℕ)*u9*x40*x47 + u7^(2:ℕ)*x40*x47 = 0 := zero_of_mul (pow_pos h77 1).ne' (by linear_combination h87 + ((u10*u7*u8^(2:ℕ)*x40 + u7*u8^(2:ℕ)*u9*x40 + u7^(2:ℕ)*x40)*(u10 + u7*x40 + u9)^(0:ℕ)*(((u10 + u7*x40 + u9)*x47)^(0:ℕ)))*h78)
  have h89 : s7*u10*u7*u8^(2:ℕ)*x32*x34*x40*x47 - s7*u10*u7*u8^(2:ℕ)*x32*x40*x47 + s7*u7*u8^(2:ℕ)*u9*x32*x34*x40*x47 - s7*u7*u8^(2:ℕ)*u9*x32*x40*x47 + s7*u7*x32 - s7*u7*x32*x34 + s7*u7^(2:ℕ)*x32*x34*x40*x47 - s7*u7^(2:ℕ)*x32*x40*x47 - u10*u6*u8^(2:ℕ)*x32*x34*x47 + u10*u6*u8^(2:ℕ)*x32*x47 + u10*u8^(2:ℕ)*x27*x32*x34*x47 - u10*u8^(2:ℕ)*x27*x32*x47 - u6*u7*x32*x34*x47 + u6*u7*x32*x47 - u6*u8^(2:ℕ)*u9*x32*x34*x47 + u6*u8^(2:ℕ)*u9*x32*x47 - u6*u8^(2:ℕ)*x32 + u6*u8^(2:ℕ)*x32*x34 + u7*x27*x32*x34*x47 - u7*x27*x32*x47 + u8^(2:ℕ)*u9*x27*x32*x34*x47 - u8^(2:ℕ)*u9*x27*x32*x47 + u8^(2:ℕ)*x27*x32 - u8^(2:ℕ)*x27*x32*x34 = 0 := by linear_combination (-x32 + x32*x34)*h83 + (u6*x32 - u6*x32*x34)*h86 + (-s7*x32 + s7*x32*x34)*h88
  have h90 : y18 = y23 := by linear_combination h67 - h68 + h89
  exact h90

/-- scaled multiplier balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((((u 8) * (u 8)) * (√(((((u 0) - (u 3)) * ((u 0) - (u 3))) + (((u 1) - (u 4)) * ((u 1) - (u 4)))) + (((u 2) - (u 5)) * ((u 2) - (u 5)))) - (u 6))) + ((n 7) * (u 7))) + (((n 7) - (s 7)) * (((u 9) + (u 10)) * ((u 8) * (u 8))))) = (((1:ℝ) - (n 6)) * ((((u 8) * (u 8)) * (√(((((u 0) - (u 3)) * ((u 0) - (u 3))) + (((u 1) - (u 4)) * ((u 1) - (u 4)))) + (((u 2) - (u 5)) * ((u 2) - (u 5)))) - (u 6))) + ((s 7) * (u 7))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 8 16 rfl rfl), ← (Graph.input wf s u 0 8 rfl rfl), ← (Graph.input wf s u 3 11 rfl rfl), ← (Graph.input wf s u 1 9 rfl rfl), ← (Graph.input wf s u 4 12 rfl rfl), ← (Graph.input wf s u 2 10 rfl rfl), ← (Graph.input wf s u 5 13 rfl rfl), ← (Graph.input wf s u 6 14 rfl rfl), ← (Graph.input wf s u 7 15 rfl rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.input wf s u 9 17 rfl rfl), ← (Graph.input wf s u 10 18 rfl rfl)]
  exact core1 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 77) (g.valR s u 83) (g.valR s u 85) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (1:ℝ) _ _ _ _ (Graph.row wf s u 0 19 (.bin .sub 8 11) rfl rfl) (Graph.row wf s u 1 20 (.bin .sub 9 12) rfl rfl) (Graph.row wf s u 2 21 (.bin .sub 10 13) rfl rfl) (Graph.row wf s u 3 22 (.bin .mul 19 19) rfl rfl) (Graph.row wf s u 4 23 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 5 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 6 25 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 7 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 8 27 (.una .sqrt 26) rfl rfl) (Graph.row wf s u 10 29 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 11 30 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 12 31 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 16 35 (.bin .sub 31 34) rfl rfl) (Graph.row wf s u 17 36 (.bin .mul 32 35) rfl rfl) (Graph.row wf s u 20 39 (.bin .mul 16 16) rfl rfl) (Graph.row wf s u 21 40 (.una .rcp 39) rfl rfl) (Graph.row wf s u 22 41 (.bin .mul 15 40) rfl rfl) (Graph.row wf s u 23 42 (.bin .sub 27 14) rfl rfl) (Graph.row wf s u 24 43 (.una .neg 42) rfl rfl) (Graph.row wf s u 25 44 (.bin .mul 7 41) rfl rfl) (Graph.row wf s u 26 45 (.bin .sub 43 44) rfl rfl) (Graph.row wf s u 27 46 (.bin .add 29 41) rfl rfl) (Graph.row wf s u 28 47 (.una .rcp 46) rfl rfl) (Graph.row wf s u 29 48 (.bin .mul 45 47) rfl rfl) (Graph.row wf s u 30 49 (.bin .mul 36 48) rfl rfl) (Graph.row wf s u 58 77 (.bin .add 7 49) rfl rfl) (Graph.row wf s u 64 83 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (Graph.row wf s u 66 85 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (h.get 28 ⟨.ge, 15, 83⟩ rfl) (h.get 30 ⟨.ge, 16, 85⟩ rfl) (h.get 32 ⟨.ge, 17, 30⟩ rfl) (h.get 34 ⟨.ge, 18, 30⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core2 (s7 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 x32 x33 x34 x35 x36 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x77 x83 x85 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 : ℝ)
    (ex19 : x19 = (u0 - u3))
    (ex20 : x20 = (u1 - u4))
    (ex21 : x21 = (u2 - u5))
    (ex22 : x22 = (x19 * x19))
    (ex23 : x23 = (x20 * x20))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (x21 * x21))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = √x26)
    (ex29 : x29 = (u9 + u10))
    (ex30 : x30 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex32a : x30 < x29 → x32 = x31)
    (ex32b : x29 ≤ x30 → x32 = x30)
    (ex34a : x30 < x33 → x34 = x31)
    (ex34b : x33 ≤ x30 → x34 = x30)
    (ex35 : x35 = (x31 - x34))
    (ex36 : x36 = (x32 * x35))
    (ex39 : x39 = (u8 * u8))
    (ex40 : x40 = x39⁻¹)
    (ex41 : x41 = (u7 * x40))
    (ex42 : x42 = (x27 - u6))
    (ex43 : x43 = (-x42))
    (ex44 : x44 = (s7 * x41))
    (ex45 : x45 = (x43 - x44))
    (ex46 : x46 = (x29 + x41))
    (ex47 : x47 = x46⁻¹)
    (ex48 : x48 = (x45 * x47))
    (ex49 : x49 = (x36 * x48))
    (ex77 : x77 = (s7 + x49))
    (ex83 : x83 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (ex85 : x85 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (g28 : x83 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g30 : x85 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g32 : x30 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g34 : x30 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u3))
    (ey1 : y1 = (u1 - u4))
    (ey2 : y2 = (u2 - u5))
    (ey3 : y3 = (y0 * y0))
    (ey4 : y4 = (y1 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (y2 * y2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = √y7)
    (ey9 : y9 = (u8 * u8))
    (ey10 : y10 = (y8 - u6))
    (ey11 : y11 = (y9 * y10))
    (ey12 : y12 = (x77 * u7))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (y13 * y13))
    (ey15 : y15 = (s7 * u7))
    (ey16 : y16 = (y11 + y15))
    (ey17 : y17 = (y16 * y16))
    : y14 ≤ y17 := by
  have bd0 : y11 = x39 * x42 := by simp only [ey11, ey10, ey9, ey8, ey7, ey6, ey5, ey4, ey3, ey2, ey1, ey0, ex42, ex39, ex27, ex26, ex25, ex24, ex23, ex22, ex21, ex20, ex19] <;> ring
  have bd1 : x32 = 0 ∨ x32 = 1 := Or.elim (lt_or_ge x30 x29) (fun h => Or.inr ((ex32a h).trans (by norm_num [ex31]))) (fun h => Or.inl ((ex32b h).trans (by norm_num [ex30])))
  have bd2 : x34 = 0 ∨ x34 = 1 := Or.elim (lt_or_ge x30 x33) (fun h => Or.inr ((ex34a h).trans (by norm_num [ex31]))) (fun h => Or.inl ((ex34b h).trans (by norm_num [ex30])))
  have bd3 : x35 = 0 ∨ x35 = 1 := by rcases bd2 with h|h <;> norm_num [ex35, ex31, h]
  have bd4 : x36 = 0 ∨ x36 = 1 := by rcases bd1 with h|h <;> rcases bd3 with k|k <;> norm_num [ex36, h, k]
  have bd5 : (1/4096:ℝ) ≤ u7 := by linear_combination g28 - ex83
  have bd6 : 0 ≤ (1/4096:ℝ) := by norm_num
  have bd7 : 0 ≤ u7 := bd6.trans bd5
  have bd8 : (0:ℝ) ≤ u9 := by linear_combination g32 - ex30
  have bd9 : (0:ℝ) ≤ u10 := by linear_combination g34 - ex30
  have bd10 : 0 ≤ x29 := (add_nonneg bd8 bd9).trans_eq ex29.symm
  have bd11 : (1/128:ℝ) ≤ u8 := by linear_combination g30 - ex85
  have bd12 : 0 ≤ (1/128:ℝ) := by norm_num
  have bd13 : 0 ≤ u8 := bd12.trans bd11
  have bd14 : (1/16384:ℝ) = (1/128:ℝ) * (1/128:ℝ) := by norm_num
  have bd15 : (1/16384:ℝ) ≤ x39 := bd14.trans_le ((mul_le_mul bd11 bd11 bd12 bd13).trans_eq ex39.symm)
  have bd16 : 0 < (1/16384:ℝ) := by norm_num
  have bd17 : 0 < x39 := lt_of_lt_of_le bd16 bd15
  have bd18 : (0:ℝ) = (0:ℝ) + (0:ℝ) := by norm_num
  have bd19 : (0:ℝ) ≤ x29 := bd18.trans_le ((add_le_add bd8 bd9).trans_eq ex29.symm)
  have bd20 : 0 ≤ (1/16384:ℝ) := by norm_num
  have bd21 : 0 ≤ x39 := bd20.trans bd15
  have bd22 : 0 ≤ x40 := by rw [ex40]; exact inv_nonneg.mpr bd21
  have bd23 : 0 ≤ (0:ℝ) := by norm_num
  have bd24 : (0:ℝ) = (1/4096:ℝ) * (0:ℝ) := by norm_num
  have bd25 : (0:ℝ) ≤ x41 := bd24.trans_le ((mul_le_mul bd5 bd22 bd23 bd7).trans_eq ex41.symm)
  have bd26 : (0:ℝ) ≤ x46 := bd18.trans_le ((add_le_add bd19 bd25).trans_eq ex46.symm)
  have bd27 : 0 < (1/4096:ℝ) := by norm_num
  have bd28 : 0 < u7 := lt_of_lt_of_le bd27 bd5
  have bd29 : 0 < x41 := by rw [ex41, ex40]; exact mul_pos bd28 (inv_pos.mpr bd17)
  have bd30 : 0 < x46 := by rw [ex46]; exact add_pos_of_nonneg_of_pos bd10 bd29
  have bd31 : x39 * x41 = u7 := by rw [ex41, ex40]; field_simp [bd17.ne'] <;> ring
  have bd32 : x46 * x39 = u7 + x29 * x39 := by rw [ex46]; linear_combination bd31
  have bd33 : y13 = y16 + u7 * x49 := by norm_num [ey16, ey15, ey13, ey12, ex77] <;> ring
  have bd34 : x39 * x45 = -y16 := by rw [ex45, ex43, ex44, ey16, ey15, bd0]; linear_combination -s7 * bd31
  rw [ey14, ey17]
  rcases bd4 with off | on
  · have hz : x49 = 0 := by rw [ex49, off]; ring
    simp [bd33, hz]
  · have solve : x46 * x49 = x45 := by
      rw [ex49, on, ex48, ex47]; field_simp [bd30.ne'] <;> ring
    have prior : y16 = -((u7 + x29 * x39) * x49) := by
      rw [← bd32, mul_right_comm x46 x39 x49, solve, mul_comm x45 x39, bd34, neg_neg]
    have post : y13 = -(x39 * x29 * x49) := by rw [bd33, prior]; ring
    rw [post, prior]
    have hw := mul_nonneg bd17.le bd10
    have hh := mul_nonneg (mul_nonneg bd7 (add_nonneg bd7 (add_nonneg hw hw))) (sq_nonneg x49)
    linear_combination hh

/-- squared residual at fixed positions -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((((u 8) * (u 8)) * (√(((((u 0) - (u 3)) * ((u 0) - (u 3))) + (((u 1) - (u 4)) * ((u 1) - (u 4)))) + (((u 2) - (u 5)) * ((u 2) - (u 5)))) - (u 6))) + ((n 7) * (u 7))) * ((((u 8) * (u 8)) * (√(((((u 0) - (u 3)) * ((u 0) - (u 3))) + (((u 1) - (u 4)) * ((u 1) - (u 4)))) + (((u 2) - (u 5)) * ((u 2) - (u 5)))) - (u 6))) + ((n 7) * (u 7)))) ≤ (((((u 8) * (u 8)) * (√(((((u 0) - (u 3)) * ((u 0) - (u 3))) + (((u 1) - (u 4)) * ((u 1) - (u 4)))) + (((u 2) - (u 5)) * ((u 2) - (u 5)))) - (u 6))) + ((s 7) * (u 7))) * ((((u 8) * (u 8)) * (√(((((u 0) - (u 3)) * ((u 0) - (u 3))) + (((u 1) - (u 4)) * ((u 1) - (u 4)))) + (((u 2) - (u 5)) * ((u 2) - (u 5)))) - (u 6))) + ((s 7) * (u 7))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 8 16 rfl rfl), ← (Graph.input wf s u 0 8 rfl rfl), ← (Graph.input wf s u 3 11 rfl rfl), ← (Graph.input wf s u 1 9 rfl rfl), ← (Graph.input wf s u 4 12 rfl rfl), ← (Graph.input wf s u 2 10 rfl rfl), ← (Graph.input wf s u 5 13 rfl rfl), ← (Graph.input wf s u 6 14 rfl rfl), ← (Graph.input wf s u 7 15 rfl rfl), ← (Graph.state wf s u 7 rfl)]
  exact core2 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 77) (g.valR s u 83) (g.valR s u 85) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 19 (.bin .sub 8 11) rfl rfl) (Graph.row wf s u 1 20 (.bin .sub 9 12) rfl rfl) (Graph.row wf s u 2 21 (.bin .sub 10 13) rfl rfl) (Graph.row wf s u 3 22 (.bin .mul 19 19) rfl rfl) (Graph.row wf s u 4 23 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 5 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 6 25 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 7 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 8 27 (.una .sqrt 26) rfl rfl) (Graph.row wf s u 10 29 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 11 30 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 12 31 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 13 32 (.ite .gt 29 30 31 30) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 13 32 (.ite .gt 29 30 31 30) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 15 34 (.ite .gt 33 30 31 30) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 15 34 (.ite .gt 33 30 31 30) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 16 35 (.bin .sub 31 34) rfl rfl) (Graph.row wf s u 17 36 (.bin .mul 32 35) rfl rfl) (Graph.row wf s u 20 39 (.bin .mul 16 16) rfl rfl) (Graph.row wf s u 21 40 (.una .rcp 39) rfl rfl) (Graph.row wf s u 22 41 (.bin .mul 15 40) rfl rfl) (Graph.row wf s u 23 42 (.bin .sub 27 14) rfl rfl) (Graph.row wf s u 24 43 (.una .neg 42) rfl rfl) (Graph.row wf s u 25 44 (.bin .mul 7 41) rfl rfl) (Graph.row wf s u 26 45 (.bin .sub 43 44) rfl rfl) (Graph.row wf s u 27 46 (.bin .add 29 41) rfl rfl) (Graph.row wf s u 28 47 (.una .rcp 46) rfl rfl) (Graph.row wf s u 29 48 (.bin .mul 45 47) rfl rfl) (Graph.row wf s u 30 49 (.bin .mul 36 48) rfl rfl) (Graph.row wf s u 58 77 (.bin .add 7 49) rfl rfl) (Graph.row wf s u 64 83 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (Graph.row wf s u 66 85 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (h.get 28 ⟨.ge, 15, 83⟩ rfl) (h.get 30 ⟨.ge, 16, 85⟩ rfl) (h.get 32 ⟨.ge, 17, 30⟩ rfl) (h.get 34 ⟨.ge, 18, 30⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s0 s1 s2 s3 s4 s5 s7 u0 u1 u2 u3 u4 u5 u6 u7 u9 u10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x30 x31 x32 x33 x34 x35 x36 x37 x38 x40 x41 x42 x43 x44 x45 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 : ℝ)
    (ex19 : x19 = (u0 - u3))
    (ex20 : x20 = (u1 - u4))
    (ex21 : x21 = (u2 - u5))
    (ex22 : x22 = (x19 * x19))
    (ex23 : x23 = (x20 * x20))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (x21 * x21))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = √x26)
    (ex28 : x28 = ((4835703278458517:ℤ):ℝ)/((4835703278458516698824704:ℕ):ℝ))
    (ex30 : x30 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = (x28 - x27))
    (ex34a : x30 < x33 → x34 = x31)
    (ex34b : x33 ≤ x30 → x34 = x30)
    (ex35 : x35 = (x31 - x34))
    (ex36 : x36 = (x32 * x35))
    (ex37 : x37 = (max x33 x30))
    (ex38 : x38 = (x27 + x37))
    (ex41 : x41 = (u7 * x40))
    (ex42 : x42 = (x27 - u6))
    (ex43 : x43 = (-x42))
    (ex44 : x44 = (s7 * x41))
    (ex45 : x45 = (x43 - x44))
    (ex48 : x48 = (x45 * x47))
    (ex49 : x49 = (x36 * x48))
    (ex50 : x50 = x38⁻¹)
    (ex51 : x51 = (x19 * x50))
    (ex52 : x52 = (x49 * x51))
    (ex53 : x53 = (u9 * x52))
    (ex54 : x54 = (x31 - x36))
    (ex55 : x55 = (s0 * x54))
    (ex56 : x56 = (x53 + x55))
    (ex57 : x57 = (x20 * x50))
    (ex58 : x58 = (x49 * x57))
    (ex59 : x59 = (u9 * x58))
    (ex60 : x60 = (s1 * x54))
    (ex61 : x61 = (x59 + x60))
    (ex62 : x62 = (x21 * x50))
    (ex63 : x63 = (x49 * x62))
    (ex64 : x64 = (u9 * x63))
    (ex65 : x65 = (s2 * x54))
    (ex66 : x66 = (x64 + x65))
    (ex67 : x67 = (-u10))
    (ex68 : x68 = (x52 * x67))
    (ex69 : x69 = (s3 * x54))
    (ex70 : x70 = (x68 + x69))
    (ex71 : x71 = (x58 * x67))
    (ex72 : x72 = (s4 * x54))
    (ex73 : x73 = (x71 + x72))
    (ex74 : x74 = (x63 * x67))
    (ex75 : x75 = (s5 * x54))
    (ex76 : x76 = (x74 + x75))
    (ex77 : x77 = (s7 + x49))
    (ey0 : y0 = (u0 - u3))
    (ey1 : y1 = (u1 - u4))
    (ey2 : y2 = (u2 - u5))
    (ey3 : y3 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y3 - x36))
    (ey5 : y5 = (s0 * y4))
    (ey6 : y6 = (x56 - y5))
    (ey7 : y7 = (s1 * y4))
    (ey8 : y8 = (x61 - y7))
    (ey9 : y9 = (s2 * y4))
    (ey10 : y10 = (x66 - y9))
    (ey11 : y11 = (s3 * y4))
    (ey12 : y12 = (x70 - y11))
    (ey13 : y13 = (s4 * y4))
    (ey14 : y14 = (x73 - y13))
    (ey15 : y15 = (s5 * y4))
    (ey16 : y16 = (x76 - y15))
    (ey17 : y17 = (y6 - y12))
    (ey18 : y18 = (y8 - y14))
    (ey19 : y19 = (y10 - y16))
    (ey20 : y20 = (y0 * y17))
    (ey21 : y21 = (y1 * y18))
    (ey22 : y22 = (y20 + y21))
    (ey23 : y23 = (y2 * y19))
    (ey24 : y24 = (y22 + y23))
    (ey25 : y25 = (y0 * y0))
    (ey26 : y26 = (y1 * y1))
    (ey27 : y27 = (y25 + y26))
    (ey28 : y28 = (y2 * y2))
    (ey29 : y29 = (y27 + y28))
    (ey30 : y30 = √y29)
    (ey31 : y31 = (u9 + u10))
    (ey32 : y32 = (x77 - s7))
    (ey33 : y33 = (y30 * y31))
    (ey34 : y34 = (y32 * y33))
    : y24 = y34 := by
  rcases lt_or_ge x33 x30 with c0 | c0
  · have h36 : x22 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex22 + (x19)*ex19 + (u0 - u3)*ex19
    have h37 : x23 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex23 + (x20)*ex20 + (u1 - u4)*ex20
    have h38 : x24 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + h36 + h37
    have h39 : x25 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex25 + (x21)*ex21 + (u2 - u5)*ex21
    have h40 : x26 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + h38 + h39
    have h41 : x33 = 4835703278458517/4835703278458516698824704 - x27 := by linear_combination ex33 + ex28
    have h42 : (0:ℝ) < -4835703278458517/4835703278458516698824704 + x27 := by linear_combination c0 - h41 + ex30
    have h43 : x37 = 0 := by linear_combination (max_no ex37 c0.le) + ex30
    have h44 : x38 = x27 := by linear_combination ex38 + h43
    have h46 : x34 = 0 := by linear_combination (ex34b c0.le) + ex30
    have h47 : x35 = 1 := by linear_combination ex35 + ex31 - h46
    have h48 : x36 = x32 := by linear_combination ex36 + (x32)*h47
    have h49 : x43 = u6 - x27 := by linear_combination ex43 - ex42
    have h50 : x44 = s7*u7*x40 := by linear_combination ex44 + (s7)*ex41
    have h51 : x45 = -s7*u7*x40 + u6 - x27 := by linear_combination ex45 + h49 - h50
    have h53 : x48 = -s7*u7*x40*x47 + u6*x47 - x27*x47 := by linear_combination ex48 + (x47)*h51
    have h54 : x49 = -s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ex49 + (x48)*h48 + (x32)*h53
    have h57 : x54 = 1 - x32 := by linear_combination ex54 + ex31 - h48
    have h58 : x55 = s0 - s0*x32 := by linear_combination ex55 + (s0)*h57
    have h63 : x60 = s1 - s1*x32 := by linear_combination ex60 + (s1)*h57
    have h68 : x65 = s2 - s2*x32 := by linear_combination ex65 + (s2)*h57
    have h71 : x69 = s3 - s3*x32 := by linear_combination ex69 + (s3)*h57
    have h74 : x72 = s4 - s4*x32 := by linear_combination ex72 + (s4)*h57
    have h77 : x75 = s5 - s5*x32 := by linear_combination ex75 + (s5)*h57
    have h79 : y4 = 1 - x32 := by linear_combination ey4 + ey3 - h48
    have h80 : y5 = s0 - s0*x32 := by linear_combination ey5 + (s0)*h79
    have h82 : y11 = s3 - s3*x32 := by linear_combination ey11 + (s3)*h79
    have h85 : y7 = s1 - s1*x32 := by linear_combination ey7 + (s1)*h79
    have h87 : y13 = s4 - s4*x32 := by linear_combination ey13 + (s4)*h79
    have h90 : y9 = s2 - s2*x32 := by linear_combination ey9 + (s2)*h79
    have h92 : y15 = s5 - s5*x32 := by linear_combination ey15 + (s5)*h79
    have h99 : y25 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey25 + (y0)*ey0 + (u0 - u3)*ey0
    have h100 : y26 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey26 + (y1)*ey1 + (u1 - u4)*ey1
    have h101 : y27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey27 + h99 + h100
    have h102 : y28 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey28 + (y2)*ey2 + (u2 - u5)*ey2
    have h103 : y29 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey29 + h101 + h102
    have h104 : y29 = x26 := by linear_combination h103 - h40
    have h105 : y30 = x27 := ey30.trans ((congrArg Real.sqrt h104).trans ex27.symm)
    have h106 : y33 = u10*x27 + u9*x27 := by linear_combination ey33 + (y31)*h105 + (x27)*ey31
    have h107 : x77 = s7 - s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ex77 + h54
    have h109 : y32 = -s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ey32 + h107
    have h111 : x24 = x19^(2:ℕ) + x20^(2:ℕ) := by linear_combination ex24 + ex22 + ex23
    have h112 : x26 = x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination ex26 + h111 + ex25
    have h113 : x52 = x19*x49*x50 := by linear_combination ex52 + (x49)*ex51
    have h114 : x53 = u9*x19*x49*x50 := by linear_combination ex53 + (u9)*h113
    have h115 : x56 = u9*x19*x49*x50 + x55 := by linear_combination ex56 + h114
    have h116 : x58 = x20*x49*x50 := by linear_combination ex58 + (x49)*ex57
    have h117 : x59 = u9*x20*x49*x50 := by linear_combination ex59 + (u9)*h116
    have h118 : x61 = u9*x20*x49*x50 + x60 := by linear_combination ex61 + h117
    have h119 : x63 = x21*x49*x50 := by linear_combination ex63 + (x49)*ex62
    have h120 : x64 = u9*x21*x49*x50 := by linear_combination ex64 + (u9)*h119
    have h121 : x66 = u9*x21*x49*x50 + x65 := by linear_combination ex66 + h120
    have h122 : x68 = -u10*x19*x49*x50 := by linear_combination ex68 + (x67)*h113 + (x19*x49*x50)*ex67
    have h123 : x70 = -u10*x19*x49*x50 + x69 := by linear_combination ex70 + h122
    have h124 : x71 = -u10*x20*x49*x50 := by linear_combination ex71 + (x67)*h116 + (x20*x49*x50)*ex67
    have h125 : x73 = -u10*x20*x49*x50 + x72 := by linear_combination ex73 + h124
    have h126 : x74 = -u10*x21*x49*x50 := by linear_combination ex74 + (x67)*h119 + (x21*x49*x50)*ex67
    have h127 : x76 = -u10*x21*x49*x50 + x75 := by linear_combination ex76 + h126
    have h128 : y0 = x19 := by linear_combination ey0 - ex19
    have h129 : y1 = x20 := by linear_combination ey1 - ex20
    have h130 : y2 = x21 := by linear_combination ey2 - ex21
    have h131 : y5 = x55 := by linear_combination h80 - h58
    have h132 : y6 = u9*x19*x49*x50 := by linear_combination ey6 + h115 - h131
    have h133 : y7 = x60 := by linear_combination h85 - h63
    have h134 : y8 = u9*x20*x49*x50 := by linear_combination ey8 + h118 - h133
    have h135 : y9 = x65 := by linear_combination h90 - h68
    have h136 : y10 = u9*x21*x49*x50 := by linear_combination ey10 + h121 - h135
    have h137 : y11 = x69 := by linear_combination h82 - h71
    have h138 : y12 = -u10*x19*x49*x50 := by linear_combination ey12 + h123 - h137
    have h139 : y13 = x72 := by linear_combination h87 - h74
    have h140 : y14 = -u10*x20*x49*x50 := by linear_combination ey14 + h125 - h139
    have h141 : y15 = x75 := by linear_combination h92 - h77
    have h142 : y16 = -u10*x21*x49*x50 := by linear_combination ey16 + h127 - h141
    have h143 : y17 = u10*x19*x49*x50 + u9*x19*x49*x50 := by linear_combination ey17 + h132 - h138
    have h144 : y18 = u10*x20*x49*x50 + u9*x20*x49*x50 := by linear_combination ey18 + h134 - h140
    have h145 : y19 = u10*x21*x49*x50 + u9*x21*x49*x50 := by linear_combination ey19 + h136 - h142
    have h146 : y20 = u10*x19^(2:ℕ)*x49*x50 + u9*x19^(2:ℕ)*x49*x50 := by linear_combination ey20 + (y17)*h128 + (x19)*h143
    have h147 : y21 = u10*x20^(2:ℕ)*x49*x50 + u9*x20^(2:ℕ)*x49*x50 := by linear_combination ey21 + (y18)*h129 + (x20)*h144
    have h148 : y22 = u10*x19^(2:ℕ)*x49*x50 + u10*x20^(2:ℕ)*x49*x50 + u9*x19^(2:ℕ)*x49*x50 + u9*x20^(2:ℕ)*x49*x50 := by linear_combination ey22 + h146 + h147
    have h149 : y23 = u10*x21^(2:ℕ)*x49*x50 + u9*x21^(2:ℕ)*x49*x50 := by linear_combination ey23 + (y19)*h130 + (x21)*h145
    have h150 : y24 = u10*x19^(2:ℕ)*x49*x50 + u10*x20^(2:ℕ)*x49*x50 + u10*x21^(2:ℕ)*x49*x50 + u9*x19^(2:ℕ)*x49*x50 + u9*x20^(2:ℕ)*x49*x50 + u9*x21^(2:ℕ)*x49*x50 := by linear_combination ey24 + h148 + h149
    have h156 : y32 = x49 := by linear_combination h109 - h54
    have h157 : y34 = u10*x27*x49 + u9*x27*x49 := by linear_combination ey34 + (y33)*h156 + (x49)*h106
    have h158 : (0:ℝ) ≤ x22 := by linear_combination (mul_self_nonneg x19) - ex22
    have h161 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x20) - ex23
    have h163 : (0:ℝ) ≤ x24 := by linear_combination h158 + h161 - ex24
    have h164 : (0:ℝ) ≤ x25 := by linear_combination (mul_self_nonneg x21) - ex25
    have h166 : (0:ℝ) ≤ x26 := by linear_combination h163 + h164 - ex26
    have h168 : x27^(2:ℕ) = x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination (sqrt_rel ex27 h166) + h112
    have h170 : (0:ℝ) < x27 := by linear_combination h42
    have h171 : (0:ℝ) ≤ x30 := by linear_combination -ex30
    have h173 : (0:ℝ) ≤ x37 := by linear_combination h171 - (max_no ex37 c0.le)
    have h174 : (0:ℝ) < x38 := by linear_combination h170 + h173 - ex38
    have h175 : (x27)*x50 = 1 := by linear_combination (rcp_rel ex50 h174.ne') + (-x50)*h44
    have h176 : x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ) - x27^(2:ℕ) = 0 := by linear_combination ((-1)*(x27^(0:ℕ)*(x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)))*h168
    have h177 : x19^(2:ℕ)*x50 + x20^(2:ℕ)*x50 + x21^(2:ℕ)*x50 - x27 = 0 := zero_of_mul (pow_pos h170 1).ne' (by linear_combination h176 + ((x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ))*(x27)^(0:ℕ)*(((x27)*x50)^(0:ℕ)))*h175)
    have h178 : u10*x19^(2:ℕ)*x49*x50 + u10*x20^(2:ℕ)*x49*x50 + u10*x21^(2:ℕ)*x49*x50 - u10*x27*x49 + u9*x19^(2:ℕ)*x49*x50 + u9*x20^(2:ℕ)*x49*x50 + u9*x21^(2:ℕ)*x49*x50 - u9*x27*x49 = 0 := by linear_combination (u10*x49 + u9*x49)*h177
    have h179 : y24 = y34 := by linear_combination h150 - h157 + h178
    exact h179
  · rcases lt_or_ge x30 x33 with c1 | c1
    · have h36 : x22 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex22 + (x19)*ex19 + (u0 - u3)*ex19
      have h37 : x23 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex23 + (x20)*ex20 + (u1 - u4)*ex20
      have h38 : x24 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + h36 + h37
      have h39 : x25 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex25 + (x21)*ex21 + (u2 - u5)*ex21
      have h40 : x26 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + h38 + h39
      have h41 : x33 = 4835703278458517/4835703278458516698824704 - x27 := by linear_combination ex33 + ex28
      have h56 : x34 = 1 := by linear_combination (ex34a c1) + ex31
      have h57 : x35 = 0 := by linear_combination ex35 + ex31 - h56
      have h58 : x36 = 0 := by linear_combination ex36 + (x32)*h57
      have h59 : x37 = 4835703278458517/4835703278458516698824704 - x27 := by linear_combination (max_yes ex37 c0) + h41
      have h60 : x38 = 4835703278458517/4835703278458516698824704 := by linear_combination ex38 + h59
      have h61 : x43 = u6 - x27 := by linear_combination ex43 - ex42
      have h62 : x44 = s7*u7*x40 := by linear_combination ex44 + (s7)*ex41
      have h63 : x45 = -s7*u7*x40 + u6 - x27 := by linear_combination ex45 + h61 - h62
      have h65 : x48 = -s7*u7*x40*x47 + u6*x47 - x27*x47 := by linear_combination ex48 + (x47)*h63
      have h66 : x49 = 0 := by linear_combination ex49 + (x48)*h58 + (0)*h65
      have h67 : x50 = 4835703278458516698824704/4835703278458517 := (ex50.trans (congrArg Inv.inv h60)).trans (by norm_num)
      have h68 : x51 = 4835703278458516698824704/4835703278458517*u0 - 4835703278458516698824704/4835703278458517*u3 := by linear_combination ex51 + (x50)*ex19 + (u0 - u3)*h67
      have h69 : x52 = 0 := by linear_combination ex52 + (x51)*h66 + (0)*h68
      have h70 : x53 = 0 := by linear_combination ex53 + (u9)*h69
      have h71 : x54 = 1 := by linear_combination ex54 + ex31 - h58
      have h72 : x55 = s0 := by linear_combination ex55 + (s0)*h71
      have h73 : x56 = s0 := by linear_combination ex56 + h70 + h72
      have h74 : x57 = 4835703278458516698824704/4835703278458517*u1 - 4835703278458516698824704/4835703278458517*u4 := by linear_combination ex57 + (x50)*ex20 + (u1 - u4)*h67
      have h75 : x58 = 0 := by linear_combination ex58 + (x57)*h66 + (0)*h74
      have h76 : x59 = 0 := by linear_combination ex59 + (u9)*h75
      have h77 : x60 = s1 := by linear_combination ex60 + (s1)*h71
      have h78 : x61 = s1 := by linear_combination ex61 + h76 + h77
      have h79 : x62 = 4835703278458516698824704/4835703278458517*u2 - 4835703278458516698824704/4835703278458517*u5 := by linear_combination ex62 + (x50)*ex21 + (u2 - u5)*h67
      have h80 : x63 = 0 := by linear_combination ex63 + (x62)*h66 + (0)*h79
      have h81 : x64 = 0 := by linear_combination ex64 + (u9)*h80
      have h82 : x65 = s2 := by linear_combination ex65 + (s2)*h71
      have h83 : x66 = s2 := by linear_combination ex66 + h81 + h82
      have h84 : x68 = 0 := by linear_combination ex68 + (x67)*h69 + (0)*ex67
      have h85 : x69 = s3 := by linear_combination ex69 + (s3)*h71
      have h86 : x70 = s3 := by linear_combination ex70 + h84 + h85
      have h87 : x71 = 0 := by linear_combination ex71 + (x67)*h75 + (0)*ex67
      have h88 : x72 = s4 := by linear_combination ex72 + (s4)*h71
      have h89 : x73 = s4 := by linear_combination ex73 + h87 + h88
      have h90 : x74 = 0 := by linear_combination ex74 + (x67)*h80 + (0)*ex67
      have h91 : x75 = s5 := by linear_combination ex75 + (s5)*h71
      have h92 : x76 = s5 := by linear_combination ex76 + h90 + h91
      have h93 : x77 = s7 := by linear_combination ex77 + h66
      have h94 : y4 = 1 := by linear_combination ey4 + ey3 - h58
      have h95 : y5 = s0 := by linear_combination ey5 + (s0)*h94
      have h96 : y6 = 0 := by linear_combination ey6 + h73 - h95
      have h97 : y7 = s1 := by linear_combination ey7 + (s1)*h94
      have h98 : y8 = 0 := by linear_combination ey8 + h78 - h97
      have h99 : y9 = s2 := by linear_combination ey9 + (s2)*h94
      have h100 : y10 = 0 := by linear_combination ey10 + h83 - h99
      have h101 : y11 = s3 := by linear_combination ey11 + (s3)*h94
      have h102 : y12 = 0 := by linear_combination ey12 + h86 - h101
      have h103 : y13 = s4 := by linear_combination ey13 + (s4)*h94
      have h104 : y14 = 0 := by linear_combination ey14 + h89 - h103
      have h105 : y15 = s5 := by linear_combination ey15 + (s5)*h94
      have h106 : y16 = 0 := by linear_combination ey16 + h92 - h105
      have h107 : y17 = 0 := by linear_combination ey17 + h96 - h102
      have h108 : y18 = 0 := by linear_combination ey18 + h98 - h104
      have h109 : y19 = 0 := by linear_combination ey19 + h100 - h106
      have h110 : y20 = 0 := by linear_combination ey20 + (y17)*ey0 + (u0 - u3)*h107
      have h111 : y21 = 0 := by linear_combination ey21 + (y18)*ey1 + (u1 - u4)*h108
      have h112 : y22 = 0 := by linear_combination ey22 + h110 + h111
      have h113 : y23 = 0 := by linear_combination ey23 + (y19)*ey2 + (u2 - u5)*h109
      have h114 : y24 = 0 := by linear_combination ey24 + h112 + h113
      have h115 : y25 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey25 + (y0)*ey0 + (u0 - u3)*ey0
      have h116 : y26 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey26 + (y1)*ey1 + (u1 - u4)*ey1
      have h117 : y27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey27 + h115 + h116
      have h118 : y28 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey28 + (y2)*ey2 + (u2 - u5)*ey2
      have h119 : y29 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey29 + h117 + h118
      have h120 : y29 = x26 := by linear_combination h119 - h40
      have h121 : y30 = x27 := ey30.trans ((congrArg Real.sqrt h120).trans ex27.symm)
      have h122 : y32 = 0 := by linear_combination ey32 + h93
      have h123 : y33 = u10*x27 + u9*x27 := by linear_combination ey33 + (y31)*h121 + (x27)*ey31
      have h124 : y34 = 0 := by linear_combination ey34 + (y33)*h122 + (0)*h123
      have h125 : y24 = y34 := by linear_combination h114 - h124
      exact h125
    · have h36 : x22 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex22 + (x19)*ex19 + (u0 - u3)*ex19
      have h37 : x23 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex23 + (x20)*ex20 + (u1 - u4)*ex20
      have h38 : x24 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + h36 + h37
      have h39 : x25 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex25 + (x21)*ex21 + (u2 - u5)*ex21
      have h40 : x26 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + h38 + h39
      have h41 : x33 = 4835703278458517/4835703278458516698824704 - x27 := by linear_combination ex33 + ex28
      have h43 : (0:ℝ) ≤ -4835703278458517/4835703278458516698824704 + x27 := by linear_combination c1 - h41 + ex30
      have h44 : (0:ℝ) ≤ x22 := by linear_combination (mul_self_nonneg x19) - ex22
      have h47 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x20) - ex23
      have h49 : (0:ℝ) ≤ x24 := by linear_combination h44 + h47 - ex24
      have h50 : (0:ℝ) ≤ x25 := by linear_combination (mul_self_nonneg x21) - ex25
      have h52 : (0:ℝ) ≤ x26 := by linear_combination h49 + h50 - ex26
      have h54 : (0:ℝ) < x27 := by linear_combination h43
      have h58 : x37 = 0 := by linear_combination (max_no ex37 c1) + ex30
      have h59 : x38 = x27 := by linear_combination ex38 + h58
      have h61 : x34 = 0 := by linear_combination (ex34b c1) + ex30
      have h62 : x35 = 1 := by linear_combination ex35 + ex31 - h61
      have h63 : x36 = x32 := by linear_combination ex36 + (x32)*h62
      have h64 : x43 = u6 - x27 := by linear_combination ex43 - ex42
      have h65 : x44 = s7*u7*x40 := by linear_combination ex44 + (s7)*ex41
      have h66 : x45 = -s7*u7*x40 + u6 - x27 := by linear_combination ex45 + h64 - h65
      have h68 : x48 = -s7*u7*x40*x47 + u6*x47 - x27*x47 := by linear_combination ex48 + (x47)*h66
      have h69 : x49 = -s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ex49 + (x48)*h63 + (x32)*h68
      have h72 : x54 = 1 - x32 := by linear_combination ex54 + ex31 - h63
      have h73 : x55 = s0 - s0*x32 := by linear_combination ex55 + (s0)*h72
      have h78 : x60 = s1 - s1*x32 := by linear_combination ex60 + (s1)*h72
      have h83 : x65 = s2 - s2*x32 := by linear_combination ex65 + (s2)*h72
      have h86 : x69 = s3 - s3*x32 := by linear_combination ex69 + (s3)*h72
      have h89 : x72 = s4 - s4*x32 := by linear_combination ex72 + (s4)*h72
      have h92 : x75 = s5 - s5*x32 := by linear_combination ex75 + (s5)*h72
      have h94 : y4 = 1 - x32 := by linear_combination ey4 + ey3 - h63
      have h95 : y5 = s0 - s0*x32 := by linear_combination ey5 + (s0)*h94
      have h97 : y11 = s3 - s3*x32 := by linear_combination ey11 + (s3)*h94
      have h100 : y7 = s1 - s1*x32 := by linear_combination ey7 + (s1)*h94
      have h102 : y13 = s4 - s4*x32 := by linear_combination ey13 + (s4)*h94
      have h105 : y9 = s2 - s2*x32 := by linear_combination ey9 + (s2)*h94
      have h107 : y15 = s5 - s5*x32 := by linear_combination ey15 + (s5)*h94
      have h114 : y25 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey25 + (y0)*ey0 + (u0 - u3)*ey0
      have h115 : y26 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey26 + (y1)*ey1 + (u1 - u4)*ey1
      have h116 : y27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey27 + h114 + h115
      have h117 : y28 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey28 + (y2)*ey2 + (u2 - u5)*ey2
      have h118 : y29 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey29 + h116 + h117
      have h119 : y29 = x26 := by linear_combination h118 - h40
      have h120 : y30 = x27 := ey30.trans ((congrArg Real.sqrt h119).trans ex27.symm)
      have h121 : y33 = u10*x27 + u9*x27 := by linear_combination ey33 + (y31)*h120 + (x27)*ey31
      have h122 : x77 = s7 - s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ex77 + h69
      have h124 : y32 = -s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ey32 + h122
      have h126 : x24 = x19^(2:ℕ) + x20^(2:ℕ) := by linear_combination ex24 + ex22 + ex23
      have h127 : x26 = x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination ex26 + h126 + ex25
      have h128 : x52 = x19*x49*x50 := by linear_combination ex52 + (x49)*ex51
      have h129 : x53 = u9*x19*x49*x50 := by linear_combination ex53 + (u9)*h128
      have h130 : x56 = u9*x19*x49*x50 + x55 := by linear_combination ex56 + h129
      have h131 : x58 = x20*x49*x50 := by linear_combination ex58 + (x49)*ex57
      have h132 : x59 = u9*x20*x49*x50 := by linear_combination ex59 + (u9)*h131
      have h133 : x61 = u9*x20*x49*x50 + x60 := by linear_combination ex61 + h132
      have h134 : x63 = x21*x49*x50 := by linear_combination ex63 + (x49)*ex62
      have h135 : x64 = u9*x21*x49*x50 := by linear_combination ex64 + (u9)*h134
      have h136 : x66 = u9*x21*x49*x50 + x65 := by linear_combination ex66 + h135
      have h137 : x68 = -u10*x19*x49*x50 := by linear_combination ex68 + (x67)*h128 + (x19*x49*x50)*ex67
      have h138 : x70 = -u10*x19*x49*x50 + x69 := by linear_combination ex70 + h137
      have h139 : x71 = -u10*x20*x49*x50 := by linear_combination ex71 + (x67)*h131 + (x20*x49*x50)*ex67
      have h140 : x73 = -u10*x20*x49*x50 + x72 := by linear_combination ex73 + h139
      have h141 : x74 = -u10*x21*x49*x50 := by linear_combination ex74 + (x67)*h134 + (x21*x49*x50)*ex67
      have h142 : x76 = -u10*x21*x49*x50 + x75 := by linear_combination ex76 + h141
      have h143 : y0 = x19 := by linear_combination ey0 - ex19
      have h144 : y1 = x20 := by linear_combination ey1 - ex20
      have h145 : y2 = x21 := by linear_combination ey2 - ex21
      have h146 : y5 = x55 := by linear_combination h95 - h73
      have h147 : y6 = u9*x19*x49*x50 := by linear_combination ey6 + h130 - h146
      have h148 : y7 = x60 := by linear_combination h100 - h78
      have h149 : y8 = u9*x20*x49*x50 := by linear_combination ey8 + h133 - h148
      have h150 : y9 = x65 := by linear_combination h105 - h83
      have h151 : y10 = u9*x21*x49*x50 := by linear_combination ey10 + h136 - h150
      have h152 : y11 = x69 := by linear_combination h97 - h86
      have h153 : y12 = -u10*x19*x49*x50 := by linear_combination ey12 + h138 - h152
      have h154 : y13 = x72 := by linear_combination h102 - h89
      have h155 : y14 = -u10*x20*x49*x50 := by linear_combination ey14 + h140 - h154
      have h156 : y15 = x75 := by linear_combination h107 - h92
      have h157 : y16 = -u10*x21*x49*x50 := by linear_combination ey16 + h142 - h156
      have h158 : y17 = u10*x19*x49*x50 + u9*x19*x49*x50 := by linear_combination ey17 + h147 - h153
      have h159 : y18 = u10*x20*x49*x50 + u9*x20*x49*x50 := by linear_combination ey18 + h149 - h155
      have h160 : y19 = u10*x21*x49*x50 + u9*x21*x49*x50 := by linear_combination ey19 + h151 - h157
      have h161 : y20 = u10*x19^(2:ℕ)*x49*x50 + u9*x19^(2:ℕ)*x49*x50 := by linear_combination ey20 + (y17)*h143 + (x19)*h158
      have h162 : y21 = u10*x20^(2:ℕ)*x49*x50 + u9*x20^(2:ℕ)*x49*x50 := by linear_combination ey21 + (y18)*h144 + (x20)*h159
      have h163 : y22 = u10*x19^(2:ℕ)*x49*x50 + u10*x20^(2:ℕ)*x49*x50 + u9*x19^(2:ℕ)*x49*x50 + u9*x20^(2:ℕ)*x49*x50 := by linear_combination ey22 + h161 + h162
      have h164 : y23 = u10*x21^(2:ℕ)*x49*x50 + u9*x21^(2:ℕ)*x49*x50 := by linear_combination ey23 + (y19)*h145 + (x21)*h160
      have h165 : y24 = u10*x19^(2:ℕ)*x49*x50 + u10*x20^(2:ℕ)*x49*x50 + u10*x21^(2:ℕ)*x49*x50 + u9*x19^(2:ℕ)*x49*x50 + u9*x20^(2:ℕ)*x49*x50 + u9*x21^(2:ℕ)*x49*x50 := by linear_combination ey24 + h163 + h164
      have h171 : y32 = x49 := by linear_combination h124 - h69
      have h172 : y34 = u10*x27*x49 + u9*x27*x49 := by linear_combination ey34 + (y33)*h171 + (x49)*h121
      have h174 : x27^(2:ℕ) = x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination (sqrt_rel ex27 h52) + h127
      have h175 : (0:ℝ) ≤ x30 := by linear_combination -ex30
      have h177 : (0:ℝ) ≤ x37 := by linear_combination h175 - (max_no ex37 c1)
      have h178 : (0:ℝ) < x38 := by linear_combination h54 + h177 - ex38
      have h179 : (x27)*x50 = 1 := by linear_combination (rcp_rel ex50 h178.ne') + (-x50)*h59
      have h180 : x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ) - x27^(2:ℕ) = 0 := by linear_combination ((-1)*(x27^(0:ℕ)*(x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)))*h174
      have h181 : x19^(2:ℕ)*x50 + x20^(2:ℕ)*x50 + x21^(2:ℕ)*x50 - x27 = 0 := zero_of_mul (pow_pos h54 1).ne' (by linear_combination h180 + ((x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ))*(x27)^(0:ℕ)*(((x27)*x50)^(0:ℕ)))*h179)
      have h182 : u10*x19^(2:ℕ)*x49*x50 + u10*x20^(2:ℕ)*x49*x50 + u10*x21^(2:ℕ)*x49*x50 - u10*x27*x49 + u9*x19^(2:ℕ)*x49*x50 + u9*x20^(2:ℕ)*x49*x50 + u9*x21^(2:ℕ)*x49*x50 - u9*x27*x49 = 0 := by linear_combination (u10*x49 + u9*x49)*h181
      have h183 : y24 = y34 := by linear_combination h165 - h172 + h182
      exact h183

/-- relative correction along the edge -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((((u 0) - (u 3)) * (((n 0) - ((s 0) * ((1:ℝ) - (n 6)))) - ((n 3) - ((s 3) * ((1:ℝ) - (n 6)))))) + (((u 1) - (u 4)) * (((n 1) - ((s 1) * ((1:ℝ) - (n 6)))) - ((n 4) - ((s 4) * ((1:ℝ) - (n 6))))))) + (((u 2) - (u 5)) * (((n 2) - ((s 2) * ((1:ℝ) - (n 6)))) - ((n 5) - ((s 5) * ((1:ℝ) - (n 6))))))) = (((n 7) - (s 7)) * (√(((((u 0) - (u 3)) * ((u 0) - (u 3))) + (((u 1) - (u 4)) * ((u 1) - (u 4)))) + (((u 2) - (u 5)) * ((u 2) - (u 5)))) * ((u 9) + (u 10))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 8 rfl rfl), ← (Graph.input wf s u 3 11 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 1 9 rfl rfl), ← (Graph.input wf s u 4 12 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 2 10 rfl rfl), ← (Graph.input wf s u 5 13 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.input wf s u 9 17 rfl rfl), ← (Graph.input wf s u 10 18 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) _ _ _ (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 19 (.bin .sub 8 11) rfl rfl) (Graph.row wf s u 1 20 (.bin .sub 9 12) rfl rfl) (Graph.row wf s u 2 21 (.bin .sub 10 13) rfl rfl) (Graph.row wf s u 3 22 (.bin .mul 19 19) rfl rfl) (Graph.row wf s u 4 23 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 5 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 6 25 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 7 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 8 27 (.una .sqrt 26) rfl rfl) (Graph.row wf s u 9 28 (.lit 0x3e112e0be826d695 (4835703278458517) 4835703278458516698824704) rfl rfl) (Graph.row wf s u 11 30 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 12 31 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 14 33 (.bin .sub 28 27) rfl rfl) (fun h => ite_yes (Graph.row wf s u 15 34 (.ite .gt 33 30 31 30) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 15 34 (.ite .gt 33 30 31 30) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 16 35 (.bin .sub 31 34) rfl rfl) (Graph.row wf s u 17 36 (.bin .mul 32 35) rfl rfl) (Graph.row wf s u 18 37 (.bin .max 33 30) rfl rfl) (Graph.row wf s u 19 38 (.bin .add 27 37) rfl rfl) (Graph.row wf s u 22 41 (.bin .mul 15 40) rfl rfl) (Graph.row wf s u 23 42 (.bin .sub 27 14) rfl rfl) (Graph.row wf s u 24 43 (.una .neg 42) rfl rfl) (Graph.row wf s u 25 44 (.bin .mul 7 41) rfl rfl) (Graph.row wf s u 26 45 (.bin .sub 43 44) rfl rfl) (Graph.row wf s u 29 48 (.bin .mul 45 47) rfl rfl) (Graph.row wf s u 30 49 (.bin .mul 36 48) rfl rfl) (Graph.row wf s u 31 50 (.una .rcp 38) rfl rfl) (Graph.row wf s u 32 51 (.bin .mul 19 50) rfl rfl) (Graph.row wf s u 33 52 (.bin .mul 49 51) rfl rfl) (Graph.row wf s u 34 53 (.bin .mul 17 52) rfl rfl) (Graph.row wf s u 35 54 (.bin .sub 31 36) rfl rfl) (Graph.row wf s u 36 55 (.bin .mul 0 54) rfl rfl) (Graph.row wf s u 37 56 (.bin .add 53 55) rfl rfl) (Graph.row wf s u 38 57 (.bin .mul 20 50) rfl rfl) (Graph.row wf s u 39 58 (.bin .mul 49 57) rfl rfl) (Graph.row wf s u 40 59 (.bin .mul 17 58) rfl rfl) (Graph.row wf s u 41 60 (.bin .mul 1 54) rfl rfl) (Graph.row wf s u 42 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s u 43 62 (.bin .mul 21 50) rfl rfl) (Graph.row wf s u 44 63 (.bin .mul 49 62) rfl rfl) (Graph.row wf s u 45 64 (.bin .mul 17 63) rfl rfl) (Graph.row wf s u 46 65 (.bin .mul 2 54) rfl rfl) (Graph.row wf s u 47 66 (.bin .add 64 65) rfl rfl) (Graph.row wf s u 48 67 (.una .neg 18) rfl rfl) (Graph.row wf s u 49 68 (.bin .mul 52 67) rfl rfl) (Graph.row wf s u 50 69 (.bin .mul 3 54) rfl rfl) (Graph.row wf s u 51 70 (.bin .add 68 69) rfl rfl) (Graph.row wf s u 52 71 (.bin .mul 58 67) rfl rfl) (Graph.row wf s u 53 72 (.bin .mul 4 54) rfl rfl) (Graph.row wf s u 54 73 (.bin .add 71 72) rfl rfl) (Graph.row wf s u 55 74 (.bin .mul 63 67) rfl rfl) (Graph.row wf s u 56 75 (.bin .mul 5 54) rfl rfl) (Graph.row wf s u 57 76 (.bin .add 74 75) rfl rfl) (Graph.row wf s u 58 77 (.bin .add 7 49) rfl rfl) rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s0 s1 s2 s3 s4 s5 s7 u0 u1 u2 u3 u4 u5 u6 u7 u9 u10 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x30 x31 x32 x33 x34 x35 x36 x37 x38 x40 x41 x42 x43 x44 x45 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 : ℝ)
    (ex19 : x19 = (u0 - u3))
    (ex20 : x20 = (u1 - u4))
    (ex21 : x21 = (u2 - u5))
    (ex22 : x22 = (x19 * x19))
    (ex23 : x23 = (x20 * x20))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (x21 * x21))
    (ex26 : x26 = (x24 + x25))
    (ex27 : x27 = √x26)
    (ex28 : x28 = ((4835703278458517:ℤ):ℝ)/((4835703278458516698824704:ℕ):ℝ))
    (ex30 : x30 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = (x28 - x27))
    (ex34a : x30 < x33 → x34 = x31)
    (ex34b : x33 ≤ x30 → x34 = x30)
    (ex35 : x35 = (x31 - x34))
    (ex36 : x36 = (x32 * x35))
    (ex37 : x37 = (max x33 x30))
    (ex38 : x38 = (x27 + x37))
    (ex41 : x41 = (u7 * x40))
    (ex42 : x42 = (x27 - u6))
    (ex43 : x43 = (-x42))
    (ex44 : x44 = (s7 * x41))
    (ex45 : x45 = (x43 - x44))
    (ex48 : x48 = (x45 * x47))
    (ex49 : x49 = (x36 * x48))
    (ex50 : x50 = x38⁻¹)
    (ex51 : x51 = (x19 * x50))
    (ex52 : x52 = (x49 * x51))
    (ex53 : x53 = (u9 * x52))
    (ex54 : x54 = (x31 - x36))
    (ex55 : x55 = (s0 * x54))
    (ex56 : x56 = (x53 + x55))
    (ex57 : x57 = (x20 * x50))
    (ex58 : x58 = (x49 * x57))
    (ex59 : x59 = (u9 * x58))
    (ex60 : x60 = (s1 * x54))
    (ex61 : x61 = (x59 + x60))
    (ex62 : x62 = (x21 * x50))
    (ex63 : x63 = (x49 * x62))
    (ex64 : x64 = (u9 * x63))
    (ex65 : x65 = (s2 * x54))
    (ex66 : x66 = (x64 + x65))
    (ex67 : x67 = (-u10))
    (ex68 : x68 = (x52 * x67))
    (ex69 : x69 = (s3 * x54))
    (ex70 : x70 = (x68 + x69))
    (ex71 : x71 = (x58 * x67))
    (ex72 : x72 = (s4 * x54))
    (ex73 : x73 = (x71 + x72))
    (ex74 : x74 = (x63 * x67))
    (ex75 : x75 = (s5 * x54))
    (ex76 : x76 = (x74 + x75))
    (ex77 : x77 = (s7 + x49))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - x36))
    (ey2 : y2 = (s0 * y1))
    (ey3 : y3 = (x56 - y2))
    (ey4 : y4 = (s1 * y1))
    (ey5 : y5 = (x61 - y4))
    (ey6 : y6 = (s2 * y1))
    (ey7 : y7 = (x66 - y6))
    (ey8 : y8 = (s3 * y1))
    (ey9 : y9 = (x70 - y8))
    (ey10 : y10 = (s4 * y1))
    (ey11 : y11 = (x73 - y10))
    (ey12 : y12 = (s5 * y1))
    (ey13 : y13 = (x76 - y12))
    (ey14 : y14 = (y3 * y3))
    (ey15 : y15 = (y5 * y5))
    (ey16 : y16 = (y14 + y15))
    (ey17 : y17 = (y7 * y7))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y9 * y9))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (y11 * y11))
    (ey22 : y22 = (y20 + y21))
    (ey23 : y23 = (y13 * y13))
    (ey24 : y24 = (y22 + y23))
    (ey25 : y25 = (x77 - s7))
    (ey26 : y26 = (u9 * u9))
    (ey27 : y27 = (u10 * u10))
    (ey28 : y28 = (y26 + y27))
    (ey29 : y29 = (y25 * y25))
    (ey30 : y30 = (y28 * y29))
    : y24 = y30 := by
  rcases lt_or_ge x33 x30 with c0 | c0
  · have h41 : x33 = 4835703278458517/4835703278458516698824704 - x27 := by linear_combination ex33 + ex28
    have h42 : (0:ℝ) < -4835703278458517/4835703278458516698824704 + x27 := by linear_combination c0 - h41 + ex30
    have h43 : x37 = 0 := by linear_combination (max_no ex37 c0.le) + ex30
    have h44 : x38 = x27 := by linear_combination ex38 + h43
    have h46 : x34 = 0 := by linear_combination (ex34b c0.le) + ex30
    have h47 : x35 = 1 := by linear_combination ex35 + ex31 - h46
    have h48 : x36 = x32 := by linear_combination ex36 + (x32)*h47
    have h49 : x43 = u6 - x27 := by linear_combination ex43 - ex42
    have h50 : x44 = s7*u7*x40 := by linear_combination ex44 + (s7)*ex41
    have h51 : x45 = -s7*u7*x40 + u6 - x27 := by linear_combination ex45 + h49 - h50
    have h53 : x48 = -s7*u7*x40*x47 + u6*x47 - x27*x47 := by linear_combination ex48 + (x47)*h51
    have h54 : x49 = -s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ex49 + (x48)*h48 + (x32)*h53
    have h57 : x54 = 1 - x32 := by linear_combination ex54 + ex31 - h48
    have h58 : x55 = s0 - s0*x32 := by linear_combination ex55 + (s0)*h57
    have h63 : x60 = s1 - s1*x32 := by linear_combination ex60 + (s1)*h57
    have h68 : x65 = s2 - s2*x32 := by linear_combination ex65 + (s2)*h57
    have h71 : x69 = s3 - s3*x32 := by linear_combination ex69 + (s3)*h57
    have h74 : x72 = s4 - s4*x32 := by linear_combination ex72 + (s4)*h57
    have h77 : x75 = s5 - s5*x32 := by linear_combination ex75 + (s5)*h57
    have h79 : y1 = 1 - x32 := by linear_combination ey1 + ey0 - h48
    have h80 : y2 = s0 - s0*x32 := by linear_combination ey2 + (s0)*h79
    have h83 : y4 = s1 - s1*x32 := by linear_combination ey4 + (s1)*h79
    have h87 : y6 = s2 - s2*x32 := by linear_combination ey6 + (s2)*h79
    have h91 : y8 = s3 - s3*x32 := by linear_combination ey8 + (s3)*h79
    have h95 : y10 = s4 - s4*x32 := by linear_combination ey10 + (s4)*h79
    have h99 : y12 = s5 - s5*x32 := by linear_combination ey12 + (s5)*h79
    have h102 : y28 = u10^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey28 + ey26 + ey27
    have h103 : x77 = s7 - s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ex77 + h54
    have h104 : y25 = -s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ey25 + h103
    have h108 : x24 = x19^(2:ℕ) + x20^(2:ℕ) := by linear_combination ex24 + ex22 + ex23
    have h109 : x26 = x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination ex26 + h108 + ex25
    have h110 : x52 = x19*x49*x50 := by linear_combination ex52 + (x49)*ex51
    have h111 : x53 = u9*x19*x49*x50 := by linear_combination ex53 + (u9)*h110
    have h112 : x56 = u9*x19*x49*x50 + x55 := by linear_combination ex56 + h111
    have h113 : y2 = x55 := by linear_combination h80 - h58
    have h114 : y3 = u9*x19*x49*x50 := by linear_combination ey3 + h112 - h113
    have h115 : y14 = u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey14 + (y3)*h114 + (u9*x19*x49*x50)*h114
    have h116 : x58 = x20*x49*x50 := by linear_combination ex58 + (x49)*ex57
    have h117 : x59 = u9*x20*x49*x50 := by linear_combination ex59 + (u9)*h116
    have h118 : x61 = u9*x20*x49*x50 + x60 := by linear_combination ex61 + h117
    have h119 : y4 = x60 := by linear_combination h83 - h63
    have h120 : y5 = u9*x20*x49*x50 := by linear_combination ey5 + h118 - h119
    have h121 : y15 = u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey15 + (y5)*h120 + (u9*x20*x49*x50)*h120
    have h122 : y16 = u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey16 + h115 + h121
    have h123 : x63 = x21*x49*x50 := by linear_combination ex63 + (x49)*ex62
    have h124 : x64 = u9*x21*x49*x50 := by linear_combination ex64 + (u9)*h123
    have h125 : x66 = u9*x21*x49*x50 + x65 := by linear_combination ex66 + h124
    have h126 : y6 = x65 := by linear_combination h87 - h68
    have h127 : y7 = u9*x21*x49*x50 := by linear_combination ey7 + h125 - h126
    have h128 : y17 = u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey17 + (y7)*h127 + (u9*x21*x49*x50)*h127
    have h129 : y18 = u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey18 + h122 + h128
    have h130 : x68 = -u10*x19*x49*x50 := by linear_combination ex68 + (x67)*h110 + (x19*x49*x50)*ex67
    have h131 : x70 = -u10*x19*x49*x50 + x69 := by linear_combination ex70 + h130
    have h132 : y8 = x69 := by linear_combination h91 - h71
    have h133 : y9 = -u10*x19*x49*x50 := by linear_combination ey9 + h131 - h132
    have h134 : y19 = u10^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey19 + (y9)*h133 + (-u10*x19*x49*x50)*h133
    have h135 : y20 = u10^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey20 + h129 + h134
    have h136 : x71 = -u10*x20*x49*x50 := by linear_combination ex71 + (x67)*h116 + (x20*x49*x50)*ex67
    have h137 : x73 = -u10*x20*x49*x50 + x72 := by linear_combination ex73 + h136
    have h138 : y10 = x72 := by linear_combination h95 - h74
    have h139 : y11 = -u10*x20*x49*x50 := by linear_combination ey11 + h137 - h138
    have h140 : y21 = u10^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey21 + (y11)*h139 + (-u10*x20*x49*x50)*h139
    have h141 : y22 = u10^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u10^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey22 + h135 + h140
    have h142 : x74 = -u10*x21*x49*x50 := by linear_combination ex74 + (x67)*h123 + (x21*x49*x50)*ex67
    have h143 : x76 = -u10*x21*x49*x50 + x75 := by linear_combination ex76 + h142
    have h144 : y12 = x75 := by linear_combination h99 - h77
    have h145 : y13 = -u10*x21*x49*x50 := by linear_combination ey13 + h143 - h144
    have h146 : y23 = u10^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey23 + (y13)*h145 + (-u10*x21*x49*x50)*h145
    have h147 : y24 = u10^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u10^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u10^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey24 + h141 + h146
    have h148 : y25 = x49 := by linear_combination h104 - h54
    have h149 : y29 = x49^(2:ℕ) := by linear_combination ey29 + (y25)*h148 + (x49)*h148
    have h150 : y30 = u10^(2:ℕ)*x49^(2:ℕ) + u9^(2:ℕ)*x49^(2:ℕ) := by linear_combination ey30 + (y29)*h102 + (u10^(2:ℕ) + u9^(2:ℕ))*h149
    have h151 : (0:ℝ) ≤ x22 := by linear_combination (mul_self_nonneg x19) - ex22
    have h154 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x20) - ex23
    have h156 : (0:ℝ) ≤ x24 := by linear_combination h151 + h154 - ex24
    have h157 : (0:ℝ) ≤ x25 := by linear_combination (mul_self_nonneg x21) - ex25
    have h159 : (0:ℝ) ≤ x26 := by linear_combination h156 + h157 - ex26
    have h161 : (0:ℝ) < x27 := by linear_combination h42
    have h162 : (0:ℝ) ≤ x30 := by linear_combination -ex30
    have h164 : (0:ℝ) ≤ x37 := by linear_combination h162 - (max_no ex37 c0.le)
    have h165 : (0:ℝ) < x38 := by linear_combination h161 + h164 - ex38
    have h166 : (x27)*x50 = 1 := by linear_combination (rcp_rel ex50 h165.ne') + (-x50)*h44
    have h168 : x27^(2:ℕ) = x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination (sqrt_rel ex27 h159) + h109
    have h169 : -x19^(2:ℕ) - x20^(2:ℕ) - x21^(2:ℕ) + x27^(2:ℕ) = 0 := by linear_combination ((1)*(x27^(0:ℕ)*(x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)))*h168
    have h170 : 1 - x19^(2:ℕ)*x50^(2:ℕ) - x20^(2:ℕ)*x50^(2:ℕ) - x21^(2:ℕ)*x50^(2:ℕ) = 0 := zero_of_mul (pow_pos h161 2).ne' (by linear_combination h169 + ((-x19^(2:ℕ) - x20^(2:ℕ) - x21^(2:ℕ))*(x27)^(0:ℕ)*(((x27)*x50)^(0:ℕ) + ((x27)*x50)^(1:ℕ)))*h166)
    have h171 : u10^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u10^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u10^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) - u10^(2:ℕ)*x49^(2:ℕ) + u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) - u9^(2:ℕ)*x49^(2:ℕ) = 0 := by linear_combination (-u10^(2:ℕ)*x49^(2:ℕ) - u9^(2:ℕ)*x49^(2:ℕ))*h170
    have h172 : y24 = y30 := by linear_combination h147 - h150 + h171
    exact h172
  · rcases lt_or_ge x30 x33 with c1 | c1
    · have h41 : x33 = 4835703278458517/4835703278458516698824704 - x27 := by linear_combination ex33 + ex28
      have h56 : x34 = 1 := by linear_combination (ex34a c1) + ex31
      have h57 : x35 = 0 := by linear_combination ex35 + ex31 - h56
      have h58 : x36 = 0 := by linear_combination ex36 + (x32)*h57
      have h59 : x37 = 4835703278458517/4835703278458516698824704 - x27 := by linear_combination (max_yes ex37 c0) + h41
      have h60 : x38 = 4835703278458517/4835703278458516698824704 := by linear_combination ex38 + h59
      have h61 : x43 = u6 - x27 := by linear_combination ex43 - ex42
      have h62 : x44 = s7*u7*x40 := by linear_combination ex44 + (s7)*ex41
      have h63 : x45 = -s7*u7*x40 + u6 - x27 := by linear_combination ex45 + h61 - h62
      have h65 : x48 = -s7*u7*x40*x47 + u6*x47 - x27*x47 := by linear_combination ex48 + (x47)*h63
      have h66 : x49 = 0 := by linear_combination ex49 + (x48)*h58 + (0)*h65
      have h67 : x50 = 4835703278458516698824704/4835703278458517 := (ex50.trans (congrArg Inv.inv h60)).trans (by norm_num)
      have h68 : x51 = 4835703278458516698824704/4835703278458517*u0 - 4835703278458516698824704/4835703278458517*u3 := by linear_combination ex51 + (x50)*ex19 + (u0 - u3)*h67
      have h69 : x52 = 0 := by linear_combination ex52 + (x51)*h66 + (0)*h68
      have h70 : x53 = 0 := by linear_combination ex53 + (u9)*h69
      have h71 : x54 = 1 := by linear_combination ex54 + ex31 - h58
      have h72 : x55 = s0 := by linear_combination ex55 + (s0)*h71
      have h73 : x56 = s0 := by linear_combination ex56 + h70 + h72
      have h74 : x57 = 4835703278458516698824704/4835703278458517*u1 - 4835703278458516698824704/4835703278458517*u4 := by linear_combination ex57 + (x50)*ex20 + (u1 - u4)*h67
      have h75 : x58 = 0 := by linear_combination ex58 + (x57)*h66 + (0)*h74
      have h76 : x59 = 0 := by linear_combination ex59 + (u9)*h75
      have h77 : x60 = s1 := by linear_combination ex60 + (s1)*h71
      have h78 : x61 = s1 := by linear_combination ex61 + h76 + h77
      have h79 : x62 = 4835703278458516698824704/4835703278458517*u2 - 4835703278458516698824704/4835703278458517*u5 := by linear_combination ex62 + (x50)*ex21 + (u2 - u5)*h67
      have h80 : x63 = 0 := by linear_combination ex63 + (x62)*h66 + (0)*h79
      have h81 : x64 = 0 := by linear_combination ex64 + (u9)*h80
      have h82 : x65 = s2 := by linear_combination ex65 + (s2)*h71
      have h83 : x66 = s2 := by linear_combination ex66 + h81 + h82
      have h84 : x68 = 0 := by linear_combination ex68 + (x67)*h69 + (0)*ex67
      have h85 : x69 = s3 := by linear_combination ex69 + (s3)*h71
      have h86 : x70 = s3 := by linear_combination ex70 + h84 + h85
      have h87 : x71 = 0 := by linear_combination ex71 + (x67)*h75 + (0)*ex67
      have h88 : x72 = s4 := by linear_combination ex72 + (s4)*h71
      have h89 : x73 = s4 := by linear_combination ex73 + h87 + h88
      have h90 : x74 = 0 := by linear_combination ex74 + (x67)*h80 + (0)*ex67
      have h91 : x75 = s5 := by linear_combination ex75 + (s5)*h71
      have h92 : x76 = s5 := by linear_combination ex76 + h90 + h91
      have h93 : x77 = s7 := by linear_combination ex77 + h66
      have h94 : y1 = 1 := by linear_combination ey1 + ey0 - h58
      have h95 : y2 = s0 := by linear_combination ey2 + (s0)*h94
      have h96 : y3 = 0 := by linear_combination ey3 + h73 - h95
      have h97 : y4 = s1 := by linear_combination ey4 + (s1)*h94
      have h98 : y5 = 0 := by linear_combination ey5 + h78 - h97
      have h99 : y6 = s2 := by linear_combination ey6 + (s2)*h94
      have h100 : y7 = 0 := by linear_combination ey7 + h83 - h99
      have h101 : y8 = s3 := by linear_combination ey8 + (s3)*h94
      have h102 : y9 = 0 := by linear_combination ey9 + h86 - h101
      have h103 : y10 = s4 := by linear_combination ey10 + (s4)*h94
      have h104 : y11 = 0 := by linear_combination ey11 + h89 - h103
      have h105 : y12 = s5 := by linear_combination ey12 + (s5)*h94
      have h106 : y13 = 0 := by linear_combination ey13 + h92 - h105
      have h107 : y14 = 0 := by linear_combination ey14 + (y3)*h96 + (0)*h96
      have h108 : y15 = 0 := by linear_combination ey15 + (y5)*h98 + (0)*h98
      have h109 : y16 = 0 := by linear_combination ey16 + h107 + h108
      have h110 : y17 = 0 := by linear_combination ey17 + (y7)*h100 + (0)*h100
      have h111 : y18 = 0 := by linear_combination ey18 + h109 + h110
      have h112 : y19 = 0 := by linear_combination ey19 + (y9)*h102 + (0)*h102
      have h113 : y20 = 0 := by linear_combination ey20 + h111 + h112
      have h114 : y21 = 0 := by linear_combination ey21 + (y11)*h104 + (0)*h104
      have h115 : y22 = 0 := by linear_combination ey22 + h113 + h114
      have h116 : y23 = 0 := by linear_combination ey23 + (y13)*h106 + (0)*h106
      have h117 : y24 = 0 := by linear_combination ey24 + h115 + h116
      have h118 : y25 = 0 := by linear_combination ey25 + h93
      have h119 : y28 = u10^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey28 + ey26 + ey27
      have h120 : y29 = 0 := by linear_combination ey29 + (y25)*h118 + (0)*h118
      have h121 : y30 = 0 := by linear_combination ey30 + (y29)*h119 + (u10^(2:ℕ) + u9^(2:ℕ))*h120
      have h122 : y24 = y30 := by linear_combination h117 - h121
      exact h122
    · have h41 : x33 = 4835703278458517/4835703278458516698824704 - x27 := by linear_combination ex33 + ex28
      have h43 : (0:ℝ) ≤ -4835703278458517/4835703278458516698824704 + x27 := by linear_combination c1 - h41 + ex30
      have h44 : (0:ℝ) ≤ x22 := by linear_combination (mul_self_nonneg x19) - ex22
      have h47 : (0:ℝ) ≤ x23 := by linear_combination (mul_self_nonneg x20) - ex23
      have h49 : (0:ℝ) ≤ x24 := by linear_combination h44 + h47 - ex24
      have h50 : (0:ℝ) ≤ x25 := by linear_combination (mul_self_nonneg x21) - ex25
      have h52 : (0:ℝ) ≤ x26 := by linear_combination h49 + h50 - ex26
      have h54 : (0:ℝ) < x27 := by linear_combination h43
      have h58 : x37 = 0 := by linear_combination (max_no ex37 c1) + ex30
      have h59 : x38 = x27 := by linear_combination ex38 + h58
      have h61 : x34 = 0 := by linear_combination (ex34b c1) + ex30
      have h62 : x35 = 1 := by linear_combination ex35 + ex31 - h61
      have h63 : x36 = x32 := by linear_combination ex36 + (x32)*h62
      have h64 : x43 = u6 - x27 := by linear_combination ex43 - ex42
      have h65 : x44 = s7*u7*x40 := by linear_combination ex44 + (s7)*ex41
      have h66 : x45 = -s7*u7*x40 + u6 - x27 := by linear_combination ex45 + h64 - h65
      have h68 : x48 = -s7*u7*x40*x47 + u6*x47 - x27*x47 := by linear_combination ex48 + (x47)*h66
      have h69 : x49 = -s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ex49 + (x48)*h63 + (x32)*h68
      have h72 : x54 = 1 - x32 := by linear_combination ex54 + ex31 - h63
      have h73 : x55 = s0 - s0*x32 := by linear_combination ex55 + (s0)*h72
      have h78 : x60 = s1 - s1*x32 := by linear_combination ex60 + (s1)*h72
      have h83 : x65 = s2 - s2*x32 := by linear_combination ex65 + (s2)*h72
      have h86 : x69 = s3 - s3*x32 := by linear_combination ex69 + (s3)*h72
      have h89 : x72 = s4 - s4*x32 := by linear_combination ex72 + (s4)*h72
      have h92 : x75 = s5 - s5*x32 := by linear_combination ex75 + (s5)*h72
      have h94 : y1 = 1 - x32 := by linear_combination ey1 + ey0 - h63
      have h95 : y2 = s0 - s0*x32 := by linear_combination ey2 + (s0)*h94
      have h98 : y4 = s1 - s1*x32 := by linear_combination ey4 + (s1)*h94
      have h102 : y6 = s2 - s2*x32 := by linear_combination ey6 + (s2)*h94
      have h106 : y8 = s3 - s3*x32 := by linear_combination ey8 + (s3)*h94
      have h110 : y10 = s4 - s4*x32 := by linear_combination ey10 + (s4)*h94
      have h114 : y12 = s5 - s5*x32 := by linear_combination ey12 + (s5)*h94
      have h117 : y28 = u10^(2:ℕ) + u9^(2:ℕ) := by linear_combination ey28 + ey26 + ey27
      have h118 : x77 = s7 - s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ex77 + h69
      have h119 : y25 = -s7*u7*x32*x40*x47 + u6*x32*x47 - x27*x32*x47 := by linear_combination ey25 + h118
      have h123 : x24 = x19^(2:ℕ) + x20^(2:ℕ) := by linear_combination ex24 + ex22 + ex23
      have h124 : x26 = x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination ex26 + h123 + ex25
      have h125 : x52 = x19*x49*x50 := by linear_combination ex52 + (x49)*ex51
      have h126 : x53 = u9*x19*x49*x50 := by linear_combination ex53 + (u9)*h125
      have h127 : x56 = u9*x19*x49*x50 + x55 := by linear_combination ex56 + h126
      have h128 : y2 = x55 := by linear_combination h95 - h73
      have h129 : y3 = u9*x19*x49*x50 := by linear_combination ey3 + h127 - h128
      have h130 : y14 = u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey14 + (y3)*h129 + (u9*x19*x49*x50)*h129
      have h131 : x58 = x20*x49*x50 := by linear_combination ex58 + (x49)*ex57
      have h132 : x59 = u9*x20*x49*x50 := by linear_combination ex59 + (u9)*h131
      have h133 : x61 = u9*x20*x49*x50 + x60 := by linear_combination ex61 + h132
      have h134 : y4 = x60 := by linear_combination h98 - h78
      have h135 : y5 = u9*x20*x49*x50 := by linear_combination ey5 + h133 - h134
      have h136 : y15 = u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey15 + (y5)*h135 + (u9*x20*x49*x50)*h135
      have h137 : y16 = u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey16 + h130 + h136
      have h138 : x63 = x21*x49*x50 := by linear_combination ex63 + (x49)*ex62
      have h139 : x64 = u9*x21*x49*x50 := by linear_combination ex64 + (u9)*h138
      have h140 : x66 = u9*x21*x49*x50 + x65 := by linear_combination ex66 + h139
      have h141 : y6 = x65 := by linear_combination h102 - h83
      have h142 : y7 = u9*x21*x49*x50 := by linear_combination ey7 + h140 - h141
      have h143 : y17 = u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey17 + (y7)*h142 + (u9*x21*x49*x50)*h142
      have h144 : y18 = u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey18 + h137 + h143
      have h145 : x68 = -u10*x19*x49*x50 := by linear_combination ex68 + (x67)*h125 + (x19*x49*x50)*ex67
      have h146 : x70 = -u10*x19*x49*x50 + x69 := by linear_combination ex70 + h145
      have h147 : y8 = x69 := by linear_combination h106 - h86
      have h148 : y9 = -u10*x19*x49*x50 := by linear_combination ey9 + h146 - h147
      have h149 : y19 = u10^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey19 + (y9)*h148 + (-u10*x19*x49*x50)*h148
      have h150 : y20 = u10^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey20 + h144 + h149
      have h151 : x71 = -u10*x20*x49*x50 := by linear_combination ex71 + (x67)*h131 + (x20*x49*x50)*ex67
      have h152 : x73 = -u10*x20*x49*x50 + x72 := by linear_combination ex73 + h151
      have h153 : y10 = x72 := by linear_combination h110 - h89
      have h154 : y11 = -u10*x20*x49*x50 := by linear_combination ey11 + h152 - h153
      have h155 : y21 = u10^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey21 + (y11)*h154 + (-u10*x20*x49*x50)*h154
      have h156 : y22 = u10^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u10^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey22 + h150 + h155
      have h157 : x74 = -u10*x21*x49*x50 := by linear_combination ex74 + (x67)*h138 + (x21*x49*x50)*ex67
      have h158 : x76 = -u10*x21*x49*x50 + x75 := by linear_combination ex76 + h157
      have h159 : y12 = x75 := by linear_combination h114 - h92
      have h160 : y13 = -u10*x21*x49*x50 := by linear_combination ey13 + h158 - h159
      have h161 : y23 = u10^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey23 + (y13)*h160 + (-u10*x21*x49*x50)*h160
      have h162 : y24 = u10^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u10^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u10^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) := by linear_combination ey24 + h156 + h161
      have h163 : y25 = x49 := by linear_combination h119 - h69
      have h164 : y29 = x49^(2:ℕ) := by linear_combination ey29 + (y25)*h163 + (x49)*h163
      have h165 : y30 = u10^(2:ℕ)*x49^(2:ℕ) + u9^(2:ℕ)*x49^(2:ℕ) := by linear_combination ey30 + (y29)*h117 + (u10^(2:ℕ) + u9^(2:ℕ))*h164
      have h166 : (0:ℝ) ≤ x30 := by linear_combination -ex30
      have h168 : (0:ℝ) ≤ x37 := by linear_combination h166 - (max_no ex37 c1)
      have h169 : (0:ℝ) < x38 := by linear_combination h54 + h168 - ex38
      have h170 : (x27)*x50 = 1 := by linear_combination (rcp_rel ex50 h169.ne') + (-x50)*h59
      have h172 : x27^(2:ℕ) = x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ) := by linear_combination (sqrt_rel ex27 h52) + h124
      have h173 : -x19^(2:ℕ) - x20^(2:ℕ) - x21^(2:ℕ) + x27^(2:ℕ) = 0 := by linear_combination ((1)*(x27^(0:ℕ)*(x19^(2:ℕ) + x20^(2:ℕ) + x21^(2:ℕ))^(0:ℕ)))*h172
      have h174 : 1 - x19^(2:ℕ)*x50^(2:ℕ) - x20^(2:ℕ)*x50^(2:ℕ) - x21^(2:ℕ)*x50^(2:ℕ) = 0 := zero_of_mul (pow_pos h54 2).ne' (by linear_combination h173 + ((-x19^(2:ℕ) - x20^(2:ℕ) - x21^(2:ℕ))*(x27)^(0:ℕ)*(((x27)*x50)^(0:ℕ) + ((x27)*x50)^(1:ℕ)))*h170)
      have h175 : u10^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u10^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u10^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) - u10^(2:ℕ)*x49^(2:ℕ) + u9^(2:ℕ)*x19^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x20^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) + u9^(2:ℕ)*x21^(2:ℕ)*x49^(2:ℕ)*x50^(2:ℕ) - u9^(2:ℕ)*x49^(2:ℕ) = 0 := by linear_combination (-u10^(2:ℕ)*x49^(2:ℕ) - u9^(2:ℕ)*x49^(2:ℕ))*h174
      have h176 : y24 = y30 := by linear_combination h162 - h165 + h175
      exact h176

/-- squared endpoint correction magnitude -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((((((((n 0) - ((s 0) * ((1:ℝ) - (n 6)))) * ((n 0) - ((s 0) * ((1:ℝ) - (n 6))))) + (((n 1) - ((s 1) * ((1:ℝ) - (n 6)))) * ((n 1) - ((s 1) * ((1:ℝ) - (n 6)))))) + (((n 2) - ((s 2) * ((1:ℝ) - (n 6)))) * ((n 2) - ((s 2) * ((1:ℝ) - (n 6)))))) + (((n 3) - ((s 3) * ((1:ℝ) - (n 6)))) * ((n 3) - ((s 3) * ((1:ℝ) - (n 6)))))) + (((n 4) - ((s 4) * ((1:ℝ) - (n 6)))) * ((n 4) - ((s 4) * ((1:ℝ) - (n 6)))))) + (((n 5) - ((s 5) * ((1:ℝ) - (n 6)))) * ((n 5) - ((s 5) * ((1:ℝ) - (n 6)))))) = ((((u 9) * (u 9)) + ((u 10) * (u 10))) * (((n 7) - (s 7)) * ((n 7) - (s 7))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 9 17 rfl rfl), ← (Graph.input wf s u 10 18 rfl rfl), ← (Graph.state wf s u 7 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (g.valR s u 77) (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 19 (.bin .sub 8 11) rfl rfl) (Graph.row wf s u 1 20 (.bin .sub 9 12) rfl rfl) (Graph.row wf s u 2 21 (.bin .sub 10 13) rfl rfl) (Graph.row wf s u 3 22 (.bin .mul 19 19) rfl rfl) (Graph.row wf s u 4 23 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 5 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 6 25 (.bin .mul 21 21) rfl rfl) (Graph.row wf s u 7 26 (.bin .add 24 25) rfl rfl) (Graph.row wf s u 8 27 (.una .sqrt 26) rfl rfl) (Graph.row wf s u 9 28 (.lit 0x3e112e0be826d695 (4835703278458517) 4835703278458516698824704) rfl rfl) (Graph.row wf s u 11 30 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 12 31 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 14 33 (.bin .sub 28 27) rfl rfl) (fun h => ite_yes (Graph.row wf s u 15 34 (.ite .gt 33 30 31 30) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 15 34 (.ite .gt 33 30 31 30) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 16 35 (.bin .sub 31 34) rfl rfl) (Graph.row wf s u 17 36 (.bin .mul 32 35) rfl rfl) (Graph.row wf s u 18 37 (.bin .max 33 30) rfl rfl) (Graph.row wf s u 19 38 (.bin .add 27 37) rfl rfl) (Graph.row wf s u 22 41 (.bin .mul 15 40) rfl rfl) (Graph.row wf s u 23 42 (.bin .sub 27 14) rfl rfl) (Graph.row wf s u 24 43 (.una .neg 42) rfl rfl) (Graph.row wf s u 25 44 (.bin .mul 7 41) rfl rfl) (Graph.row wf s u 26 45 (.bin .sub 43 44) rfl rfl) (Graph.row wf s u 29 48 (.bin .mul 45 47) rfl rfl) (Graph.row wf s u 30 49 (.bin .mul 36 48) rfl rfl) (Graph.row wf s u 31 50 (.una .rcp 38) rfl rfl) (Graph.row wf s u 32 51 (.bin .mul 19 50) rfl rfl) (Graph.row wf s u 33 52 (.bin .mul 49 51) rfl rfl) (Graph.row wf s u 34 53 (.bin .mul 17 52) rfl rfl) (Graph.row wf s u 35 54 (.bin .sub 31 36) rfl rfl) (Graph.row wf s u 36 55 (.bin .mul 0 54) rfl rfl) (Graph.row wf s u 37 56 (.bin .add 53 55) rfl rfl) (Graph.row wf s u 38 57 (.bin .mul 20 50) rfl rfl) (Graph.row wf s u 39 58 (.bin .mul 49 57) rfl rfl) (Graph.row wf s u 40 59 (.bin .mul 17 58) rfl rfl) (Graph.row wf s u 41 60 (.bin .mul 1 54) rfl rfl) (Graph.row wf s u 42 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s u 43 62 (.bin .mul 21 50) rfl rfl) (Graph.row wf s u 44 63 (.bin .mul 49 62) rfl rfl) (Graph.row wf s u 45 64 (.bin .mul 17 63) rfl rfl) (Graph.row wf s u 46 65 (.bin .mul 2 54) rfl rfl) (Graph.row wf s u 47 66 (.bin .add 64 65) rfl rfl) (Graph.row wf s u 48 67 (.una .neg 18) rfl rfl) (Graph.row wf s u 49 68 (.bin .mul 52 67) rfl rfl) (Graph.row wf s u 50 69 (.bin .mul 3 54) rfl rfl) (Graph.row wf s u 51 70 (.bin .add 68 69) rfl rfl) (Graph.row wf s u 52 71 (.bin .mul 58 67) rfl rfl) (Graph.row wf s u 53 72 (.bin .mul 4 54) rfl rfl) (Graph.row wf s u 54 73 (.bin .add 71 72) rfl rfl) (Graph.row wf s u 55 74 (.bin .mul 63 67) rfl rfl) (Graph.row wf s u 56 75 (.bin .mul 5 54) rfl rfl) (Graph.row wf s u 57 76 (.bin .add 74 75) rfl rfl) (Graph.row wf s u 58 77 (.bin .add 7 49) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (s0 s3 u9 u10 x31 x36 x52 x53 x54 x55 x56 x67 x68 x69 x70 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex31 : x31 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex53 : x53 = (u9 * x52))
    (ex54 : x54 = (x31 - x36))
    (ex55 : x55 = (s0 * x54))
    (ex56 : x56 = (x53 + x55))
    (ex67 : x67 = (-u10))
    (ex68 : x68 = (x52 * x67))
    (ex69 : x69 = (s3 * x54))
    (ex70 : x70 = (x68 + x69))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - x36))
    (ey2 : y2 = (s0 * y1))
    (ey3 : y3 = (x56 - y2))
    (ey4 : y4 = (s3 * y1))
    (ey5 : y5 = (x70 - y4))
    (ey6 : y6 = (u10 * y3))
    (ey7 : y7 = (u9 * y5))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y8 = y9 := by
  norm_num at ex31 ey0 ey9
  linear_combination (-1) * ey9 + ey8 + ey7 + ey6 + (u9) * ey5 + (-u9) * ey4 + (u10) * ey3 + (-u10) * ey2 + (-s0*u10 - s3*u9) * ey1 + (-s0*u10 - s3*u9) * ey0 + (u9) * ex70 + (u9) * ex69 + (u9) * ex68 + (u9*x52) * ex67 + (u10) * ex56 + (u10) * ex55 + (s0*u10 + s3*u9) * ex54 + (s0*u10 + s3*u9) * ex31 + (u10) * ex53

/-- endpoint balance x -/
def Fact5 (s u n : Nat → ℝ) : Prop := (((u 10) * ((n 0) - ((s 0) * ((1:ℝ) - (n 6))))) + ((u 9) * ((n 3) - ((s 3) * ((1:ℝ) - (n 6)))))) = (0:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 10 18 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 9 17 rfl rfl), ← (Graph.state wf s u 3 rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 3) (g.valR s u 17) (g.valR s u 18) (g.valR s u 31) (g.valR s u 36) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 70) (1:ℝ) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 12 31 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 34 53 (.bin .mul 17 52) rfl rfl) (Graph.row wf s u 35 54 (.bin .sub 31 36) rfl rfl) (Graph.row wf s u 36 55 (.bin .mul 0 54) rfl rfl) (Graph.row wf s u 37 56 (.bin .add 53 55) rfl rfl) (Graph.row wf s u 48 67 (.una .neg 18) rfl rfl) (Graph.row wf s u 49 68 (.bin .mul 52 67) rfl rfl) (Graph.row wf s u 50 69 (.bin .mul 3 54) rfl rfl) (Graph.row wf s u 51 70 (.bin .add 68 69) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core6 (s1 s4 u9 u10 x31 x36 x54 x58 x59 x60 x61 x67 x71 x72 x73 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex31 : x31 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = (x31 - x36))
    (ex59 : x59 = (u9 * x58))
    (ex60 : x60 = (s1 * x54))
    (ex61 : x61 = (x59 + x60))
    (ex67 : x67 = (-u10))
    (ex71 : x71 = (x58 * x67))
    (ex72 : x72 = (s4 * x54))
    (ex73 : x73 = (x71 + x72))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - x36))
    (ey2 : y2 = (s1 * y1))
    (ey3 : y3 = (x61 - y2))
    (ey4 : y4 = (s4 * y1))
    (ey5 : y5 = (x73 - y4))
    (ey6 : y6 = (u10 * y3))
    (ey7 : y7 = (u9 * y5))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y8 = y9 := by
  norm_num at ex31 ey0 ey9
  linear_combination (-1) * ey9 + ey8 + ey7 + ey6 + (u9) * ey5 + (-u9) * ey4 + (u10) * ey3 + (-u10) * ey2 + (-s1*u10 - s4*u9) * ey1 + (-s1*u10 - s4*u9) * ey0 + (u9) * ex73 + (u9) * ex72 + (u9) * ex71 + (u9*x58) * ex67 + (u10) * ex61 + (u10) * ex60 + (u10) * ex59 + (s1*u10 + s4*u9) * ex54 + (s1*u10 + s4*u9) * ex31

/-- endpoint balance y -/
def Fact6 (s u n : Nat → ℝ) : Prop := (((u 10) * ((n 1) - ((s 1) * ((1:ℝ) - (n 6))))) + ((u 9) * ((n 4) - ((s 4) * ((1:ℝ) - (n 6)))))) = (0:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 10 18 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 9 17 rfl rfl), ← (Graph.state wf s u 4 rfl)]
  exact core6 (g.valR s u 1) (g.valR s u 4) (g.valR s u 17) (g.valR s u 18) (g.valR s u 31) (g.valR s u 36) (g.valR s u 54) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 67) (g.valR s u 71) (g.valR s u 72) (g.valR s u 73) (1:ℝ) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 12 31 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 35 54 (.bin .sub 31 36) rfl rfl) (Graph.row wf s u 40 59 (.bin .mul 17 58) rfl rfl) (Graph.row wf s u 41 60 (.bin .mul 1 54) rfl rfl) (Graph.row wf s u 42 61 (.bin .add 59 60) rfl rfl) (Graph.row wf s u 48 67 (.una .neg 18) rfl rfl) (Graph.row wf s u 52 71 (.bin .mul 58 67) rfl rfl) (Graph.row wf s u 53 72 (.bin .mul 4 54) rfl rfl) (Graph.row wf s u 54 73 (.bin .add 71 72) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core7 (s2 s5 u9 u10 x31 x36 x54 x63 x64 x65 x66 x67 x74 x75 x76 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex31 : x31 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = (x31 - x36))
    (ex64 : x64 = (u9 * x63))
    (ex65 : x65 = (s2 * x54))
    (ex66 : x66 = (x64 + x65))
    (ex67 : x67 = (-u10))
    (ex74 : x74 = (x63 * x67))
    (ex75 : x75 = (s5 * x54))
    (ex76 : x76 = (x74 + x75))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - x36))
    (ey2 : y2 = (s2 * y1))
    (ey3 : y3 = (x66 - y2))
    (ey4 : y4 = (s5 * y1))
    (ey5 : y5 = (x76 - y4))
    (ey6 : y6 = (u10 * y3))
    (ey7 : y7 = (u9 * y5))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y8 = y9 := by
  norm_num at ex31 ey0 ey9
  linear_combination (-1) * ey9 + ey8 + ey7 + ey6 + (u9) * ey5 + (-u9) * ey4 + (u10) * ey3 + (-u10) * ey2 + (-s2*u10 - s5*u9) * ey1 + (-s2*u10 - s5*u9) * ey0 + (u9) * ex76 + (u9) * ex75 + (u9) * ex74 + (u9*x63) * ex67 + (u10) * ex66 + (u10) * ex65 + (u10) * ex64 + (s2*u10 + s5*u9) * ex54 + (s2*u10 + s5*u9) * ex31

/-- endpoint balance z -/
def Fact7 (s u n : Nat → ℝ) : Prop := (((u 10) * ((n 2) - ((s 2) * ((1:ℝ) - (n 6))))) + ((u 9) * ((n 5) - ((s 5) * ((1:ℝ) - (n 6)))))) = (0:ℝ)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 10 18 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 9 17 rfl rfl), ← (Graph.state wf s u 5 rfl)]
  exact core7 (g.valR s u 2) (g.valR s u 5) (g.valR s u 17) (g.valR s u 18) (g.valR s u 31) (g.valR s u 36) (g.valR s u 54) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 66) (g.valR s u 67) (g.valR s u 74) (g.valR s u 75) (g.valR s u 76) (1:ℝ) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 12 31 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 35 54 (.bin .sub 31 36) rfl rfl) (Graph.row wf s u 45 64 (.bin .mul 17 63) rfl rfl) (Graph.row wf s u 46 65 (.bin .mul 2 54) rfl rfl) (Graph.row wf s u 47 66 (.bin .add 64 65) rfl rfl) (Graph.row wf s u 48 67 (.una .neg 18) rfl rfl) (Graph.row wf s u 55 74 (.bin .mul 63 67) rfl rfl) (Graph.row wf s u 56 75 (.bin .mul 5 54) rfl rfl) (Graph.row wf s u 57 76 (.bin .add 74 75) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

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

def gPlan : Near.Plan := (.cut [.fwd 19 68] (33) (1393796574908163946345982392040522594123776) (.cut [.back 33, .back 27, .fwd 27 1, .fwd 33 1, .fwd 37 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (33) (-6427752177035961102167848369364650410088811975131171341205504) (.cut [.back 33, .back 27, .fwd 34 5, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (27) (6582018229284824168619876730229402019930943462534319453394436096) (.cut [.back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 22 5, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 45 1, .fwd 48 6, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2] (27) (205688069665150755269371147819668813122841983204197482918576128) (.cut [.back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (27) (51422017416287688817342786954917203280710495801049370729644032) (.cut [.back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (41) (3369993333393829974333376885877453834204643052817571560137951281152) (.leaf [.back 41, .fwd 44 6, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]) (.leaf [.back 41, .fwd 46 4, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2])) (.leaf [.back 27, .fwd 33 1, .fwd 38 1, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1])) (.cut [.back 27, .fwd 33 1, .fwd 38 1, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (27) (1645504557321206042154969182557350504982735865633579863348609024) (.cut [.back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (41) (3369993333393829974333376885877453834204643052817571560137951281152) (.leaf [.back 41, .fwd 44 6, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]) (.leaf [.back 41, .fwd 46 4, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2])) (.leaf [.back 27, .fwd 33 1, .fwd 38 1, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1]))) (.cut [.back 27, .fwd 33 1, .fwd 38 1, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (27) (210624583337114373395836055367340864637790190801098222508621955072) (.cut [.back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 22 5, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 45 1, .fwd 48 6, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2] (27) (52656145834278593348959013841835216159447547700274555627155488768) (.cut [.back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (41) (3369993333393829974333376885877453834204643052817571560137951281152) (.leaf [.back 41, .fwd 44 6, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]) (.leaf [.back 41, .fwd 46 4, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2])) (.cut [.back 27, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (41) (3369993333393829974333376885877453834204643052817571560137951281152) (.leaf [.back 41, .fwd 44 6, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]) (.leaf [.back 41, .fwd 46 4, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]))) (.cut [.back 27, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (27) (1684996666696914987166688442938726917102321526408785780068975640576) (.cut [.back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 22 5, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 45 1, .fwd 48 6, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2] (41) (3369993333393829974333376885877453834204643052817571560137951281152) (.leaf [.back 41, .fwd 44 6, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]) (.leaf [.back 41, .fwd 46 4, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2])) (.cut [.back 27, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (41) (3369993333393829974333376885877453834204643052817571560137951281152) (.leaf [.back 41, .fwd 44 6, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]) (.leaf [.back 41, .fwd 46 4, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]))))) (.cut [.back 33, .back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 22 5, .fwd 33 1, .fwd 37 2, .fwd 42 2, .fwd 45 1, .fwd 48 6, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2] (33) (-50216813883093446110686315385661331328818843555712276103168) (.cut [.back 33, .back 27, .fwd 34 5, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (27) (803469022129495137770981046170581301261101496891396417650688) (.cut [.back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (27) (200867255532373784442745261542645325315275374222849104412672) (.leaf [.back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 33 1, .fwd 38 1, .fwd 42 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1]) (.cut [.back 27, .fwd 33 1, .fwd 38 1, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (41) (3369993333393829974333376885877453834204643052817571560137951281152) (.leaf [.back 41, .fwd 44 6, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]) (.leaf [.back 41, .fwd 46 4, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]))) (.cut [.back 27, .fwd 33 1, .fwd 38 1, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (41) (3369993333393829974333376885877453834204643052817571560137951281152) (.leaf [.back 41, .fwd 44 6, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]) (.leaf [.back 41, .fwd 46 4, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]))) (.cut [.back 33, .back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 33 1, .fwd 37 2, .fwd 42 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (27) (6277101735386680763835789423207666416102355444464034512896) (.cut [.back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 33 1, .fwd 37 2, .fwd 42 2, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (41) (3369993333393829974333376885877453834204643052817571560137951281152) (.leaf [.back 41, .fwd 44 6, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]) (.leaf [.back 41, .fwd 46 4, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2])) (.cut [.back 27, .fwd 33 6, .fwd 50 4, .fwd 56 4, .fwd 61 4, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 1] (41) (3369993333393829974333376885877453834204643052817571560137951281152) (.leaf [.back 41, .fwd 44 6, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]) (.leaf [.back 41, .fwd 46 4, .fwd 52 2, .fwd 56 1, .fwd 58 2, .fwd 61 1, .fwd 63 2, .fwd 66 1, .fwd 68 1, .fwd 70 2, .fwd 73 2, .fwd 76 2]))))) (.leaf [.back 33, .back 27, .back 26, .back 25, .back 24, .back 23, .back 22, .fwd 22 6, .fwd 33 6, .fwd 42 2, .fwd 45 1, .fwd 48 19, .fwd 68 10]))
def gStep : StepCert := ⟨220, gPlan, [(0, 804193, 47), (1, 804193, 47), (2, 804193, 47), (3, 804193, 47), (4, 804193, 47), (5, 804193, 47), (6, 524289, 71), (7, 984581, 52)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0)], [(13, 524289, 69), (15, 510803, 67)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(804193, 47), (804193, 47), (804193, 47), (804193, 47), (804193, 47), (804193, 47), (524289, 71), (984581, 52)], [(13, 524289, 69), (15, 510803, 67)], 1, [(804193, 47), (804193, 47), (804193, 47), (804193, 47), (804193, 47), (804193, 47), (524289, 71), (984581, 52)], [(13, 524289, 69), (15, 510803, 67)]⟩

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
def stepSource : Source := ⟨8, 11, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 7,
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
    .bin .sub 7 10,
    .bin .sub 8 11,
    .bin .sub 9 12,
    .bin .mul 18 18,
    .bin .mul 19 19,
    .bin .add 21 22,
    .bin .mul 20 20,
    .bin .add 23 24,
    .una .sqrt 25,
    .lit 0x3e112e0be826d695 (4835703278458517) 4835703278458516698824704,
    .bin .add 16 17,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 28 29 30 29,
    .bin .sub 27 26,
    .ite .gt 32 29 30 29,
    .bin .sub 30 33,
    .bin .mul 31 34,
    .bin .max 32 29,
    .bin .add 26 36,
    .bin .mul 15 15,
    .una .rcp 38,
    .bin .mul 14 39,
    .bin .sub 26 13,
    .una .neg 41,
    .bin .mul 6 40,
    .bin .sub 42 43,
    .bin .add 28 40,
    .una .rcp 45,
    .bin .mul 44 46,
    .bin .mul 35 47,
    .una .rcp 37,
    .bin .mul 18 49,
    .bin .mul 48 50,
    .bin .mul 19 49,
    .bin .mul 48 52,
    .bin .mul 20 49,
    .bin .mul 48 54,
    .bin .mul 16 51,
    .bin .mul 16 53,
    .bin .mul 16 55,
    .una .neg 17,
    .bin .mul 51 59,
    .bin .mul 53 59,
    .bin .mul 55 59,
    .bin .sub 30 35,
    .bin .mul 0 63,
    .bin .add 56 64,
    .bin .mul 1 63,
    .bin .add 57 66,
    .bin .mul 2 63,
    .bin .add 58 68,
    .bin .mul 3 63,
    .bin .add 60 70,
    .bin .mul 4 63,
    .bin .add 61 72,
    .bin .mul 5 63,
    .bin .add 62 74,
    .bin .add 6 48,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3fc0000000000000 (1) 8],
  [65, 67, 69, 71, 73, 75, 35, 76], [⟨.ge, 0, 77⟩, ⟨.le, 0, 78⟩, ⟨.ge, 1, 77⟩, ⟨.le, 1, 78⟩, ⟨.ge, 2, 77⟩, ⟨.le, 2, 78⟩, ⟨.ge, 3, 77⟩, ⟨.le, 3, 78⟩, ⟨.ge, 4, 77⟩, ⟨.le, 4, 78⟩, ⟨.ge, 5, 77⟩, ⟨.le, 5, 78⟩, ⟨.ge, 6, 77⟩, ⟨.le, 6, 78⟩, ⟨.ge, 7, 79⟩, ⟨.le, 7, 80⟩, ⟨.ge, 8, 79⟩, ⟨.le, 8, 80⟩, ⟨.ge, 9, 79⟩, ⟨.le, 9, 80⟩, ⟨.ge, 10, 79⟩, ⟨.le, 10, 80⟩, ⟨.ge, 11, 79⟩, ⟨.le, 11, 80⟩, ⟨.ge, 12, 79⟩, ⟨.le, 12, 80⟩, ⟨.ge, 13, 29⟩, ⟨.le, 13, 81⟩, ⟨.ge, 14, 82⟩, ⟨.le, 14, 83⟩, ⟨.ge, 15, 84⟩, ⟨.le, 15, 85⟩, ⟨.ge, 16, 29⟩, ⟨.le, 16, 81⟩, ⟨.ge, 17, 29⟩, ⟨.le, 17, 81⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 57, 58, 62, 63, 53, 59, 64, 67, 68, 71, 74, 54, 55, 56, 60, 61, 65, 66, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
