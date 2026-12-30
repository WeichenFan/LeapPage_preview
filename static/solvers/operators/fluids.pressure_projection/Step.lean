import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 13, [
    .bin .mul 1 10,
    .bin .mul 2 11,
    .bin .add 17 18,
    .bin .mul 3 12,
    .bin .add 19 20,
    .bin .sub 21 6,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 4 23,
    .bin .mul 5 24,
    .bin .add 22 25,
    .bin .mul 10 10,
    .bin .mul 11 11,
    .bin .add 27 28,
    .bin .mul 12 12,
    .bin .add 29 30,
    .bin .add 16 31,
    .lit 0x3fe0000000000000 (1) 2,
    .una .rcp 32,
    .bin .mul 33 34,
    .bin .mul 26 35,
    .bin .add 0 36,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 37 38,
    .bin .mul 10 39,
    .bin .add 13 40,
    .bin .sub 7 41,
    .bin .mul 11 39,
    .bin .add 14 43,
    .bin .sub 8 44,
    .bin .mul 12 39,
    .bin .add 15 46,
    .bin .sub 9 47,
    .lit 0x4060000000000000 (128) 1,
    .lit 0xc050000000000000 (-64) 1,
    .lit 0x4050000000000000 (64) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc060000000000000 (-128) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x4010000000000000 (4) 1],
  [39, 42, 45, 48], [⟨.ge, 0, 38⟩, ⟨.le, 0, 49⟩, ⟨.ge, 1, 50⟩, ⟨.le, 1, 51⟩, ⟨.ge, 2, 50⟩, ⟨.le, 2, 51⟩, ⟨.ge, 3, 50⟩, ⟨.le, 3, 51⟩, ⟨.ge, 4, 38⟩, ⟨.le, 4, 52⟩, ⟨.ge, 5, 23⟩, ⟨.le, 5, 53⟩, ⟨.ge, 6, 54⟩, ⟨.le, 6, 49⟩, ⟨.ge, 7, 50⟩, ⟨.le, 7, 51⟩, ⟨.ge, 8, 50⟩, ⟨.le, 8, 51⟩, ⟨.ge, 9, 50⟩, ⟨.le, 9, 51⟩, ⟨.ge, 10, 55⟩, ⟨.le, 10, 23⟩, ⟨.ge, 11, 55⟩, ⟨.le, 11, 23⟩, ⟨.ge, 12, 55⟩, ⟨.le, 12, 23⟩, ⟨.ge, 13, 54⟩, ⟨.le, 13, 49⟩, ⟨.ge, 14, 54⟩, ⟨.le, 14, 49⟩, ⟨.ge, 15, 54⟩, ⟨.le, 15, 49⟩, ⟨.ge, 16, 56⟩, ⟨.le, 16, 49⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 163, 212, 43, [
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
    .madw 7 1 32 5,
    .ldF 208 7 0,
    .ldF 209 7 8,
    .ldF 210 7 16,
    .ldF 211 7 24,
    .cvta 13 2,
    .madw 15 1 104 13,
    .ldF 33 15 0,
    .ldF 34 15 8,
    .ldF 35 15 16,
    .ldF 36 15 24,
    .ldF 37 15 32,
    .ldF 38 15 40,
    .ldF 39 15 48,
    .ldF 40 15 56,
    .ldF 41 15 64,
    .ldF 42 15 72,
    .ldF 43 15 80,
    .ldF 44 15 88,
    .ldF 45 15 96,
    .immF 110 4607182418800017408,
    .bin .sub 46 33 110,
    .bin .mul 49 34 46,
    .bin .mul 52 39 39,
    .bin .mul 55 40 40,
    .bin .add 58 52 55,
    .bin .mul 61 41 41,
    .bin .add 64 58 61,
    .bin .add 67 45 64,
    .una .rcp 70 67,
    .immF 73 4602678819172646912,
    .bin .mul 72 73 70,
    .immF 76 0,
    .bit .ge 15 33 76,
    .imm32 162 1,
    .and32 16 162 15,
    .immF 78 4611686018427387904,
    .bit .le 19 33 78,
    .and32 20 16 19,
    .bit .ge 23 34 110,
    .and32 24 20 23,
    .immF 82 4620693217682128896,
    .bit .le 27 34 82,
    .and32 28 24 27,
    .immF 120 13862079653046386688,
    .bit .ge 31 35 120,
    .and32 32 28 31,
    .immF 126 4638707616191610880,
    .bit .le 35 35 126,
    .and32 36 32 35,
    .immF 96 13857576053419016192,
    .bit .ge 39 36 96,
    .and32 40 36 39,
    .immF 98 4634204016564240384,
    .bit .le 43 36 98,
    .and32 44 40 43,
    .bit .ge 47 37 96,
    .and32 48 44 47,
    .bit .le 51 37 98,
    .and32 52 48 51,
    .bit .ge 55 38 96,
    .and32 56 52 55,
    .bit .le 59 38 98,
    .and32 60 56 59,
    .immF 108 13830554455654793216,
    .bit .ge 63 39 108,
    .and32 64 60 63,
    .bit .le 67 39 110,
    .and32 68 64 67,
    .bit .ge 71 40 108,
    .and32 72 68 71,
    .bit .le 75 40 110,
    .and32 76 72 75,
    .bit .ge 79 41 108,
    .and32 80 76 79,
    .bit .le 83 41 110,
    .and32 84 80 83,
    .bit .ge 87 42 120,
    .and32 88 84 87,
    .bit .le 91 42 126,
    .and32 92 88 91,
    .bit .ge 95 43 120,
    .and32 96 92 95,
    .bit .le 99 43 126,
    .and32 100 96 99,
    .bit .ge 103 44 120,
    .and32 104 100 103,
    .bit .le 107 44 126,
    .and32 108 104 107,
    .immF 124 4616189618054758400,
    .bit .ge 111 45 124,
    .and32 112 108 111,
    .bit .le 115 45 126,
    .and32 116 112 115,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 162 1,
    .imm32 160 0,
    .movF 204 211,
    .movF 205 210,
    .movF 206 209,
    .movF 207 208], .next⟩,
  ⟨some 3, true, [
    .and32 122 162 116,
    .bin .mul 127 206 39,
    .bin .mul 130 205 40,
    .bin .add 133 127 130,
    .bin .mul 136 204 41,
    .bin .add 139 133 136,
    .bin .sub 142 139 35,
    .bin .add 145 142 49,
    .bin .mul 148 145 72,
    .bin .add 151 207 148,
    .immF 185 0,
    .bin .max 208 151 185,
    .bin .mul 157 39 208,
    .bin .add 160 42 157,
    .bin .sub 209 36 160,
    .bin .mul 166 40 208,
    .bin .add 169 43 166,
    .bin .sub 210 37 169,
    .bin .mul 175 41 208,
    .bin .add 178 44 175,
    .bin .sub 211 38 178,
    .bit .ge 125 207 185,
    .and32 126 122 125,
    .immF 187 4638707616191610880,
    .bit .le 129 207 187,
    .and32 130 126 129,
    .immF 197 13857576053419016192,
    .bit .ge 133 206 197,
    .and32 134 130 133,
    .immF 199 4634204016564240384,
    .bit .le 137 206 199,
    .and32 138 134 137,
    .bit .ge 141 205 197,
    .and32 142 138 141,
    .bit .le 145 205 199,
    .and32 146 142 145,
    .bit .ge 149 204 197,
    .and32 150 146 149,
    .bit .le 153 204 199,
    .and32 162 150 153,
    .add32 160 160 1,
    .setpR .lt 3 160 8,
    .movF 204 211,
    .movF 205 210,
    .movF 206 209,
    .movF 207 208], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 30 3,
    .madw 32 1 32 30,
    .cvta 34 4,
    .madw 36 1 4 34,
    .stF 32 0 208,
    .stF 32 8 209,
    .stF 32 16 210,
    .stF 32 24 211,
    .st32 36 0 162], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 49, 50, 51, 52, 53, 54, 55, 56],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 24, 25, 27, 28, 29, 30, 31, 32, 34, 0, 35, 0, 8, 0, 0, 0, 9, 0, 10, 0, 0, 11, 0, 0, 12, 0, 0, 13, 0, 0, 14, 0, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 0, 32, 0, 33, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 17, 18, 19, 20, 21, 22, 26, 36, 37, 0, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(206, (.val 1)), (39, (.val 10)), (205, (.val 2)), (40, (.val 11)), (204, (.val 3)), (41, (.val 12)), (35, (.val 6)), (49, (.val 25)), (72, (.val 35)), (207, (.val 0)), (42, (.val 13)), (36, (.val 7)), (43, (.val 14)), (37, (.val 8)), (44, (.val 15)), (38, (.val 9))], [(162, (.flg true 0)), (116, (.flg false 17179868928)), (160, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(208, (.val 0)), (209, (.val 1)), (210, (.val 2)), (211, (.val 3))], [(1, .env), (162, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (x37 x38 x39 y0 : ℝ)
    (ex38 : x38 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = (max x37 x38))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x39 := by
  have h35 : (0:ℝ) ≤ x39 := by linear_combination ((le_max_right _ _).trans_eq ex39.symm) - ex38
  have h36 : y0 ≤ x39 := by linear_combination h35 + ey0
  exact h36

/-- pressure coefficient is nonnegative -/
def Fact0 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (0:ℝ) (Graph.row wf s u 21 38 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 39 (.bin .max 37 38) rfl rfl) (by norm_num)

theorem core1 (s0 s1 s2 s3 u0 u1 u2 u6 u7 u8 u12 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x56 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (ex17 : x17 = (s1 * u6))
    (ex18 : x18 = (s2 * u7))
    (ex19 : x19 = (x17 + x18))
    (ex20 : x20 = (s3 * u8))
    (ex21 : x21 = (x19 + x20))
    (ex22 : x22 = (x21 - u2))
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (u0 - x23))
    (ex25 : x25 = (u1 * x24))
    (ex26 : x26 = (x22 + x25))
    (ex27 : x27 = (u6 * u6))
    (ex28 : x28 = (u7 * u7))
    (ex29 : x29 = (x27 + x28))
    (ex30 : x30 = (u8 * u8))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (u12 + x31))
    (ex33 : x33 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex34 : x34 = x32⁻¹)
    (ex35 : x35 = (x33 * x34))
    (ex36 : x36 = (x26 * x35))
    (ex37 : x37 = (s0 + x36))
    (ex38 : x38 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = (max x37 x38))
    (ex56 : x56 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x38 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g32 : x56 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s1 * u6))
    (ey1 : y1 = (s2 * u7))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (s3 * u8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (y4 - u2))
    (ey6 : y6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey7 : y7 = (u0 - y6))
    (ey8 : y8 = (u1 * y7))
    (ey9 : y9 = (y5 + y8))
    (ey10 : y10 = (u6 * u6))
    (ey11 : y11 = (u7 * u7))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (u8 * u8))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (u12 + y14))
    (ey16 : y16 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey17 : y17 = y15⁻¹)
    (ey18 : y18 = (y16 * y17))
    (ey19 : y19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey20 : y20 = (max y9 y19))
    (ey21 : y21 = (y18 * y20))
    (ey22 : y22 = (s0 + y21))
    : x39 ≤ y22 := by
  rcases lt_or_ge y9 y19 with c0 | c0
  · rcases lt_or_ge x37 x38 with c1 | c1
    · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex38
      have h28 : x29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ex29 + ex27 + ex28
      have h29 : x31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex31 + h28 + ex30
      have h30 : x32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex32 + h29
      have h42 : x39 = 0 := by linear_combination (max_no ex39 c1.le) + ex38
      have h43 : y12 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ey12 + ey10 + ey11
      have h44 : y14 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ey14 + h43 + ey13
      have h45 : y15 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ey15 + h44
      have h46 : y15 = x32 := by linear_combination h45 - h30
      have h47 : y17 = x34 := ey17.trans ((congrArg Inv.inv h46).trans ex34.symm)
      have h48 : y18 = 1/2*x34 := by linear_combination ey18 + (y17)*ey16 + (1/2)*h47
      have h49 : y20 = 0 := by linear_combination (max_no ey20 c0.le) + ey19
      have h50 : y21 = 0 := by linear_combination ey21 + (y20)*h48 + (1/2*x34)*h49
      have h51 : y22 = s0 := by linear_combination ey22 + h50
      have h52 : x39 ≤ y22 := by linear_combination h0 + h42 - h51
      exact h52
    · have h20 : (0:ℝ) ≤ -4 + u12 := by linear_combination g32 - ex56
      have h22 : x19 = s1*u6 + s2*u7 := by linear_combination ex19 + ex17 + ex18
      have h23 : x21 = s1*u6 + s2*u7 + s3*u8 := by linear_combination ex21 + h22 + ex20
      have h24 : x22 = s1*u6 + s2*u7 + s3*u8 - u2 := by linear_combination ex22 + h23
      have h25 : x24 = -1 + u0 := by linear_combination ex24 - ex23
      have h26 : x25 = u0*u1 - u1 := by linear_combination ex25 + (u1)*h25
      have h27 : x26 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination ex26 + h24 + h26
      have h28 : x29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ex29 + ex27 + ex28
      have h29 : x31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex31 + h28 + ex30
      have h30 : x32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex32 + h29
      have h31 : x35 = 1/2*x34 := by linear_combination ex35 + (x34)*ex33
      have h32 : x36 = 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ex36 + (x35)*h27 + (s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2)*h31
      have h33 : x37 = s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ex37 + h32
      have h35 : y2 = s1*u6 + s2*u7 := by linear_combination ey2 + ey0 + ey1
      have h36 : y4 = s1*u6 + s2*u7 + s3*u8 := by linear_combination ey4 + h35 + ey3
      have h37 : y5 = s1*u6 + s2*u7 + s3*u8 - u2 := by linear_combination ey5 + h36
      have h38 : y7 = -1 + u0 := by linear_combination ey7 - ey6
      have h39 : y8 = u0*u1 - u1 := by linear_combination ey8 + (u1)*h38
      have h40 : y9 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination ey9 + h37 + h39
      have h41 : (0:ℝ) < -s1*u6 - s2*u7 - s3*u8 - u0*u1 + u1 + u2 := by linear_combination c0 - h40 + ey19
      have h42 : x39 = s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination (max_yes ex39 c1) + h33
      have h43 : y12 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ey12 + ey10 + ey11
      have h44 : y14 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ey14 + h43 + ey13
      have h45 : y15 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ey15 + h44
      have h46 : y15 = x32 := by linear_combination h45 - h30
      have h47 : y17 = x34 := ey17.trans ((congrArg Inv.inv h46).trans ex34.symm)
      have h48 : y18 = 1/2*x34 := by linear_combination ey18 + (y17)*ey16 + (1/2)*h47
      have h49 : y20 = 0 := by linear_combination (max_no ey20 c0.le) + ey19
      have h50 : y21 = 0 := by linear_combination ey21 + (y20)*h48 + (1/2*x34)*h49
      have h51 : y22 = s0 := by linear_combination ey22 + h50
      have h52 : (0:ℝ) < u12 := by linear_combination h20
      have h53 : (0:ℝ) ≤ x27 := by linear_combination (mul_self_nonneg u6) - ex27
      have h55 : (0:ℝ) ≤ x28 := by linear_combination (mul_self_nonneg u7) - ex28
      have h57 : (0:ℝ) ≤ x29 := by linear_combination h53 + h55 - ex29
      have h59 : (0:ℝ) ≤ x30 := by linear_combination (mul_self_nonneg u8) - ex30
      have h61 : (0:ℝ) ≤ x31 := by linear_combination h57 + h59 - ex31
      have h63 : (0:ℝ) < x32 := by linear_combination h52 + h61 - ex32
      have h64 : (0:ℝ) < u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination h63 + h30
      have h65 : (u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))*x34 = 1 := by linear_combination (rcp_rel ex34 h63.ne') + (-x34)*h30
      have h66 : (0:ℝ) ≤ -1/2*s1*u6 - 1/2*s2*u7 - 1/2*s3*u8 - 1/2*u0*u1 + 1/2*u1 + 1/2*u2 := by linear_combination 1/2*h41
      have h67 : (0:ℝ) ≤ -1/2*s1*u6*x34 - 1/2*s2*u7*x34 - 1/2*s3*u8*x34 - 1/2*u0*u1*x34 + 1/2*u1*x34 + 1/2*u2*x34 := nonneg_of_mul (pow_pos h64 1) (by linear_combination h66 + (-((-1/2*s1*u6 - 1/2*s2*u7 - 1/2*s3*u8 - 1/2*u0*u1 + 1/2*u1 + 1/2*u2)*(u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))^(0:ℕ)*(((u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))*x34)^(0:ℕ))))*h65)
      have h68 : x39 ≤ y22 := by linear_combination h67 + h42 - h51
      exact h68
  · rcases lt_or_ge x37 x38 with c1 | c1
    · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex38
      have h20 : (0:ℝ) ≤ -4 + u12 := by linear_combination g32 - ex56
      have h28 : x29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ex29 + ex27 + ex28
      have h29 : x31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex31 + h28 + ex30
      have h30 : x32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex32 + h29
      have h35 : y2 = s1*u6 + s2*u7 := by linear_combination ey2 + ey0 + ey1
      have h36 : y4 = s1*u6 + s2*u7 + s3*u8 := by linear_combination ey4 + h35 + ey3
      have h37 : y5 = s1*u6 + s2*u7 + s3*u8 - u2 := by linear_combination ey5 + h36
      have h38 : y7 = -1 + u0 := by linear_combination ey7 - ey6
      have h39 : y8 = u0*u1 - u1 := by linear_combination ey8 + (u1)*h38
      have h40 : y9 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination ey9 + h37 + h39
      have h41 : (0:ℝ) ≤ s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination c0 - ey19 + h40
      have h42 : (0:ℝ) < u12 := by linear_combination h20
      have h43 : (0:ℝ) ≤ x27 := by linear_combination (mul_self_nonneg u6) - ex27
      have h45 : (0:ℝ) ≤ x28 := by linear_combination (mul_self_nonneg u7) - ex28
      have h47 : (0:ℝ) ≤ x29 := by linear_combination h43 + h45 - ex29
      have h49 : (0:ℝ) ≤ x30 := by linear_combination (mul_self_nonneg u8) - ex30
      have h51 : (0:ℝ) ≤ x31 := by linear_combination h47 + h49 - ex31
      have h53 : (0:ℝ) < x32 := by linear_combination h42 + h51 - ex32
      have h54 : (0:ℝ) < u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination h53 + h30
      have h55 : (u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))*x34 = 1 := by linear_combination (rcp_rel ex34 h53.ne') + (-x34)*h30
      have h58 : x39 = 0 := by linear_combination (max_no ex39 c1.le) + ex38
      have h59 : y12 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ey12 + ey10 + ey11
      have h60 : y14 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ey14 + h59 + ey13
      have h61 : y15 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ey15 + h60
      have h62 : y15 = x32 := by linear_combination h61 - h30
      have h63 : y17 = x34 := ey17.trans ((congrArg Inv.inv h62).trans ex34.symm)
      have h64 : y18 = 1/2*x34 := by linear_combination ey18 + (y17)*ey16 + (1/2)*h63
      have h65 : y20 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination (max_yes ey20 c0) + h40
      have h66 : y21 = 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ey21 + (y20)*h64 + (1/2*x34)*h65
      have h67 : y22 = s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ey22 + h66
      have h68 : (0:ℝ) ≤ s0*u12 + s0*u6^(2:ℕ) + s0*u7^(2:ℕ) + s0*u8^(2:ℕ) + 1/2*s1*u6 + 1/2*s2*u7 + 1/2*s3*u8 + 1/2*u0*u1 - 1/2*u1 - 1/2*u2 := by linear_combination 1/2*h41 + (mul_nonneg h0 h42.le) + (mul_nonneg h0 (sq_nonneg (u6^(1:ℕ)))) + (mul_nonneg h0 (sq_nonneg (u7^(1:ℕ)))) + (mul_nonneg h0 (sq_nonneg (u8^(1:ℕ))))
      have h69 : (0:ℝ) ≤ s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := nonneg_of_mul (pow_pos h54 1) (by linear_combination h68 + (-((1/2*s1*u6 + 1/2*s2*u7 + 1/2*s3*u8 + 1/2*u0*u1 - 1/2*u1 - 1/2*u2)*(u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))^(0:ℕ)*(((u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))*x34)^(0:ℕ))))*h55)
      have h70 : x39 ≤ y22 := by linear_combination h69 + h58 - h67
      exact h70
    · have h22 : x19 = s1*u6 + s2*u7 := by linear_combination ex19 + ex17 + ex18
      have h23 : x21 = s1*u6 + s2*u7 + s3*u8 := by linear_combination ex21 + h22 + ex20
      have h24 : x22 = s1*u6 + s2*u7 + s3*u8 - u2 := by linear_combination ex22 + h23
      have h25 : x24 = -1 + u0 := by linear_combination ex24 - ex23
      have h26 : x25 = u0*u1 - u1 := by linear_combination ex25 + (u1)*h25
      have h27 : x26 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination ex26 + h24 + h26
      have h28 : x29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ex29 + ex27 + ex28
      have h29 : x31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex31 + h28 + ex30
      have h30 : x32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex32 + h29
      have h31 : x35 = 1/2*x34 := by linear_combination ex35 + (x34)*ex33
      have h32 : x36 = 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ex36 + (x35)*h27 + (s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2)*h31
      have h33 : x37 = s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ex37 + h32
      have h35 : y2 = s1*u6 + s2*u7 := by linear_combination ey2 + ey0 + ey1
      have h36 : y4 = s1*u6 + s2*u7 + s3*u8 := by linear_combination ey4 + h35 + ey3
      have h37 : y5 = s1*u6 + s2*u7 + s3*u8 - u2 := by linear_combination ey5 + h36
      have h38 : y7 = -1 + u0 := by linear_combination ey7 - ey6
      have h39 : y8 = u0*u1 - u1 := by linear_combination ey8 + (u1)*h38
      have h40 : y9 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination ey9 + h37 + h39
      have h42 : x39 = s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination (max_yes ex39 c1) + h33
      have h43 : y12 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ey12 + ey10 + ey11
      have h44 : y14 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ey14 + h43 + ey13
      have h45 : y15 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ey15 + h44
      have h46 : y15 = x32 := by linear_combination h45 - h30
      have h47 : y17 = x34 := ey17.trans ((congrArg Inv.inv h46).trans ex34.symm)
      have h48 : y18 = 1/2*x34 := by linear_combination ey18 + (y17)*ey16 + (1/2)*h47
      have h49 : y20 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination (max_yes ey20 c0) + h40
      have h50 : y21 = 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ey21 + (y20)*h48 + (1/2*x34)*h49
      have h51 : y22 = s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ey22 + h50
      have h52 : (0:ℝ) ≤ 0 := by norm_num
      have h53 : x39 ≤ y22 := by linear_combination h52 + h42 - h51
      exact h53

/-- pressure is bounded by the old value plus positive residual -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 0) ≤ ((s 0) + (((1/2:ℝ) * ((u 12) + ((((u 6) * (u 6)) + ((u 7) * (u 7))) + ((u 8) * (u 8))))⁻¹) * (max ((((((s 1) * (u 6)) + ((s 2) * (u 7))) + ((s 3) * (u 8))) - (u 2)) + ((u 1) * ((u 0) - (1:ℝ)))) (0:ℝ))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 12 16 rfl rfl), ← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 0 4 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 56) _ _ _ _ _ _ (1:ℝ) _ _ _ _ _ _ _ _ _ (1/2:ℝ) _ _ (0:ℝ) _ _ _ (Graph.row wf s u 0 17 (.bin .mul 1 10) rfl rfl) (Graph.row wf s u 1 18 (.bin .mul 2 11) rfl rfl) (Graph.row wf s u 2 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 3 20 (.bin .mul 3 12) rfl rfl) (Graph.row wf s u 4 21 (.bin .add 19 20) rfl rfl) (Graph.row wf s u 5 22 (.bin .sub 21 6) rfl rfl) (Graph.row wf s u 6 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 7 24 (.bin .sub 4 23) rfl rfl) (Graph.row wf s u 8 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s u 9 26 (.bin .add 22 25) rfl rfl) (Graph.row wf s u 10 27 (.bin .mul 10 10) rfl rfl) (Graph.row wf s u 11 28 (.bin .mul 11 11) rfl rfl) (Graph.row wf s u 12 29 (.bin .add 27 28) rfl rfl) (Graph.row wf s u 13 30 (.bin .mul 12 12) rfl rfl) (Graph.row wf s u 14 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 15 32 (.bin .add 16 31) rfl rfl) (Graph.row wf s u 16 33 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 17 34 (.una .rcp 32) rfl rfl) (Graph.row wf s u 18 35 (.bin .mul 33 34) rfl rfl) (Graph.row wf s u 19 36 (.bin .mul 26 35) rfl rfl) (Graph.row wf s u 20 37 (.bin .add 0 36) rfl rfl) (Graph.row wf s u 21 38 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 39 (.bin .max 37 38) rfl rfl) (Graph.row wf s u 39 56 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 38⟩ rfl) (h.get 32 ⟨.ge, 16, 56⟩ rfl) rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl (by norm_num) rfl rfl rfl

theorem core2 (s0 s1 s2 s3 u0 u1 u2 u6 u7 u8 u12 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x56 S0 S1 S2 S3 U0 U1 U2 U6 U7 U8 U12 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 X30 X31 X32 X33 X34 X35 X36 X37 X38 X39 : ℝ)
    (ex17 : x17 = (s1 * u6))
    (ex18 : x18 = (s2 * u7))
    (ex19 : x19 = (x17 + x18))
    (ex20 : x20 = (s3 * u8))
    (ex21 : x21 = (x19 + x20))
    (ex22 : x22 = (x21 - u2))
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (u0 - x23))
    (ex25 : x25 = (u1 * x24))
    (ex26 : x26 = (x22 + x25))
    (ex27 : x27 = (u6 * u6))
    (ex28 : x28 = (u7 * u7))
    (ex29 : x29 = (x27 + x28))
    (ex30 : x30 = (u8 * u8))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (u12 + x31))
    (ex33 : x33 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex34 : x34 = x32⁻¹)
    (ex35 : x35 = (x33 * x34))
    (ex36 : x36 = (x26 * x35))
    (ex37 : x37 = (s0 + x36))
    (ex38 : x38 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = (max x37 x38))
    (ex56 : x56 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g32 : x56 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (eS1 : S1 = s1)
    (eS2 : S2 = s2)
    (eS3 : S3 = s3)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU6 : U6 = u6)
    (eU7 : U7 = u7)
    (eU8 : U8 = u8)
    (eU12 : U12 = u12)
    (eX17 : X17 = (S1 * U6))
    (eX18 : X18 = (S2 * U7))
    (eX19 : X19 = (X17 + X18))
    (eX20 : X20 = (S3 * U8))
    (eX21 : X21 = (X19 + X20))
    (eX22 : X22 = (X21 - U2))
    (eX23 : X23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX24 : X24 = (U0 - X23))
    (eX25 : X25 = (U1 * X24))
    (eX26 : X26 = (X22 + X25))
    (eX27 : X27 = (U6 * U6))
    (eX28 : X28 = (U7 * U7))
    (eX29 : X29 = (X27 + X28))
    (eX30 : X30 = (U8 * U8))
    (eX31 : X31 = (X29 + X30))
    (eX32 : X32 = (U12 + X31))
    (eX33 : X33 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (eX34 : X34 = X32⁻¹)
    (eX35 : X35 = (X33 * X34))
    (eX36 : X36 = (X26 * X35))
    (eX37 : X37 = (S0 + X36))
    (eX38 : X38 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX39 : X39 = (max X37 X38))
    (hl : s0 ≤ S0)
    : x39 ≤ X39 := by
  rcases lt_or_ge X37 X38 with c0 | c0
  · rcases lt_or_ge x37 x38 with c1 | c1
    · have h59 : x39 = 0 := by linear_combination (max_no ex39 c1.le) + ex38
      have h60 : X39 = 0 := by linear_combination (max_no eX39 c0.le) + eX38
      have h61 : (0:ℝ) ≤ 0 := by norm_num
      have h62 : x39 ≤ X39 := by linear_combination h61 + h59 - h60
      exact h62
    · have h20 : (0:ℝ) ≤ -4 + u12 := by linear_combination g32 - ex56
      have h22 : x19 = s1*u6 + s2*u7 := by linear_combination ex19 + ex17 + ex18
      have h23 : x21 = s1*u6 + s2*u7 + s3*u8 := by linear_combination ex21 + h22 + ex20
      have h24 : x22 = s1*u6 + s2*u7 + s3*u8 - u2 := by linear_combination ex22 + h23
      have h25 : x24 = -1 + u0 := by linear_combination ex24 - ex23
      have h26 : x25 = u0*u1 - u1 := by linear_combination ex25 + (u1)*h25
      have h27 : x26 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination ex26 + h24 + h26
      have h28 : x29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ex29 + ex27 + ex28
      have h29 : x31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex31 + h28 + ex30
      have h30 : x32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex32 + h29
      have h31 : x35 = 1/2*x34 := by linear_combination ex35 + (x34)*ex33
      have h32 : x36 = 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ex36 + (x35)*h27 + (s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2)*h31
      have h33 : x37 = s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ex37 + h32
      have h35 : (0:ℝ) < u12 := by linear_combination h20
      have h36 : (0:ℝ) ≤ x27 := by linear_combination (mul_self_nonneg u6) - ex27
      have h38 : (0:ℝ) ≤ x28 := by linear_combination (mul_self_nonneg u7) - ex28
      have h40 : (0:ℝ) ≤ x29 := by linear_combination h36 + h38 - ex29
      have h42 : (0:ℝ) ≤ x30 := by linear_combination (mul_self_nonneg u8) - ex30
      have h44 : (0:ℝ) ≤ x31 := by linear_combination h40 + h42 - ex31
      have h46 : (0:ℝ) < x32 := by linear_combination h35 + h44 - ex32
      have h47 : (0:ℝ) < u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination h46 + h30
      have h48 : (u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))*x34 = 1 := by linear_combination (rcp_rel ex34 h46.ne') + (-x34)*h30
      have h52 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
      have h53 : X17 = s1*u6 := by linear_combination eX17 + (U6)*eS1 + (s1)*eU6
      have h54 : X18 = s2*u7 := by linear_combination eX18 + (U7)*eS2 + (s2)*eU7
      have h55 : X19 = s1*u6 + s2*u7 := by linear_combination eX19 + h53 + h54
      have h56 : X20 = s3*u8 := by linear_combination eX20 + (U8)*eS3 + (s3)*eU8
      have h57 : X21 = s1*u6 + s2*u7 + s3*u8 := by linear_combination eX21 + h55 + h56
      have h58 : X22 = s1*u6 + s2*u7 + s3*u8 - u2 := by linear_combination eX22 + h57 - eU2
      have h59 : X24 = -1 + u0 := by linear_combination eX24 + eU0 - eX23
      have h60 : X25 = u0*u1 - u1 := by linear_combination eX25 + (X24)*eU1 + (u1)*h59
      have h61 : X26 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination eX26 + h58 + h60
      have h62 : X27 = u6^(2:ℕ) := by linear_combination eX27 + (U6)*eU6 + (u6)*eU6
      have h63 : X28 = u7^(2:ℕ) := by linear_combination eX28 + (U7)*eU7 + (u7)*eU7
      have h64 : X29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination eX29 + h62 + h63
      have h65 : X30 = u8^(2:ℕ) := by linear_combination eX30 + (U8)*eU8 + (u8)*eU8
      have h66 : X31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination eX31 + h64 + h65
      have h67 : X32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination eX32 + eU12 + h66
      have h68 : X32 = x32 := by linear_combination h67 - h30
      have h69 : X34 = x34 := eX34.trans ((congrArg Inv.inv h68).trans ex34.symm)
      have h70 : X35 = 1/2*x34 := by linear_combination eX35 + (X34)*eX33 + (1/2)*h69
      have h71 : X36 = 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination eX36 + (X35)*h61 + (s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2)*h70
      have h72 : X37 = S0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination eX37 + h71
      have h73 : (0:ℝ) < -S0 - 1/2*s1*u6*x34 - 1/2*s2*u7*x34 - 1/2*s3*u8*x34 - 1/2*u0*u1*x34 + 1/2*u1*x34 + 1/2*u2*x34 := by linear_combination c0 - h72 + eX38
      have h74 : (0:ℝ) < -S0*u12 - S0*u6^(2:ℕ) - S0*u7^(2:ℕ) - S0*u8^(2:ℕ) - 1/2*s1*u6 - 1/2*s2*u7 - 1/2*s3*u8 - 1/2*u0*u1 + 1/2*u1 + 1/2*u2 := by linear_combination (mul_pos (pow_pos h47 1) h73) + ((-1/2*s1*u6 - 1/2*s2*u7 - 1/2*s3*u8 - 1/2*u0*u1 + 1/2*u1 + 1/2*u2)*(u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))^(0:ℕ)*(((u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))*x34)^(0:ℕ)))*h48
      have h75 : x39 = s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination (max_yes ex39 c1) + h33
      have h76 : X39 = 0 := by linear_combination (max_no eX39 c0.le) + eX38
      have h77 : (0:ℝ) ≤ -s0*u12 - s0*u6^(2:ℕ) - s0*u7^(2:ℕ) - s0*u8^(2:ℕ) - 1/2*s1*u6 - 1/2*s2*u7 - 1/2*s3*u8 - 1/2*u0*u1 + 1/2*u1 + 1/2*u2 := by linear_combination h74 + (mul_nonneg h35.le h52) + (mul_nonneg (sq_nonneg (u6^(1:ℕ))) h52) + (mul_nonneg (sq_nonneg (u7^(1:ℕ))) h52) + (mul_nonneg (sq_nonneg (u8^(1:ℕ))) h52)
      have h78 : (0:ℝ) ≤ -s0 - 1/2*s1*u6*x34 - 1/2*s2*u7*x34 - 1/2*s3*u8*x34 - 1/2*u0*u1*x34 + 1/2*u1*x34 + 1/2*u2*x34 := nonneg_of_mul (pow_pos h47 1) (by linear_combination h77 + (-((-1/2*s1*u6 - 1/2*s2*u7 - 1/2*s3*u8 - 1/2*u0*u1 + 1/2*u1 + 1/2*u2)*(u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))^(0:ℕ)*(((u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))*x34)^(0:ℕ))))*h48)
      have h79 : x39 ≤ X39 := by linear_combination h78 + h75 - h76
      exact h79
  · rcases lt_or_ge x37 x38 with c1 | c1
    · have h28 : x29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ex29 + ex27 + ex28
      have h29 : x31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex31 + h28 + ex30
      have h30 : x32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex32 + h29
      have h38 : X17 = s1*u6 := by linear_combination eX17 + (U6)*eS1 + (s1)*eU6
      have h39 : X18 = s2*u7 := by linear_combination eX18 + (U7)*eS2 + (s2)*eU7
      have h40 : X19 = s1*u6 + s2*u7 := by linear_combination eX19 + h38 + h39
      have h41 : X20 = s3*u8 := by linear_combination eX20 + (U8)*eS3 + (s3)*eU8
      have h42 : X21 = s1*u6 + s2*u7 + s3*u8 := by linear_combination eX21 + h40 + h41
      have h43 : X22 = s1*u6 + s2*u7 + s3*u8 - u2 := by linear_combination eX22 + h42 - eU2
      have h44 : X24 = -1 + u0 := by linear_combination eX24 + eU0 - eX23
      have h45 : X25 = u0*u1 - u1 := by linear_combination eX25 + (X24)*eU1 + (u1)*h44
      have h46 : X26 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination eX26 + h43 + h45
      have h47 : X27 = u6^(2:ℕ) := by linear_combination eX27 + (U6)*eU6 + (u6)*eU6
      have h48 : X28 = u7^(2:ℕ) := by linear_combination eX28 + (U7)*eU7 + (u7)*eU7
      have h49 : X29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination eX29 + h47 + h48
      have h50 : X30 = u8^(2:ℕ) := by linear_combination eX30 + (U8)*eU8 + (u8)*eU8
      have h51 : X31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination eX31 + h49 + h50
      have h52 : X32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination eX32 + eU12 + h51
      have h53 : X32 = x32 := by linear_combination h52 - h30
      have h54 : X34 = x34 := eX34.trans ((congrArg Inv.inv h53).trans ex34.symm)
      have h55 : X35 = 1/2*x34 := by linear_combination eX35 + (X34)*eX33 + (1/2)*h54
      have h56 : X36 = 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination eX36 + (X35)*h46 + (s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2)*h55
      have h57 : X37 = S0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination eX37 + h56
      have h58 : (0:ℝ) ≤ S0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination c0 - eX38 + h57
      have h59 : x39 = 0 := by linear_combination (max_no ex39 c1.le) + ex38
      have h60 : X39 = S0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination (max_yes eX39 c0) + h57
      have h61 : x39 ≤ X39 := by linear_combination h58 + h59 - h60
      exact h61
    · have h22 : x19 = s1*u6 + s2*u7 := by linear_combination ex19 + ex17 + ex18
      have h23 : x21 = s1*u6 + s2*u7 + s3*u8 := by linear_combination ex21 + h22 + ex20
      have h24 : x22 = s1*u6 + s2*u7 + s3*u8 - u2 := by linear_combination ex22 + h23
      have h25 : x24 = -1 + u0 := by linear_combination ex24 - ex23
      have h26 : x25 = u0*u1 - u1 := by linear_combination ex25 + (u1)*h25
      have h27 : x26 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination ex26 + h24 + h26
      have h28 : x29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ex29 + ex27 + ex28
      have h29 : x31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex31 + h28 + ex30
      have h30 : x32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex32 + h29
      have h31 : x35 = 1/2*x34 := by linear_combination ex35 + (x34)*ex33
      have h32 : x36 = 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ex36 + (x35)*h27 + (s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2)*h31
      have h33 : x37 = s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ex37 + h32
      have h37 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
      have h38 : X17 = s1*u6 := by linear_combination eX17 + (U6)*eS1 + (s1)*eU6
      have h39 : X18 = s2*u7 := by linear_combination eX18 + (U7)*eS2 + (s2)*eU7
      have h40 : X19 = s1*u6 + s2*u7 := by linear_combination eX19 + h38 + h39
      have h41 : X20 = s3*u8 := by linear_combination eX20 + (U8)*eS3 + (s3)*eU8
      have h42 : X21 = s1*u6 + s2*u7 + s3*u8 := by linear_combination eX21 + h40 + h41
      have h43 : X22 = s1*u6 + s2*u7 + s3*u8 - u2 := by linear_combination eX22 + h42 - eU2
      have h44 : X24 = -1 + u0 := by linear_combination eX24 + eU0 - eX23
      have h45 : X25 = u0*u1 - u1 := by linear_combination eX25 + (X24)*eU1 + (u1)*h44
      have h46 : X26 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination eX26 + h43 + h45
      have h47 : X27 = u6^(2:ℕ) := by linear_combination eX27 + (U6)*eU6 + (u6)*eU6
      have h48 : X28 = u7^(2:ℕ) := by linear_combination eX28 + (U7)*eU7 + (u7)*eU7
      have h49 : X29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination eX29 + h47 + h48
      have h50 : X30 = u8^(2:ℕ) := by linear_combination eX30 + (U8)*eU8 + (u8)*eU8
      have h51 : X31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination eX31 + h49 + h50
      have h52 : X32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination eX32 + eU12 + h51
      have h53 : X32 = x32 := by linear_combination h52 - h30
      have h54 : X34 = x34 := eX34.trans ((congrArg Inv.inv h53).trans ex34.symm)
      have h55 : X35 = 1/2*x34 := by linear_combination eX35 + (X34)*eX33 + (1/2)*h54
      have h56 : X36 = 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination eX36 + (X35)*h46 + (s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2)*h55
      have h57 : X37 = S0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination eX37 + h56
      have h59 : x39 = s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination (max_yes ex39 c1) + h33
      have h60 : X39 = S0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination (max_yes eX39 c0) + h57
      have h61 : x39 ≤ X39 := by linear_combination h37 + h59 - h60
      exact h61

/-- pressure grows with the prior coefficient -/
def Fact2 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 0) ≤ (n' 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact2 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact2
  intro hs hu le
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 56) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (Graph.row wf s u 0 17 (.bin .mul 1 10) rfl rfl) (Graph.row wf s u 1 18 (.bin .mul 2 11) rfl rfl) (Graph.row wf s u 2 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 3 20 (.bin .mul 3 12) rfl rfl) (Graph.row wf s u 4 21 (.bin .add 19 20) rfl rfl) (Graph.row wf s u 5 22 (.bin .sub 21 6) rfl rfl) (Graph.row wf s u 6 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 7 24 (.bin .sub 4 23) rfl rfl) (Graph.row wf s u 8 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s u 9 26 (.bin .add 22 25) rfl rfl) (Graph.row wf s u 10 27 (.bin .mul 10 10) rfl rfl) (Graph.row wf s u 11 28 (.bin .mul 11 11) rfl rfl) (Graph.row wf s u 12 29 (.bin .add 27 28) rfl rfl) (Graph.row wf s u 13 30 (.bin .mul 12 12) rfl rfl) (Graph.row wf s u 14 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 15 32 (.bin .add 16 31) rfl rfl) (Graph.row wf s u 16 33 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 17 34 (.una .rcp 32) rfl rfl) (Graph.row wf s u 18 35 (.bin .mul 33 34) rfl rfl) (Graph.row wf s u 19 36 (.bin .mul 26 35) rfl rfl) (Graph.row wf s u 20 37 (.bin .add 0 36) rfl rfl) (Graph.row wf s u 21 38 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 39 (.bin .max 37 38) rfl rfl) (Graph.row wf s u 39 56 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 32 ⟨.ge, 16, 56⟩ rfl) ((Graph.state wf s' u' 1 rfl).trans ((hs 1 (by decide)).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.state wf s' u' 2 rfl).trans ((hs 2 (by decide)).trans (Graph.state wf s u 2 rfl).symm)) ((Graph.state wf s' u' 3 rfl).trans ((hs 3 (by decide)).trans (Graph.state wf s u 3 rfl).symm)) ((Graph.input wf s' u' 0 4 rfl rfl).trans ((hu 0).trans (Graph.input wf s u 0 4 rfl rfl).symm)) ((Graph.input wf s' u' 1 5 rfl rfl).trans ((hu 1).trans (Graph.input wf s u 1 5 rfl rfl).symm)) ((Graph.input wf s' u' 2 6 rfl rfl).trans ((hu 2).trans (Graph.input wf s u 2 6 rfl rfl).symm)) ((Graph.input wf s' u' 6 10 rfl rfl).trans ((hu 6).trans (Graph.input wf s u 6 10 rfl rfl).symm)) ((Graph.input wf s' u' 7 11 rfl rfl).trans ((hu 7).trans (Graph.input wf s u 7 11 rfl rfl).symm)) ((Graph.input wf s' u' 8 12 rfl rfl).trans ((hu 8).trans (Graph.input wf s u 8 12 rfl rfl).symm)) ((Graph.input wf s' u' 12 16 rfl rfl).trans ((hu 12).trans (Graph.input wf s u 12 16 rfl rfl).symm)) (Graph.row wf s' u' 0 17 (.bin .mul 1 10) rfl rfl) (Graph.row wf s' u' 1 18 (.bin .mul 2 11) rfl rfl) (Graph.row wf s' u' 2 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s' u' 3 20 (.bin .mul 3 12) rfl rfl) (Graph.row wf s' u' 4 21 (.bin .add 19 20) rfl rfl) (Graph.row wf s' u' 5 22 (.bin .sub 21 6) rfl rfl) (Graph.row wf s' u' 6 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s' u' 7 24 (.bin .sub 4 23) rfl rfl) (Graph.row wf s' u' 8 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s' u' 9 26 (.bin .add 22 25) rfl rfl) (Graph.row wf s' u' 10 27 (.bin .mul 10 10) rfl rfl) (Graph.row wf s' u' 11 28 (.bin .mul 11 11) rfl rfl) (Graph.row wf s' u' 12 29 (.bin .add 27 28) rfl rfl) (Graph.row wf s' u' 13 30 (.bin .mul 12 12) rfl rfl) (Graph.row wf s' u' 14 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s' u' 15 32 (.bin .add 16 31) rfl rfl) (Graph.row wf s' u' 16 33 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s' u' 17 34 (.una .rcp 32) rfl rfl) (Graph.row wf s' u' 18 35 (.bin .mul 33 34) rfl rfl) (Graph.row wf s' u' 19 36 (.bin .mul 26 35) rfl rfl) (Graph.row wf s' u' 20 37 (.bin .add 0 36) rfl rfl) (Graph.row wf s' u' 21 38 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s' u' 22 39 (.bin .max 37 38) rfl rfl) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

theorem core3 (s0 s1 s2 s3 u0 u1 u2 u6 u7 u8 u12 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x56 S0 S1 S2 S3 U0 U1 U2 U6 U7 U8 U12 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 X30 X31 X32 X33 X34 X35 X36 X37 X38 X39 : ℝ)
    (ex17 : x17 = (s1 * u6))
    (ex18 : x18 = (s2 * u7))
    (ex19 : x19 = (x17 + x18))
    (ex20 : x20 = (s3 * u8))
    (ex21 : x21 = (x19 + x20))
    (ex22 : x22 = (x21 - u2))
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (u0 - x23))
    (ex25 : x25 = (u1 * x24))
    (ex26 : x26 = (x22 + x25))
    (ex27 : x27 = (u6 * u6))
    (ex28 : x28 = (u7 * u7))
    (ex29 : x29 = (x27 + x28))
    (ex30 : x30 = (u8 * u8))
    (ex31 : x31 = (x29 + x30))
    (ex32 : x32 = (u12 + x31))
    (ex33 : x33 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex34 : x34 = x32⁻¹)
    (ex35 : x35 = (x33 * x34))
    (ex36 : x36 = (x26 * x35))
    (ex37 : x37 = (s0 + x36))
    (ex38 : x38 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = (max x37 x38))
    (ex56 : x56 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (g32 : x56 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eS1 : S1 = s1)
    (eS2 : S2 = s2)
    (eS3 : S3 = s3)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU6 : U6 = u6)
    (eU7 : U7 = u7)
    (eU8 : U8 = u8)
    (eU12 : U12 = u12)
    (eX17 : X17 = (S1 * U6))
    (eX18 : X18 = (S2 * U7))
    (eX19 : X19 = (X17 + X18))
    (eX20 : X20 = (S3 * U8))
    (eX21 : X21 = (X19 + X20))
    (eX22 : X22 = (X21 - U2))
    (eX23 : X23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX24 : X24 = (U0 - X23))
    (eX25 : X25 = (U1 * X24))
    (eX26 : X26 = (X22 + X25))
    (eX27 : X27 = (U6 * U6))
    (eX28 : X28 = (U7 * U7))
    (eX29 : X29 = (X27 + X28))
    (eX30 : X30 = (U8 * U8))
    (eX31 : X31 = (X29 + X30))
    (eX32 : X32 = (U12 + X31))
    (eX33 : X33 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (eX34 : X34 = X32⁻¹)
    (eX35 : X35 = (X33 * X34))
    (eX36 : X36 = (X26 * X35))
    (eX37 : X37 = (S0 + X36))
    (eX38 : X38 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX39 : X39 = (max X37 X38))
    (hl : u2 ≤ U2)
    : X39 ≤ x39 := by
  rcases lt_or_ge X37 X38 with c0 | c0
  · have h44 : X39 = 0 := by linear_combination (max_no eX39 c0.le) + eX38
    have h60 : (0:ℝ) ≤ x39 := by linear_combination ((le_max_right _ _).trans_eq ex39.symm) - ex38
    have h61 : X39 ≤ x39 := by linear_combination h60 + h44
    exact h61
  · have h20 : (0:ℝ) ≤ -4 + u12 := by linear_combination g32 - ex56
    have h22 : x19 = s1*u6 + s2*u7 := by linear_combination ex19 + ex17 + ex18
    have h23 : x21 = s1*u6 + s2*u7 + s3*u8 := by linear_combination ex21 + h22 + ex20
    have h24 : x22 = s1*u6 + s2*u7 + s3*u8 - u2 := by linear_combination ex22 + h23
    have h25 : x24 = -1 + u0 := by linear_combination ex24 - ex23
    have h26 : x25 = u0*u1 - u1 := by linear_combination ex25 + (u1)*h25
    have h27 : x26 = s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2 := by linear_combination ex26 + h24 + h26
    have h28 : x29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination ex29 + ex27 + ex28
    have h29 : x31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex31 + h28 + ex30
    have h30 : x32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination ex32 + h29
    have h31 : x35 = 1/2*x34 := by linear_combination ex35 + (x34)*ex33
    have h32 : x36 = 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ex36 + (x35)*h27 + (s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 - u2)*h31
    have h33 : x37 = s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 - 1/2*u2*x34 := by linear_combination ex37 + h32
    have h34 : (0:ℝ) < u12 := by linear_combination h20
    have h35 : (0:ℝ) ≤ x27 := by linear_combination (mul_self_nonneg u6) - ex27
    have h37 : (0:ℝ) ≤ x28 := by linear_combination (mul_self_nonneg u7) - ex28
    have h39 : (0:ℝ) ≤ x29 := by linear_combination h35 + h37 - ex29
    have h41 : (0:ℝ) ≤ x30 := by linear_combination (mul_self_nonneg u8) - ex30
    have h43 : (0:ℝ) ≤ x31 := by linear_combination h39 + h41 - ex31
    have h45 : (0:ℝ) < x32 := by linear_combination h34 + h43 - ex32
    have h46 : (0:ℝ) < u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination h45 + h30
    have h47 : (u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))*x34 = 1 := by linear_combination (rcp_rel ex34 h45.ne') + (-x34)*h30
    have h51 : (0:ℝ) ≤ U2 - u2 := by linear_combination hl
    have h52 : X17 = s1*u6 := by linear_combination eX17 + (U6)*eS1 + (s1)*eU6
    have h53 : X18 = s2*u7 := by linear_combination eX18 + (U7)*eS2 + (s2)*eU7
    have h54 : X19 = s1*u6 + s2*u7 := by linear_combination eX19 + h52 + h53
    have h55 : X20 = s3*u8 := by linear_combination eX20 + (U8)*eS3 + (s3)*eU8
    have h56 : X21 = s1*u6 + s2*u7 + s3*u8 := by linear_combination eX21 + h54 + h55
    have h57 : X22 = -U2 + s1*u6 + s2*u7 + s3*u8 := by linear_combination eX22 + h56
    have h58 : X24 = -1 + u0 := by linear_combination eX24 + eU0 - eX23
    have h59 : X25 = u0*u1 - u1 := by linear_combination eX25 + (X24)*eU1 + (u1)*h58
    have h60 : X26 = -U2 + s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1 := by linear_combination eX26 + h57 + h59
    have h61 : X27 = u6^(2:ℕ) := by linear_combination eX27 + (U6)*eU6 + (u6)*eU6
    have h62 : X28 = u7^(2:ℕ) := by linear_combination eX28 + (U7)*eU7 + (u7)*eU7
    have h63 : X29 = u6^(2:ℕ) + u7^(2:ℕ) := by linear_combination eX29 + h61 + h62
    have h64 : X30 = u8^(2:ℕ) := by linear_combination eX30 + (U8)*eU8 + (u8)*eU8
    have h65 : X31 = u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination eX31 + h63 + h64
    have h66 : X32 = u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ) := by linear_combination eX32 + eU12 + h65
    have h67 : X32 = x32 := by linear_combination h66 - h30
    have h68 : X34 = x34 := eX34.trans ((congrArg Inv.inv h67).trans ex34.symm)
    have h69 : X35 = 1/2*x34 := by linear_combination eX35 + (X34)*eX33 + (1/2)*h68
    have h70 : X36 = -1/2*U2*x34 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 := by linear_combination eX36 + (X35)*h60 + (-U2 + s1*u6 + s2*u7 + s3*u8 + u0*u1 - u1)*h69
    have h71 : X37 = -1/2*U2*x34 + s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 := by linear_combination eX37 + eS0 + h70
    have h73 : X39 = -1/2*U2*x34 + s0 + 1/2*s1*u6*x34 + 1/2*s2*u7*x34 + 1/2*s3*u8*x34 + 1/2*u0*u1*x34 - 1/2*u1*x34 := by linear_combination (max_yes eX39 c0) + h71
    have h74 : (0:ℝ) ≤ -s0 - 1/2*s1*u6*x34 - 1/2*s2*u7*x34 - 1/2*s3*u8*x34 - 1/2*u0*u1*x34 + 1/2*u1*x34 + 1/2*u2*x34 + x39 := by linear_combination ((le_max_left _ _).trans_eq ex39.symm) - h33
    have h77 : (0:ℝ) ≤ -s0*u12 - s0*u6^(2:ℕ) - s0*u7^(2:ℕ) - s0*u8^(2:ℕ) - 1/2*s1*u6 - 1/2*s2*u7 - 1/2*s3*u8 - 1/2*u0*u1 + 1/2*u1 + u12*x39 + 1/2*u2 + u6^(2:ℕ)*x39 + u7^(2:ℕ)*x39 + u8^(2:ℕ)*x39 := by linear_combination (mul_nonneg (pow_pos h46 1).le h74) + ((-1/2*s1*u6 - 1/2*s2*u7 - 1/2*s3*u8 - 1/2*u0*u1 + 1/2*u1 + 1/2*u2)*(u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))^(0:ℕ)*(((u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))*x34)^(0:ℕ)))*h47
    have h83 : (0:ℝ) ≤ 1/2*U2 - s0*u12 - s0*u6^(2:ℕ) - s0*u7^(2:ℕ) - s0*u8^(2:ℕ) - 1/2*s1*u6 - 1/2*s2*u7 - 1/2*s3*u8 - 1/2*u0*u1 + 1/2*u1 + u12*x39 + u6^(2:ℕ)*x39 + u7^(2:ℕ)*x39 + u8^(2:ℕ)*x39 := by linear_combination 1/2*h51 + h77
    have h84 : (0:ℝ) ≤ 1/2*U2*x34 - s0 - 1/2*s1*u6*x34 - 1/2*s2*u7*x34 - 1/2*s3*u8*x34 - 1/2*u0*u1*x34 + 1/2*u1*x34 + x39 := nonneg_of_mul (pow_pos h46 1) (by linear_combination h83 + (-((1/2*U2 - 1/2*s1*u6 - 1/2*s2*u7 - 1/2*s3*u8 - 1/2*u0*u1 + 1/2*u1)*(u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))^(0:ℕ)*(((u12 + u6^(2:ℕ) + u7^(2:ℕ) + u8^(2:ℕ))*x34)^(0:ℕ))))*h47)
    have h85 : X39 ≤ x39 := by linear_combination h84 + h73
    exact h85

/-- pressure falls with the neighbour velocity term -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 2 → u' i = u i) → u 2 ≤ u' 2 → (n' 0) ≤ (n 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 56) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (Graph.row wf s u 0 17 (.bin .mul 1 10) rfl rfl) (Graph.row wf s u 1 18 (.bin .mul 2 11) rfl rfl) (Graph.row wf s u 2 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 3 20 (.bin .mul 3 12) rfl rfl) (Graph.row wf s u 4 21 (.bin .add 19 20) rfl rfl) (Graph.row wf s u 5 22 (.bin .sub 21 6) rfl rfl) (Graph.row wf s u 6 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 7 24 (.bin .sub 4 23) rfl rfl) (Graph.row wf s u 8 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s u 9 26 (.bin .add 22 25) rfl rfl) (Graph.row wf s u 10 27 (.bin .mul 10 10) rfl rfl) (Graph.row wf s u 11 28 (.bin .mul 11 11) rfl rfl) (Graph.row wf s u 12 29 (.bin .add 27 28) rfl rfl) (Graph.row wf s u 13 30 (.bin .mul 12 12) rfl rfl) (Graph.row wf s u 14 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s u 15 32 (.bin .add 16 31) rfl rfl) (Graph.row wf s u 16 33 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 17 34 (.una .rcp 32) rfl rfl) (Graph.row wf s u 18 35 (.bin .mul 33 34) rfl rfl) (Graph.row wf s u 19 36 (.bin .mul 26 35) rfl rfl) (Graph.row wf s u 20 37 (.bin .add 0 36) rfl rfl) (Graph.row wf s u 21 38 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 39 (.bin .max 37 38) rfl rfl) (Graph.row wf s u 39 56 (.lit 0x4010000000000000 (4) 1) rfl rfl) (h.get 32 ⟨.ge, 16, 56⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.state wf s' u' 1 rfl).trans ((hs 1).trans (Graph.state wf s u 1 rfl).symm)) ((Graph.state wf s' u' 2 rfl).trans ((hs 2).trans (Graph.state wf s u 2 rfl).symm)) ((Graph.state wf s' u' 3 rfl).trans ((hs 3).trans (Graph.state wf s u 3 rfl).symm)) ((Graph.input wf s' u' 0 4 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 4 rfl rfl).symm)) ((Graph.input wf s' u' 1 5 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 5 rfl rfl).symm)) ((Graph.input wf s' u' 6 10 rfl rfl).trans ((hu 6 (by decide)).trans (Graph.input wf s u 6 10 rfl rfl).symm)) ((Graph.input wf s' u' 7 11 rfl rfl).trans ((hu 7 (by decide)).trans (Graph.input wf s u 7 11 rfl rfl).symm)) ((Graph.input wf s' u' 8 12 rfl rfl).trans ((hu 8 (by decide)).trans (Graph.input wf s u 8 12 rfl rfl).symm)) ((Graph.input wf s' u' 12 16 rfl rfl).trans ((hu 12 (by decide)).trans (Graph.input wf s u 12 16 rfl rfl).symm)) (Graph.row wf s' u' 0 17 (.bin .mul 1 10) rfl rfl) (Graph.row wf s' u' 1 18 (.bin .mul 2 11) rfl rfl) (Graph.row wf s' u' 2 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s' u' 3 20 (.bin .mul 3 12) rfl rfl) (Graph.row wf s' u' 4 21 (.bin .add 19 20) rfl rfl) (Graph.row wf s' u' 5 22 (.bin .sub 21 6) rfl rfl) (Graph.row wf s' u' 6 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s' u' 7 24 (.bin .sub 4 23) rfl rfl) (Graph.row wf s' u' 8 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s' u' 9 26 (.bin .add 22 25) rfl rfl) (Graph.row wf s' u' 10 27 (.bin .mul 10 10) rfl rfl) (Graph.row wf s' u' 11 28 (.bin .mul 11 11) rfl rfl) (Graph.row wf s' u' 12 29 (.bin .add 27 28) rfl rfl) (Graph.row wf s' u' 13 30 (.bin .mul 12 12) rfl rfl) (Graph.row wf s' u' 14 31 (.bin .add 29 30) rfl rfl) (Graph.row wf s' u' 15 32 (.bin .add 16 31) rfl rfl) (Graph.row wf s' u' 16 33 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s' u' 17 34 (.una .rcp 32) rfl rfl) (Graph.row wf s' u' 18 35 (.bin .mul 33 34) rfl rfl) (Graph.row wf s' u' 19 36 (.bin .mul 26 35) rfl rfl) (Graph.row wf s' u' 20 37 (.bin .add 0 36) rfl rfl) (Graph.row wf s' u' 21 38 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s' u' 22 39 (.bin .max 37 38) rfl rfl) ((Graph.input wf s u 2 6 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 2 6 rfl rfl).symm))

theorem core4 (u3 u6 u9 x39 x40 x41 x42 y0 y1 y2 : ℝ)
    (ex40 : x40 = (u6 * x39))
    (ex41 : x41 = (u9 + x40))
    (ex42 : x42 = (u3 - x41))
    (ey0 : y0 = (x39 * u6))
    (ey1 : y1 = (x42 + y0))
    (ey2 : y2 = (u9 + y1))
    : y2 = u3 := by
  have h40 : x41 = u6*x39 + u9 := by linear_combination ex41 + ex40
  have h41 : x42 = u3 - u6*x39 - u9 := by linear_combination ex42 - h40
  have h42 : y1 = u3 - u9 := by linear_combination ey1 + h41 + ey0
  have h43 : y2 = u3 := by linear_combination ey2 + h42
  exact h43

/-- velocity balance 0 -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((u 9) + ((n 1) + ((n 0) * (u 6)))) = (u 3)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 9 13 rfl rfl), ← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl)]
  exact core4 (g.valR s u 7) (g.valR s u 10) (g.valR s u 13) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) _ _ _ (Graph.row wf s u 23 40 (.bin .mul 10 39) rfl rfl) (Graph.row wf s u 24 41 (.bin .add 13 40) rfl rfl) (Graph.row wf s u 25 42 (.bin .sub 7 41) rfl rfl) rfl rfl rfl

theorem core5 (u4 u7 u10 x39 x43 x44 x45 y0 y1 y2 : ℝ)
    (ex43 : x43 = (u7 * x39))
    (ex44 : x44 = (u10 + x43))
    (ex45 : x45 = (u4 - x44))
    (ey0 : y0 = (x39 * u7))
    (ey1 : y1 = (x45 + y0))
    (ey2 : y2 = (u10 + y1))
    : y2 = u4 := by
  have h40 : x44 = u10 + u7*x39 := by linear_combination ex44 + ex43
  have h41 : x45 = -u10 + u4 - u7*x39 := by linear_combination ex45 - h40
  have h42 : y1 = -u10 + u4 := by linear_combination ey1 + h41 + ey0
  have h43 : y2 = u4 := by linear_combination ey2 + h42
  exact h43

/-- velocity balance 1 -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((u 10) + ((n 2) + ((n 0) * (u 7)))) = (u 4)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 10 14 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl)]
  exact core5 (g.valR s u 8) (g.valR s u 11) (g.valR s u 14) (g.valR s u 39) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) _ _ _ (Graph.row wf s u 26 43 (.bin .mul 11 39) rfl rfl) (Graph.row wf s u 27 44 (.bin .add 14 43) rfl rfl) (Graph.row wf s u 28 45 (.bin .sub 8 44) rfl rfl) rfl rfl rfl

theorem core6 (u5 u8 u11 x39 x46 x47 x48 y0 y1 y2 : ℝ)
    (ex46 : x46 = (u8 * x39))
    (ex47 : x47 = (u11 + x46))
    (ex48 : x48 = (u5 - x47))
    (ey0 : y0 = (x39 * u8))
    (ey1 : y1 = (x48 + y0))
    (ey2 : y2 = (u11 + y1))
    : y2 = u5 := by
  have h40 : x47 = u11 + u8*x39 := by linear_combination ex47 + ex46
  have h41 : x48 = -u11 + u5 - u8*x39 := by linear_combination ex48 - h40
  have h42 : y1 = -u11 + u5 := by linear_combination ey1 + h41 + ey0
  have h43 : y2 = u5 := by linear_combination ey2 + h42
  exact h43

/-- velocity balance 2 -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((u 11) + ((n 3) + ((n 0) * (u 8)))) = (u 5)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 11 15 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl)]
  exact core6 (g.valR s u 9) (g.valR s u 12) (g.valR s u 15) (g.valR s u 39) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) _ _ _ (Graph.row wf s u 29 46 (.bin .mul 12 39) rfl rfl) (Graph.row wf s u 30 47 (.bin .add 15 46) rfl rfl) (Graph.row wf s u 31 48 (.bin .sub 9 47) rfl rfl) rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact2 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fun _ _ h' => fact2 h h', fun _ _ h' => fact3 h h', fact4 h, fact5 h, fact6 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 17 40])
def gStep : StepCert := ⟨100, gPlan, [(0, 617473, 63), (1, 732161, 62), (2, 732161, 62), (3, 732161, 62)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(617473, 63), (732161, 62), (732161, 62), (732161, 62)], [], 1, [(617473, 63), (732161, 62), (732161, 62), (732161, 62)], []⟩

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
def stepSource : Source := ⟨4, 13, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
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
    .bin .mul 1 10,
    .bin .mul 2 11,
    .bin .add 17 18,
    .bin .mul 3 12,
    .bin .add 19 20,
    .bin .sub 21 6,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 4 23,
    .bin .mul 5 24,
    .bin .add 22 25,
    .bin .mul 10 10,
    .bin .mul 11 11,
    .bin .add 27 28,
    .bin .mul 12 12,
    .bin .add 29 30,
    .bin .add 16 31,
    .lit 0x3fe0000000000000 (1) 2,
    .una .rcp 32,
    .bin .mul 33 34,
    .bin .mul 26 35,
    .bin .add 0 36,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 37 38,
    .bin .mul 10 39,
    .bin .add 13 40,
    .bin .sub 7 41,
    .bin .mul 11 39,
    .bin .add 14 43,
    .bin .sub 8 44,
    .bin .mul 12 39,
    .bin .add 15 46,
    .bin .sub 9 47,
    .lit 0x4060000000000000 (128) 1,
    .lit 0xc050000000000000 (-64) 1,
    .lit 0x4050000000000000 (64) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc060000000000000 (-128) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x4010000000000000 (4) 1],
  [39, 42, 45, 48], [⟨.ge, 0, 38⟩, ⟨.le, 0, 49⟩, ⟨.ge, 1, 50⟩, ⟨.le, 1, 51⟩, ⟨.ge, 2, 50⟩, ⟨.le, 2, 51⟩, ⟨.ge, 3, 50⟩, ⟨.le, 3, 51⟩, ⟨.ge, 4, 38⟩, ⟨.le, 4, 52⟩, ⟨.ge, 5, 23⟩, ⟨.le, 5, 53⟩, ⟨.ge, 6, 54⟩, ⟨.le, 6, 49⟩, ⟨.ge, 7, 50⟩, ⟨.le, 7, 51⟩, ⟨.ge, 8, 50⟩, ⟨.le, 8, 51⟩, ⟨.ge, 9, 50⟩, ⟨.le, 9, 51⟩, ⟨.ge, 10, 55⟩, ⟨.le, 10, 23⟩, ⟨.ge, 11, 55⟩, ⟨.le, 11, 23⟩, ⟨.ge, 12, 55⟩, ⟨.le, 12, 23⟩, ⟨.ge, 13, 54⟩, ⟨.le, 13, 49⟩, ⟨.ge, 14, 54⟩, ⟨.le, 14, 49⟩, ⟨.ge, 15, 54⟩, ⟨.le, 15, 49⟩, ⟨.ge, 16, 56⟩, ⟨.le, 16, 49⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
