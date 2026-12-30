import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨5, 2, [
    .bin .add 0 6,
    .una .rcp 5,
    .bin .mul 7 8,
    .lit 0x4100000000000000 (131072) 1,
    .lit 0x3ee0000000000000 (1) 131072,
    .bin .mul 9 11,
    .lit 0x4040000000000000 (32) 1,
    .bin .mul 12 13,
    .lit 0x4070000000000000 (256) 1,
    .bin .add 14 15,
    .bin .sub 9 10,
    .lit 0x4072000000000000 (288) 1,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 17 19 18 16,
    .lit 0x4118000000000000 (393216) 1,
    .bin .sub 9 21,
    .lit 0x3ec0000000000000 (1) 524288,
    .bin .mul 22 23,
    .lit 0x4060000000000000 (128) 1,
    .bin .mul 24 25,
    .bin .add 18 26,
    .ite .gt 22 19 27 20,
    .lit 0x412c000000000000 (917504) 1,
    .bin .sub 9 29,
    .lit 0x407a000000000000 (416) 1,
    .ite .gt 30 19 31 28,
    .lit 0x4147000000000000 (3014656) 1,
    .bin .sub 9 33,
    .bin .mul 11 34,
    .bin .mul 13 35,
    .bin .add 31 36,
    .ite .gt 34 19 37 32,
    .lit 0x3ed0000000000000 (1) 262144,
    .bin .mul 17 39,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 17 19 40 19,
    .ite .gt 22 19 41 42,
    .lit 0x3ea0000000000000 (1) 2097152,
    .bin .mul 30 44,
    .una .neg 45,
    .bin .add 41 46,
    .ite .gt 30 19 47 43,
    .ite .gt 34 19 19 48,
    .ite .gt 30 19 45 19,
    .ite .gt 34 19 41 50,
    .una .neg 9,
    .ite .gt 52 19 41 19,
    .lit 0x4148000000000000 (3145728) 1,
    .bin .sub 9 54,
    .ite .gt 55 19 41 19,
    .bin .add 53 56,
    .bin .add 4 57,
    .ite .gt 58 19 41 19,
    .lit 0x4120000000000000 (524288) 1,
    .lit 0x4144000000000000 (2621440) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc120000000000000 (-524288) 1],
  [7, 38, 49, 51, 59], [⟨.ge, 0, 60⟩, ⟨.le, 0, 61⟩, ⟨.ge, 4, 19⟩, ⟨.le, 4, 19⟩, ⟨.ge, 5, 41⟩, ⟨.le, 5, 62⟩, ⟨.ge, 6, 63⟩, ⟨.le, 6, 60⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 189, 34, [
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
    .madw 7 1 40 5,
    .ldF 184 7 0,
    .ldF 185 7 8,
    .ldF 186 7 16,
    .ldF 187 7 24,
    .ldF 188 7 32,
    .cvta 14 2,
    .madw 16 1 16 14,
    .ldF 25 16 0,
    .ldF 26 16 8,
    .una .rcp 27 25,
    .immF 30 4607182418800017408,
    .bit .ge 15 25 30,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 32 4620693217682128896,
    .bit .le 19 25 32,
    .and32 20 16 19,
    .immF 34 13916122848574832640,
    .bit .ge 23 26 34,
    .and32 24 20 23,
    .immF 36 4692750811720056832,
    .bit .le 27 26 36,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0,
    .movF 182 188,
    .movF 183 184], .next⟩,
  ⟨some 3, true, [
    .and32 34 58 28,
    .bin .add 184 183 26,
    .bin .mul 40 184 27,
    .immF 89 4530621225134718976,
    .bin .mul 43 40 89,
    .immF 92 4629700416936869888,
    .bin .mul 46 43 92,
    .immF 51 4643211215818981376,
    .bin .add 49 46 51,
    .immF 54 4683743612465315840,
    .bin .sub 52 40 54,
    .immF 176 0,
    .immF 70 4643774165772402688,
    .sel .gt 55 52 176 70 49,
    .immF 62 4690499011906371584,
    .bin .sub 60 40 62,
    .immF 65 4521614025879977984,
    .bin .mul 63 60 65,
    .immF 68 4638707616191610880,
    .bin .mul 66 63 68,
    .bin .add 69 70 66,
    .sel .gt 72 60 176 69 55,
    .immF 79 4696128511440584704,
    .bin .sub 77 40 79,
    .immF 95 4646025965586087936,
    .sel .gt 80 77 176 95 72,
    .immF 87 4703728335811772416,
    .bin .sub 85 40 87,
    .bin .mul 88 89 85,
    .bin .mul 91 92 88,
    .bin .add 94 95 91,
    .sel .gt 185 85 176 94 80,
    .immF 104 4526117625507348480,
    .bin .mul 102 52 104,
    .sel .gt 105 52 176 102 176,
    .immF 167 4607182418800017408,
    .sel .gt 110 60 176 167 105,
    .immF 117 4512606826625236992,
    .bin .mul 115 77 117,
    .una .neg 118 115,
    .bin .add 120 167 118,
    .sel .gt 123 77 176 120 110,
    .sel .gt 186 85 176 176 123,
    .sel .gt 133 77 176 115 176,
    .sel .gt 187 85 176 167 133,
    .una .neg 143 40,
    .sel .gt 145 143 176 167 176,
    .immF 152 4704009810788483072,
    .bin .sub 150 40 152,
    .sel .gt 153 150 176 167 176,
    .bin .add 158 145 153,
    .bin .add 161 182 158,
    .sel .gt 188 161 176 167 176,
    .immF 170 4692750811720056832,
    .bit .ge 37 183 170,
    .and32 38 34 37,
    .immF 172 4702883910881640448,
    .bit .le 41 183 172,
    .and32 42 38 41,
    .bit .ge 45 182 176,
    .and32 46 42 45,
    .bit .le 49 182 176,
    .and32 58 46 49,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 182 188,
    .movF 183 184], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 20 3,
    .madw 22 1 40 20,
    .cvta 24 4,
    .madw 26 1 4 24,
    .stF 22 0 184,
    .stF 22 8 185,
    .stF 22 16 186,
    .stF 22 24 187,
    .stF 22 32 188,
    .st32 26 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[5, 6, 8, 10, 11, 13, 15, 18, 19, 21, 23, 25, 29, 31, 33, 39, 41, 44, 54, 60, 61, 62, 63],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 0, 0, 5, 6, 8, 0, 4, 0, 0, 0, 5, 0, 0, 6, 0, 0, 7, 0, 0],
  [0, 0, 0, 0],
  [0, 7, 9, 0, 12, 0, 14, 0, 16, 0, 17, 0, 0, 20, 0, 22, 0, 24, 0, 26, 27, 28, 0, 30, 0, 32, 0, 34, 35, 36, 37, 38, 0, 40, 42, 0, 43, 0, 45, 46, 47, 48, 49, 50, 51, 52, 53, 0, 55, 56, 57, 58, 59, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(183, (.val 0)), (26, (.val 6)), (27, (.val 8)), (182, (.val 4))], [(58, (.flg true 0)), (28, (.flg false 240)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(184, (.val 0)), (185, (.val 1)), (186, (.val 2)), (187, (.val 3)), (188, (.val 4))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u1 x7 y0 : ℝ)
    (ex7 : x7 = (s0 + u1))
    (ey0 : y0 = (x7 - s0))
    : y0 = u1 := by
  have h4 : y0 = u1 := by linear_combination ey0 + ex7
  exact h4

/-- energy gain equals signed heat -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) = (u 1)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 1 6 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 6) (g.valR s u 7) _ (Graph.row wf s u 0 7 (.bin .add 0 6) rfl rfl) rfl

theorem core1 (s0 u0 u1 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex7 : x7 = (s0 + u1))
    (ex8 : x8 = u0⁻¹)
    (ex9 : x9 = (x7 * x8))
    (ex10 : x10 = ((131072:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = ((1:ℤ):ℝ)/((131072:ℕ):ℝ))
    (ex12 : x12 = (x9 * x11))
    (ex13 : x13 = ((32:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = ((256:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = (x14 + x15))
    (ex17 : x17 = (x9 - x10))
    (ex18 : x18 = ((288:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20a : x19 < x17 → x20 = x18)
    (ex20b : x17 ≤ x19 → x20 = x16)
    (ex21 : x21 = ((393216:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x9 - x21))
    (ex23 : x23 = ((1:ℤ):ℝ)/((524288:ℕ):ℝ))
    (ex24 : x24 = (x22 * x23))
    (ex25 : x25 = ((128:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = (x18 + x26))
    (ex28a : x19 < x22 → x28 = x27)
    (ex28b : x22 ≤ x19 → x28 = x20)
    (ex29 : x29 = ((917504:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = (x9 - x29))
    (ex31 : x31 = ((416:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex32a : x19 < x30 → x32 = x31)
    (ex32b : x30 ≤ x19 → x32 = x28)
    (ex33 : x33 = ((3014656:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = (x9 - x33))
    (ex35 : x35 = (x11 * x34))
    (ex36 : x36 = (x13 * x35))
    (ex37 : x37 = (x31 + x36))
    (ex38a : x19 < x34 → x38 = x37)
    (ex38b : x34 ≤ x19 → x38 = x32)
    (ex39 : x39 = ((1:ℤ):ℝ)/((262144:ℕ):ℝ))
    (ex40 : x40 = (x17 * x39))
    (ex41 : x41 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex42a : x19 < x17 → x42 = x40)
    (ex42b : x17 ≤ x19 → x42 = x19)
    (ex43a : x19 < x22 → x43 = x41)
    (ex43b : x22 ≤ x19 → x43 = x42)
    (ex44 : x44 = ((1:ℤ):ℝ)/((2097152:ℕ):ℝ))
    (ex45 : x45 = (x30 * x44))
    (ex46 : x46 = (-x45))
    (ex47 : x47 = (x41 + x46))
    (ex48a : x19 < x30 → x48 = x47)
    (ex48b : x30 ≤ x19 → x48 = x43)
    (ex49a : x19 < x34 → x49 = x19)
    (ex49b : x34 ≤ x19 → x49 = x48)
    (ex50a : x19 < x30 → x50 = x45)
    (ex50b : x30 ≤ x19 → x50 = x19)
    (ex51a : x19 < x34 → x51 = x41)
    (ex51b : x34 ≤ x19 → x51 = x50)
    (g4 : x41 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((256:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((262144:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = ((2097152:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (x38 - y0))
    (ey4 : y4 = ((4096:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (y3 * y4))
    (ey6 : y6 = (x49 + x51))
    (ey7 : y7 = (y1 * y6))
    (ey8 : y8 = (x51 * y2))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (y5 + y9))
    (ey11 : y11 = (u0 * y10))
    : y11 = x7 := by
  rcases lt_or_ge x19 x34 with c0 | c0
  · have h2 : (0:ℝ) ≤ -1 + u0 := by linear_combination g4 - ex41
    have h6 : x9 = s0*x8 + u1*x8 := by linear_combination ex9 + (x8)*ex7
    have h8 : (0:ℝ) < u0 := by linear_combination h2
    have h9 : (u0)*x8 = 1 := by linear_combination (rcp_rel ex8 h8.ne')
    have h13 : x34 = -3014656 + s0*x8 + u1*x8 := by linear_combination ex34 + h6 - ex33
    have h21 : x35 = -23 + 1/131072*s0*x8 + 1/131072*u1*x8 := by linear_combination ex35 + (x34)*ex11 + (1/131072)*h13
    have h22 : x36 = -736 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination ex36 + (x35)*ex13 + (32)*h21
    have h23 : x37 = -320 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination ex37 + ex31 + h22
    have h24 : x38 = -320 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination (ex38a c0) + h23
    have h25 : y3 = -576 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination ey3 + h24 - ey0
    have h26 : y5 = -2359296 + s0*x8 + u1*x8 := by linear_combination ey5 + (y4)*h25 + (-576 + 1/4096*s0*x8 + 1/4096*u1*x8)*ey4
    have h27 : x49 = 0 := by linear_combination (ex49a c0) + ex19
    have h28 : x51 = 1 := by linear_combination (ex51a c0) + ex41
    have h29 : y6 = 1 := by linear_combination ey6 + h27 + h28
    have h30 : y7 = 262144 := by linear_combination ey7 + (y6)*ey1 + (262144)*h29
    have h31 : y8 = 2097152 := by linear_combination ey8 + (y2)*h28 + (1)*ey2
    have h32 : y9 = 2359296 := by linear_combination ey9 + h30 + h31
    have h33 : y10 = s0*x8 + u1*x8 := by linear_combination ey10 + h26 + h32
    have h34 : y11 = s0*u0*x8 + u0*u1*x8 := by linear_combination ey11 + (u0)*h33
    have h35 : 1 - u0*x8 = 0 := zero_of_mul (pow_pos h8 1).ne' (by linear_combination ((-u0)*(u0)^(0:ℕ)*(((u0)*x8)^(0:ℕ)))*h9)
    have h36 : -s0 + s0*u0*x8 + u0*u1*x8 - u1 = 0 := by linear_combination (-s0 - u1)*h35
    have h37 : y11 = x7 := by linear_combination h34 - ex7 + h36
    exact h37
  · rcases lt_or_ge x19 x30 with c1 | c1
    · have h2 : (0:ℝ) ≤ -1 + u0 := by linear_combination g4 - ex41
      have h6 : x9 = s0*x8 + u1*x8 := by linear_combination ex9 + (x8)*ex7
      have h8 : (0:ℝ) < u0 := by linear_combination h2
      have h9 : (u0)*x8 = 1 := by linear_combination (rcp_rel ex8 h8.ne')
      have h12 : x30 = -917504 + s0*x8 + u1*x8 := by linear_combination ex30 + h6 - ex29
      have h20 : x45 = -7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8 := by linear_combination ex45 + (x44)*h12 + (-917504 + s0*x8 + u1*x8)*ex44
      have h21 : x46 = 7/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination ex46 - h20
      have h22 : x47 = 23/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination ex47 + ex41 + h21
      have h23 : x32 = 416 := by linear_combination (ex32a c1) + ex31
      have h24 : x38 = 416 := by linear_combination (ex38b c0) + h23
      have h25 : y3 = 160 := by linear_combination ey3 + h24 - ey0
      have h26 : y5 = 655360 := by linear_combination ey5 + (y4)*h25 + (160)*ey4
      have h27 : x48 = 23/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination (ex48a c1) + h22
      have h28 : x49 = 23/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination (ex49b c0) + h27
      have h29 : x50 = -7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8 := by linear_combination (ex50a c1) + h20
      have h30 : x51 = -7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8 := by linear_combination (ex51b c0) + h29
      have h31 : y6 = 1 := by linear_combination ey6 + h28 + h30
      have h32 : y7 = 262144 := by linear_combination ey7 + (y6)*ey1 + (262144)*h31
      have h33 : y8 = -917504 + s0*x8 + u1*x8 := by linear_combination ey8 + (y2)*h30 + (-7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8)*ey2
      have h34 : y9 = -655360 + s0*x8 + u1*x8 := by linear_combination ey9 + h32 + h33
      have h35 : y10 = s0*x8 + u1*x8 := by linear_combination ey10 + h26 + h34
      have h36 : y11 = s0*u0*x8 + u0*u1*x8 := by linear_combination ey11 + (u0)*h35
      have h37 : 1 - u0*x8 = 0 := zero_of_mul (pow_pos h8 1).ne' (by linear_combination ((-u0)*(u0)^(0:ℕ)*(((u0)*x8)^(0:ℕ)))*h9)
      have h38 : -s0 + s0*u0*x8 + u0*u1*x8 - u1 = 0 := by linear_combination (-s0 - u1)*h37
      have h39 : y11 = x7 := by linear_combination h36 - ex7 + h38
      exact h39
    · rcases lt_or_ge x19 x22 with c2 | c2
      · have h2 : (0:ℝ) ≤ -1 + u0 := by linear_combination g4 - ex41
        have h6 : x9 = s0*x8 + u1*x8 := by linear_combination ex9 + (x8)*ex7
        have h8 : (0:ℝ) < u0 := by linear_combination h2
        have h9 : (u0)*x8 = 1 := by linear_combination (rcp_rel ex8 h8.ne')
        have h11 : x22 = -393216 + s0*x8 + u1*x8 := by linear_combination ex22 + h6 - ex21
        have h19 : x24 = -3/4 + 1/524288*s0*x8 + 1/524288*u1*x8 := by linear_combination ex24 + (x23)*h11 + (-393216 + s0*x8 + u1*x8)*ex23
        have h20 : x26 = -96 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination ex26 + (x25)*h19 + (-3/4 + 1/524288*s0*x8 + 1/524288*u1*x8)*ex25
        have h21 : x27 = 192 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination ex27 + ex18 + h20
        have h22 : x28 = 192 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination (ex28a c2) + h21
        have h23 : x32 = 192 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination (ex32b c1) + h22
        have h24 : x38 = 192 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination (ex38b c0) + h23
        have h25 : y3 = -64 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination ey3 + h24 - ey0
        have h26 : y5 = -262144 + s0*x8 + u1*x8 := by linear_combination ey5 + (y4)*h25 + (-64 + 1/4096*s0*x8 + 1/4096*u1*x8)*ey4
        have h27 : x43 = 1 := by linear_combination (ex43a c2) + ex41
        have h28 : x48 = 1 := by linear_combination (ex48b c1) + h27
        have h29 : x49 = 1 := by linear_combination (ex49b c0) + h28
        have h30 : x50 = 0 := by linear_combination (ex50b c1) + ex19
        have h31 : x51 = 0 := by linear_combination (ex51b c0) + h30
        have h32 : y6 = 1 := by linear_combination ey6 + h29 + h31
        have h33 : y7 = 262144 := by linear_combination ey7 + (y6)*ey1 + (262144)*h32
        have h34 : y8 = 0 := by linear_combination ey8 + (y2)*h31 + (0)*ey2
        have h35 : y9 = 262144 := by linear_combination ey9 + h33 + h34
        have h36 : y10 = s0*x8 + u1*x8 := by linear_combination ey10 + h26 + h35
        have h37 : y11 = s0*u0*x8 + u0*u1*x8 := by linear_combination ey11 + (u0)*h36
        have h38 : 1 - u0*x8 = 0 := zero_of_mul (pow_pos h8 1).ne' (by linear_combination ((-u0)*(u0)^(0:ℕ)*(((u0)*x8)^(0:ℕ)))*h9)
        have h39 : -s0 + s0*u0*x8 + u0*u1*x8 - u1 = 0 := by linear_combination (-s0 - u1)*h38
        have h40 : y11 = x7 := by linear_combination h37 - ex7 + h39
        exact h40
      · rcases lt_or_ge x19 x17 with c3 | c3
        · have h2 : (0:ℝ) ≤ -1 + u0 := by linear_combination g4 - ex41
          have h6 : x9 = s0*x8 + u1*x8 := by linear_combination ex9 + (x8)*ex7
          have h7 : x17 = -131072 + s0*x8 + u1*x8 := by linear_combination ex17 + h6 - ex10
          have h15 : x40 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination ex40 + (x39)*h7 + (-131072 + s0*x8 + u1*x8)*ex39
          have h16 : x20 = 288 := by linear_combination (ex20a c3) + ex18
          have h17 : x28 = 288 := by linear_combination (ex28b c2) + h16
          have h18 : x32 = 288 := by linear_combination (ex32b c1) + h17
          have h19 : x38 = 288 := by linear_combination (ex38b c0) + h18
          have h20 : y3 = 32 := by linear_combination ey3 + h19 - ey0
          have h21 : x42 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex42a c3) + h15
          have h22 : x43 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex43b c2) + h21
          have h23 : x48 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex48b c1) + h22
          have h24 : x49 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex49b c0) + h23
          have h25 : x50 = 0 := by linear_combination (ex50b c1) + ex19
          have h26 : x51 = 0 := by linear_combination (ex51b c0) + h25
          have h27 : y5 = 131072 := by linear_combination ey5 + (y4)*h20 + (32)*ey4
          have h28 : y6 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination ey6 + h24 + h26
          have h29 : y7 = -131072 + s0*x8 + u1*x8 := by linear_combination ey7 + (y6)*ey1 + (262144)*h28
          have h30 : y8 = 0 := by linear_combination ey8 + (y2)*h26 + (0)*ey2
          have h31 : y9 = -131072 + s0*x8 + u1*x8 := by linear_combination ey9 + h29 + h30
          have h32 : y10 = s0*x8 + u1*x8 := by linear_combination ey10 + h27 + h31
          have h33 : y11 = s0*u0*x8 + u0*u1*x8 := by linear_combination ey11 + (u0)*h32
          have h34 : (0:ℝ) < u0 := by linear_combination h2
          have h35 : (u0)*x8 = 1 := by linear_combination (rcp_rel ex8 h34.ne')
          have h36 : 1 - u0*x8 = 0 := zero_of_mul (pow_pos h34 1).ne' (by linear_combination ((-u0)*(u0)^(0:ℕ)*(((u0)*x8)^(0:ℕ)))*h35)
          have h37 : -s0 + s0*u0*x8 + u0*u1*x8 - u1 = 0 := by linear_combination (-s0 - u1)*h36
          have h38 : y11 = x7 := by linear_combination h33 - ex7 + h37
          exact h38
        · have h2 : (0:ℝ) ≤ -1 + u0 := by linear_combination g4 - ex41
          have h6 : x9 = s0*x8 + u1*x8 := by linear_combination ex9 + (x8)*ex7
          have h15 : x12 = 1/131072*s0*x8 + 1/131072*u1*x8 := by linear_combination ex12 + (x11)*h6 + (s0*x8 + u1*x8)*ex11
          have h16 : x14 = 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination ex14 + (x13)*h15 + (1/131072*s0*x8 + 1/131072*u1*x8)*ex13
          have h17 : x16 = 256 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination ex16 + h16 + ex15
          have h18 : x20 = 256 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination (ex20b c3) + h17
          have h19 : x28 = 256 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination (ex28b c2) + h18
          have h20 : x32 = 256 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination (ex32b c1) + h19
          have h21 : x38 = 256 + 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination (ex38b c0) + h20
          have h22 : x42 = 0 := by linear_combination (ex42b c3) + ex19
          have h23 : x43 = 0 := by linear_combination (ex43b c2) + h22
          have h24 : x48 = 0 := by linear_combination (ex48b c1) + h23
          have h25 : x49 = 0 := by linear_combination (ex49b c0) + h24
          have h26 : x50 = 0 := by linear_combination (ex50b c1) + ex19
          have h27 : x51 = 0 := by linear_combination (ex51b c0) + h26
          have h28 : y3 = 1/4096*s0*x8 + 1/4096*u1*x8 := by linear_combination ey3 + h21 - ey0
          have h29 : y5 = s0*x8 + u1*x8 := by linear_combination ey5 + (y4)*h28 + (1/4096*s0*x8 + 1/4096*u1*x8)*ey4
          have h30 : y6 = 0 := by linear_combination ey6 + h25 + h27
          have h31 : y7 = 0 := by linear_combination ey7 + (y6)*ey1 + (262144)*h30
          have h32 : y8 = 0 := by linear_combination ey8 + (y2)*h27 + (0)*ey2
          have h33 : y9 = 0 := by linear_combination ey9 + h31 + h32
          have h34 : y10 = s0*x8 + u1*x8 := by linear_combination ey10 + h29 + h33
          have h35 : y11 = s0*u0*x8 + u0*u1*x8 := by linear_combination ey11 + (u0)*h34
          have h36 : (0:ℝ) < u0 := by linear_combination h2
          have h37 : (u0)*x8 = 1 := by linear_combination (rcp_rel ex8 h36.ne')
          have h38 : 1 - u0*x8 = 0 := zero_of_mul (pow_pos h36 1).ne' (by linear_combination ((-u0)*(u0)^(0:ℕ)*(((u0)*x8)^(0:ℕ)))*h37)
          have h39 : -s0 + s0*u0*x8 + u0*u1*x8 - u1 = 0 := by linear_combination (-s0 - u1)*h38
          have h40 : y11 = x7 := by linear_combination h35 - ex7 + h39
          exact h40

/-- decoded phases recover energy -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((u 0) * ((((n 1) - (256:ℝ)) * (4096:ℝ)) + (((262144:ℝ) * ((n 2) + (n 3))) + ((n 3) * (2097152:ℝ))))) = (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 5 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (256:ℝ) (262144:ℝ) (2097152:ℝ) _ (4096:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 0 7 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 1 8 (.una .rcp 5) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 3 10 (.lit 0x4100000000000000 (131072) 1) rfl rfl) (Graph.row wf s u 4 11 (.lit 0x3ee0000000000000 (1) 131072) rfl rfl) (Graph.row wf s u 5 12 (.bin .mul 9 11) rfl rfl) (Graph.row wf s u 6 13 (.lit 0x4040000000000000 (32) 1) rfl rfl) (Graph.row wf s u 7 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 8 15 (.lit 0x4070000000000000 (256) 1) rfl rfl) (Graph.row wf s u 9 16 (.bin .add 14 15) rfl rfl) (Graph.row wf s u 10 17 (.bin .sub 9 10) rfl rfl) (Graph.row wf s u 11 18 (.lit 0x4072000000000000 (288) 1) rfl rfl) (Graph.row wf s u 12 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 13 20 (.ite .gt 17 19 18 16) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 13 20 (.ite .gt 17 19 18 16) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 14 21 (.lit 0x4118000000000000 (393216) 1) rfl rfl) (Graph.row wf s u 15 22 (.bin .sub 9 21) rfl rfl) (Graph.row wf s u 16 23 (.lit 0x3ec0000000000000 (1) 524288) rfl rfl) (Graph.row wf s u 17 24 (.bin .mul 22 23) rfl rfl) (Graph.row wf s u 18 25 (.lit 0x4060000000000000 (128) 1) rfl rfl) (Graph.row wf s u 19 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 20 27 (.bin .add 18 26) rfl rfl) (fun h => ite_yes (Graph.row wf s u 21 28 (.ite .gt 22 19 27 20) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 21 28 (.ite .gt 22 19 27 20) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 22 29 (.lit 0x412c000000000000 (917504) 1) rfl rfl) (Graph.row wf s u 23 30 (.bin .sub 9 29) rfl rfl) (Graph.row wf s u 24 31 (.lit 0x407a000000000000 (416) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 25 32 (.ite .gt 30 19 31 28) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 25 32 (.ite .gt 30 19 31 28) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 26 33 (.lit 0x4147000000000000 (3014656) 1) rfl rfl) (Graph.row wf s u 27 34 (.bin .sub 9 33) rfl rfl) (Graph.row wf s u 28 35 (.bin .mul 11 34) rfl rfl) (Graph.row wf s u 29 36 (.bin .mul 13 35) rfl rfl) (Graph.row wf s u 30 37 (.bin .add 31 36) rfl rfl) (fun h => ite_yes (Graph.row wf s u 31 38 (.ite .gt 34 19 37 32) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 31 38 (.ite .gt 34 19 37 32) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 32 39 (.lit 0x3ed0000000000000 (1) 262144) rfl rfl) (Graph.row wf s u 33 40 (.bin .mul 17 39) rfl rfl) (Graph.row wf s u 34 41 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 35 42 (.ite .gt 17 19 40 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 35 42 (.ite .gt 17 19 40 19) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 36 43 (.ite .gt 22 19 41 42) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 36 43 (.ite .gt 22 19 41 42) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 37 44 (.lit 0x3ea0000000000000 (1) 2097152) rfl rfl) (Graph.row wf s u 38 45 (.bin .mul 30 44) rfl rfl) (Graph.row wf s u 39 46 (.una .neg 45) rfl rfl) (Graph.row wf s u 40 47 (.bin .add 41 46) rfl rfl) (fun h => ite_yes (Graph.row wf s u 41 48 (.ite .gt 30 19 47 43) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 41 48 (.ite .gt 30 19 47 43) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 42 49 (.ite .gt 34 19 19 48) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 42 49 (.ite .gt 34 19 19 48) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 43 50 (.ite .gt 30 19 45 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 43 50 (.ite .gt 30 19 45 19) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 44 51 (.ite .gt 34 19 41 50) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 44 51 (.ite .gt 34 19 41 50) rfl rfl) (not_lt.2 h)) (h.get 4 ⟨.ge, 5, 41⟩ rfl) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s0 u1 x7 x8 x9 x10 x17 x19 x22 x29 x30 x33 x34 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 y0 : ℝ)
    (ex7 : x7 = (s0 + u1))
    (ex9 : x9 = (x7 * x8))
    (ex10 : x10 = ((131072:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (x9 - x10))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = ((917504:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = (x9 - x29))
    (ex33 : x33 = ((3014656:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = (x9 - x33))
    (ex39 : x39 = ((1:ℤ):ℝ)/((262144:ℕ):ℝ))
    (ex40 : x40 = (x17 * x39))
    (ex41 : x41 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex42a : x19 < x17 → x42 = x40)
    (ex42b : x17 ≤ x19 → x42 = x19)
    (ex43a : x19 < x22 → x43 = x41)
    (ex43b : x22 ≤ x19 → x43 = x42)
    (ex44 : x44 = ((1:ℤ):ℝ)/((2097152:ℕ):ℝ))
    (ex45 : x45 = (x30 * x44))
    (ex46 : x46 = (-x45))
    (ex47 : x47 = (x41 + x46))
    (ex48a : x19 < x30 → x48 = x47)
    (ex48b : x30 ≤ x19 → x48 = x43)
    (ex49a : x19 < x34 → x49 = x19)
    (ex49b : x34 ≤ x19 → x49 = x48)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x49 := by
  rcases lt_or_ge x19 x34 with c0 | c0
  · have h18 : x49 = 0 := by linear_combination (ex49a c0) + ex19
    have h19 : (0:ℝ) ≤ 0 := by norm_num
    have h20 : y0 ≤ x49 := by linear_combination h19 + ey0 - h18
    exact h20
  · rcases lt_or_ge x19 x30 with c1 | c1
    · have h6 : x9 = s0*x8 + u1*x8 := by linear_combination ex9 + (x8)*ex7
      have h7 : x30 = -917504 + s0*x8 + u1*x8 := by linear_combination ex30 + h6 - ex29
      have h9 : x34 = -3014656 + s0*x8 + u1*x8 := by linear_combination ex34 + h6 - ex33
      have h10 : (0:ℝ) ≤ 3014656 - s0*x8 - u1*x8 := by linear_combination c0 - h9 + ex19
      have h17 : x45 = -7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8 := by linear_combination ex45 + (x44)*h7 + (-917504 + s0*x8 + u1*x8)*ex44
      have h18 : x46 = 7/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination ex46 - h17
      have h19 : x47 = 23/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination ex47 + ex41 + h18
      have h20 : x48 = 23/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination (ex48a c1) + h19
      have h21 : x49 = 23/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination (ex49b c0) + h20
      have h22 : (0:ℝ) ≤ 23/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination 1/2097152*h10
      have h23 : y0 ≤ x49 := by linear_combination h22 + ey0 - h21
      exact h23
    · rcases lt_or_ge x19 x22 with c2 | c2
      · have h16 : x43 = 1 := by linear_combination (ex43a c2) + ex41
        have h17 : x48 = 1 := by linear_combination (ex48b c1) + h16
        have h18 : x49 = 1 := by linear_combination (ex49b c0) + h17
        have h19 : (0:ℝ) ≤ 1 := by norm_num
        have h20 : y0 ≤ x49 := by linear_combination h19 + ey0 - h18
        exact h20
      · rcases lt_or_ge x19 x17 with c3 | c3
        · have h6 : x9 = s0*x8 + u1*x8 := by linear_combination ex9 + (x8)*ex7
          have h7 : x17 = -131072 + s0*x8 + u1*x8 := by linear_combination ex17 + h6 - ex10
          have h8 : (0:ℝ) < -131072 + s0*x8 + u1*x8 := by linear_combination c3 - ex19 + h7
          have h15 : x40 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination ex40 + (x39)*h7 + (-131072 + s0*x8 + u1*x8)*ex39
          have h16 : x42 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex42a c3) + h15
          have h17 : x43 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex43b c2) + h16
          have h18 : x48 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex48b c1) + h17
          have h19 : x49 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex49b c0) + h18
          have h20 : (0:ℝ) ≤ -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination 1/262144*h8
          have h21 : y0 ≤ x49 := by linear_combination h20 + ey0 - h19
          exact h21
        · have h15 : x42 = 0 := by linear_combination (ex42b c3) + ex19
          have h16 : x43 = 0 := by linear_combination (ex43b c2) + h15
          have h17 : x48 = 0 := by linear_combination (ex48b c1) + h16
          have h18 : x49 = 0 := by linear_combination (ex49b c0) + h17
          have h19 : (0:ℝ) ≤ 0 := by norm_num
          have h20 : y0 ≤ x49 := by linear_combination h19 + ey0 - h18
          exact h20

/-- nonnegative liquid fraction -/
def Fact2 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 2)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 0) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 17) (g.valR s u 19) (g.valR s u 22) (g.valR s u 29) (g.valR s u 30) (g.valR s u 33) (g.valR s u 34) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (0:ℝ) (Graph.row wf s u 0 7 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 3 10 (.lit 0x4100000000000000 (131072) 1) rfl rfl) (Graph.row wf s u 10 17 (.bin .sub 9 10) rfl rfl) (Graph.row wf s u 12 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 29 (.lit 0x412c000000000000 (917504) 1) rfl rfl) (Graph.row wf s u 23 30 (.bin .sub 9 29) rfl rfl) (Graph.row wf s u 26 33 (.lit 0x4147000000000000 (3014656) 1) rfl rfl) (Graph.row wf s u 27 34 (.bin .sub 9 33) rfl rfl) (Graph.row wf s u 32 39 (.lit 0x3ed0000000000000 (1) 262144) rfl rfl) (Graph.row wf s u 33 40 (.bin .mul 17 39) rfl rfl) (Graph.row wf s u 34 41 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 35 42 (.ite .gt 17 19 40 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 35 42 (.ite .gt 17 19 40 19) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 36 43 (.ite .gt 22 19 41 42) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 36 43 (.ite .gt 22 19 41 42) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 37 44 (.lit 0x3ea0000000000000 (1) 2097152) rfl rfl) (Graph.row wf s u 38 45 (.bin .mul 30 44) rfl rfl) (Graph.row wf s u 39 46 (.una .neg 45) rfl rfl) (Graph.row wf s u 40 47 (.bin .add 41 46) rfl rfl) (fun h => ite_yes (Graph.row wf s u 41 48 (.ite .gt 30 19 47 43) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 41 48 (.ite .gt 30 19 47 43) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 42 49 (.ite .gt 34 19 19 48) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 42 49 (.ite .gt 34 19 19 48) rfl rfl) (not_lt.2 h)) (by norm_num)

theorem core3 (s0 u1 x7 x8 x9 x19 x29 x30 x34 x41 x44 x45 x50 x51 y0 : ℝ)
    (ex7 : x7 = (s0 + u1))
    (ex9 : x9 = (x7 * x8))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = ((917504:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = (x9 - x29))
    (ex41 : x41 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = ((1:ℤ):ℝ)/((2097152:ℕ):ℝ))
    (ex45 : x45 = (x30 * x44))
    (ex50a : x19 < x30 → x50 = x45)
    (ex50b : x30 ≤ x19 → x50 = x19)
    (ex51a : x19 < x34 → x51 = x41)
    (ex51b : x34 ≤ x19 → x51 = x50)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x51 := by
  rcases lt_or_ge x19 x34 with c0 | c0
  · have h12 : x51 = 1 := by linear_combination (ex51a c0) + ex41
    have h13 : (0:ℝ) ≤ 1 := by norm_num
    have h14 : y0 ≤ x51 := by linear_combination h13 + ey0 - h12
    exact h14
  · rcases lt_or_ge x19 x30 with c1 | c1
    · have h6 : x9 = s0*x8 + u1*x8 := by linear_combination ex9 + (x8)*ex7
      have h7 : x30 = -917504 + s0*x8 + u1*x8 := by linear_combination ex30 + h6 - ex29
      have h8 : (0:ℝ) < -917504 + s0*x8 + u1*x8 := by linear_combination c1 - ex19 + h7
      have h11 : x45 = -7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8 := by linear_combination ex45 + (x44)*h7 + (-917504 + s0*x8 + u1*x8)*ex44
      have h12 : x50 = -7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8 := by linear_combination (ex50a c1) + h11
      have h13 : x51 = -7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8 := by linear_combination (ex51b c0) + h12
      have h14 : (0:ℝ) ≤ -7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8 := by linear_combination 1/2097152*h8
      have h15 : y0 ≤ x51 := by linear_combination h14 + ey0 - h13
      exact h15
    · have h11 : x50 = 0 := by linear_combination (ex50b c1) + ex19
      have h12 : x51 = 0 := by linear_combination (ex51b c0) + h11
      have h13 : (0:ℝ) ≤ 0 := by norm_num
      have h14 : y0 ≤ x51 := by linear_combination h13 + ey0 - h12
      exact h14

/-- nonnegative vapour fraction -/
def Fact3 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 3)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 0) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 19) (g.valR s u 29) (g.valR s u 30) (g.valR s u 34) (g.valR s u 41) (g.valR s u 44) (g.valR s u 45) (g.valR s u 50) (g.valR s u 51) (0:ℝ) (Graph.row wf s u 0 7 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 12 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 29 (.lit 0x412c000000000000 (917504) 1) rfl rfl) (Graph.row wf s u 23 30 (.bin .sub 9 29) rfl rfl) (Graph.row wf s u 34 41 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 37 44 (.lit 0x3ea0000000000000 (1) 2097152) rfl rfl) (Graph.row wf s u 38 45 (.bin .mul 30 44) rfl rfl) (fun h => ite_yes (Graph.row wf s u 43 50 (.ite .gt 30 19 45 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 43 50 (.ite .gt 30 19 45 19) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 44 51 (.ite .gt 34 19 41 50) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 44 51 (.ite .gt 34 19 41 50) rfl rfl) (not_lt.2 h)) (by norm_num)

theorem core4 (s0 u1 x7 x8 x9 x10 x17 x19 x21 x22 x29 x30 x34 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 y0 y1 : ℝ)
    (ex7 : x7 = (s0 + u1))
    (ex9 : x9 = (x7 * x8))
    (ex10 : x10 = ((131072:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (x9 - x10))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21 : x21 = ((393216:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x9 - x21))
    (ex29 : x29 = ((917504:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = (x9 - x29))
    (ex39 : x39 = ((1:ℤ):ℝ)/((262144:ℕ):ℝ))
    (ex40 : x40 = (x17 * x39))
    (ex41 : x41 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex42a : x19 < x17 → x42 = x40)
    (ex42b : x17 ≤ x19 → x42 = x19)
    (ex43a : x19 < x22 → x43 = x41)
    (ex43b : x22 ≤ x19 → x43 = x42)
    (ex44 : x44 = ((1:ℤ):ℝ)/((2097152:ℕ):ℝ))
    (ex45 : x45 = (x30 * x44))
    (ex46 : x46 = (-x45))
    (ex47 : x47 = (x41 + x46))
    (ex48a : x19 < x30 → x48 = x47)
    (ex48b : x30 ≤ x19 → x48 = x43)
    (ex49a : x19 < x34 → x49 = x19)
    (ex49b : x34 ≤ x19 → x49 = x48)
    (ex50a : x19 < x30 → x50 = x45)
    (ex50b : x30 ≤ x19 → x50 = x19)
    (ex51a : x19 < x34 → x51 = x41)
    (ex51b : x34 ≤ x19 → x51 = x50)
    (ey0 : y0 = (x49 + x51))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ y1 := by
  rcases lt_or_ge x19 x34 with c0 | c0
  · have h18 : x49 = 0 := by linear_combination (ex49a c0) + ex19
    have h19 : x51 = 1 := by linear_combination (ex51a c0) + ex41
    have h20 : y0 = 1 := by linear_combination ey0 + h18 + h19
    have h21 : (0:ℝ) ≤ 0 := by norm_num
    have h22 : y0 ≤ y1 := by linear_combination h21 + h20 - ey1
    exact h22
  · rcases lt_or_ge x19 x30 with c1 | c1
    · have h6 : x9 = s0*x8 + u1*x8 := by linear_combination ex9 + (x8)*ex7
      have h7 : x30 = -917504 + s0*x8 + u1*x8 := by linear_combination ex30 + h6 - ex29
      have h17 : x45 = -7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8 := by linear_combination ex45 + (x44)*h7 + (-917504 + s0*x8 + u1*x8)*ex44
      have h18 : x46 = 7/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination ex46 - h17
      have h19 : x47 = 23/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination ex47 + ex41 + h18
      have h20 : x48 = 23/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination (ex48a c1) + h19
      have h21 : x49 = 23/16 - 1/2097152*s0*x8 - 1/2097152*u1*x8 := by linear_combination (ex49b c0) + h20
      have h22 : x50 = -7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8 := by linear_combination (ex50a c1) + h17
      have h23 : x51 = -7/16 + 1/2097152*s0*x8 + 1/2097152*u1*x8 := by linear_combination (ex51b c0) + h22
      have h24 : y0 = 1 := by linear_combination ey0 + h21 + h23
      have h25 : (0:ℝ) ≤ 0 := by norm_num
      have h26 : y0 ≤ y1 := by linear_combination h25 + h24 - ey1
      exact h26
    · rcases lt_or_ge x19 x22 with c2 | c2
      · have h16 : x43 = 1 := by linear_combination (ex43a c2) + ex41
        have h17 : x48 = 1 := by linear_combination (ex48b c1) + h16
        have h18 : x49 = 1 := by linear_combination (ex49b c0) + h17
        have h19 : x50 = 0 := by linear_combination (ex50b c1) + ex19
        have h20 : x51 = 0 := by linear_combination (ex51b c0) + h19
        have h21 : y0 = 1 := by linear_combination ey0 + h18 + h20
        have h22 : (0:ℝ) ≤ 0 := by norm_num
        have h23 : y0 ≤ y1 := by linear_combination h22 + h21 - ey1
        exact h23
      · rcases lt_or_ge x19 x17 with c3 | c3
        · have h6 : x9 = s0*x8 + u1*x8 := by linear_combination ex9 + (x8)*ex7
          have h7 : x17 = -131072 + s0*x8 + u1*x8 := by linear_combination ex17 + h6 - ex10
          have h9 : x22 = -393216 + s0*x8 + u1*x8 := by linear_combination ex22 + h6 - ex21
          have h10 : (0:ℝ) ≤ 393216 - s0*x8 - u1*x8 := by linear_combination c2 - h9 + ex19
          have h15 : x40 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination ex40 + (x39)*h7 + (-131072 + s0*x8 + u1*x8)*ex39
          have h16 : x42 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex42a c3) + h15
          have h17 : x43 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex43b c2) + h16
          have h18 : x48 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex48b c1) + h17
          have h19 : x49 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination (ex49b c0) + h18
          have h20 : x50 = 0 := by linear_combination (ex50b c1) + ex19
          have h21 : x51 = 0 := by linear_combination (ex51b c0) + h20
          have h22 : y0 = -1/2 + 1/262144*s0*x8 + 1/262144*u1*x8 := by linear_combination ey0 + h19 + h21
          have h23 : (0:ℝ) ≤ 3/2 - 1/262144*s0*x8 - 1/262144*u1*x8 := by linear_combination 1/262144*h10
          have h24 : y0 ≤ y1 := by linear_combination h23 + h22 - ey1
          exact h24
        · have h15 : x42 = 0 := by linear_combination (ex42b c3) + ex19
          have h16 : x43 = 0 := by linear_combination (ex43b c2) + h15
          have h17 : x48 = 0 := by linear_combination (ex48b c1) + h16
          have h18 : x49 = 0 := by linear_combination (ex49b c0) + h17
          have h19 : x50 = 0 := by linear_combination (ex50b c1) + ex19
          have h20 : x51 = 0 := by linear_combination (ex51b c0) + h19
          have h21 : y0 = 0 := by linear_combination ey0 + h18 + h20
          have h22 : (0:ℝ) ≤ 1 := by norm_num
          have h23 : y0 ≤ y1 := by linear_combination h22 + h21 - ey1
          exact h23

/-- nonnegative solid fraction -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 2) + (n 3)) ≤ (1:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 0) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 17) (g.valR s u 19) (g.valR s u 21) (g.valR s u 22) (g.valR s u 29) (g.valR s u 30) (g.valR s u 34) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) _ (1:ℝ) (Graph.row wf s u 0 7 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 3 10 (.lit 0x4100000000000000 (131072) 1) rfl rfl) (Graph.row wf s u 10 17 (.bin .sub 9 10) rfl rfl) (Graph.row wf s u 12 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 14 21 (.lit 0x4118000000000000 (393216) 1) rfl rfl) (Graph.row wf s u 15 22 (.bin .sub 9 21) rfl rfl) (Graph.row wf s u 22 29 (.lit 0x412c000000000000 (917504) 1) rfl rfl) (Graph.row wf s u 23 30 (.bin .sub 9 29) rfl rfl) (Graph.row wf s u 32 39 (.lit 0x3ed0000000000000 (1) 262144) rfl rfl) (Graph.row wf s u 33 40 (.bin .mul 17 39) rfl rfl) (Graph.row wf s u 34 41 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 35 42 (.ite .gt 17 19 40 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 35 42 (.ite .gt 17 19 40 19) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 36 43 (.ite .gt 22 19 41 42) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 36 43 (.ite .gt 22 19 41 42) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 37 44 (.lit 0x3ea0000000000000 (1) 2097152) rfl rfl) (Graph.row wf s u 38 45 (.bin .mul 30 44) rfl rfl) (Graph.row wf s u 39 46 (.una .neg 45) rfl rfl) (Graph.row wf s u 40 47 (.bin .add 41 46) rfl rfl) (fun h => ite_yes (Graph.row wf s u 41 48 (.ite .gt 30 19 47 43) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 41 48 (.ite .gt 30 19 47 43) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 42 49 (.ite .gt 34 19 19 48) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 42 49 (.ite .gt 34 19 19 48) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 43 50 (.ite .gt 30 19 45 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 43 50 (.ite .gt 30 19 45 19) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 44 51 (.ite .gt 34 19 41 50) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 44 51 (.ite .gt 34 19 41 50) rfl rfl) (not_lt.2 h)) rfl (by norm_num)

theorem core5 (s0 s4 u0 u1 x7 x8 x9 x19 x41 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x63 y0 : ℝ)
    (ex7 : x7 = (s0 + u1))
    (ex8 : x8 = u0⁻¹)
    (ex9 : x9 = (x7 * x8))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex52 : x52 = (-x9))
    (ex53b : x52 ≤ x19 → x53 = x19)
    (ex54 : x54 = ((3145728:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55 : x55 = (x9 - x54))
    (ex56b : x55 ≤ x19 → x56 = x19)
    (ex57 : x57 = (x53 + x56))
    (ex58 : x58 = (s4 + x57))
    (ex59b : x58 ≤ x19 → x59 = x19)
    (ex60 : x60 = ((524288:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex61 : x61 = ((2621440:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex63 : x63 = ((-524288:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x60 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x61 + ((0:ℕ):ℝ)/2^0)
    (g3 : s4 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g4 : x41 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g6 : x63 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g7 : u1 ≤ x60 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : x59 = y0 := by
  have h0 : (0:ℝ) ≤ -524288 + s0 := by linear_combination g0 - ex60
  have h1 : (0:ℝ) ≤ 2621440 - s0 := by linear_combination g1 + ex61
  have h3 : (0:ℝ) ≤ -s4 := by linear_combination g3 + ex19
  have h4 : (0:ℝ) ≤ -1 + u0 := by linear_combination g4 - ex41
  have h6 : (0:ℝ) ≤ 524288 + u1 := by linear_combination g6 - ex63
  have h7 : (0:ℝ) ≤ 524288 - u1 := by linear_combination g7 + ex60
  have h8 : x9 = s0*x8 + u1*x8 := by linear_combination ex9 + (x8)*ex7
  have h9 : x52 = -s0*x8 - u1*x8 := by linear_combination ex52 - h8
  have h10 : (0:ℝ) < s0 := by linear_combination h0
  have h11 : (0:ℝ) < u0 := by linear_combination h4
  have h13 : (u0)*x8 = 1 := by linear_combination (rcp_rel ex8 h11.ne')
  have h14 : (0:ℝ) ≤ s0 + u1 := by linear_combination h0 + h6
  have h15 : (0:ℝ) ≤ s0*x8 + u1*x8 := nonneg_of_mul (pow_pos h11 1) (by linear_combination h14 + (-((s0 + u1)*(u0)^(0:ℕ)*(((u0)*x8)^(0:ℕ))))*h13)
  have h16 : x52 ≤ x19 := by linear_combination h15 + h9 - ex19
  have h17 : x55 = -3145728 + s0*x8 + u1*x8 := by linear_combination ex55 + h8 - ex54
  have h18 : (0:ℝ) ≤ -s0 + 3145728*u0 - u1 := by linear_combination 524288*h4 + h7 + (mul_nonneg h10.le h4) + (mul_nonneg h11.le h1)
  have h19 : (0:ℝ) ≤ 3145728 - s0*x8 - u1*x8 := nonneg_of_mul (pow_pos h11 1) (by linear_combination h18 + (-((-s0 - u1)*(u0)^(0:ℕ)*(((u0)*x8)^(0:ℕ))))*h13)
  have h20 : x55 ≤ x19 := by linear_combination h19 + h17 - ex19
  have h21 : x53 = 0 := by linear_combination (ex53b h16) + ex19
  have h22 : x56 = 0 := by linear_combination (ex56b h20) + ex19
  have h23 : x57 = 0 := by linear_combination ex57 + h21 + h22
  have h24 : x58 = s4 := by linear_combination ex58 + h23
  have h25 : x58 ≤ x19 := by linear_combination h3 + h24 - ex19
  have h26 : x59 = 0 := by linear_combination (ex59b h25) + ex19
  have h27 : x59 = y0 := by linear_combination h26 - ey0
  exact h27

/-- valid exchange stays in range -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 4) = (0:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 19) (g.valR s u 41) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 63) (0:ℝ) (Graph.row wf s u 0 7 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 1 8 (.una .rcp 5) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 12 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 34 41 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 45 52 (.una .neg 9) rfl rfl) (fun h => ite_no (Graph.row wf s u 46 53 (.ite .gt 52 19 41 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 47 54 (.lit 0x4148000000000000 (3145728) 1) rfl rfl) (Graph.row wf s u 48 55 (.bin .sub 9 54) rfl rfl) (fun h => ite_no (Graph.row wf s u 49 56 (.ite .gt 55 19 41 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 50 57 (.bin .add 53 56) rfl rfl) (Graph.row wf s u 51 58 (.bin .add 4 57) rfl rfl) (fun h => ite_no (Graph.row wf s u 52 59 (.ite .gt 58 19 41 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 53 60 (.lit 0x4120000000000000 (524288) 1) rfl rfl) (Graph.row wf s u 54 61 (.lit 0x4144000000000000 (2621440) 1) rfl rfl) (Graph.row wf s u 56 63 (.lit 0xc120000000000000 (-524288) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 60⟩ rfl) (h.get 1 ⟨.le, 0, 61⟩ rfl) (h.get 3 ⟨.le, 4, 19⟩ rfl) (h.get 4 ⟨.ge, 5, 41⟩ rfl) (h.get 6 ⟨.ge, 6, 63⟩ rfl) (h.get 7 ⟨.le, 6, 60⟩ rfl) (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h⟩

def gPlan : Near.Plan := (.cut [.fwd 7 57] (22) (5192296858534827628530496329220096) (.leaf [.back 22, .fwd 12 1, .fwd 14 1, .fwd 16 2, .fwd 20 1, .fwd 22 1, .fwd 24 1, .fwd 26 3, .fwd 30 1, .fwd 32 1, .fwd 34 5, .fwd 40 1, .fwd 42 2, .fwd 45 8, .fwd 55 4]) (.leaf [.back 22, .back 9, .fwd 12 1, .fwd 14 1, .fwd 16 2, .fwd 20 1, .fwd 24 1, .fwd 26 3, .fwd 30 1, .fwd 32 1, .fwd 34 5, .fwd 40 1, .fwd 42 2, .fwd 45 9, .fwd 55 1, .fwd 57 2]))
def gStep : StepCert := ⟨100, gPlan, [(0, 786433, 51), (1, 675841, 60), (2, 1031937, 70), (3, 868353, 70), (4, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [(13, 778241, 49), (21, 761857, 49), (25, 729089, 49), (31, 753409, 49), (35, 778241, 49), (36, 761857, 49), (41, 729089, 49), (42, 753409, 49), (43, 729089, 49), (44, 753409, 49), (46, 589825, 49), (49, 761601, 49), (52, 524289, 71)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(786433, 51), (675841, 60), (1031937, 70), (868353, 70), (0, 0)], [(13, 778241, 49), (21, 761857, 49), (25, 729089, 49), (31, 753409, 49), (35, 778241, 49), (36, 761857, 49), (41, 729089, 49), (42, 753409, 49), (43, 729089, 49), (44, 753409, 49), (46, 589825, 49), (49, 761601, 49), (52, 524289, 71)], 1, [(786433, 51), (675841, 60), (1031937, 70), (868353, 70), (0, 0)], [(13, 778241, 49), (21, 761857, 49), (25, 729089, 49), (31, 753409, 49), (35, 778241, 49), (36, 761857, 49), (41, 729089, 49), (42, 753409, 49), (43, 729089, 49), (44, 753409, 49), (46, 589825, 49), (49, 761601, 49), (52, 524289, 71)]⟩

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
def stepSource : Source := ⟨5, 1, 1, [
    .state 0,
    .act 0,
    .bin .add 0 1,
    .inp 0,
    .una .rcp 3,
    .bin .mul 2 4,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4100000000000000 (131072) 1,
    .lit 0x3ee0000000000000 (1) 131072,
    .bin .mul 5 8,
    .lit 0x4040000000000000 (32) 1,
    .bin .mul 9 10,
    .lit 0x4070000000000000 (256) 1,
    .bin .add 11 12,
    .bin .sub 5 7,
    .lit 0x3ed0000000000000 (1) 262144,
    .bin .mul 14 15,
    .lit 0x4072000000000000 (288) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 14 6 17 13,
    .ite .gt 14 6 16 6,
    .lit 0x4118000000000000 (393216) 1,
    .bin .sub 5 21,
    .lit 0x3ec0000000000000 (1) 524288,
    .bin .mul 22 23,
    .lit 0x4060000000000000 (128) 1,
    .bin .mul 24 25,
    .bin .add 17 26,
    .ite .gt 22 6 27 19,
    .ite .gt 22 6 18 20,
    .lit 0x412c000000000000 (917504) 1,
    .bin .sub 5 30,
    .lit 0x3ea0000000000000 (1) 2097152,
    .bin .mul 31 32,
    .lit 0x407a000000000000 (416) 1,
    .una .neg 33,
    .bin .add 18 35,
    .ite .gt 31 6 34 28,
    .ite .gt 31 6 36 29,
    .ite .gt 31 6 33 6,
    .lit 0x4147000000000000 (3014656) 1,
    .bin .sub 5 40,
    .bin .mul 8 41,
    .bin .mul 10 42,
    .bin .add 34 43,
    .ite .gt 41 6 44 37,
    .ite .gt 41 6 6 38,
    .ite .gt 41 6 18 39,
    .una .neg 5,
    .ite .gt 48 6 18 6,
    .lit 0x4148000000000000 (3145728) 1,
    .bin .sub 5 50,
    .ite .gt 51 6 18 6,
    .bin .add 49 52,
    .state 4,
    .bin .add 53 54,
    .ite .gt 55 6 18 6,
    .lit 0x4120000000000000 (524288) 1,
    .lit 0x4144000000000000 (2621440) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc120000000000000 (-524288) 1],
  [2, 45, 46, 47, 56], [⟨.ge, 0, 57⟩, ⟨.le, 0, 58⟩, ⟨.ge, 54, 6⟩, ⟨.le, 54, 6⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 59⟩, ⟨.ge, 1, 60⟩, ⟨.le, 1, 57⟩]⟩
def stepIds : List Nat := [0, 6, 7, 5, 8, 9, 19, 10, 11, 12, 13, 14, 15, 16, 17, 39, 40, 18, 41, 20, 42, 21, 22, 23, 24, 25, 26, 27, 28, 43, 29, 30, 44, 45, 31, 46, 47, 32, 48, 50, 33, 34, 35, 36, 37, 38, 49, 51, 52, 53, 54, 55, 56, 57, 4, 58, 59, 60, 61, 62, 63]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
