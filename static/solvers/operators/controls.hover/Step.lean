import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨9, 2, [
    .lit 0x4022000000000000 (9) 1,
    .bin .mul 2 11,
    .lit 0x4012000000000000 (9) 2,
    .bin .mul 3 13,
    .bin .add 12 14,
    .una .neg 15,
    .lit 0xc00e7ae147ae147b (-381) 100,
    .bin .max 16 17,
    .lit 0x4014c28f5c28f5c3 (519) 100,
    .bin .min 18 19,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .mul 20 21,
    .bin .add 1 22,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .mul 23 24,
    .bin .add 0 25,
    .bin .mul 20 24,
    .bin .add 1 27,
    .bin .add 0 9,
    .bin .add 1 10,
    .lit 0xc024000000000000 (-10) 1,
    .lit 0x4024000000000000 (10) 1,
    .lit 0xc034000000000000 (-20) 1,
    .lit 0x4034000000000000 (20) 1,
    .lit 0x0000000000000000 (0) 1],
  [26, 28, 4, 5, 6, 7, 29, 30, 8], [⟨.ge, 0, 31⟩, ⟨.le, 0, 32⟩, ⟨.ge, 1, 31⟩, ⟨.le, 1, 32⟩, ⟨.ge, 2, 33⟩, ⟨.le, 2, 34⟩, ⟨.ge, 3, 33⟩, ⟨.le, 3, 34⟩, ⟨.ge, 4, 33⟩, ⟨.le, 4, 34⟩, ⟨.ge, 5, 33⟩, ⟨.le, 5, 34⟩, ⟨.ge, 6, 33⟩, ⟨.le, 6, 34⟩, ⟨.ge, 7, 33⟩, ⟨.le, 7, 34⟩, ⟨.ge, 8, 35⟩, ⟨.le, 8, 35⟩, ⟨.ge, 9, 31⟩, ⟨.le, 9, 32⟩, ⟨.ge, 10, 31⟩, ⟨.le, 10, 32⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 118, 153, 42, [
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
    .madw 7 1 72 5,
    .ldF 145 7 0,
    .ldF 146 7 8,
    .ldF 147 7 16,
    .ldF 148 7 24,
    .ldF 149 7 32,
    .ldF 150 7 40,
    .ldF 151 7 48,
    .ldF 152 7 56,
    .ldF 40 7 64,
    .cvta 18 2,
    .madw 20 1 16 18,
    .ldF 41 20 0,
    .ldF 42 20 8,
    .immF 46 0,
    .bit .ge 15 40 46,
    .imm32 117 1,
    .and32 16 117 15,
    .bit .le 19 40 46,
    .and32 20 16 19,
    .immF 52 13845191154443747328,
    .bit .ge 23 41 52,
    .and32 24 20 23,
    .immF 54 4621819117588971520,
    .bit .le 27 41 54,
    .and32 28 24 27,
    .bit .ge 31 42 52,
    .and32 32 28 31,
    .bit .le 35 42 54,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 117 1,
    .imm32 115 0,
    .movF 141 148,
    .movF 142 147,
    .movF 143 146,
    .movF 144 145], .next⟩,
  ⟨some 3, true, [
    .movF 147 149,
    .movF 148 150,
    .movF 149 151,
    .movF 150 152,
    .and32 42 117 36,
    .immF 57 4621256167635550208,
    .bin .mul 55 142 57,
    .immF 60 4616752568008179712,
    .bin .mul 58 141 60,
    .bin .add 61 55 58,
    .una .neg 64 61,
    .immF 68 13839133812944934011,
    .bin .max 66 64 68,
    .immF 71 4617529438943901123,
    .bin .min 69 66 71,
    .immF 74 4576918229304087675,
    .bin .mul 72 69 74,
    .bin .add 75 143 72,
    .immF 86 4581421828931458171,
    .bin .mul 78 75 86,
    .bin .add 145 144 78,
    .bin .mul 84 69 86,
    .bin .add 146 143 84,
    .bin .add 151 144 41,
    .bin .add 152 143 42,
    .immF 101 13845191154443747328,
    .bit .ge 45 144 101,
    .and32 46 42 45,
    .immF 103 4621819117588971520,
    .bit .le 49 144 103,
    .and32 50 46 49,
    .bit .ge 53 143 101,
    .and32 54 50 53,
    .bit .le 57 143 103,
    .and32 58 54 57,
    .immF 125 13849694754071117824,
    .bit .ge 61 142 125,
    .and32 62 58 61,
    .immF 127 4626322717216342016,
    .bit .le 65 142 127,
    .and32 66 62 65,
    .bit .ge 69 141 125,
    .and32 70 66 69,
    .bit .le 73 141 127,
    .and32 74 70 73,
    .bit .ge 77 147 125,
    .and32 78 74 77,
    .bit .le 81 147 127,
    .and32 82 78 81,
    .bit .ge 85 148 125,
    .and32 86 82 85,
    .bit .le 89 148 127,
    .and32 90 86 89,
    .bit .ge 93 149 125,
    .and32 94 90 93,
    .bit .le 97 149 127,
    .and32 98 94 97,
    .bit .ge 101 150 125,
    .and32 102 98 101,
    .bit .le 105 150 127,
    .and32 117 102 105,
    .add32 115 115 1,
    .setpR .lt 3 115 8,
    .movF 141 148,
    .movF 142 147,
    .movF 143 146,
    .movF 144 145], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 24 3,
    .madw 26 1 72 24,
    .cvta 28 4,
    .madw 30 1 4 28,
    .stF 26 0 145,
    .stF 26 8 146,
    .stF 26 16 147,
    .stF 26 24 148,
    .stF 26 32 149,
    .stF 26 40 150,
    .stF 26 48 151,
    .stF 26 56 152,
    .stF 26 64 40,
    .st32 30 0 117], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[8, 9, 10, 11, 13, 17, 19, 21, 24, 31, 32, 33, 34, 35],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 9, 10, 0, 16, 0, 0, 17, 0, 0, 18, 0, 0, 19, 0, 20, 0, 21, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 12, 0, 14, 15, 16, 0, 18, 0, 20, 0, 22, 23, 0, 25, 26, 27, 28, 29, 30, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 4, 0, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(149, (.val 4)), (150, (.val 5)), (151, (.val 6)), (152, (.val 7)), (142, (.val 2)), (141, (.val 3)), (143, (.val 1)), (144, (.val 0)), (41, (.val 9)), (42, (.val 10)), (40, (.val 8))], [(117, (.flg true 0)), (36, (.flg false 4128768)), (115, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(145, (.val 0)), (146, (.val 1)), (147, (.val 2)), (148, (.val 3)), (149, (.val 4)), (150, (.val 5)), (151, (.val 6)), (152, (.val 7)), (40, (.val 8))], [(1, .env), (117, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s1 s2 s3 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x24 x27 x28 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex11 : x11 = ((9:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = (s2 * x11))
    (ex13 : x13 = ((9:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex14 : x14 = (s3 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = (-x15))
    (ex17 : x17 = ((-381:ℤ):ℝ)/((100:ℕ):ℝ))
    (ex18 : x18 = (max x16 x17))
    (ex19 : x19 = ((519:ℤ):ℝ)/((100:ℕ):ℝ))
    (ex20 : x20 = (min x18 x19))
    (ex24 : x24 = ((1:ℤ):ℝ)/((50:ℕ):ℝ))
    (ex27 : x27 = (x20 * x24))
    (ex28 : x28 = (s1 + x27))
    (ey0 : y0 = (x28 - s1))
    (ey1 : y1 = ((9:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (s2 * y1))
    (ey3 : y3 = ((9:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey4 : y4 = (s3 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (-y5))
    (ey7 : y7 = ((-381:ℤ):ℝ)/((100:ℕ):ℝ))
    (ey8 : y8 = (max y6 y7))
    (ey9 : y9 = ((519:ℤ):ℝ)/((100:ℕ):ℝ))
    (ey10 : y10 = (min y8 y9))
    (ey11 : y11 = ((1:ℤ):ℝ)/((50:ℕ):ℝ))
    (ey12 : y12 = (y10 * y11))
    : y0 = y12 := by
  have h6 : x12 = 9*s2 := by linear_combination ex12 + (s2)*ex11
  have h7 : x14 = 9/2*s3 := by linear_combination ex14 + (s3)*ex13
  have h8 : x15 = 9*s2 + 9/2*s3 := by linear_combination ex15 + h6 + h7
  have h9 : x16 = -9*s2 - 9/2*s3 := by linear_combination ex16 - h8
  have h14 : x27 = 1/50*x20 := by linear_combination ex27 + (x20)*ex24
  have h15 : x28 = s1 + 1/50*x20 := by linear_combination ex28 + h14
  have h16 : y0 = 1/50*x20 := by linear_combination ey0 + h15
  have h17 : y2 = 9*s2 := by linear_combination ey2 + (s2)*ey1
  have h18 : y4 = 9/2*s3 := by linear_combination ey4 + (s3)*ey3
  have h19 : y5 = 9*s2 + 9/2*s3 := by linear_combination ey5 + h17 + h18
  have h20 : y6 = -9*s2 - 9/2*s3 := by linear_combination ey6 - h19
  have h21 : y6 = x16 := by linear_combination h20 - h9
  have h22 : y7 = x17 := by linear_combination ey7 - ex17
  have h23 : y8 = x18 := ey8.trans ((congrArg₂ max h21 h22).trans ex18.symm)
  have h24 : y9 = x19 := by linear_combination ey9 - ex19
  have h25 : y10 = x20 := ey10.trans ((congrArg₂ min h23 h24).trans ex20.symm)
  have h26 : y12 = 1/50*x20 := by linear_combination ey12 + (y11)*h25 + (x20)*ey11
  have h27 : y0 = y12 := by linear_combination h16 - h26
  exact h27

/-- clamped velocity update -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 1) - (s 1)) = ((min (max (-(((s 2) * (9:ℝ)) + ((s 3) * (9/2:ℝ)))) (-381/100:ℝ)) (519/100:ℝ)) * (1/50:ℝ))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 3 rfl)]
  exact core0 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 24) (g.valR s u 27) (g.valR s u 28) _ (9:ℝ) _ (9/2:ℝ) _ _ _ (-381/100:ℝ) _ (519/100:ℝ) _ (1/50:ℝ) _ (Graph.row wf s u 0 11 (.lit 0x4022000000000000 (9) 1) rfl rfl) (Graph.row wf s u 1 12 (.bin .mul 2 11) rfl rfl) (Graph.row wf s u 2 13 (.lit 0x4012000000000000 (9) 2) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 5 16 (.una .neg 15) rfl rfl) (Graph.row wf s u 6 17 (.lit 0xc00e7ae147ae147b (-381) 100) rfl rfl) (Graph.row wf s u 7 18 (.bin .max 16 17) rfl rfl) (Graph.row wf s u 8 19 (.lit 0x4014c28f5c28f5c3 (519) 100) rfl rfl) (Graph.row wf s u 9 20 (.bin .min 18 19) rfl rfl) (Graph.row wf s u 13 24 (.lit 0x3f947ae147ae147b (1) 50) rfl rfl) (Graph.row wf s u 16 27 (.bin .mul 20 24) rfl rfl) (Graph.row wf s u 17 28 (.bin .add 1 27) rfl rfl) rfl (by norm_num) rfl (by norm_num) rfl rfl rfl (by norm_num) rfl (by norm_num) rfl (by norm_num) rfl

theorem core1 (s0 s1 x20 x21 x22 x23 x24 x25 x26 x27 x28 y0 y1 y2 y3 : ℝ)
    (ex21 : x21 = ((1:ℤ):ℝ)/((100:ℕ):ℝ))
    (ex22 : x22 = (x20 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex24 : x24 = ((1:ℤ):ℝ)/((50:ℕ):ℝ))
    (ex25 : x25 = (x23 * x24))
    (ex26 : x26 = (s0 + x25))
    (ex27 : x27 = (x20 * x24))
    (ex28 : x28 = (s1 + x27))
    (ey0 : y0 = (x26 - s0))
    (ey1 : y1 = ((1:ℤ):ℝ)/((100:ℕ):ℝ))
    (ey2 : y2 = (s1 + x28))
    (ey3 : y3 = (y1 * y2))
    : y0 = y3 := by
  norm_num at ex21 ex24 ey1
  linear_combination (-1) * ey3 + (-y2) * ey1 + (-1/100) * ey2 + ey0 + (-1/100) * ex28 + (-1/100) * ex27 + (-1/100*x20 + x23) * ex24 + ex26 + ex25 + (1/50) * ex23 + (1/50) * ex22 + (1/50*x20) * ex21

/-- trapezoidal position residual -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) = ((1/100:ℝ) * ((s 1) + (n 1)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) _ (1/100:ℝ) _ _ (Graph.row wf s u 10 21 (.lit 0x3f847ae147ae147b (1) 100) rfl rfl) (Graph.row wf s u 11 22 (.bin .mul 20 21) rfl rfl) (Graph.row wf s u 12 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 13 24 (.lit 0x3f947ae147ae147b (1) 50) rfl rfl) (Graph.row wf s u 14 25 (.bin .mul 23 24) rfl rfl) (Graph.row wf s u 15 26 (.bin .add 0 25) rfl rfl) (Graph.row wf s u 16 27 (.bin .mul 20 24) rfl rfl) (Graph.row wf s u 17 28 (.bin .add 1 27) rfl rfl) rfl (by norm_num) rfl rfl

theorem core2 (s2 s3 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ey0 : y0 = ((-381:ℤ):ℝ)/((100:ℕ):ℝ))
    (ey1 : y1 = ((9:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (s2 * y1))
    (ey3 : y3 = ((9:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey4 : y4 = (s3 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (-y5))
    (ey7 : y7 = (max y6 y0))
    (ey8 : y8 = ((519:ℤ):ℝ)/((100:ℕ):ℝ))
    (ey9 : y9 = (min y7 y8))
    : y0 ≤ y9 := by
  rcases lt_or_ge y6 y0 with c0 | c0
  · have h9 : y7 = -381/100 := by linear_combination (max_no ey7 c0.le) + ey0
    have h10 : (0:ℝ) ≤ 9 := by norm_num
    have h11 : y7 ≤ y8 := by linear_combination h10 + h9 - ey8
    have h12 : y9 = -381/100 := by linear_combination (min_no ey9 h11) + h9
    have h13 : (0:ℝ) ≤ 0 := by norm_num
    have h14 : y0 ≤ y9 := by linear_combination h13 + ey0 - h12
    exact h14
  · rcases lt_or_ge y7 y8 with c1 | c1
    · have h4 : y2 = 9*s2 := by linear_combination ey2 + (s2)*ey1
      have h5 : y4 = 9/2*s3 := by linear_combination ey4 + (s3)*ey3
      have h6 : y5 = 9*s2 + 9/2*s3 := by linear_combination ey5 + h4 + h5
      have h7 : y6 = -9*s2 - 9/2*s3 := by linear_combination ey6 - h6
      have h8 : (0:ℝ) ≤ 381/100 - 9*s2 - 9/2*s3 := by linear_combination c0 - ey0 + h7
      have h9 : y7 = -9*s2 - 9/2*s3 := by linear_combination (max_yes ey7 c0) + h7
      have h11 : y9 = -9*s2 - 9/2*s3 := by linear_combination (min_no ey9 c1.le) + h9
      have h12 : y0 ≤ y9 := by linear_combination h8 + ey0 - h11
      exact h12
    · have h11 : y9 = 519/100 := by linear_combination (min_yes ey9 c1) + ey8
      have h12 : (0:ℝ) ≤ 9 := by norm_num
      have h13 : y0 ≤ y9 := by linear_combination h12 + ey0 - h11
      exact h13

/-- acceleration lower bound -/
def Fact2 (s u n : Nat → ℝ) : Prop := (-381/100:ℝ) ≤ (min (max (-(((s 2) * (9:ℝ)) + ((s 3) * (9/2:ℝ)))) (-381/100:ℝ)) (519/100:ℝ))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 3 rfl)]
  exact core2 (g.valR s u 2) (g.valR s u 3) (-381/100:ℝ) (9:ℝ) _ (9/2:ℝ) _ _ _ _ (519/100:ℝ) _ (by norm_num) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl (by norm_num) rfl

theorem core3 (y7 y8 y9 : ℝ)
    (ey8 : y8 = ((519:ℤ):ℝ)/((100:ℕ):ℝ))
    (ey9 : y9 = (min y7 y8))
    : y9 ≤ y8 := by
  have h11 : (0:ℝ) ≤ 519/100 - y9 := by linear_combination (ey9.trans_le (min_le_right _ _)) + ey8
  have h12 : y9 ≤ y8 := by linear_combination h11 - ey8
  exact h12

/-- acceleration upper bound -/
def Fact3 (s u n : Nat → ℝ) : Prop := (min (max (-(((s 2) * (9:ℝ)) + ((s 3) * (9/2:ℝ)))) (-381/100:ℝ)) (519/100:ℝ)) ≤ (519/100:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 3 rfl)]
  exact core3 (max (-(((g.valR s u 2) * (9:ℝ)) + ((g.valR s u 3) * (9/2:ℝ)))) (-381/100:ℝ)) (519/100:ℝ) _ (by norm_num) rfl

theorem core4 (s1 s2 s3 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x24 x27 x28 y0 y1 : ℝ)
    (ex11 : x11 = ((9:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = (s2 * x11))
    (ex13 : x13 = ((9:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex14 : x14 = (s3 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = (-x15))
    (ex17 : x17 = ((-381:ℤ):ℝ)/((100:ℕ):ℝ))
    (ex18 : x18 = (max x16 x17))
    (ex19 : x19 = ((519:ℤ):ℝ)/((100:ℕ):ℝ))
    (ex20 : x20 = (min x18 x19))
    (ex24 : x24 = ((1:ℤ):ℝ)/((50:ℕ):ℝ))
    (ex27 : x27 = (x20 * x24))
    (ex28 : x28 = (s1 + x27))
    (ey0 : y0 = ((-381:ℤ):ℝ)/((5000:ℕ):ℝ))
    (ey1 : y1 = (x28 - s1))
    : y0 ≤ y1 := by
  rcases lt_or_ge x16 x17 with c0 | c0
  · have h11 : x18 = -381/100 := by linear_combination (max_no ex18 c0.le) + ex17
    have h12 : (0:ℝ) ≤ 9 := by norm_num
    have h13 : x18 ≤ x19 := by linear_combination h12 + h11 - ex19
    have h14 : x20 = -381/100 := by linear_combination (min_no ex20 h13) + h11
    have h15 : x27 = -381/5000 := by linear_combination ex27 + (x24)*h14 + (-381/100)*ex24
    have h16 : x28 = -381/5000 + s1 := by linear_combination ex28 + h15
    have h17 : y1 = -381/5000 := by linear_combination ey1 + h16
    have h18 : (0:ℝ) ≤ 0 := by norm_num
    have h19 : y0 ≤ y1 := by linear_combination h18 + ey0 - h17
    exact h19
  · rcases lt_or_ge x18 x19 with c1 | c1
    · have h6 : x12 = 9*s2 := by linear_combination ex12 + (s2)*ex11
      have h7 : x14 = 9/2*s3 := by linear_combination ex14 + (s3)*ex13
      have h8 : x15 = 9*s2 + 9/2*s3 := by linear_combination ex15 + h6 + h7
      have h9 : x16 = -9*s2 - 9/2*s3 := by linear_combination ex16 - h8
      have h10 : (0:ℝ) ≤ 381/100 - 9*s2 - 9/2*s3 := by linear_combination c0 - ex17 + h9
      have h11 : x18 = -9*s2 - 9/2*s3 := by linear_combination (max_yes ex18 c0) + h9
      have h13 : x20 = -9*s2 - 9/2*s3 := by linear_combination (min_no ex20 c1.le) + h11
      have h14 : x27 = -9/50*s2 - 9/100*s3 := by linear_combination ex27 + (x24)*h13 + (-9*s2 - 9/2*s3)*ex24
      have h15 : x28 = s1 - 9/50*s2 - 9/100*s3 := by linear_combination ex28 + h14
      have h16 : y1 = -9/50*s2 - 9/100*s3 := by linear_combination ey1 + h15
      have h17 : (0:ℝ) ≤ 381/5000 - 9/50*s2 - 9/100*s3 := by linear_combination 1/50*h10
      have h18 : y0 ≤ y1 := by linear_combination h17 + ey0 - h16
      exact h18
    · have h13 : x20 = 519/100 := by linear_combination (min_yes ex20 c1) + ex19
      have h14 : x27 = 519/5000 := by linear_combination ex27 + (x24)*h13 + (519/100)*ex24
      have h15 : x28 = 519/5000 + s1 := by linear_combination ex28 + h14
      have h16 : y1 = 519/5000 := by linear_combination ey1 + h15
      have h17 : (0:ℝ) ≤ 9/50 := by norm_num
      have h18 : y0 ≤ y1 := by linear_combination h17 + ey0 - h16
      exact h18

/-- velocity increment lower bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := (-381/5000:ℝ) ≤ ((n 1) - (s 1))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 1 rfl)]
  exact core4 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 24) (g.valR s u 27) (g.valR s u 28) (-381/5000:ℝ) _ (Graph.row wf s u 0 11 (.lit 0x4022000000000000 (9) 1) rfl rfl) (Graph.row wf s u 1 12 (.bin .mul 2 11) rfl rfl) (Graph.row wf s u 2 13 (.lit 0x4012000000000000 (9) 2) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 5 16 (.una .neg 15) rfl rfl) (Graph.row wf s u 6 17 (.lit 0xc00e7ae147ae147b (-381) 100) rfl rfl) (Graph.row wf s u 7 18 (.bin .max 16 17) rfl rfl) (Graph.row wf s u 8 19 (.lit 0x4014c28f5c28f5c3 (519) 100) rfl rfl) (Graph.row wf s u 9 20 (.bin .min 18 19) rfl rfl) (Graph.row wf s u 13 24 (.lit 0x3f947ae147ae147b (1) 50) rfl rfl) (Graph.row wf s u 16 27 (.bin .mul 20 24) rfl rfl) (Graph.row wf s u 17 28 (.bin .add 1 27) rfl rfl) (by norm_num) rfl

theorem core5 (s1 x18 x19 x20 x24 x27 x28 y0 y1 : ℝ)
    (ex19 : x19 = ((519:ℤ):ℝ)/((100:ℕ):ℝ))
    (ex20 : x20 = (min x18 x19))
    (ex24 : x24 = ((1:ℤ):ℝ)/((50:ℕ):ℝ))
    (ex27 : x27 = (x20 * x24))
    (ex28 : x28 = (s1 + x27))
    (ey0 : y0 = (x28 - s1))
    (ey1 : y1 = ((519:ℤ):ℝ)/((5000:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h13 : (0:ℝ) ≤ 519/100 - x20 := by linear_combination (ex20.trans_le (min_le_right _ _)) + ex19
  have h14 : x27 = 1/50*x20 := by linear_combination ex27 + (x20)*ex24
  have h15 : x28 = s1 + 1/50*x20 := by linear_combination ex28 + h14
  have h16 : y0 = 1/50*x20 := by linear_combination ey0 + h15
  have h17 : (0:ℝ) ≤ 519/5000 - 1/50*x20 := by linear_combination 1/50*h13
  have h18 : y0 ≤ y1 := by linear_combination h17 + h16 - ey1
  exact h18

/-- velocity increment upper bound -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((n 1) - (s 1)) ≤ (519/5000:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 1 rfl)]
  exact core5 (g.valR s u 1) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 24) (g.valR s u 27) (g.valR s u 28) _ (519/5000:ℝ) (Graph.row wf s u 8 19 (.lit 0x4014c28f5c28f5c3 (519) 100) rfl rfl) (Graph.row wf s u 9 20 (.bin .min 18 19) rfl rfl) (Graph.row wf s u 13 24 (.lit 0x3f947ae147ae147b (1) 50) rfl rfl) (Graph.row wf s u 16 27 (.bin .mul 20 24) rfl rfl) (Graph.row wf s u 17 28 (.bin .add 1 27) rfl rfl) rfl (by norm_num)

theorem core6 (s4 n2 : ℝ)
    (en2 : n2 = s4)
    : n2 = s4 := by
  have h2 : n2 = s4 := by linear_combination en2
  exact h2

/-- tail 0 carry -/
def Fact6 (s u n : Nat → ℝ) : Prop := (n 2) = (s 4)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 4 rfl)]
  exact core6 (g.valR s u 4) _ rfl

theorem core7 (s5 n3 : ℝ)
    (en3 : n3 = s5)
    : n3 = s5 := by
  have h2 : n3 = s5 := by linear_combination en3
  exact h2

/-- tail 1 carry -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 3) = (s 5)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 5 rfl)]
  exact core7 (g.valR s u 5) _ rfl

theorem core8 (s6 n4 : ℝ)
    (en4 : n4 = s6)
    : n4 = s6 := by
  have h2 : n4 = s6 := by linear_combination en4
  exact h2

/-- tail 2 carry -/
def Fact8 (s u n : Nat → ℝ) : Prop := (n 4) = (s 6)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 6 rfl)]
  exact core8 (g.valR s u 6) _ rfl

theorem core9 (s7 n5 : ℝ)
    (en5 : n5 = s7)
    : n5 = s7 := by
  have h2 : n5 = s7 := by linear_combination en5
  exact h2

/-- tail 3 carry -/
def Fact9 (s u n : Nat → ℝ) : Prop := (n 5) = (s 7)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.state wf s u 7 rfl)]
  exact core9 (g.valR s u 7) _ rfl

theorem core10 (s0 u0 x29 y0 : ℝ)
    (ex29 : x29 = (s0 + u0))
    (ey0 : y0 = (s0 + u0))
    : x29 = y0 := by
  have h4 : x29 = y0 := by linear_combination ex29 - ey0
  exact h4

/-- position action observable -/
def Fact10 (s u n : Nat → ℝ) : Prop := (n 6) = ((s 0) + (u 0))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 9 rfl rfl)]
  exact core10 (g.valR s u 0) (g.valR s u 9) (g.valR s u 29) _ (Graph.row wf s u 18 29 (.bin .add 0 9) rfl rfl) rfl

theorem core11 (s1 u1 x30 y0 : ℝ)
    (ex30 : x30 = (s1 + u1))
    (ey0 : y0 = (s1 + u1))
    : x30 = y0 := by
  have h4 : x30 = y0 := by linear_combination ex30 - ey0
  exact h4

/-- velocity action observable -/
def Fact11 (s u n : Nat → ℝ) : Prop := (n 7) = ((s 1) + (u 1))

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 10 rfl rfl)]
  exact core11 (g.valR s u 1) (g.valR s u 10) (g.valR s u 30) _ (Graph.row wf s u 19 30 (.bin .add 1 10) rfl rfl) rfl

theorem core12 (s8 x35 n8 : ℝ)
    (ex35 : x35 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g16 : x35 ≤ s8 + ((0:ℕ):ℝ)/2^0)
    (g17 : s8 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (en8 : n8 = s8)
    : n8 = s8 := by
  have bd0 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex35
  have bd1 : s8 ≤ (0:ℝ) := by linear_combination g17 + ex35
  have bd2 : s8 = (0:ℝ) := le_antisymm bd1 bd0
  linear_combination en8

/-- invalid flag carry -/
def Fact12 (s u n : Nat → ℝ) : Prop := (n 8) = (s 8)

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.state wf s u 8 rfl)]
  exact core12 (g.valR s u 8) (g.valR s u 35) _ (Graph.row wf s u 24 35 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 16 ⟨.ge, 8, 35⟩ rfl) (h.get 17 ⟨.le, 8, 35⟩ rfl) rfl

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

def gPlan : Near.Plan := (.leaf [.fwd 11 25])
def gStep : StepCert := ⟨100, gPlan, [(0, 701057, 69), (1, 1030945, 69), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 655361, 68), (7, 655361, 68), (8, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(701057, 69), (1030945, 69), (0, 0), (0, 0), (0, 0), (0, 0), (655361, 68), (655361, 68), (0, 0)], [], 1, [(701057, 69), (1030945, 69), (0, 0), (0, 0), (0, 0), (0, 0), (655361, 68), (655361, 68), (0, 0)], []⟩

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
def stepSource : Source := ⟨9, 0, 2, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .lit 0x4022000000000000 (9) 1,
    .bin .mul 2 8,
    .lit 0x4012000000000000 (9) 2,
    .bin .mul 3 10,
    .bin .add 9 11,
    .una .neg 12,
    .lit 0xc00e7ae147ae147b (-381) 100,
    .bin .max 13 14,
    .lit 0x4014c28f5c28f5c3 (519) 100,
    .bin .min 15 16,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .mul 17 18,
    .bin .add 1 19,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .mul 20 21,
    .bin .add 0 22,
    .bin .mul 17 21,
    .bin .add 1 24,
    .act 0,
    .bin .add 0 26,
    .act 1,
    .bin .add 1 28,
    .state 8,
    .lit 0xc024000000000000 (-10) 1,
    .lit 0x4024000000000000 (10) 1,
    .lit 0xc034000000000000 (-20) 1,
    .lit 0x4034000000000000 (20) 1,
    .lit 0x0000000000000000 (0) 1],
  [23, 25, 4, 5, 6, 7, 27, 29, 30], [⟨.ge, 0, 31⟩, ⟨.le, 0, 32⟩, ⟨.ge, 1, 31⟩, ⟨.le, 1, 32⟩, ⟨.ge, 2, 33⟩, ⟨.le, 2, 34⟩, ⟨.ge, 3, 33⟩, ⟨.le, 3, 34⟩, ⟨.ge, 4, 33⟩, ⟨.le, 4, 34⟩, ⟨.ge, 5, 33⟩, ⟨.le, 5, 34⟩, ⟨.ge, 6, 33⟩, ⟨.le, 6, 34⟩, ⟨.ge, 7, 33⟩, ⟨.le, 7, 34⟩, ⟨.ge, 30, 35⟩, ⟨.le, 30, 35⟩, ⟨.ge, 26, 31⟩, ⟨.le, 26, 32⟩, ⟨.ge, 28, 31⟩, ⟨.le, 28, 32⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 9, 29, 10, 30, 8, 31, 32, 33, 34, 35]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
