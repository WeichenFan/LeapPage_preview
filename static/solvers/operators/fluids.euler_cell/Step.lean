import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 9, [
    .bin .sub 4 8,
    .bin .mul 12 13,
    .bin .add 0 14,
    .bin .sub 5 9,
    .bin .mul 12 16,
    .bin .add 1 17,
    .bin .sub 6 10,
    .bin .mul 12 19,
    .bin .add 2 20,
    .bin .sub 7 11,
    .bin .mul 12 22,
    .bin .add 3 23,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fb0000000000000 (1) 16],
  [15, 18, 21, 24], [⟨.ge, 0, 25⟩, ⟨.le, 0, 26⟩, ⟨.ge, 1, 27⟩, ⟨.le, 1, 25⟩, ⟨.ge, 2, 27⟩, ⟨.le, 2, 25⟩, ⟨.ge, 3, 26⟩, ⟨.le, 3, 28⟩, ⟨.ge, 4, 29⟩, ⟨.le, 4, 30⟩, ⟨.ge, 5, 31⟩, ⟨.le, 5, 26⟩, ⟨.ge, 6, 29⟩, ⟨.le, 6, 30⟩, ⟨.ge, 7, 32⟩, ⟨.le, 7, 33⟩, ⟨.ge, 8, 29⟩, ⟨.le, 8, 30⟩, ⟨.ge, 9, 31⟩, ⟨.le, 9, 26⟩, ⟨.ge, 10, 29⟩, ⟨.le, 10, 30⟩, ⟨.ge, 11, 32⟩, ⟨.le, 11, 33⟩, ⟨.ge, 12, 34⟩, ⟨.le, 12, 35⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 134, 134, 39, [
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
    .ldF 130 7 0,
    .ldF 131 7 8,
    .ldF 132 7 16,
    .ldF 133 7 24,
    .cvta 13 2,
    .madw 15 1 72 13,
    .ldF 25 15 0,
    .ldF 26 15 8,
    .ldF 27 15 16,
    .ldF 28 15 24,
    .ldF 29 15 32,
    .ldF 30 15 40,
    .ldF 31 15 48,
    .ldF 32 15 56,
    .ldF 33 15 64,
    .bin .sub 34 25 29,
    .bin .mul 37 33 34,
    .bin .sub 40 26 30,
    .bin .mul 43 33 40,
    .bin .sub 46 27 31,
    .bin .mul 49 33 46,
    .bin .sub 52 28 32,
    .bin .mul 55 33 52,
    .immF 83 13835058055282163712,
    .bit .ge 15 25 83,
    .imm32 133 1,
    .and32 16 133 15,
    .immF 85 4611686018427387904,
    .bit .le 19 25 85,
    .and32 20 16 19,
    .immF 79 13839561654909534208,
    .bit .ge 23 26 79,
    .and32 24 20 23,
    .immF 81 4616189618054758400,
    .bit .le 27 26 81,
    .and32 28 24 27,
    .bit .ge 31 27 83,
    .and32 32 28 31,
    .bit .le 35 27 85,
    .and32 36 32 35,
    .immF 87 13844065254536904704,
    .bit .ge 39 28 87,
    .and32 40 36 39,
    .immF 89 4620693217682128896,
    .bit .le 43 28 89,
    .and32 44 40 43,
    .bit .ge 47 29 83,
    .and32 48 44 47,
    .bit .le 51 29 85,
    .and32 52 48 51,
    .bit .ge 55 30 79,
    .and32 56 52 55,
    .bit .le 59 30 81,
    .and32 60 56 59,
    .bit .ge 63 31 83,
    .and32 64 60 63,
    .bit .le 67 31 85,
    .and32 68 64 67,
    .bit .ge 71 32 87,
    .and32 72 68 71,
    .bit .le 75 32 89,
    .and32 76 72 75,
    .immF 91 0,
    .bit .ge 79 33 91,
    .and32 80 76 79,
    .immF 93 4589168020290535424,
    .bit .le 83 33 93,
    .and32 84 80 83,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 133 1,
    .imm32 131 0,
    .movF 126 133,
    .movF 127 132,
    .movF 128 131,
    .movF 129 130], .next⟩,
  ⟨some 3, true, [
    .and32 90 133 84,
    .bin .add 130 129 37,
    .bin .add 131 128 43,
    .bin .add 132 127 49,
    .bin .add 133 126 55,
    .immF 117 4607182418800017408,
    .bit .ge 93 129 117,
    .and32 94 90 93,
    .immF 119 4616189618054758400,
    .bit .le 97 129 119,
    .and32 98 94 97,
    .immF 115 13830554455654793216,
    .bit .ge 101 128 115,
    .and32 102 98 101,
    .bit .le 105 128 117,
    .and32 106 102 105,
    .bit .ge 109 127 115,
    .and32 110 106 109,
    .bit .le 113 127 117,
    .and32 114 110 113,
    .bit .ge 117 126 119,
    .and32 118 114 117,
    .immF 121 4625196817309499392,
    .bit .le 121 126 121,
    .and32 133 118 121,
    .add32 131 131 1,
    .setpR .lt 3 131 8,
    .movF 126 133,
    .movF 127 132,
    .movF 128 131,
    .movF 129 130], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 26 3,
    .madw 28 1 32 26,
    .cvta 30 4,
    .madw 32 1 4 30,
    .stF 28 0 130,
    .stF 28 8 131,
    .stF 28 16 132,
    .stF 28 24 133,
    .st32 32 0 133], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 22, 23, 0, 8, 0, 0, 0, 9, 0, 0, 10, 0, 0, 11, 0, 12, 0, 13, 0, 0, 14, 0, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 0, 24, 0, 0, 25, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 15, 18, 21, 24, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(129, (.val 0)), (37, (.val 14)), (128, (.val 1)), (43, (.val 17)), (127, (.val 2)), (49, (.val 20)), (126, (.val 3)), (55, (.val 23))], [(133, (.flg true 0)), (84, (.flg false 67108608)), (131, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(130, (.val 0)), (131, (.val 1)), (132, (.val 2)), (133, (.val 3))], [(1, .env), (133, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u4 u8 x13 x14 x15 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = (u0 - u4))
    (ex14 : x14 = (u8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ey0 : y0 = (u4 * u8))
    (ey1 : y1 = (x15 + y0))
    (ey2 : y2 = (u0 * u8))
    (ey3 : y3 = (s0 + y2))
    : y1 = y3 := by
  have h8 : x14 = u0*u8 - u4*u8 := by linear_combination ex14 + (u8)*ex13
  have h9 : x15 = s0 + u0*u8 - u4*u8 := by linear_combination ex15 + h8
  have h10 : y1 = s0 + u0*u8 := by linear_combination ey1 + h9 + ey0
  have h11 : y3 = s0 + u0*u8 := by linear_combination ey3 + ey2
  have h12 : y1 = y3 := by linear_combination h10 - h11
  exact h12

/-- mass balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) + ((u 4) * (u 8))) = ((s 0) + ((u 0) * (u 8)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 4 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) _ _ _ _ (Graph.row wf s u 0 13 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 2 15 (.bin .add 0 14) rfl rfl) rfl rfl rfl rfl

theorem core1 (s0 u0 u4 u8 x13 x14 x15 x25 x29 x30 x34 x35 y0 : ℝ)
    (ex13 : x13 = (u0 - u4))
    (ex14 : x14 = (u8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex25 : x25 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g0 : x25 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x29 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g17 : u4 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g24 : x34 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    : y0 ≤ x15 := by
  have h0 : (0:ℝ) ≤ -1 + s0 := by linear_combination g0 - ex25
  have h2 : (0:ℝ) ≤ 2 + u0 := by linear_combination g8 - ex29
  have h5 : (0:ℝ) ≤ 2 - u4 := by linear_combination g17 + ex30
  have h6 : (0:ℝ) ≤ u8 := by linear_combination g24 - ex34
  have h7 : (0:ℝ) ≤ 1/16 - u8 := by linear_combination g25 + ex35
  have h8 : x14 = u0*u8 - u4*u8 := by linear_combination ex14 + (u8)*ex13
  have h9 : x15 = s0 + u0*u8 - u4*u8 := by linear_combination ex15 + h8
  have h11 : (0:ℝ) ≤ -3/4 + s0 + u0*u8 - u4*u8 := by linear_combination h0 + 4*h7 + (mul_nonneg h6 h2) + (mul_nonneg h6 h5)
  have h12 : y0 ≤ x15 := by linear_combination h11 + ey0 - h9
  exact h12

/-- mass lower bound -/
def Fact1 (s u n : Nat → ℝ) : Prop := (3/4:ℝ) ≤ (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 25) (g.valR s u 29) (g.valR s u 30) (g.valR s u 34) (g.valR s u 35) (3/4:ℝ) (Graph.row wf s u 0 13 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 2 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 12 25 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 16 29 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 17 30 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 21 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 35 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 0 ⟨.ge, 0, 25⟩ rfl) (h.get 8 ⟨.ge, 4, 29⟩ rfl) (h.get 17 ⟨.le, 8, 30⟩ rfl) (h.get 24 ⟨.ge, 12, 34⟩ rfl) (h.get 25 ⟨.le, 12, 35⟩ rfl) (by norm_num)

theorem core2 (s0 u0 u4 u8 x13 x14 x15 x26 x29 x30 x34 x35 y0 : ℝ)
    (ex13 : x13 = (u0 - u4))
    (ex14 : x14 = (u8 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex26 : x26 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g1 : s0 ≤ x26 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g16 : x29 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g24 : x34 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((17:ℤ):ℝ)/((4:ℕ):ℝ))
    : x15 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 4 - s0 := by linear_combination g1 + ex26
  have h3 : (0:ℝ) ≤ 2 - u0 := by linear_combination g9 + ex30
  have h4 : (0:ℝ) ≤ 2 + u4 := by linear_combination g16 - ex29
  have h6 : (0:ℝ) ≤ u8 := by linear_combination g24 - ex34
  have h7 : (0:ℝ) ≤ 1/16 - u8 := by linear_combination g25 + ex35
  have h8 : x14 = u0*u8 - u4*u8 := by linear_combination ex14 + (u8)*ex13
  have h9 : x15 = s0 + u0*u8 - u4*u8 := by linear_combination ex15 + h8
  have h11 : (0:ℝ) ≤ 17/4 - s0 - u0*u8 + u4*u8 := by linear_combination h1 + 4*h7 + (mul_nonneg h6 h3) + (mul_nonneg h6 h4)
  have h12 : x15 ≤ y0 := by linear_combination h11 + h9 - ey0
  exact h12

/-- mass upper bound -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (17/4:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 26) (g.valR s u 29) (g.valR s u 30) (g.valR s u 34) (g.valR s u 35) (17/4:ℝ) (Graph.row wf s u 0 13 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 2 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 13 26 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 16 29 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 17 30 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 21 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 35 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 1 ⟨.le, 0, 26⟩ rfl) (h.get 9 ⟨.le, 4, 30⟩ rfl) (h.get 16 ⟨.ge, 8, 29⟩ rfl) (h.get 24 ⟨.ge, 12, 34⟩ rfl) (h.get 25 ⟨.le, 12, 35⟩ rfl) (by norm_num)

theorem core3 (s1 u1 u5 u8 x16 x17 x18 y0 y1 y2 y3 : ℝ)
    (ex16 : x16 = (u1 - u5))
    (ex17 : x17 = (u8 * x16))
    (ex18 : x18 = (s1 + x17))
    (ey0 : y0 = (u5 * u8))
    (ey1 : y1 = (x18 + y0))
    (ey2 : y2 = (u1 * u8))
    (ey3 : y3 = (s1 + y2))
    : y1 = y3 := by
  have h8 : x17 = u1*u8 - u5*u8 := by linear_combination ex17 + (u8)*ex16
  have h9 : x18 = s1 + u1*u8 - u5*u8 := by linear_combination ex18 + h8
  have h10 : y1 = s1 + u1*u8 := by linear_combination ey1 + h9 + ey0
  have h11 : y3 = s1 + u1*u8 := by linear_combination ey3 + ey2
  have h12 : y1 = y3 := by linear_combination h10 - h11
  exact h12

/-- x momentum balance -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 1) + ((u 5) * (u 8))) = ((s 1) + ((u 1) * (u 8)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 5 9 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 5 rfl rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 12) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) _ _ _ _ (Graph.row wf s u 3 16 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 4 17 (.bin .mul 12 16) rfl rfl) (Graph.row wf s u 5 18 (.bin .add 1 17) rfl rfl) rfl rfl rfl rfl

theorem core4 (s1 u1 u5 u8 x16 x17 x18 x26 x27 x31 x34 x35 y0 : ℝ)
    (ex16 : x16 = (u1 - u5))
    (ex17 : x17 = (u8 * x16))
    (ex18 : x18 = (s1 + x17))
    (ex26 : x26 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31 : x31 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g2 : x27 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x31 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g19 : u5 ≤ x26 + ((0:ℕ):ℝ)/2^0)
    (g24 : x34 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-3:ℤ):ℝ)/((2:ℕ):ℝ))
    : y0 ≤ x18 := by
  have h0 : (0:ℝ) ≤ 1 + s1 := by linear_combination g2 - ex27
  have h2 : (0:ℝ) ≤ 4 + u1 := by linear_combination g10 - ex31
  have h5 : (0:ℝ) ≤ 4 - u5 := by linear_combination g19 + ex26
  have h6 : (0:ℝ) ≤ u8 := by linear_combination g24 - ex34
  have h7 : (0:ℝ) ≤ 1/16 - u8 := by linear_combination g25 + ex35
  have h8 : x17 = u1*u8 - u5*u8 := by linear_combination ex17 + (u8)*ex16
  have h9 : x18 = s1 + u1*u8 - u5*u8 := by linear_combination ex18 + h8
  have h10 : (0:ℝ) ≤ 3/2 + s1 + u1*u8 - u5*u8 := by linear_combination h0 + 8*h7 + (mul_nonneg h6 h2) + (mul_nonneg h6 h5)
  have h11 : y0 ≤ x18 := by linear_combination h10 + ey0 - h9
  exact h11

/-- x momentum lower bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := (-3/2:ℝ) ≤ (n 1)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 12) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 26) (g.valR s u 27) (g.valR s u 31) (g.valR s u 34) (g.valR s u 35) (-3/2:ℝ) (Graph.row wf s u 3 16 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 4 17 (.bin .mul 12 16) rfl rfl) (Graph.row wf s u 5 18 (.bin .add 1 17) rfl rfl) (Graph.row wf s u 13 26 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 14 27 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (Graph.row wf s u 18 31 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 21 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 35 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 2 ⟨.ge, 1, 27⟩ rfl) (h.get 10 ⟨.ge, 5, 31⟩ rfl) (h.get 19 ⟨.le, 9, 26⟩ rfl) (h.get 24 ⟨.ge, 12, 34⟩ rfl) (h.get 25 ⟨.le, 12, 35⟩ rfl) (by norm_num)

theorem core5 (s1 u1 u5 u8 x16 x17 x18 x25 x26 x31 x34 x35 y0 : ℝ)
    (ex16 : x16 = (u1 - u5))
    (ex17 : x17 = (u8 * x16))
    (ex18 : x18 = (s1 + x17))
    (ex25 : x25 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31 : x31 = ((-4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g3 : s1 ≤ x25 + ((0:ℕ):ℝ)/2^0)
    (g11 : u1 ≤ x26 + ((0:ℕ):ℝ)/2^0)
    (g18 : x31 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g24 : x34 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    : x18 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1 - s1 := by linear_combination g3 + ex25
  have h3 : (0:ℝ) ≤ 4 - u1 := by linear_combination g11 + ex26
  have h4 : (0:ℝ) ≤ 4 + u5 := by linear_combination g18 - ex31
  have h6 : (0:ℝ) ≤ u8 := by linear_combination g24 - ex34
  have h7 : (0:ℝ) ≤ 1/16 - u8 := by linear_combination g25 + ex35
  have h8 : x17 = u1*u8 - u5*u8 := by linear_combination ex17 + (u8)*ex16
  have h9 : x18 = s1 + u1*u8 - u5*u8 := by linear_combination ex18 + h8
  have h10 : (0:ℝ) ≤ 3/2 - s1 - u1*u8 + u5*u8 := by linear_combination h1 + 8*h7 + (mul_nonneg h6 h3) + (mul_nonneg h6 h4)
  have h11 : x18 ≤ y0 := by linear_combination h10 + h9 - ey0
  exact h11

/-- x momentum upper bound -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (3/2:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 12) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 25) (g.valR s u 26) (g.valR s u 31) (g.valR s u 34) (g.valR s u 35) (3/2:ℝ) (Graph.row wf s u 3 16 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 4 17 (.bin .mul 12 16) rfl rfl) (Graph.row wf s u 5 18 (.bin .add 1 17) rfl rfl) (Graph.row wf s u 12 25 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 26 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 18 31 (.lit 0xc010000000000000 (-4) 1) rfl rfl) (Graph.row wf s u 21 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 35 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 3 ⟨.le, 1, 25⟩ rfl) (h.get 11 ⟨.le, 5, 26⟩ rfl) (h.get 18 ⟨.ge, 9, 31⟩ rfl) (h.get 24 ⟨.ge, 12, 34⟩ rfl) (h.get 25 ⟨.le, 12, 35⟩ rfl) (by norm_num)

theorem core6 (s2 u2 u6 u8 x19 x20 x21 y0 y1 y2 y3 : ℝ)
    (ex19 : x19 = (u2 - u6))
    (ex20 : x20 = (u8 * x19))
    (ex21 : x21 = (s2 + x20))
    (ey0 : y0 = (u6 * u8))
    (ey1 : y1 = (x21 + y0))
    (ey2 : y2 = (u2 * u8))
    (ey3 : y3 = (s2 + y2))
    : y1 = y3 := by
  have h8 : x20 = u2*u8 - u6*u8 := by linear_combination ex20 + (u8)*ex19
  have h9 : x21 = s2 + u2*u8 - u6*u8 := by linear_combination ex21 + h8
  have h10 : y1 = s2 + u2*u8 := by linear_combination ey1 + h9 + ey0
  have h11 : y3 = s2 + u2*u8 := by linear_combination ey3 + ey2
  have h12 : y1 = y3 := by linear_combination h10 - h11
  exact h12

/-- y momentum balance -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((n 2) + ((u 6) * (u 8))) = ((s 2) + ((u 2) * (u 8)))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 2 6 rfl rfl)]
  exact core6 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 12) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) _ _ _ _ (Graph.row wf s u 6 19 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 7 20 (.bin .mul 12 19) rfl rfl) (Graph.row wf s u 8 21 (.bin .add 2 20) rfl rfl) rfl rfl rfl rfl

theorem core7 (s2 u2 u6 u8 x19 x20 x21 x27 x29 x30 x34 x35 y0 : ℝ)
    (ex19 : x19 = (u2 - u6))
    (ex20 : x20 = (u8 * x19))
    (ex21 : x21 = (s2 + x20))
    (ex27 : x27 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g4 : x27 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g12 : x29 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g21 : u6 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g24 : x34 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-5:ℤ):ℝ)/((4:ℕ):ℝ))
    : y0 ≤ x21 := by
  have h0 : (0:ℝ) ≤ 1 + s2 := by linear_combination g4 - ex27
  have h2 : (0:ℝ) ≤ 2 + u2 := by linear_combination g12 - ex29
  have h5 : (0:ℝ) ≤ 2 - u6 := by linear_combination g21 + ex30
  have h6 : (0:ℝ) ≤ u8 := by linear_combination g24 - ex34
  have h7 : (0:ℝ) ≤ 1/16 - u8 := by linear_combination g25 + ex35
  have h8 : x20 = u2*u8 - u6*u8 := by linear_combination ex20 + (u8)*ex19
  have h9 : x21 = s2 + u2*u8 - u6*u8 := by linear_combination ex21 + h8
  have h10 : (0:ℝ) ≤ 5/4 + s2 + u2*u8 - u6*u8 := by linear_combination h0 + 4*h7 + (mul_nonneg h6 h2) + (mul_nonneg h6 h5)
  have h11 : y0 ≤ x21 := by linear_combination h10 + ey0 - h9
  exact h11

/-- y momentum lower bound -/
def Fact7 (s u n : Nat → ℝ) : Prop := (-5/4:ℝ) ≤ (n 2)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 12) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 27) (g.valR s u 29) (g.valR s u 30) (g.valR s u 34) (g.valR s u 35) (-5/4:ℝ) (Graph.row wf s u 6 19 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 7 20 (.bin .mul 12 19) rfl rfl) (Graph.row wf s u 8 21 (.bin .add 2 20) rfl rfl) (Graph.row wf s u 14 27 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (Graph.row wf s u 16 29 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 17 30 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 21 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 35 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 4 ⟨.ge, 2, 27⟩ rfl) (h.get 12 ⟨.ge, 6, 29⟩ rfl) (h.get 21 ⟨.le, 10, 30⟩ rfl) (h.get 24 ⟨.ge, 12, 34⟩ rfl) (h.get 25 ⟨.le, 12, 35⟩ rfl) (by norm_num)

theorem core8 (s2 u2 u6 u8 x19 x20 x21 x25 x29 x30 x34 x35 y0 : ℝ)
    (ex19 : x19 = (u2 - u6))
    (ex20 : x20 = (u8 * x19))
    (ex21 : x21 = (s2 + x20))
    (ex25 : x25 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g5 : s2 ≤ x25 + ((0:ℕ):ℝ)/2^0)
    (g13 : u2 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g20 : x29 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g24 : x34 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((5:ℤ):ℝ)/((4:ℕ):ℝ))
    : x21 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 1 - s2 := by linear_combination g5 + ex25
  have h3 : (0:ℝ) ≤ 2 - u2 := by linear_combination g13 + ex30
  have h4 : (0:ℝ) ≤ 2 + u6 := by linear_combination g20 - ex29
  have h6 : (0:ℝ) ≤ u8 := by linear_combination g24 - ex34
  have h7 : (0:ℝ) ≤ 1/16 - u8 := by linear_combination g25 + ex35
  have h8 : x20 = u2*u8 - u6*u8 := by linear_combination ex20 + (u8)*ex19
  have h9 : x21 = s2 + u2*u8 - u6*u8 := by linear_combination ex21 + h8
  have h10 : (0:ℝ) ≤ 5/4 - s2 - u2*u8 + u6*u8 := by linear_combination h1 + 4*h7 + (mul_nonneg h6 h3) + (mul_nonneg h6 h4)
  have h11 : x21 ≤ y0 := by linear_combination h10 + h9 - ey0
  exact h11

/-- y momentum upper bound -/
def Fact8 (s u n : Nat → ℝ) : Prop := (n 2) ≤ (5/4:ℝ)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  exact core8 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 12) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 25) (g.valR s u 29) (g.valR s u 30) (g.valR s u 34) (g.valR s u 35) (5/4:ℝ) (Graph.row wf s u 6 19 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 7 20 (.bin .mul 12 19) rfl rfl) (Graph.row wf s u 8 21 (.bin .add 2 20) rfl rfl) (Graph.row wf s u 12 25 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 16 29 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 17 30 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 21 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 35 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 5 ⟨.le, 2, 25⟩ rfl) (h.get 13 ⟨.le, 6, 30⟩ rfl) (h.get 20 ⟨.ge, 10, 29⟩ rfl) (h.get 24 ⟨.ge, 12, 34⟩ rfl) (h.get 25 ⟨.le, 12, 35⟩ rfl) (by norm_num)

theorem core9 (s3 u3 u7 u8 x22 x23 x24 y0 y1 y2 y3 : ℝ)
    (ex22 : x22 = (u3 - u7))
    (ex23 : x23 = (u8 * x22))
    (ex24 : x24 = (s3 + x23))
    (ey0 : y0 = (u7 * u8))
    (ey1 : y1 = (x24 + y0))
    (ey2 : y2 = (u3 * u8))
    (ey3 : y3 = (s3 + y2))
    : y1 = y3 := by
  have h8 : x23 = u3*u8 - u7*u8 := by linear_combination ex23 + (u8)*ex22
  have h9 : x24 = s3 + u3*u8 - u7*u8 := by linear_combination ex24 + h8
  have h10 : y1 = s3 + u3*u8 := by linear_combination ey1 + h9 + ey0
  have h11 : y3 = s3 + u3*u8 := by linear_combination ey3 + ey2
  have h12 : y1 = y3 := by linear_combination h10 - h11
  exact h12

/-- total energy balance -/
def Fact9 (s u n : Nat → ℝ) : Prop := ((n 3) + ((u 7) * (u 8))) = ((s 3) + ((u 3) * (u 8)))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 3 7 rfl rfl)]
  exact core9 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 12) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) _ _ _ _ (Graph.row wf s u 9 22 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 10 23 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 11 24 (.bin .add 3 23) rfl rfl) rfl rfl rfl rfl

theorem core10 (s3 u3 u7 u8 x22 x23 x24 x26 x32 x33 x34 x35 y0 : ℝ)
    (ex22 : x22 = (u3 - u7))
    (ex23 : x23 = (u8 * x22))
    (ex24 : x24 = (s3 + x23))
    (ex26 : x26 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex32 : x32 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g6 : x26 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g14 : x32 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g23 : u7 ≤ x33 + ((0:ℕ):ℝ)/2^0)
    (g24 : x34 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x24 := by
  have h0 : (0:ℝ) ≤ -4 + s3 := by linear_combination g6 - ex26
  have h2 : (0:ℝ) ≤ 8 + u3 := by linear_combination g14 - ex32
  have h5 : (0:ℝ) ≤ 8 - u7 := by linear_combination g23 + ex33
  have h6 : (0:ℝ) ≤ u8 := by linear_combination g24 - ex34
  have h7 : (0:ℝ) ≤ 1/16 - u8 := by linear_combination g25 + ex35
  have h8 : x23 = u3*u8 - u7*u8 := by linear_combination ex23 + (u8)*ex22
  have h9 : x24 = s3 + u3*u8 - u7*u8 := by linear_combination ex24 + h8
  have h11 : (0:ℝ) ≤ -3 + s3 + u3*u8 - u7*u8 := by linear_combination h0 + 16*h7 + (mul_nonneg h6 h2) + (mul_nonneg h6 h5)
  have h12 : y0 ≤ x24 := by linear_combination h11 + ey0 - h9
  exact h12

/-- total energy lower bound -/
def Fact10 (s u n : Nat → ℝ) : Prop := (3:ℝ) ≤ (n 3)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  exact core10 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 12) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 26) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (3:ℝ) (Graph.row wf s u 9 22 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 10 23 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 11 24 (.bin .add 3 23) rfl rfl) (Graph.row wf s u 13 26 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 19 32 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (Graph.row wf s u 20 33 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 21 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 35 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 6 ⟨.ge, 3, 26⟩ rfl) (h.get 14 ⟨.ge, 7, 32⟩ rfl) (h.get 23 ⟨.le, 11, 33⟩ rfl) (h.get 24 ⟨.ge, 12, 34⟩ rfl) (h.get 25 ⟨.le, 12, 35⟩ rfl) (by norm_num)

theorem core11 (s3 u3 u7 u8 x22 x23 x24 x28 x32 x33 x34 x35 y0 : ℝ)
    (ex22 : x22 = (u3 - u7))
    (ex23 : x23 = (u8 * x22))
    (ex24 : x24 = (s3 + x23))
    (ex28 : x28 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex32 : x32 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g7 : s3 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g15 : u3 ≤ x33 + ((0:ℕ):ℝ)/2^0)
    (g22 : x32 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g24 : x34 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x35 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((17:ℤ):ℝ)/((1:ℕ):ℝ))
    : x24 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 16 - s3 := by linear_combination g7 + ex28
  have h3 : (0:ℝ) ≤ 8 - u3 := by linear_combination g15 + ex33
  have h4 : (0:ℝ) ≤ 8 + u7 := by linear_combination g22 - ex32
  have h6 : (0:ℝ) ≤ u8 := by linear_combination g24 - ex34
  have h7 : (0:ℝ) ≤ 1/16 - u8 := by linear_combination g25 + ex35
  have h8 : x23 = u3*u8 - u7*u8 := by linear_combination ex23 + (u8)*ex22
  have h9 : x24 = s3 + u3*u8 - u7*u8 := by linear_combination ex24 + h8
  have h11 : (0:ℝ) ≤ 17 - s3 - u3*u8 + u7*u8 := by linear_combination h1 + 16*h7 + (mul_nonneg h6 h3) + (mul_nonneg h6 h4)
  have h12 : x24 ≤ y0 := by linear_combination h11 + h9 - ey0
  exact h12

/-- total energy upper bound -/
def Fact11 (s u n : Nat → ℝ) : Prop := (n 3) ≤ (17:ℝ)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  exact core11 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 12) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 28) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (17:ℝ) (Graph.row wf s u 9 22 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 10 23 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 11 24 (.bin .add 3 23) rfl rfl) (Graph.row wf s u 15 28 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 19 32 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (Graph.row wf s u 20 33 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 21 34 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 35 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 7 ⟨.le, 3, 28⟩ rfl) (h.get 15 ⟨.le, 7, 33⟩ rfl) (h.get 22 ⟨.ge, 11, 32⟩ rfl) (h.get 24 ⟨.ge, 12, 34⟩ rfl) (h.get 25 ⟨.le, 12, 35⟩ rfl) (by norm_num)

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
    Fact11 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 13 23])
def gStep : StepCert := ⟨100, gPlan, [(0, 622593, 70), (1, 655361, 71), (2, 917505, 72), (3, 622593, 68)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(622593, 70), (655361, 71), (917505, 72), (622593, 68)], [], 1, [(622593, 70), (655361, 71), (917505, 72), (622593, 68)], []⟩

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
def stepSource : Source := ⟨4, 9, 0, [
    .state 0,
    .inp 8,
    .inp 0,
    .inp 4,
    .bin .sub 2 3,
    .bin .mul 1 4,
    .bin .add 0 5,
    .state 1,
    .inp 1,
    .inp 5,
    .bin .sub 8 9,
    .bin .mul 1 10,
    .bin .add 7 11,
    .state 2,
    .inp 2,
    .inp 6,
    .bin .sub 14 15,
    .bin .mul 1 16,
    .bin .add 13 17,
    .state 3,
    .inp 3,
    .inp 7,
    .bin .sub 20 21,
    .bin .mul 1 22,
    .bin .add 19 23,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fb0000000000000 (1) 16],
  [6, 12, 18, 24], [⟨.ge, 0, 25⟩, ⟨.le, 0, 26⟩, ⟨.ge, 7, 27⟩, ⟨.le, 7, 25⟩, ⟨.ge, 13, 27⟩, ⟨.le, 13, 25⟩, ⟨.ge, 19, 26⟩, ⟨.le, 19, 28⟩, ⟨.ge, 2, 29⟩, ⟨.le, 2, 30⟩, ⟨.ge, 8, 31⟩, ⟨.le, 8, 26⟩, ⟨.ge, 14, 29⟩, ⟨.le, 14, 30⟩, ⟨.ge, 20, 32⟩, ⟨.le, 20, 33⟩, ⟨.ge, 3, 29⟩, ⟨.le, 3, 30⟩, ⟨.ge, 9, 31⟩, ⟨.le, 9, 26⟩, ⟨.ge, 15, 29⟩, ⟨.le, 15, 30⟩, ⟨.ge, 21, 32⟩, ⟨.le, 21, 33⟩, ⟨.ge, 1, 34⟩, ⟨.le, 1, 35⟩]⟩
def stepIds : List Nat := [0, 12, 4, 8, 13, 14, 15, 1, 5, 9, 16, 17, 18, 2, 6, 10, 19, 20, 21, 3, 7, 11, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
