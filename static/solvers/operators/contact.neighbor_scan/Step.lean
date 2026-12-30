import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨5, 7, [
    .bin .mul 5 8,
    .bin .add 7 12,
    .bin .add 0 13,
    .bin .sub 14 7,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 15 16,
    .bin .add 10 17,
    .bin .mul 0 16,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 8 20,
    .bin .add 6 9,
    .bin .mul 21 22,
    .bin .add 19 23,
    .bin .add 10 24,
    .bin .sub 18 11,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 26 27 28 27,
    .bin .sub 25 11,
    .ite .gt 30 27 28 27,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4040000000000000 (32) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3f90000000000000 (1) 64],
  [14, 18, 25, 29, 31], [⟨.ge, 0, 27⟩, ⟨.le, 0, 28⟩, ⟨.ge, 5, 27⟩, ⟨.le, 5, 32⟩, ⟨.ge, 6, 27⟩, ⟨.le, 6, 33⟩, ⟨.ge, 7, 27⟩, ⟨.le, 7, 34⟩, ⟨.ge, 8, 35⟩, ⟨.le, 8, 36⟩, ⟨.ge, 9, 27⟩, ⟨.le, 9, 20⟩, ⟨.ge, 10, 37⟩, ⟨.le, 10, 38⟩, ⟨.ge, 11, 38⟩, ⟨.le, 11, 28⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 91, 129, 39, [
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
    .ldF 124 7 0,
    .ldF 125 7 8,
    .ldF 126 7 16,
    .ldF 127 7 24,
    .ldF 128 7 32,
    .cvta 14 2,
    .madw 16 1 56 14,
    .ldF 27 16 0,
    .ldF 28 16 8,
    .ldF 29 16 16,
    .ldF 30 16 24,
    .ldF 31 16 32,
    .ldF 32 16 40,
    .ldF 33 16 48,
    .bin .mul 34 27 30,
    .bin .add 37 29 34,
    .immF 68 4616189618054758400,
    .bin .mul 40 30 68,
    .bin .add 43 28 31,
    .bin .mul 46 40 43,
    .immF 66 0,
    .bit .ge 15 27 66,
    .imm32 90 1,
    .and32 16 90 15,
    .immF 52 4625196817309499392,
    .bit .le 19 27 52,
    .and32 20 16 19,
    .bit .ge 23 28 66,
    .and32 24 20 23,
    .immF 56 4629700416936869888,
    .bit .le 27 28 56,
    .and32 28 24 27,
    .bit .ge 31 29 66,
    .and32 32 28 31,
    .immF 60 4598175219545276416,
    .bit .le 35 29 60,
    .and32 36 32 35,
    .immF 62 4553139223271571456,
    .bit .ge 39 30 62,
    .and32 40 36 39,
    .immF 64 4589168020290535424,
    .bit .le 43 30 64,
    .and32 44 40 43,
    .bit .ge 47 31 66,
    .and32 48 44 47,
    .bit .le 51 31 68,
    .and32 52 48 51,
    .immF 70 4562146422526312448,
    .bit .ge 55 32 70,
    .and32 56 52 55,
    .immF 74 4580160821035794432,
    .bit .le 59 32 74,
    .and32 60 56 59,
    .bit .ge 63 33 74,
    .and32 64 60 63,
    .immF 76 4607182418800017408,
    .bit .le 67 33 76,
    .and32 68 64 67,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 90 1,
    .imm32 88 0,
    .movF 123 124], .next⟩,
  ⟨some 3, true, [
    .and32 74 90 68,
    .bin .add 124 123 37,
    .bin .sub 80 124 29,
    .immF 91 4611686018427387904,
    .bin .mul 83 80 91,
    .bin .add 125 32 83,
    .bin .mul 89 123 91,
    .bin .add 92 89 46,
    .bin .add 126 32 92,
    .bin .sub 98 125 33,
    .immF 117 4607182418800017408,
    .immF 115 0,
    .sel .gt 127 98 115 117 115,
    .bin .sub 106 126 33,
    .sel .gt 128 106 115 117 115,
    .bit .ge 77 123 115,
    .and32 78 74 77,
    .bit .le 81 123 117,
    .and32 90 78 81,
    .add32 88 88 1,
    .setpR .lt 3 88 8,
    .movF 123 124], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 25 3,
    .madw 27 1 40 25,
    .cvta 29 4,
    .madw 31 1 4 29,
    .stF 27 0 124,
    .stF 27 8 125,
    .stF 27 16 126,
    .stF 27 24 127,
    .stF 27 32 128,
    .st32 31 0 90], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 20, 21, 22, 23, 27, 28, 32, 33, 34, 35, 36, 37, 38],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 0, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 21, 22, 23, 0, 2, 0, 0, 0, 3, 0, 4, 0, 0, 5, 0, 6, 0, 0, 7, 0, 0, 8, 0, 0, 9, 0, 10, 0, 11, 0, 0, 12, 0, 0, 13, 0, 14, 0, 0, 15, 0, 0],
  [0, 0, 0],
  [0, 14, 15, 0, 17, 18, 19, 24, 25, 26, 0, 0, 29, 30, 31, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(123, (.val 0)), (37, (.val 13)), (29, (.val 7)), (32, (.val 10)), (46, (.val 23)), (33, (.val 11))], [(90, (.flg true 0)), (68, (.flg false 65532)), (88, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(124, (.val 0)), (125, (.val 1)), (126, (.val 2)), (127, (.val 3)), (128, (.val 4))], [(1, .env), (90, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u2 u3 x12 x13 x14 y0 y1 y2 : ℝ)
    (ex12 : x12 = (u0 * u3))
    (ex13 : x13 = (u2 + x12))
    (ex14 : x14 = (s0 + x13))
    (ey0 : y0 = (x14 - s0))
    (ey1 : y1 = (y0 - u2))
    (ey2 : y2 = (u0 * u3))
    : y1 = y2 := by
  have h8 : x13 = u0*u3 + u2 := by linear_combination ex13 + ex12
  have h9 : x14 = s0 + u0*u3 + u2 := by linear_combination ex14 + h8
  have h10 : y0 = u0*u3 + u2 := by linear_combination ey0 + h9
  have h11 : y1 = u0*u3 := by linear_combination ey1 + h10
  have h12 : y1 = y2 := by linear_combination h11 - ey2
  exact h12

/-- Travel balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 0) - (s 0)) - (u 2)) = ((u 0) * (u 3))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 2 7 rfl rfl), ← (Graph.input wf s u 0 5 rfl rfl), ← (Graph.input wf s u 3 8 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) _ _ _ (Graph.row wf s u 0 12 (.bin .mul 5 8) rfl rfl) (Graph.row wf s u 1 13 (.bin .add 7 12) rfl rfl) (Graph.row wf s u 2 14 (.bin .add 0 13) rfl rfl) rfl rfl rfl

theorem core1 (s0 u0 u2 u3 x12 x13 x14 x27 x35 y0 : ℝ)
    (ex12 : x12 = (u0 * u3))
    (ex13 : x13 = (u2 + x12))
    (ex14 : x14 = (s0 + x13))
    (ex27 : x27 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((4096:ℕ):ℝ))
    (g2 : x27 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x35 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 + u2))
    : y0 ≤ x14 := by
  have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex27
  have h6 : (0:ℝ) ≤ -1/4096 + u3 := by linear_combination g8 - ex35
  have h8 : x13 = u0*u3 + u2 := by linear_combination ex13 + ex12
  have h9 : x14 = s0 + u0*u3 + u2 := by linear_combination ex14 + h8
  have h10 : (0:ℝ) < u3 := by linear_combination h6
  have h11 : (0:ℝ) ≤ u0*u3 := by linear_combination (mul_nonneg h2 h10.le)
  have h12 : y0 ≤ x14 := by linear_combination h11 + ey0 - h9
  exact h12

/-- Travel includes the correction -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((s 0) + (u 2)) ≤ (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 2 7 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 27) (g.valR s u 35) _ (Graph.row wf s u 0 12 (.bin .mul 5 8) rfl rfl) (Graph.row wf s u 1 13 (.bin .add 7 12) rfl rfl) (Graph.row wf s u 2 14 (.bin .add 0 13) rfl rfl) (Graph.row wf s u 15 27 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 23 35 (.lit 0x3f30000000000000 (1) 4096) rfl rfl) (h.get 2 ⟨.ge, 5, 27⟩ rfl) (h.get 8 ⟨.ge, 8, 35⟩ rfl) rfl

theorem core2 (s0 u0 u2 u3 u5 x12 x13 x14 x15 x16 x17 x18 y0 y1 y2 y3 y4 : ℝ)
    (ex12 : x12 = (u0 * u3))
    (ex13 : x13 = (u2 + x12))
    (ex14 : x14 = (s0 + x13))
    (ex15 : x15 = (x14 - u2))
    (ex16 : x16 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (x15 * x16))
    (ex18 : x18 = (u5 + x17))
    (ey0 : y0 = (x18 - u5))
    (ey1 : y1 = (u0 * u3))
    (ey2 : y2 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (s0 + y1))
    (ey4 : y4 = (y2 * y3))
    : y0 = y4 := by
  have h10 : x13 = u0*u3 + u2 := by linear_combination ex13 + ex12
  have h11 : x14 = s0 + u0*u3 + u2 := by linear_combination ex14 + h10
  have h12 : x15 = s0 + u0*u3 := by linear_combination ex15 + h11
  have h13 : x17 = 2*s0 + 2*u0*u3 := by linear_combination ex17 + (x16)*h12 + (s0 + u0*u3)*ex16
  have h14 : x18 = 2*s0 + 2*u0*u3 + u5 := by linear_combination ex18 + h13
  have h15 : y0 = 2*s0 + 2*u0*u3 := by linear_combination ey0 + h14
  have h16 : y3 = s0 + u0*u3 := by linear_combination ey3 + ey1
  have h17 : y4 = 2*s0 + 2*u0*u3 := by linear_combination ey4 + (y3)*ey2 + (2)*h16
  have h18 : y0 = y4 := by linear_combination h15 - h17
  exact h18

/-- Current correction is deferred -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 1) - (u 5)) = ((2:ℝ) * ((s 0) + ((u 0) * (u 3))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 5 10 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 5 rfl rfl), ← (Graph.input wf s u 3 8 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) _ _ (2:ℝ) _ _ (Graph.row wf s u 0 12 (.bin .mul 5 8) rfl rfl) (Graph.row wf s u 1 13 (.bin .add 7 12) rfl rfl) (Graph.row wf s u 2 14 (.bin .add 0 13) rfl rfl) (Graph.row wf s u 3 15 (.bin .sub 14 7) rfl rfl) (Graph.row wf s u 4 16 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 5 17 (.bin .mul 15 16) rfl rfl) (Graph.row wf s u 6 18 (.bin .add 10 17) rfl rfl) rfl rfl (by norm_num) rfl rfl

theorem core3 (s0 u0 u1 u2 u3 u4 u5 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex12 : x12 = (u0 * u3))
    (ex13 : x13 = (u2 + x12))
    (ex14 : x14 = (s0 + x13))
    (ex15 : x15 = (x14 - u2))
    (ex16 : x16 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (x15 * x16))
    (ex18 : x18 = (u5 + x17))
    (ex19 : x19 = (s0 * x16))
    (ex20 : x20 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21 : x21 = (u3 * x20))
    (ex22 : x22 = (u1 + u4))
    (ex23 : x23 = (x21 * x22))
    (ex24 : x24 = (x19 + x23))
    (ex25 : x25 = (u5 + x24))
    (ey0 : y0 = (x25 - x18))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (u1 + u4))
    (ey3 : y3 = (u3 * y1))
    (ey4 : y4 = (y1 * y2))
    (ey5 : y5 = (y4 - u0))
    (ey6 : y6 = (y3 * y5))
    : y0 = y6 := by
  have h14 : x13 = u0*u3 + u2 := by linear_combination ex13 + ex12
  have h15 : x14 = s0 + u0*u3 + u2 := by linear_combination ex14 + h14
  have h16 : x15 = s0 + u0*u3 := by linear_combination ex15 + h15
  have h17 : x17 = 2*s0 + 2*u0*u3 := by linear_combination ex17 + (x16)*h16 + (s0 + u0*u3)*ex16
  have h18 : x18 = 2*s0 + 2*u0*u3 + u5 := by linear_combination ex18 + h17
  have h19 : x19 = 2*s0 := by linear_combination ex19 + (s0)*ex16
  have h20 : x21 = 4*u3 := by linear_combination ex21 + (u3)*ex20
  have h21 : x23 = 4*u1*u3 + 4*u3*u4 := by linear_combination ex23 + (x22)*h20 + (4*u3)*ex22
  have h22 : x24 = 2*s0 + 4*u1*u3 + 4*u3*u4 := by linear_combination ex24 + h19 + h21
  have h23 : x25 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 := by linear_combination ex25 + h22
  have h24 : y3 = 2*u3 := by linear_combination ey3 + (u3)*ey1
  have h25 : y4 = 2*u1 + 2*u4 := by linear_combination ey4 + (y2)*ey1 + (2)*ey2
  have h26 : y5 = -u0 + 2*u1 + 2*u4 := by linear_combination ey5 + h25
  have h27 : y0 = -2*u0*u3 + 4*u1*u3 + 4*u3*u4 := by linear_combination ey0 + h23 - h18
  have h28 : y6 = -2*u0*u3 + 4*u1*u3 + 4*u3*u4 := by linear_combination ey6 + (y5)*h24 + (2*u3)*h26
  have h29 : y0 = y6 := by linear_combination h27 - h28
  exact h29

/-- Difference between safety distances -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 2) - (n 1)) = (((u 3) * (2:ℝ)) * (((2:ℝ) * ((u 1) + (u 4))) - (u 0)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 3 8 rfl rfl), ← (Graph.input wf s u 1 6 rfl rfl), ← (Graph.input wf s u 4 9 rfl rfl), ← (Graph.input wf s u 0 5 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) _ (2:ℝ) _ _ _ _ _ (Graph.row wf s u 0 12 (.bin .mul 5 8) rfl rfl) (Graph.row wf s u 1 13 (.bin .add 7 12) rfl rfl) (Graph.row wf s u 2 14 (.bin .add 0 13) rfl rfl) (Graph.row wf s u 3 15 (.bin .sub 14 7) rfl rfl) (Graph.row wf s u 4 16 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 5 17 (.bin .mul 15 16) rfl rfl) (Graph.row wf s u 6 18 (.bin .add 10 17) rfl rfl) (Graph.row wf s u 7 19 (.bin .mul 0 16) rfl rfl) (Graph.row wf s u 8 20 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 9 21 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 10 22 (.bin .add 6 9) rfl rfl) (Graph.row wf s u 11 23 (.bin .mul 21 22) rfl rfl) (Graph.row wf s u 12 24 (.bin .add 19 23) rfl rfl) (Graph.row wf s u 13 25 (.bin .add 10 24) rfl rfl) rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core4 (s0 u0 u2 u3 u5 u6 x12 x13 x14 x15 x16 x17 x18 x26 x27 x28 x29 y0 y1 y2 y3 : ℝ)
    (ex12 : x12 = (u0 * u3))
    (ex13 : x13 = (u2 + x12))
    (ex14 : x14 = (s0 + x13))
    (ex15 : x15 = (x14 - u2))
    (ex16 : x16 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (x15 * x16))
    (ex18 : x18 = (u5 + x17))
    (ex26 : x26 = (x18 - u6))
    (ex27 : x27 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29a : x27 < x26 → x29 = x28)
    (ex29b : x26 ≤ x27 → x29 = x27)
    (ey0 : y0 = (x18 - u6))
    (ey1 : y1 = (x29 * y0))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (max y0 y2))
    : y1 = y3 := by
  rcases lt_or_ge y0 y2 with c0 | c0
  · rcases lt_or_ge x27 x26 with c1 | c1
    · have h12 : x13 = u0*u3 + u2 := by linear_combination ex13 + ex12
      have h13 : x14 = s0 + u0*u3 + u2 := by linear_combination ex14 + h12
      have h14 : x15 = s0 + u0*u3 := by linear_combination ex15 + h13
      have h15 : x17 = 2*s0 + 2*u0*u3 := by linear_combination ex17 + (x16)*h14 + (s0 + u0*u3)*ex16
      have h16 : x18 = 2*s0 + 2*u0*u3 + u5 := by linear_combination ex18 + h15
      have h17 : x26 = 2*s0 + 2*u0*u3 + u5 - u6 := by linear_combination ex26 + h16
      have h18 : (0:ℝ) < 2*s0 + 2*u0*u3 + u5 - u6 := by linear_combination c1 - ex27 + h17
      have h19 : y0 = 2*s0 + 2*u0*u3 + u5 - u6 := by linear_combination ey0 + h16
      have h20 : (0:ℝ) < -2*s0 - 2*u0*u3 - u5 + u6 := by linear_combination c0 - h19 + ey2
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h18 + 1/2*h20)).elim
    · have h12 : x13 = u0*u3 + u2 := by linear_combination ex13 + ex12
      have h13 : x14 = s0 + u0*u3 + u2 := by linear_combination ex14 + h12
      have h14 : x15 = s0 + u0*u3 := by linear_combination ex15 + h13
      have h15 : x17 = 2*s0 + 2*u0*u3 := by linear_combination ex17 + (x16)*h14 + (s0 + u0*u3)*ex16
      have h16 : x18 = 2*s0 + 2*u0*u3 + u5 := by linear_combination ex18 + h15
      have h19 : y0 = 2*s0 + 2*u0*u3 + u5 - u6 := by linear_combination ey0 + h16
      have h21 : x29 = 0 := by linear_combination (ex29b c1) + ex27
      have h22 : y1 = 0 := by linear_combination ey1 + (y0)*h21 + (0)*h19
      have h23 : y3 = 0 := by linear_combination (max_no ey3 c0.le) + ey2
      have h24 : y1 = y3 := by linear_combination h22 - h23
      exact h24
  · rcases lt_or_ge x27 x26 with c1 | c1
    · have h12 : x13 = u0*u3 + u2 := by linear_combination ex13 + ex12
      have h13 : x14 = s0 + u0*u3 + u2 := by linear_combination ex14 + h12
      have h14 : x15 = s0 + u0*u3 := by linear_combination ex15 + h13
      have h15 : x17 = 2*s0 + 2*u0*u3 := by linear_combination ex17 + (x16)*h14 + (s0 + u0*u3)*ex16
      have h16 : x18 = 2*s0 + 2*u0*u3 + u5 := by linear_combination ex18 + h15
      have h19 : y0 = 2*s0 + 2*u0*u3 + u5 - u6 := by linear_combination ey0 + h16
      have h21 : x29 = 1 := by linear_combination (ex29a c1) + ex28
      have h22 : y1 = 2*s0 + 2*u0*u3 + u5 - u6 := by linear_combination ey1 + (y0)*h21 + (1)*h19
      have h23 : y3 = 2*s0 + 2*u0*u3 + u5 - u6 := by linear_combination (max_yes ey3 c0) + h19
      have h24 : y1 = y3 := by linear_combination h22 - h23
      exact h24
    · have h12 : x13 = u0*u3 + u2 := by linear_combination ex13 + ex12
      have h13 : x14 = s0 + u0*u3 + u2 := by linear_combination ex14 + h12
      have h14 : x15 = s0 + u0*u3 := by linear_combination ex15 + h13
      have h15 : x17 = 2*s0 + 2*u0*u3 := by linear_combination ex17 + (x16)*h14 + (s0 + u0*u3)*ex16
      have h16 : x18 = 2*s0 + 2*u0*u3 + u5 := by linear_combination ex18 + h15
      have h17 : x26 = 2*s0 + 2*u0*u3 + u5 - u6 := by linear_combination ex26 + h16
      have h18 : (0:ℝ) ≤ -2*s0 - 2*u0*u3 - u5 + u6 := by linear_combination c1 - h17 + ex27
      have h19 : y0 = 2*s0 + 2*u0*u3 + u5 - u6 := by linear_combination ey0 + h16
      have h21 : y0 ≤ y2 := by linear_combination h18 + h19 - ey2
      have h22 : x29 = 0 := by linear_combination (ex29b c1) + ex27
      have h23 : y1 = 0 := by linear_combination ey1 + (y0)*h22 + (0)*h19
      have h24 : y3 = 0 := by linear_combination (max_no ey3 h21) + ey2
      have h25 : y1 = y3 := by linear_combination h23 - h24
      exact h25

/-- Over captures positive excess -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 3) * ((n 1) - (u 6))) = (max ((n 1) - (u 6)) (0:ℝ))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 6 11 rfl rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) _ _ (0:ℝ) _ (Graph.row wf s u 0 12 (.bin .mul 5 8) rfl rfl) (Graph.row wf s u 1 13 (.bin .add 7 12) rfl rfl) (Graph.row wf s u 2 14 (.bin .add 0 13) rfl rfl) (Graph.row wf s u 3 15 (.bin .sub 14 7) rfl rfl) (Graph.row wf s u 4 16 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 5 17 (.bin .mul 15 16) rfl rfl) (Graph.row wf s u 6 18 (.bin .add 10 17) rfl rfl) (Graph.row wf s u 14 26 (.bin .sub 18 11) rfl rfl) (Graph.row wf s u 15 27 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 17 29 (.ite .gt 26 27 28 27) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 29 (.ite .gt 26 27 28 27) rfl rfl) (not_lt.2 h)) rfl rfl (by norm_num) rfl

theorem core5 (s0 u1 u3 u4 u5 u6 x16 x19 x20 x21 x22 x23 x24 x25 x27 x28 x30 x31 y0 y1 y2 y3 : ℝ)
    (ex16 : x16 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (s0 * x16))
    (ex20 : x20 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21 : x21 = (u3 * x20))
    (ex22 : x22 = (u1 + u4))
    (ex23 : x23 = (x21 * x22))
    (ex24 : x24 = (x19 + x23))
    (ex25 : x25 = (u5 + x24))
    (ex27 : x27 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = (x25 - u6))
    (ex31a : x27 < x30 → x31 = x28)
    (ex31b : x30 ≤ x27 → x31 = x27)
    (ey0 : y0 = (x25 - u6))
    (ey1 : y1 = (x31 * y0))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (max y0 y2))
    : y1 = y3 := by
  rcases lt_or_ge y0 y2 with c0 | c0
  · rcases lt_or_ge x27 x30 with c1 | c1
    · have h12 : x19 = 2*s0 := by linear_combination ex19 + (s0)*ex16
      have h13 : x21 = 4*u3 := by linear_combination ex21 + (u3)*ex20
      have h14 : x23 = 4*u1*u3 + 4*u3*u4 := by linear_combination ex23 + (x22)*h13 + (4*u3)*ex22
      have h15 : x24 = 2*s0 + 4*u1*u3 + 4*u3*u4 := by linear_combination ex24 + h12 + h14
      have h16 : x25 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 := by linear_combination ex25 + h15
      have h17 : x30 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 - u6 := by linear_combination ex30 + h16
      have h18 : (0:ℝ) < 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 - u6 := by linear_combination c1 - ex27 + h17
      have h19 : y0 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 - u6 := by linear_combination ey0 + h16
      have h20 : (0:ℝ) < -2*s0 - 4*u1*u3 - 4*u3*u4 - u5 + u6 := by linear_combination c0 - h19 + ey2
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h18 + 1/2*h20)).elim
    · have h12 : x19 = 2*s0 := by linear_combination ex19 + (s0)*ex16
      have h13 : x21 = 4*u3 := by linear_combination ex21 + (u3)*ex20
      have h14 : x23 = 4*u1*u3 + 4*u3*u4 := by linear_combination ex23 + (x22)*h13 + (4*u3)*ex22
      have h15 : x24 = 2*s0 + 4*u1*u3 + 4*u3*u4 := by linear_combination ex24 + h12 + h14
      have h16 : x25 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 := by linear_combination ex25 + h15
      have h19 : y0 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 - u6 := by linear_combination ey0 + h16
      have h21 : x31 = 0 := by linear_combination (ex31b c1) + ex27
      have h22 : y1 = 0 := by linear_combination ey1 + (y0)*h21 + (0)*h19
      have h23 : y3 = 0 := by linear_combination (max_no ey3 c0.le) + ey2
      have h24 : y1 = y3 := by linear_combination h22 - h23
      exact h24
  · rcases lt_or_ge x27 x30 with c1 | c1
    · have h12 : x19 = 2*s0 := by linear_combination ex19 + (s0)*ex16
      have h13 : x21 = 4*u3 := by linear_combination ex21 + (u3)*ex20
      have h14 : x23 = 4*u1*u3 + 4*u3*u4 := by linear_combination ex23 + (x22)*h13 + (4*u3)*ex22
      have h15 : x24 = 2*s0 + 4*u1*u3 + 4*u3*u4 := by linear_combination ex24 + h12 + h14
      have h16 : x25 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 := by linear_combination ex25 + h15
      have h19 : y0 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 - u6 := by linear_combination ey0 + h16
      have h21 : x31 = 1 := by linear_combination (ex31a c1) + ex28
      have h22 : y1 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 - u6 := by linear_combination ey1 + (y0)*h21 + (1)*h19
      have h23 : y3 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 - u6 := by linear_combination (max_yes ey3 c0) + h19
      have h24 : y1 = y3 := by linear_combination h22 - h23
      exact h24
    · have h12 : x19 = 2*s0 := by linear_combination ex19 + (s0)*ex16
      have h13 : x21 = 4*u3 := by linear_combination ex21 + (u3)*ex20
      have h14 : x23 = 4*u1*u3 + 4*u3*u4 := by linear_combination ex23 + (x22)*h13 + (4*u3)*ex22
      have h15 : x24 = 2*s0 + 4*u1*u3 + 4*u3*u4 := by linear_combination ex24 + h12 + h14
      have h16 : x25 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 := by linear_combination ex25 + h15
      have h17 : x30 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 - u6 := by linear_combination ex30 + h16
      have h18 : (0:ℝ) ≤ -2*s0 - 4*u1*u3 - 4*u3*u4 - u5 + u6 := by linear_combination c1 - h17 + ex27
      have h19 : y0 = 2*s0 + 4*u1*u3 + 4*u3*u4 + u5 - u6 := by linear_combination ey0 + h16
      have h21 : y0 ≤ y2 := by linear_combination h18 + h19 - ey2
      have h22 : x31 = 0 := by linear_combination (ex31b c1) + ex27
      have h23 : y1 = 0 := by linear_combination ey1 + (y0)*h22 + (0)*h19
      have h24 : y3 = 0 := by linear_combination (max_no ey3 h21) + ey2
      have h25 : y1 = y3 := by linear_combination h23 - h24
      exact h25

/-- Early captures positive excess -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((n 4) * ((n 2) - (u 6))) = (max ((n 2) - (u 6)) (0:ℝ))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 6 11 rfl rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 6) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 16) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 27) (g.valR s u 28) (g.valR s u 30) (g.valR s u 31) _ _ (0:ℝ) _ (Graph.row wf s u 4 16 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 7 19 (.bin .mul 0 16) rfl rfl) (Graph.row wf s u 8 20 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 9 21 (.bin .mul 8 20) rfl rfl) (Graph.row wf s u 10 22 (.bin .add 6 9) rfl rfl) (Graph.row wf s u 11 23 (.bin .mul 21 22) rfl rfl) (Graph.row wf s u 12 24 (.bin .add 19 23) rfl rfl) (Graph.row wf s u 13 25 (.bin .add 10 24) rfl rfl) (Graph.row wf s u 15 27 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 28 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 18 30 (.bin .sub 25 11) rfl rfl) (fun h => ite_yes (Graph.row wf s u 19 31 (.ite .gt 30 27 28 27) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 19 31 (.ite .gt 30 27 28 27) rfl rfl) (not_lt.2 h)) rfl rfl (by norm_num) rfl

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

def gPlan : Near.Plan := (.leaf [.fwd 12 27])
def gStep : StepCert := ⟨100, gPlan, [(0, 884737, 70), (1, 885249, 68), (2, 902401, 67), (3, 0, 0), (4, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0)], [(17, 1032705, 68), (19, 541313, 66)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(884737, 70), (885249, 68), (902401, 67), (0, 0), (0, 0)], [(17, 1032705, 68), (19, 541313, 66)], 1, [(884737, 70), (885249, 68), (902401, 67), (0, 0), (0, 0)], [(17, 1032705, 68), (19, 541313, 66)]⟩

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
def stepSource : Source := ⟨5, 7, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .bin .mul 1 4,
    .bin .add 3 8,
    .bin .add 0 9,
    .bin .sub 10 3,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 11 12,
    .bin .add 6 13,
    .bin .mul 0 12,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 4 16,
    .bin .add 2 5,
    .bin .mul 17 18,
    .bin .add 15 19,
    .bin .add 6 20,
    .bin .sub 14 7,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 22 23 24 23,
    .bin .sub 21 7,
    .ite .gt 26 23 24 23,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4040000000000000 (32) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f30000000000000 (1) 4096,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x3f90000000000000 (1) 64],
  [10, 14, 21, 25, 27], [⟨.ge, 0, 23⟩, ⟨.le, 0, 24⟩, ⟨.ge, 1, 23⟩, ⟨.le, 1, 28⟩, ⟨.ge, 2, 23⟩, ⟨.le, 2, 29⟩, ⟨.ge, 3, 23⟩, ⟨.le, 3, 30⟩, ⟨.ge, 4, 31⟩, ⟨.le, 4, 32⟩, ⟨.ge, 5, 23⟩, ⟨.le, 5, 16⟩, ⟨.ge, 6, 33⟩, ⟨.le, 6, 34⟩, ⟨.ge, 7, 34⟩, ⟨.le, 7, 24⟩]⟩
def stepIds : List Nat := [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
