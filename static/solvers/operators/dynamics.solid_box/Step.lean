import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨8, 0, [
    .bin .mul 0 1,
    .bin .mul 2 8,
    .bin .mul 3 9,
    .bin .mul 2 2,
    .bin .mul 3 3,
    .bin .add 11 12,
    .bin .mul 10 13,
    .lit 0x3fb5555555555555 (1) 12,
    .bin .mul 14 15,
    .bin .mul 1 1,
    .bin .add 12 17,
    .bin .mul 10 18,
    .bin .mul 15 19,
    .bin .add 11 17,
    .bin .mul 10 21,
    .bin .mul 15 22,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x40e0000000000000 (32768) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x4020000000000000 (8) 1],
  [0, 1, 2, 3, 10, 16, 20, 23], [⟨.ge, 0, 24⟩, ⟨.le, 0, 25⟩, ⟨.ge, 1, 26⟩, ⟨.le, 1, 27⟩, ⟨.ge, 2, 26⟩, ⟨.le, 2, 27⟩, ⟨.ge, 3, 26⟩, ⟨.le, 3, 27⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 61, 98, 33, [
  ⟨none, false, [
    .param32 9 0,
    .param32 8 1,
    .param64 1 2,
    .param64 2 4,
    .param64 3 5,
    .special 10 .ctaid,
    .special 11 .ntid,
    .special 12 .tid,
    .mad32 1 10 11 12,
    .setpR .ge 1 1 9], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 4 1,
    .madw 6 1 64 4,
    .ldF 17 6 0,
    .ldF 18 6 8,
    .ldF 19 6 16,
    .ldF 20 6 24,
    .ldF 94 6 32,
    .ldF 95 6 40,
    .ldF 96 6 48,
    .ldF 97 6 56,
    .bin .mul 25 17 18,
    .bin .mul 28 19 25,
    .bin .mul 31 20 28,
    .bin .mul 34 19 19,
    .bin .mul 37 20 20,
    .bin .add 40 34 37,
    .bin .mul 43 31 40,
    .immF 68 4590669220166325589,
    .bin .mul 46 43 68,
    .bin .mul 49 18 18,
    .bin .add 52 37 49,
    .bin .mul 55 31 52,
    .bin .mul 58 68 55,
    .bin .add 61 34 49,
    .bin .mul 64 31 61,
    .bin .mul 67 68 64,
    .immF 71 4607182418800017408,
    .bit .ge 14 17 71,
    .imm32 60 1,
    .and32 15 60 14,
    .immF 73 4674736413210574848,
    .bit .le 18 17 73,
    .and32 19 15 18,
    .immF 83 4589168020290535424,
    .bit .ge 22 18 83,
    .and32 23 19 22,
    .immF 85 4620693217682128896,
    .bit .le 26 18 85,
    .and32 27 23 26,
    .bit .ge 30 19 83,
    .and32 31 27 30,
    .bit .le 34 19 85,
    .and32 35 31 34,
    .bit .ge 38 20 83,
    .and32 39 35 38,
    .bit .le 42 20 85,
    .and32 43 39 42,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 60 1,
    .imm32 58 0], .next⟩,
  ⟨some 3, true, [
    .and32 60 60 43,
    .add32 58 58 1,
    .setpR .lt 3 58 8,
    .movF 94 31,
    .movF 95 46,
    .movF 96 58,
    .movF 97 67], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 16 2,
    .madw 18 1 64 16,
    .cvta 20 3,
    .madw 22 1 4 20,
    .stF 18 0 17,
    .stF 18 8 18,
    .stF 18 16 19,
    .stF 18 24 20,
    .stF 18 32 94,
    .stF 18 40 95,
    .stF 18 48 96,
    .stF 18 56 97,
    .st32 22 0 60], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 16, 17, 18, 19, 20, 21, 22, 23, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(31, (.val 10)), (46, (.val 16)), (58, (.val 20)), (67, (.val 23)), (17, (.val 0)), (18, (.val 1)), (19, (.val 2)), (20, (.val 3))], [(60, (.flg true 0)), (43, (.flg false 255)), (58, (.ctr 0)), (8, .TT), (1, .env)], [(2, .xO, 0), (3, .flag, 0)]⟩,
  ⟨[(17, (.val 0)), (18, (.val 1)), (19, (.val 2)), (20, (.val 3)), (94, (.val 4)), (95, (.val 5)), (96, (.val 6)), (97, (.val 7))], [(1, .env), (60, (.flg true 0))], [(2, .xO, 0), (3, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 s3 x8 x9 x10 y0 y1 y2 : ℝ)
    (ex8 : x8 = (s0 * s1))
    (ex9 : x9 = (s2 * x8))
    (ex10 : x10 = (s3 * x9))
    (ey0 : y0 = (s1 * s2))
    (ey1 : y1 = (s0 * s3))
    (ey2 : y2 = (y0 * y1))
    : x10 = y2 := by
  have h8 : x9 = s0*s1*s2 := by linear_combination ex9 + (s2)*ex8
  have h9 : x10 = s0*s1*s2*s3 := by linear_combination ex10 + (s3)*h8
  have h10 : y2 = s0*s1*s2*s3 := by linear_combination ey2 + (y1)*ey0 + (s1*s2)*ey1
  have h11 : x10 = y2 := by linear_combination h9 - h10
  exact h11

/-- mass from base area and areal density -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 4) = (((s 1) * (s 2)) * ((s 0) * (s 3)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) _ _ _ (Graph.row wf s u 0 8 (.bin .mul 0 1) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 3 9) rfl rfl) rfl rfl rfl

theorem core1 (s0 s1 s2 s3 x8 x9 x10 x24 x26 y0 : ℝ)
    (ex8 : x8 = (s0 * s1))
    (ex9 : x9 = (s2 * x8))
    (ex10 : x10 = (s3 * x9))
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g0 : x24 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x26 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x26 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x26 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x10 := by
  have h0 : (0:ℝ) ≤ -1 + s0 := by linear_combination g0 - ex24
  have h2 : (0:ℝ) ≤ -1/16 + s1 := by linear_combination g2 - ex26
  have h4 : (0:ℝ) ≤ -1/16 + s2 := by linear_combination g4 - ex26
  have h6 : (0:ℝ) ≤ -1/16 + s3 := by linear_combination g6 - ex26
  have h8 : x9 = s0*s1*s2 := by linear_combination ex9 + (s2)*ex8
  have h9 : x10 = s0*s1*s2*s3 := by linear_combination ex10 + (s3)*h8
  have h10 : (0:ℝ) < s0 := by linear_combination h0
  have h11 : (0:ℝ) < s1 := by linear_combination h2
  have h12 : (0:ℝ) < s2 := by linear_combination h4
  have h13 : (0:ℝ) < s3 := by linear_combination h6
  have h14 : (0:ℝ) < s0*s1*s2*s3 := by linear_combination (mul_pos (mul_pos (mul_pos h10 h11) h12) h13)
  have h15 : y0 < x10 := by linear_combination h14 + ey0 - h9
  exact h15

/-- positive mass -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 4)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 24) (g.valR s u 26) (0:ℝ) (Graph.row wf s u 0 8 (.bin .mul 0 1) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 3 9) rfl rfl) (Graph.row wf s u 16 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 18 26 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 0 ⟨.ge, 0, 24⟩ rfl) (h.get 2 ⟨.ge, 1, 26⟩ rfl) (h.get 4 ⟨.ge, 2, 26⟩ rfl) (h.get 6 ⟨.ge, 3, 26⟩ rfl) (by norm_num)

theorem core2 (s0 s1 s2 s3 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex8 : x8 = (s0 * s1))
    (ex9 : x9 = (s2 * x8))
    (ex10 : x10 = (s3 * x9))
    (ex11 : x11 = (s2 * s2))
    (ex12 : x12 = (s3 * s3))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = (x10 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((12:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (s1 * s1))
    (ex18 : x18 = (x12 + x17))
    (ex19 : x19 = (x10 * x18))
    (ex20 : x20 = (x15 * x19))
    (ex21 : x21 = (x11 + x17))
    (ex22 : x22 = (x10 * x21))
    (ex23 : x23 = (x15 * x22))
    (ey0 : y0 = (x20 + x23))
    (ey1 : y1 = (y0 - x16))
    (ey2 : y2 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 * y2))
    (ey4 : y4 = (s1 * s1))
    (ey5 : y5 = (x10 * y4))
    : y3 = y5 := by
  have h8 : x13 = s2^(2:ℕ) + s3^(2:ℕ) := by linear_combination ex13 + ex11 + ex12
  have h9 : x9 = s0*s1*s2 := by linear_combination ex9 + (s2)*ex8
  have h10 : x10 = s0*s1*s2*s3 := by linear_combination ex10 + (s3)*h9
  have h11 : x14 = s0*s1*s2*s3^(3:ℕ) + s0*s1*s2^(3:ℕ)*s3 := by linear_combination ex14 + (x13)*h10 + (s0*s1*s2*s3)*h8
  have h12 : x16 = 1/12*s0*s1*s2*s3^(3:ℕ) + 1/12*s0*s1*s2^(3:ℕ)*s3 := by linear_combination ex16 + (x15)*h11 + (s0*s1*s2*s3^(3:ℕ) + s0*s1*s2^(3:ℕ)*s3)*ex15
  have h13 : x18 = s1^(2:ℕ) + s3^(2:ℕ) := by linear_combination ex18 + ex12 + ex17
  have h14 : x19 = s0*s1*s2*s3^(3:ℕ) + s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex19 + (x18)*h10 + (s0*s1*s2*s3)*h13
  have h15 : x20 = 1/12*s0*s1*s2*s3^(3:ℕ) + 1/12*s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex20 + (x19)*ex15 + (1/12)*h14
  have h16 : x21 = s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ex21 + ex11 + ex17
  have h17 : x22 = s0*s1*s2^(3:ℕ)*s3 + s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex22 + (x21)*h10 + (s0*s1*s2*s3)*h16
  have h18 : x23 = 1/12*s0*s1*s2^(3:ℕ)*s3 + 1/12*s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex23 + (x22)*ex15 + (1/12)*h17
  have h19 : y0 = 1/12*s0*s1*s2*s3^(3:ℕ) + 1/12*s0*s1*s2^(3:ℕ)*s3 + 1/6*s0*s1^(3:ℕ)*s2*s3 := by linear_combination ey0 + h15 + h18
  have h20 : y1 = 1/6*s0*s1^(3:ℕ)*s2*s3 := by linear_combination ey1 + h19 - h12
  have h21 : y3 = s0*s1^(3:ℕ)*s2*s3 := by linear_combination ey3 + (y2)*h20 + (1/6*s0*s1^(3:ℕ)*s2*s3)*ey2
  have h22 : y5 = s0*s1^(3:ℕ)*s2*s3 := by linear_combination ey5 + (y4)*h10 + (s0*s1*s2*s3)*ey4
  have h23 : y3 = y5 := by linear_combination h21 - h22
  exact h23

/-- x axis balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((((n 6) + (n 7)) - (n 5)) * (6:ℝ)) = ((n 4) * ((s 1) * (s 1)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 1 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) _ _ (6:ℝ) _ _ _ (Graph.row wf s u 0 8 (.bin .mul 0 1) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 3 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 2 2) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 3 3) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 10 13) rfl rfl) (Graph.row wf s u 7 15 (.lit 0x3fb5555555555555 (1) 12) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 10 18 (.bin .add 12 17) rfl rfl) (Graph.row wf s u 11 19 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 15 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 11 17) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 10 21) rfl rfl) (Graph.row wf s u 15 23 (.bin .mul 15 22) rfl rfl) rfl rfl (by norm_num) rfl rfl rfl

theorem core3 (s0 s1 s2 s3 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex8 : x8 = (s0 * s1))
    (ex9 : x9 = (s2 * x8))
    (ex10 : x10 = (s3 * x9))
    (ex11 : x11 = (s2 * s2))
    (ex12 : x12 = (s3 * s3))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = (x10 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((12:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (s1 * s1))
    (ex18 : x18 = (x12 + x17))
    (ex19 : x19 = (x10 * x18))
    (ex20 : x20 = (x15 * x19))
    (ex21 : x21 = (x11 + x17))
    (ex22 : x22 = (x10 * x21))
    (ex23 : x23 = (x15 * x22))
    (ey0 : y0 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x16 + x23))
    (ey2 : y2 = (y1 - x20))
    (ey3 : y3 = (y0 * y2))
    (ey4 : y4 = (s2 * s2))
    (ey5 : y5 = (x10 * y4))
    : y3 = y5 := by
  have h8 : x13 = s2^(2:ℕ) + s3^(2:ℕ) := by linear_combination ex13 + ex11 + ex12
  have h9 : x9 = s0*s1*s2 := by linear_combination ex9 + (s2)*ex8
  have h10 : x10 = s0*s1*s2*s3 := by linear_combination ex10 + (s3)*h9
  have h11 : x14 = s0*s1*s2*s3^(3:ℕ) + s0*s1*s2^(3:ℕ)*s3 := by linear_combination ex14 + (x13)*h10 + (s0*s1*s2*s3)*h8
  have h12 : x16 = 1/12*s0*s1*s2*s3^(3:ℕ) + 1/12*s0*s1*s2^(3:ℕ)*s3 := by linear_combination ex16 + (x15)*h11 + (s0*s1*s2*s3^(3:ℕ) + s0*s1*s2^(3:ℕ)*s3)*ex15
  have h13 : x18 = s1^(2:ℕ) + s3^(2:ℕ) := by linear_combination ex18 + ex12 + ex17
  have h14 : x19 = s0*s1*s2*s3^(3:ℕ) + s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex19 + (x18)*h10 + (s0*s1*s2*s3)*h13
  have h15 : x20 = 1/12*s0*s1*s2*s3^(3:ℕ) + 1/12*s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex20 + (x19)*ex15 + (1/12)*h14
  have h16 : x21 = s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ex21 + ex11 + ex17
  have h17 : x22 = s0*s1*s2^(3:ℕ)*s3 + s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex22 + (x21)*h10 + (s0*s1*s2*s3)*h16
  have h18 : x23 = 1/12*s0*s1*s2^(3:ℕ)*s3 + 1/12*s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex23 + (x22)*ex15 + (1/12)*h17
  have h19 : y1 = 1/12*s0*s1*s2*s3^(3:ℕ) + 1/6*s0*s1*s2^(3:ℕ)*s3 + 1/12*s0*s1^(3:ℕ)*s2*s3 := by linear_combination ey1 + h12 + h18
  have h20 : y2 = 1/6*s0*s1*s2^(3:ℕ)*s3 := by linear_combination ey2 + h19 - h15
  have h21 : y3 = s0*s1*s2^(3:ℕ)*s3 := by linear_combination ey3 + (y2)*ey0 + (6)*h20
  have h22 : y5 = s0*s1*s2^(3:ℕ)*s3 := by linear_combination ey5 + (y4)*h10 + (s0*s1*s2*s3)*ey4
  have h23 : y3 = y5 := by linear_combination h21 - h22
  exact h23

/-- y axis balance -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((6:ℝ) * (((n 5) + (n 7)) - (n 6))) = ((n 4) * ((s 2) * (s 2)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 2 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (6:ℝ) _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 0 1) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 3 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 2 2) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 3 3) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 10 13) rfl rfl) (Graph.row wf s u 7 15 (.lit 0x3fb5555555555555 (1) 12) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 10 18 (.bin .add 12 17) rfl rfl) (Graph.row wf s u 11 19 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 15 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 11 17) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 10 21) rfl rfl) (Graph.row wf s u 15 23 (.bin .mul 15 22) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl

theorem core4 (s0 s1 s2 s3 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex8 : x8 = (s0 * s1))
    (ex9 : x9 = (s2 * x8))
    (ex10 : x10 = (s3 * x9))
    (ex11 : x11 = (s2 * s2))
    (ex12 : x12 = (s3 * s3))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = (x10 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((12:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (s1 * s1))
    (ex18 : x18 = (x12 + x17))
    (ex19 : x19 = (x10 * x18))
    (ex20 : x20 = (x15 * x19))
    (ex21 : x21 = (x11 + x17))
    (ex22 : x22 = (x10 * x21))
    (ex23 : x23 = (x15 * x22))
    (ey0 : y0 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x16 + x20))
    (ey2 : y2 = (y1 - x23))
    (ey3 : y3 = (y0 * y2))
    (ey4 : y4 = (s3 * s3))
    (ey5 : y5 = (x10 * y4))
    : y3 = y5 := by
  have h8 : x13 = s2^(2:ℕ) + s3^(2:ℕ) := by linear_combination ex13 + ex11 + ex12
  have h9 : x9 = s0*s1*s2 := by linear_combination ex9 + (s2)*ex8
  have h10 : x10 = s0*s1*s2*s3 := by linear_combination ex10 + (s3)*h9
  have h11 : x14 = s0*s1*s2*s3^(3:ℕ) + s0*s1*s2^(3:ℕ)*s3 := by linear_combination ex14 + (x13)*h10 + (s0*s1*s2*s3)*h8
  have h12 : x16 = 1/12*s0*s1*s2*s3^(3:ℕ) + 1/12*s0*s1*s2^(3:ℕ)*s3 := by linear_combination ex16 + (x15)*h11 + (s0*s1*s2*s3^(3:ℕ) + s0*s1*s2^(3:ℕ)*s3)*ex15
  have h13 : x18 = s1^(2:ℕ) + s3^(2:ℕ) := by linear_combination ex18 + ex12 + ex17
  have h14 : x19 = s0*s1*s2*s3^(3:ℕ) + s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex19 + (x18)*h10 + (s0*s1*s2*s3)*h13
  have h15 : x20 = 1/12*s0*s1*s2*s3^(3:ℕ) + 1/12*s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex20 + (x19)*ex15 + (1/12)*h14
  have h16 : x21 = s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ex21 + ex11 + ex17
  have h17 : x22 = s0*s1*s2^(3:ℕ)*s3 + s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex22 + (x21)*h10 + (s0*s1*s2*s3)*h16
  have h18 : x23 = 1/12*s0*s1*s2^(3:ℕ)*s3 + 1/12*s0*s1^(3:ℕ)*s2*s3 := by linear_combination ex23 + (x22)*ex15 + (1/12)*h17
  have h19 : y1 = 1/6*s0*s1*s2*s3^(3:ℕ) + 1/12*s0*s1*s2^(3:ℕ)*s3 + 1/12*s0*s1^(3:ℕ)*s2*s3 := by linear_combination ey1 + h12 + h15
  have h20 : y2 = 1/6*s0*s1*s2*s3^(3:ℕ) := by linear_combination ey2 + h19 - h18
  have h21 : y3 = s0*s1*s2*s3^(3:ℕ) := by linear_combination ey3 + (y2)*ey0 + (6)*h20
  have h22 : y5 = s0*s1*s2*s3^(3:ℕ) := by linear_combination ey5 + (y4)*h10 + (s0*s1*s2*s3)*ey4
  have h23 : y3 = y5 := by linear_combination h21 - h22
  exact h23

/-- z axis balance -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((6:ℝ) * (((n 5) + (n 6)) - (n 7))) = ((n 4) * ((s 3) * (s 3)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 3 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (6:ℝ) _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 0 1) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 3 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 2 2) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 3 3) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 10 13) rfl rfl) (Graph.row wf s u 7 15 (.lit 0x3fb5555555555555 (1) 12) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 10 18 (.bin .add 12 17) rfl rfl) (Graph.row wf s u 11 19 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 15 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .add 11 17) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 10 21) rfl rfl) (Graph.row wf s u 15 23 (.bin .mul 15 22) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 8 20])
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 786433, 47), (5, 327723, 41), (6, 327723, 41), (7, 327723, 41)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (786433, 47), (327723, 41), (327723, 41), (327723, 41)], [], 1, [(0, 0), (0, 0), (0, 0), (0, 0), (786433, 47), (327723, 41), (327723, 41), (327723, 41)], []⟩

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
def stepSource : Source := ⟨8, 0, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .bin .mul 0 1,
    .bin .mul 2 4,
    .bin .mul 3 5,
    .bin .mul 2 2,
    .bin .mul 3 3,
    .bin .add 7 8,
    .bin .mul 6 9,
    .lit 0x3fb5555555555555 (1) 12,
    .bin .mul 10 11,
    .bin .mul 1 1,
    .bin .add 8 13,
    .bin .mul 6 14,
    .bin .mul 11 15,
    .bin .add 7 13,
    .bin .mul 6 17,
    .bin .mul 11 18,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x40e0000000000000 (32768) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x4020000000000000 (8) 1],
  [0, 1, 2, 3, 6, 12, 16, 19], [⟨.ge, 0, 20⟩, ⟨.le, 0, 21⟩, ⟨.ge, 1, 22⟩, ⟨.le, 1, 23⟩, ⟨.ge, 2, 22⟩, ⟨.le, 2, 23⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
