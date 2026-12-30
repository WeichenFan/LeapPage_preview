import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 5, [
    .bin .mul 0 0,
    .bin .sub 9 4,
    .bin .mul 5 10,
    .una .neg 11,
    .bin .sub 12 11,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 13 14,
    .bin .add 11 15,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 5 17,
    .bin .add 0 6,
    .bin .mul 18 19,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 21 20,
    .bin .sub 0 6,
    .bin .mul 18 23,
    .bin .sub 21 24,
    .una .neg 22,
    .bin .sub 26 25,
    .bin .max 27 14,
    .bin .add 25 28,
    .bin .sub 21 29,
    .una .rcp 30,
    .bin .mul 16 31,
    .lit 0x3ff1000000000000 (17) 16,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fefe00000000000 (255) 256,
    .lit 0x3fc8000000000000 (3) 16,
    .lit 0x3fd0000000000000 (1) 4],
  [0, 32, 29, 16], [⟨.ge, 0, 21⟩, ⟨.le, 0, 33⟩, ⟨.ge, 1, 14⟩, ⟨.le, 1, 34⟩, ⟨.ge, 2, 35⟩, ⟨.le, 2, 36⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 37⟩, ⟨.ge, 4, 38⟩, ⟨.le, 4, 21⟩, ⟨.ge, 5, 39⟩, ⟨.le, 5, 40⟩, ⟨.ge, 6, 39⟩, ⟨.le, 6, 40⟩, ⟨.ge, 7, 14⟩, ⟨.le, 7, 14⟩, ⟨.ge, 8, 17⟩, ⟨.le, 8, 17⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 102, 129, 35, [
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
    .ldF 14 7 0,
    .ldF 125 7 8,
    .ldF 124 7 16,
    .ldF 123 7 24,
    .cvta 13 2,
    .madw 15 1 40 13,
    .ldF 18 15 0,
    .ldF 19 15 8,
    .ldF 20 15 16,
    .ldF 21 15 24,
    .ldF 22 15 32,
    .bin .mul 23 14 14,
    .bin .sub 26 23 18,
    .bin .mul 29 19 26,
    .una .neg 32 29,
    .bin .sub 34 32 29,
    .immF 102 0,
    .bin .max 37 34 102,
    .bin .add 40 29 37,
    .immF 106 4611686018427387904,
    .bin .mul 43 19 106,
    .bin .add 46 14 20,
    .bin .mul 49 43 46,
    .immF 90 4607182418800017408,
    .bin .sub 52 90 49,
    .bin .sub 55 14 20,
    .bin .mul 58 43 55,
    .bin .sub 61 90 58,
    .una .neg 64 52,
    .bin .sub 66 64 61,
    .bin .max 69 66 102,
    .bin .add 72 61 69,
    .bin .sub 75 90 72,
    .una .rcp 78 75,
    .bin .mul 80 40 78,
    .bit .ge 15 14 90,
    .imm32 101 1,
    .and32 16 101 15,
    .immF 86 4607463893776728064,
    .bit .le 19 14 86,
    .and32 20 16 19,
    .immF 88 4607147234427928576,
    .bit .ge 23 18 88,
    .and32 24 20 23,
    .bit .le 27 18 90,
    .and32 28 24 27,
    .immF 96 4595923419731591168,
    .bit .ge 31 19 96,
    .and32 32 28 31,
    .immF 98 4598175219545276416,
    .bit .le 35 19 98,
    .and32 36 32 35,
    .bit .ge 39 20 96,
    .and32 40 36 39,
    .bit .le 43 20 98,
    .and32 44 40 43,
    .bit .ge 47 21 102,
    .and32 48 44 47,
    .bit .le 51 21 102,
    .and32 52 48 51,
    .bit .ge 55 22 106,
    .and32 56 52 55,
    .bit .le 59 22 106,
    .and32 60 56 59,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 101 1,
    .imm32 99 0], .next⟩,
  ⟨some 3, true, [
    .and32 66 101 60,
    .immF 116 0,
    .bit .ge 69 125 116,
    .and32 70 66 69,
    .immF 110 4593671619917905920,
    .bit .le 73 125 110,
    .and32 74 70 73,
    .immF 112 4602678819172646912,
    .bit .ge 77 124 112,
    .and32 78 74 77,
    .immF 114 4604930618986332160,
    .bit .le 81 124 114,
    .and32 82 78 81,
    .bit .ge 85 123 116,
    .and32 86 82 85,
    .immF 118 4589168020290535424,
    .bit .le 89 123 118,
    .and32 101 86 89,
    .add32 99 99 1,
    .setpR .lt 3 99 8,
    .movF 123 40,
    .movF 124 72,
    .movF 125 80], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 22 3,
    .madw 24 1 32 22,
    .cvta 26 4,
    .madw 28 1 4 26,
    .stF 24 0 14,
    .stF 24 8 125,
    .stF 24 16 124,
    .stF 24 24 123,
    .st32 28 0 101], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 15, 16, 0, 18, 19, 20, 0, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 0, 0, 0, 0, 1, 0, 0, 8, 0, 9, 0, 0, 10, 0, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 0],
  [0, 0],
  [0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 6, 0, 0, 7, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(125, (.val 1)), (124, (.val 2)), (123, (.val 3)), (40, (.val 16)), (72, (.val 29)), (80, (.val 32)), (14, (.val 0))], [(101, (.flg true 0)), (60, (.flg false 261891)), (99, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(14, (.val 0)), (125, (.val 1)), (124, (.val 2)), (123, (.val 3))], [(1, .env), (101, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 n0 : ℝ)
    (en0 : n0 = s0)
    : n0 = s0 := by
  have h2 : n0 = s0 := by linear_combination en0
  exact h2

/-- candidate is preserved -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = (s 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) _ rfl

theorem core1 (s0 u0 u1 x9 x10 x11 x12 x13 x14 x15 x16 x21 x39 y0 y1 y2 : ℝ)
    (ex9 : x9 = (s0 * s0))
    (ex10 : x10 = (x9 - u0))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (-x11))
    (ex13 : x13 = (x12 - x11))
    (ex14 : x14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (max x13 x14))
    (ex16 : x16 = (x11 + x15))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 * s0))
    (ey1 : y1 = (y0 - u0))
    (ey2 : y2 = (u1 * y1))
    : x16 = y2 := by
  have h0 : (0:ℝ) ≤ -1 + s0 := by linear_combination g0 - ex21
  have h3 : (0:ℝ) ≤ 1 - u0 := by linear_combination g9 + ex21
  have h4 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h6 : x10 = s0^(2:ℕ) - u0 := by linear_combination ex10 + ex9
  have h7 : x11 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex11 + (u1)*h6
  have h8 : x12 = -s0^(2:ℕ)*u1 + u0*u1 := by linear_combination ex12 - h7
  have h9 : x13 = -2*s0^(2:ℕ)*u1 + 2*u0*u1 := by linear_combination ex13 + h8 - h7
  have h10 : (0:ℝ) < s0 := by linear_combination h0
  have h11 : (0:ℝ) < u1 := by linear_combination h4
  have h13 : (0:ℝ) ≤ 2*s0^(2:ℕ) - 2*u0 := by linear_combination 2*h0 + 2*h3 + 2*(mul_nonneg h10.le h0)
  have h14 : (0:ℝ) ≤ 2*s0^(2:ℕ)*u1 - 2*u0*u1 := by linear_combination (mul_nonneg h11.le h13)
  have h15 : x13 ≤ x14 := by linear_combination h14 + h9 - ex14
  have h16 : x15 = 0 := by linear_combination (max_no ex15 h15) + ex14
  have h17 : x16 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex16 + h7 + h16
  have h18 : y1 = s0^(2:ℕ) - u0 := by linear_combination ey1 + ey0
  have h19 : y2 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ey2 + (u1)*h18
  have h20 : x16 = y2 := by linear_combination h17 - h19
  exact h20

/-- scaled residual of the quadratic -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 3) = ((u 1) * (((s 0) * (s 0)) - (u 0)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 4 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 21) (g.valR s u 39) _ _ _ (Graph.row wf s u 0 9 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 1 10 (.bin .sub 9 4) rfl rfl) (Graph.row wf s u 2 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 3 12 (.una .neg 11) rfl rfl) (Graph.row wf s u 4 13 (.bin .sub 12 11) rfl rfl) (Graph.row wf s u 5 14 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 15 (.bin .max 13 14) rfl rfl) (Graph.row wf s u 7 16 (.bin .add 11 15) rfl rfl) (Graph.row wf s u 12 21 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 9 ⟨.le, 4, 21⟩ rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) rfl rfl rfl

theorem core2 (s0 u1 u2 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x33 x39 x40 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex14 : x14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (u1 * x17))
    (ex19 : x19 = (s0 + u2))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = (s0 - u2))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x21 - x24))
    (ex26 : x26 = (-x22))
    (ex27 : x27 = (x26 - x25))
    (ex28 : x28 = (max x27 x14))
    (ex29 : x29 = (x25 + x28))
    (ex33 : x33 = ((17:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g1 : s0 ≤ x33 + ((0:ℕ):ℝ)/2^0)
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g11 : u1 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u1 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (s0 - u2))
    (ey4 : y4 = (y1 * y3))
    (ey5 : y5 = (y2 - y4))
    : x29 = y5 := by
  have h1 : (0:ℝ) ≤ 17/16 - s0 := by linear_combination g1 + ex33
  have h2 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h3 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g11 + ex40
  have h6 : x18 = 2*u1 := by linear_combination ex18 + (u1)*ex17
  have h7 : x20 = 2*s0*u1 + 2*u1*u2 := by linear_combination ex20 + (x19)*h6 + (2*u1)*ex19
  have h8 : x22 = 1 - 2*s0*u1 - 2*u1*u2 := by linear_combination ex22 + ex21 - h7
  have h9 : x26 = -1 + 2*s0*u1 + 2*u1*u2 := by linear_combination ex26 - h8
  have h10 : x24 = 2*s0*u1 - 2*u1*u2 := by linear_combination ex24 + (x23)*h6 + (2*u1)*ex23
  have h11 : x25 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex25 + ex21 - h10
  have h12 : x27 = -2 + 4*s0*u1 := by linear_combination ex27 + h9 - h11
  have h14 : (0:ℝ) < u1 := by linear_combination h2
  have h15 : (0:ℝ) ≤ 2 - 4*s0*u1 := by linear_combination 17/4*h3 + 4*(mul_nonneg h14.le h1)
  have h16 : x27 ≤ x14 := by linear_combination h15 + h12 - ex14
  have h17 : x28 = 0 := by linear_combination (max_no ex28 h16) + ex14
  have h18 : x29 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex29 + h11 + h17
  have h19 : y1 = 2*u1 := by linear_combination ey1 + (u1)*ey0
  have h20 : y4 = 2*s0*u1 - 2*u1*u2 := by linear_combination ey4 + (y3)*h19 + (2*u1)*ey3
  have h21 : y5 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ey5 + ey2 - h20
  have h22 : x29 = y5 := by linear_combination h18 - h21
  exact h22

/-- contraction uses the lower derivative endpoint -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 2) = ((1:ℝ) - (((u 1) * (2:ℝ)) * ((s 0) - (u 2))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 2 6 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 5) (g.valR s u 6) (g.valR s u 14) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 33) (g.valR s u 39) (g.valR s u 40) (2:ℝ) _ (1:ℝ) _ _ _ (Graph.row wf s u 5 14 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 18 (.bin .mul 5 17) rfl rfl) (Graph.row wf s u 10 19 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 11 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 12 21 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 14 23 (.bin .sub 0 6) rfl rfl) (Graph.row wf s u 15 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .sub 21 24) rfl rfl) (Graph.row wf s u 17 26 (.una .neg 22) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 26 25) rfl rfl) (Graph.row wf s u 19 28 (.bin .max 27 14) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 25 28) rfl rfl) (Graph.row wf s u 24 33 (.lit 0x3ff1000000000000 (17) 16) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (Graph.row wf s u 31 40 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 1 ⟨.le, 0, 33⟩ rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) (h.get 11 ⟨.le, 5, 40⟩ rfl) (by norm_num) rfl (by norm_num) rfl rfl rfl

theorem core3 (s0 u0 u1 u2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x39 x40 y0 y1 y2 : ℝ)
    (ex9 : x9 = (s0 * s0))
    (ex10 : x10 = (x9 - u0))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (-x11))
    (ex13 : x13 = (x12 - x11))
    (ex14 : x14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (max x13 x14))
    (ex16 : x16 = (x11 + x15))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (u1 * x17))
    (ex19 : x19 = (s0 + u2))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = (s0 - u2))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x21 - x24))
    (ex26 : x26 = (-x22))
    (ex27 : x27 = (x26 - x25))
    (ex28 : x28 = (max x27 x14))
    (ex29 : x29 = (x25 + x28))
    (ex30 : x30 = (x21 - x29))
    (ex31 : x31 = x30⁻¹)
    (ex32 : x32 = (x16 * x31))
    (ex33 : x33 = ((17:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x33 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g11 : u1 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (g12 : x39 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g13 : u2 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - x29))
    (ey2 : y2 = (x32 * y1))
    : y2 = x16 := by
  have h0 : (0:ℝ) ≤ -1 + s0 := by linear_combination g0 - ex21
  have h1 : (0:ℝ) ≤ 17/16 - s0 := by linear_combination g1 + ex33
  have h3 : (0:ℝ) ≤ 1 - u0 := by linear_combination g9 + ex21
  have h4 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h5 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g11 + ex40
  have h6 : (0:ℝ) ≤ -3/16 + u2 := by linear_combination g12 - ex39
  have h7 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g13 + ex40
  have h8 : x10 = s0^(2:ℕ) - u0 := by linear_combination ex10 + ex9
  have h9 : x11 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex11 + (u1)*h8
  have h10 : x12 = -s0^(2:ℕ)*u1 + u0*u1 := by linear_combination ex12 - h9
  have h11 : x13 = -2*s0^(2:ℕ)*u1 + 2*u0*u1 := by linear_combination ex13 + h10 - h9
  have h12 : (0:ℝ) < s0 := by linear_combination h0
  have h13 : (0:ℝ) < u1 := by linear_combination h4
  have h15 : (0:ℝ) ≤ 2*s0^(2:ℕ) - 2*u0 := by linear_combination 2*h0 + 2*h3 + 2*(mul_nonneg h12.le h0)
  have h16 : (0:ℝ) ≤ 2*s0^(2:ℕ)*u1 - 2*u0*u1 := by linear_combination (mul_nonneg h13.le h15)
  have h17 : x13 ≤ x14 := by linear_combination h16 + h11 - ex14
  have h18 : x18 = 2*u1 := by linear_combination ex18 + (u1)*ex17
  have h19 : x20 = 2*s0*u1 + 2*u1*u2 := by linear_combination ex20 + (x19)*h18 + (2*u1)*ex19
  have h20 : x22 = 1 - 2*s0*u1 - 2*u1*u2 := by linear_combination ex22 + ex21 - h19
  have h21 : x26 = -1 + 2*s0*u1 + 2*u1*u2 := by linear_combination ex26 - h20
  have h22 : x24 = 2*s0*u1 - 2*u1*u2 := by linear_combination ex24 + (x23)*h18 + (2*u1)*ex23
  have h23 : x25 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex25 + ex21 - h22
  have h24 : x27 = -2 + 4*s0*u1 := by linear_combination ex27 + h21 - h23
  have h25 : (0:ℝ) ≤ 2 - 4*s0*u1 := by linear_combination 17/4*h5 + 4*(mul_nonneg h13.le h1)
  have h26 : x27 ≤ x14 := by linear_combination h25 + h24 - ex14
  have h27 : x28 = 0 := by linear_combination (max_no ex28 h26) + ex14
  have h28 : x29 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex29 + h23 + h27
  have h29 : x30 = 2*s0*u1 - 2*u1*u2 := by linear_combination ex30 + ex21 - h28
  have h30 : x15 = 0 := by linear_combination (max_no ex15 h17) + ex14
  have h31 : x16 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex16 + h9 + h30
  have h32 : x32 = s0^(2:ℕ)*u1*x31 - u0*u1*x31 := by linear_combination ex32 + (x31)*h31
  have h33 : y1 = 2*s0*u1 - 2*u1*u2 := by linear_combination ey1 + ey0 - h28
  have h34 : y2 = -2*s0*u0*u1^(2:ℕ)*x31 - 2*s0^(2:ℕ)*u1^(2:ℕ)*u2*x31 + 2*s0^(3:ℕ)*u1^(2:ℕ)*x31 + 2*u0*u1^(2:ℕ)*u2*x31 := by linear_combination ey2 + (y1)*h32 + (s0^(2:ℕ)*u1*x31 - u0*u1*x31)*h33
  have h36 : (0:ℝ) < u2 := by linear_combination h6
  have h37 : (0:ℝ) < 2*s0 - 2*u2 := by linear_combination 3/2*h12 + 2*(mul_nonneg h12.le h7) + 2*(mul_nonneg h36.le h0)
  have h38 : (0:ℝ) < 2*s0*u1 - 2*u1*u2 := by linear_combination (mul_pos h13 h37)
  have h39 : (0:ℝ) < x30 := by linear_combination h38 - h29
  have h40 : (2*s0*u1 - 2*u1*u2)*x31 = 1 := by linear_combination (rcp_rel ex31 h39.ne') + (-x31)*h29
  have h41 : s0^(2:ℕ)*u1 + 2*s0^(2:ℕ)*u1^(2:ℕ)*u2*x31 - 2*s0^(3:ℕ)*u1^(2:ℕ)*x31 = 0 := zero_of_mul (pow_pos h38 1).ne' (by linear_combination ((2*s0^(2:ℕ)*u1^(2:ℕ)*u2 - 2*s0^(3:ℕ)*u1^(2:ℕ))*(2*s0*u1 - 2*u1*u2)^(0:ℕ)*(((2*s0*u1 - 2*u1*u2)*x31)^(0:ℕ)))*h40)
  have h42 : s0*u1^(2:ℕ)*x31 - 1/2*u1 - u1^(2:ℕ)*u2*x31 = 0 := zero_of_mul (pow_pos h38 1).ne' (by linear_combination ((s0*u1^(2:ℕ) - u1^(2:ℕ)*u2)*(2*s0*u1 - 2*u1*u2)^(0:ℕ)*(((2*s0*u1 - 2*u1*u2)*x31)^(0:ℕ)))*h40)
  have h43 : -2*s0*u0*u1^(2:ℕ)*x31 - s0^(2:ℕ)*u1 - 2*s0^(2:ℕ)*u1^(2:ℕ)*u2*x31 + 2*s0^(3:ℕ)*u1^(2:ℕ)*x31 + u0*u1 + 2*u0*u1^(2:ℕ)*u2*x31 = 0 := by linear_combination (-1)*h41 + (-2*u0)*h42
  have h44 : y2 = x16 := by linear_combination h34 - h31 + h43
  exact h44

/-- bound equation -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 1) * ((1:ℝ) - (n 2))) = (n 3)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 39) (g.valR s u 40) (1:ℝ) _ _ (Graph.row wf s u 0 9 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 1 10 (.bin .sub 9 4) rfl rfl) (Graph.row wf s u 2 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 3 12 (.una .neg 11) rfl rfl) (Graph.row wf s u 4 13 (.bin .sub 12 11) rfl rfl) (Graph.row wf s u 5 14 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 15 (.bin .max 13 14) rfl rfl) (Graph.row wf s u 7 16 (.bin .add 11 15) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 18 (.bin .mul 5 17) rfl rfl) (Graph.row wf s u 10 19 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 11 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 12 21 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 14 23 (.bin .sub 0 6) rfl rfl) (Graph.row wf s u 15 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .sub 21 24) rfl rfl) (Graph.row wf s u 17 26 (.una .neg 22) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 26 25) rfl rfl) (Graph.row wf s u 19 28 (.bin .max 27 14) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 25 28) rfl rfl) (Graph.row wf s u 21 30 (.bin .sub 21 29) rfl rfl) (Graph.row wf s u 22 31 (.una .rcp 30) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 16 31) rfl rfl) (Graph.row wf s u 24 33 (.lit 0x3ff1000000000000 (17) 16) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (Graph.row wf s u 31 40 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 1 ⟨.le, 0, 33⟩ rfl) (h.get 9 ⟨.le, 4, 21⟩ rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) (h.get 11 ⟨.le, 5, 40⟩ rfl) (h.get 12 ⟨.ge, 6, 39⟩ rfl) (h.get 13 ⟨.le, 6, 40⟩ rfl) (by norm_num) rfl rfl

theorem core4 (u1 x39 y0 : ℝ)
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < u1 := by
  have h0 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h2 : (0:ℝ) < u1 := by linear_combination h0
  have h3 : y0 < u1 := by linear_combination h2 + ey0
  exact h3

/-- positive preconditioner -/
def Fact4 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (u 1)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 1 5 rfl rfl)]
  exact core4 (g.valR s u 5) (g.valR s u 39) (0:ℝ) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) (by norm_num)

theorem core5 (s0 u1 u2 x33 x39 x40 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex33 : x33 = ((17:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g1 : s0 ≤ x33 + ((0:ℕ):ℝ)/2^0)
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g11 : u1 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (g12 : x39 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g13 : u2 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (u1 * y1))
    (ey3 : y3 = (s0 + u2))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (y5 - y4))
    : y0 < y6 := by
  have h1 : (0:ℝ) ≤ 17/16 - s0 := by linear_combination g1 + ex33
  have h2 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h3 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g11 + ex40
  have h4 : (0:ℝ) ≤ -3/16 + u2 := by linear_combination g12 - ex39
  have h5 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g13 + ex40
  have h6 : y2 = 2*u1 := by linear_combination ey2 + (u1)*ey1
  have h7 : y4 = 2*s0*u1 + 2*u1*u2 := by linear_combination ey4 + (y3)*h6 + (2*u1)*ey3
  have h8 : y6 = 1 - 2*s0*u1 - 2*u1*u2 := by linear_combination ey6 + ey5 - h7
  have h10 : (0:ℝ) < u1 := by linear_combination h2
  have h11 : (0:ℝ) < u2 := by linear_combination h4
  have h12 : (0:ℝ) < 1 - 2*s0*u1 - 2*u1*u2 := by linear_combination 17/8*h3 + 1/2*h5 + 2*(mul_nonneg h10.le h1) + 2*(mul_nonneg h11.le h3)
  have h13 : y0 < y6 := by linear_combination h12 + ey0 - h8
  exact h13

/-- positive derivative interval entry -/
def Fact5 (s u n : Nat → ℝ) : Prop := (0:ℝ) < ((1:ℝ) - (((u 1) * (2:ℝ)) * ((s 0) + (u 2))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 2 6 rfl rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 5) (g.valR s u 6) (g.valR s u 33) (g.valR s u 39) (g.valR s u 40) (0:ℝ) (2:ℝ) _ _ _ (1:ℝ) _ (Graph.row wf s u 24 33 (.lit 0x3ff1000000000000 (17) 16) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (Graph.row wf s u 31 40 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 1 ⟨.le, 0, 33⟩ rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) (h.get 11 ⟨.le, 5, 40⟩ rfl) (h.get 12 ⟨.ge, 6, 39⟩ rfl) (h.get 13 ⟨.le, 6, 40⟩ rfl) (by norm_num) (by norm_num) rfl rfl rfl (by norm_num) rfl

theorem core6 (s0 u1 u2 x21 x33 x39 x40 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : ℝ)
    (ex21 : x21 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = ((17:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x33 + ((0:ℕ):ℝ)/2^0)
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g11 : u1 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (g12 : x39 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g13 : u2 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (u1 * y1))
    (ey3 : y3 = (s0 + u2))
    (ey4 : y4 = (y2 * y3))
    (ey5 : y5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (y5 - y4))
    (ey7 : y7 = (s0 - u2))
    (ey8 : y8 = (y2 * y7))
    (ey9 : y9 = (y5 - y8))
    (ey10 : y10 = (-y6))
    (ey11 : y11 = (y10 - y9))
    (ey12 : y12 = (max y11 y0))
    (ey13 : y13 = (y9 + y12))
    (ey14 : y14 = (y5 - y13))
    : y0 < y14 := by
  have h0 : (0:ℝ) ≤ -1 + s0 := by linear_combination g0 - ex21
  have h1 : (0:ℝ) ≤ 17/16 - s0 := by linear_combination g1 + ex33
  have h2 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h3 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g11 + ex40
  have h4 : (0:ℝ) ≤ -3/16 + u2 := by linear_combination g12 - ex39
  have h5 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g13 + ex40
  have h6 : y2 = 2*u1 := by linear_combination ey2 + (u1)*ey1
  have h7 : y4 = 2*s0*u1 + 2*u1*u2 := by linear_combination ey4 + (y3)*h6 + (2*u1)*ey3
  have h8 : y6 = 1 - 2*s0*u1 - 2*u1*u2 := by linear_combination ey6 + ey5 - h7
  have h9 : y10 = -1 + 2*s0*u1 + 2*u1*u2 := by linear_combination ey10 - h8
  have h10 : y8 = 2*s0*u1 - 2*u1*u2 := by linear_combination ey8 + (y7)*h6 + (2*u1)*ey7
  have h11 : y9 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ey9 + ey5 - h10
  have h12 : y11 = -2 + 4*s0*u1 := by linear_combination ey11 + h9 - h11
  have h13 : (0:ℝ) < s0 := by linear_combination h0
  have h14 : (0:ℝ) < u1 := by linear_combination h2
  have h15 : (0:ℝ) ≤ 2 - 4*s0*u1 := by linear_combination 17/4*h3 + 4*(mul_nonneg h14.le h1)
  have h16 : y11 ≤ y0 := by linear_combination h15 + h12 - ey0
  have h17 : y12 = 0 := by linear_combination (max_no ey12 h16) + ey0
  have h18 : y13 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ey13 + h11 + h17
  have h19 : y14 = 2*s0*u1 - 2*u1*u2 := by linear_combination ey14 + ey5 - h18
  have h20 : (0:ℝ) < u2 := by linear_combination h4
  have h21 : (0:ℝ) < 2*s0 - 2*u2 := by linear_combination 3/2*h13 + 2*(mul_nonneg h13.le h5) + 2*(mul_nonneg h20.le h0)
  have h22 : (0:ℝ) < 2*s0*u1 - 2*u1*u2 := by linear_combination (mul_pos h14 h21)
  have h23 : y0 < y14 := by linear_combination h22 + ey0 - h19
  exact h23

/-- positive denominator -/
def Fact6 (s u n : Nat → ℝ) : Prop := (0:ℝ) < ((1:ℝ) - (((1:ℝ) - (((u 1) * (2:ℝ)) * ((s 0) - (u 2)))) + (max ((-((1:ℝ) - (((u 1) * (2:ℝ)) * ((s 0) + (u 2))))) - ((1:ℝ) - (((u 1) * (2:ℝ)) * ((s 0) - (u 2))))) (0:ℝ))))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 2 6 rfl rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 5) (g.valR s u 6) (g.valR s u 21) (g.valR s u 33) (g.valR s u 39) (g.valR s u 40) (0:ℝ) (2:ℝ) _ _ _ (1:ℝ) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 12 21 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 33 (.lit 0x3ff1000000000000 (17) 16) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (Graph.row wf s u 31 40 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 1 ⟨.le, 0, 33⟩ rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) (h.get 11 ⟨.le, 5, 40⟩ rfl) (h.get 12 ⟨.ge, 6, 39⟩ rfl) (h.get 13 ⟨.le, 6, 40⟩ rfl) (by norm_num) (by norm_num) rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core7 (s0 u1 u2 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x33 x39 x40 y0 : ℝ)
    (ex14 : x14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (u1 * x17))
    (ex19 : x19 = (s0 + u2))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = (s0 - u2))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x21 - x24))
    (ex26 : x26 = (-x22))
    (ex27 : x27 = (x26 - x25))
    (ex28 : x28 = (max x27 x14))
    (ex29 : x29 = (x25 + x28))
    (ex33 : x33 = ((17:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x33 + ((0:ℕ):ℝ)/2^0)
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g11 : u1 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (g12 : x39 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g13 : u2 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x29 < y0 := by
  have h0 : (0:ℝ) ≤ -1 + s0 := by linear_combination g0 - ex21
  have h1 : (0:ℝ) ≤ 17/16 - s0 := by linear_combination g1 + ex33
  have h2 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h3 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g11 + ex40
  have h4 : (0:ℝ) ≤ -3/16 + u2 := by linear_combination g12 - ex39
  have h5 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g13 + ex40
  have h6 : x18 = 2*u1 := by linear_combination ex18 + (u1)*ex17
  have h7 : x20 = 2*s0*u1 + 2*u1*u2 := by linear_combination ex20 + (x19)*h6 + (2*u1)*ex19
  have h8 : x22 = 1 - 2*s0*u1 - 2*u1*u2 := by linear_combination ex22 + ex21 - h7
  have h9 : x26 = -1 + 2*s0*u1 + 2*u1*u2 := by linear_combination ex26 - h8
  have h10 : x24 = 2*s0*u1 - 2*u1*u2 := by linear_combination ex24 + (x23)*h6 + (2*u1)*ex23
  have h11 : x25 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex25 + ex21 - h10
  have h12 : x27 = -2 + 4*s0*u1 := by linear_combination ex27 + h9 - h11
  have h13 : (0:ℝ) < s0 := by linear_combination h0
  have h14 : (0:ℝ) < u1 := by linear_combination h2
  have h15 : (0:ℝ) ≤ 2 - 4*s0*u1 := by linear_combination 17/4*h3 + 4*(mul_nonneg h14.le h1)
  have h16 : x27 ≤ x14 := by linear_combination h15 + h12 - ex14
  have h17 : x28 = 0 := by linear_combination (max_no ex28 h16) + ex14
  have h18 : x29 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex29 + h11 + h17
  have h19 : (0:ℝ) < u2 := by linear_combination h4
  have h20 : (0:ℝ) < 2*s0 - 2*u2 := by linear_combination 3/2*h13 + 2*(mul_nonneg h13.le h5) + 2*(mul_nonneg h19.le h0)
  have h21 : (0:ℝ) < 2*s0*u1 - 2*u1*u2 := by linear_combination (mul_pos h14 h20)
  have h22 : x29 < y0 := by linear_combination h21 + h18 - ey0
  exact h22

/-- strict contraction -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 2) < (1:ℝ)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 0) (g.valR s u 5) (g.valR s u 6) (g.valR s u 14) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 33) (g.valR s u 39) (g.valR s u 40) (1:ℝ) (Graph.row wf s u 5 14 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 18 (.bin .mul 5 17) rfl rfl) (Graph.row wf s u 10 19 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 11 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 12 21 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 14 23 (.bin .sub 0 6) rfl rfl) (Graph.row wf s u 15 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .sub 21 24) rfl rfl) (Graph.row wf s u 17 26 (.una .neg 22) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 26 25) rfl rfl) (Graph.row wf s u 19 28 (.bin .max 27 14) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 25 28) rfl rfl) (Graph.row wf s u 24 33 (.lit 0x3ff1000000000000 (17) 16) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (Graph.row wf s u 31 40 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 1 ⟨.le, 0, 33⟩ rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) (h.get 11 ⟨.le, 5, 40⟩ rfl) (h.get 12 ⟨.ge, 6, 39⟩ rfl) (h.get 13 ⟨.le, 6, 40⟩ rfl) (by norm_num)

theorem core8 (s0 u1 u2 x14 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x33 x39 x40 y0 : ℝ)
    (ex14 : x14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (u1 * x17))
    (ex19 : x19 = (s0 + u2))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = (s0 - u2))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x21 - x24))
    (ex26 : x26 = (-x22))
    (ex27 : x27 = (x26 - x25))
    (ex28 : x28 = (max x27 x14))
    (ex29 : x29 = (x25 + x28))
    (ex33 : x33 = ((17:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g1 : s0 ≤ x33 + ((0:ℕ):ℝ)/2^0)
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g11 : u1 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (g12 : x39 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x29 := by
  have h1 : (0:ℝ) ≤ 17/16 - s0 := by linear_combination g1 + ex33
  have h2 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h3 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g11 + ex40
  have h4 : (0:ℝ) ≤ -3/16 + u2 := by linear_combination g12 - ex39
  have h6 : x18 = 2*u1 := by linear_combination ex18 + (u1)*ex17
  have h7 : x20 = 2*s0*u1 + 2*u1*u2 := by linear_combination ex20 + (x19)*h6 + (2*u1)*ex19
  have h8 : x22 = 1 - 2*s0*u1 - 2*u1*u2 := by linear_combination ex22 + ex21 - h7
  have h9 : x26 = -1 + 2*s0*u1 + 2*u1*u2 := by linear_combination ex26 - h8
  have h10 : x24 = 2*s0*u1 - 2*u1*u2 := by linear_combination ex24 + (x23)*h6 + (2*u1)*ex23
  have h11 : x25 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex25 + ex21 - h10
  have h12 : x27 = -2 + 4*s0*u1 := by linear_combination ex27 + h9 - h11
  have h14 : (0:ℝ) < u1 := by linear_combination h2
  have h15 : (0:ℝ) ≤ 2 - 4*s0*u1 := by linear_combination 17/4*h3 + 4*(mul_nonneg h14.le h1)
  have h16 : x27 ≤ x14 := by linear_combination h15 + h12 - ex14
  have h17 : x28 = 0 := by linear_combination (max_no ex28 h16) + ex14
  have h18 : x29 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex29 + h11 + h17
  have h20 : (0:ℝ) ≤ 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination 7/4*h3 + 2*(mul_nonneg h14.le h1) + 2*(mul_nonneg h14.le h4)
  have h21 : y0 ≤ x29 := by linear_combination h20 + ey0 - h18
  exact h21

/-- nonnegative contraction -/
def Fact8 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 2)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  exact core8 (g.valR s u 0) (g.valR s u 5) (g.valR s u 6) (g.valR s u 14) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 33) (g.valR s u 39) (g.valR s u 40) (0:ℝ) (Graph.row wf s u 5 14 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 18 (.bin .mul 5 17) rfl rfl) (Graph.row wf s u 10 19 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 11 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 12 21 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 14 23 (.bin .sub 0 6) rfl rfl) (Graph.row wf s u 15 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .sub 21 24) rfl rfl) (Graph.row wf s u 17 26 (.una .neg 22) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 26 25) rfl rfl) (Graph.row wf s u 19 28 (.bin .max 27 14) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 25 28) rfl rfl) (Graph.row wf s u 24 33 (.lit 0x3ff1000000000000 (17) 16) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (Graph.row wf s u 31 40 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 1 ⟨.le, 0, 33⟩ rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) (h.get 11 ⟨.le, 5, 40⟩ rfl) (h.get 12 ⟨.ge, 6, 39⟩ rfl) (by norm_num)

theorem core9 (s0 u0 u1 x9 x10 x11 x12 x13 x14 x15 x16 x21 x39 y0 : ℝ)
    (ex9 : x9 = (s0 * s0))
    (ex10 : x10 = (x9 - u0))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (-x11))
    (ex13 : x13 = (x12 - x11))
    (ex14 : x14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (max x13 x14))
    (ex16 : x16 = (x11 + x15))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x16 := by
  have h0 : (0:ℝ) ≤ -1 + s0 := by linear_combination g0 - ex21
  have h3 : (0:ℝ) ≤ 1 - u0 := by linear_combination g9 + ex21
  have h4 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h6 : x10 = s0^(2:ℕ) - u0 := by linear_combination ex10 + ex9
  have h7 : x11 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex11 + (u1)*h6
  have h8 : x12 = -s0^(2:ℕ)*u1 + u0*u1 := by linear_combination ex12 - h7
  have h9 : x13 = -2*s0^(2:ℕ)*u1 + 2*u0*u1 := by linear_combination ex13 + h8 - h7
  have h10 : (0:ℝ) < s0 := by linear_combination h0
  have h11 : (0:ℝ) < u1 := by linear_combination h4
  have h13 : (0:ℝ) ≤ 2*s0^(2:ℕ) - 2*u0 := by linear_combination 2*h0 + 2*h3 + 2*(mul_nonneg h10.le h0)
  have h14 : (0:ℝ) ≤ 2*s0^(2:ℕ)*u1 - 2*u0*u1 := by linear_combination (mul_nonneg h11.le h13)
  have h15 : x13 ≤ x14 := by linear_combination h14 + h9 - ex14
  have h16 : x15 = 0 := by linear_combination (max_no ex15 h15) + ex14
  have h17 : x16 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex16 + h7 + h16
  have h18 : (0:ℝ) ≤ s0^(2:ℕ) - u0 := by linear_combination h0 + h3 + (mul_nonneg h10.le h0)
  have h19 : (0:ℝ) ≤ s0^(2:ℕ)*u1 - u0*u1 := by linear_combination (mul_nonneg h11.le h18)
  have h20 : y0 ≤ x16 := by linear_combination h19 + ey0 - h17
  exact h20

/-- nonnegative scaled residual -/
def Fact9 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 3)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  exact core9 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 21) (g.valR s u 39) (0:ℝ) (Graph.row wf s u 0 9 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 1 10 (.bin .sub 9 4) rfl rfl) (Graph.row wf s u 2 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 3 12 (.una .neg 11) rfl rfl) (Graph.row wf s u 4 13 (.bin .sub 12 11) rfl rfl) (Graph.row wf s u 5 14 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 15 (.bin .max 13 14) rfl rfl) (Graph.row wf s u 7 16 (.bin .add 11 15) rfl rfl) (Graph.row wf s u 12 21 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 9 ⟨.le, 4, 21⟩ rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) (by norm_num)

theorem core10 (s0 u0 u1 u2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x38 x39 x40 : ℝ)
    (ex9 : x9 = (s0 * s0))
    (ex10 : x10 = (x9 - u0))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (-x11))
    (ex13 : x13 = (x12 - x11))
    (ex14 : x14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (max x13 x14))
    (ex16 : x16 = (x11 + x15))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (u1 * x17))
    (ex19 : x19 = (s0 + u2))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = (s0 - u2))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x21 - x24))
    (ex26 : x26 = (-x22))
    (ex27 : x27 = (x26 - x25))
    (ex28 : x28 = (max x27 x14))
    (ex29 : x29 = (x25 + x28))
    (ex30 : x30 = (x21 - x29))
    (ex31 : x31 = x30⁻¹)
    (ex32 : x32 = (x16 * x31))
    (ex33 : x33 = ((17:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex38 : x38 = ((255:ℤ):ℝ)/((256:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x33 + ((0:ℕ):ℝ)/2^0)
    (g8 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g11 : u1 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (g12 : x39 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g13 : u2 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    : x32 ≤ u2 := by
  have h0 : (0:ℝ) ≤ -1 + s0 := by linear_combination g0 - ex21
  have h1 : (0:ℝ) ≤ 17/16 - s0 := by linear_combination g1 + ex33
  have h2 : (0:ℝ) ≤ -255/256 + u0 := by linear_combination g8 - ex38
  have h3 : (0:ℝ) ≤ 1 - u0 := by linear_combination g9 + ex21
  have h4 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h5 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g11 + ex40
  have h6 : (0:ℝ) ≤ -3/16 + u2 := by linear_combination g12 - ex39
  have h7 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g13 + ex40
  have h8 : x10 = s0^(2:ℕ) - u0 := by linear_combination ex10 + ex9
  have h9 : x11 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex11 + (u1)*h8
  have h10 : x12 = -s0^(2:ℕ)*u1 + u0*u1 := by linear_combination ex12 - h9
  have h11 : x13 = -2*s0^(2:ℕ)*u1 + 2*u0*u1 := by linear_combination ex13 + h10 - h9
  have h12 : (0:ℝ) < s0 := by linear_combination h0
  have h13 : (0:ℝ) < u1 := by linear_combination h4
  have h14 : (0:ℝ) < u0 := by linear_combination h2
  have h15 : (0:ℝ) ≤ 2*s0^(2:ℕ) - 2*u0 := by linear_combination 2*h0 + 2*h3 + 2*(mul_nonneg h12.le h0)
  have h16 : (0:ℝ) ≤ 2*s0^(2:ℕ)*u1 - 2*u0*u1 := by linear_combination (mul_nonneg h13.le h15)
  have h17 : x13 ≤ x14 := by linear_combination h16 + h11 - ex14
  have h18 : x18 = 2*u1 := by linear_combination ex18 + (u1)*ex17
  have h19 : x20 = 2*s0*u1 + 2*u1*u2 := by linear_combination ex20 + (x19)*h18 + (2*u1)*ex19
  have h20 : x22 = 1 - 2*s0*u1 - 2*u1*u2 := by linear_combination ex22 + ex21 - h19
  have h21 : x26 = -1 + 2*s0*u1 + 2*u1*u2 := by linear_combination ex26 - h20
  have h22 : x24 = 2*s0*u1 - 2*u1*u2 := by linear_combination ex24 + (x23)*h18 + (2*u1)*ex23
  have h23 : x25 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex25 + ex21 - h22
  have h24 : x27 = -2 + 4*s0*u1 := by linear_combination ex27 + h21 - h23
  have h25 : (0:ℝ) ≤ 2 - 4*s0*u1 := by linear_combination 17/4*h5 + 4*(mul_nonneg h13.le h1)
  have h26 : x27 ≤ x14 := by linear_combination h25 + h24 - ex14
  have h27 : x15 = 0 := by linear_combination (max_no ex15 h17) + ex14
  have h28 : x16 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex16 + h9 + h27
  have h29 : x28 = 0 := by linear_combination (max_no ex28 h26) + ex14
  have h30 : x29 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex29 + h23 + h29
  have h31 : x30 = 2*s0*u1 - 2*u1*u2 := by linear_combination ex30 + ex21 - h30
  have h32 : x32 = s0^(2:ℕ)*u1*x31 - u0*u1*x31 := by linear_combination ex32 + (x31)*h28
  have h33 : (0:ℝ) < u2 := by linear_combination h6
  have h35 : (0:ℝ) < 2*s0 - 2*u2 := by linear_combination 3/2*h12 + 2*(mul_nonneg h12.le h7) + 2*(mul_nonneg h33.le h0)
  have h36 : (0:ℝ) < 2*s0*u1 - 2*u1*u2 := by linear_combination (mul_pos h13 h35)
  have h37 : (0:ℝ) < x30 := by linear_combination h36 - h31
  have h39 : (2*s0*u1 - 2*u1*u2)*x31 = 1 := by linear_combination (rcp_rel ex31 h37.ne') + (-x31)*h31
  have h40 : (0:ℝ) ≤ 2*s0*u2 - s0^(2:ℕ) + u0 - 2*u2^(2:ℕ) := by linear_combination 25/32*h1 + 5/6*h2 + 1/6*h14 + 3/2*(mul_nonneg h12.le h6) + 2*(mul_nonneg (mul_pos h12 h33).le h7) + 2*(mul_nonneg (pow_pos h33 2).le h0) + (mul_nonneg h12.le h1)
  have h41 : (0:ℝ) ≤ 2*s0*u1*u2 - s0^(2:ℕ)*u1 + u0*u1 - 2*u1*u2^(2:ℕ) := by linear_combination (mul_nonneg h13.le h40)
  have h42 : (0:ℝ) ≤ -s0^(2:ℕ)*u1*x31 + u0*u1*x31 + u2 := nonneg_of_mul (pow_pos h36 1) (by linear_combination h41 + (-((-s0^(2:ℕ)*u1 + u0*u1)*(2*s0*u1 - 2*u1*u2)^(0:ℕ)*(((2*s0*u1 - 2*u1*u2)*x31)^(0:ℕ))))*h39)
  have h43 : x32 ≤ u2 := by linear_combination h42 + h32
  exact h43

/-- bound meets tolerance -/
def Fact10 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (u 2)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.input wf s u 2 6 rfl rfl)]
  exact core10 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (Graph.row wf s u 0 9 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 1 10 (.bin .sub 9 4) rfl rfl) (Graph.row wf s u 2 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 3 12 (.una .neg 11) rfl rfl) (Graph.row wf s u 4 13 (.bin .sub 12 11) rfl rfl) (Graph.row wf s u 5 14 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 15 (.bin .max 13 14) rfl rfl) (Graph.row wf s u 7 16 (.bin .add 11 15) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 18 (.bin .mul 5 17) rfl rfl) (Graph.row wf s u 10 19 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 11 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 12 21 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 14 23 (.bin .sub 0 6) rfl rfl) (Graph.row wf s u 15 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .sub 21 24) rfl rfl) (Graph.row wf s u 17 26 (.una .neg 22) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 26 25) rfl rfl) (Graph.row wf s u 19 28 (.bin .max 27 14) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 25 28) rfl rfl) (Graph.row wf s u 21 30 (.bin .sub 21 29) rfl rfl) (Graph.row wf s u 22 31 (.una .rcp 30) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 16 31) rfl rfl) (Graph.row wf s u 24 33 (.lit 0x3ff1000000000000 (17) 16) rfl rfl) (Graph.row wf s u 29 38 (.lit 0x3fefe00000000000 (255) 256) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (Graph.row wf s u 31 40 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 1 ⟨.le, 0, 33⟩ rfl) (h.get 8 ⟨.ge, 4, 38⟩ rfl) (h.get 9 ⟨.le, 4, 21⟩ rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) (h.get 11 ⟨.le, 5, 40⟩ rfl) (h.get 12 ⟨.ge, 6, 39⟩ rfl) (h.get 13 ⟨.le, 6, 40⟩ rfl)

theorem core11 (s0 u0 u1 u2 u3 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x38 x39 x40 y0 : ℝ)
    (ex9 : x9 = (s0 * s0))
    (ex10 : x10 = (x9 - u0))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (-x11))
    (ex13 : x13 = (x12 - x11))
    (ex14 : x14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (max x13 x14))
    (ex16 : x16 = (x11 + x15))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (u1 * x17))
    (ex19 : x19 = (s0 + u2))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = (s0 - u2))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x21 - x24))
    (ex26 : x26 = (-x22))
    (ex27 : x27 = (x26 - x25))
    (ex28 : x28 = (max x27 x14))
    (ex29 : x29 = (x25 + x28))
    (ex30 : x30 = (x21 - x29))
    (ex31 : x31 = x30⁻¹)
    (ex32 : x32 = (x16 * x31))
    (ex33 : x33 = ((17:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex38 : x38 = ((255:ℤ):ℝ)/((256:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x33 + ((0:ℕ):ℝ)/2^0)
    (g8 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g11 : u1 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (g12 : x39 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g13 : u2 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (g14 : x14 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g15 : u3 ≤ x14 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - u3))
    : x32 ≤ y0 := by
  have h0 : (0:ℝ) ≤ -1 + s0 := by linear_combination g0 - ex21
  have h1 : (0:ℝ) ≤ 17/16 - s0 := by linear_combination g1 + ex33
  have h2 : (0:ℝ) ≤ -255/256 + u0 := by linear_combination g8 - ex38
  have h3 : (0:ℝ) ≤ 1 - u0 := by linear_combination g9 + ex21
  have h4 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h5 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g11 + ex40
  have h6 : (0:ℝ) ≤ -3/16 + u2 := by linear_combination g12 - ex39
  have h7 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g13 + ex40
  have h8 : (0:ℝ) ≤ u3 := by linear_combination g14 - ex14
  have h9 : (0:ℝ) ≤ -u3 := by linear_combination g15 + ex14
  have h10 : x10 = s0^(2:ℕ) - u0 := by linear_combination ex10 + ex9
  have h11 : x11 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex11 + (u1)*h10
  have h12 : x12 = -s0^(2:ℕ)*u1 + u0*u1 := by linear_combination ex12 - h11
  have h13 : x13 = -2*s0^(2:ℕ)*u1 + 2*u0*u1 := by linear_combination ex13 + h12 - h11
  have h14 : (0:ℝ) < s0 := by linear_combination h0
  have h15 : (0:ℝ) < u1 := by linear_combination h4
  have h16 : (0:ℝ) < u0 := by linear_combination h2
  have h17 : (0:ℝ) ≤ 2*s0^(2:ℕ) - 2*u0 := by linear_combination 2*h0 + 2*h3 + 2*(mul_nonneg h14.le h0)
  have h18 : (0:ℝ) ≤ 2*s0^(2:ℕ)*u1 - 2*u0*u1 := by linear_combination (mul_nonneg h15.le h17)
  have h19 : x13 ≤ x14 := by linear_combination h18 + h13 - ex14
  have h20 : x18 = 2*u1 := by linear_combination ex18 + (u1)*ex17
  have h21 : x20 = 2*s0*u1 + 2*u1*u2 := by linear_combination ex20 + (x19)*h20 + (2*u1)*ex19
  have h22 : x22 = 1 - 2*s0*u1 - 2*u1*u2 := by linear_combination ex22 + ex21 - h21
  have h23 : x26 = -1 + 2*s0*u1 + 2*u1*u2 := by linear_combination ex26 - h22
  have h24 : x24 = 2*s0*u1 - 2*u1*u2 := by linear_combination ex24 + (x23)*h20 + (2*u1)*ex23
  have h25 : x25 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex25 + ex21 - h24
  have h26 : x27 = -2 + 4*s0*u1 := by linear_combination ex27 + h23 - h25
  have h27 : (0:ℝ) ≤ 2 - 4*s0*u1 := by linear_combination 17/4*h5 + 4*(mul_nonneg h15.le h1)
  have h28 : x27 ≤ x14 := by linear_combination h27 + h26 - ex14
  have h29 : x15 = 0 := by linear_combination (max_no ex15 h19) + ex14
  have h30 : x16 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex16 + h11 + h29
  have h31 : x28 = 0 := by linear_combination (max_no ex28 h28) + ex14
  have h32 : x29 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex29 + h25 + h31
  have h33 : x30 = 2*s0*u1 - 2*u1*u2 := by linear_combination ex30 + ex21 - h32
  have h34 : x32 = s0^(2:ℕ)*u1*x31 - u0*u1*x31 := by linear_combination ex32 + (x31)*h30
  have h36 : (0:ℝ) < u2 := by linear_combination h6
  have h37 : (0:ℝ) < 2*s0 - 2*u2 := by linear_combination 3/2*h14 + 2*(mul_nonneg h14.le h7) + 2*(mul_nonneg h36.le h0)
  have h38 : (0:ℝ) < 2*s0*u1 - 2*u1*u2 := by linear_combination (mul_pos h15 h37)
  have h39 : (0:ℝ) < x30 := by linear_combination h38 - h33
  have h40 : (2*s0*u1 - 2*u1*u2)*x31 = 1 := by linear_combination (rcp_rel ex31 h39.ne') + (-x31)*h33
  have h41 : (0:ℝ) ≤ -2*s0*u2 - 2*s0*u3 + s0^(2:ℕ) + u0 + 2*u2*u3 := by linear_combination 1/2*(pow_pos h14 2) + 2*(mul_nonneg h36.le h8) + h16 + 2*(mul_nonneg (pow_pos h14 2).le h7) + 2*(mul_nonneg (mul_pos h14 h36).le h0) + 2*(mul_nonneg h14.le h9)
  have h42 : (0:ℝ) ≤ -2*s0*u1*u2 - 2*s0*u1*u3 + s0^(2:ℕ)*u1 + u0*u1 + 2*u1*u2*u3 := by linear_combination (mul_nonneg h15.le h41)
  have h43 : (0:ℝ) ≤ s0 - s0^(2:ℕ)*u1*x31 + u0*u1*x31 - u3 := nonneg_of_mul (pow_pos h38 1) (by linear_combination h42 + (-((-s0^(2:ℕ)*u1 + u0*u1)*(2*s0*u1 - 2*u1*u2)^(0:ℕ)*(((2*s0*u1 - 2*u1*u2)*x31)^(0:ℕ))))*h40)
  have h44 : x32 ≤ y0 := by linear_combination h43 + h34 - ey0
  exact h44

/-- bound clears lower endpoint -/
def Fact11 (s u n : Nat → ℝ) : Prop := (n 1) ≤ ((s 0) - (u 3))

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 3 7 rfl rfl)]
  exact core11 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) _ (Graph.row wf s u 0 9 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 1 10 (.bin .sub 9 4) rfl rfl) (Graph.row wf s u 2 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 3 12 (.una .neg 11) rfl rfl) (Graph.row wf s u 4 13 (.bin .sub 12 11) rfl rfl) (Graph.row wf s u 5 14 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 15 (.bin .max 13 14) rfl rfl) (Graph.row wf s u 7 16 (.bin .add 11 15) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 18 (.bin .mul 5 17) rfl rfl) (Graph.row wf s u 10 19 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 11 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 12 21 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 14 23 (.bin .sub 0 6) rfl rfl) (Graph.row wf s u 15 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .sub 21 24) rfl rfl) (Graph.row wf s u 17 26 (.una .neg 22) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 26 25) rfl rfl) (Graph.row wf s u 19 28 (.bin .max 27 14) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 25 28) rfl rfl) (Graph.row wf s u 21 30 (.bin .sub 21 29) rfl rfl) (Graph.row wf s u 22 31 (.una .rcp 30) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 16 31) rfl rfl) (Graph.row wf s u 24 33 (.lit 0x3ff1000000000000 (17) 16) rfl rfl) (Graph.row wf s u 29 38 (.lit 0x3fefe00000000000 (255) 256) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (Graph.row wf s u 31 40 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 1 ⟨.le, 0, 33⟩ rfl) (h.get 8 ⟨.ge, 4, 38⟩ rfl) (h.get 9 ⟨.le, 4, 21⟩ rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) (h.get 11 ⟨.le, 5, 40⟩ rfl) (h.get 12 ⟨.ge, 6, 39⟩ rfl) (h.get 13 ⟨.le, 6, 40⟩ rfl) (h.get 14 ⟨.ge, 7, 14⟩ rfl) (h.get 15 ⟨.le, 7, 14⟩ rfl) rfl

theorem core12 (s0 u0 u1 u2 u4 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x38 x39 x40 y0 : ℝ)
    (ex9 : x9 = (s0 * s0))
    (ex10 : x10 = (x9 - u0))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (-x11))
    (ex13 : x13 = (x12 - x11))
    (ex14 : x14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (max x13 x14))
    (ex16 : x16 = (x11 + x15))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (u1 * x17))
    (ex19 : x19 = (s0 + u2))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = (s0 - u2))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x21 - x24))
    (ex26 : x26 = (-x22))
    (ex27 : x27 = (x26 - x25))
    (ex28 : x28 = (max x27 x14))
    (ex29 : x29 = (x25 + x28))
    (ex30 : x30 = (x21 - x29))
    (ex31 : x31 = x30⁻¹)
    (ex32 : x32 = (x16 * x31))
    (ex33 : x33 = ((17:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex38 : x38 = ((255:ℤ):ℝ)/((256:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x21 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x33 + ((0:ℕ):ℝ)/2^0)
    (g8 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g10 : x39 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g11 : u1 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (g12 : x39 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g13 : u2 ≤ x40 + ((0:ℕ):ℝ)/2^0)
    (g16 : x17 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g17 : u4 ≤ x17 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u4 - s0))
    : x32 ≤ y0 := by
  have h0 : (0:ℝ) ≤ -1 + s0 := by linear_combination g0 - ex21
  have h1 : (0:ℝ) ≤ 17/16 - s0 := by linear_combination g1 + ex33
  have h2 : (0:ℝ) ≤ -255/256 + u0 := by linear_combination g8 - ex38
  have h3 : (0:ℝ) ≤ 1 - u0 := by linear_combination g9 + ex21
  have h4 : (0:ℝ) ≤ -3/16 + u1 := by linear_combination g10 - ex39
  have h5 : (0:ℝ) ≤ 1/4 - u1 := by linear_combination g11 + ex40
  have h6 : (0:ℝ) ≤ -3/16 + u2 := by linear_combination g12 - ex39
  have h7 : (0:ℝ) ≤ 1/4 - u2 := by linear_combination g13 + ex40
  have h8 : (0:ℝ) ≤ -2 + u4 := by linear_combination g16 - ex17
  have h9 : (0:ℝ) ≤ 2 - u4 := by linear_combination g17 + ex17
  have h10 : x10 = s0^(2:ℕ) - u0 := by linear_combination ex10 + ex9
  have h11 : x11 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex11 + (u1)*h10
  have h12 : x12 = -s0^(2:ℕ)*u1 + u0*u1 := by linear_combination ex12 - h11
  have h13 : x13 = -2*s0^(2:ℕ)*u1 + 2*u0*u1 := by linear_combination ex13 + h12 - h11
  have h14 : (0:ℝ) < s0 := by linear_combination h0
  have h15 : (0:ℝ) < u1 := by linear_combination h4
  have h16 : (0:ℝ) < u0 := by linear_combination h2
  have h17 : (0:ℝ) ≤ 2*s0^(2:ℕ) - 2*u0 := by linear_combination 2*h0 + 2*h3 + 2*(mul_nonneg h14.le h0)
  have h18 : (0:ℝ) ≤ 2*s0^(2:ℕ)*u1 - 2*u0*u1 := by linear_combination (mul_nonneg h15.le h17)
  have h19 : x13 ≤ x14 := by linear_combination h18 + h13 - ex14
  have h20 : x18 = 2*u1 := by linear_combination ex18 + (u1)*ex17
  have h21 : x20 = 2*s0*u1 + 2*u1*u2 := by linear_combination ex20 + (x19)*h20 + (2*u1)*ex19
  have h22 : x22 = 1 - 2*s0*u1 - 2*u1*u2 := by linear_combination ex22 + ex21 - h21
  have h23 : x26 = -1 + 2*s0*u1 + 2*u1*u2 := by linear_combination ex26 - h22
  have h24 : x24 = 2*s0*u1 - 2*u1*u2 := by linear_combination ex24 + (x23)*h20 + (2*u1)*ex23
  have h25 : x25 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex25 + ex21 - h24
  have h26 : x27 = -2 + 4*s0*u1 := by linear_combination ex27 + h23 - h25
  have h27 : (0:ℝ) ≤ 2 - 4*s0*u1 := by linear_combination 17/4*h5 + 4*(mul_nonneg h15.le h1)
  have h28 : x27 ≤ x14 := by linear_combination h27 + h26 - ex14
  have h29 : x15 = 0 := by linear_combination (max_no ex15 h19) + ex14
  have h30 : x16 = s0^(2:ℕ)*u1 - u0*u1 := by linear_combination ex16 + h11 + h29
  have h31 : x28 = 0 := by linear_combination (max_no ex28 h28) + ex14
  have h32 : x29 = 1 - 2*s0*u1 + 2*u1*u2 := by linear_combination ex29 + h25 + h31
  have h33 : x30 = 2*s0*u1 - 2*u1*u2 := by linear_combination ex30 + ex21 - h32
  have h34 : x32 = s0^(2:ℕ)*u1*x31 - u0*u1*x31 := by linear_combination ex32 + (x31)*h30
  have h35 : (0:ℝ) < u4 := by linear_combination h8
  have h37 : (0:ℝ) < u2 := by linear_combination h6
  have h38 : (0:ℝ) < 2*s0 - 2*u2 := by linear_combination 3/2*h14 + 2*(mul_nonneg h14.le h7) + 2*(mul_nonneg h37.le h0)
  have h39 : (0:ℝ) < 2*s0*u1 - 2*u1*u2 := by linear_combination (mul_pos h15 h38)
  have h40 : (0:ℝ) < x30 := by linear_combination h39 - h33
  have h41 : (2*s0*u1 - 2*u1*u2)*x31 = 1 := by linear_combination (rcp_rel ex31 h40.ne') + (-x31)*h33
  have h42 : (0:ℝ) ≤ 2*s0*u2 + 2*s0*u4 - 3*s0^(2:ℕ) + u0 - 2*u2*u4 := by linear_combination 5/32*(mul_pos h14 h35) + h16 + 3/2*(mul_nonneg (mul_pos h14 h35).le h1) + (mul_nonneg (mul_pos h14 h35).le h7) + (mul_nonneg (mul_pos h37 h35).le h0) + (mul_nonneg h37.le h9) + 3/2*(mul_nonneg (pow_pos h14 2).le h8) + 2*(mul_nonneg h37.le h0)
  have h43 : (0:ℝ) ≤ 2*s0*u1*u2 + 2*s0*u1*u4 - 3*s0^(2:ℕ)*u1 + u0*u1 - 2*u1*u2*u4 := by linear_combination (mul_nonneg h15.le h42)
  have h44 : (0:ℝ) ≤ -s0 - s0^(2:ℕ)*u1*x31 + u0*u1*x31 + u4 := nonneg_of_mul (pow_pos h39 1) (by linear_combination h43 + (-((-s0^(2:ℕ)*u1 + u0*u1)*(2*s0*u1 - 2*u1*u2)^(0:ℕ)*(((2*s0*u1 - 2*u1*u2)*x31)^(0:ℕ))))*h41)
  have h45 : x32 ≤ y0 := by linear_combination h44 + h34 - ey0
  exact h45

/-- bound clears upper endpoint -/
def Fact12 (s u n : Nat → ℝ) : Prop := (n 1) ≤ ((u 4) - (s 0))

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core12 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) _ (Graph.row wf s u 0 9 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 1 10 (.bin .sub 9 4) rfl rfl) (Graph.row wf s u 2 11 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 3 12 (.una .neg 11) rfl rfl) (Graph.row wf s u 4 13 (.bin .sub 12 11) rfl rfl) (Graph.row wf s u 5 14 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 15 (.bin .max 13 14) rfl rfl) (Graph.row wf s u 7 16 (.bin .add 11 15) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 18 (.bin .mul 5 17) rfl rfl) (Graph.row wf s u 10 19 (.bin .add 0 6) rfl rfl) (Graph.row wf s u 11 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 12 21 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 14 23 (.bin .sub 0 6) rfl rfl) (Graph.row wf s u 15 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .sub 21 24) rfl rfl) (Graph.row wf s u 17 26 (.una .neg 22) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 26 25) rfl rfl) (Graph.row wf s u 19 28 (.bin .max 27 14) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 25 28) rfl rfl) (Graph.row wf s u 21 30 (.bin .sub 21 29) rfl rfl) (Graph.row wf s u 22 31 (.una .rcp 30) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 16 31) rfl rfl) (Graph.row wf s u 24 33 (.lit 0x3ff1000000000000 (17) 16) rfl rfl) (Graph.row wf s u 29 38 (.lit 0x3fefe00000000000 (255) 256) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3fc8000000000000 (3) 16) rfl rfl) (Graph.row wf s u 31 40 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 21⟩ rfl) (h.get 1 ⟨.le, 0, 33⟩ rfl) (h.get 8 ⟨.ge, 4, 38⟩ rfl) (h.get 9 ⟨.le, 4, 21⟩ rfl) (h.get 10 ⟨.ge, 5, 39⟩ rfl) (h.get 11 ⟨.le, 5, 40⟩ rfl) (h.get 12 ⟨.ge, 6, 39⟩ rfl) (h.get 13 ⟨.le, 6, 40⟩ rfl) (h.get 16 ⟨.ge, 8, 17⟩ rfl) (h.get 17 ⟨.le, 8, 17⟩ rfl) rfl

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

def gPlan : Near.Plan := (.cut [.fwd 9 32] (11) (16777216) (.cut [.back 11, .back 10, .back 9, .fwd 10 4, .fwd 16 1, .fwd 19 2, .fwd 22 6, .fwd 29 4] (11) (-63316582777114760719488645381029680648993625369910231018000142359781689627272157995600998671678219517337003885060131670873949448782528309751691815706084650986651333670066978816) (.leaf [.back 11, .fwd 12 2, .fwd 15 2, .fwd 32 1]) (.leaf [.back 11, .fwd 12 2, .fwd 15 2, .fwd 32 1])) (.leaf [.back 11, .fwd 12 2, .fwd 15 2, .fwd 32 1]))
def gStep : StepCert := ⟨640, gPlan, [(0, 0, 0), (1, 375669, 70), (2, 720897, 71), (3, 800769, 74)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (375669, 70), (720897, 71), (800769, 74)], [], 1, [(0, 0), (375669, 70), (720897, 71), (800769, 74)], []⟩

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
def stepSource : Source := ⟨4, 5, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .bin .mul 0 0,
    .bin .sub 6 1,
    .bin .mul 2 7,
    .una .neg 8,
    .bin .sub 9 8,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 10 11,
    .bin .add 8 12,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 2 14,
    .bin .add 0 3,
    .bin .mul 15 16,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 18 17,
    .bin .sub 0 3,
    .bin .mul 15 20,
    .bin .sub 18 21,
    .una .neg 19,
    .bin .sub 23 22,
    .bin .max 24 11,
    .bin .add 22 25,
    .bin .sub 18 26,
    .una .rcp 27,
    .bin .mul 13 28,
    .state 1,
    .state 2,
    .state 3,
    .lit 0x3ff1000000000000 (17) 16,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fefe00000000000 (255) 256,
    .lit 0x3fc8000000000000 (3) 16,
    .lit 0x3fd0000000000000 (1) 4],
  [0, 29, 26, 13], [⟨.ge, 0, 18⟩, ⟨.le, 0, 33⟩, ⟨.ge, 30, 11⟩, ⟨.le, 30, 34⟩, ⟨.ge, 31, 35⟩, ⟨.le, 31, 36⟩, ⟨.ge, 32, 11⟩, ⟨.le, 32, 37⟩, ⟨.ge, 1, 38⟩, ⟨.le, 1, 18⟩, ⟨.ge, 2, 39⟩, ⟨.le, 2, 40⟩, ⟨.ge, 3, 39⟩, ⟨.le, 3, 40⟩, ⟨.ge, 4, 11⟩, ⟨.le, 4, 11⟩, ⟨.ge, 5, 14⟩, ⟨.le, 5, 14⟩]⟩
def stepIds : List Nat := [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 1, 2, 3, 33, 34, 35, 36, 37, 38, 39, 40]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
