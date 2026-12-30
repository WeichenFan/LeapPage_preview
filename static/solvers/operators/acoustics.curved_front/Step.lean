import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 5, [
    .bin .mul 5 7,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .mul 8 8,
    .bin .sub 9 10,
    .una .sqrt 11,
    .bin .sub 4 3,
    .bin .mul 8 13,
    .una .rcp 12,
    .bin .mul 14 15,
    .bin .mul 7 12,
    .una .rcp 17,
    .bin .mul 13 18,
    .bin .mul 12 12,
    .bin .mul 12 20,
    .bin .mul 7 13,
    .bin .mul 6 22,
    .una .rcp 21,
    .bin .mul 23 24,
    .bin .add 9 25,
    .una .rcp 4,
    .bin .mul 3 27,
    .una .rcp 26,
    .bin .mul 28 29,
    .una .sqrt 30,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4008000000000000 (3) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfb0000000000000 (-1) 16,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x3feb800000000000 (55) 64,
    .lit 0x3fd8000000000000 (3) 8,
    .lit 0x3ff4000000000000 (5) 4],
  [16, 19, 31], [⟨.ge, 3, 9⟩, ⟨.le, 3, 32⟩, ⟨.ge, 4, 33⟩, ⟨.le, 4, 34⟩, ⟨.ge, 5, 35⟩, ⟨.le, 5, 36⟩, ⟨.ge, 6, 37⟩, ⟨.le, 6, 38⟩, ⟨.ge, 7, 36⟩, ⟨.le, 7, 39⟩, ⟨.ge, 11, 40⟩, ⟨.le, 11, 9⟩, ⟨.ge, 17, 41⟩, ⟨.le, 17, 9⟩, ⟨.ge, 26, 39⟩, ⟨.le, 26, 42⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 91, 118, 33, [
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
    .madw 7 1 24 5,
    .ldF 115 7 0,
    .ldF 116 7 8,
    .ldF 117 7 16,
    .cvta 12 2,
    .madw 14 1 40 12,
    .ldF 13 14 0,
    .ldF 14 14 8,
    .ldF 15 14 16,
    .ldF 16 14 24,
    .ldF 17 14 32,
    .bin .mul 18 15 17,
    .bin .mul 21 18 18,
    .immF 107 4607182418800017408,
    .bin .sub 24 107 21,
    .una .sqrt 27 24,
    .bin .sub 29 14 13,
    .bin .mul 32 18 29,
    .una .rcp 35 27,
    .bin .mul 37 32 35,
    .bin .mul 40 17 27,
    .una .rcp 43 40,
    .bin .mul 45 29 43,
    .bin .mul 48 27 27,
    .bin .mul 51 27 48,
    .bin .mul 54 17 29,
    .bin .mul 57 16 54,
    .una .rcp 60 51,
    .bin .mul 62 57 60,
    .bin .add 65 107 62,
    .una .rcp 68 14,
    .bin .mul 70 13 68,
    .una .rcp 73 65,
    .bin .mul 75 70 73,
    .una .sqrt 78 75,
    .bit .ge 15 13 107,
    .imm32 90 1,
    .and32 16 90 15,
    .immF 83 4611686018427387904,
    .bit .le 19 13 83,
    .and32 20 16 19,
    .immF 85 4613937818241073152,
    .bit .ge 23 14 85,
    .and32 24 20 23,
    .immF 87 4616189618054758400,
    .bit .le 27 14 87,
    .and32 28 24 27,
    .immF 89 4598175219545276416,
    .bit .ge 31 15 89,
    .and32 32 28 31,
    .immF 97 4602678819172646912,
    .bit .le 35 15 97,
    .and32 36 32 35,
    .immF 93 13812540057145311232,
    .bit .ge 39 16 93,
    .and32 40 36 39,
    .immF 95 4589168020290535424,
    .bit .le 43 16 95,
    .and32 44 40 43,
    .bit .ge 47 17 97,
    .and32 48 44 47,
    .immF 109 4604930618986332160,
    .bit .le 51 17 109,
    .and32 52 48 51,
    .immF 101 4605915781404819456,
    .bit .ge 55 24 101,
    .and32 56 52 55,
    .bit .le 59 24 107,
    .and32 60 56 59,
    .immF 105 4600427019358961664,
    .bit .ge 63 40 105,
    .and32 64 60 63,
    .bit .le 67 40 107,
    .and32 68 64 67,
    .bit .ge 71 65 109,
    .and32 72 68 71,
    .immF 111 4608308318706860032,
    .bit .le 75 65 111,
    .and32 76 72 75,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 90 1,
    .imm32 88 0], .next⟩,
  ⟨some 3, true, [
    .and32 90 90 76,
    .add32 88 88 1,
    .setpR .lt 3 88 8,
    .movF 115 37,
    .movF 116 45,
    .movF 117 78], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 21 3,
    .madw 23 1 24 21,
    .cvta 25 4,
    .madw 27 1 4 25,
    .stF 23 0 115,
    .stF 23 8 116,
    .stF 23 16 117,
    .st32 27 0 90], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 6, 7, 8, 10, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, 6, 0, 0, 7, 0, 8, 0, 0, 9, 0, 0, 10, 0, 11, 0, 0, 12, 0, 13, 0, 14, 0, 0, 15, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(37, (.val 16)), (45, (.val 19)), (78, (.val 31))], [(90, (.flg true 0)), (76, (.flg false 65535)), (88, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(115, (.val 0)), (116, (.val 1)), (117, (.val 2))], [(1, .env), (90, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (737281, 72), (737281, 72), (535545, 71), (535545, 71), (109329, 68), (109329, 68)]

theorem core0 (u0 u1 u2 u4 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x36 x40 y0 y1 y2 : ℝ)
    (ex8 : x8 = (u2 * u4))
    (ex9 : x9 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (x8 * x8))
    (ex11 : x11 = (x9 - x10))
    (ex12 : x12 = √x11)
    (ex13 : x13 = (u1 - u0))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = x12⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (u4 * x12))
    (ex18 : x18 = x17⁻¹)
    (ex19 : x19 = (x13 * x18))
    (ex36 : x36 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex40 : x40 = ((55:ℤ):ℝ)/((64:ℕ):ℝ))
    (g8 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x40 ≤ x11 + ((737281:ℕ):ℝ)/2^72)
    (ey0 : y0 = (u2 * u4))
    (ey1 : y1 = (u4 * y0))
    (ey2 : y2 = (x19 * y1))
    : x16 = y2 := by
  have h6 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex36
  have h8 : x10 = u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination ex10 + (x8)*ex8 + (u2*u4)*ex8
  have h9 : x11 = 1 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination ex11 + ex9 - h8
  have h10 : (0:ℝ) ≤ 664082786653544595457/4722366482869645213696 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination g10 - ex40 + h9
  have h14 : x14 = -u0*u2*u4 + u1*u2*u4 := by linear_combination ex14 + (x13)*ex8 + (u2*u4)*ex13
  have h15 : x19 = -u0*x18 + u1*x18 := by linear_combination ex19 + (x18)*ex13
  have h16 : y1 = u2*u4^(2:ℕ) := by linear_combination ey1 + (u4)*ey0
  have h17 : x16 = -u0*u2*u4*x15 + u1*u2*u4*x15 := by linear_combination ex16 + (x15)*h14
  have h18 : y2 = -u0*u2*u4^(2:ℕ)*x18 + u1*u2*u4^(2:ℕ)*x18 := by linear_combination ey2 + (y1)*h15 + (-u0*x18 + u1*x18)*h16
  have h19 : (0:ℝ) < u4 := by linear_combination h6
  have h21 : (0:ℝ) < 1 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination h10
  have h22 : (0:ℝ) < x11 := by linear_combination h21 - h9
  have h23 : (0:ℝ) < x12 := sqrt_pos' ex12 h22
  have h24 : (0:ℝ) < x17 := by linear_combination (mul_pos h19 h23) - ex17
  have h25 : (0:ℝ) < u4*x12 := by linear_combination h24 + ex17
  have h26 : (u4*x12)*x18 = 1 := by linear_combination (rcp_rel ex18 h24.ne') + (-x18)*ex17
  have h27 : (x12)*x15 = 1 := by linear_combination (rcp_rel ex15 h23.ne')
  have h29 : -u2*u4^(2:ℕ) + u2*u4^(2:ℕ)*x12*x15 = 0 := zero_of_mul (pow_pos h23 1).ne' (by linear_combination ((u2*u4^(2:ℕ)*x12)*(x12)^(0:ℕ)*(((x12)*x15)^(0:ℕ)))*h27)
  have h30 : u2*u4*x15 - u2*u4^(2:ℕ)*x18 = 0 := zero_of_mul (pow_pos h25 1).ne' (by linear_combination h29 + ((-u2*u4^(2:ℕ))*(u4*x12)^(0:ℕ)*(((u4*x12)*x18)^(0:ℕ)))*h26)
  have h31 : -u0*u2*u4*x15 + u0*u2*u4^(2:ℕ)*x18 + u1*u2*u4*x15 - u1*u2*u4^(2:ℕ)*x18 = 0 := by linear_combination (-u0 + u1)*h30
  have h32 : x16 = y2 := by linear_combination h17 - h18 + h31
  exact h32

/-- ray displacement identity -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = ((n 1) * ((u 4) * ((u 2) * (u 4))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl)]
  exact core0 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 36) (g.valR s u 40) _ _ _ (Graph.row wf s u 0 8 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 9 10) rfl rfl) (Graph.row wf s u 4 12 (.una .sqrt 11) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.una .rcp 12) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .mul 7 12) rfl rfl) (Graph.row wf s u 10 18 (.una .rcp 17) rfl rfl) (Graph.row wf s u 11 19 (.bin .mul 13 18) rfl rfl) (Graph.row wf s u 28 36 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 32 40 (.lit 0x3feb800000000000 (55) 64) rfl rfl) (h.get 8 ⟨.ge, 7, 36⟩ rfl) (h.get 10 ⟨.ge, 11, 40⟩ rfl) rfl rfl rfl

theorem core1 (u0 u1 u2 u4 x8 x9 x10 x11 x12 x13 x14 x15 x16 x32 x33 x35 x36 x40 y0 : ℝ)
    (ex8 : x8 = (u2 * u4))
    (ex9 : x9 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (x8 * x8))
    (ex11 : x11 = (x9 - x10))
    (ex12 : x12 = √x11)
    (ex13 : x13 = (u1 - u0))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = x12⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex32 : x32 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex36 : x36 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex40 : x40 = ((55:ℤ):ℝ)/((64:ℕ):ℝ))
    (g0 : x9 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x32 + ((0:ℕ):ℝ)/2^0)
    (g2 : x33 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x35 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x40 ≤ x11 + ((737281:ℕ):ℝ)/2^72)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x16 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g0 - ex9
  have h1 : (0:ℝ) ≤ 2 - u0 := by linear_combination g1 + ex32
  have h2 : (0:ℝ) ≤ -3 + u1 := by linear_combination g2 - ex33
  have h4 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g4 - ex35
  have h6 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex36
  have h8 : x10 = u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination ex10 + (x8)*ex8 + (u2*u4)*ex8
  have h9 : x11 = 1 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination ex11 + ex9 - h8
  have h10 : (0:ℝ) ≤ 664082786653544595457/4722366482869645213696 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination g10 - ex40 + h9
  have h12 : x14 = -u0*u2*u4 + u1*u2*u4 := by linear_combination ex14 + (x13)*ex8 + (u2*u4)*ex13
  have h13 : x16 = -u0*u2*u4*x15 + u1*u2*u4*x15 := by linear_combination ex16 + (x15)*h12
  have h14 : (0:ℝ) < u1 := by linear_combination h2
  have h15 : (0:ℝ) < u2 := by linear_combination h4
  have h16 : (0:ℝ) < u4 := by linear_combination h6
  have h18 : (0:ℝ) < 1 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination h10
  have h19 : (0:ℝ) < x11 := by linear_combination h18 - h9
  have h20 : (0:ℝ) < x12 := sqrt_pos' ex12 h19
  have h22 : (0:ℝ) < u0 := by linear_combination h0
  have h23 : (x12)*x15 = 1 := by linear_combination (rcp_rel ex15 h20.ne')
  have h25 : (0:ℝ) < -u0 + u1 := by linear_combination 1/3*h14 + 1/3*(mul_nonneg h14.le h1) + 1/3*(mul_nonneg h22.le h2)
  have h26 : (0:ℝ) < -u0*u2*u4 + u1*u2*u4 := by linear_combination (mul_pos (mul_pos h15 h16) h25)
  have h27 : (0:ℝ) < -u0*u2*u4*x15 + u1*u2*u4*x15 := pos_of_mul (pow_pos h20 1) (by linear_combination h26 + (-((-u0*u2*u4 + u1*u2*u4)*(x12)^(0:ℕ)*(((x12)*x15)^(0:ℕ))))*h23)
  have h28 : y0 < x16 := by linear_combination h27 + ey0 - h13
  exact h28

/-- positive ray displacement -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 32) (g.valR s u 33) (g.valR s u 35) (g.valR s u 36) (g.valR s u 40) (0:ℝ) (Graph.row wf s u 0 8 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 9 10) rfl rfl) (Graph.row wf s u 4 12 (.una .sqrt 11) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 7 15 (.una .rcp 12) rfl rfl) (Graph.row wf s u 8 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 24 32 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 25 33 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 27 35 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 28 36 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 32 40 (.lit 0x3feb800000000000 (55) 64) rfl rfl) (h.get 0 ⟨.ge, 3, 9⟩ rfl) (h.get 1 ⟨.le, 3, 32⟩ rfl) (h.get 2 ⟨.ge, 4, 33⟩ rfl) (h.get 4 ⟨.ge, 5, 35⟩ rfl) (h.get 8 ⟨.ge, 7, 36⟩ rfl) (h.get 10 ⟨.ge, 11, 40⟩ rfl) (by norm_num)

theorem core2 (u0 u1 u2 u4 x8 x9 x10 x11 x12 x13 x17 x18 x19 x32 x33 x36 x40 y0 : ℝ)
    (ex8 : x8 = (u2 * u4))
    (ex9 : x9 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (x8 * x8))
    (ex11 : x11 = (x9 - x10))
    (ex12 : x12 = √x11)
    (ex13 : x13 = (u1 - u0))
    (ex17 : x17 = (u4 * x12))
    (ex18 : x18 = x17⁻¹)
    (ex19 : x19 = (x13 * x18))
    (ex32 : x32 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex36 : x36 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex40 : x40 = ((55:ℤ):ℝ)/((64:ℕ):ℝ))
    (g0 : x9 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x32 + ((0:ℕ):ℝ)/2^0)
    (g2 : x33 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g8 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x40 ≤ x11 + ((737281:ℕ):ℝ)/2^72)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x19 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g0 - ex9
  have h1 : (0:ℝ) ≤ 2 - u0 := by linear_combination g1 + ex32
  have h2 : (0:ℝ) ≤ -3 + u1 := by linear_combination g2 - ex33
  have h6 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex36
  have h8 : x10 = u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination ex10 + (x8)*ex8 + (u2*u4)*ex8
  have h9 : x11 = 1 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination ex11 + ex9 - h8
  have h10 : (0:ℝ) ≤ 664082786653544595457/4722366482869645213696 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination g10 - ex40 + h9
  have h14 : x19 = -u0*x18 + u1*x18 := by linear_combination ex19 + (x18)*ex13
  have h15 : (0:ℝ) < u1 := by linear_combination h2
  have h16 : (0:ℝ) < u4 := by linear_combination h6
  have h18 : (0:ℝ) < 1 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination h10
  have h19 : (0:ℝ) < x11 := by linear_combination h18 - h9
  have h20 : (0:ℝ) < x12 := sqrt_pos' ex12 h19
  have h21 : (0:ℝ) < x17 := by linear_combination (mul_pos h16 h20) - ex17
  have h23 : (0:ℝ) < u0 := by linear_combination h0
  have h24 : (0:ℝ) < u4*x12 := by linear_combination h21 + ex17
  have h25 : (u4*x12)*x18 = 1 := by linear_combination (rcp_rel ex18 h21.ne') + (-x18)*ex17
  have h27 : (0:ℝ) < -u0 + u1 := by linear_combination 1/3*h15 + 1/3*(mul_nonneg h15.le h1) + 1/3*(mul_nonneg h23.le h2)
  have h28 : (0:ℝ) < -u0*x18 + u1*x18 := pos_of_mul (pow_pos h24 1) (by linear_combination h27 + (-((-u0 + u1)*(u4*x12)^(0:ℕ)*(((u4*x12)*x18)^(0:ℕ))))*h25)
  have h29 : y0 < x19 := by linear_combination h28 + ey0 - h14
  exact h29

/-- positive travel delay -/
def Fact2 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 1)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 32) (g.valR s u 33) (g.valR s u 36) (g.valR s u 40) (0:ℝ) (Graph.row wf s u 0 8 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 9 10) rfl rfl) (Graph.row wf s u 4 12 (.una .sqrt 11) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 9 17 (.bin .mul 7 12) rfl rfl) (Graph.row wf s u 10 18 (.una .rcp 17) rfl rfl) (Graph.row wf s u 11 19 (.bin .mul 13 18) rfl rfl) (Graph.row wf s u 24 32 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 25 33 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 28 36 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 32 40 (.lit 0x3feb800000000000 (55) 64) rfl rfl) (h.get 0 ⟨.ge, 3, 9⟩ rfl) (h.get 1 ⟨.le, 3, 32⟩ rfl) (h.get 2 ⟨.ge, 4, 33⟩ rfl) (h.get 8 ⟨.ge, 7, 36⟩ rfl) (h.get 10 ⟨.ge, 11, 40⟩ rfl) (by norm_num)

theorem core3 (u0 u1 u3 u4 x9 x13 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x33 x39 y0 : ℝ)
    (ex9 : x9 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (u1 - u0))
    (ex22 : x22 = (u4 * x13))
    (ex23 : x23 = (u3 * x22))
    (ex25 : x25 = (x23 * x24))
    (ex26 : x26 = (x9 + x25))
    (ex27 : x27 = u1⁻¹)
    (ex28 : x28 = (u0 * x27))
    (ex29 : x29 = x26⁻¹)
    (ex30 : x30 = (x28 * x29))
    (ex31 : x31 = √x30)
    (ex33 : x33 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x9 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x33 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g14 : x39 ≤ x26 + ((109329:ℕ):ℝ)/2^68)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x31 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g0 - ex9
  have h2 : (0:ℝ) ≤ -3 + u1 := by linear_combination g2 - ex33
  have h14 : x22 = -u0*u4 + u1*u4 := by linear_combination ex22 + (u4)*ex13
  have h15 : x23 = -u0*u3*u4 + u1*u3*u4 := by linear_combination ex23 + (u3)*h14
  have h17 : x25 = -u0*u3*u4*x24 + u1*u3*u4*x24 := by linear_combination ex25 + (x24)*h15
  have h18 : x26 = 1 - u0*u3*u4*x24 + u1*u3*u4*x24 := by linear_combination ex26 + ex9 + h17
  have h19 : (0:ℝ) ≤ 73786976294838315793/295147905179352825856 - u0*u3*u4*x24 + u1*u3*u4*x24 := by linear_combination g14 - ex39 + h18
  have h25 : (0:ℝ) < 1 - u0*u3*u4*x24 + u1*u3*u4*x24 := by linear_combination h19
  have h26 : (0:ℝ) < x26 := by linear_combination h25 - h18
  have h28 : (0:ℝ) < u1 := by linear_combination h2
  have h43 : (0:ℝ) < u0 := by linear_combination h0
  have h45 : (0:ℝ) < x27 := rcp_pos ex27 h28
  have h46 : (0:ℝ) < x28 := by linear_combination (mul_pos h43 h45) - ex28
  have h47 : (0:ℝ) < x29 := rcp_pos ex29 h26
  have h48 : (0:ℝ) < x30 := by linear_combination (mul_pos h46 h47) - ex30
  have h49 : (0:ℝ) < x31 := sqrt_pos' ex31 h48
  have h50 : y0 < x31 := by linear_combination h49 + ey0
  exact h50

/-- positive ray spread -/
def Fact3 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 2)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 3) (g.valR s u 4) (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 13) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 33) (g.valR s u 39) (0:ℝ) (Graph.row wf s u 1 9 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 7 13) rfl rfl) (Graph.row wf s u 15 23 (.bin .mul 6 22) rfl rfl) (Graph.row wf s u 17 25 (.bin .mul 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .add 9 25) rfl rfl) (Graph.row wf s u 19 27 (.una .rcp 4) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 3 27) rfl rfl) (Graph.row wf s u 21 29 (.una .rcp 26) rfl rfl) (Graph.row wf s u 22 30 (.bin .mul 28 29) rfl rfl) (Graph.row wf s u 23 31 (.una .sqrt 30) rfl rfl) (Graph.row wf s u 25 33 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 31 39 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (h.get 0 ⟨.ge, 3, 9⟩ rfl) (h.get 2 ⟨.ge, 4, 33⟩ rfl) (h.get 14 ⟨.ge, 26, 39⟩ rfl) (by norm_num)

theorem core4 (u0 u1 u2 u3 u4 x8 x9 x10 x11 x12 x13 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x39 x40 y0 : ℝ)
    (ex8 : x8 = (u2 * u4))
    (ex9 : x9 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (x8 * x8))
    (ex11 : x11 = (x9 - x10))
    (ex12 : x12 = √x11)
    (ex13 : x13 = (u1 - u0))
    (ex20 : x20 = (x12 * x12))
    (ex21 : x21 = (x12 * x20))
    (ex22 : x22 = (u4 * x13))
    (ex23 : x23 = (u3 * x22))
    (ex24 : x24 = x21⁻¹)
    (ex25 : x25 = (x23 * x24))
    (ex26 : x26 = (x9 + x25))
    (ex27 : x27 = u1⁻¹)
    (ex28 : x28 = (u0 * x27))
    (ex29 : x29 = x26⁻¹)
    (ex30 : x30 = (x28 * x29))
    (ex31 : x31 = √x30)
    (ex32 : x32 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex36 : x36 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex40 : x40 = ((55:ℤ):ℝ)/((64:ℕ):ℝ))
    (g0 : x9 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x32 + ((0:ℕ):ℝ)/2^0)
    (g2 : x33 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x34 + ((0:ℕ):ℝ)/2^0)
    (g4 : x35 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x40 ≤ x11 + ((737281:ℕ):ℝ)/2^72)
    (g14 : x39 ≤ x26 + ((109329:ℕ):ℝ)/2^68)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x31 ≤ y0 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g0 - ex9
  have h1 : (0:ℝ) ≤ 2 - u0 := by linear_combination g1 + ex32
  have h2 : (0:ℝ) ≤ -3 + u1 := by linear_combination g2 - ex33
  have h3 : (0:ℝ) ≤ 4 - u1 := by linear_combination g3 + ex34
  have h4 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g4 - ex35
  have h8 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex36
  have h10 : x10 = u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination ex10 + (x8)*ex8 + (u2*u4)*ex8
  have h11 : x11 = 1 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination ex11 + ex9 - h10
  have h12 : (0:ℝ) ≤ 664082786653544595457/4722366482869645213696 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination g10 - ex40 + h11
  have h14 : x22 = -u0*u4 + u1*u4 := by linear_combination ex22 + (u4)*ex13
  have h15 : x23 = -u0*u3*u4 + u1*u3*u4 := by linear_combination ex23 + (u3)*h14
  have h16 : x21 = x12^(3:ℕ) := by linear_combination ex21 + (x12)*ex20
  have h17 : x25 = -u0*u3*u4*x24 + u1*u3*u4*x24 := by linear_combination ex25 + (x24)*h15
  have h18 : x26 = 1 - u0*u3*u4*x24 + u1*u3*u4*x24 := by linear_combination ex26 + ex9 + h17
  have h19 : (0:ℝ) ≤ 73786976294838315793/295147905179352825856 - u0*u3*u4*x24 + u1*u3*u4*x24 := by linear_combination g14 - ex39 + h18
  have h21 : x30 = u0*x27*x29 := by linear_combination ex30 + (x29)*ex28
  have h22 : (0:ℝ) < u2 := by linear_combination h4
  have h23 : (0:ℝ) < u4 := by linear_combination h8
  have h25 : (0:ℝ) < 1 - u0*u3*u4*x24 + u1*u3*u4*x24 := by linear_combination h19
  have h26 : (0:ℝ) < x26 := by linear_combination h25 - h18
  have h27 : (1 - u0*u3*u4*x24 + u1*u3*u4*x24)*x29 = 1 := by linear_combination (rcp_rel ex29 h26.ne') + (-x29)*h18
  have h28 : (0:ℝ) < u1 := by linear_combination h2
  have h29 : (u1)*x27 = 1 := by linear_combination (rcp_rel ex27 h28.ne')
  have h30 : (0:ℝ) < 1 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination h12
  have h31 : (0:ℝ) < x11 := by linear_combination h30 - h11
  have h32 : (0:ℝ) < x12 := sqrt_pos' ex12 h31
  have h33 : (0:ℝ) < x20 := by linear_combination (mul_pos h32 h32) - ex20
  have h34 : (0:ℝ) < x21 := by linear_combination (mul_pos h32 h33) - ex21
  have h35 : (0:ℝ) < x12^(3:ℕ) := by linear_combination h34 + h16
  have h36 : (x12^(3:ℕ))*x24 = 1 := by linear_combination (rcp_rel ex24 h34.ne') + (-x24)*h16
  have h37 : x12^(2:ℕ) = 1 - u2^(2:ℕ)*u4^(2:ℕ) := by linear_combination (sqrt_rel ex12 h31.le) + h11
  have h38 : (0:ℝ) ≤ -u0*u3*u4 + u1*u3*u4 + 73786976294838315793/295147905179352825856*x12^(3:ℕ) := by linear_combination (mul_nonneg (pow_pos h35 1).le h19) + ((-u0*u3*u4 + u1*u3*u4)*(x12^(3:ℕ))^(0:ℕ)*(((x12^(3:ℕ))*x24)^(0:ℕ)))*h36
  have h39 : (0:ℝ) ≤ -u0*u3*u4 + u1*u3*u4 - 73786976294838315793/295147905179352825856*u2^(2:ℕ)*u4^(2:ℕ)*x12 + 73786976294838315793/295147905179352825856*x12 := by linear_combination h38 + ((73786976294838315793/295147905179352825856*x12)*(x12^(0:ℕ)*(1 - u2^(2:ℕ)*u4^(2:ℕ))^(0:ℕ)))*h37
  have h43 : (0:ℝ) < u0 := by linear_combination h0
  have h45 : (0:ℝ) < x27 := rcp_pos ex27 h28
  have h46 : (0:ℝ) < x28 := by linear_combination (mul_pos h43 h45) - ex28
  have h47 : (0:ℝ) < x29 := rcp_pos ex29 h26
  have h48 : (0:ℝ) < x30 := by linear_combination (mul_pos h46 h47) - ex30
  have h51 : x31^(2:ℕ) = u0*x27*x29 := by linear_combination (sqrt_rel ex31 h48.le) + h21
  have h53 : (0:ℝ) ≤ 1 := by norm_num
  have h54 : (0:ℝ) ≤ -u0*u1*u3*u4 + u0*u2^(2:ℕ)*u4^(2:ℕ)*x12 - u0*x12 - u1*u2^(2:ℕ)*u4^(2:ℕ)*x12 + u1*x12 + u1^(2:ℕ)*u3*u4 := by linear_combination 54445178707348496679431248551243239571763/147001982509845579421384839314346967302144*(mul_pos (mul_pos (mul_pos h43 (pow_pos h22 2)) (pow_pos h23 2)) h32) + 1/3*(mul_nonneg (mul_pos h28 h32).le h1) + 1180591620717406055632/1992248359960633786371*(mul_nonneg (mul_pos h28 h32).le h12) + (mul_nonneg h28.le h39) + 92556803802497082741953590763103727730381/588007930039382317685539357257387869208576*(mul_nonneg (mul_pos (mul_pos (pow_pos h22 2) (pow_pos h23 2)) h32).le h3) + 1/3*(mul_nonneg (mul_pos h43 h32).le h2) + 92556803802497082741953590763103727730381/147001982509845579421384839314346967302144*(mul_nonneg (mul_pos (mul_pos (pow_pos h22 2) (pow_pos h23 2)) h32).le h0)
  have h55 : (0:ℝ) ≤ -u0*u1*u3*u4 - u0*x12^(3:ℕ) + u1*x12^(3:ℕ) + u1^(2:ℕ)*u3*u4 := by linear_combination h54 + (-((-u0*x12 + u1*x12)*(x12^(0:ℕ)*(1 - u2^(2:ℕ)*u4^(2:ℕ))^(0:ℕ))))*h37
  have h56 : (0:ℝ) ≤ -u0 - u0*u1*u3*u4*x24 + u1 + u1^(2:ℕ)*u3*u4*x24 := nonneg_of_mul (pow_pos h35 1) (by linear_combination h55 + (-((-u0*u1*u3*u4 + u1^(2:ℕ)*u3*u4)*(x12^(3:ℕ))^(0:ℕ)*(((x12^(3:ℕ))*x24)^(0:ℕ))))*h36)
  have h57 : (0:ℝ) ≤ 1 - u0*u3*u4*x24 - u0*x27 + u1*u3*u4*x24 := nonneg_of_mul (pow_pos h28 1) (by linear_combination h56 + (-((-u0)*(u1)^(0:ℕ)*(((u1)*x27)^(0:ℕ))))*h29)
  have h58 : (0:ℝ) ≤ 1 - u0*x27*x29 := nonneg_of_mul (pow_pos h25 1) (by linear_combination h57 + (-((-u0*x27)*(1 - u0*u3*u4*x24 + u1*u3*u4*x24)^(0:ℕ)*(((1 - u0*u3*u4*x24 + u1*u3*u4*x24)*x29)^(0:ℕ))))*h27)
  have h59 : (0:ℝ) ≤ 1 - x31 := by have := add_root (A := 1) (B := -1) (R := u0*x27*x29) h51 h53 (by linear_combination h58); linear_combination this
  have h60 : x31 ≤ y0 := by linear_combination h59 - ey0
  exact h60

/-- ray spread at most one -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 2) ≤ (1:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 39) (g.valR s u 40) (1:ℝ) (Graph.row wf s u 0 8 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 1 9 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 10 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 3 11 (.bin .sub 9 10) rfl rfl) (Graph.row wf s u 4 12 (.una .sqrt 11) rfl rfl) (Graph.row wf s u 5 13 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 12 12) rfl rfl) (Graph.row wf s u 13 21 (.bin .mul 12 20) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 7 13) rfl rfl) (Graph.row wf s u 15 23 (.bin .mul 6 22) rfl rfl) (Graph.row wf s u 16 24 (.una .rcp 21) rfl rfl) (Graph.row wf s u 17 25 (.bin .mul 23 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .add 9 25) rfl rfl) (Graph.row wf s u 19 27 (.una .rcp 4) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 3 27) rfl rfl) (Graph.row wf s u 21 29 (.una .rcp 26) rfl rfl) (Graph.row wf s u 22 30 (.bin .mul 28 29) rfl rfl) (Graph.row wf s u 23 31 (.una .sqrt 30) rfl rfl) (Graph.row wf s u 24 32 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 25 33 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 26 34 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 27 35 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 28 36 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 31 39 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 32 40 (.lit 0x3feb800000000000 (55) 64) rfl rfl) (h.get 0 ⟨.ge, 3, 9⟩ rfl) (h.get 1 ⟨.le, 3, 32⟩ rfl) (h.get 2 ⟨.ge, 4, 33⟩ rfl) (h.get 3 ⟨.le, 4, 34⟩ rfl) (h.get 4 ⟨.ge, 5, 35⟩ rfl) (h.get 8 ⟨.ge, 7, 36⟩ rfl) (h.get 10 ⟨.ge, 11, 40⟩ rfl) (h.get 14 ⟨.ge, 26, 39⟩ rfl) (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 8 35])
def gStep : StepCert := ⟨100, gPlan, [(0, 536479, 69), (1, 609263, 67), (2, 567433, 70)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 737281, 72), (11, 737281, 72), (12, 535545, 71), (13, 535545, 71), (14, 109329, 68), (15, 109329, 68)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (737281, 72), (737281, 72), (535545, 71), (535545, 71), (109329, 68), (109329, 68)], [(536479, 69), (609263, 67), (567433, 70)], [], 1, [(536479, 69), (609263, 67), (567433, 70)], []⟩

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
def stepSource : Source := ⟨3, 5, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .bin .mul 2 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .mul 5 5,
    .bin .sub 6 7,
    .una .sqrt 8,
    .bin .sub 1 0,
    .bin .mul 4 9,
    .bin .mul 5 10,
    .una .rcp 9,
    .bin .mul 12 13,
    .una .rcp 11,
    .bin .mul 10 15,
    .bin .mul 9 9,
    .bin .mul 9 17,
    .bin .mul 4 10,
    .bin .mul 3 19,
    .una .rcp 18,
    .bin .mul 20 21,
    .bin .add 6 22,
    .una .rcp 1,
    .bin .mul 0 24,
    .una .rcp 23,
    .bin .mul 25 26,
    .una .sqrt 27,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4008000000000000 (3) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfb0000000000000 (-1) 16,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x3feb800000000000 (55) 64,
    .lit 0x3fd8000000000000 (3) 8,
    .lit 0x3ff4000000000000 (5) 4],
  [14, 16, 28], [⟨.ge, 0, 6⟩, ⟨.le, 0, 29⟩, ⟨.ge, 1, 30⟩, ⟨.le, 1, 31⟩, ⟨.ge, 2, 32⟩, ⟨.le, 2, 33⟩, ⟨.ge, 3, 34⟩, ⟨.le, 3, 35⟩, ⟨.ge, 4, 33⟩, ⟨.le, 4, 36⟩, ⟨.ge, 8, 37⟩, ⟨.le, 8, 6⟩, ⟨.ge, 11, 38⟩, ⟨.le, 11, 6⟩, ⟨.ge, 23, 36⟩, ⟨.le, 23, 39⟩]⟩
def stepIds : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
