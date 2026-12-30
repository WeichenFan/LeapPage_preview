import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨8, 0, [
    .bin .sub 0 3,
    .bin .sub 1 4,
    .bin .sub 2 5,
    .bin .mul 8 8,
    .bin .mul 9 9,
    .bin .add 11 12,
    .bin .mul 10 10,
    .bin .add 13 14,
    .una .sqrt 15,
    .bin .sub 16 6,
    .bin .sub 17 7,
    .una .rcp 16,
    .bin .mul 8 19,
    .bin .mul 9 19,
    .bin .mul 10 19,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 18 23,
    .bin .add 6 24,
    .bin .mul 20 25,
    .bin .sub 0 26,
    .bin .mul 21 25,
    .bin .sub 1 28,
    .bin .mul 22 25,
    .bin .sub 2 30,
    .lit 0x3ff8000000000000 (3) 2,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ffc000000000000 (7) 4,
    .lit 0x4008000000000000 (3) 1],
  [16, 18, 20, 21, 22, 27, 29, 31], [⟨.ge, 0, 32⟩, ⟨.le, 0, 33⟩, ⟨.ge, 1, 34⟩, ⟨.le, 1, 35⟩, ⟨.ge, 2, 34⟩, ⟨.le, 2, 35⟩, ⟨.ge, 3, 36⟩, ⟨.le, 3, 37⟩, ⟨.ge, 4, 34⟩, ⟨.le, 4, 35⟩, ⟨.ge, 5, 34⟩, ⟨.le, 5, 35⟩, ⟨.ge, 6, 38⟩, ⟨.le, 6, 33⟩, ⟨.ge, 7, 38⟩, ⟨.le, 7, 33⟩, ⟨.ge, 16, 32⟩, ⟨.le, 16, 39⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 94, 168, 33, [
  ⟨none, false, [
    .param32 8 0,
    .param32 7 1,
    .param64 1 2,
    .param64 2 4,
    .param64 3 5,
    .special 9 .ctaid,
    .special 10 .ntid,
    .special 11 .tid,
    .mad32 1 9 10 11,
    .setpR .ge 1 1 8], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 4 1,
    .madw 6 1 64 4,
    .ldF 160 6 0,
    .ldF 161 6 8,
    .ldF 162 6 16,
    .ldF 163 6 24,
    .ldF 164 6 32,
    .ldF 165 6 40,
    .ldF 166 6 48,
    .ldF 167 6 56,
    .setpK .lt 2 7 1,
    .imm32 93 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 93 1,
    .imm32 91 0,
    .movF 152 167,
    .movF 153 166,
    .movF 154 165,
    .movF 155 164,
    .movF 156 163,
    .movF 157 162,
    .movF 158 161,
    .movF 159 160], .next⟩,
  ⟨some 3, true, [
    .bin .sub 41 159 156,
    .bin .sub 44 158 155,
    .bin .sub 47 157 154,
    .bin .mul 50 41 41,
    .bin .mul 53 44 44,
    .bin .add 56 50 53,
    .bin .mul 59 47 47,
    .bin .add 62 56 59,
    .una .sqrt 160 62,
    .bin .sub 67 160 153,
    .bin .sub 161 67 152,
    .una .rcp 73 160,
    .bin .mul 162 41 73,
    .bin .mul 163 44 73,
    .bin .mul 164 47 73,
    .immF 86 4602678819172646912,
    .bin .mul 84 161 86,
    .bin .add 87 153 84,
    .bin .mul 90 162 87,
    .bin .sub 165 159 90,
    .bin .mul 96 163 87,
    .bin .sub 166 158 96,
    .bin .mul 102 164 87,
    .bin .sub 167 157 102,
    .immF 141 4609434218613702656,
    .bit .ge 16 159 141,
    .and32 17 93 16,
    .immF 139 4611686018427387904,
    .bit .le 20 159 139,
    .and32 21 17 20,
    .immF 129 13821547256400052224,
    .bit .ge 24 158 129,
    .and32 25 21 24,
    .immF 131 4598175219545276416,
    .bit .le 28 158 131,
    .and32 29 25 28,
    .bit .ge 32 157 129,
    .and32 33 29 32,
    .bit .le 36 157 131,
    .and32 37 33 36,
    .immF 121 13826050856027422720,
    .bit .ge 40 156 121,
    .and32 41 37 40,
    .immF 123 0,
    .bit .le 44 156 123,
    .and32 45 41 44,
    .bit .ge 48 155 129,
    .and32 49 45 48,
    .bit .le 52 155 131,
    .and32 53 49 52,
    .bit .ge 56 154 129,
    .and32 57 53 56,
    .bit .le 60 154 131,
    .and32 61 57 60,
    .immF 137 4610560118520545280,
    .bit .ge 64 153 137,
    .and32 65 61 64,
    .bit .le 68 153 139,
    .and32 69 65 68,
    .bit .ge 72 152 137,
    .and32 73 69 72,
    .bit .le 76 152 139,
    .and32 77 73 76,
    .bit .ge 80 160 141,
    .and32 81 77 80,
    .immF 143 4613937818241073152,
    .bit .le 84 160 143,
    .and32 93 81 84,
    .add32 91 91 1,
    .setpR .lt 3 91 7,
    .movF 152 167,
    .movF 153 166,
    .movF 154 165,
    .movF 155 164,
    .movF 156 163,
    .movF 157 162,
    .movF 158 161,
    .movF 159 160], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 16 2,
    .madw 18 1 64 16,
    .cvta 20 3,
    .madw 22 1 4 20,
    .stF 18 0 160,
    .stF 18 8 161,
    .stF 18 16 162,
    .stF 18 24 163,
    .stF 18 32 164,
    .stF 18 40 165,
    .stF 18 48 166,
    .stF 18 56 167,
    .st32 22 0 93], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[23, 32, 33, 34, 35, 36, 37, 38, 39],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 0, 24, 25, 26, 27, 28, 29, 30, 31, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 0, 6, 0, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(159, (.val 0)), (156, (.val 3)), (158, (.val 1)), (155, (.val 4)), (157, (.val 2)), (154, (.val 5)), (153, (.val 6)), (152, (.val 7))], [(93, (.flg true 0)), (91, (.ctr 0)), (7, .TT), (1, .env)], [(2, .xO, 0), (3, .flag, 0)]⟩,
  ⟨[(160, (.val 0)), (161, (.val 1)), (162, (.val 2)), (163, (.val 3)), (164, (.val 4)), (165, (.val 5)), (166, (.val 6)), (167, (.val 7))], [(1, .env), (93, (.flg true 0))], [(2, .xO, 0), (3, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (595937, 69), (595937, 69)]

theorem core0 (s0 s1 s2 s3 s4 s5 x8 x9 x10 x11 x12 x13 x14 x15 x16 x32 x37 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex8 : x8 = (s0 - s3))
    (ex9 : x9 = (s1 - s4))
    (ex10 : x10 = (s2 - s5))
    (ex11 : x11 = (x8 * x8))
    (ex12 : x12 = (x9 * x9))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = (x10 * x10))
    (ex15 : x15 = (x13 + x14))
    (ex16 : x16 = √x15)
    (ex32 : x32 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x32 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x16 * x16))
    (ey1 : y1 = (s0 - s3))
    (ey2 : y2 = (s1 - s4))
    (ey3 : y3 = (s2 - s5))
    (ey4 : y4 = (y1 * y1))
    (ey5 : y5 = (y2 * y2))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (y3 * y3))
    (ey8 : y8 = (y6 + y7))
    : y0 = y8 := by
  have h0 : (0:ℝ) ≤ -3/2 + s0 := by linear_combination g0 - ex32
  have h7 : (0:ℝ) ≤ -s3 := by linear_combination g7 + ex37
  have h12 : x11 = -2*s0*s3 + s0^(2:ℕ) + s3^(2:ℕ) := by linear_combination ex11 + (x8)*ex8 + (s0 - s3)*ex8
  have h13 : x12 = -2*s1*s4 + s1^(2:ℕ) + s4^(2:ℕ) := by linear_combination ex12 + (x9)*ex9 + (s1 - s4)*ex9
  have h14 : x13 = -2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) := by linear_combination ex13 + h12 + h13
  have h15 : x14 = -2*s2*s5 + s2^(2:ℕ) + s5^(2:ℕ) := by linear_combination ex14 + (x10)*ex10 + (s2 - s5)*ex10
  have h16 : x15 = -2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) - 2*s2*s5 + s2^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination ex15 + h14 + h15
  have h19 : y4 = -2*s0*s3 + s0^(2:ℕ) + s3^(2:ℕ) := by linear_combination ey4 + (y1)*ey1 + (s0 - s3)*ey1
  have h20 : y5 = -2*s1*s4 + s1^(2:ℕ) + s4^(2:ℕ) := by linear_combination ey5 + (y2)*ey2 + (s1 - s4)*ey2
  have h21 : y6 = -2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) := by linear_combination ey6 + h19 + h20
  have h22 : y7 = -2*s2*s5 + s2^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey7 + (y3)*ey3 + (s2 - s5)*ey3
  have h23 : y8 = -2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) - 2*s2*s5 + s2^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey8 + h21 + h22
  have h24 : (0:ℝ) < s0 := by linear_combination h0
  have h25 : (0:ℝ) < x8 := by linear_combination h24 + h7 - ex8
  have h26 : (0:ℝ) < x11 := by linear_combination (mul_pos h25 h25) - ex11
  have h27 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg x9) - ex12
  have h30 : (0:ℝ) < x13 := by linear_combination h26 + h27 - ex13
  have h31 : (0:ℝ) ≤ x14 := by linear_combination (mul_self_nonneg x10) - ex14
  have h33 : (0:ℝ) < x15 := by linear_combination h30 + h31 - ex15
  have h35 : x16^(2:ℕ) = -2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) - 2*s2*s5 + s2^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination (sqrt_rel ex16 h33.le) + h16
  have h36 : 2*s0*s3 - s0^(2:ℕ) + 2*s1*s4 - s1^(2:ℕ) + 2*s2*s5 - s2^(2:ℕ) - s3^(2:ℕ) - s4^(2:ℕ) - s5^(2:ℕ) + x16^(2:ℕ) = 0 := by linear_combination ((1)*(x16^(0:ℕ)*(-2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) - 2*s2*s5 + s2^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ))^(0:ℕ)))*h35
  have h37 : y0 = y8 := by linear_combination ey0 - h23 + h36
  exact h37

/-- distance square -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) * (n 0)) = (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 5 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 32) (g.valR s u 37) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 1 9 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 2 10 (.bin .sub 2 5) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 10 10) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 13 14) rfl rfl) (Graph.row wf s u 8 16 (.una .sqrt 15) rfl rfl) (Graph.row wf s u 24 32 (.lit 0x3ff8000000000000 (3) 2) rfl rfl) (Graph.row wf s u 29 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 32⟩ rfl) (h.get 7 ⟨.le, 3, 37⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s6 s7 x16 x17 x18 y0 y1 : ℝ)
    (ex17 : x17 = (x16 - s6))
    (ex18 : x18 = (x17 - s7))
    (ey0 : y0 = (s6 + x18))
    (ey1 : y1 = (s7 + y0))
    : y1 = x16 := by
  have h23 : x18 = -s6 - s7 + x16 := by linear_combination ex18 + ex17
  have h24 : y0 = -s7 + x16 := by linear_combination ey0 + h23
  have h25 : y1 = x16 := by linear_combination ey1 + h24
  exact h25

/-- separation relation -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((s 7) + ((s 6) + (n 1))) = (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 6 rfl)]
  exact core1 (g.valR s u 6) (g.valR s u 7) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) _ _ (Graph.row wf s u 9 17 (.bin .sub 16 6) rfl rfl) (Graph.row wf s u 10 18 (.bin .sub 17 7) rfl rfl) rfl rfl

theorem core2 (s0 s3 x8 x9 x10 x11 x12 x13 x14 x15 x16 x19 x20 x32 x37 y0 y1 : ℝ)
    (ex8 : x8 = (s0 - s3))
    (ex11 : x11 = (x8 * x8))
    (ex12 : x12 = (x9 * x9))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = (x10 * x10))
    (ex15 : x15 = (x13 + x14))
    (ex16 : x16 = √x15)
    (ex19 : x19 = x16⁻¹)
    (ex20 : x20 = (x8 * x19))
    (ex32 : x32 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x32 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x16 * x20))
    (ey1 : y1 = (s0 - s3))
    : y0 = y1 := by
  have h0 : (0:ℝ) ≤ -3/2 + s0 := by linear_combination g0 - ex32
  have h7 : (0:ℝ) ≤ -s3 := by linear_combination g7 + ex37
  have h19 : x20 = s0*x19 - s3*x19 := by linear_combination ex20 + (x19)*ex8
  have h20 : y0 = s0*x16*x19 - s3*x16*x19 := by linear_combination ey0 + (x16)*h19
  have h21 : (0:ℝ) < s0 := by linear_combination h0
  have h22 : (0:ℝ) < x8 := by linear_combination h21 + h7 - ex8
  have h23 : (0:ℝ) < x11 := by linear_combination (mul_pos h22 h22) - ex11
  have h24 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg x9) - ex12
  have h27 : (0:ℝ) < x13 := by linear_combination h23 + h24 - ex13
  have h28 : (0:ℝ) ≤ x14 := by linear_combination (mul_self_nonneg x10) - ex14
  have h30 : (0:ℝ) < x15 := by linear_combination h27 + h28 - ex15
  have h33 : (0:ℝ) < x16 := sqrt_pos' ex16 h30
  have h34 : (x16)*x19 = 1 := by linear_combination (rcp_rel ex19 h33.ne')
  have h35 : -s0 + s0*x16*x19 + s3 - s3*x16*x19 = 0 := zero_of_mul (pow_pos h33 1).ne' (by linear_combination ((s0*x16 - s3*x16)*(x16)^(0:ℕ)*(((x16)*x19)^(0:ℕ)))*h34)
  have h36 : y0 = y1 := by linear_combination h20 - ey1 + h35
  exact h36

/-- normal x reconstruction -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 0) * (n 2)) = ((s 0) - (s 3))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 19) (g.valR s u 20) (g.valR s u 32) (g.valR s u 37) _ _ (Graph.row wf s u 0 8 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 10 10) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 13 14) rfl rfl) (Graph.row wf s u 8 16 (.una .sqrt 15) rfl rfl) (Graph.row wf s u 11 19 (.una .rcp 16) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 24 32 (.lit 0x3ff8000000000000 (3) 2) rfl rfl) (Graph.row wf s u 29 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 32⟩ rfl) (h.get 7 ⟨.le, 3, 37⟩ rfl) rfl rfl

theorem core3 (s0 s1 s3 s4 x8 x9 x10 x11 x12 x13 x14 x15 x16 x19 x21 x32 x37 y0 y1 : ℝ)
    (ex8 : x8 = (s0 - s3))
    (ex9 : x9 = (s1 - s4))
    (ex11 : x11 = (x8 * x8))
    (ex12 : x12 = (x9 * x9))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = (x10 * x10))
    (ex15 : x15 = (x13 + x14))
    (ex16 : x16 = √x15)
    (ex19 : x19 = x16⁻¹)
    (ex21 : x21 = (x9 * x19))
    (ex32 : x32 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x32 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x16 * x21))
    (ey1 : y1 = (s1 - s4))
    : y0 = y1 := by
  have h0 : (0:ℝ) ≤ -3/2 + s0 := by linear_combination g0 - ex32
  have h7 : (0:ℝ) ≤ -s3 := by linear_combination g7 + ex37
  have h19 : x21 = s1*x19 - s4*x19 := by linear_combination ex21 + (x19)*ex9
  have h20 : y0 = s1*x16*x19 - s4*x16*x19 := by linear_combination ey0 + (x16)*h19
  have h21 : (0:ℝ) < s0 := by linear_combination h0
  have h22 : (0:ℝ) < x8 := by linear_combination h21 + h7 - ex8
  have h23 : (0:ℝ) < x11 := by linear_combination (mul_pos h22 h22) - ex11
  have h24 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg x9) - ex12
  have h27 : (0:ℝ) < x13 := by linear_combination h23 + h24 - ex13
  have h28 : (0:ℝ) ≤ x14 := by linear_combination (mul_self_nonneg x10) - ex14
  have h30 : (0:ℝ) < x15 := by linear_combination h27 + h28 - ex15
  have h33 : (0:ℝ) < x16 := sqrt_pos' ex16 h30
  have h34 : (x16)*x19 = 1 := by linear_combination (rcp_rel ex19 h33.ne')
  have h35 : -s1 + s1*x16*x19 + s4 - s4*x16*x19 = 0 := zero_of_mul (pow_pos h33 1).ne' (by linear_combination ((s1*x16 - s4*x16)*(x16)^(0:ℕ)*(((x16)*x19)^(0:ℕ)))*h34)
  have h36 : y0 = y1 := by linear_combination h20 - ey1 + h35
  exact h36

/-- normal y reconstruction -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 0) * (n 3)) = ((s 1) - (s 4))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 4 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 19) (g.valR s u 21) (g.valR s u 32) (g.valR s u 37) _ _ (Graph.row wf s u 0 8 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 1 9 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 10 10) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 13 14) rfl rfl) (Graph.row wf s u 8 16 (.una .sqrt 15) rfl rfl) (Graph.row wf s u 11 19 (.una .rcp 16) rfl rfl) (Graph.row wf s u 13 21 (.bin .mul 9 19) rfl rfl) (Graph.row wf s u 24 32 (.lit 0x3ff8000000000000 (3) 2) rfl rfl) (Graph.row wf s u 29 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 32⟩ rfl) (h.get 7 ⟨.le, 3, 37⟩ rfl) rfl rfl

theorem core4 (s0 s2 s3 s5 x8 x9 x10 x11 x12 x13 x14 x15 x16 x19 x22 x32 x37 y0 y1 : ℝ)
    (ex8 : x8 = (s0 - s3))
    (ex10 : x10 = (s2 - s5))
    (ex11 : x11 = (x8 * x8))
    (ex12 : x12 = (x9 * x9))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = (x10 * x10))
    (ex15 : x15 = (x13 + x14))
    (ex16 : x16 = √x15)
    (ex19 : x19 = x16⁻¹)
    (ex22 : x22 = (x10 * x19))
    (ex32 : x32 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x32 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x16 * x22))
    (ey1 : y1 = (s2 - s5))
    : y0 = y1 := by
  have h0 : (0:ℝ) ≤ -3/2 + s0 := by linear_combination g0 - ex32
  have h7 : (0:ℝ) ≤ -s3 := by linear_combination g7 + ex37
  have h19 : x22 = s2*x19 - s5*x19 := by linear_combination ex22 + (x19)*ex10
  have h20 : y0 = s2*x16*x19 - s5*x16*x19 := by linear_combination ey0 + (x16)*h19
  have h21 : (0:ℝ) < s0 := by linear_combination h0
  have h22 : (0:ℝ) < x8 := by linear_combination h21 + h7 - ex8
  have h23 : (0:ℝ) < x11 := by linear_combination (mul_pos h22 h22) - ex11
  have h24 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg x9) - ex12
  have h27 : (0:ℝ) < x13 := by linear_combination h23 + h24 - ex13
  have h28 : (0:ℝ) ≤ x14 := by linear_combination (mul_self_nonneg x10) - ex14
  have h30 : (0:ℝ) < x15 := by linear_combination h27 + h28 - ex15
  have h33 : (0:ℝ) < x16 := sqrt_pos' ex16 h30
  have h34 : (x16)*x19 = 1 := by linear_combination (rcp_rel ex19 h33.ne')
  have h35 : -s2 + s2*x16*x19 + s5 - s5*x16*x19 = 0 := zero_of_mul (pow_pos h33 1).ne' (by linear_combination ((s2*x16 - s5*x16)*(x16)^(0:ℕ)*(((x16)*x19)^(0:ℕ)))*h34)
  have h36 : y0 = y1 := by linear_combination h20 - ey1 + h35
  exact h36

/-- normal z reconstruction -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 0) * (n 4)) = ((s 2) - (s 5))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 5 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 2) (g.valR s u 3) (g.valR s u 5) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 19) (g.valR s u 22) (g.valR s u 32) (g.valR s u 37) _ _ (Graph.row wf s u 0 8 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 2 10 (.bin .sub 2 5) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 10 10) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 13 14) rfl rfl) (Graph.row wf s u 8 16 (.una .sqrt 15) rfl rfl) (Graph.row wf s u 11 19 (.una .rcp 16) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 10 19) rfl rfl) (Graph.row wf s u 24 32 (.lit 0x3ff8000000000000 (3) 2) rfl rfl) (Graph.row wf s u 29 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 32⟩ rfl) (h.get 7 ⟨.le, 3, 37⟩ rfl) rfl rfl

theorem core5 (s0 s1 s2 s3 s4 s5 x8 x9 x10 x11 x12 x13 x14 x15 x16 x19 x20 x21 x22 x32 x37 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex8 : x8 = (s0 - s3))
    (ex9 : x9 = (s1 - s4))
    (ex10 : x10 = (s2 - s5))
    (ex11 : x11 = (x8 * x8))
    (ex12 : x12 = (x9 * x9))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = (x10 * x10))
    (ex15 : x15 = (x13 + x14))
    (ex16 : x16 = √x15)
    (ex19 : x19 = x16⁻¹)
    (ex20 : x20 = (x8 * x19))
    (ex21 : x21 = (x9 * x19))
    (ex22 : x22 = (x10 * x19))
    (ex32 : x32 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x32 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x20 * x20))
    (ey1 : y1 = (x21 * x21))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x22 * x22))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y4 = y5 := by
  have h0 : (0:ℝ) ≤ -3/2 + s0 := by linear_combination g0 - ex32
  have h7 : (0:ℝ) ≤ -s3 := by linear_combination g7 + ex37
  have h12 : x11 = -2*s0*s3 + s0^(2:ℕ) + s3^(2:ℕ) := by linear_combination ex11 + (x8)*ex8 + (s0 - s3)*ex8
  have h13 : x12 = -2*s1*s4 + s1^(2:ℕ) + s4^(2:ℕ) := by linear_combination ex12 + (x9)*ex9 + (s1 - s4)*ex9
  have h14 : x13 = -2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) := by linear_combination ex13 + h12 + h13
  have h15 : x14 = -2*s2*s5 + s2^(2:ℕ) + s5^(2:ℕ) := by linear_combination ex14 + (x10)*ex10 + (s2 - s5)*ex10
  have h16 : x15 = -2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) - 2*s2*s5 + s2^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination ex15 + h14 + h15
  have h19 : x20 = s0*x19 - s3*x19 := by linear_combination ex20 + (x19)*ex8
  have h20 : x21 = s1*x19 - s4*x19 := by linear_combination ex21 + (x19)*ex9
  have h21 : x22 = s2*x19 - s5*x19 := by linear_combination ex22 + (x19)*ex10
  have h22 : y0 = -2*s0*s3*x19^(2:ℕ) + s0^(2:ℕ)*x19^(2:ℕ) + s3^(2:ℕ)*x19^(2:ℕ) := by linear_combination ey0 + (x20)*h19 + (s0*x19 - s3*x19)*h19
  have h23 : y1 = -2*s1*s4*x19^(2:ℕ) + s1^(2:ℕ)*x19^(2:ℕ) + s4^(2:ℕ)*x19^(2:ℕ) := by linear_combination ey1 + (x21)*h20 + (s1*x19 - s4*x19)*h20
  have h24 : y2 = -2*s0*s3*x19^(2:ℕ) + s0^(2:ℕ)*x19^(2:ℕ) - 2*s1*s4*x19^(2:ℕ) + s1^(2:ℕ)*x19^(2:ℕ) + s3^(2:ℕ)*x19^(2:ℕ) + s4^(2:ℕ)*x19^(2:ℕ) := by linear_combination ey2 + h22 + h23
  have h25 : y3 = -2*s2*s5*x19^(2:ℕ) + s2^(2:ℕ)*x19^(2:ℕ) + s5^(2:ℕ)*x19^(2:ℕ) := by linear_combination ey3 + (x22)*h21 + (s2*x19 - s5*x19)*h21
  have h26 : y4 = -2*s0*s3*x19^(2:ℕ) + s0^(2:ℕ)*x19^(2:ℕ) - 2*s1*s4*x19^(2:ℕ) + s1^(2:ℕ)*x19^(2:ℕ) - 2*s2*s5*x19^(2:ℕ) + s2^(2:ℕ)*x19^(2:ℕ) + s3^(2:ℕ)*x19^(2:ℕ) + s4^(2:ℕ)*x19^(2:ℕ) + s5^(2:ℕ)*x19^(2:ℕ) := by linear_combination ey4 + h24 + h25
  have h27 : (0:ℝ) < s0 := by linear_combination h0
  have h28 : (0:ℝ) < x8 := by linear_combination h27 + h7 - ex8
  have h29 : (0:ℝ) < x11 := by linear_combination (mul_pos h28 h28) - ex11
  have h30 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg x9) - ex12
  have h33 : (0:ℝ) < x13 := by linear_combination h29 + h30 - ex13
  have h34 : (0:ℝ) ≤ x14 := by linear_combination (mul_self_nonneg x10) - ex14
  have h36 : (0:ℝ) < x15 := by linear_combination h33 + h34 - ex15
  have h37 : (0:ℝ) < x16 := sqrt_pos' ex16 h36
  have h38 : (x16)*x19 = 1 := by linear_combination (rcp_rel ex19 h37.ne')
  have h40 : x16^(2:ℕ) = -2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) - 2*s2*s5 + s2^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination (sqrt_rel ex16 h36.le) + h16
  have h41 : -2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) - 2*s2*s5 + s2^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ) - x16^(2:ℕ) = 0 := by linear_combination ((-1)*(x16^(0:ℕ)*(-2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) - 2*s2*s5 + s2^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ))^(0:ℕ)))*h40
  have h42 : -1 - 2*s0*s3*x19^(2:ℕ) + s0^(2:ℕ)*x19^(2:ℕ) - 2*s1*s4*x19^(2:ℕ) + s1^(2:ℕ)*x19^(2:ℕ) - 2*s2*s5*x19^(2:ℕ) + s2^(2:ℕ)*x19^(2:ℕ) + s3^(2:ℕ)*x19^(2:ℕ) + s4^(2:ℕ)*x19^(2:ℕ) + s5^(2:ℕ)*x19^(2:ℕ) = 0 := zero_of_mul (pow_pos h37 2).ne' (by linear_combination h41 + ((-2*s0*s3 + s0^(2:ℕ) - 2*s1*s4 + s1^(2:ℕ) - 2*s2*s5 + s2^(2:ℕ) + s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ))*(x16)^(0:ℕ)*(((x16)*x19)^(0:ℕ) + ((x16)*x19)^(1:ℕ)))*h38)
  have h43 : y4 = y5 := by linear_combination h26 - ey5 + h42
  exact h43

/-- normal unit length -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((((n 2) * (n 2)) + ((n 3) * (n 3))) + ((n 4) * (n 4))) = (1:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 32) (g.valR s u 37) _ _ _ _ _ (1:ℝ) (Graph.row wf s u 0 8 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 1 9 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 2 10 (.bin .sub 2 5) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 10 10) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 13 14) rfl rfl) (Graph.row wf s u 8 16 (.una .sqrt 15) rfl rfl) (Graph.row wf s u 11 19 (.una .rcp 16) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 13 21 (.bin .mul 9 19) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 10 19) rfl rfl) (Graph.row wf s u 24 32 (.lit 0x3ff8000000000000 (3) 2) rfl rfl) (Graph.row wf s u 29 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 32⟩ rfl) (h.get 7 ⟨.le, 3, 37⟩ rfl) rfl rfl rfl rfl rfl (by norm_num)

theorem core6 (s0 s3 s6 s7 x8 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 y0 y1 y2 y3 y4 : ℝ)
    (ex8 : x8 = (s0 - s3))
    (ex17 : x17 = (x16 - s6))
    (ex18 : x18 = (x17 - s7))
    (ex20 : x20 = (x8 * x19))
    (ex23 : x23 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (s6 + x24))
    (ex26 : x26 = (x20 * x25))
    (ex27 : x27 = (s0 - x26))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = (x18 * y0))
    (ey2 : y2 = (s6 + y1))
    (ey3 : y3 = (x20 * y2))
    (ey4 : y4 = (x27 + y3))
    : y4 = s0 := by
  have h23 : x20 = s0*x19 - s3*x19 := by linear_combination ex20 + (x19)*ex8
  have h24 : x18 = -s6 - s7 + x16 := by linear_combination ex18 + ex17
  have h25 : x24 = -1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ex24 + (x23)*h24 + (-s6 - s7 + x16)*ex23
  have h26 : x25 = 1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ex25 + h25
  have h27 : x26 = 1/2*s0*s6*x19 - 1/2*s0*s7*x19 + 1/2*s0*x16*x19 - 1/2*s3*s6*x19 + 1/2*s3*s7*x19 - 1/2*s3*x16*x19 := by linear_combination ex26 + (x25)*h23 + (s0*x19 - s3*x19)*h26
  have h28 : x27 = s0 - 1/2*s0*s6*x19 + 1/2*s0*s7*x19 - 1/2*s0*x16*x19 + 1/2*s3*s6*x19 - 1/2*s3*s7*x19 + 1/2*s3*x16*x19 := by linear_combination ex27 - h27
  have h29 : y1 = -1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ey1 + (y0)*h24 + (-s6 - s7 + x16)*ey0
  have h30 : y2 = 1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ey2 + h29
  have h31 : y3 = 1/2*s0*s6*x19 - 1/2*s0*s7*x19 + 1/2*s0*x16*x19 - 1/2*s3*s6*x19 + 1/2*s3*s7*x19 - 1/2*s3*x16*x19 := by linear_combination ey3 + (y2)*h23 + (s0*x19 - s3*x19)*h30
  have h32 : y4 = s0 := by linear_combination ey4 + h28 + h31
  exact h32

/-- contact point x reconstruction -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((n 5) + ((n 2) * ((s 6) + ((n 1) * (1/2:ℝ))))) = (s 0)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 0 rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 3) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (1/2:ℝ) _ _ _ _ (Graph.row wf s u 0 8 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 16 6) rfl rfl) (Graph.row wf s u 10 18 (.bin .sub 17 7) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 15 23 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 16 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 17 25 (.bin .add 6 24) rfl rfl) (Graph.row wf s u 18 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 19 27 (.bin .sub 0 26) rfl rfl) (by norm_num) rfl rfl rfl rfl

theorem core7 (s1 s4 s6 s7 x9 x16 x17 x18 x19 x21 x23 x24 x25 x28 x29 y0 y1 y2 y3 y4 : ℝ)
    (ex9 : x9 = (s1 - s4))
    (ex17 : x17 = (x16 - s6))
    (ex18 : x18 = (x17 - s7))
    (ex21 : x21 = (x9 * x19))
    (ex23 : x23 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (s6 + x24))
    (ex28 : x28 = (x21 * x25))
    (ex29 : x29 = (s1 - x28))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = (x18 * y0))
    (ey2 : y2 = (s6 + y1))
    (ey3 : y3 = (x21 * y2))
    (ey4 : y4 = (x29 + y3))
    : y4 = s1 := by
  have h23 : x21 = s1*x19 - s4*x19 := by linear_combination ex21 + (x19)*ex9
  have h24 : x18 = -s6 - s7 + x16 := by linear_combination ex18 + ex17
  have h25 : x24 = -1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ex24 + (x23)*h24 + (-s6 - s7 + x16)*ex23
  have h26 : x25 = 1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ex25 + h25
  have h27 : x28 = 1/2*s1*s6*x19 - 1/2*s1*s7*x19 + 1/2*s1*x16*x19 - 1/2*s4*s6*x19 + 1/2*s4*s7*x19 - 1/2*s4*x16*x19 := by linear_combination ex28 + (x25)*h23 + (s1*x19 - s4*x19)*h26
  have h28 : x29 = s1 - 1/2*s1*s6*x19 + 1/2*s1*s7*x19 - 1/2*s1*x16*x19 + 1/2*s4*s6*x19 - 1/2*s4*s7*x19 + 1/2*s4*x16*x19 := by linear_combination ex29 - h27
  have h29 : y1 = -1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ey1 + (y0)*h24 + (-s6 - s7 + x16)*ey0
  have h30 : y2 = 1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ey2 + h29
  have h31 : y3 = 1/2*s1*s6*x19 - 1/2*s1*s7*x19 + 1/2*s1*x16*x19 - 1/2*s4*s6*x19 + 1/2*s4*s7*x19 - 1/2*s4*x16*x19 := by linear_combination ey3 + (y2)*h23 + (s1*x19 - s4*x19)*h30
  have h32 : y4 = s1 := by linear_combination ey4 + h28 + h31
  exact h32

/-- contact point y reconstruction -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((n 6) + ((n 3) * ((s 6) + ((n 1) * (1/2:ℝ))))) = (s 1)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core7 (g.valR s u 1) (g.valR s u 4) (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 21) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (g.valR s u 29) (1/2:ℝ) _ _ _ _ (Graph.row wf s u 1 9 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 16 6) rfl rfl) (Graph.row wf s u 10 18 (.bin .sub 17 7) rfl rfl) (Graph.row wf s u 13 21 (.bin .mul 9 19) rfl rfl) (Graph.row wf s u 15 23 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 16 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 17 25 (.bin .add 6 24) rfl rfl) (Graph.row wf s u 20 28 (.bin .mul 21 25) rfl rfl) (Graph.row wf s u 21 29 (.bin .sub 1 28) rfl rfl) (by norm_num) rfl rfl rfl rfl

theorem core8 (s2 s5 s6 s7 x10 x16 x17 x18 x19 x22 x23 x24 x25 x30 x31 y0 y1 y2 y3 y4 : ℝ)
    (ex10 : x10 = (s2 - s5))
    (ex17 : x17 = (x16 - s6))
    (ex18 : x18 = (x17 - s7))
    (ex22 : x22 = (x10 * x19))
    (ex23 : x23 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (s6 + x24))
    (ex30 : x30 = (x22 * x25))
    (ex31 : x31 = (s2 - x30))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = (x18 * y0))
    (ey2 : y2 = (s6 + y1))
    (ey3 : y3 = (x22 * y2))
    (ey4 : y4 = (x31 + y3))
    : y4 = s2 := by
  have h23 : x22 = s2*x19 - s5*x19 := by linear_combination ex22 + (x19)*ex10
  have h24 : x18 = -s6 - s7 + x16 := by linear_combination ex18 + ex17
  have h25 : x24 = -1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ex24 + (x23)*h24 + (-s6 - s7 + x16)*ex23
  have h26 : x25 = 1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ex25 + h25
  have h27 : x30 = 1/2*s2*s6*x19 - 1/2*s2*s7*x19 + 1/2*s2*x16*x19 - 1/2*s5*s6*x19 + 1/2*s5*s7*x19 - 1/2*s5*x16*x19 := by linear_combination ex30 + (x25)*h23 + (s2*x19 - s5*x19)*h26
  have h28 : x31 = s2 - 1/2*s2*s6*x19 + 1/2*s2*s7*x19 - 1/2*s2*x16*x19 + 1/2*s5*s6*x19 - 1/2*s5*s7*x19 + 1/2*s5*x16*x19 := by linear_combination ex31 - h27
  have h29 : y1 = -1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ey1 + (y0)*h24 + (-s6 - s7 + x16)*ey0
  have h30 : y2 = 1/2*s6 - 1/2*s7 + 1/2*x16 := by linear_combination ey2 + h29
  have h31 : y3 = 1/2*s2*s6*x19 - 1/2*s2*s7*x19 + 1/2*s2*x16*x19 - 1/2*s5*s6*x19 + 1/2*s5*s7*x19 - 1/2*s5*x16*x19 := by linear_combination ey3 + (y2)*h23 + (s2*x19 - s5*x19)*h30
  have h32 : y4 = s2 := by linear_combination ey4 + h28 + h31
  exact h32

/-- contact point z reconstruction -/
def Fact8 (s u n : Nat → ℝ) : Prop := ((n 7) + ((n 4) * ((s 6) + ((n 1) * (1/2:ℝ))))) = (s 2)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core8 (g.valR s u 2) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 10) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 30) (g.valR s u 31) (1/2:ℝ) _ _ _ _ (Graph.row wf s u 2 10 (.bin .sub 2 5) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 16 6) rfl rfl) (Graph.row wf s u 10 18 (.bin .sub 17 7) rfl rfl) (Graph.row wf s u 14 22 (.bin .mul 10 19) rfl rfl) (Graph.row wf s u 15 23 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 16 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 17 25 (.bin .add 6 24) rfl rfl) (Graph.row wf s u 22 30 (.bin .mul 22 25) rfl rfl) (Graph.row wf s u 23 31 (.bin .sub 2 30) rfl rfl) (by norm_num) rfl rfl rfl rfl

theorem core9 (s0 s3 s6 s7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x32 x37 x38 x39 y0 : ℝ)
    (ex8 : x8 = (s0 - s3))
    (ex11 : x11 = (x8 * x8))
    (ex12 : x12 = (x9 * x9))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = (x10 * x10))
    (ex15 : x15 = (x13 + x14))
    (ex16 : x16 = √x15)
    (ex17 : x17 = (x16 - s6))
    (ex18 : x18 = (x17 - s7))
    (ex32 : x32 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = ((7:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex39 : x39 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x32 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g12 : x38 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x38 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (g17 : x16 ≤ x39 + ((595937:ℕ):ℝ)/2^69)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : x18 < y0 := by
  have h0 : (0:ℝ) ≤ -3/2 + s0 := by linear_combination g0 - ex32
  have h7 : (0:ℝ) ≤ -s3 := by linear_combination g7 + ex37
  have h12 : (0:ℝ) ≤ -7/4 + s6 := by linear_combination g12 - ex38
  have h14 : (0:ℝ) ≤ -7/4 + s7 := by linear_combination g14 - ex38
  have h22 : (0:ℝ) ≤ 1770887431076117551073/590295810358705651712 - x16 := by linear_combination g17 + ex39
  have h23 : x18 = -s6 - s7 + x16 := by linear_combination ex18 + ex17
  have h24 : (0:ℝ) < s0 := by linear_combination h0
  have h25 : (0:ℝ) < x8 := by linear_combination h24 + h7 - ex8
  have h26 : (0:ℝ) < x11 := by linear_combination (mul_pos h25 h25) - ex11
  have h27 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg x9) - ex12
  have h30 : (0:ℝ) < x13 := by linear_combination h26 + h27 - ex13
  have h31 : (0:ℝ) ≤ x14 := by linear_combination (mul_self_nonneg x10) - ex14
  have h33 : (0:ℝ) < x15 := by linear_combination h30 + h31 - ex15
  have h34 : (0:ℝ) < x16 := sqrt_pos' ex16 h33
  have h37 : (0:ℝ) < s6 := by linear_combination h12
  have h38 : (0:ℝ) < s7 := by linear_combination h14
  have h39 : (0:ℝ) < s6 + s7 - x16 := by linear_combination 295147905179352229919/1033017668127734890496*h37 + 2951479051793530642308/12396212017532822857511*(mul_nonneg h34.le h12) + 590295810358705651712/1770887431076117551073*(mul_nonneg h34.le h14) + 2951479051793530642308/12396212017532822857511*(mul_nonneg h37.le h22) + 590295810358705651712/1770887431076117551073*(mul_nonneg h38.le h22)
  have h40 : x18 < y0 := by linear_combination h39 + h23 - ey0
  exact h40

/-- pair is active -/
def Fact9 (s u n : Nat → ℝ) : Prop := (n 1) < (0:ℝ)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  exact core9 (g.valR s u 0) (g.valR s u 3) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 32) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (0:ℝ) (Graph.row wf s u 0 8 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 10 10) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 13 14) rfl rfl) (Graph.row wf s u 8 16 (.una .sqrt 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .sub 16 6) rfl rfl) (Graph.row wf s u 10 18 (.bin .sub 17 7) rfl rfl) (Graph.row wf s u 24 32 (.lit 0x3ff8000000000000 (3) 2) rfl rfl) (Graph.row wf s u 29 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 30 38 (.lit 0x3ffc000000000000 (7) 4) rfl rfl) (Graph.row wf s u 31 39 (.lit 0x4008000000000000 (3) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 32⟩ rfl) (h.get 7 ⟨.le, 3, 37⟩ rfl) (h.get 12 ⟨.ge, 6, 38⟩ rfl) (h.get 14 ⟨.ge, 7, 38⟩ rfl) (h.get 17 ⟨.le, 16, 39⟩ rfl) (by norm_num)

theorem core10 (s0 s3 x8 x9 x10 x11 x12 x13 x14 x15 x16 x19 x20 x32 x37 y0 : ℝ)
    (ex8 : x8 = (s0 - s3))
    (ex11 : x11 = (x8 * x8))
    (ex12 : x12 = (x9 * x9))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = (x10 * x10))
    (ex15 : x15 = (x13 + x14))
    (ex16 : x16 = √x15)
    (ex19 : x19 = x16⁻¹)
    (ex20 : x20 = (x8 * x19))
    (ex32 : x32 = ((3:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex37 : x37 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x32 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x20 := by
  have h0 : (0:ℝ) ≤ -3/2 + s0 := by linear_combination g0 - ex32
  have h7 : (0:ℝ) ≤ -s3 := by linear_combination g7 + ex37
  have h19 : x20 = s0*x19 - s3*x19 := by linear_combination ex20 + (x19)*ex8
  have h20 : (0:ℝ) < s0 := by linear_combination h0
  have h21 : (0:ℝ) < x8 := by linear_combination h20 + h7 - ex8
  have h22 : (0:ℝ) < x11 := by linear_combination (mul_pos h21 h21) - ex11
  have h23 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg x9) - ex12
  have h26 : (0:ℝ) < x13 := by linear_combination h22 + h23 - ex13
  have h27 : (0:ℝ) ≤ x14 := by linear_combination (mul_self_nonneg x10) - ex14
  have h29 : (0:ℝ) < x15 := by linear_combination h26 + h27 - ex15
  have h30 : (0:ℝ) < x16 := sqrt_pos' ex16 h29
  have h31 : (0:ℝ) < x19 := rcp_pos ex19 h30
  have h32 : (0:ℝ) ≤ s0*x19 - s3*x19 := by linear_combination (mul_pos h20 h31) + (mul_nonneg h7 h31.le)
  have h33 : y0 ≤ x20 := by linear_combination h32 + ey0 - h19
  exact h33

/-- normal points from B toward A in x -/
def Fact10 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 2)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  exact core10 (g.valR s u 0) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 19) (g.valR s u 20) (g.valR s u 32) (g.valR s u 37) (0:ℝ) (Graph.row wf s u 0 8 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 10 10) rfl rfl) (Graph.row wf s u 7 15 (.bin .add 13 14) rfl rfl) (Graph.row wf s u 8 16 (.una .sqrt 15) rfl rfl) (Graph.row wf s u 11 19 (.una .rcp 16) rfl rfl) (Graph.row wf s u 12 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 24 32 (.lit 0x3ff8000000000000 (3) 2) rfl rfl) (Graph.row wf s u 29 37 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 32⟩ rfl) (h.get 7 ⟨.le, 3, 37⟩ rfl) (by norm_num)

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
    Fact10 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 8 32])
def gStep : StepCert := ⟨100, gPlan, [(0, 595937, 69), (1, 203839, 67), (2, 354987, 68), (3, 567979, 71), (4, 567979, 71), (5, 147895, 65), (6, 1002113, 70), (7, 1002113, 70)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 595937, 69), (17, 595937, 69)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (595937, 69), (595937, 69)], [(595937, 69), (203839, 67), (354987, 68), (567979, 71), (567979, 71), (147895, 65), (1002113, 70), (1002113, 70)], [], 1, [(595937, 69), (203839, 67), (354987, 68), (567979, 71), (567979, 71), (147895, 65), (1002113, 70), (1002113, 70)], []⟩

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
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .bin .sub 0 3,
    .bin .sub 1 4,
    .bin .sub 2 5,
    .bin .mul 8 8,
    .bin .mul 9 9,
    .bin .add 11 12,
    .bin .mul 10 10,
    .bin .add 13 14,
    .una .sqrt 15,
    .una .rcp 16,
    .bin .mul 8 17,
    .bin .mul 9 17,
    .bin .mul 10 17,
    .bin .sub 16 6,
    .bin .sub 21 7,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 22 23,
    .bin .add 6 24,
    .bin .mul 18 25,
    .bin .sub 0 26,
    .bin .mul 19 25,
    .bin .sub 1 28,
    .bin .mul 20 25,
    .bin .sub 2 30,
    .lit 0x3ff8000000000000 (3) 2,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ffc000000000000 (7) 4,
    .lit 0x4008000000000000 (3) 1],
  [16, 22, 18, 19, 20, 27, 29, 31], [⟨.ge, 0, 32⟩, ⟨.le, 0, 33⟩, ⟨.ge, 1, 34⟩, ⟨.le, 1, 35⟩, ⟨.ge, 2, 34⟩, ⟨.le, 2, 35⟩, ⟨.ge, 3, 36⟩, ⟨.le, 3, 37⟩, ⟨.ge, 4, 34⟩, ⟨.le, 4, 35⟩, ⟨.ge, 5, 34⟩, ⟨.le, 5, 35⟩, ⟨.ge, 6, 38⟩, ⟨.le, 6, 33⟩, ⟨.ge, 7, 38⟩, ⟨.le, 7, 33⟩, ⟨.ge, 16, 32⟩, ⟨.le, 16, 39⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 17, 18, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
