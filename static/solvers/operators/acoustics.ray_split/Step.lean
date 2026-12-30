import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 2, [
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 0 1,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 4 5,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .min 6 7,
    .bin .mul 0 8,
    .bin .mul 8 8,
    .bin .mul 3 10,
    .una .rcp 1,
    .bin .mul 11 12,
    .bin .sub 9 13,
    .bin .max 14 5,
    .bin .add 4 7,
    .bin .max 16 5,
    .bin .min 17 7,
    .bin .mul 0 18,
    .bin .sub 18 7,
    .bin .mul 20 20,
    .bin .mul 3 21,
    .bin .mul 12 22,
    .bin .sub 19 23,
    .bin .sub 24 0,
    .bin .max 25 5,
    .bin .add 0 26,
    .bin .sub 27 15,
    .lit 0xbfe8000000000000 (-3) 4,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x4000000000000000 (2) 1],
  [28], [⟨.ge, 0, 29⟩, ⟨.le, 0, 30⟩, ⟨.ge, 1, 31⟩, ⟨.le, 1, 32⟩, ⟨.ge, 2, 7⟩, ⟨.le, 2, 33⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 51, 93, 26, [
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
    .madw 7 1 8 5,
    .ldF 92 7 0,
    .cvta 10 2,
    .madw 12 1 16 10,
    .ldF 8 12 0,
    .ldF 9 12 8,
    .una .rcp 10 8,
    .immF 13 4589168020290535424,
    .bit .ge 15 8 13,
    .imm32 50 1,
    .and32 16 50 15,
    .immF 15 4598175219545276416,
    .bit .le 19 8 15,
    .and32 20 16 19,
    .immF 17 4607182418800017408,
    .bit .ge 23 9 17,
    .and32 24 20 23,
    .immF 19 4611686018427387904,
    .bit .le 27 9 19,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 50 1,
    .imm32 48 0,
    .movF 91 92], .next⟩,
  ⟨some 3, true, [
    .and32 34 50 28,
    .bin .mul 20 91 8,
    .immF 79 0,
    .bin .max 23 20 79,
    .immF 61 4607182418800017408,
    .bin .min 26 23 61,
    .bin .mul 29 91 26,
    .bin .mul 32 26 26,
    .immF 66 4602678819172646912,
    .bin .mul 35 66 32,
    .bin .mul 38 35 10,
    .bin .sub 41 29 38,
    .bin .max 44 41 79,
    .bin .add 47 20 61,
    .bin .max 50 47 79,
    .bin .min 53 50 61,
    .bin .mul 56 91 53,
    .bin .sub 59 53 61,
    .bin .mul 62 59 59,
    .bin .mul 65 66 62,
    .bin .mul 68 10 65,
    .bin .sub 71 56 68,
    .bin .sub 74 71 91,
    .bin .max 77 74 79,
    .bin .add 80 91 77,
    .bin .sub 92 80 44,
    .immF 87 13828302655841107968,
    .bit .ge 37 91 87,
    .and32 38 34 37,
    .immF 89 4604930618986332160,
    .bit .le 41 91 89,
    .and32 50 38 41,
    .add32 48 48 1,
    .setpR .lt 3 48 8,
    .movF 91 92], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 16 3,
    .madw 18 1 8 16,
    .cvta 20 4,
    .madw 22 1 4 20,
    .stF 18 0 92,
    .st32 22 0 50], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 5, 7, 12, 29, 30, 31, 32, 33],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 12, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0],
  [0, 0, 0],
  [0, 4, 0, 6, 0, 8, 9, 10, 0, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(91, (.val 0)), (8, (.val 1)), (10, (.val 12))], [(50, (.flg true 0)), (28, (.flg false 60)), (48, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(92, (.val 0))], [(1, .env), (50, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 x30 x31 x32 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 : ℝ)
    (ex30 : x30 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex32 : x32 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g1 : s0 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g2 : x31 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x32 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = (s0 * u0))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (max y1 y2))
    (ey4 : y4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (min y3 y4))
    (ey6 : y6 = (s0 * y5))
    (ey7 : y7 = (y5 * y5))
    (ey8 : y8 = (y0 * y7))
    (ey9 : y9 = u0⁻¹)
    (ey10 : y10 = (y8 * y9))
    (ey11 : y11 = (y6 - y10))
    (ey12 : y12 = (max y11 y2))
    (ey13 : y13 = (u0 * y0))
    (ey14 : y14 = (max s0 y2))
    (ey15 : y15 = (y14 * y14))
    (ey16 : y16 = (y13 * y15))
    : y12 = y16 := by
  rcases lt_or_ge s0 y2 with c0 | c0
  · have h0 : (0:ℝ) < -s0 := by linear_combination c0 + ey2
    have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
    have h5 : (0:ℝ) < u0 := by linear_combination h3
    have h6 : (0:ℝ) ≤ -s0*u0 := by linear_combination (mul_pos h0 h5)
    have h7 : y1 ≤ y2 := by linear_combination h6 + ey1 - ey2
    have h8 : y3 = 0 := by linear_combination (max_no ey3 h7) + ey2
    have h9 : (0:ℝ) ≤ 1 := by norm_num
    have h10 : y3 ≤ y4 := by linear_combination h9 + h8 - ey4
    have h11 : y5 = 0 := by linear_combination (min_no ey5 h10) + h8
    have h12 : y6 = 0 := by linear_combination ey6 + (s0)*h11
    have h13 : y7 = 0 := by linear_combination ey7 + (y5)*h11 + (0)*h11
    have h14 : y8 = 0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h13
    have h15 : y10 = 0 := by linear_combination ey10 + (y9)*h14
    have h16 : y11 = 0 := by linear_combination ey11 + h12 - h15
    have h17 : (0:ℝ) ≤ 0 := by norm_num
    have h18 : y11 ≤ y2 := by linear_combination h17 + h16 - ey2
    have h19 : y12 = 0 := by linear_combination (max_no ey12 h18) + ey2
    have h20 : y13 = 1/2*u0 := by linear_combination ey13 + (u0)*ey0
    have h21 : y14 = 0 := by linear_combination (max_no ey14 c0.le) + ey2
    have h22 : y15 = 0 := by linear_combination ey15 + (y14)*h21 + (0)*h21
    have h23 : y16 = 0 := by linear_combination ey16 + (y15)*h20 + (1/2*u0)*h22
    have h24 : y12 = y16 := by linear_combination h19 - h23
    exact h24
  · have h0 : (0:ℝ) ≤ s0 := by linear_combination c0 - ey2
    have h2 : (0:ℝ) ≤ 3/4 - s0 := by linear_combination g1 + ex30
    have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
    have h4 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
    have h5 : (0:ℝ) < u0 := by linear_combination h3
    have h6 : (0:ℝ) ≤ s0*u0 := by linear_combination (mul_nonneg h0 h5.le)
    have h7 : y2 ≤ y1 := by linear_combination h6 + ey2 - ey1
    have h8 : y3 = s0*u0 := by linear_combination (max_yes ey3 h7) + ey1
    have h9 : (0:ℝ) ≤ 1 - s0*u0 := by linear_combination 1/4*h2 + (mul_nonneg h0 h4)
    have h10 : y3 ≤ y4 := by linear_combination h9 + h8 - ey4
    have h11 : y5 = s0*u0 := by linear_combination (min_no ey5 h10) + h8
    have h12 : y6 = s0^(2:ℕ)*u0 := by linear_combination ey6 + (s0)*h11
    have h13 : y7 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey7 + (y5)*h11 + (s0*u0)*h11
    have h14 : y8 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey8 + (y7)*ey0 + (1/2)*h13
    have h15 : y10 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y9 := by linear_combination ey10 + (y9)*h14
    have h16 : y11 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y9 := by linear_combination ey11 + h12 - h15
    have h18 : (u0)*y9 = 1 := by linear_combination (rcp_rel ey9 h5.ne')
    have h19 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) (pow_pos h5 2).le)
    have h20 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y9 := nonneg_of_mul (pow_pos h5 1) (by linear_combination h19 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*y9)^(0:ℕ))))*h18)
    have h21 : y2 ≤ y11 := by linear_combination h20 + ey2 - h16
    have h22 : y13 = 1/2*u0 := by linear_combination ey13 + (u0)*ey0
    have h23 : y15 = s0^(2:ℕ) := by linear_combination ey15 + (y14)*(max_yes ey14 c0) + (s0)*(max_yes ey14 c0)
    have h24 : y12 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y9 := by linear_combination (max_yes ey12 h21) + h16
    have h25 : y16 = 1/2*s0^(2:ℕ)*u0 := by linear_combination ey16 + (y15)*h22 + (1/2*u0)*h23
    have h26 : u0 - u0^(2:ℕ)*y9 = 0 := zero_of_mul (pow_pos h5 1).ne' (by linear_combination ((-u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*y9)^(0:ℕ)))*h18)
    have h27 : 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y9 = 0 := by linear_combination (1/2*s0^(2:ℕ))*h26
    have h28 : y12 = y16 := by linear_combination h24 - h25 + h27
    exact h28

/-- left edge gain -/
def Fact0 (s u n : Nat → ℝ) : Prop := (max (((s 0) * (min (max ((s 0) * (u 0)) (0:ℝ)) (1:ℝ))) - (((1/2:ℝ) * ((min (max ((s 0) * (u 0)) (0:ℝ)) (1:ℝ)) * (min (max ((s 0) * (u 0)) (0:ℝ)) (1:ℝ)))) * (u 0)⁻¹)) (0:ℝ)) = (((u 0) * (1/2:ℝ)) * ((max (s 0) (0:ℝ)) * (max (s 0) (0:ℝ))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (1/2:ℝ) _ (0:ℝ) _ (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 27 30 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 28 31 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 29 32 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 1 ⟨.le, 0, 30⟩ rfl) (h.get 2 ⟨.ge, 1, 31⟩ rfl) (h.get 3 ⟨.le, 1, 32⟩ rfl) (by norm_num) rfl (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 u0 x29 x31 x32 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (ex29 : x29 = ((-3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex32 : x32 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x29 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x31 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x32 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = (s0 * u0))
    (ey2 : y2 = u0⁻¹)
    (ey3 : y3 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y1 + y3))
    (ey5 : y5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (max y4 y5))
    (ey7 : y7 = (min y6 y3))
    (ey8 : y8 = (s0 * y7))
    (ey9 : y9 = (y7 - y3))
    (ey10 : y10 = (y9 * y9))
    (ey11 : y11 = (y0 * y10))
    (ey12 : y12 = (y2 * y11))
    (ey13 : y13 = (y8 - y12))
    (ey14 : y14 = (y13 - s0))
    (ey15 : y15 = (max y14 y5))
    (ey16 : y16 = (s0 + y15))
    (ey17 : y17 = (y16 - s0))
    (ey18 : y18 = (u0 * y0))
    (ey19 : y19 = (-s0))
    (ey20 : y20 = (max y19 y5))
    (ey21 : y21 = (y20 * y20))
    (ey22 : y22 = (y18 * y21))
    : y17 = y22 := by
  rcases lt_or_ge y19 y5 with c0 | c0
  · rcases lt_or_ge y6 y3 with c1 | c1
    · have h0 : (0:ℝ) ≤ 3/4 + s0 := by linear_combination g0 - ex29
      have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
      have h3 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
      have h4 : y4 = 1 + s0*u0 := by linear_combination ey4 + ey1 + ey3
      have h5 : (0:ℝ) < u0 := by linear_combination h2
      have h6 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination 3/4*h3 + (mul_nonneg h5.le h0)
      have h7 : y5 ≤ y4 := by linear_combination h6 + ey5 - h4
      have h8 : y6 = 1 + s0*u0 := by linear_combination (max_yes ey6 h7) + h4
      have h9 : (0:ℝ) < -s0*u0 := by linear_combination c1 - h8 + ey3
      have h10 : y7 = 1 + s0*u0 := by linear_combination (min_no ey7 c1.le) + h8
      have h11 : y8 = s0 + s0^(2:ℕ)*u0 := by linear_combination ey8 + (s0)*h10
      have h12 : y9 = s0*u0 := by linear_combination ey9 + h10 - ey3
      have h13 : y10 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey10 + (y9)*h12 + (s0*u0)*h12
      have h14 : y11 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey11 + (y10)*ey0 + (1/2)*h13
      have h15 : y12 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination ey12 + (y2)*h14
      have h16 : y13 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination ey13 + h11 - h15
      have h17 : y14 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination ey14 + h16
      have h18 : (u0)*y2 = 1 := by linear_combination (rcp_rel ey2 h5.ne')
      have h20 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) (pow_pos h5 2).le)
      have h21 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := nonneg_of_mul (pow_pos h5 1) (by linear_combination h20 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*y2)^(0:ℕ))))*h18)
      have h22 : y5 ≤ y14 := by linear_combination h21 + ey5 - h17
      have h23 : (0:ℝ) < s0 := by linear_combination c0 - ey19 + ey5
      have h24 : y15 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination (max_yes ey15 h22) + h17
      have h25 : y16 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination ey16 + h24
      have h26 : y17 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination ey17 + h25
      have h27 : y18 = 1/2*u0 := by linear_combination ey18 + (u0)*ey0
      have h28 : y20 = 0 := by linear_combination (max_no ey20 c0.le) + ey5
      have h29 : y21 = 0 := by linear_combination ey21 + (y20)*h28 + (0)*h28
      have h30 : y22 = 0 := by linear_combination ey22 + (y21)*h27 + (1/2*u0)*h29
      have h31 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_pos (mul_pos h23 h5) h9)
      have h32 : (0:ℝ) ≤ -s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := nonneg_of_mul (pow_pos h5 1) (by linear_combination h31 + (-((1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*y2)^(0:ℕ))))*h18)
      have h33 : y17 ≤ y22 := by linear_combination h32 + h26 - h30
      have h34 : y22 ≤ y17 := by linear_combination h21 + h30 - h26
      exact (le_antisymm h33 h34)
    · have h10 : y7 = 1 := by linear_combination (min_yes ey7 c1) + ey3
      have h11 : y8 = s0 := by linear_combination ey8 + (s0)*h10
      have h12 : y9 = 0 := by linear_combination ey9 + h10 - ey3
      have h13 : y10 = 0 := by linear_combination ey10 + (y9)*h12 + (0)*h12
      have h14 : y11 = 0 := by linear_combination ey11 + (y10)*ey0 + (1/2)*h13
      have h15 : y12 = 0 := by linear_combination ey12 + (y2)*h14
      have h16 : y13 = s0 := by linear_combination ey13 + h11 - h15
      have h17 : y14 = 0 := by linear_combination ey14 + h16
      have h18 : (0:ℝ) ≤ 0 := by norm_num
      have h19 : y14 ≤ y5 := by linear_combination h18 + h17 - ey5
      have h21 : y15 = 0 := by linear_combination (max_no ey15 h19) + ey5
      have h22 : y16 = s0 := by linear_combination ey16 + h21
      have h23 : y17 = 0 := by linear_combination ey17 + h22
      have h24 : y18 = 1/2*u0 := by linear_combination ey18 + (u0)*ey0
      have h25 : y20 = 0 := by linear_combination (max_no ey20 c0.le) + ey5
      have h26 : y21 = 0 := by linear_combination ey21 + (y20)*h25 + (0)*h25
      have h27 : y22 = 0 := by linear_combination ey22 + (y21)*h24 + (1/2*u0)*h26
      have h28 : y17 = y22 := by linear_combination h23 - h27
      exact h28
  · rcases lt_or_ge y6 y3 with c1 | c1
    · have h0 : (0:ℝ) ≤ 3/4 + s0 := by linear_combination g0 - ex29
      have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
      have h3 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
      have h4 : y4 = 1 + s0*u0 := by linear_combination ey4 + ey1 + ey3
      have h5 : (0:ℝ) < u0 := by linear_combination h2
      have h6 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination 3/4*h3 + (mul_nonneg h5.le h0)
      have h7 : y5 ≤ y4 := by linear_combination h6 + ey5 - h4
      have h8 : y6 = 1 + s0*u0 := by linear_combination (max_yes ey6 h7) + h4
      have h10 : y7 = 1 + s0*u0 := by linear_combination (min_no ey7 c1.le) + h8
      have h11 : y8 = s0 + s0^(2:ℕ)*u0 := by linear_combination ey8 + (s0)*h10
      have h12 : y9 = s0*u0 := by linear_combination ey9 + h10 - ey3
      have h13 : y10 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey10 + (y9)*h12 + (s0*u0)*h12
      have h14 : y11 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey11 + (y10)*ey0 + (1/2)*h13
      have h15 : y12 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination ey12 + (y2)*h14
      have h16 : y13 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination ey13 + h11 - h15
      have h17 : y14 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination ey14 + h16
      have h19 : (u0)*y2 = 1 := by linear_combination (rcp_rel ey2 h5.ne')
      have h20 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) (pow_pos h5 2).le)
      have h21 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := nonneg_of_mul (pow_pos h5 1) (by linear_combination h20 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*y2)^(0:ℕ))))*h19)
      have h22 : y5 ≤ y14 := by linear_combination h21 + ey5 - h17
      have h24 : y18 = 1/2*u0 := by linear_combination ey18 + (u0)*ey0
      have h25 : y20 = -s0 := by linear_combination (max_yes ey20 c0) + ey19
      have h26 : y21 = s0^(2:ℕ) := by linear_combination ey21 + (y20)*h25 + (-s0)*h25
      have h27 : y15 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination (max_yes ey15 h22) + h17
      have h28 : y16 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination ey16 + h27
      have h29 : y17 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 := by linear_combination ey17 + h28
      have h30 : y22 = 1/2*s0^(2:ℕ)*u0 := by linear_combination ey22 + (y21)*h24 + (1/2*u0)*h26
      have h31 : u0 - u0^(2:ℕ)*y2 = 0 := zero_of_mul (pow_pos h5 1).ne' (by linear_combination ((-u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*y2)^(0:ℕ)))*h19)
      have h32 : 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*y2 = 0 := by linear_combination (1/2*s0^(2:ℕ))*h31
      have h33 : y17 = y22 := by linear_combination h29 - h30 + h32
      exact h33
    · have h0 : (0:ℝ) ≤ 3/4 + s0 := by linear_combination g0 - ex29
      have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
      have h3 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
      have h4 : y4 = 1 + s0*u0 := by linear_combination ey4 + ey1 + ey3
      have h5 : (0:ℝ) < u0 := by linear_combination h2
      have h6 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination 3/4*h3 + (mul_nonneg h5.le h0)
      have h7 : y5 ≤ y4 := by linear_combination h6 + ey5 - h4
      have h8 : y6 = 1 + s0*u0 := by linear_combination (max_yes ey6 h7) + h4
      have h9 : (0:ℝ) ≤ s0*u0 := by linear_combination c1 - ey3 + h8
      have h10 : y7 = 1 := by linear_combination (min_yes ey7 c1) + ey3
      have h11 : y8 = s0 := by linear_combination ey8 + (s0)*h10
      have h12 : y9 = 0 := by linear_combination ey9 + h10 - ey3
      have h13 : y10 = 0 := by linear_combination ey10 + (y9)*h12 + (0)*h12
      have h14 : y11 = 0 := by linear_combination ey11 + (y10)*ey0 + (1/2)*h13
      have h15 : y12 = 0 := by linear_combination ey12 + (y2)*h14
      have h16 : y13 = s0 := by linear_combination ey13 + h11 - h15
      have h17 : y14 = 0 := by linear_combination ey14 + h16
      have h18 : (0:ℝ) ≤ 0 := by norm_num
      have h19 : y14 ≤ y5 := by linear_combination h18 + h17 - ey5
      have h20 : (0:ℝ) ≤ -s0 := by linear_combination c0 - ey5 + ey19
      have h21 : y15 = 0 := by linear_combination (max_no ey15 h19) + ey5
      have h22 : y16 = s0 := by linear_combination ey16 + h21
      have h23 : y17 = 0 := by linear_combination ey17 + h22
      have h24 : y18 = 1/2*u0 := by linear_combination ey18 + (u0)*ey0
      have h25 : y20 = -s0 := by linear_combination (max_yes ey20 c0) + ey19
      have h26 : y21 = s0^(2:ℕ) := by linear_combination ey21 + (y20)*h25 + (-s0)*h25
      have h27 : y22 = 1/2*s0^(2:ℕ)*u0 := by linear_combination ey22 + (y21)*h24 + (1/2*u0)*h26
      have h28 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0 := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) h5.le)
      have h29 : y17 ≤ y22 := by linear_combination h28 + h23 - h27
      have h30 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*u0 := by linear_combination 1/2*(mul_nonneg h20 h9)
      have h31 : y22 ≤ y17 := by linear_combination h30 + h27 - h23
      exact (le_antisymm h29 h31)

/-- right edge gain -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((s 0) + (max ((((s 0) * (min (max (((s 0) * (u 0)) + (1:ℝ)) (0:ℝ)) (1:ℝ))) - ((u 0)⁻¹ * ((1/2:ℝ) * (((min (max (((s 0) * (u 0)) + (1:ℝ)) (0:ℝ)) (1:ℝ)) - (1:ℝ)) * ((min (max (((s 0) * (u 0)) + (1:ℝ)) (0:ℝ)) (1:ℝ)) - (1:ℝ)))))) - (s 0)) (0:ℝ))) - (s 0)) = (((u 0) * (1/2:ℝ)) * ((max (-(s 0)) (0:ℝ)) * (max (-(s 0)) (0:ℝ))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 29) (g.valR s u 31) (g.valR s u 32) (1/2:ℝ) _ _ (1:ℝ) _ (0:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 26 29 (.lit 0xbfe8000000000000 (-3) 4) rfl rfl) (Graph.row wf s u 28 31 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 29 32 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 29⟩ rfl) (h.get 2 ⟨.ge, 1, 31⟩ rfl) (h.get 3 ⟨.le, 1, 32⟩ rfl) (by norm_num) rfl rfl (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s0 u0 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex3 : x3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex4 : x4 = (s0 * u0))
    (ex5 : x5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (max x4 x5))
    (ex7 : x7 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8 : x8 = (min x6 x7))
    (ex9 : x9 = (s0 * x8))
    (ex10 : x10 = (x8 * x8))
    (ex11 : x11 = (x3 * x10))
    (ex12 : x12 = u0⁻¹)
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x9 - x13))
    (ex15 : x15 = (max x14 x5))
    (ex16 : x16 = (x4 + x7))
    (ex17 : x17 = (max x16 x5))
    (ex18 : x18 = (min x17 x7))
    (ex19 : x19 = (s0 * x18))
    (ex20 : x20 = (x18 - x7))
    (ex21 : x21 = (x20 * x20))
    (ex22 : x22 = (x3 * x21))
    (ex23 : x23 = (x12 * x22))
    (ex24 : x24 = (x19 - x23))
    (ex25 : x25 = (x24 - s0))
    (ex26 : x26 = (max x25 x5))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (x27 - x15))
    (ex29 : x29 = ((-3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex30 : x30 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex32 : x32 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x29 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g2 : x31 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x32 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - x28))
    (ey1 : y1 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey2 : y2 = |s0|)
    (ey3 : y3 = (u0 * y1))
    (ey4 : y4 = (s0 * y3))
    (ey5 : y5 = (y2 * y4))
    : y0 = y5 := by
  rcases lt_or_ge s0 0 with c0 | c0
  · have h0 : (0:ℝ) < -s0 := by linear_combination c0
    have h1 : (0:ℝ) ≤ 3/4 + s0 := by linear_combination g0 - ex29
    have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
    have h4 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
    have h5 : (0:ℝ) < u0 := by linear_combination h3
    have h6 : (0:ℝ) ≤ -s0*u0 := by linear_combination (mul_pos h0 h5)
    have h7 : x4 ≤ x5 := by linear_combination h6 + ex4 - ex5
    have h8 : x6 = 0 := by linear_combination (max_no ex6 h7) + ex5
    have h9 : (0:ℝ) ≤ 1 := by norm_num
    have h10 : x6 ≤ x7 := by linear_combination h9 + h8 - ex7
    have h11 : x8 = 0 := by linear_combination (min_no ex8 h10) + h8
    have h12 : x9 = 0 := by linear_combination ex9 + (s0)*h11
    have h13 : x10 = 0 := by linear_combination ex10 + (x8)*h11 + (0)*h11
    have h14 : x11 = 0 := by linear_combination ex11 + (x10)*ex3 + (1/2)*h13
    have h15 : x13 = 0 := by linear_combination ex13 + (x12)*h14
    have h16 : x14 = 0 := by linear_combination ex14 + h12 - h15
    have h17 : (0:ℝ) ≤ 0 := by norm_num
    have h18 : x14 ≤ x5 := by linear_combination h17 + h16 - ex5
    have h19 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
    have h20 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination 1/4*h1 + (mul_nonneg h0.le h4)
    have h21 : x5 ≤ x16 := by linear_combination h20 + ex5 - h19
    have h22 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h21) + h19
    have h23 : x17 ≤ x7 := by linear_combination h6 + h22 - ex7
    have h24 : x18 = 1 + s0*u0 := by linear_combination (min_no ex18 h23) + h22
    have h25 : x19 = s0 + s0^(2:ℕ)*u0 := by linear_combination ex19 + (s0)*h24
    have h26 : x20 = s0*u0 := by linear_combination ex20 + h24 - ex7
    have h27 : x21 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex21 + (x20)*h26 + (s0*u0)*h26
    have h28 : x22 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex22 + (x21)*ex3 + (1/2)*h27
    have h29 : x23 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex23 + (x12)*h28
    have h30 : x24 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex24 + h25 - h29
    have h31 : x25 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex25 + h30
    have h33 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h5.ne')
    have h34 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_pos (pow_pos h0 2) (pow_pos h5 2))
    have h35 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h5 1) (by linear_combination h34 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h33)
    have h36 : x5 ≤ x25 := by linear_combination h35 + ex5 - h31
    have h37 : y3 = 1/2*u0 := by linear_combination ey3 + (u0)*ey1
    have h38 : y4 = 1/2*s0*u0 := by linear_combination ey4 + (s0)*h37
    have h39 : x15 = 0 := by linear_combination (max_no ex15 h18) + ex5
    have h40 : x26 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (max_yes ex26 h36) + h31
    have h41 : x27 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex27 + h40
    have h42 : x28 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex28 + h41 - h39
    have h43 : y0 = -s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ey0 - h42
    have h44 : y5 = -1/2*s0^(2:ℕ)*u0 := by linear_combination ey5 + (y4)*(abs_no ey2 c0.le) + (-s0)*h38
    have h45 : u0 - u0^(2:ℕ)*x12 = 0 := zero_of_mul (pow_pos h5 1).ne' (by linear_combination ((-u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ)))*h33)
    have h46 : -1/2*s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 = 0 := by linear_combination (-1/2*s0^(2:ℕ))*h45
    have h47 : y0 = y5 := by linear_combination h43 - h44 + h46
    exact h47
  · have h0 : (0:ℝ) ≤ s0 := by linear_combination c0
    have h2 : (0:ℝ) ≤ 3/4 - s0 := by linear_combination g1 + ex30
    have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
    have h4 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
    have h5 : (0:ℝ) < u0 := by linear_combination h3
    have h6 : (0:ℝ) ≤ s0*u0 := by linear_combination (mul_nonneg h0 h5.le)
    have h7 : x5 ≤ x4 := by linear_combination h6 + ex5 - ex4
    have h8 : x6 = s0*u0 := by linear_combination (max_yes ex6 h7) + ex4
    have h9 : (0:ℝ) ≤ 1 - s0*u0 := by linear_combination 1/4*h2 + (mul_nonneg h0 h4)
    have h10 : x6 ≤ x7 := by linear_combination h9 + h8 - ex7
    have h11 : x8 = s0*u0 := by linear_combination (min_no ex8 h10) + h8
    have h12 : x9 = s0^(2:ℕ)*u0 := by linear_combination ex9 + (s0)*h11
    have h13 : x10 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex10 + (x8)*h11 + (s0*u0)*h11
    have h14 : x11 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex11 + (x10)*ex3 + (1/2)*h13
    have h15 : x13 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex13 + (x12)*h14
    have h16 : x14 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex14 + h12 - h15
    have h18 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h5.ne')
    have h19 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) (pow_pos h5 2).le)
    have h20 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h5 1) (by linear_combination h19 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h18)
    have h21 : x5 ≤ x14 := by linear_combination h20 + ex5 - h16
    have h22 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
    have h23 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination (mul_nonneg h0 h5.le)
    have h24 : x5 ≤ x16 := by linear_combination h23 + ex5 - h22
    have h25 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h24) + h22
    have h26 : x7 ≤ x17 := by linear_combination h6 + ex7 - h25
    have h27 : x18 = 1 := by linear_combination (min_yes ex18 h26) + ex7
    have h28 : x19 = s0 := by linear_combination ex19 + (s0)*h27
    have h29 : x20 = 0 := by linear_combination ex20 + h27 - ex7
    have h30 : x21 = 0 := by linear_combination ex21 + (x20)*h29 + (0)*h29
    have h31 : x22 = 0 := by linear_combination ex22 + (x21)*ex3 + (1/2)*h30
    have h32 : x23 = 0 := by linear_combination ex23 + (x12)*h31
    have h33 : x24 = s0 := by linear_combination ex24 + h28 - h32
    have h34 : x25 = 0 := by linear_combination ex25 + h33
    have h35 : (0:ℝ) ≤ 0 := by norm_num
    have h36 : x25 ≤ x5 := by linear_combination h35 + h34 - ex5
    have h37 : x26 = 0 := by linear_combination (max_no ex26 h36) + ex5
    have h38 : x27 = s0 := by linear_combination ex27 + h37
    have h39 : x15 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (max_yes ex15 h21) + h16
    have h40 : x28 = s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex28 + h38 - h39
    have h41 : y3 = 1/2*u0 := by linear_combination ey3 + (u0)*ey1
    have h42 : y4 = 1/2*s0*u0 := by linear_combination ey4 + (s0)*h41
    have h43 : y0 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ey0 - h40
    have h44 : y5 = 1/2*s0^(2:ℕ)*u0 := by linear_combination ey5 + (y4)*(abs_yes ey2 c0) + (s0)*h42
    have h45 : u0 - u0^(2:ℕ)*x12 = 0 := zero_of_mul (pow_pos h5 1).ne' (by linear_combination ((-u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ)))*h18)
    have h46 : 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 = 0 := by linear_combination (1/2*s0^(2:ℕ))*h45
    have h47 : y0 = y5 := by linear_combination h43 - h44 + h46
    exact h47

/-- signed pressure balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((s 0) - (n 0)) = (|(s 0)| * ((s 0) * ((u 0) * (1/2:ℝ))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) _ (1/2:ℝ) _ _ _ _ (Graph.row wf s u 0 3 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 0 1) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 6 (.bin .max 4 5) rfl rfl) (Graph.row wf s u 4 7 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 5 8 (.bin .min 6 7) rfl rfl) (Graph.row wf s u 6 9 (.bin .mul 0 8) rfl rfl) (Graph.row wf s u 7 10 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 8 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 9 12 (.una .rcp 1) rfl rfl) (Graph.row wf s u 10 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 11 14 (.bin .sub 9 13) rfl rfl) (Graph.row wf s u 12 15 (.bin .max 14 5) rfl rfl) (Graph.row wf s u 13 16 (.bin .add 4 7) rfl rfl) (Graph.row wf s u 14 17 (.bin .max 16 5) rfl rfl) (Graph.row wf s u 15 18 (.bin .min 17 7) rfl rfl) (Graph.row wf s u 16 19 (.bin .mul 0 18) rfl rfl) (Graph.row wf s u 17 20 (.bin .sub 18 7) rfl rfl) (Graph.row wf s u 18 21 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 19 22 (.bin .mul 3 21) rfl rfl) (Graph.row wf s u 20 23 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 21 24 (.bin .sub 19 23) rfl rfl) (Graph.row wf s u 22 25 (.bin .sub 24 0) rfl rfl) (Graph.row wf s u 23 26 (.bin .max 25 5) rfl rfl) (Graph.row wf s u 24 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 25 28 (.bin .sub 27 15) rfl rfl) (Graph.row wf s u 26 29 (.lit 0xbfe8000000000000 (-3) 4) rfl rfl) (Graph.row wf s u 27 30 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 28 31 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 29 32 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 29⟩ rfl) (h.get 1 ⟨.le, 0, 30⟩ rfl) (h.get 2 ⟨.ge, 1, 31⟩ rfl) (h.get 3 ⟨.le, 1, 32⟩ rfl) rfl (by norm_num) rfl rfl rfl rfl

theorem core3 (s0 u0 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex3 : x3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex4 : x4 = (s0 * u0))
    (ex5 : x5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (max x4 x5))
    (ex7 : x7 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8 : x8 = (min x6 x7))
    (ex9 : x9 = (s0 * x8))
    (ex10 : x10 = (x8 * x8))
    (ex11 : x11 = (x3 * x10))
    (ex12 : x12 = u0⁻¹)
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x9 - x13))
    (ex15 : x15 = (max x14 x5))
    (ex16 : x16 = (x4 + x7))
    (ex17 : x17 = (max x16 x5))
    (ex18 : x18 = (min x17 x7))
    (ex19 : x19 = (s0 * x18))
    (ex20 : x20 = (x18 - x7))
    (ex21 : x21 = (x20 * x20))
    (ex22 : x22 = (x3 * x21))
    (ex23 : x23 = (x12 * x22))
    (ex24 : x24 = (x19 - x23))
    (ex25 : x25 = (x24 - s0))
    (ex26 : x26 = (max x25 x5))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (x27 - x15))
    (ex29 : x29 = ((-3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex30 : x30 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex32 : x32 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x29 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g2 : x31 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x32 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = |s0|)
    (ey1 : y1 = |x28|)
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey4 : y4 = (u0 * y3))
    (ey5 : y5 = (s0 * s0))
    (ey6 : y6 = (y4 * y5))
    : y2 = y6 := by
  rcases lt_or_ge x17 x7 with c0 | c0
  · rcases lt_or_ge x4 x5 with c1 | c1
    · rcases lt_or_ge x28 0 with c2 | c2
      · rcases lt_or_ge s0 0 with c3 | c3
        · have h0 : (0:ℝ) < -s0 := by linear_combination c3
          have h1 : (0:ℝ) ≤ 3/4 + s0 := by linear_combination g0 - ex29
          have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
          have h4 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
          have h6 : x6 = 0 := by linear_combination (max_no ex6 c1.le) + ex5
          have h7 : (0:ℝ) ≤ 1 := by norm_num
          have h8 : x6 ≤ x7 := by linear_combination h7 + h6 - ex7
          have h9 : x8 = 0 := by linear_combination (min_no ex8 h8) + h6
          have h10 : x9 = 0 := by linear_combination ex9 + (s0)*h9
          have h11 : x10 = 0 := by linear_combination ex10 + (x8)*h9 + (0)*h9
          have h12 : x11 = 0 := by linear_combination ex11 + (x10)*ex3 + (1/2)*h11
          have h13 : x13 = 0 := by linear_combination ex13 + (x12)*h12
          have h14 : x14 = 0 := by linear_combination ex14 + h10 - h13
          have h15 : (0:ℝ) ≤ 0 := by norm_num
          have h16 : x14 ≤ x5 := by linear_combination h15 + h14 - ex5
          have h17 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
          have h18 : (0:ℝ) < u0 := by linear_combination h3
          have h19 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination 1/4*h1 + (mul_nonneg h0.le h4)
          have h20 : x5 ≤ x16 := by linear_combination h19 + ex5 - h17
          have h21 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h20) + h17
          have h22 : x18 = 1 + s0*u0 := by linear_combination (min_no ex18 c0.le) + h21
          have h23 : x19 = s0 + s0^(2:ℕ)*u0 := by linear_combination ex19 + (s0)*h22
          have h24 : x20 = s0*u0 := by linear_combination ex20 + h22 - ex7
          have h25 : x21 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex21 + (x20)*h24 + (s0*u0)*h24
          have h26 : x22 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex22 + (x21)*ex3 + (1/2)*h25
          have h27 : x23 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex23 + (x12)*h26
          have h28 : x24 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex24 + h23 - h27
          have h29 : x25 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex25 + h28
          have h31 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h18.ne')
          have h32 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_pos (pow_pos h0 2) (pow_pos h18 2))
          have h33 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h18 1) (by linear_combination h32 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h31)
          have h34 : x5 ≤ x25 := by linear_combination h33 + ex5 - h29
          have h35 : x26 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (max_yes ex26 h34) + h29
          have h36 : x27 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex27 + h35
          have h37 : x15 = 0 := by linear_combination (max_no ex15 h16) + ex5
          have h38 : x28 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex28 + h36 - h37
          have h40 : y1 = -s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (abs_no ey1 c2.le) - h38
          have h41 : y4 = 1/2*u0 := by linear_combination ey4 + (u0)*ey3
          have h42 : y2 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ey2 + (abs_no ey0 c3.le) - h40
          have h43 : y6 = 1/2*s0^(2:ℕ)*u0 := by linear_combination ey6 + (y5)*h41 + (1/2*u0)*ey5
          have h44 : u0 - u0^(2:ℕ)*x12 = 0 := zero_of_mul (pow_pos h18 1).ne' (by linear_combination ((-u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ)))*h31)
          have h45 : 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 = 0 := by linear_combination (1/2*s0^(2:ℕ))*h44
          have h46 : y2 = y6 := by linear_combination h42 - h43 + h45
          exact h46
        · have h0 : (0:ℝ) ≤ s0 := by linear_combination c3
          have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
          have h5 : (0:ℝ) < -s0*u0 := by linear_combination c1 - ex4 + ex5
          have h6 : x6 = 0 := by linear_combination (max_no ex6 c1.le) + ex5
          have h7 : (0:ℝ) ≤ 1 := by norm_num
          have h8 : x6 ≤ x7 := by linear_combination h7 + h6 - ex7
          have h9 : x8 = 0 := by linear_combination (min_no ex8 h8) + h6
          have h10 : x9 = 0 := by linear_combination ex9 + (s0)*h9
          have h11 : x10 = 0 := by linear_combination ex10 + (x8)*h9 + (0)*h9
          have h12 : x11 = 0 := by linear_combination ex11 + (x10)*ex3 + (1/2)*h11
          have h13 : x13 = 0 := by linear_combination ex13 + (x12)*h12
          have h14 : x14 = 0 := by linear_combination ex14 + h10 - h13
          have h15 : (0:ℝ) ≤ 0 := by norm_num
          have h16 : x14 ≤ x5 := by linear_combination h15 + h14 - ex5
          have h17 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
          have h18 : (0:ℝ) < u0 := by linear_combination h3
          have h19 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination (mul_nonneg h0 h18.le)
          have h20 : x5 ≤ x16 := by linear_combination h19 + ex5 - h17
          have h21 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h20) + h17
          have h22 : x18 = 1 + s0*u0 := by linear_combination (min_no ex18 c0.le) + h21
          have h23 : x19 = s0 + s0^(2:ℕ)*u0 := by linear_combination ex19 + (s0)*h22
          have h24 : x20 = s0*u0 := by linear_combination ex20 + h22 - ex7
          have h25 : x21 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex21 + (x20)*h24 + (s0*u0)*h24
          have h26 : x22 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex22 + (x21)*ex3 + (1/2)*h25
          have h27 : x23 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex23 + (x12)*h26
          have h28 : x24 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex24 + h23 - h27
          have h29 : x25 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex25 + h28
          have h30 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h18.ne')
          have h31 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (mul_nonneg h0 h18.le) h5.le)
          have h32 : (0:ℝ) ≤ -s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h18 1) (by linear_combination h31 + (-((1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h30)
          have h33 : x25 ≤ x5 := by linear_combination h32 + h29 - ex5
          have h34 : x26 = 0 := by linear_combination (max_no ex26 h33) + ex5
          have h35 : x27 = s0 := by linear_combination ex27 + h34
          have h36 : x15 = 0 := by linear_combination (max_no ex15 h16) + ex5
          have h37 : x28 = s0 := by linear_combination ex28 + h35 - h36
          have h38 : (0:ℝ) < -s0 := by linear_combination c2 - h37
          exact (lt_irrefl (0:ℝ) (by linear_combination h0 + h38)).elim
      · rcases lt_or_ge s0 0 with c3 | c3
        · have h0 : (0:ℝ) < -s0 := by linear_combination c3
          have h1 : (0:ℝ) ≤ 3/4 + s0 := by linear_combination g0 - ex29
          have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
          have h4 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
          have h6 : x6 = 0 := by linear_combination (max_no ex6 c1.le) + ex5
          have h7 : (0:ℝ) ≤ 1 := by norm_num
          have h8 : x6 ≤ x7 := by linear_combination h7 + h6 - ex7
          have h9 : x8 = 0 := by linear_combination (min_no ex8 h8) + h6
          have h10 : x9 = 0 := by linear_combination ex9 + (s0)*h9
          have h11 : x10 = 0 := by linear_combination ex10 + (x8)*h9 + (0)*h9
          have h12 : x11 = 0 := by linear_combination ex11 + (x10)*ex3 + (1/2)*h11
          have h13 : x13 = 0 := by linear_combination ex13 + (x12)*h12
          have h14 : x14 = 0 := by linear_combination ex14 + h10 - h13
          have h15 : (0:ℝ) ≤ 0 := by norm_num
          have h16 : x14 ≤ x5 := by linear_combination h15 + h14 - ex5
          have h17 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
          have h18 : (0:ℝ) < u0 := by linear_combination h3
          have h19 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination 1/4*h1 + (mul_nonneg h0.le h4)
          have h20 : x5 ≤ x16 := by linear_combination h19 + ex5 - h17
          have h21 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h20) + h17
          have h22 : x18 = 1 + s0*u0 := by linear_combination (min_no ex18 c0.le) + h21
          have h23 : x19 = s0 + s0^(2:ℕ)*u0 := by linear_combination ex19 + (s0)*h22
          have h24 : x20 = s0*u0 := by linear_combination ex20 + h22 - ex7
          have h25 : x21 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex21 + (x20)*h24 + (s0*u0)*h24
          have h26 : x22 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex22 + (x21)*ex3 + (1/2)*h25
          have h27 : x23 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex23 + (x12)*h26
          have h28 : x24 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex24 + h23 - h27
          have h29 : x25 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex25 + h28
          have h30 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h18.ne')
          have h32 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_pos (pow_pos h0 2) (pow_pos h18 2))
          have h33 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h18 1) (by linear_combination h32 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h30)
          have h34 : x5 ≤ x25 := by linear_combination h33 + ex5 - h29
          have h35 : x26 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (max_yes ex26 h34) + h29
          have h36 : x27 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex27 + h35
          have h37 : x15 = 0 := by linear_combination (max_no ex15 h16) + ex5
          have h38 : x28 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex28 + h36 - h37
          have h41 : (0:ℝ) ≤ 1 + 1/2*s0*u0 := by linear_combination 1/8*h1 + 1/2*(mul_nonneg h0.le h4)
          have h42 : (0:ℝ) ≤ -s0*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination (mul_nonneg (mul_pos h0 h18).le h41)
          have h43 : (0:ℝ) ≤ -s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h18 1) (by linear_combination h42 + (-((1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h30)
          have h44 : x28 ≤ 0 := by linear_combination h43 + h38
          have h45 : y1 = -s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (abs_no ey1 h44) - h38
          have h46 : y4 = 1/2*u0 := by linear_combination ey4 + (u0)*ey3
          have h47 : y2 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ey2 + (abs_no ey0 c3.le) - h45
          have h48 : y6 = 1/2*s0^(2:ℕ)*u0 := by linear_combination ey6 + (y5)*h46 + (1/2*u0)*ey5
          have h49 : u0 - u0^(2:ℕ)*x12 = 0 := zero_of_mul (pow_pos h18 1).ne' (by linear_combination ((-u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ)))*h30)
          have h50 : 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 = 0 := by linear_combination (1/2*s0^(2:ℕ))*h49
          have h51 : y2 = y6 := by linear_combination h47 - h48 + h50
          exact h51
        · have h0 : (0:ℝ) ≤ s0 := by linear_combination c3
          have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
          have h5 : (0:ℝ) < -s0*u0 := by linear_combination c1 - ex4 + ex5
          have h6 : x6 = 0 := by linear_combination (max_no ex6 c1.le) + ex5
          have h7 : (0:ℝ) ≤ 1 := by norm_num
          have h8 : x6 ≤ x7 := by linear_combination h7 + h6 - ex7
          have h9 : x8 = 0 := by linear_combination (min_no ex8 h8) + h6
          have h10 : x9 = 0 := by linear_combination ex9 + (s0)*h9
          have h11 : x10 = 0 := by linear_combination ex10 + (x8)*h9 + (0)*h9
          have h12 : x11 = 0 := by linear_combination ex11 + (x10)*ex3 + (1/2)*h11
          have h13 : x13 = 0 := by linear_combination ex13 + (x12)*h12
          have h14 : x14 = 0 := by linear_combination ex14 + h10 - h13
          have h15 : (0:ℝ) ≤ 0 := by norm_num
          have h16 : x14 ≤ x5 := by linear_combination h15 + h14 - ex5
          have h17 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
          have h18 : (0:ℝ) < u0 := by linear_combination h3
          have h19 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination (mul_nonneg h0 h18.le)
          have h20 : x5 ≤ x16 := by linear_combination h19 + ex5 - h17
          have h21 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h20) + h17
          have h22 : x18 = 1 + s0*u0 := by linear_combination (min_no ex18 c0.le) + h21
          have h23 : x19 = s0 + s0^(2:ℕ)*u0 := by linear_combination ex19 + (s0)*h22
          have h24 : x20 = s0*u0 := by linear_combination ex20 + h22 - ex7
          have h25 : x21 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex21 + (x20)*h24 + (s0*u0)*h24
          have h26 : x22 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex22 + (x21)*ex3 + (1/2)*h25
          have h27 : x23 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex23 + (x12)*h26
          have h28 : x24 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex24 + h23 - h27
          have h29 : x25 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex25 + h28
          have h30 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h18.ne')
          have h31 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (mul_nonneg h0 h18.le) h5.le)
          have h32 : (0:ℝ) ≤ -s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h18 1) (by linear_combination h31 + (-((1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h30)
          have h33 : x25 ≤ x5 := by linear_combination h32 + h29 - ex5
          have h34 : x26 = 0 := by linear_combination (max_no ex26 h33) + ex5
          have h35 : x27 = s0 := by linear_combination ex27 + h34
          have h36 : x15 = 0 := by linear_combination (max_no ex15 h16) + ex5
          have h37 : x28 = s0 := by linear_combination ex28 + h35 - h36
          have h38 : y1 = s0 := by linear_combination (abs_yes ey1 c2) + h37
          have h39 : y2 = 0 := by linear_combination ey2 + (abs_yes ey0 c3) - h38
          have h40 : y4 = 1/2*u0 := by linear_combination ey4 + (u0)*ey3
          have h41 : y6 = 1/2*s0^(2:ℕ)*u0 := by linear_combination ey6 + (y5)*h40 + (1/2*u0)*ey5
          have h42 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0 := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) h18.le)
          have h43 : y2 ≤ y6 := by linear_combination h42 + h39 - h41
          have h44 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*u0 := by linear_combination 1/2*(mul_nonneg h0 h5.le)
          have h45 : y6 ≤ y2 := by linear_combination h44 + h41 - h39
          exact (le_antisymm h43 h45)
    · have h4 : (0:ℝ) ≤ s0*u0 := by linear_combination c1 - ex5 + ex4
      have h20 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
      have h21 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination h4
      have h22 : x5 ≤ x16 := by linear_combination h21 + ex5 - h20
      have h23 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h22) + h20
      have h24 : (0:ℝ) < -s0*u0 := by linear_combination c0 - h23 + ex7
      exact (lt_irrefl (0:ℝ) (by linear_combination h4 + h24)).elim
  · rcases lt_or_ge x4 x5 with c1 | c1
    · have h0 : (0:ℝ) ≤ 3/4 + s0 := by linear_combination g0 - ex29
      have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
      have h3 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
      have h4 : (0:ℝ) < -s0*u0 := by linear_combination c1 - ex4 + ex5
      have h16 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
      have h17 : (0:ℝ) < u0 := by linear_combination h2
      have h18 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination 3/4*h3 + (mul_nonneg h17.le h0)
      have h19 : x5 ≤ x16 := by linear_combination h18 + ex5 - h16
      have h20 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h19) + h16
      have h21 : (0:ℝ) ≤ s0*u0 := by linear_combination c0 - ex7 + h20
      exact (lt_irrefl (0:ℝ) (by linear_combination h4 + h21)).elim
    · rcases lt_or_ge x28 0 with c2 | c2
      · rcases lt_or_ge s0 0 with c3 | c3
        · have h0 : (0:ℝ) < -s0 := by linear_combination c3
          have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
          have h5 : (0:ℝ) ≤ s0*u0 := by linear_combination c1 - ex5 + ex4
          have h6 : (0:ℝ) < u0 := by linear_combination h3
          have h7 : (0:ℝ) ≤ -s0*u0 := by linear_combination (mul_pos h0 h6)
          have h8 : x4 ≤ x5 := by linear_combination h7 + ex4 - ex5
          have h9 : x6 = 0 := by linear_combination (max_no ex6 h8) + ex5
          have h10 : (0:ℝ) ≤ 1 := by norm_num
          have h11 : x6 ≤ x7 := by linear_combination h10 + h9 - ex7
          have h12 : x8 = 0 := by linear_combination (min_no ex8 h11) + h9
          have h13 : x9 = 0 := by linear_combination ex9 + (s0)*h12
          have h14 : x10 = 0 := by linear_combination ex10 + (x8)*h12 + (0)*h12
          have h15 : x11 = 0 := by linear_combination ex11 + (x10)*ex3 + (1/2)*h14
          have h16 : x13 = 0 := by linear_combination ex13 + (x12)*h15
          have h17 : x14 = 0 := by linear_combination ex14 + h13 - h16
          have h18 : (0:ℝ) ≤ 0 := by norm_num
          have h19 : x14 ≤ x5 := by linear_combination h18 + h17 - ex5
          have h20 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
          have h21 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination h5
          have h22 : x5 ≤ x16 := by linear_combination h21 + ex5 - h20
          have h23 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h22) + h20
          have h24 : x17 ≤ x7 := by linear_combination h7 + h23 - ex7
          have h25 : x18 = 1 + s0*u0 := by linear_combination (min_no ex18 h24) + h23
          have h26 : x19 = s0 + s0^(2:ℕ)*u0 := by linear_combination ex19 + (s0)*h25
          have h27 : x20 = s0*u0 := by linear_combination ex20 + h25 - ex7
          have h28 : x21 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex21 + (x20)*h27 + (s0*u0)*h27
          have h29 : x22 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex22 + (x21)*ex3 + (1/2)*h28
          have h30 : x23 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex23 + (x12)*h29
          have h31 : x24 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex24 + h26 - h30
          have h32 : x25 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex25 + h31
          have h33 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h6.ne')
          have h34 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (mul_pos h0 h6).le h5)
          have h35 : (0:ℝ) ≤ -s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h6 1) (by linear_combination h34 + (-((1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h33)
          have h36 : x25 ≤ x5 := by linear_combination h35 + h32 - ex5
          have h37 : x26 = 0 := by linear_combination (max_no ex26 h36) + ex5
          have h38 : x27 = s0 := by linear_combination ex27 + h37
          have h39 : x15 = 0 := by linear_combination (max_no ex15 h19) + ex5
          have h40 : x28 = s0 := by linear_combination ex28 + h38 - h39
          have h41 : y1 = -s0 := by linear_combination (abs_no ey1 c2.le) - h40
          have h42 : y2 = 0 := by linear_combination ey2 + (abs_no ey0 c3.le) - h41
          have h43 : y4 = 1/2*u0 := by linear_combination ey4 + (u0)*ey3
          have h44 : y6 = 1/2*s0^(2:ℕ)*u0 := by linear_combination ey6 + (y5)*h43 + (1/2*u0)*ey5
          have h45 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0 := by linear_combination 1/2*(mul_pos (pow_pos h0 2) h6)
          have h46 : y2 ≤ y6 := by linear_combination h45 + h42 - h44
          have h47 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*u0 := by linear_combination 1/2*(mul_nonneg h0.le h5)
          have h48 : y6 ≤ y2 := by linear_combination h47 + h44 - h42
          exact (le_antisymm h46 h48)
        · have h0 : (0:ℝ) ≤ s0 := by linear_combination c3
          have h2 : (0:ℝ) ≤ 3/4 - s0 := by linear_combination g1 + ex30
          have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
          have h4 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
          have h6 : (0:ℝ) < u0 := by linear_combination h3
          have h7 : x6 = s0*u0 := by linear_combination (max_yes ex6 c1) + ex4
          have h8 : (0:ℝ) ≤ 1 - s0*u0 := by linear_combination 1/4*h2 + (mul_nonneg h0 h4)
          have h9 : x6 ≤ x7 := by linear_combination h8 + h7 - ex7
          have h10 : x8 = s0*u0 := by linear_combination (min_no ex8 h9) + h7
          have h11 : x9 = s0^(2:ℕ)*u0 := by linear_combination ex9 + (s0)*h10
          have h12 : x10 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex10 + (x8)*h10 + (s0*u0)*h10
          have h13 : x11 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex11 + (x10)*ex3 + (1/2)*h12
          have h14 : x13 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex13 + (x12)*h13
          have h15 : x14 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex14 + h11 - h14
          have h16 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h6.ne')
          have h18 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) (pow_pos h6 2).le)
          have h19 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h6 1) (by linear_combination h18 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h16)
          have h20 : x5 ≤ x14 := by linear_combination h19 + ex5 - h15
          have h25 : x18 = 1 := by linear_combination (min_yes ex18 c0) + ex7
          have h26 : x19 = s0 := by linear_combination ex19 + (s0)*h25
          have h27 : x20 = 0 := by linear_combination ex20 + h25 - ex7
          have h28 : x21 = 0 := by linear_combination ex21 + (x20)*h27 + (0)*h27
          have h29 : x22 = 0 := by linear_combination ex22 + (x21)*ex3 + (1/2)*h28
          have h30 : x23 = 0 := by linear_combination ex23 + (x12)*h29
          have h31 : x24 = s0 := by linear_combination ex24 + h26 - h30
          have h32 : x25 = 0 := by linear_combination ex25 + h31
          have h33 : (0:ℝ) ≤ 0 := by norm_num
          have h34 : x25 ≤ x5 := by linear_combination h33 + h32 - ex5
          have h35 : x26 = 0 := by linear_combination (max_no ex26 h34) + ex5
          have h36 : x27 = s0 := by linear_combination ex27 + h35
          have h37 : x15 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (max_yes ex15 h20) + h15
          have h38 : x28 = s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex28 + h36 - h37
          have h39 : (0:ℝ) < -s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination c2 - h38
          have h40 : (0:ℝ) < -s0*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination (mul_pos (pow_pos h6 1) h39) + ((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ)))*h16
          have h41 : y1 = -s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (abs_no ey1 c2.le) - h38
          have h42 : y2 = 2*s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ey2 + (abs_yes ey0 c3) - h41
          have h43 : y4 = 1/2*u0 := by linear_combination ey4 + (u0)*ey3
          have h44 : y6 = 1/2*s0^(2:ℕ)*u0 := by linear_combination ey6 + (y5)*h43 + (1/2*u0)*ey5
          have h45 : (0:ℝ) ≤ -2*s0*u0 + s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 2*h40
          have h46 : (0:ℝ) ≤ -2*s0 + 3/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h6 1) (by linear_combination h45 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h16)
          have h47 : y2 ≤ y6 := by linear_combination h46 + h42 - h44
          have h48 : (0:ℝ) ≤ 2 - s0*u0 := by linear_combination 1/4*h2 + (mul_nonneg h0 h4)
          have h49 : (0:ℝ) ≤ 2*s0*u0 - s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination (mul_nonneg (mul_nonneg h0 h6.le) h48)
          have h50 : (0:ℝ) ≤ 2*s0 - 3/2*s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h6 1) (by linear_combination h49 + (-((1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h16)
          have h51 : y6 ≤ y2 := by linear_combination h50 + h44 - h42
          exact (le_antisymm h47 h51)
      · rcases lt_or_ge s0 0 with c3 | c3
        · have h0 : (0:ℝ) < -s0 := by linear_combination c3
          have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
          have h5 : (0:ℝ) ≤ s0*u0 := by linear_combination c1 - ex5 + ex4
          have h6 : (0:ℝ) < u0 := by linear_combination h3
          have h7 : (0:ℝ) ≤ -s0*u0 := by linear_combination (mul_pos h0 h6)
          have h8 : x4 ≤ x5 := by linear_combination h7 + ex4 - ex5
          have h9 : x6 = 0 := by linear_combination (max_no ex6 h8) + ex5
          have h10 : (0:ℝ) ≤ 1 := by norm_num
          have h11 : x6 ≤ x7 := by linear_combination h10 + h9 - ex7
          have h12 : x8 = 0 := by linear_combination (min_no ex8 h11) + h9
          have h13 : x9 = 0 := by linear_combination ex9 + (s0)*h12
          have h14 : x10 = 0 := by linear_combination ex10 + (x8)*h12 + (0)*h12
          have h15 : x11 = 0 := by linear_combination ex11 + (x10)*ex3 + (1/2)*h14
          have h16 : x13 = 0 := by linear_combination ex13 + (x12)*h15
          have h17 : x14 = 0 := by linear_combination ex14 + h13 - h16
          have h18 : (0:ℝ) ≤ 0 := by norm_num
          have h19 : x14 ≤ x5 := by linear_combination h18 + h17 - ex5
          have h20 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
          have h21 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination h5
          have h22 : x5 ≤ x16 := by linear_combination h21 + ex5 - h20
          have h23 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h22) + h20
          have h24 : x17 ≤ x7 := by linear_combination h7 + h23 - ex7
          have h25 : x18 = 1 + s0*u0 := by linear_combination (min_no ex18 h24) + h23
          have h26 : x19 = s0 + s0^(2:ℕ)*u0 := by linear_combination ex19 + (s0)*h25
          have h27 : x20 = s0*u0 := by linear_combination ex20 + h25 - ex7
          have h28 : x21 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex21 + (x20)*h27 + (s0*u0)*h27
          have h29 : x22 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex22 + (x21)*ex3 + (1/2)*h28
          have h30 : x23 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex23 + (x12)*h29
          have h31 : x24 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex24 + h26 - h30
          have h32 : x25 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex25 + h31
          have h33 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h6.ne')
          have h34 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (mul_pos h0 h6).le h5)
          have h35 : (0:ℝ) ≤ -s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h6 1) (by linear_combination h34 + (-((1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h33)
          have h36 : x25 ≤ x5 := by linear_combination h35 + h32 - ex5
          have h37 : x26 = 0 := by linear_combination (max_no ex26 h36) + ex5
          have h38 : x27 = s0 := by linear_combination ex27 + h37
          have h39 : x15 = 0 := by linear_combination (max_no ex15 h19) + ex5
          have h40 : x28 = s0 := by linear_combination ex28 + h38 - h39
          have h41 : (0:ℝ) ≤ s0 := by linear_combination c2 + h40
          exact (lt_irrefl (0:ℝ) (by linear_combination h0 + h41)).elim
        · have h0 : (0:ℝ) ≤ s0 := by linear_combination c3
          have h2 : (0:ℝ) ≤ 3/4 - s0 := by linear_combination g1 + ex30
          have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
          have h4 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
          have h6 : x6 = s0*u0 := by linear_combination (max_yes ex6 c1) + ex4
          have h7 : (0:ℝ) < u0 := by linear_combination h3
          have h8 : (0:ℝ) ≤ 1 - s0*u0 := by linear_combination 1/4*h2 + (mul_nonneg h0 h4)
          have h9 : x6 ≤ x7 := by linear_combination h8 + h6 - ex7
          have h10 : x8 = s0*u0 := by linear_combination (min_no ex8 h9) + h6
          have h11 : x9 = s0^(2:ℕ)*u0 := by linear_combination ex9 + (s0)*h10
          have h12 : x10 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex10 + (x8)*h10 + (s0*u0)*h10
          have h13 : x11 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex11 + (x10)*ex3 + (1/2)*h12
          have h14 : x13 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex13 + (x12)*h13
          have h15 : x14 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex14 + h11 - h14
          have h17 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h7.ne')
          have h18 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) (pow_pos h7 2).le)
          have h19 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h7 1) (by linear_combination h18 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h17)
          have h20 : x5 ≤ x14 := by linear_combination h19 + ex5 - h15
          have h25 : x18 = 1 := by linear_combination (min_yes ex18 c0) + ex7
          have h26 : x19 = s0 := by linear_combination ex19 + (s0)*h25
          have h27 : x20 = 0 := by linear_combination ex20 + h25 - ex7
          have h28 : x21 = 0 := by linear_combination ex21 + (x20)*h27 + (0)*h27
          have h29 : x22 = 0 := by linear_combination ex22 + (x21)*ex3 + (1/2)*h28
          have h30 : x23 = 0 := by linear_combination ex23 + (x12)*h29
          have h31 : x24 = s0 := by linear_combination ex24 + h26 - h30
          have h32 : x25 = 0 := by linear_combination ex25 + h31
          have h33 : (0:ℝ) ≤ 0 := by norm_num
          have h34 : x25 ≤ x5 := by linear_combination h33 + h32 - ex5
          have h35 : x26 = 0 := by linear_combination (max_no ex26 h34) + ex5
          have h36 : x27 = s0 := by linear_combination ex27 + h35
          have h37 : x15 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (max_yes ex15 h20) + h15
          have h38 : x28 = s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex28 + h36 - h37
          have h40 : y4 = 1/2*u0 := by linear_combination ey4 + (u0)*ey3
          have h41 : y1 = s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (abs_yes ey1 c2) + h38
          have h42 : y2 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ey2 + (abs_yes ey0 c3) - h41
          have h43 : y6 = 1/2*s0^(2:ℕ)*u0 := by linear_combination ey6 + (y5)*h40 + (1/2*u0)*ey5
          have h44 : u0 - u0^(2:ℕ)*x12 = 0 := zero_of_mul (pow_pos h7 1).ne' (by linear_combination ((-u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ)))*h17)
          have h45 : 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 = 0 := by linear_combination (1/2*s0^(2:ℕ))*h44
          have h46 : y2 = y6 := by linear_combination h42 - h43 + h45
          exact h46

/-- magnitude loss -/
def Fact3 (s u n : Nat → ℝ) : Prop := (|(s 0)| - |(n 0)|) = (((u 0) * (1/2:ℝ)) * ((s 0) * (s 0)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) _ _ _ (1/2:ℝ) _ _ _ (Graph.row wf s u 0 3 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 0 1) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 6 (.bin .max 4 5) rfl rfl) (Graph.row wf s u 4 7 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 5 8 (.bin .min 6 7) rfl rfl) (Graph.row wf s u 6 9 (.bin .mul 0 8) rfl rfl) (Graph.row wf s u 7 10 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 8 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 9 12 (.una .rcp 1) rfl rfl) (Graph.row wf s u 10 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 11 14 (.bin .sub 9 13) rfl rfl) (Graph.row wf s u 12 15 (.bin .max 14 5) rfl rfl) (Graph.row wf s u 13 16 (.bin .add 4 7) rfl rfl) (Graph.row wf s u 14 17 (.bin .max 16 5) rfl rfl) (Graph.row wf s u 15 18 (.bin .min 17 7) rfl rfl) (Graph.row wf s u 16 19 (.bin .mul 0 18) rfl rfl) (Graph.row wf s u 17 20 (.bin .sub 18 7) rfl rfl) (Graph.row wf s u 18 21 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 19 22 (.bin .mul 3 21) rfl rfl) (Graph.row wf s u 20 23 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 21 24 (.bin .sub 19 23) rfl rfl) (Graph.row wf s u 22 25 (.bin .sub 24 0) rfl rfl) (Graph.row wf s u 23 26 (.bin .max 25 5) rfl rfl) (Graph.row wf s u 24 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 25 28 (.bin .sub 27 15) rfl rfl) (Graph.row wf s u 26 29 (.lit 0xbfe8000000000000 (-3) 4) rfl rfl) (Graph.row wf s u 27 30 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 28 31 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 29 32 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 29⟩ rfl) (h.get 1 ⟨.le, 0, 30⟩ rfl) (h.get 2 ⟨.ge, 1, 31⟩ rfl) (h.get 3 ⟨.le, 1, 32⟩ rfl) rfl rfl rfl (by norm_num) rfl rfl rfl

theorem core4 (s0 u0 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 y0 y1 : ℝ)
    (ex3 : x3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex4 : x4 = (s0 * u0))
    (ex5 : x5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (max x4 x5))
    (ex7 : x7 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8 : x8 = (min x6 x7))
    (ex9 : x9 = (s0 * x8))
    (ex10 : x10 = (x8 * x8))
    (ex11 : x11 = (x3 * x10))
    (ex12 : x12 = u0⁻¹)
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x9 - x13))
    (ex15 : x15 = (max x14 x5))
    (ex16 : x16 = (x4 + x7))
    (ex17 : x17 = (max x16 x5))
    (ex18 : x18 = (min x17 x7))
    (ex19 : x19 = (s0 * x18))
    (ex20 : x20 = (x18 - x7))
    (ex21 : x21 = (x20 * x20))
    (ex22 : x22 = (x3 * x21))
    (ex23 : x23 = (x12 * x22))
    (ex24 : x24 = (x19 - x23))
    (ex25 : x25 = (x24 - s0))
    (ex26 : x26 = (max x25 x5))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (x27 - x15))
    (ex29 : x29 = ((-3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex30 : x30 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex32 : x32 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x29 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g2 : x31 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x32 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = |x28|)
    (ey1 : y1 = |s0|)
    : y0 ≤ y1 := by
  rcases lt_or_ge s0 0 with c0 | c0
  · have h0 : (0:ℝ) < -s0 := by linear_combination c0
    have h1 : (0:ℝ) ≤ 3/4 + s0 := by linear_combination g0 - ex29
    have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
    have h4 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
    have h5 : (0:ℝ) < u0 := by linear_combination h3
    have h6 : (0:ℝ) ≤ -s0*u0 := by linear_combination (mul_pos h0 h5)
    have h7 : x4 ≤ x5 := by linear_combination h6 + ex4 - ex5
    have h8 : x6 = 0 := by linear_combination (max_no ex6 h7) + ex5
    have h9 : (0:ℝ) ≤ 1 := by norm_num
    have h10 : x6 ≤ x7 := by linear_combination h9 + h8 - ex7
    have h11 : x8 = 0 := by linear_combination (min_no ex8 h10) + h8
    have h12 : x9 = 0 := by linear_combination ex9 + (s0)*h11
    have h13 : x10 = 0 := by linear_combination ex10 + (x8)*h11 + (0)*h11
    have h14 : x11 = 0 := by linear_combination ex11 + (x10)*ex3 + (1/2)*h13
    have h15 : x13 = 0 := by linear_combination ex13 + (x12)*h14
    have h16 : x14 = 0 := by linear_combination ex14 + h12 - h15
    have h17 : (0:ℝ) ≤ 0 := by norm_num
    have h18 : x14 ≤ x5 := by linear_combination h17 + h16 - ex5
    have h19 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
    have h20 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination 1/4*h1 + (mul_nonneg h0.le h4)
    have h21 : x5 ≤ x16 := by linear_combination h20 + ex5 - h19
    have h22 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h21) + h19
    have h23 : x17 ≤ x7 := by linear_combination h6 + h22 - ex7
    have h24 : x18 = 1 + s0*u0 := by linear_combination (min_no ex18 h23) + h22
    have h25 : x19 = s0 + s0^(2:ℕ)*u0 := by linear_combination ex19 + (s0)*h24
    have h26 : x20 = s0*u0 := by linear_combination ex20 + h24 - ex7
    have h27 : x21 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex21 + (x20)*h26 + (s0*u0)*h26
    have h28 : x22 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex22 + (x21)*ex3 + (1/2)*h27
    have h29 : x23 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex23 + (x12)*h28
    have h30 : x24 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex24 + h25 - h29
    have h31 : x25 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex25 + h30
    have h33 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h5.ne')
    have h34 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_pos (pow_pos h0 2) (pow_pos h5 2))
    have h35 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h5 1) (by linear_combination h34 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h33)
    have h36 : x5 ≤ x25 := by linear_combination h35 + ex5 - h31
    have h37 : x26 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (max_yes ex26 h36) + h31
    have h38 : x27 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex27 + h37
    have h39 : x15 = 0 := by linear_combination (max_no ex15 h18) + ex5
    have h40 : x28 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex28 + h38 - h39
    have h41 : (0:ℝ) ≤ 1 + 1/2*s0*u0 := by linear_combination 1/8*h1 + 1/2*(mul_nonneg h0.le h4)
    have h42 : (0:ℝ) ≤ -s0*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination (mul_nonneg (mul_pos h0 h5).le h41)
    have h43 : (0:ℝ) ≤ -s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h5 1) (by linear_combination h42 + (-((1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h33)
    have h44 : x28 ≤ 0 := by linear_combination h43 + h40
    have h45 : y0 = -s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (abs_no ey0 h44) - h40
    have h46 : y0 ≤ y1 := by linear_combination h35 + h45 - (abs_no ey1 c0.le)
    exact h46
  · have h0 : (0:ℝ) ≤ s0 := by linear_combination c0
    have h2 : (0:ℝ) ≤ 3/4 - s0 := by linear_combination g1 + ex30
    have h3 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
    have h4 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
    have h5 : (0:ℝ) < u0 := by linear_combination h3
    have h6 : (0:ℝ) ≤ s0*u0 := by linear_combination (mul_nonneg h0 h5.le)
    have h7 : x5 ≤ x4 := by linear_combination h6 + ex5 - ex4
    have h8 : x6 = s0*u0 := by linear_combination (max_yes ex6 h7) + ex4
    have h9 : (0:ℝ) ≤ 1 - s0*u0 := by linear_combination 1/4*h2 + (mul_nonneg h0 h4)
    have h10 : x6 ≤ x7 := by linear_combination h9 + h8 - ex7
    have h11 : x8 = s0*u0 := by linear_combination (min_no ex8 h10) + h8
    have h12 : x9 = s0^(2:ℕ)*u0 := by linear_combination ex9 + (s0)*h11
    have h13 : x10 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex10 + (x8)*h11 + (s0*u0)*h11
    have h14 : x11 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex11 + (x10)*ex3 + (1/2)*h13
    have h15 : x13 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex13 + (x12)*h14
    have h16 : x14 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex14 + h12 - h15
    have h18 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h5.ne')
    have h19 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) (pow_pos h5 2).le)
    have h20 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h5 1) (by linear_combination h19 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h18)
    have h21 : x5 ≤ x14 := by linear_combination h20 + ex5 - h16
    have h22 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
    have h23 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination (mul_nonneg h0 h5.le)
    have h24 : x5 ≤ x16 := by linear_combination h23 + ex5 - h22
    have h25 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h24) + h22
    have h26 : x7 ≤ x17 := by linear_combination h6 + ex7 - h25
    have h27 : x18 = 1 := by linear_combination (min_yes ex18 h26) + ex7
    have h28 : x19 = s0 := by linear_combination ex19 + (s0)*h27
    have h29 : x20 = 0 := by linear_combination ex20 + h27 - ex7
    have h30 : x21 = 0 := by linear_combination ex21 + (x20)*h29 + (0)*h29
    have h31 : x22 = 0 := by linear_combination ex22 + (x21)*ex3 + (1/2)*h30
    have h32 : x23 = 0 := by linear_combination ex23 + (x12)*h31
    have h33 : x24 = s0 := by linear_combination ex24 + h28 - h32
    have h34 : x25 = 0 := by linear_combination ex25 + h33
    have h35 : (0:ℝ) ≤ 0 := by norm_num
    have h36 : x25 ≤ x5 := by linear_combination h35 + h34 - ex5
    have h37 : x26 = 0 := by linear_combination (max_no ex26 h36) + ex5
    have h38 : x27 = s0 := by linear_combination ex27 + h37
    have h39 : x15 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (max_yes ex15 h21) + h16
    have h40 : x28 = s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex28 + h38 - h39
    have h41 : (0:ℝ) ≤ 1 - 1/2*s0*u0 := by linear_combination 1/8*h2 + 1/2*(mul_nonneg h0 h4)
    have h42 : (0:ℝ) ≤ s0*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination (mul_nonneg (mul_nonneg h0 h5.le) h41)
    have h43 : (0:ℝ) ≤ s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h5 1) (by linear_combination h42 + (-((1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h18)
    have h44 : 0 ≤ x28 := by linear_combination h43 - h40
    have h45 : y0 = s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (abs_yes ey0 h44) + h40
    have h46 : y0 ≤ y1 := by linear_combination h20 + h45 - (abs_yes ey1 c0)
    exact h46

/-- magnitude does not increase -/
def Fact4 (s u n : Nat → ℝ) : Prop := |(n 0)| ≤ |(s 0)|

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 0 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) _ _ (Graph.row wf s u 0 3 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 0 1) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 6 (.bin .max 4 5) rfl rfl) (Graph.row wf s u 4 7 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 5 8 (.bin .min 6 7) rfl rfl) (Graph.row wf s u 6 9 (.bin .mul 0 8) rfl rfl) (Graph.row wf s u 7 10 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 8 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 9 12 (.una .rcp 1) rfl rfl) (Graph.row wf s u 10 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 11 14 (.bin .sub 9 13) rfl rfl) (Graph.row wf s u 12 15 (.bin .max 14 5) rfl rfl) (Graph.row wf s u 13 16 (.bin .add 4 7) rfl rfl) (Graph.row wf s u 14 17 (.bin .max 16 5) rfl rfl) (Graph.row wf s u 15 18 (.bin .min 17 7) rfl rfl) (Graph.row wf s u 16 19 (.bin .mul 0 18) rfl rfl) (Graph.row wf s u 17 20 (.bin .sub 18 7) rfl rfl) (Graph.row wf s u 18 21 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 19 22 (.bin .mul 3 21) rfl rfl) (Graph.row wf s u 20 23 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 21 24 (.bin .sub 19 23) rfl rfl) (Graph.row wf s u 22 25 (.bin .sub 24 0) rfl rfl) (Graph.row wf s u 23 26 (.bin .max 25 5) rfl rfl) (Graph.row wf s u 24 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 25 28 (.bin .sub 27 15) rfl rfl) (Graph.row wf s u 26 29 (.lit 0xbfe8000000000000 (-3) 4) rfl rfl) (Graph.row wf s u 27 30 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 28 31 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 29 32 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 29⟩ rfl) (h.get 1 ⟨.le, 0, 30⟩ rfl) (h.get 2 ⟨.ge, 1, 31⟩ rfl) (h.get 3 ⟨.le, 1, 32⟩ rfl) rfl rfl

theorem core5 (s0 u0 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 y0 y1 y2 : ℝ)
    (ex3 : x3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex4 : x4 = (s0 * u0))
    (ex5 : x5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (max x4 x5))
    (ex7 : x7 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8 : x8 = (min x6 x7))
    (ex9 : x9 = (s0 * x8))
    (ex10 : x10 = (x8 * x8))
    (ex11 : x11 = (x3 * x10))
    (ex12 : x12 = u0⁻¹)
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x9 - x13))
    (ex15 : x15 = (max x14 x5))
    (ex16 : x16 = (x4 + x7))
    (ex17 : x17 = (max x16 x5))
    (ex18 : x18 = (min x17 x7))
    (ex19 : x19 = (s0 * x18))
    (ex20 : x20 = (x18 - x7))
    (ex21 : x21 = (x20 * x20))
    (ex22 : x22 = (x3 * x21))
    (ex23 : x23 = (x12 * x22))
    (ex24 : x24 = (x19 - x23))
    (ex25 : x25 = (x24 - s0))
    (ex26 : x26 = (max x25 x5))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (x27 - x15))
    (ex29 : x29 = ((-3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex30 : x30 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex31 : x31 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex32 : x32 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x29 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g2 : x31 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x32 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - x28))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((9:ℤ):ℝ)/((128:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge x17 x7 with c0 | c0
  · rcases lt_or_ge x4 x5 with c1 | c1
    · have h0 : (0:ℝ) ≤ 3/4 + s0 := by linear_combination g0 - ex29
      have h1 : (0:ℝ) ≤ 3/4 - s0 := by linear_combination g1 + ex30
      have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
      have h3 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
      have h5 : x6 = 0 := by linear_combination (max_no ex6 c1.le) + ex5
      have h6 : (0:ℝ) ≤ 1 := by norm_num
      have h7 : x6 ≤ x7 := by linear_combination h6 + h5 - ex7
      have h8 : x8 = 0 := by linear_combination (min_no ex8 h7) + h5
      have h9 : x9 = 0 := by linear_combination ex9 + (s0)*h8
      have h10 : x10 = 0 := by linear_combination ex10 + (x8)*h8 + (0)*h8
      have h11 : x11 = 0 := by linear_combination ex11 + (x10)*ex3 + (1/2)*h10
      have h12 : x13 = 0 := by linear_combination ex13 + (x12)*h11
      have h13 : x14 = 0 := by linear_combination ex14 + h9 - h12
      have h14 : (0:ℝ) ≤ 0 := by norm_num
      have h15 : x14 ≤ x5 := by linear_combination h14 + h13 - ex5
      have h16 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
      have h17 : (0:ℝ) < u0 := by linear_combination h2
      have h18 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination 3/4*h3 + (mul_nonneg h17.le h0)
      have h19 : x5 ≤ x16 := by linear_combination h18 + ex5 - h16
      have h20 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h19) + h16
      have h21 : x18 = 1 + s0*u0 := by linear_combination (min_no ex18 c0.le) + h20
      have h22 : x19 = s0 + s0^(2:ℕ)*u0 := by linear_combination ex19 + (s0)*h21
      have h23 : x20 = s0*u0 := by linear_combination ex20 + h21 - ex7
      have h24 : x21 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex21 + (x20)*h23 + (s0*u0)*h23
      have h25 : x22 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex22 + (x21)*ex3 + (1/2)*h24
      have h26 : x23 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex23 + (x12)*h25
      have h27 : x24 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex24 + h22 - h26
      have h28 : x25 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex25 + h27
      have h30 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h17.ne')
      have h31 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) (pow_pos h17 2).le)
      have h32 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h17 1) (by linear_combination h31 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h30)
      have h33 : x5 ≤ x25 := by linear_combination h32 + ex5 - h28
      have h34 : x26 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (max_yes ex26 h33) + h28
      have h35 : x27 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex27 + h34
      have h36 : x15 = 0 := by linear_combination (max_no ex15 h15) + ex5
      have h37 : x28 = s0 + s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex28 + h35 - h36
      have h38 : y0 = -s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ey0 - h37
      have h39 : y0 ≤ 0 := by linear_combination h32 + h38
      have h40 : y1 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (abs_no ey1 h39) - h38
      have h41 : (0:ℝ) ≤ 9/128 - 1/2*s0^(2:ℕ)*u0 := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) h3) + 1/8*(mul_nonneg h0 h1)
      have h42 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*u0^(2:ℕ) + 9/128*u0 := by linear_combination (mul_nonneg h17.le h41)
      have h43 : (0:ℝ) ≤ 9/128 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h17 1) (by linear_combination h42 + (-((1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h30)
      have h44 : y1 ≤ y2 := by linear_combination h43 + h40 - ey2
      exact h44
    · have h4 : (0:ℝ) ≤ s0*u0 := by linear_combination c1 - ex5 + ex4
      have h20 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
      have h21 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination h4
      have h22 : x5 ≤ x16 := by linear_combination h21 + ex5 - h20
      have h23 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h22) + h20
      have h24 : (0:ℝ) < -s0*u0 := by linear_combination c0 - h23 + ex7
      exact (lt_irrefl (0:ℝ) (by linear_combination h4 + h24)).elim
  · rcases lt_or_ge x4 x5 with c1 | c1
    · have h0 : (0:ℝ) ≤ 3/4 + s0 := by linear_combination g0 - ex29
      have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
      have h3 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
      have h4 : (0:ℝ) < -s0*u0 := by linear_combination c1 - ex4 + ex5
      have h16 : x16 = 1 + s0*u0 := by linear_combination ex16 + ex4 + ex7
      have h17 : (0:ℝ) < u0 := by linear_combination h2
      have h18 : (0:ℝ) ≤ 1 + s0*u0 := by linear_combination 3/4*h3 + (mul_nonneg h17.le h0)
      have h19 : x5 ≤ x16 := by linear_combination h18 + ex5 - h16
      have h20 : x17 = 1 + s0*u0 := by linear_combination (max_yes ex17 h19) + h16
      have h21 : (0:ℝ) ≤ s0*u0 := by linear_combination c0 - ex7 + h20
      exact (lt_irrefl (0:ℝ) (by linear_combination h4 + h21)).elim
    · have h0 : (0:ℝ) ≤ 3/4 + s0 := by linear_combination g0 - ex29
      have h1 : (0:ℝ) ≤ 3/4 - s0 := by linear_combination g1 + ex30
      have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex31
      have h3 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex32
      have h5 : x6 = s0*u0 := by linear_combination (max_yes ex6 c1) + ex4
      have h6 : (0:ℝ) < u0 := by linear_combination h2
      have h7 : (0:ℝ) ≤ 1 - s0*u0 := by linear_combination 3/4*h3 + (mul_nonneg h6.le h1)
      have h8 : x6 ≤ x7 := by linear_combination h7 + h5 - ex7
      have h9 : x8 = s0*u0 := by linear_combination (min_no ex8 h8) + h5
      have h10 : x9 = s0^(2:ℕ)*u0 := by linear_combination ex9 + (s0)*h9
      have h11 : x10 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex10 + (x8)*h9 + (s0*u0)*h9
      have h12 : x11 = 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ex11 + (x10)*ex3 + (1/2)*h11
      have h13 : x13 = 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex13 + (x12)*h12
      have h14 : x14 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex14 + h10 - h13
      have h16 : (u0)*x12 = 1 := by linear_combination (rcp_rel ex12 h6.ne')
      have h17 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) (pow_pos h6 2).le)
      have h18 : (0:ℝ) ≤ s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h6 1) (by linear_combination h17 + (-((-1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h16)
      have h19 : x5 ≤ x14 := by linear_combination h18 + ex5 - h14
      have h24 : x18 = 1 := by linear_combination (min_yes ex18 c0) + ex7
      have h25 : x19 = s0 := by linear_combination ex19 + (s0)*h24
      have h26 : x20 = 0 := by linear_combination ex20 + h24 - ex7
      have h27 : x21 = 0 := by linear_combination ex21 + (x20)*h26 + (0)*h26
      have h28 : x22 = 0 := by linear_combination ex22 + (x21)*ex3 + (1/2)*h27
      have h29 : x23 = 0 := by linear_combination ex23 + (x12)*h28
      have h30 : x24 = s0 := by linear_combination ex24 + h25 - h29
      have h31 : x25 = 0 := by linear_combination ex25 + h30
      have h32 : (0:ℝ) ≤ 0 := by norm_num
      have h33 : x25 ≤ x5 := by linear_combination h32 + h31 - ex5
      have h34 : x26 = 0 := by linear_combination (max_no ex26 h33) + ex5
      have h35 : x27 = s0 := by linear_combination ex27 + h34
      have h36 : x15 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (max_yes ex15 h19) + h14
      have h37 : x28 = s0 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ex28 + h35 - h36
      have h38 : y0 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination ey0 - h37
      have h39 : 0 ≤ y0 := by linear_combination h18 - h38
      have h40 : y1 = s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := by linear_combination (abs_yes ey1 h39) + h38
      have h41 : (0:ℝ) ≤ 9/128 - 1/2*s0^(2:ℕ)*u0 := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) h3) + 1/8*(mul_nonneg h0 h1)
      have h42 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*u0^(2:ℕ) + 9/128*u0 := by linear_combination (mul_nonneg h6.le h41)
      have h43 : (0:ℝ) ≤ 9/128 - s0^(2:ℕ)*u0 + 1/2*s0^(2:ℕ)*u0^(2:ℕ)*x12 := nonneg_of_mul (pow_pos h6 1) (by linear_combination h42 + (-((1/2*s0^(2:ℕ)*u0^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x12)^(0:ℕ))))*h16)
      have h44 : y1 ≤ y2 := by linear_combination h43 + h40 - ey2
      exact h44

/-- absolute change bound -/
def Fact5 (s u n : Nat → ℝ) : Prop := |((s 0) - (n 0))| ≤ (9/128:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 0 rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) _ _ (9/128:ℝ) (Graph.row wf s u 0 3 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 0 1) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 6 (.bin .max 4 5) rfl rfl) (Graph.row wf s u 4 7 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 5 8 (.bin .min 6 7) rfl rfl) (Graph.row wf s u 6 9 (.bin .mul 0 8) rfl rfl) (Graph.row wf s u 7 10 (.bin .mul 8 8) rfl rfl) (Graph.row wf s u 8 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 9 12 (.una .rcp 1) rfl rfl) (Graph.row wf s u 10 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 11 14 (.bin .sub 9 13) rfl rfl) (Graph.row wf s u 12 15 (.bin .max 14 5) rfl rfl) (Graph.row wf s u 13 16 (.bin .add 4 7) rfl rfl) (Graph.row wf s u 14 17 (.bin .max 16 5) rfl rfl) (Graph.row wf s u 15 18 (.bin .min 17 7) rfl rfl) (Graph.row wf s u 16 19 (.bin .mul 0 18) rfl rfl) (Graph.row wf s u 17 20 (.bin .sub 18 7) rfl rfl) (Graph.row wf s u 18 21 (.bin .mul 20 20) rfl rfl) (Graph.row wf s u 19 22 (.bin .mul 3 21) rfl rfl) (Graph.row wf s u 20 23 (.bin .mul 12 22) rfl rfl) (Graph.row wf s u 21 24 (.bin .sub 19 23) rfl rfl) (Graph.row wf s u 22 25 (.bin .sub 24 0) rfl rfl) (Graph.row wf s u 23 26 (.bin .max 25 5) rfl rfl) (Graph.row wf s u 24 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 25 28 (.bin .sub 27 15) rfl rfl) (Graph.row wf s u 26 29 (.lit 0xbfe8000000000000 (-3) 4) rfl rfl) (Graph.row wf s u 27 30 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 28 31 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 29 32 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 29⟩ rfl) (h.get 1 ⟨.le, 0, 30⟩ rfl) (h.get 2 ⟨.ge, 1, 31⟩ rfl) (h.get 3 ⟨.le, 1, 32⟩ rfl) rfl rfl (by norm_num)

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

def gPlan : Near.Plan := (.cut [.fwd 3 31] (0) (-158456325028528675187087900672) (.leaf [.fwd 4 1, .fwd 6 1, .fwd 8 4, .fwd 13 16]) (.leaf [.fwd 4 1, .fwd 9 1, .fwd 14 1, .fwd 16 13]))
def gStep : StepCert := ⟨100, gPlan, [(0, 659577, 69)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(659577, 69)], [], 1, [(659577, 69)], []⟩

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
def stepSource : Source := ⟨1, 2, 0, [
    .state 0,
    .inp 0,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 0 1,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 3 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .min 5 6,
    .bin .mul 0 7,
    .bin .mul 7 7,
    .bin .mul 2 9,
    .una .rcp 1,
    .bin .mul 10 11,
    .bin .sub 8 12,
    .bin .max 13 4,
    .bin .add 3 6,
    .bin .max 15 4,
    .bin .min 16 6,
    .bin .mul 0 17,
    .bin .sub 17 6,
    .bin .mul 19 19,
    .bin .mul 2 20,
    .bin .mul 11 21,
    .bin .sub 18 22,
    .bin .sub 23 0,
    .bin .max 24 4,
    .bin .add 0 25,
    .bin .sub 26 14,
    .inp 1,
    .lit 0xbfe8000000000000 (-3) 4,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x4000000000000000 (2) 1],
  [27], [⟨.ge, 0, 29⟩, ⟨.le, 0, 30⟩, ⟨.ge, 1, 31⟩, ⟨.le, 1, 32⟩, ⟨.ge, 28, 6⟩, ⟨.le, 28, 33⟩]⟩
def stepIds : List Nat := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 2, 29, 30, 31, 32, 33]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
