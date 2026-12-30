import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 5, [
    .bin .add 1 2,
    .bin .add 3 4,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 6 8,
    .bin .mul 9 9,
    .bin .mul 5 7,
    .bin .add 10 11,
    .una .sqrt 12,
    .bin .add 9 13,
    .una .rcp 14,
    .bin .mul 5 15,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1],
  [16], [⟨.ge, 0, 17⟩, ⟨.le, 0, 18⟩, ⟨.ge, 1, 18⟩, ⟨.le, 1, 19⟩, ⟨.ge, 2, 18⟩, ⟨.le, 2, 19⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 19⟩, ⟨.ge, 4, 18⟩, ⟨.le, 4, 19⟩, ⟨.ge, 5, 18⟩, ⟨.le, 5, 19⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 75, 66, 29, [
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
    .ldF 64 7 0,
    .cvta 10 2,
    .madw 12 1 40 10,
    .ldF 6 12 0,
    .ldF 7 12 8,
    .ldF 8 12 16,
    .ldF 9 12 24,
    .ldF 10 12 32,
    .bin .add 11 6 7,
    .bin .add 14 8 9,
    .immF 19 4602678819172646912,
    .bin .mul 17 11 19,
    .bin .mul 20 17 17,
    .bin .mul 23 10 14,
    .bin .add 26 20 23,
    .una .sqrt 29 26,
    .bin .add 31 17 29,
    .una .rcp 34 31,
    .bin .mul 36 10 34,
    .immF 56 4607182418800017408,
    .bit .ge 15 6 56,
    .imm32 74 1,
    .and32 16 74 15,
    .immF 58 4611686018427387904,
    .bit .le 19 6 58,
    .and32 20 16 19,
    .bit .ge 23 7 56,
    .and32 24 20 23,
    .bit .le 27 7 58,
    .and32 28 24 27,
    .bit .ge 31 8 56,
    .and32 32 28 31,
    .bit .le 35 8 58,
    .and32 36 32 35,
    .bit .ge 39 9 56,
    .and32 40 36 39,
    .bit .le 43 9 58,
    .and32 44 40 43,
    .bit .ge 47 10 56,
    .and32 48 44 47,
    .bit .le 51 10 58,
    .and32 52 48 51,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 74 1,
    .imm32 72 0], .next⟩,
  ⟨some 3, true, [
    .and32 58 74 52,
    .immF 60 0,
    .bit .ge 61 64 60,
    .and32 62 58 61,
    .immF 62 4607182418800017408,
    .bit .le 65 64 62,
    .and32 74 62 65,
    .add32 72 72 1,
    .setpR .lt 3 72 8,
    .movF 64 36], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 19 3,
    .madw 21 1 8 19,
    .cvta 23 4,
    .madw 25 1 4 23,
    .stF 21 0 64,
    .st32 25 0 74], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 16, 0, 2, 0, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(64, (.val 0)), (36, (.val 16))], [(74, (.flg true 0)), (52, (.flg false 4092)), (72, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(64, (.val 0))], [(1, .env), (74, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 u3 u4 x18 x19 y0 y1 y2 : ℝ)
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g11 : u4 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 + u1))
    (ey1 : y1 = (u2 + u3))
    (ey2 : y2 = (y0 + y1))
    : u4 < y2 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h9 : (0:ℝ) ≤ 2 - u4 := by linear_combination g11 + ex19
  have h10 : y2 = u0 + u1 + u2 + u3 := by linear_combination ey2 + ey0 + ey1
  have h11 : (0:ℝ) < u0 := by linear_combination h0
  have h12 : (0:ℝ) < u1 := by linear_combination h2
  have h13 : (0:ℝ) < u2 := by linear_combination h4
  have h14 : (0:ℝ) < u3 := by linear_combination h6
  have h15 : (0:ℝ) < u4 := by linear_combination h8
  have h16 : (0:ℝ) < u0 + u1 + u2 + u3 - u4 := by linear_combination h11 + h12 + 1/2*(mul_nonneg h13.le h9) + 1/2*(mul_nonneg h14.le h9) + 1/2*(mul_nonneg h15.le h4) + 1/2*(mul_nonneg h15.le h6)
  have h17 : u4 < y2 := by linear_combination h16 - h10
  exact h17

/-- full demand exceeds budget -/
def Fact0 (s u n : Nat → ℝ) : Prop := (u 4) < (((u 0) + (u 1)) + ((u 2) + (u 3)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 4 5 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl)]
  exact core0 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 18) (g.valR s u 19) _ _ _ (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 19 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) (h.get 11 ⟨.le, 5, 19⟩ rfl) rfl rfl rfl

theorem core1 (u0 u1 u2 u3 u4 x18 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u0 + u1))
    (ey2 : y2 = (u2 + u3))
    (ey3 : y3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey4 : y4 = (y1 * y3))
    (ey5 : y5 = (y4 * y4))
    (ey6 : y6 = (u4 * y2))
    (ey7 : y7 = (y5 + y6))
    : y0 ≤ y7 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h10 : y4 = 1/2*u0 + 1/2*u1 := by linear_combination ey4 + (y3)*ey1 + (u0 + u1)*ey3
  have h11 : y5 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination ey5 + (y4)*h10 + (1/2*u0 + 1/2*u1)*h10
  have h12 : y6 = u2*u4 + u3*u4 := by linear_combination ey6 + (u4)*ey2
  have h13 : y7 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination ey7 + h11 + h12
  have h14 : (0:ℝ) < u0 := by linear_combination h0
  have h15 : (0:ℝ) < u1 := by linear_combination h2
  have h17 : (0:ℝ) < u4 := by linear_combination h8
  have h19 : (0:ℝ) ≤ -3 + 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination 1/4*h0 + 3/4*h2 + 2*h8 + 1/4*(mul_nonneg h14.le h0) + 1/2*(mul_nonneg h15.le h0) + 1/4*(mul_nonneg h15.le h2) + (mul_nonneg h17.le h4) + (mul_nonneg h17.le h6)
  have h20 : y0 ≤ y7 := by linear_combination h19 + ey0 - h13
  exact h20

/-- radicand lower bound -/
def Fact1 (s u n : Nat → ℝ) : Prop := (3:ℝ) ≤ (((((u 0) + (u 1)) * (1/2:ℝ)) * (((u 0) + (u 1)) * (1/2:ℝ))) + ((u 4) * ((u 2) + (u 3))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 4 5 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 18) (3:ℝ) _ _ (1/2:ℝ) _ _ _ _ (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) (by norm_num) rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core2 (u0 u1 u2 u3 u4 x18 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u0 + u1))
    (ey2 : y2 = (u2 + u3))
    (ey3 : y3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey4 : y4 = (y1 * y3))
    (ey5 : y5 = (y4 * y4))
    (ey6 : y6 = (u4 * y2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = √y7)
    (ey9 : y9 = (y4 + y8))
    : y0 < y9 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h10 : y4 = 1/2*u0 + 1/2*u1 := by linear_combination ey4 + (y3)*ey1 + (u0 + u1)*ey3
  have h11 : y5 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination ey5 + (y4)*h10 + (1/2*u0 + 1/2*u1)*h10
  have h12 : y6 = u2*u4 + u3*u4 := by linear_combination ey6 + (u4)*ey2
  have h13 : y7 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination ey7 + h11 + h12
  have h14 : y9 = 1/2*u0 + 1/2*u1 + y8 := by linear_combination ey9 + h10
  have h15 : (0:ℝ) < u0 := by linear_combination h0
  have h16 : (0:ℝ) < u1 := by linear_combination h2
  have h17 : (0:ℝ) < y1 := by linear_combination h15 + h16 - ey1
  have h18 : (0:ℝ) < y3 := by linear_combination -ey3
  have h19 : (0:ℝ) < y4 := by linear_combination (mul_pos h17 h18) - ey4
  have h20 : (0:ℝ) < y5 := by linear_combination (mul_pos h19 h19) - ey5
  have h21 : (0:ℝ) < u4 := by linear_combination h8
  have h22 : (0:ℝ) < u2 := by linear_combination h4
  have h23 : (0:ℝ) < u3 := by linear_combination h6
  have h24 : (0:ℝ) < y2 := by linear_combination h22 + h23 - ey2
  have h25 : (0:ℝ) < y6 := by linear_combination (mul_pos h21 h24) - ey6
  have h26 : (0:ℝ) < y7 := by linear_combination h20 + h25 - ey7
  have h28 : y8^(2:ℕ) = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination (sqrt_rel ey8 h26.le) + h13
  have h29 : (0:ℝ) < y8 := sqrt_pos' ey8 h26
  have h30 : (0:ℝ) ≤ 1 := by norm_num
  have h31 : (0:ℝ) < -4 + 2*u0 + 2*u1 + u2*u4 + u3*u4 := by linear_combination 2*h0 + 2*h2 + (mul_pos h22 h21) + (mul_pos h23 h21)
  have h32 : (0:ℝ) < -2 + 1/2*u0 + 1/2*u1 + y8 := by have := root_add_pos (A := -2 + 1/2*u0 + 1/2*u1) (B := 1) (R := 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4) h29.le h28 h30 (by linear_combination h31); linear_combination this
  have h33 : y0 < y9 := by linear_combination h32 + ey0 - h14
  exact h33

/-- denominator exceeds two -/
def Fact2 (s u n : Nat → ℝ) : Prop := (2:ℝ) < ((((u 0) + (u 1)) * (1/2:ℝ)) + √(((((u 0) + (u 1)) * (1/2:ℝ)) * (((u 0) + (u 1)) * (1/2:ℝ))) + ((u 4) * ((u 2) + (u 3)))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 4 5 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 18) (2:ℝ) _ _ (1/2:ℝ) _ _ _ _ _ _ (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) (by norm_num) rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl

theorem core3 (u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex6 : x6 = (u0 + u1))
    (ex7 : x7 = (u2 + u3))
    (ex8 : x8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex9 : x9 = (x6 * x8))
    (ex10 : x10 = (x9 * x9))
    (ex11 : x11 = (u4 * x7))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = √x12)
    (ex14 : x14 = (x9 + x13))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (u4 * x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x16 * u2))
    (ey1 : y1 = (u0 + y0))
    (ey2 : y2 = (x16 * u3))
    (ey3 : y3 = (u1 + y2))
    (ey4 : y4 = (x16 * y1))
    (ey5 : y5 = (x16 * y3))
    (ey6 : y6 = (y4 + y5))
    : y6 = u4 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h10 : x9 = 1/2*u0 + 1/2*u1 := by linear_combination ex9 + (x8)*ex6 + (u0 + u1)*ex8
  have h11 : x10 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination ex10 + (x9)*h10 + (1/2*u0 + 1/2*u1)*h10
  have h12 : x11 = u2*u4 + u3*u4 := by linear_combination ex11 + (u4)*ex7
  have h13 : x12 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination ex12 + h11 + h12
  have h14 : x14 = 1/2*u0 + 1/2*u1 + x13 := by linear_combination ex14 + h10
  have h15 : y0 = u2*u4*x15 := by linear_combination ey0 + (u2)*ex16
  have h16 : y1 = u0 + u2*u4*x15 := by linear_combination ey1 + h15
  have h17 : y2 = u3*u4*x15 := by linear_combination ey2 + (u3)*ex16
  have h18 : y3 = u1 + u3*u4*x15 := by linear_combination ey3 + h17
  have h19 : y4 = u0*u4*x15 + u2*u4^(2:ℕ)*x15^(2:ℕ) := by linear_combination ey4 + (y1)*ex16 + (u4*x15)*h16
  have h20 : y5 = u1*u4*x15 + u3*u4^(2:ℕ)*x15^(2:ℕ) := by linear_combination ey5 + (y3)*ex16 + (u4*x15)*h18
  have h21 : y6 = u0*u4*x15 + u1*u4*x15 + u2*u4^(2:ℕ)*x15^(2:ℕ) + u3*u4^(2:ℕ)*x15^(2:ℕ) := by linear_combination ey6 + h19 + h20
  have h22 : (0:ℝ) < u0 := by linear_combination h0
  have h23 : (0:ℝ) < u1 := by linear_combination h2
  have h24 : (0:ℝ) < x6 := by linear_combination h22 + h23 - ex6
  have h25 : (0:ℝ) < x8 := by linear_combination -ex8
  have h26 : (0:ℝ) < x9 := by linear_combination (mul_pos h24 h25) - ex9
  have h27 : (0:ℝ) < x10 := by linear_combination (mul_pos h26 h26) - ex10
  have h28 : (0:ℝ) < u4 := by linear_combination h8
  have h29 : (0:ℝ) < u2 := by linear_combination h4
  have h30 : (0:ℝ) < u3 := by linear_combination h6
  have h31 : (0:ℝ) < x7 := by linear_combination h29 + h30 - ex7
  have h32 : (0:ℝ) < x11 := by linear_combination (mul_pos h28 h31) - ex11
  have h33 : (0:ℝ) < x12 := by linear_combination h27 + h32 - ex12
  have h34 : (0:ℝ) < x13 := sqrt_pos' ex13 h33
  have h35 : (0:ℝ) < x14 := by linear_combination h26 + h34 - ex14
  have h36 : (0:ℝ) < 1/2*u0 + 1/2*u1 + x13 := by linear_combination h35 + h14
  have h37 : (1/2*u0 + 1/2*u1 + x13)*x15 = 1 := by linear_combination (rcp_rel ex15 h35.ne') + (-x15)*h14
  have h39 : x13^(2:ℕ) = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination (sqrt_rel ex13 h33.le) + h13
  have h40 : 1/2*u0*u1*u4 + 1/4*u0^(2:ℕ)*u4 + 1/4*u1^(2:ℕ)*u4 + u2*u4^(2:ℕ) + u3*u4^(2:ℕ) - u4*x13^(2:ℕ) = 0 := by linear_combination ((-u4)*(x13^(0:ℕ)*(1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4)^(0:ℕ)))*h39
  have h41 : u0*u4*x15 + u1*u4*x15 + u2*u4^(2:ℕ)*x15^(2:ℕ) + u3*u4^(2:ℕ)*x15^(2:ℕ) - u4 = 0 := zero_of_mul (pow_pos h36 2).ne' (by linear_combination h40 + ((u0*u4 + u1*u4)*(1/2*u0 + 1/2*u1 + x13)^(1:ℕ)*(((1/2*u0 + 1/2*u1 + x13)*x15)^(0:ℕ)) + (u2*u4^(2:ℕ) + u3*u4^(2:ℕ))*(1/2*u0 + 1/2*u1 + x13)^(0:ℕ)*(((1/2*u0 + 1/2*u1 + x13)*x15)^(0:ℕ) + ((1/2*u0 + 1/2*u1 + x13)*x15)^(1:ℕ)))*h37)
  have h42 : y6 = u4 := by linear_combination h21 + h41
  exact h42

/-- two axis bus power balance -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 0) * ((u 0) + ((n 0) * (u 2)))) + ((n 0) * ((u 1) + ((n 0) * (u 3))))) = (u 4)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 4 5 rfl rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) _ _ _ _ _ _ _ (Graph.row wf s u 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) rfl rfl rfl rfl rfl rfl rfl

theorem core4 (u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 y0 : ℝ)
    (ex6 : x6 = (u0 + u1))
    (ex7 : x7 = (u2 + u3))
    (ex8 : x8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex9 : x9 = (x6 * x8))
    (ex10 : x10 = (x9 * x9))
    (ex11 : x11 = (u4 * x7))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = √x12)
    (ex14 : x14 = (x9 + x13))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (u4 * x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 < x16 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h15 : (0:ℝ) < u4 := by linear_combination h8
  have h16 : (0:ℝ) < u0 := by linear_combination h0
  have h17 : (0:ℝ) < u1 := by linear_combination h2
  have h18 : (0:ℝ) < x6 := by linear_combination h16 + h17 - ex6
  have h19 : (0:ℝ) < x8 := by linear_combination -ex8
  have h20 : (0:ℝ) < x9 := by linear_combination (mul_pos h18 h19) - ex9
  have h21 : (0:ℝ) < x10 := by linear_combination (mul_pos h20 h20) - ex10
  have h22 : (0:ℝ) < u2 := by linear_combination h4
  have h23 : (0:ℝ) < u3 := by linear_combination h6
  have h24 : (0:ℝ) < x7 := by linear_combination h22 + h23 - ex7
  have h25 : (0:ℝ) < x11 := by linear_combination (mul_pos h15 h24) - ex11
  have h26 : (0:ℝ) < x12 := by linear_combination h21 + h25 - ex12
  have h27 : (0:ℝ) < x13 := sqrt_pos' ex13 h26
  have h28 : (0:ℝ) < x14 := by linear_combination h20 + h27 - ex14
  have h29 : (0:ℝ) < x15 := rcp_pos ex15 h28
  have h30 : (0:ℝ) < u4*x15 := by linear_combination (mul_pos h15 h29)
  have h31 : y0 < x16 := by linear_combination h30 + ey0 - ex16
  exact h31

/-- positive current scale -/
def Fact4 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (n 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (0:ℝ) (Graph.row wf s u 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) (by norm_num)

theorem core5 (u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 y0 : ℝ)
    (ex6 : x6 = (u0 + u1))
    (ex7 : x7 = (u2 + u3))
    (ex8 : x8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex9 : x9 = (x6 * x8))
    (ex10 : x10 = (x9 * x9))
    (ex11 : x11 = (u4 * x7))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = √x12)
    (ex14 : x14 = (x9 + x13))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (u4 * x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g11 : u4 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x16 < y0 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h9 : (0:ℝ) ≤ 2 - u4 := by linear_combination g11 + ex19
  have h10 : x9 = 1/2*u0 + 1/2*u1 := by linear_combination ex9 + (x8)*ex6 + (u0 + u1)*ex8
  have h11 : x10 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination ex10 + (x9)*h10 + (1/2*u0 + 1/2*u1)*h10
  have h12 : x11 = u2*u4 + u3*u4 := by linear_combination ex11 + (u4)*ex7
  have h13 : x12 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination ex12 + h11 + h12
  have h14 : x14 = 1/2*u0 + 1/2*u1 + x13 := by linear_combination ex14 + h10
  have h15 : (0:ℝ) < u4 := by linear_combination h8
  have h16 : (0:ℝ) < u0 := by linear_combination h0
  have h17 : (0:ℝ) < u1 := by linear_combination h2
  have h18 : (0:ℝ) < x6 := by linear_combination h16 + h17 - ex6
  have h19 : (0:ℝ) < x8 := by linear_combination -ex8
  have h20 : (0:ℝ) < x9 := by linear_combination (mul_pos h18 h19) - ex9
  have h21 : (0:ℝ) < x10 := by linear_combination (mul_pos h20 h20) - ex10
  have h22 : (0:ℝ) < u2 := by linear_combination h4
  have h23 : (0:ℝ) < u3 := by linear_combination h6
  have h24 : (0:ℝ) < x7 := by linear_combination h22 + h23 - ex7
  have h25 : (0:ℝ) < x11 := by linear_combination (mul_pos h15 h24) - ex11
  have h26 : (0:ℝ) < x12 := by linear_combination h21 + h25 - ex12
  have h27 : (0:ℝ) < x13 := sqrt_pos' ex13 h26
  have h28 : (0:ℝ) < x14 := by linear_combination h20 + h27 - ex14
  have h30 : (0:ℝ) < 1/2*u0 + 1/2*u1 + x13 := by linear_combination h28 + h14
  have h31 : (1/2*u0 + 1/2*u1 + x13)*x15 = 1 := by linear_combination (rcp_rel ex15 h28.ne') + (-x15)*h14
  have h33 : x13^(2:ℕ) = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination (sqrt_rel ex13 h26.le) + h13
  have h34 : (0:ℝ) ≤ 1 := by norm_num
  have h35 : (0:ℝ) < u0 + u1 + u2 + u3 - u4 := by linear_combination h16 + h17 + 1/2*(mul_nonneg h15.le h4) + 1/2*(mul_nonneg h15.le h6) + 1/2*(mul_nonneg h22.le h9) + 1/2*(mul_nonneg h23.le h9)
  have h36 : (0:ℝ) < u0*u4 + u1*u4 + u2*u4 + u3*u4 - u4^(2:ℕ) := by linear_combination (mul_pos h15 h35)
  have h37 : (0:ℝ) < 1/2*u0 + 1/2*u1 - u4 + x13 := by have := root_add_pos (A := 1/2*u0 + 1/2*u1 - u4) (B := 1) (R := 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4) h27.le h33 h34 (by linear_combination h36); linear_combination this
  have h38 : (0:ℝ) < 1 - u4*x15 := pos_of_mul (pow_pos h30 1) (by linear_combination h37 + (-((-u4)*(1/2*u0 + 1/2*u1 + x13)^(0:ℕ)*(((1/2*u0 + 1/2*u1 + x13)*x15)^(0:ℕ))))*h31)
  have h39 : x16 < y0 := by linear_combination h38 + ex16 - ey0
  exact h39

/-- current stays below full scale -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 0) < (1:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (1:ℝ) (Graph.row wf s u 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 19 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) (h.get 11 ⟨.le, 5, 19⟩ rfl) (by norm_num)

theorem core6 (u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 y0 y1 y2 : ℝ)
    (ex6 : x6 = (u0 + u1))
    (ex7 : x7 = (u2 + u3))
    (ex8 : x8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex9 : x9 = (x6 * x8))
    (ex10 : x10 = (x9 * x9))
    (ex11 : x11 = (u4 * x7))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = √x12)
    (ex14 : x14 = (x9 + x13))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (u4 * x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x16 * u2))
    (ey2 : y2 = (u0 + y1))
    : y0 < y2 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h15 : y1 = u2*u4*x15 := by linear_combination ey1 + (u2)*ex16
  have h16 : y2 = u0 + u2*u4*x15 := by linear_combination ey2 + h15
  have h17 : (0:ℝ) < u0 := by linear_combination h0
  have h18 : (0:ℝ) < u2 := by linear_combination h4
  have h19 : (0:ℝ) < u4 := by linear_combination h8
  have h20 : (0:ℝ) < u1 := by linear_combination h2
  have h21 : (0:ℝ) < x6 := by linear_combination h17 + h20 - ex6
  have h22 : (0:ℝ) < x8 := by linear_combination -ex8
  have h23 : (0:ℝ) < x9 := by linear_combination (mul_pos h21 h22) - ex9
  have h24 : (0:ℝ) < x10 := by linear_combination (mul_pos h23 h23) - ex10
  have h25 : (0:ℝ) < u3 := by linear_combination h6
  have h26 : (0:ℝ) < x7 := by linear_combination h18 + h25 - ex7
  have h27 : (0:ℝ) < x11 := by linear_combination (mul_pos h19 h26) - ex11
  have h28 : (0:ℝ) < x12 := by linear_combination h24 + h27 - ex12
  have h29 : (0:ℝ) < x13 := sqrt_pos' ex13 h28
  have h30 : (0:ℝ) < x14 := by linear_combination h23 + h29 - ex14
  have h31 : (0:ℝ) < x15 := rcp_pos ex15 h30
  have h32 : (0:ℝ) < u0 + u2*u4*x15 := by linear_combination h17 + (mul_pos (mul_pos h18 h19) h31)
  have h33 : y0 < y2 := by linear_combination h32 + ey0 - h16
  exact h33

/-- axis zero remains active -/
def Fact6 (s u n : Nat → ℝ) : Prop := (0:ℝ) < ((u 0) + ((n 0) * (u 2)))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl)]
  exact core6 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (0:ℝ) _ _ (Graph.row wf s u 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) (by norm_num) rfl rfl

theorem core7 (u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 y0 y1 y2 : ℝ)
    (ex6 : x6 = (u0 + u1))
    (ex7 : x7 = (u2 + u3))
    (ex8 : x8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex9 : x9 = (x6 * x8))
    (ex10 : x10 = (x9 * x9))
    (ex11 : x11 = (u4 * x7))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = √x12)
    (ex14 : x14 = (x9 + x13))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (u4 * x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x16 * u3))
    (ey2 : y2 = (u1 + y1))
    : y0 < y2 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h15 : y1 = u3*u4*x15 := by linear_combination ey1 + (u3)*ex16
  have h16 : y2 = u1 + u3*u4*x15 := by linear_combination ey2 + h15
  have h17 : (0:ℝ) < u1 := by linear_combination h2
  have h18 : (0:ℝ) < u3 := by linear_combination h6
  have h19 : (0:ℝ) < u4 := by linear_combination h8
  have h20 : (0:ℝ) < u0 := by linear_combination h0
  have h21 : (0:ℝ) < x6 := by linear_combination h20 + h17 - ex6
  have h22 : (0:ℝ) < x8 := by linear_combination -ex8
  have h23 : (0:ℝ) < x9 := by linear_combination (mul_pos h21 h22) - ex9
  have h24 : (0:ℝ) < x10 := by linear_combination (mul_pos h23 h23) - ex10
  have h25 : (0:ℝ) < u2 := by linear_combination h4
  have h26 : (0:ℝ) < x7 := by linear_combination h25 + h18 - ex7
  have h27 : (0:ℝ) < x11 := by linear_combination (mul_pos h19 h26) - ex11
  have h28 : (0:ℝ) < x12 := by linear_combination h24 + h27 - ex12
  have h29 : (0:ℝ) < x13 := sqrt_pos' ex13 h28
  have h30 : (0:ℝ) < x14 := by linear_combination h23 + h29 - ex14
  have h31 : (0:ℝ) < x15 := rcp_pos ex15 h30
  have h32 : (0:ℝ) < u1 + u3*u4*x15 := by linear_combination h17 + (mul_pos (mul_pos h18 h19) h31)
  have h33 : y0 < y2 := by linear_combination h32 + ey0 - h16
  exact h33

/-- axis one remains active -/
def Fact7 (s u n : Nat → ℝ) : Prop := (0:ℝ) < ((u 1) + ((n 0) * (u 3)))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl)]
  exact core7 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (0:ℝ) _ _ (Graph.row wf s u 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) (by norm_num) rfl rfl

theorem core8 (u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 U0 U1 U2 U3 U4 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X18 : ℝ)
    (ex6 : x6 = (u0 + u1))
    (ex7 : x7 = (u2 + u3))
    (ex8 : x8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex9 : x9 = (x6 * x8))
    (ex10 : x10 = (x9 * x9))
    (ex11 : x11 = (u4 * x7))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = √x12)
    (ex14 : x14 = (x9 + x13))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (u4 * x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU3 : U3 = u3)
    (eX6 : X6 = (U0 + U1))
    (eX7 : X7 = (U2 + U3))
    (eX8 : X8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (eX9 : X9 = (X6 * X8))
    (eX10 : X10 = (X9 * X9))
    (eX11 : X11 = (U4 * X7))
    (eX12 : X12 = (X10 + X11))
    (eX13 : X13 = √X12)
    (eX14 : X14 = (X9 + X13))
    (eX15 : X15 = X14⁻¹)
    (eX16 : X16 = (U4 * X15))
    (eX18 : X18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (G10 : X18 ≤ U4 + ((0:ℕ):ℝ)/2^0)
    (hl : u4 ≤ U4)
    : x16 ≤ X16 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h10 : (0:ℝ) ≤ -1 + U4 := by linear_combination G10 - eX18
  have h12 : (0:ℝ) ≤ U4 - u4 := by linear_combination hl
  have h13 : x9 = 1/2*u0 + 1/2*u1 := by linear_combination ex9 + (x8)*ex6 + (u0 + u1)*ex8
  have h14 : x10 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination ex10 + (x9)*h13 + (1/2*u0 + 1/2*u1)*h13
  have h15 : x11 = u2*u4 + u3*u4 := by linear_combination ex11 + (u4)*ex7
  have h16 : x12 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination ex12 + h14 + h15
  have h17 : x14 = 1/2*u0 + 1/2*u1 + x13 := by linear_combination ex14 + h13
  have h18 : X6 = u0 + u1 := by linear_combination eX6 + eU0 + eU1
  have h19 : X9 = 1/2*u0 + 1/2*u1 := by linear_combination eX9 + (X8)*h18 + (u0 + u1)*eX8
  have h20 : X10 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination eX10 + (X9)*h19 + (1/2*u0 + 1/2*u1)*h19
  have h21 : X7 = u2 + u3 := by linear_combination eX7 + eU2 + eU3
  have h22 : X11 = U4*u2 + U4*u3 := by linear_combination eX11 + (U4)*h21
  have h23 : X12 = U4*u2 + U4*u3 + 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination eX12 + h20 + h22
  have h24 : (0:ℝ) < U4 := by linear_combination h10
  have h25 : (0:ℝ) < u2 := by linear_combination h4
  have h26 : (0:ℝ) < u3 := by linear_combination h6
  have h27 : (0:ℝ) < u4 := by linear_combination h8
  have h33 : X14 = X13 + 1/2*u0 + 1/2*u1 := by linear_combination eX14 + h19
  have h34 : (0:ℝ) < u0 := by linear_combination h0
  have h35 : (0:ℝ) < U0 := by linear_combination h34 - eU0
  have h36 : (0:ℝ) < u1 := by linear_combination h2
  have h37 : (0:ℝ) < U1 := by linear_combination h36 - eU1
  have h38 : (0:ℝ) < X6 := by linear_combination h35 + h37 - eX6
  have h39 : (0:ℝ) < X8 := by linear_combination -eX8
  have h40 : (0:ℝ) < X9 := by linear_combination (mul_pos h38 h39) - eX9
  have h41 : (0:ℝ) < X10 := by linear_combination (mul_pos h40 h40) - eX10
  have h42 : (0:ℝ) < U2 := by linear_combination h25 - eU2
  have h43 : (0:ℝ) < U3 := by linear_combination h26 - eU3
  have h44 : (0:ℝ) < X7 := by linear_combination h42 + h43 - eX7
  have h45 : (0:ℝ) < X11 := by linear_combination (mul_pos h24 h44) - eX11
  have h46 : (0:ℝ) < X12 := by linear_combination h41 + h45 - eX12
  have h47 : (0:ℝ) < X13 := sqrt_pos' eX13 h46
  have h48 : (0:ℝ) < X14 := by linear_combination h40 + h47 - eX14
  have h50 : (0:ℝ) < x6 := by linear_combination h34 + h36 - ex6
  have h51 : (0:ℝ) < x8 := by linear_combination -ex8
  have h52 : (0:ℝ) < x9 := by linear_combination (mul_pos h50 h51) - ex9
  have h53 : (0:ℝ) < x10 := by linear_combination (mul_pos h52 h52) - ex10
  have h54 : (0:ℝ) < x7 := by linear_combination h25 + h26 - ex7
  have h55 : (0:ℝ) < x11 := by linear_combination (mul_pos h27 h54) - ex11
  have h56 : (0:ℝ) < x12 := by linear_combination h53 + h55 - ex12
  have h57 : (0:ℝ) < x13 := sqrt_pos' ex13 h56
  have h58 : (0:ℝ) < x14 := by linear_combination h52 + h57 - ex14
  have h60 : (0:ℝ) < X13 + 1/2*u0 + 1/2*u1 := by linear_combination h48 + h33
  have h61 : (X13 + 1/2*u0 + 1/2*u1)*X15 = 1 := by linear_combination (rcp_rel eX15 h48.ne') + (-X15)*h33
  have h62 : (0:ℝ) < 1/2*u0 + 1/2*u1 + x13 := by linear_combination h58 + h17
  have h63 : (1/2*u0 + 1/2*u1 + x13)*x15 = 1 := by linear_combination (rcp_rel ex15 h58.ne') + (-x15)*h17
  have h65 : x13^(2:ℕ) = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination (sqrt_rel ex13 h56.le) + h16
  have h67 : X13^(2:ℕ) = U4*u2 + U4*u3 + 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination (sqrt_rel eX13 h46.le) + h23
  have h68 : (0:ℝ) ≤ 1/2*U4*u0 + 1/2*U4*u1 + U4*x13 - 1/2*u0*u4 - 1/2*u1*u4 := by linear_combination (mul_pos h24 h57) + 1/2*(mul_nonneg h34.le h12) + 1/2*(mul_nonneg h36.le h12)
  have h69 : (0:ℝ) ≤ u0*u1 + u0*x13 + 1/2*u0^(2:ℕ) + u1*x13 + 1/2*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination 1/2*(pow_pos h34 2) + (mul_pos h34 h36) + (mul_pos h34 h57) + 1/2*(pow_pos h36 2) + (mul_pos h36 h57) + (mul_pos h25 h27) + (mul_pos h26 h27)
  have h70 : (0:ℝ) ≤ U4*u0*u1 + U4*u0*x13 + 1/2*U4*u0^(2:ℕ) + U4*u1*x13 + 1/2*U4*u1^(2:ℕ) + U4*u2*u4 + U4*u3*u4 - u0*u1*u4 - u0*u4*x13 - 1/2*u0^(2:ℕ)*u4 - u1*u4*x13 - 1/2*u1^(2:ℕ)*u4 - u2*u4^(2:ℕ) - u3*u4^(2:ℕ) := by linear_combination (mul_nonneg h12 h69)
  have h71 : (0:ℝ) ≤ -U4*u0*u1*u4 - U4*u0*u4*x13 - 1/2*U4*u0^(2:ℕ)*u4 - U4*u1*u4*x13 - 1/2*U4*u1^(2:ℕ)*u4 - U4*u2*u4^(2:ℕ) - U4*u3*u4^(2:ℕ) + U4^(2:ℕ)*u0*u1 + U4^(2:ℕ)*u0*x13 + 1/2*U4^(2:ℕ)*u0^(2:ℕ) + U4^(2:ℕ)*u1*x13 + 1/2*U4^(2:ℕ)*u1^(2:ℕ) + U4^(2:ℕ)*u2*u4 + U4^(2:ℕ)*u3*u4 := by linear_combination (mul_nonneg h24.le h70)
  have h72 : (0:ℝ) ≤ -U4*u0*u1*u4 - U4*u0*u4*x13 - 1/2*U4*u0^(2:ℕ)*u4 - U4*u1*u4*x13 - 1/2*U4*u1^(2:ℕ)*u4 - U4*u2*u4^(2:ℕ) - U4*u3*u4^(2:ℕ) + 1/2*U4^(2:ℕ)*u0*u1 + U4^(2:ℕ)*u0*x13 + 1/4*U4^(2:ℕ)*u0^(2:ℕ) + U4^(2:ℕ)*u1*x13 + 1/4*U4^(2:ℕ)*u1^(2:ℕ) + U4^(2:ℕ)*x13^(2:ℕ) := by linear_combination h71 + (-((U4^(2:ℕ))*(x13^(0:ℕ)*(1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4)^(0:ℕ))))*h65
  have h73 : (0:ℝ) ≤ 1/2*U4*u0 + 1/2*U4*u1 + U4*x13 - X13*u4 - 1/2*u0*u4 - 1/2*u1*u4 := by have := add_root (A := 1/2*U4*u0 + 1/2*U4*u1 + U4*x13 - 1/2*u0*u4 - 1/2*u1*u4) (B := -u4) (R := U4*u2 + U4*u3 + 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ)) h67 h68 (by linear_combination h72); linear_combination this
  have h74 : (0:ℝ) ≤ U4 - X13*u4*x15 - 1/2*u0*u4*x15 - 1/2*u1*u4*x15 := nonneg_of_mul (pow_pos h62 1) (by linear_combination h73 + (-((-X13*u4 - 1/2*u0*u4 - 1/2*u1*u4)*(1/2*u0 + 1/2*u1 + x13)^(0:ℕ)*(((1/2*u0 + 1/2*u1 + x13)*x15)^(0:ℕ))))*h63)
  have h75 : (0:ℝ) ≤ U4*X15 - u4*x15 := nonneg_of_mul (pow_pos h60 1) (by linear_combination h74 + (-((U4)*(X13 + 1/2*u0 + 1/2*u1)^(0:ℕ)*(((X13 + 1/2*u0 + 1/2*u1)*X15)^(0:ℕ))))*h61)
  have h76 : x16 ≤ X16 := by linear_combination h75 + ex16 - eX16
  exact h76

/-- scale grows with budget -/
def Fact8 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 4 → u' i = u i) → u 4 ≤ u' 4 → (n 0) ≤ (n' 0)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact8 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact8
  intro hs hu le
  exact core8 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 18) (Graph.row wf s u 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) ((Graph.input wf s' u' 3 4 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 4 rfl rfl).symm)) (Graph.row wf s' u' 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s' u' 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s' u' 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s' u' 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s' u' 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s' u' 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s' u' 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s' u' 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s' u' 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s' u' 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s' u' 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s' u' 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h'.get 10 ⟨.ge, 5, 18⟩ rfl) ((Graph.input wf s u 4 5 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 4 5 rfl rfl).symm))

theorem core9 (u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 U0 U1 U2 U3 U4 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X18 : ℝ)
    (ex6 : x6 = (u0 + u1))
    (ex7 : x7 = (u2 + u3))
    (ex8 : x8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex9 : x9 = (x6 * x8))
    (ex10 : x10 = (x9 * x9))
    (ex11 : x11 = (u4 * x7))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = √x12)
    (ex14 : x14 = (x9 + x13))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (u4 * x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eX6 : X6 = (U0 + U1))
    (eX7 : X7 = (U2 + U3))
    (eX8 : X8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (eX9 : X9 = (X6 * X8))
    (eX10 : X10 = (X9 * X9))
    (eX11 : X11 = (U4 * X7))
    (eX12 : X12 = (X10 + X11))
    (eX13 : X13 = √X12)
    (eX14 : X14 = (X9 + X13))
    (eX15 : X15 = X14⁻¹)
    (eX16 : X16 = (U4 * X15))
    (eX18 : X18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (G2 : X18 ≤ U0 + ((0:ℕ):ℝ)/2^0)
    (hl : u0 ≤ U0)
    : X16 ≤ x16 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h10 : (0:ℝ) ≤ -1 + U0 := by linear_combination G2 - eX18
  have h12 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
  have h13 : X6 = U0 + u1 := by linear_combination eX6 + eU1
  have h14 : X9 = 1/2*U0 + 1/2*u1 := by linear_combination eX9 + (X8)*h13 + (U0 + u1)*eX8
  have h15 : X10 = 1/2*U0*u1 + 1/4*U0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination eX10 + (X9)*h14 + (1/2*U0 + 1/2*u1)*h14
  have h16 : X7 = u2 + u3 := by linear_combination eX7 + eU2 + eU3
  have h17 : X11 = u2*u4 + u3*u4 := by linear_combination eX11 + (X7)*eU4 + (u4)*h16
  have h18 : X12 = 1/2*U0*u1 + 1/4*U0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination eX12 + h15 + h17
  have h19 : X14 = 1/2*U0 + X13 + 1/2*u1 := by linear_combination eX14 + h14
  have h20 : X16 = X15*u4 := by linear_combination eX16 + (X15)*eU4
  have h21 : x9 = 1/2*u0 + 1/2*u1 := by linear_combination ex9 + (x8)*ex6 + (u0 + u1)*ex8
  have h22 : x10 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination ex10 + (x9)*h21 + (1/2*u0 + 1/2*u1)*h21
  have h23 : x11 = u2*u4 + u3*u4 := by linear_combination ex11 + (u4)*ex7
  have h24 : x12 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination ex12 + h22 + h23
  have h25 : (0:ℝ) < U0 := by linear_combination h10
  have h26 : (0:ℝ) < u1 := by linear_combination h2
  have h27 : (0:ℝ) < u0 := by linear_combination h0
  have h28 : (0:ℝ) ≤ 1/4*U0 + 1/4*u0 + 1/2*u1 := by linear_combination 1/4*h25 + 1/4*h27 + 1/2*h26
  have h29 : (0:ℝ) ≤ 1/2*U0*u1 + 1/4*U0^(2:ℕ) - 1/2*u0*u1 - 1/4*u0^(2:ℕ) := by linear_combination (mul_nonneg h12 h28)
  have h30 : x12 ≤ X12 := by linear_combination h29 + h24 - h18
  have h31 : x13 ≤ X13 := by rw [ex13, eX13]; exact Real.sqrt_le_sqrt h30
  have h32 : (0:ℝ) ≤ X13 - x13 := by linear_combination h31
  have h33 : x14 = 1/2*u0 + 1/2*u1 + x13 := by linear_combination ex14 + h21
  have h34 : (0:ℝ) < u4 := by linear_combination h8
  have h35 : (0:ℝ) < x6 := by linear_combination h27 + h26 - ex6
  have h36 : (0:ℝ) < x8 := by linear_combination -ex8
  have h37 : (0:ℝ) < x9 := by linear_combination (mul_pos h35 h36) - ex9
  have h38 : (0:ℝ) < x10 := by linear_combination (mul_pos h37 h37) - ex10
  have h39 : (0:ℝ) < u2 := by linear_combination h4
  have h40 : (0:ℝ) < u3 := by linear_combination h6
  have h41 : (0:ℝ) < x7 := by linear_combination h39 + h40 - ex7
  have h42 : (0:ℝ) < x11 := by linear_combination (mul_pos h34 h41) - ex11
  have h43 : (0:ℝ) < x12 := by linear_combination h38 + h42 - ex12
  have h44 : (0:ℝ) < x13 := sqrt_pos' ex13 h43
  have h45 : (0:ℝ) < x14 := by linear_combination h37 + h44 - ex14
  have h47 : (0:ℝ) < U1 := by linear_combination h26 - eU1
  have h48 : (0:ℝ) < X6 := by linear_combination h25 + h47 - eX6
  have h49 : (0:ℝ) < X8 := by linear_combination -eX8
  have h50 : (0:ℝ) < X9 := by linear_combination (mul_pos h48 h49) - eX9
  have h51 : (0:ℝ) < X10 := by linear_combination (mul_pos h50 h50) - eX10
  have h52 : (0:ℝ) < U4 := by linear_combination h34 - eU4
  have h53 : (0:ℝ) < U2 := by linear_combination h39 - eU2
  have h54 : (0:ℝ) < U3 := by linear_combination h40 - eU3
  have h55 : (0:ℝ) < X7 := by linear_combination h53 + h54 - eX7
  have h56 : (0:ℝ) < X11 := by linear_combination (mul_pos h52 h55) - eX11
  have h57 : (0:ℝ) < X12 := by linear_combination h51 + h56 - eX12
  have h58 : (0:ℝ) < X13 := sqrt_pos' eX13 h57
  have h59 : (0:ℝ) < X14 := by linear_combination h50 + h58 - eX14
  have h61 : (0:ℝ) < 1/2*U0 + X13 + 1/2*u1 := by linear_combination h59 + h19
  have h62 : (1/2*U0 + X13 + 1/2*u1)*X15 = 1 := by linear_combination (rcp_rel eX15 h59.ne') + (-X15)*h19
  have h63 : (0:ℝ) < 1/2*u0 + 1/2*u1 + x13 := by linear_combination h45 + h33
  have h64 : (1/2*u0 + 1/2*u1 + x13)*x15 = 1 := by linear_combination (rcp_rel ex15 h45.ne') + (-x15)*h33
  have h69 : (0:ℝ) ≤ 1/2*U0 + X13 - 1/2*u0 - x13 := by linear_combination 1/2*h12 + h32
  have h70 : (0:ℝ) ≤ 1/2*U0*u4 + X13*u4 - 1/2*u0*u4 - u4*x13 := by linear_combination (mul_nonneg h34.le h69)
  have h71 : (0:ℝ) ≤ 1/2*U0*u4*x15 + X13*u4*x15 + 1/2*u1*u4*x15 - u4 := nonneg_of_mul (pow_pos h63 1) (by linear_combination h70 + (-((1/2*U0*u4 + X13*u4 + 1/2*u1*u4)*(1/2*u0 + 1/2*u1 + x13)^(0:ℕ)*(((1/2*u0 + 1/2*u1 + x13)*x15)^(0:ℕ))))*h64)
  have h72 : (0:ℝ) ≤ -X15*u4 + u4*x15 := nonneg_of_mul (pow_pos h61 1) (by linear_combination h71 + (-((-u4)*(1/2*U0 + X13 + 1/2*u1)^(0:ℕ)*(((1/2*U0 + X13 + 1/2*u1)*X15)^(0:ℕ))))*h62)
  have h73 : X16 ≤ x16 := by linear_combination h72 + h20 - ex16
  exact h73

/-- scale falls with M0 -/
def Fact9 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n' 0) ≤ (n 0)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact9 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact9
  intro hs hu le
  exact core9 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 18) (Graph.row wf s u 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) ((Graph.input wf s' u' 3 4 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 5 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 5 rfl rfl).symm)) (Graph.row wf s' u' 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s' u' 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s' u' 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s' u' 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s' u' 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s' u' 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s' u' 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s' u' 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s' u' 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s' u' 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s' u' 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s' u' 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h'.get 2 ⟨.ge, 1, 18⟩ rfl) ((Graph.input wf s u 0 1 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 1 rfl rfl).symm))

theorem core10 (u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 U0 U1 U2 U3 U4 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X18 : ℝ)
    (ex6 : x6 = (u0 + u1))
    (ex7 : x7 = (u2 + u3))
    (ex8 : x8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex9 : x9 = (x6 * x8))
    (ex10 : x10 = (x9 * x9))
    (ex11 : x11 = (u4 * x7))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = √x12)
    (ex14 : x14 = (x9 + x13))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (u4 * x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU2 : U2 = u2)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eX6 : X6 = (U0 + U1))
    (eX7 : X7 = (U2 + U3))
    (eX8 : X8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (eX9 : X9 = (X6 * X8))
    (eX10 : X10 = (X9 * X9))
    (eX11 : X11 = (U4 * X7))
    (eX12 : X12 = (X10 + X11))
    (eX13 : X13 = √X12)
    (eX14 : X14 = (X9 + X13))
    (eX15 : X15 = X14⁻¹)
    (eX16 : X16 = (U4 * X15))
    (eX18 : X18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (G4 : X18 ≤ U1 + ((0:ℕ):ℝ)/2^0)
    (hl : u1 ≤ U1)
    : X16 ≤ x16 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h10 : (0:ℝ) ≤ -1 + U1 := by linear_combination G4 - eX18
  have h12 : (0:ℝ) ≤ U1 - u1 := by linear_combination hl
  have h13 : X6 = U1 + u0 := by linear_combination eX6 + eU0
  have h14 : X9 = 1/2*U1 + 1/2*u0 := by linear_combination eX9 + (X8)*h13 + (U1 + u0)*eX8
  have h15 : X10 = 1/2*U1*u0 + 1/4*U1^(2:ℕ) + 1/4*u0^(2:ℕ) := by linear_combination eX10 + (X9)*h14 + (1/2*U1 + 1/2*u0)*h14
  have h16 : X7 = u2 + u3 := by linear_combination eX7 + eU2 + eU3
  have h17 : X11 = u2*u4 + u3*u4 := by linear_combination eX11 + (X7)*eU4 + (u4)*h16
  have h18 : X12 = 1/2*U1*u0 + 1/4*U1^(2:ℕ) + 1/4*u0^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination eX12 + h15 + h17
  have h19 : X14 = 1/2*U1 + X13 + 1/2*u0 := by linear_combination eX14 + h14
  have h20 : X16 = X15*u4 := by linear_combination eX16 + (X15)*eU4
  have h21 : x9 = 1/2*u0 + 1/2*u1 := by linear_combination ex9 + (x8)*ex6 + (u0 + u1)*ex8
  have h22 : x10 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination ex10 + (x9)*h21 + (1/2*u0 + 1/2*u1)*h21
  have h23 : x11 = u2*u4 + u3*u4 := by linear_combination ex11 + (u4)*ex7
  have h24 : x12 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination ex12 + h22 + h23
  have h25 : (0:ℝ) < U1 := by linear_combination h10
  have h26 : (0:ℝ) < u0 := by linear_combination h0
  have h27 : (0:ℝ) < u1 := by linear_combination h2
  have h28 : (0:ℝ) ≤ 1/4*U1 + 1/2*u0 + 1/4*u1 := by linear_combination 1/4*h25 + 1/2*h26 + 1/4*h27
  have h29 : (0:ℝ) ≤ 1/2*U1*u0 + 1/4*U1^(2:ℕ) - 1/2*u0*u1 - 1/4*u1^(2:ℕ) := by linear_combination (mul_nonneg h12 h28)
  have h30 : x12 ≤ X12 := by linear_combination h29 + h24 - h18
  have h31 : x13 ≤ X13 := by rw [ex13, eX13]; exact Real.sqrt_le_sqrt h30
  have h32 : (0:ℝ) ≤ X13 - x13 := by linear_combination h31
  have h33 : x14 = 1/2*u0 + 1/2*u1 + x13 := by linear_combination ex14 + h21
  have h34 : (0:ℝ) < u4 := by linear_combination h8
  have h35 : (0:ℝ) < x6 := by linear_combination h26 + h27 - ex6
  have h36 : (0:ℝ) < x8 := by linear_combination -ex8
  have h37 : (0:ℝ) < x9 := by linear_combination (mul_pos h35 h36) - ex9
  have h38 : (0:ℝ) < x10 := by linear_combination (mul_pos h37 h37) - ex10
  have h39 : (0:ℝ) < u2 := by linear_combination h4
  have h40 : (0:ℝ) < u3 := by linear_combination h6
  have h41 : (0:ℝ) < x7 := by linear_combination h39 + h40 - ex7
  have h42 : (0:ℝ) < x11 := by linear_combination (mul_pos h34 h41) - ex11
  have h43 : (0:ℝ) < x12 := by linear_combination h38 + h42 - ex12
  have h44 : (0:ℝ) < x13 := sqrt_pos' ex13 h43
  have h45 : (0:ℝ) < x14 := by linear_combination h37 + h44 - ex14
  have h47 : (0:ℝ) < U0 := by linear_combination h26 - eU0
  have h48 : (0:ℝ) < X6 := by linear_combination h47 + h25 - eX6
  have h49 : (0:ℝ) < X8 := by linear_combination -eX8
  have h50 : (0:ℝ) < X9 := by linear_combination (mul_pos h48 h49) - eX9
  have h51 : (0:ℝ) < X10 := by linear_combination (mul_pos h50 h50) - eX10
  have h52 : (0:ℝ) < U4 := by linear_combination h34 - eU4
  have h53 : (0:ℝ) < U2 := by linear_combination h39 - eU2
  have h54 : (0:ℝ) < U3 := by linear_combination h40 - eU3
  have h55 : (0:ℝ) < X7 := by linear_combination h53 + h54 - eX7
  have h56 : (0:ℝ) < X11 := by linear_combination (mul_pos h52 h55) - eX11
  have h57 : (0:ℝ) < X12 := by linear_combination h51 + h56 - eX12
  have h58 : (0:ℝ) < X13 := sqrt_pos' eX13 h57
  have h59 : (0:ℝ) < X14 := by linear_combination h50 + h58 - eX14
  have h61 : (0:ℝ) < 1/2*U1 + X13 + 1/2*u0 := by linear_combination h59 + h19
  have h62 : (1/2*U1 + X13 + 1/2*u0)*X15 = 1 := by linear_combination (rcp_rel eX15 h59.ne') + (-X15)*h19
  have h63 : (0:ℝ) < 1/2*u0 + 1/2*u1 + x13 := by linear_combination h45 + h33
  have h64 : (1/2*u0 + 1/2*u1 + x13)*x15 = 1 := by linear_combination (rcp_rel ex15 h45.ne') + (-x15)*h33
  have h69 : (0:ℝ) ≤ 1/2*U1 + X13 - 1/2*u1 - x13 := by linear_combination 1/2*h12 + h32
  have h70 : (0:ℝ) ≤ 1/2*U1*u4 + X13*u4 - 1/2*u1*u4 - u4*x13 := by linear_combination (mul_nonneg h34.le h69)
  have h71 : (0:ℝ) ≤ 1/2*U1*u4*x15 + X13*u4*x15 + 1/2*u0*u4*x15 - u4 := nonneg_of_mul (pow_pos h63 1) (by linear_combination h70 + (-((1/2*U1*u4 + X13*u4 + 1/2*u0*u4)*(1/2*u0 + 1/2*u1 + x13)^(0:ℕ)*(((1/2*u0 + 1/2*u1 + x13)*x15)^(0:ℕ))))*h64)
  have h72 : (0:ℝ) ≤ -X15*u4 + u4*x15 := nonneg_of_mul (pow_pos h61 1) (by linear_combination h71 + (-((-u4)*(1/2*U1 + X13 + 1/2*u0)^(0:ℕ)*(((1/2*U1 + X13 + 1/2*u0)*X15)^(0:ℕ))))*h62)
  have h73 : X16 ≤ x16 := by linear_combination h72 + h20 - ex16
  exact h73

/-- scale falls with M1 -/
def Fact10 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 1 → u' i = u i) → u 1 ≤ u' 1 → (n' 0) ≤ (n 0)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact10 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact10
  intro hs hu le
  exact core10 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 18) (Graph.row wf s u 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) ((Graph.input wf s' u' 3 4 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 5 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 5 rfl rfl).symm)) (Graph.row wf s' u' 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s' u' 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s' u' 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s' u' 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s' u' 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s' u' 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s' u' 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s' u' 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s' u' 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s' u' 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s' u' 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s' u' 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h'.get 4 ⟨.ge, 2, 18⟩ rfl) ((Graph.input wf s u 1 2 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 1 2 rfl rfl).symm))

theorem core11 (u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 U0 U1 U2 U3 U4 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X18 : ℝ)
    (ex6 : x6 = (u0 + u1))
    (ex7 : x7 = (u2 + u3))
    (ex8 : x8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex9 : x9 = (x6 * x8))
    (ex10 : x10 = (x9 * x9))
    (ex11 : x11 = (u4 * x7))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = √x12)
    (ex14 : x14 = (x9 + x13))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (u4 * x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eX6 : X6 = (U0 + U1))
    (eX7 : X7 = (U2 + U3))
    (eX8 : X8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (eX9 : X9 = (X6 * X8))
    (eX10 : X10 = (X9 * X9))
    (eX11 : X11 = (U4 * X7))
    (eX12 : X12 = (X10 + X11))
    (eX13 : X13 = √X12)
    (eX14 : X14 = (X9 + X13))
    (eX15 : X15 = X14⁻¹)
    (eX16 : X16 = (U4 * X15))
    (eX18 : X18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (G6 : X18 ≤ U2 + ((0:ℕ):ℝ)/2^0)
    (hl : u2 ≤ U2)
    : X16 ≤ x16 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h10 : (0:ℝ) ≤ -1 + U2 := by linear_combination G6 - eX18
  have h12 : (0:ℝ) ≤ U2 - u2 := by linear_combination hl
  have h13 : X6 = u0 + u1 := by linear_combination eX6 + eU0 + eU1
  have h14 : X9 = 1/2*u0 + 1/2*u1 := by linear_combination eX9 + (X8)*h13 + (u0 + u1)*eX8
  have h15 : X10 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination eX10 + (X9)*h14 + (1/2*u0 + 1/2*u1)*h14
  have h16 : X7 = U2 + u3 := by linear_combination eX7 + eU3
  have h17 : X11 = U2*u4 + u3*u4 := by linear_combination eX11 + (X7)*eU4 + (u4)*h16
  have h18 : X12 = U2*u4 + 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u3*u4 := by linear_combination eX12 + h15 + h17
  have h19 : X14 = X13 + 1/2*u0 + 1/2*u1 := by linear_combination eX14 + h14
  have h20 : X16 = X15*u4 := by linear_combination eX16 + (X15)*eU4
  have h21 : x9 = 1/2*u0 + 1/2*u1 := by linear_combination ex9 + (x8)*ex6 + (u0 + u1)*ex8
  have h22 : x10 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination ex10 + (x9)*h21 + (1/2*u0 + 1/2*u1)*h21
  have h23 : x11 = u2*u4 + u3*u4 := by linear_combination ex11 + (u4)*ex7
  have h24 : x12 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination ex12 + h22 + h23
  have h25 : (0:ℝ) < U2 := by linear_combination h10
  have h26 : (0:ℝ) < u4 := by linear_combination h8
  have h27 : (0:ℝ) < u2 := by linear_combination h4
  have h28 : (0:ℝ) ≤ U2*u4 - u2*u4 := by linear_combination (mul_nonneg h26.le h12)
  have h29 : x12 ≤ X12 := by linear_combination h28 + h24 - h18
  have h30 : x13 ≤ X13 := by rw [ex13, eX13]; exact Real.sqrt_le_sqrt h29
  have h31 : (0:ℝ) ≤ X13 - x13 := by linear_combination h30
  have h32 : x14 = 1/2*u0 + 1/2*u1 + x13 := by linear_combination ex14 + h21
  have h33 : (0:ℝ) < u0 := by linear_combination h0
  have h34 : (0:ℝ) < u1 := by linear_combination h2
  have h35 : (0:ℝ) < x6 := by linear_combination h33 + h34 - ex6
  have h36 : (0:ℝ) < x8 := by linear_combination -ex8
  have h37 : (0:ℝ) < x9 := by linear_combination (mul_pos h35 h36) - ex9
  have h38 : (0:ℝ) < x10 := by linear_combination (mul_pos h37 h37) - ex10
  have h39 : (0:ℝ) < u3 := by linear_combination h6
  have h40 : (0:ℝ) < x7 := by linear_combination h27 + h39 - ex7
  have h41 : (0:ℝ) < x11 := by linear_combination (mul_pos h26 h40) - ex11
  have h42 : (0:ℝ) < x12 := by linear_combination h38 + h41 - ex12
  have h43 : (0:ℝ) < x13 := sqrt_pos' ex13 h42
  have h44 : (0:ℝ) < x14 := by linear_combination h37 + h43 - ex14
  have h46 : (0:ℝ) < U0 := by linear_combination h33 - eU0
  have h47 : (0:ℝ) < U1 := by linear_combination h34 - eU1
  have h48 : (0:ℝ) < X6 := by linear_combination h46 + h47 - eX6
  have h49 : (0:ℝ) < X8 := by linear_combination -eX8
  have h50 : (0:ℝ) < X9 := by linear_combination (mul_pos h48 h49) - eX9
  have h51 : (0:ℝ) < X10 := by linear_combination (mul_pos h50 h50) - eX10
  have h52 : (0:ℝ) < U4 := by linear_combination h26 - eU4
  have h53 : (0:ℝ) < U3 := by linear_combination h39 - eU3
  have h54 : (0:ℝ) < X7 := by linear_combination h25 + h53 - eX7
  have h55 : (0:ℝ) < X11 := by linear_combination (mul_pos h52 h54) - eX11
  have h56 : (0:ℝ) < X12 := by linear_combination h51 + h55 - eX12
  have h57 : (0:ℝ) < X13 := sqrt_pos' eX13 h56
  have h58 : (0:ℝ) < X14 := by linear_combination h50 + h57 - eX14
  have h60 : (0:ℝ) < X13 + 1/2*u0 + 1/2*u1 := by linear_combination h58 + h19
  have h61 : (X13 + 1/2*u0 + 1/2*u1)*X15 = 1 := by linear_combination (rcp_rel eX15 h58.ne') + (-X15)*h19
  have h62 : (0:ℝ) < 1/2*u0 + 1/2*u1 + x13 := by linear_combination h44 + h32
  have h63 : (1/2*u0 + 1/2*u1 + x13)*x15 = 1 := by linear_combination (rcp_rel ex15 h44.ne') + (-x15)*h32
  have h64 : (0:ℝ) ≤ X13*u4 - u4*x13 := by linear_combination (mul_nonneg h26.le h31)
  have h65 : (0:ℝ) ≤ X13*u4*x15 + 1/2*u0*u4*x15 + 1/2*u1*u4*x15 - u4 := nonneg_of_mul (pow_pos h62 1) (by linear_combination h64 + (-((X13*u4 + 1/2*u0*u4 + 1/2*u1*u4)*(1/2*u0 + 1/2*u1 + x13)^(0:ℕ)*(((1/2*u0 + 1/2*u1 + x13)*x15)^(0:ℕ))))*h63)
  have h66 : (0:ℝ) ≤ -X15*u4 + u4*x15 := nonneg_of_mul (pow_pos h60 1) (by linear_combination h65 + (-((-u4)*(X13 + 1/2*u0 + 1/2*u1)^(0:ℕ)*(((X13 + 1/2*u0 + 1/2*u1)*X15)^(0:ℕ))))*h61)
  have h67 : X16 ≤ x16 := by linear_combination h66 + h20 - ex16
  exact h67

/-- scale falls with C0 -/
def Fact11 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 2 → u' i = u i) → u 2 ≤ u' 2 → (n' 0) ≤ (n 0)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact11 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact11
  intro hs hu le
  exact core11 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 18) (Graph.row wf s u 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 3 4 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 5 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 5 rfl rfl).symm)) (Graph.row wf s' u' 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s' u' 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s' u' 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s' u' 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s' u' 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s' u' 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s' u' 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s' u' 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s' u' 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s' u' 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s' u' 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s' u' 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h'.get 6 ⟨.ge, 3, 18⟩ rfl) ((Graph.input wf s u 2 3 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 2 3 rfl rfl).symm))

theorem core12 (u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 U0 U1 U2 U3 U4 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X18 : ℝ)
    (ex6 : x6 = (u0 + u1))
    (ex7 : x7 = (u2 + u3))
    (ex8 : x8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex9 : x9 = (x6 * x8))
    (ex10 : x10 = (x9 * x9))
    (ex11 : x11 = (u4 * x7))
    (ex12 : x12 = (x10 + x11))
    (ex13 : x13 = √x12)
    (ex14 : x14 = (x9 + x13))
    (ex15 : x15 = x14⁻¹)
    (ex16 : x16 = (u4 * x15))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU4 : U4 = u4)
    (eX6 : X6 = (U0 + U1))
    (eX7 : X7 = (U2 + U3))
    (eX8 : X8 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (eX9 : X9 = (X6 * X8))
    (eX10 : X10 = (X9 * X9))
    (eX11 : X11 = (U4 * X7))
    (eX12 : X12 = (X10 + X11))
    (eX13 : X13 = √X12)
    (eX14 : X14 = (X9 + X13))
    (eX15 : X15 = X14⁻¹)
    (eX16 : X16 = (U4 * X15))
    (eX18 : X18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (G8 : X18 ≤ U3 + ((0:ℕ):ℝ)/2^0)
    (hl : u3 ≤ U3)
    : X16 ≤ x16 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g2 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g4 - ex18
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex18
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g8 - ex18
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g10 - ex18
  have h10 : (0:ℝ) ≤ -1 + U3 := by linear_combination G8 - eX18
  have h12 : (0:ℝ) ≤ U3 - u3 := by linear_combination hl
  have h13 : X6 = u0 + u1 := by linear_combination eX6 + eU0 + eU1
  have h14 : X9 = 1/2*u0 + 1/2*u1 := by linear_combination eX9 + (X8)*h13 + (u0 + u1)*eX8
  have h15 : X10 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination eX10 + (X9)*h14 + (1/2*u0 + 1/2*u1)*h14
  have h16 : X7 = U3 + u2 := by linear_combination eX7 + eU2
  have h17 : X11 = U3*u4 + u2*u4 := by linear_combination eX11 + (X7)*eU4 + (u4)*h16
  have h18 : X12 = U3*u4 + 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 := by linear_combination eX12 + h15 + h17
  have h19 : X14 = X13 + 1/2*u0 + 1/2*u1 := by linear_combination eX14 + h14
  have h20 : X16 = X15*u4 := by linear_combination eX16 + (X15)*eU4
  have h21 : x9 = 1/2*u0 + 1/2*u1 := by linear_combination ex9 + (x8)*ex6 + (u0 + u1)*ex8
  have h22 : x10 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) := by linear_combination ex10 + (x9)*h21 + (1/2*u0 + 1/2*u1)*h21
  have h23 : x11 = u2*u4 + u3*u4 := by linear_combination ex11 + (u4)*ex7
  have h24 : x12 = 1/2*u0*u1 + 1/4*u0^(2:ℕ) + 1/4*u1^(2:ℕ) + u2*u4 + u3*u4 := by linear_combination ex12 + h22 + h23
  have h25 : (0:ℝ) < U3 := by linear_combination h10
  have h26 : (0:ℝ) < u4 := by linear_combination h8
  have h27 : (0:ℝ) < u3 := by linear_combination h6
  have h28 : (0:ℝ) ≤ U3*u4 - u3*u4 := by linear_combination (mul_nonneg h26.le h12)
  have h29 : x12 ≤ X12 := by linear_combination h28 + h24 - h18
  have h30 : x13 ≤ X13 := by rw [ex13, eX13]; exact Real.sqrt_le_sqrt h29
  have h31 : (0:ℝ) ≤ X13 - x13 := by linear_combination h30
  have h32 : x14 = 1/2*u0 + 1/2*u1 + x13 := by linear_combination ex14 + h21
  have h33 : (0:ℝ) < u0 := by linear_combination h0
  have h34 : (0:ℝ) < u1 := by linear_combination h2
  have h35 : (0:ℝ) < x6 := by linear_combination h33 + h34 - ex6
  have h36 : (0:ℝ) < x8 := by linear_combination -ex8
  have h37 : (0:ℝ) < x9 := by linear_combination (mul_pos h35 h36) - ex9
  have h38 : (0:ℝ) < x10 := by linear_combination (mul_pos h37 h37) - ex10
  have h39 : (0:ℝ) < u2 := by linear_combination h4
  have h40 : (0:ℝ) < x7 := by linear_combination h39 + h27 - ex7
  have h41 : (0:ℝ) < x11 := by linear_combination (mul_pos h26 h40) - ex11
  have h42 : (0:ℝ) < x12 := by linear_combination h38 + h41 - ex12
  have h43 : (0:ℝ) < x13 := sqrt_pos' ex13 h42
  have h44 : (0:ℝ) < x14 := by linear_combination h37 + h43 - ex14
  have h46 : (0:ℝ) < U0 := by linear_combination h33 - eU0
  have h47 : (0:ℝ) < U1 := by linear_combination h34 - eU1
  have h48 : (0:ℝ) < X6 := by linear_combination h46 + h47 - eX6
  have h49 : (0:ℝ) < X8 := by linear_combination -eX8
  have h50 : (0:ℝ) < X9 := by linear_combination (mul_pos h48 h49) - eX9
  have h51 : (0:ℝ) < X10 := by linear_combination (mul_pos h50 h50) - eX10
  have h52 : (0:ℝ) < U4 := by linear_combination h26 - eU4
  have h53 : (0:ℝ) < U2 := by linear_combination h39 - eU2
  have h54 : (0:ℝ) < X7 := by linear_combination h53 + h25 - eX7
  have h55 : (0:ℝ) < X11 := by linear_combination (mul_pos h52 h54) - eX11
  have h56 : (0:ℝ) < X12 := by linear_combination h51 + h55 - eX12
  have h57 : (0:ℝ) < X13 := sqrt_pos' eX13 h56
  have h58 : (0:ℝ) < X14 := by linear_combination h50 + h57 - eX14
  have h60 : (0:ℝ) < X13 + 1/2*u0 + 1/2*u1 := by linear_combination h58 + h19
  have h61 : (X13 + 1/2*u0 + 1/2*u1)*X15 = 1 := by linear_combination (rcp_rel eX15 h58.ne') + (-X15)*h19
  have h62 : (0:ℝ) < 1/2*u0 + 1/2*u1 + x13 := by linear_combination h44 + h32
  have h63 : (1/2*u0 + 1/2*u1 + x13)*x15 = 1 := by linear_combination (rcp_rel ex15 h44.ne') + (-x15)*h32
  have h64 : (0:ℝ) ≤ X13*u4 - u4*x13 := by linear_combination (mul_nonneg h26.le h31)
  have h65 : (0:ℝ) ≤ X13*u4*x15 + 1/2*u0*u4*x15 + 1/2*u1*u4*x15 - u4 := nonneg_of_mul (pow_pos h62 1) (by linear_combination h64 + (-((X13*u4 + 1/2*u0*u4 + 1/2*u1*u4)*(1/2*u0 + 1/2*u1 + x13)^(0:ℕ)*(((1/2*u0 + 1/2*u1 + x13)*x15)^(0:ℕ))))*h63)
  have h66 : (0:ℝ) ≤ -X15*u4 + u4*x15 := nonneg_of_mul (pow_pos h60 1) (by linear_combination h65 + (-((-u4)*(X13 + 1/2*u0 + 1/2*u1)^(0:ℕ)*(((X13 + 1/2*u0 + 1/2*u1)*X15)^(0:ℕ))))*h61)
  have h67 : X16 ≤ x16 := by linear_combination h66 + h20 - ex16
  exact h67

/-- scale falls with C1 -/
def Fact12 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 3 → u' i = u i) → u 3 ≤ u' 3 → (n' 0) ≤ (n 0)

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact12 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact12
  intro hs hu le
  exact core12 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 18) (Graph.row wf s u 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s u 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s u 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s u 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s u 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 18⟩ rfl) (h.get 4 ⟨.ge, 2, 18⟩ rfl) (h.get 6 ⟨.ge, 3, 18⟩ rfl) (h.get 8 ⟨.ge, 4, 18⟩ rfl) (h.get 10 ⟨.ge, 5, 18⟩ rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) ((Graph.input wf s' u' 4 5 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 5 rfl rfl).symm)) (Graph.row wf s' u' 0 6 (.bin .add 1 2) rfl rfl) (Graph.row wf s' u' 1 7 (.bin .add 3 4) rfl rfl) (Graph.row wf s' u' 2 8 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s' u' 3 9 (.bin .mul 6 8) rfl rfl) (Graph.row wf s' u' 4 10 (.bin .mul 9 9) rfl rfl) (Graph.row wf s' u' 5 11 (.bin .mul 5 7) rfl rfl) (Graph.row wf s' u' 6 12 (.bin .add 10 11) rfl rfl) (Graph.row wf s' u' 7 13 (.una .sqrt 12) rfl rfl) (Graph.row wf s' u' 8 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s' u' 9 15 (.una .rcp 14) rfl rfl) (Graph.row wf s' u' 10 16 (.bin .mul 5 15) rfl rfl) (Graph.row wf s' u' 12 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h'.get 8 ⟨.ge, 4, 18⟩ rfl) ((Graph.input wf s u 3 4 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 3 4 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact8 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact9 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact10 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact11 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact12 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fun _ _ h' => fact8 h h', fun _ _ h' => fact9 h h', fun _ _ h' => fact10 h h', fun _ _ h' => fact11 h h', fun _ _ h' => fact12 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 6 14])
def gStep : StepCert := ⟨100, gPlan, [(0, 167915, 68)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(167915, 68)], [], 1, [(167915, 68)], []⟩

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
def stepSource : Source := ⟨1, 5, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .bin .add 0 1,
    .bin .add 2 3,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 5 7,
    .bin .mul 8 8,
    .bin .mul 4 6,
    .bin .add 9 10,
    .una .sqrt 11,
    .bin .add 8 12,
    .una .rcp 13,
    .bin .mul 4 14,
    .state 0,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1],
  [15], [⟨.ge, 16, 17⟩, ⟨.le, 16, 18⟩, ⟨.ge, 0, 18⟩, ⟨.le, 0, 19⟩, ⟨.ge, 1, 18⟩, ⟨.le, 1, 19⟩, ⟨.ge, 2, 18⟩, ⟨.le, 2, 19⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 19⟩, ⟨.ge, 4, 18⟩, ⟨.le, 4, 19⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 17, 18, 19]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
