import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 5, [
    .una .rcp 2,
    .bin .mul 5 7,
    .bin .mul 4 7,
    .bin .mul 4 9,
    .bin .sub 3 10,
    .bin .mul 4 8,
    .bin .sub 6 12,
    .una .rcp 11,
    .bin .mul 13 14,
    .bin .mul 9 15,
    .bin .sub 8 16,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfe0000000000000 (-1) 2],
  [17, 15], [⟨.ge, 2, 18⟩, ⟨.le, 2, 19⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 19⟩, ⟨.ge, 4, 20⟩, ⟨.le, 4, 21⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 21⟩, ⟨.ge, 6, 22⟩, ⟨.le, 6, 21⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 67, 69, 31, [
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
    .madw 7 1 16 5,
    .ldF 67 7 0,
    .ldF 68 7 8,
    .cvta 11 2,
    .madw 13 1 40 11,
    .ldF 9 13 0,
    .ldF 10 13 8,
    .ldF 11 13 16,
    .ldF 12 13 24,
    .ldF 13 13 32,
    .una .rcp 14 9,
    .bin .mul 16 12 14,
    .bin .mul 19 11 14,
    .bin .mul 22 11 19,
    .bin .sub 25 10 22,
    .bin .mul 28 11 16,
    .bin .sub 31 13 28,
    .una .rcp 34 25,
    .bin .mul 36 31 34,
    .bin .mul 39 19 36,
    .bin .sub 42 16 39,
    .immF 50 4607182418800017408,
    .bit .ge 15 9 50,
    .imm32 66 1,
    .and32 16 66 15,
    .immF 52 4611686018427387904,
    .bit .le 19 9 52,
    .and32 20 16 19,
    .bit .ge 23 10 50,
    .and32 24 20 23,
    .bit .le 27 10 52,
    .and32 28 24 27,
    .immF 54 0,
    .bit .ge 31 11 54,
    .and32 32 28 31,
    .immF 64 4602678819172646912,
    .bit .le 35 11 64,
    .and32 36 32 35,
    .immF 62 13826050856027422720,
    .bit .ge 39 12 62,
    .and32 40 36 39,
    .bit .le 43 12 64,
    .and32 44 40 43,
    .bit .ge 47 13 62,
    .and32 48 44 47,
    .bit .le 51 13 64,
    .and32 52 48 51,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 66 1,
    .imm32 64 0], .next⟩,
  ⟨some 3, true, [
    .and32 66 66 52,
    .add32 64 64 1,
    .setpR .lt 3 64 8,
    .movF 67 42,
    .movF 68 36], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 20 3,
    .madw 22 1 16 20,
    .cvta 24 4,
    .madw 26 1 4 24,
    .stF 22 0 67,
    .stF 22 8 68,
    .st32 26 0 66], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, 6, 0, 7, 0, 8, 0, 9, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(42, (.val 17)), (36, (.val 15))], [(66, (.flg true 0)), (52, (.flg false 1023)), (64, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(67, (.val 0)), (68, (.val 1))], [(1, .env), (66, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u2 u3 u4 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 y0 y1 y2 : ℝ)
    (ex7 : x7 = u0⁻¹)
    (ex8 : x8 = (u3 * x7))
    (ex9 : x9 = (u2 * x7))
    (ex12 : x12 = (u2 * x8))
    (ex13 : x13 = (u4 - x12))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x9 * x15))
    (ex17 : x17 = (x8 - x16))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x17 * u0))
    (ey1 : y1 = (x15 * u2))
    (ey2 : y2 = (y0 + y1))
    : y2 = u3 := by
  have bd0 : (1:ℝ) ≤ u0 := by linear_combination g0 - ex18
  have bd1 : 0 < (1:ℝ) := by norm_num
  have bd2 : 0 < u0 := lt_of_lt_of_le bd1 bd0
  have bd3 : u0 * x7 = 1 := by rw [ex7]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination ey2 + ey1 + ey0 + (u0) * ex17 + (-u0) * ex16 + (-u0*x9 + u2) * ex15 + (-u0*x14*x9 + u2*x14) * ex13 + (u0*x14*x9 - u2*x14) * ex12 + (u0*u2*x14*x8 - u0*u4*x14) * ex9 + (-u2*u4*x14 + u2^(2:ℕ)*x14*x8 + u3) * bd3 + (u0) * ex8

/-- first row balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 0) * (u 0)) + ((n 1) * (u 2))) = (u 3)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.input wf s u 3 5 rfl rfl)]
  exact core0 (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) _ _ _ (Graph.row wf s u 0 7 (.una .rcp 2) rfl rfl) (Graph.row wf s u 1 8 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 5 12 (.bin .mul 4 8) rfl rfl) (Graph.row wf s u 6 13 (.bin .sub 6 12) rfl rfl) (Graph.row wf s u 8 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 9 16 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 10 17 (.bin .sub 8 16) rfl rfl) (Graph.row wf s u 11 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 0 ⟨.ge, 2, 18⟩ rfl) rfl rfl rfl

theorem core1 (u0 u1 u2 u3 u4 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 y0 y1 y2 : ℝ)
    (ex7 : x7 = u0⁻¹)
    (ex8 : x8 = (u3 * x7))
    (ex9 : x9 = (u2 * x7))
    (ex10 : x10 = (u2 * x9))
    (ex11 : x11 = (u1 - x10))
    (ex12 : x12 = (u2 * x8))
    (ex13 : x13 = (u4 - x12))
    (ex14 : x14 = x11⁻¹)
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x9 * x15))
    (ex17 : x17 = (x8 - x16))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x20 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x17 * u2))
    (ey1 : y1 = (x15 * u1))
    (ey2 : y2 = (y0 + y1))
    : y2 = u4 := by
  have bd0 : (1:ℝ) ≤ u1 := by linear_combination g2 - ex18
  have bd1 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex20
  have bd2 : u2 ≤ (1/2:ℝ) := by linear_combination g5 + ex21
  have bd3 : -(1/2:ℝ) ≤ (0:ℝ) := by norm_num
  have bd4 : (1/2:ℝ) ≤ (1/2:ℝ) := by norm_num
  have bd5 : |u2| ≤ (1/2:ℝ) := abs_le.mpr ⟨bd3.trans bd1, bd2.trans bd4⟩
  have bd6 : (1:ℝ) ≤ u0 := by linear_combination g0 - ex18
  have bd7 : 0 < (1:ℝ) := by norm_num
  have bd8 : 1 / (1:ℝ) = (1:ℝ) := by norm_num
  have bd9 : |x7| ≤ (1:ℝ) := by rw [ex7, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd7 (bd6.trans (le_abs_self _))).trans_eq bd8
  have bd10 : (1/2:ℝ) * (1:ℝ) = (1/2:ℝ) := by norm_num
  have bd11 : |x9| ≤ (1/2:ℝ) := by rw [ex9, abs_mul]; exact (mul_le_mul bd5 bd9 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd10
  have bd12 : (1/2:ℝ) * (1/2:ℝ) = (1/4:ℝ) := by norm_num
  have bd13 : |x10| ≤ (1/4:ℝ) := by rw [ex10, abs_mul]; exact (mul_le_mul bd5 bd11 (abs_nonneg _) ((abs_nonneg _).trans bd5)).trans_eq bd12
  have bd14 : (3/4:ℝ) = (1:ℝ) - (1/4:ℝ) := by norm_num
  have bd15 : (3/4:ℝ) ≤ x11 := bd14.trans_le ((sub_le_sub bd0 ((le_abs_self _).trans bd13)).trans_eq ex11.symm)
  have bd16 : 0 < (3/4:ℝ) := by norm_num
  have bd17 : 0 < x11 := lt_of_lt_of_le bd16 bd15
  have bd18 : x11 = u1 - u2^(2:ℕ)*x7 := by norm_num [ex11, ex10, ex9] <;> ring
  have bd19 : (u1 - u2^(2:ℕ)*x7) * x14 = 1 := by rw [← bd18, ex14]; exact mul_inv_cancel₀ bd17.ne'
  linear_combination ey2 + ey1 + ey0 + (u2) * ex17 + (-u2) * ex16 + (u1 - u2*x9) * ex15 + (u1*x14 - u2*x14*x9) * ex13 + (-u1*x14 + u2*x14*x9) * ex12 + (-u2*u4*x14 + u2^(2:ℕ)*x14*x8) * ex9 + (-u1*u2*x14 + u2 + u2^(3:ℕ)*x14*x7) * ex8 + (-u2*u3*x7 + u4) * bd19

/-- second row balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((n 0) * (u 2)) + ((n 1) * (u 1))) = (u 4)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 4 6 rfl rfl)]
  exact core1 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) _ _ _ (Graph.row wf s u 0 7 (.una .rcp 2) rfl rfl) (Graph.row wf s u 1 8 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 3 10 (.bin .mul 4 9) rfl rfl) (Graph.row wf s u 4 11 (.bin .sub 3 10) rfl rfl) (Graph.row wf s u 5 12 (.bin .mul 4 8) rfl rfl) (Graph.row wf s u 6 13 (.bin .sub 6 12) rfl rfl) (Graph.row wf s u 7 14 (.una .rcp 11) rfl rfl) (Graph.row wf s u 8 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 9 16 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 10 17 (.bin .sub 8 16) rfl rfl) (Graph.row wf s u 11 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 20 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 14 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 0 ⟨.ge, 2, 18⟩ rfl) (h.get 2 ⟨.ge, 3, 18⟩ rfl) (h.get 4 ⟨.ge, 4, 20⟩ rfl) (h.get 5 ⟨.le, 4, 21⟩ rfl) rfl rfl rfl

theorem core2 (u0 u1 u2 x18 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = u0⁻¹)
    (ey1 : y1 = (u2 * y0))
    (ey2 : y2 = (u2 * y1))
    (ey3 : y3 = (u1 - y2))
    (ey4 : y4 = (u0 * y3))
    (ey5 : y5 = (u0 * u1))
    (ey6 : y6 = (u2 * u2))
    (ey7 : y7 = (y5 - y6))
    : y4 = y7 := by
  have bd0 : (1:ℝ) ≤ u0 := by linear_combination g0 - ex18
  have bd1 : 0 < (1:ℝ) := by norm_num
  have bd2 : 0 < u0 := lt_of_lt_of_le bd1 bd0
  have bd3 : u0 * y0 = 1 := by rw [ey0]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination (-1) * ey7 + ey6 + (-1) * ey5 + ey4 + (u0) * ey3 + (-u0) * ey2 + (-u0*u2) * ey1 + (-u2^(2:ℕ)) * bd3

/-- pivot product equals determinant -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((u 0) * ((u 1) - ((u 2) * ((u 2) * (u 0)⁻¹)))) = (((u 0) * (u 1)) - ((u 2) * (u 2)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl)]
  exact core2 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 18) _ _ _ _ _ _ _ _ (Graph.row wf s u 11 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 0 ⟨.ge, 2, 18⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (u0 u1 u2 x18 x20 x21 y0 y1 y2 y3 y4 : ℝ)
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x20 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ey1 : y1 = u0⁻¹)
    (ey2 : y2 = (u2 * y1))
    (ey3 : y3 = (u2 * y2))
    (ey4 : y4 = (u1 - y3))
    : y0 ≤ y4 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g0 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g2 - ex18
  have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex20
  have h5 : (0:ℝ) ≤ 1/2 - u2 := by linear_combination g5 + ex21
  have h6 : y3 = u2^(2:ℕ)*y1 := by linear_combination ey3 + (u2)*ey2
  have h7 : y4 = u1 - u2^(2:ℕ)*y1 := by linear_combination ey4 - h6
  have h8 : (0:ℝ) < u0 := by linear_combination h0
  have h9 : (u0)*y1 = 1 := by linear_combination (rcp_rel ey1 h8.ne')
  have h10 : (0:ℝ) < u1 := by linear_combination h2
  have h11 : (0:ℝ) ≤ -3/4*u0 + u0*u1 - u2^(2:ℕ) := by linear_combination 1/4*h2 + 1/2*h5 + 1/4*(mul_nonneg h10.le h0) + 3/4*(mul_nonneg h8.le h2) + (mul_nonneg h4 h5)
  have h12 : (0:ℝ) ≤ -3/4 + u1 - u2^(2:ℕ)*y1 := nonneg_of_mul (pow_pos h8 1) (by linear_combination h11 + (-((-u2^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*y1)^(0:ℕ))))*h9)
  have h13 : y0 ≤ y4 := by linear_combination h12 + ey0 - h7
  exact h13

/-- second pivot lower bound -/
def Fact3 (s u n : Nat → ℝ) : Prop := (3/4:ℝ) ≤ ((u 1) - ((u 2) * ((u 2) * (u 0)⁻¹)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.input wf s u 0 2 rfl rfl)]
  exact core3 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (3/4:ℝ) _ _ _ _ (Graph.row wf s u 11 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 20 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 14 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 0 ⟨.ge, 2, 18⟩ rfl) (h.get 2 ⟨.ge, 3, 18⟩ rfl) (h.get 4 ⟨.ge, 4, 20⟩ rfl) (h.get 5 ⟨.le, 4, 21⟩ rfl) (by norm_num) rfl rfl rfl rfl

theorem core4 (u0 u1 u2 u3 u4 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 y0 : ℝ)
    (ex7 : x7 = u0⁻¹)
    (ex8 : x8 = (u3 * x7))
    (ex9 : x9 = (u2 * x7))
    (ex10 : x10 = (u2 * x9))
    (ex11 : x11 = (u1 - x10))
    (ex12 : x12 = (u2 * x8))
    (ex13 : x13 = (u4 - x12))
    (ex14 : x14 = x11⁻¹)
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x9 * x15))
    (ex17 : x17 = (x8 - x16))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex22 : x22 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x20 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g6 : x22 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x17 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g0 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g2 - ex18
  have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex20
  have h5 : (0:ℝ) ≤ 1/2 - u2 := by linear_combination g5 + ex21
  have h6 : (0:ℝ) ≤ 1/2 + u3 := by linear_combination g6 - ex22
  have h9 : (0:ℝ) ≤ 1/2 - u4 := by linear_combination g9 + ex21
  have h10 : x12 = u2*u3*x7 := by linear_combination ex12 + (u2)*ex8
  have h11 : x13 = -u2*u3*x7 + u4 := by linear_combination ex13 - h10
  have h12 : x10 = u2^(2:ℕ)*x7 := by linear_combination ex10 + (u2)*ex9
  have h13 : x11 = u1 - u2^(2:ℕ)*x7 := by linear_combination ex11 - h12
  have h14 : x15 = -u2*u3*x14*x7 + u4*x14 := by linear_combination ex15 + (x14)*h11
  have h15 : x16 = u2*u4*x14*x7 - u2^(2:ℕ)*u3*x14*x7^(2:ℕ) := by linear_combination ex16 + (x15)*ex9 + (u2*x7)*h14
  have h16 : x17 = -u2*u4*x14*x7 + u2^(2:ℕ)*u3*x14*x7^(2:ℕ) + u3*x7 := by linear_combination ex17 + ex8 - h15
  have h17 : (0:ℝ) < u1 := by linear_combination h2
  have h18 : (0:ℝ) < u0 := by linear_combination h0
  have h20 : (u0)*x7 = 1 := by linear_combination (rcp_rel ex7 h18.ne')
  have h21 : (0:ℝ) < u0*u1 - u2^(2:ℕ) := by linear_combination 1/4*h2 + 1/2*h5 + 3/4*(mul_pos h18 h17) + 1/4*(mul_nonneg h17.le h0) + (mul_nonneg h4 h5)
  have h22 : (0:ℝ) < u1 - u2^(2:ℕ)*x7 := pos_of_mul (pow_pos h18 1) (by linear_combination h21 + (-((-u2^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x7)^(0:ℕ))))*h20)
  have h23 : (0:ℝ) < x11 := by linear_combination h22 - h13
  have h24 : (u1 - u2^(2:ℕ)*x7)*x14 = 1 := by linear_combination (rcp_rel ex14 h23.ne') + (-x14)*h13
  have h25 : (0:ℝ) ≤ u0*u1 + u1*u3 - u2*u4 - u2^(2:ℕ) := by linear_combination 1/2*h2 + h5 + (mul_nonneg h17.le h6) + (mul_nonneg h4 h5) + (mul_nonneg h4 h9) + (mul_nonneg h17.le h0)
  have h26 : (0:ℝ) ≤ u1 + u1*u3*x7 - u2*u4*x7 - u2^(2:ℕ)*x7 := nonneg_of_mul (pow_pos h18 1) (by linear_combination h25 + (-((u1*u3 - u2*u4 - u2^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x7)^(0:ℕ))))*h20)
  have h27 : (0:ℝ) ≤ 1 - u2*u4*x14*x7 + u2^(2:ℕ)*u3*x14*x7^(2:ℕ) + u3*x7 := nonneg_of_mul (pow_pos h22 1) (by linear_combination h26 + (-((-u2*u4*x7 + u2^(2:ℕ)*u3*x7^(2:ℕ))*(u1 - u2^(2:ℕ)*x7)^(0:ℕ)*(((u1 - u2^(2:ℕ)*x7)*x14)^(0:ℕ))))*h24)
  have h28 : y0 ≤ x17 := by linear_combination h27 + ey0 - h16
  exact h28

/-- x0 lower bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := (-1:ℝ) ≤ (n 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (-1:ℝ) (Graph.row wf s u 0 7 (.una .rcp 2) rfl rfl) (Graph.row wf s u 1 8 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 3 10 (.bin .mul 4 9) rfl rfl) (Graph.row wf s u 4 11 (.bin .sub 3 10) rfl rfl) (Graph.row wf s u 5 12 (.bin .mul 4 8) rfl rfl) (Graph.row wf s u 6 13 (.bin .sub 6 12) rfl rfl) (Graph.row wf s u 7 14 (.una .rcp 11) rfl rfl) (Graph.row wf s u 8 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 9 16 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 10 17 (.bin .sub 8 16) rfl rfl) (Graph.row wf s u 11 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 20 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 14 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 15 22 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (h.get 0 ⟨.ge, 2, 18⟩ rfl) (h.get 2 ⟨.ge, 3, 18⟩ rfl) (h.get 4 ⟨.ge, 4, 20⟩ rfl) (h.get 5 ⟨.le, 4, 21⟩ rfl) (h.get 6 ⟨.ge, 5, 22⟩ rfl) (h.get 9 ⟨.le, 6, 21⟩ rfl) (by norm_num)

theorem core5 (u0 u1 u2 u3 u4 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 y0 : ℝ)
    (ex7 : x7 = u0⁻¹)
    (ex8 : x8 = (u3 * x7))
    (ex9 : x9 = (u2 * x7))
    (ex10 : x10 = (u2 * x9))
    (ex11 : x11 = (u1 - x10))
    (ex12 : x12 = (u2 * x8))
    (ex13 : x13 = (u4 - x12))
    (ex14 : x14 = x11⁻¹)
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = (x9 * x15))
    (ex17 : x17 = (x8 - x16))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex22 : x22 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x20 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g8 : x22 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x17 ≤ y0 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g0 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g2 - ex18
  have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex20
  have h5 : (0:ℝ) ≤ 1/2 - u2 := by linear_combination g5 + ex21
  have h7 : (0:ℝ) ≤ 1/2 - u3 := by linear_combination g7 + ex21
  have h8 : (0:ℝ) ≤ 1/2 + u4 := by linear_combination g8 - ex22
  have h10 : x12 = u2*u3*x7 := by linear_combination ex12 + (u2)*ex8
  have h11 : x13 = -u2*u3*x7 + u4 := by linear_combination ex13 - h10
  have h12 : x10 = u2^(2:ℕ)*x7 := by linear_combination ex10 + (u2)*ex9
  have h13 : x11 = u1 - u2^(2:ℕ)*x7 := by linear_combination ex11 - h12
  have h14 : x15 = -u2*u3*x14*x7 + u4*x14 := by linear_combination ex15 + (x14)*h11
  have h15 : x16 = u2*u4*x14*x7 - u2^(2:ℕ)*u3*x14*x7^(2:ℕ) := by linear_combination ex16 + (x15)*ex9 + (u2*x7)*h14
  have h16 : x17 = -u2*u4*x14*x7 + u2^(2:ℕ)*u3*x14*x7^(2:ℕ) + u3*x7 := by linear_combination ex17 + ex8 - h15
  have h17 : (0:ℝ) < u1 := by linear_combination h2
  have h18 : (0:ℝ) < u0 := by linear_combination h0
  have h20 : (u0)*x7 = 1 := by linear_combination (rcp_rel ex7 h18.ne')
  have h21 : (0:ℝ) < u0*u1 - u2^(2:ℕ) := by linear_combination 1/4*h2 + 1/2*h5 + 3/4*(mul_pos h18 h17) + 1/4*(mul_nonneg h17.le h0) + (mul_nonneg h4 h5)
  have h22 : (0:ℝ) < u1 - u2^(2:ℕ)*x7 := pos_of_mul (pow_pos h18 1) (by linear_combination h21 + (-((-u2^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x7)^(0:ℕ))))*h20)
  have h23 : (0:ℝ) < x11 := by linear_combination h22 - h13
  have h24 : (u1 - u2^(2:ℕ)*x7)*x14 = 1 := by linear_combination (rcp_rel ex14 h23.ne') + (-x14)*h13
  have h25 : (0:ℝ) ≤ u0*u1 - u1*u3 + u2*u4 - u2^(2:ℕ) := by linear_combination 1/2*h2 + h5 + (mul_nonneg h17.le h0) + (mul_nonneg h4 h5) + (mul_nonneg h17.le h7) + (mul_nonneg h4 h8)
  have h26 : (0:ℝ) ≤ u1 - u1*u3*x7 + u2*u4*x7 - u2^(2:ℕ)*x7 := nonneg_of_mul (pow_pos h18 1) (by linear_combination h25 + (-((-u1*u3 + u2*u4 - u2^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x7)^(0:ℕ))))*h20)
  have h27 : (0:ℝ) ≤ 1 + u2*u4*x14*x7 - u2^(2:ℕ)*u3*x14*x7^(2:ℕ) - u3*x7 := nonneg_of_mul (pow_pos h22 1) (by linear_combination h26 + (-((u2*u4*x7 - u2^(2:ℕ)*u3*x7^(2:ℕ))*(u1 - u2^(2:ℕ)*x7)^(0:ℕ)*(((u1 - u2^(2:ℕ)*x7)*x14)^(0:ℕ))))*h24)
  have h28 : x17 ≤ y0 := by linear_combination h27 + h16 - ey0
  exact h28

/-- x0 upper bound -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (1:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (1:ℝ) (Graph.row wf s u 0 7 (.una .rcp 2) rfl rfl) (Graph.row wf s u 1 8 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 3 10 (.bin .mul 4 9) rfl rfl) (Graph.row wf s u 4 11 (.bin .sub 3 10) rfl rfl) (Graph.row wf s u 5 12 (.bin .mul 4 8) rfl rfl) (Graph.row wf s u 6 13 (.bin .sub 6 12) rfl rfl) (Graph.row wf s u 7 14 (.una .rcp 11) rfl rfl) (Graph.row wf s u 8 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 9 16 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 10 17 (.bin .sub 8 16) rfl rfl) (Graph.row wf s u 11 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 20 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 14 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 15 22 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (h.get 0 ⟨.ge, 2, 18⟩ rfl) (h.get 2 ⟨.ge, 3, 18⟩ rfl) (h.get 4 ⟨.ge, 4, 20⟩ rfl) (h.get 5 ⟨.le, 4, 21⟩ rfl) (h.get 7 ⟨.le, 5, 21⟩ rfl) (h.get 8 ⟨.ge, 6, 22⟩ rfl) (by norm_num)

theorem core6 (u0 u1 u2 u3 u4 x7 x8 x9 x10 x11 x12 x13 x14 x15 x18 x20 x21 x22 y0 : ℝ)
    (ex7 : x7 = u0⁻¹)
    (ex8 : x8 = (u3 * x7))
    (ex9 : x9 = (u2 * x7))
    (ex10 : x10 = (u2 * x9))
    (ex11 : x11 = (u1 - x10))
    (ex12 : x12 = (u2 * x8))
    (ex13 : x13 = (u4 - x12))
    (ex14 : x14 = x11⁻¹)
    (ex15 : x15 = (x13 * x14))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex22 : x22 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x20 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g8 : x22 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x15 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g0 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g2 - ex18
  have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex20
  have h5 : (0:ℝ) ≤ 1/2 - u2 := by linear_combination g5 + ex21
  have h7 : (0:ℝ) ≤ 1/2 - u3 := by linear_combination g7 + ex21
  have h8 : (0:ℝ) ≤ 1/2 + u4 := by linear_combination g8 - ex22
  have h10 : x12 = u2*u3*x7 := by linear_combination ex12 + (u2)*ex8
  have h11 : x13 = -u2*u3*x7 + u4 := by linear_combination ex13 - h10
  have h12 : x10 = u2^(2:ℕ)*x7 := by linear_combination ex10 + (u2)*ex9
  have h13 : x11 = u1 - u2^(2:ℕ)*x7 := by linear_combination ex11 - h12
  have h14 : x15 = -u2*u3*x14*x7 + u4*x14 := by linear_combination ex15 + (x14)*h11
  have h15 : (0:ℝ) < u1 := by linear_combination h2
  have h16 : (0:ℝ) < u0 := by linear_combination h0
  have h18 : (u0)*x7 = 1 := by linear_combination (rcp_rel ex7 h16.ne')
  have h19 : (0:ℝ) < u0*u1 - u2^(2:ℕ) := by linear_combination 1/4*h2 + 1/2*h5 + 3/4*(mul_pos h16 h15) + 1/4*(mul_nonneg h15.le h0) + (mul_nonneg h4 h5)
  have h20 : (0:ℝ) < u1 - u2^(2:ℕ)*x7 := pos_of_mul (pow_pos h16 1) (by linear_combination h19 + (-((-u2^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x7)^(0:ℕ))))*h18)
  have h21 : (0:ℝ) < x11 := by linear_combination h20 - h13
  have h22 : (u1 - u2^(2:ℕ)*x7)*x14 = 1 := by linear_combination (rcp_rel ex14 h21.ne') + (-x14)*h13
  have h23 : (0:ℝ) ≤ u0*u1 + u0*u4 - u2*u3 - u2^(2:ℕ) := by linear_combination 1/2*h2 + h5 + (mul_nonneg h16.le h8) + 1/2*(mul_nonneg h15.le h0) + 1/2*(mul_nonneg h16.le h2) + (mul_nonneg h4 h7) + (mul_nonneg h4 h5)
  have h24 : (0:ℝ) ≤ u1 - u2*u3*x7 - u2^(2:ℕ)*x7 + u4 := nonneg_of_mul (pow_pos h16 1) (by linear_combination h23 + (-((-u2*u3 - u2^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x7)^(0:ℕ))))*h18)
  have h25 : (0:ℝ) ≤ 1 - u2*u3*x14*x7 + u4*x14 := nonneg_of_mul (pow_pos h20 1) (by linear_combination h24 + (-((-u2*u3*x7 + u4)*(u1 - u2^(2:ℕ)*x7)^(0:ℕ)*(((u1 - u2^(2:ℕ)*x7)*x14)^(0:ℕ))))*h22)
  have h26 : y0 ≤ x15 := by linear_combination h25 + ey0 - h14
  exact h26

/-- x1 lower bound -/
def Fact6 (s u n : Nat → ℝ) : Prop := (-1:ℝ) ≤ (n 1)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (-1:ℝ) (Graph.row wf s u 0 7 (.una .rcp 2) rfl rfl) (Graph.row wf s u 1 8 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 3 10 (.bin .mul 4 9) rfl rfl) (Graph.row wf s u 4 11 (.bin .sub 3 10) rfl rfl) (Graph.row wf s u 5 12 (.bin .mul 4 8) rfl rfl) (Graph.row wf s u 6 13 (.bin .sub 6 12) rfl rfl) (Graph.row wf s u 7 14 (.una .rcp 11) rfl rfl) (Graph.row wf s u 8 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 11 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 20 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 14 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 15 22 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (h.get 0 ⟨.ge, 2, 18⟩ rfl) (h.get 2 ⟨.ge, 3, 18⟩ rfl) (h.get 4 ⟨.ge, 4, 20⟩ rfl) (h.get 5 ⟨.le, 4, 21⟩ rfl) (h.get 7 ⟨.le, 5, 21⟩ rfl) (h.get 8 ⟨.ge, 6, 22⟩ rfl) (by norm_num)

theorem core7 (u0 u1 u2 u3 u4 x7 x8 x9 x10 x11 x12 x13 x14 x15 x18 x20 x21 x22 y0 : ℝ)
    (ex7 : x7 = u0⁻¹)
    (ex8 : x8 = (u3 * x7))
    (ex9 : x9 = (u2 * x7))
    (ex10 : x10 = (u2 * x9))
    (ex11 : x11 = (u1 - x10))
    (ex12 : x12 = (u2 * x8))
    (ex13 : x13 = (u4 - x12))
    (ex14 : x14 = x11⁻¹)
    (ex15 : x15 = (x13 * x14))
    (ex18 : x18 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21 : x21 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex22 : x22 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x20 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (g6 : x22 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x21 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x15 ≤ y0 := by
  have h0 : (0:ℝ) ≤ -1 + u0 := by linear_combination g0 - ex18
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g2 - ex18
  have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex20
  have h5 : (0:ℝ) ≤ 1/2 - u2 := by linear_combination g5 + ex21
  have h6 : (0:ℝ) ≤ 1/2 + u3 := by linear_combination g6 - ex22
  have h9 : (0:ℝ) ≤ 1/2 - u4 := by linear_combination g9 + ex21
  have h10 : x12 = u2*u3*x7 := by linear_combination ex12 + (u2)*ex8
  have h11 : x13 = -u2*u3*x7 + u4 := by linear_combination ex13 - h10
  have h12 : x10 = u2^(2:ℕ)*x7 := by linear_combination ex10 + (u2)*ex9
  have h13 : x11 = u1 - u2^(2:ℕ)*x7 := by linear_combination ex11 - h12
  have h14 : x15 = -u2*u3*x14*x7 + u4*x14 := by linear_combination ex15 + (x14)*h11
  have h15 : (0:ℝ) < u1 := by linear_combination h2
  have h16 : (0:ℝ) < u0 := by linear_combination h0
  have h18 : (u0)*x7 = 1 := by linear_combination (rcp_rel ex7 h16.ne')
  have h19 : (0:ℝ) < u0*u1 - u2^(2:ℕ) := by linear_combination 1/4*h2 + 1/2*h5 + 3/4*(mul_pos h16 h15) + 1/4*(mul_nonneg h15.le h0) + (mul_nonneg h4 h5)
  have h20 : (0:ℝ) < u1 - u2^(2:ℕ)*x7 := pos_of_mul (pow_pos h16 1) (by linear_combination h19 + (-((-u2^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x7)^(0:ℕ))))*h18)
  have h21 : (0:ℝ) < x11 := by linear_combination h20 - h13
  have h22 : (u1 - u2^(2:ℕ)*x7)*x14 = 1 := by linear_combination (rcp_rel ex14 h21.ne') + (-x14)*h13
  have h23 : (0:ℝ) ≤ u0*u1 - u0*u4 + u2*u3 - u2^(2:ℕ) := by linear_combination 1/2*h2 + h5 + 1/2*(mul_nonneg h15.le h0) + 1/2*(mul_nonneg h16.le h2) + (mul_nonneg h16.le h9) + (mul_nonneg h4 h5) + (mul_nonneg h4 h6)
  have h24 : (0:ℝ) ≤ u1 + u2*u3*x7 - u2^(2:ℕ)*x7 - u4 := nonneg_of_mul (pow_pos h16 1) (by linear_combination h23 + (-((u2*u3 - u2^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x7)^(0:ℕ))))*h18)
  have h25 : (0:ℝ) ≤ 1 + u2*u3*x14*x7 - u4*x14 := nonneg_of_mul (pow_pos h20 1) (by linear_combination h24 + (-((u2*u3*x7 - u4)*(u1 - u2^(2:ℕ)*x7)^(0:ℕ)*(((u1 - u2^(2:ℕ)*x7)*x14)^(0:ℕ))))*h22)
  have h26 : x15 ≤ y0 := by linear_combination h25 + h14 - ey0
  exact h26

/-- x1 upper bound -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (1:ℝ)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (1:ℝ) (Graph.row wf s u 0 7 (.una .rcp 2) rfl rfl) (Graph.row wf s u 1 8 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 3 10 (.bin .mul 4 9) rfl rfl) (Graph.row wf s u 4 11 (.bin .sub 3 10) rfl rfl) (Graph.row wf s u 5 12 (.bin .mul 4 8) rfl rfl) (Graph.row wf s u 6 13 (.bin .sub 6 12) rfl rfl) (Graph.row wf s u 7 14 (.una .rcp 11) rfl rfl) (Graph.row wf s u 8 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 11 18 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 20 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 14 21 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 15 22 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (h.get 0 ⟨.ge, 2, 18⟩ rfl) (h.get 2 ⟨.ge, 3, 18⟩ rfl) (h.get 4 ⟨.ge, 4, 20⟩ rfl) (h.get 5 ⟨.le, 4, 21⟩ rfl) (h.get 6 ⟨.ge, 5, 22⟩ rfl) (h.get 9 ⟨.le, 6, 21⟩ rfl) (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 7 16])
def gStep : StepCert := ⟨100, gPlan, [(0, 851969, 70), (1, 786433, 70)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(851969, 70), (786433, 70)], [], 1, [(851969, 70), (786433, 70)], []⟩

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
def stepSource : Source := ⟨2, 3, 2, [
    .inp 0,
    .inp 1,
    .inp 2,
    .act 0,
    .act 1,
    .una .rcp 0,
    .bin .mul 3 5,
    .bin .mul 2 5,
    .bin .mul 2 7,
    .bin .sub 1 8,
    .bin .mul 2 6,
    .bin .sub 4 10,
    .una .rcp 9,
    .bin .mul 11 12,
    .bin .mul 7 13,
    .bin .sub 6 14,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfe0000000000000 (-1) 2],
  [15, 13], [⟨.ge, 0, 16⟩, ⟨.le, 0, 17⟩, ⟨.ge, 1, 16⟩, ⟨.le, 1, 17⟩, ⟨.ge, 2, 18⟩, ⟨.le, 2, 19⟩, ⟨.ge, 3, 20⟩, ⟨.le, 3, 19⟩, ⟨.ge, 4, 20⟩, ⟨.le, 4, 19⟩]⟩
def stepIds : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
