import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 4, [
    .bin .sub 1 2,
    .una .rcp 3,
    .bin .mul 5 6,
    .bin .add 0 7,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fa0000000000000 (1) 32,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3f90000000000000 (1) 64,
    .bin .sub 5 4],
  [8], [⟨.ge, 0, 9⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 9⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 15⟩, ⟨.ge, 4, 9⟩, ⟨.le, 4, 16⟩, ⟨.ge, 17, 16⟩, ⟨.le, 17, 12⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 75, 52, 28, [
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
    .ldF 51 7 0,
    .cvta 10 2,
    .madw 12 1 32 10,
    .ldF 7 12 0,
    .ldF 8 12 8,
    .ldF 9 12 16,
    .ldF 10 12 24,
    .bin .sub 11 7 8,
    .una .rcp 14 9,
    .bin .mul 16 11 14,
    .bin .sub 19 11 10,
    .immF 23 4589168020290535424,
    .bit .ge 15 7 23,
    .imm32 74 1,
    .and32 16 74 15,
    .immF 41 4598175219545276416,
    .bit .le 19 7 41,
    .and32 20 16 19,
    .immF 35 0,
    .bit .ge 23 8 35,
    .and32 24 20 23,
    .immF 29 4584664420663164928,
    .bit .le 27 8 29,
    .and32 28 24 27,
    .immF 31 4607182418800017408,
    .bit .ge 31 9 31,
    .and32 32 28 31,
    .immF 33 4611686018427387904,
    .bit .le 35 9 33,
    .and32 36 32 35,
    .bit .ge 39 10 35,
    .and32 40 36 39,
    .immF 39 4580160821035794432,
    .bit .le 43 10 39,
    .and32 44 40 43,
    .bit .ge 47 19 39,
    .and32 48 44 47,
    .bit .le 51 19 41,
    .and32 52 48 51,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 74 1,
    .imm32 72 0,
    .movF 50 51], .next⟩,
  ⟨some 3, true, [
    .and32 58 74 52,
    .bin .add 51 50 16,
    .immF 46 0,
    .bit .ge 61 50 46,
    .and32 62 58 61,
    .immF 48 4604930618986332160,
    .bit .le 65 50 48,
    .and32 74 62 65,
    .add32 72 72 1,
    .setpR .lt 3 72 8,
    .movF 50 51], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 18 3,
    .madw 20 1 8 18,
    .cvta 22 4,
    .madw 24 1 4 22,
    .stF 20 0 51,
    .st32 24 0 74], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 17, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, 6, 0, 0, 7, 0, 8, 0, 0, 9, 0, 10, 0, 11, 0, 0],
  [0, 0, 0],
  [0, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(50, (.val 0)), (16, (.val 7))], [(74, (.flg true 0)), (52, (.flg false 4092)), (72, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(51, (.val 0))], [(1, .env), (74, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 73), (524289, 73)]

theorem core0 (s0 u0 u1 u2 x5 x6 x7 x8 x14 y0 y1 y2 : ℝ)
    (ex5 : x5 = (u0 - u1))
    (ex6 : x6 = u2⁻¹)
    (ex7 : x7 = (x5 * x6))
    (ex8 : x8 = (s0 + x7))
    (ex14 : x14 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x14 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x8 - s0))
    (ey1 : y1 = (u2 * y0))
    (ey2 : y2 = (u0 - u1))
    : y1 = y2 := by
  have bd0 : (1:ℝ) ≤ u2 := by linear_combination g6 - ex14
  have bd1 : 0 < (1:ℝ) := by norm_num
  have bd2 : 0 < u2 := lt_of_lt_of_le bd1 bd0
  have bd3 : u2 * x6 = 1 := by rw [ex6]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination (-1) * ey2 + ey1 + (u2) * ey0 + (u2) * ex8 + (u2) * ex7 + (x5) * bd3 + ex5

/-- projected displacement balances the gap -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((u 2) * ((n 0) - (s 0))) = ((u 0) - (u 1))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 14) _ _ _ (Graph.row wf s u 0 5 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 1 6 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 5 6) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 0 7) rfl rfl) (Graph.row wf s u 9 14 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 6 ⟨.ge, 3, 14⟩ rfl) rfl rfl rfl

theorem core1 (s0 u0 u1 u2 x5 x6 x7 x8 x9 x11 x13 x14 x15 y0 y1 : ℝ)
    (ex5 : x5 = (u0 - u1))
    (ex6 : x6 = u2⁻¹)
    (ex7 : x7 = (x5 * x6))
    (ex8 : x8 = (s0 + x7))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex13 : x13 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex14 : x14 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x11 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x9 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x13 + ((0:ℕ):ℝ)/2^0)
    (g6 : x14 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g7 : u2 ≤ x15 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    (ey1 : y1 = (x8 - s0))
    : y0 ≤ y1 := by
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex11
  have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex9
  have h5 : (0:ℝ) ≤ 1/32 - u1 := by linear_combination g5 + ex13
  have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex14
  have h7 : (0:ℝ) ≤ 2 - u2 := by linear_combination g7 + ex15
  have h8 : x7 = u0*x6 - u1*x6 := by linear_combination ex7 + (x6)*ex5
  have h9 : x8 = s0 + u0*x6 - u1*x6 := by linear_combination ex8 + h8
  have h10 : y1 = u0*x6 - u1*x6 := by linear_combination ey1 + h9
  have h11 : (0:ℝ) < u2 := by linear_combination h6
  have h12 : (u2)*x6 = 1 := by linear_combination (rcp_rel ex6 h11.ne')
  have h13 : (0:ℝ) < u0 := by linear_combination h2
  have h14 : (0:ℝ) ≤ u0 - u1 - 1/64*u2 := by linear_combination 1/2*h2 + 1/64*h7 + 16*(mul_nonneg h13.le h5) + 16*(mul_nonneg h4 h2)
  have h15 : (0:ℝ) ≤ -1/64 + u0*x6 - u1*x6 := nonneg_of_mul (pow_pos h11 1) (by linear_combination h14 + (-((u0 - u1)*(u2)^(0:ℕ)*(((u2)*x6)^(0:ℕ))))*h12)
  have h16 : y0 ≤ y1 := by linear_combination h15 + ey0 - h10
  exact h16

/-- minimum fraction advanced -/
def Fact1 (s u n : Nat → ℝ) : Prop := (1/64:ℝ) ≤ ((n 0) - (s 0))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 11) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (1/64:ℝ) _ (Graph.row wf s u 0 5 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 1 6 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 5 6) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 0 7) rfl rfl) (Graph.row wf s u 4 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 11 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 9 14 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 10 15 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 11⟩ rfl) (h.get 4 ⟨.ge, 2, 9⟩ rfl) (h.get 5 ⟨.le, 2, 13⟩ rfl) (h.get 6 ⟨.ge, 3, 14⟩ rfl) (h.get 7 ⟨.le, 3, 15⟩ rfl) (by norm_num) rfl

theorem core2 (s0 u0 u1 u2 x5 x6 x7 x8 x9 x11 x13 x14 : ℝ)
    (ex5 : x5 = (u0 - u1))
    (ex6 : x6 = u2⁻¹)
    (ex7 : x7 = (x5 * x6))
    (ex8 : x8 = (s0 + x7))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex13 : x13 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex14 : x14 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x11 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x9 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x13 + ((0:ℕ):ℝ)/2^0)
    (g6 : x14 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    : s0 < x8 := by
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex11
  have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex9
  have h5 : (0:ℝ) ≤ 1/32 - u1 := by linear_combination g5 + ex13
  have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex14
  have h8 : x7 = u0*x6 - u1*x6 := by linear_combination ex7 + (x6)*ex5
  have h9 : x8 = s0 + u0*x6 - u1*x6 := by linear_combination ex8 + h8
  have h10 : (0:ℝ) < u0 := by linear_combination h2
  have h11 : (0:ℝ) < u2 := by linear_combination h6
  have h13 : (u2)*x6 = 1 := by linear_combination (rcp_rel ex6 h11.ne')
  have h14 : (0:ℝ) < u0 - u1 := by linear_combination 1/2*h10 + 16*(mul_nonneg h10.le h5) + 16*(mul_nonneg h4 h2)
  have h15 : (0:ℝ) < u0*x6 - u1*x6 := pos_of_mul (pow_pos h11 1) (by linear_combination h14 + (-((u0 - u1)*(u2)^(0:ℕ)*(((u2)*x6)^(0:ℕ))))*h13)
  have h16 : s0 < x8 := by linear_combination h15 - h9
  exact h16

/-- strict progress -/
def Fact2 (s u n : Nat → ℝ) : Prop := (s 0) < (n 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 11) (g.valR s u 13) (g.valR s u 14) (Graph.row wf s u 0 5 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 1 6 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 5 6) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 0 7) rfl rfl) (Graph.row wf s u 4 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 11 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 9 14 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 11⟩ rfl) (h.get 4 ⟨.ge, 2, 9⟩ rfl) (h.get 5 ⟨.le, 2, 13⟩ rfl) (h.get 6 ⟨.ge, 3, 14⟩ rfl)

theorem core3 (s0 u0 u1 u2 x5 x6 x7 x8 x9 x10 x11 x12 x14 y0 : ℝ)
    (ex5 : x5 = (u0 - u1))
    (ex6 : x6 = u2⁻¹)
    (ex7 : x7 = (x5 * x6))
    (ex8 : x8 = (s0 + x7))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex11 : x11 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex12 : x12 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex14 : x14 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g1 : s0 ≤ x10 + ((0:ℕ):ℝ)/2^0)
    (g2 : x11 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (g4 : x9 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x14 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x8 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 3/4 - s0 := by linear_combination g1 + ex10
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex11
  have h3 : (0:ℝ) ≤ 1/4 - u0 := by linear_combination g3 + ex12
  have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex9
  have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex14
  have h8 : x7 = u0*x6 - u1*x6 := by linear_combination ex7 + (x6)*ex5
  have h9 : x8 = s0 + u0*x6 - u1*x6 := by linear_combination ex8 + h8
  have h10 : (0:ℝ) < u2 := by linear_combination h6
  have h11 : (u2)*x6 = 1 := by linear_combination (rcp_rel ex6 h10.ne')
  have h12 : (0:ℝ) < u0 := by linear_combination h2
  have h13 : (0:ℝ) ≤ -s0*u2 - u0 + u1 + u2 := by linear_combination h4 + (mul_nonneg h10.le h1) + (mul_nonneg h10.le h3) + (mul_nonneg h12.le h6)
  have h14 : (0:ℝ) ≤ 1 - s0 - u0*x6 + u1*x6 := nonneg_of_mul (pow_pos h10 1) (by linear_combination h13 + (-((-u0 + u1)*(u2)^(0:ℕ)*(((u2)*x6)^(0:ℕ))))*h11)
  have h15 : x8 ≤ y0 := by linear_combination h14 + h9 - ey0
  exact h15

/-- candidate stays within the sweep -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (1:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 14) (1:ℝ) (Graph.row wf s u 0 5 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 1 6 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 5 6) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 0 7) rfl rfl) (Graph.row wf s u 4 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 10 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 6 11 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 7 12 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 9 14 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 1 ⟨.le, 0, 10⟩ rfl) (h.get 2 ⟨.ge, 1, 11⟩ rfl) (h.get 3 ⟨.le, 1, 12⟩ rfl) (h.get 4 ⟨.ge, 2, 9⟩ rfl) (h.get 6 ⟨.ge, 3, 14⟩ rfl) (by norm_num)

theorem core4 (s0 u0 u1 u2 x5 x6 x7 x8 x9 x11 x13 x14 y0 y1 : ℝ)
    (ex5 : x5 = (u0 - u1))
    (ex6 : x6 = u2⁻¹)
    (ex7 : x7 = (x5 * x6))
    (ex8 : x8 = (s0 + x7))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex13 : x13 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex14 : x14 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x11 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x9 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x13 + ((0:ℕ):ℝ)/2^0)
    (g6 : x14 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x8 - s0))
    (ey1 : y1 = (u0 - u1))
    : y0 ≤ y1 := by
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex11
  have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex9
  have h5 : (0:ℝ) ≤ 1/32 - u1 := by linear_combination g5 + ex13
  have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex14
  have h8 : x7 = u0*x6 - u1*x6 := by linear_combination ex7 + (x6)*ex5
  have h9 : x8 = s0 + u0*x6 - u1*x6 := by linear_combination ex8 + h8
  have h10 : y0 = u0*x6 - u1*x6 := by linear_combination ey0 + h9
  have h11 : (0:ℝ) < u0 := by linear_combination h2
  have h12 : (0:ℝ) < u2 := by linear_combination h6
  have h13 : (u2)*x6 = 1 := by linear_combination (rcp_rel ex6 h12.ne')
  have h14 : (0:ℝ) ≤ u0 - u1 := by linear_combination 1/2*h11 + 16*(mul_nonneg h11.le h5) + 16*(mul_nonneg h4 h2)
  have h15 : (0:ℝ) ≤ -u0 + u0*u2 + u1 - u1*u2 := by linear_combination (mul_nonneg h6 h14)
  have h16 : (0:ℝ) ≤ u0 - u0*x6 - u1 + u1*x6 := nonneg_of_mul (pow_pos h12 1) (by linear_combination h15 + (-((-u0 + u1)*(u2)^(0:ℕ)*(((u2)*x6)^(0:ℕ))))*h13)
  have h17 : y0 ≤ y1 := by linear_combination h16 + h10 - ey1
  exact h17

/-- numerical gap bounds advance for v_app   1 in the chosen unit -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) ≤ ((u 0) - (u 1))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 11) (g.valR s u 13) (g.valR s u 14) _ _ (Graph.row wf s u 0 5 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 1 6 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .mul 5 6) rfl rfl) (Graph.row wf s u 3 8 (.bin .add 0 7) rfl rfl) (Graph.row wf s u 4 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 11 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 8 13 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 9 14 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 11⟩ rfl) (h.get 4 ⟨.ge, 2, 9⟩ rfl) (h.get 5 ⟨.le, 2, 13⟩ rfl) (h.get 6 ⟨.ge, 3, 14⟩ rfl) rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 5 13])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 70)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 524289, 73), (11, 524289, 73)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 73), (524289, 73)], [(524289, 70)], [], 1, [(524289, 70)], []⟩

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
def stepSource : Source := ⟨1, 4, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .bin .sub 1 2,
    .una .rcp 3,
    .bin .mul 5 6,
    .bin .add 0 7,
    .bin .sub 5 4,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fe8000000000000 (3) 4,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fa0000000000000 (1) 32,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3f90000000000000 (1) 64],
  [8], [⟨.ge, 0, 10⟩, ⟨.le, 0, 11⟩, ⟨.ge, 1, 12⟩, ⟨.le, 1, 13⟩, ⟨.ge, 2, 10⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 10⟩, ⟨.le, 4, 17⟩, ⟨.ge, 9, 17⟩, ⟨.le, 9, 13⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 9, 10, 11, 12, 13, 14, 15, 16]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
