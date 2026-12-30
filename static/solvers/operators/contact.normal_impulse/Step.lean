import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 2, [
    .bin .sub 2 0,
    .una .rcp 3,
    .bin .mul 4 5,
    .bin .add 1 6,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 7 8,
    .bin .sub 9 1,
    .bin .mul 3 10,
    .bin .add 0 11,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [12, 9], [⟨.ge, 0, 13⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 13⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 14⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 61, 28, [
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
    .ldF 59 7 0,
    .ldF 60 7 8,
    .cvta 11 2,
    .madw 13 1 16 11,
    .ldF 14 13 0,
    .ldF 15 13 8,
    .una .rcp 16 15,
    .immF 19 13844065254536904704,
    .bit .ge 15 14 19,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 25 4620693217682128896,
    .bit .le 19 14 25,
    .and32 20 16 19,
    .immF 23 4607182418800017408,
    .bit .ge 23 15 23,
    .and32 24 20 23,
    .bit .le 27 15 25,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0,
    .movF 57 60,
    .movF 58 59], .next⟩,
  ⟨some 3, true, [
    .and32 34 58 28,
    .bin .sub 26 14 58,
    .bin .mul 29 26 16,
    .bin .add 32 57 29,
    .immF 52 0,
    .bin .max 60 32 52,
    .bin .sub 38 60 57,
    .bin .mul 41 15 38,
    .bin .add 59 58 41,
    .immF 48 13844065254536904704,
    .bit .ge 37 58 48,
    .and32 38 34 37,
    .immF 54 4620693217682128896,
    .bit .le 41 58 54,
    .and32 42 38 41,
    .bit .ge 45 57 52,
    .and32 46 42 45,
    .bit .le 49 57 54,
    .and32 58 46 49,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 57 60,
    .movF 58 59], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 17 3,
    .madw 19 1 16 17,
    .cvta 21 4,
    .madw 23 1 4 21,
    .stF 19 0 59,
    .stF 19 8 60,
    .st32 23 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 5, 8, 13, 14, 15],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 5, 0, 4, 0, 0, 0, 5, 0, 0, 6, 0, 7, 0, 0],
  [0, 0, 0, 0],
  [0, 4, 6, 7, 0, 9, 10, 11, 12, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(14, (.val 2)), (58, (.val 0)), (16, (.val 5)), (57, (.val 1)), (15, (.val 3))], [(58, (.flg true 0)), (28, (.flg false 240)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(59, (.val 0)), (60, (.val 1))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 u1 x9 x10 x11 x12 y0 y1 y2 y3 : ℝ)
    (ex10 : x10 = (x9 - s1))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (s0 + x11))
    (ey0 : y0 = (s1 * u1))
    (ey1 : y1 = (x12 + y0))
    (ey2 : y2 = (x9 * u1))
    (ey3 : y3 = (s0 + y2))
    : y1 = y3 := by
  linear_combination (-1) * ey3 + (-1) * ey2 + ey1 + ey0 + ex12 + ex11 + (u1) * ex10

/-- normal velocity balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) + ((s 1) * (u 1))) = ((s 0) + ((n 1) * (u 1)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) _ _ _ _ (Graph.row wf s u 6 10 (.bin .sub 9 1) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) rfl rfl rfl rfl

theorem core1 (x7 x8 x9 y0 : ℝ)
    (ex8 : x8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (max x7 x8))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x9 := by
  have h11 : (0:ℝ) ≤ x9 := by linear_combination ((le_max_right _ _).trans_eq ex9.symm) - ex8
  have h12 : y0 ≤ x9 := by linear_combination h11 + ey0
  exact h12

/-- nonnegative normal impulse -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 1)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (0:ℝ) (Graph.row wf s u 4 8 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 9 (.bin .max 7 8) rfl rfl) (by norm_num)

theorem core2 (s0 s1 u0 u1 x4 x5 x6 x7 x8 x9 x10 x11 x12 x15 y0 y1 : ℝ)
    (ex4 : x4 = (u0 - s0))
    (ex5 : x5 = u1⁻¹)
    (ex6 : x6 = (x4 * x5))
    (ex7 : x7 = (s1 + x6))
    (ex9 : x9 = (max x7 x8))
    (ex10 : x10 = (x9 - s1))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (s0 + x11))
    (ex15 : x15 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x15 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x12 - u0))
    : y0 ≤ y1 := by
  have h6 : (0:ℝ) ≤ -1 + u1 := by linear_combination g6 - ex15
  have h8 : x6 = -s0*x5 + u0*x5 := by linear_combination ex6 + (x5)*ex4
  have h9 : x7 = -s0*x5 + s1 + u0*x5 := by linear_combination ex7 + h8
  have h10 : (0:ℝ) ≤ s0*x5 - s1 - u0*x5 + x9 := by linear_combination ((le_max_left _ _).trans_eq ex9.symm) - h9
  have h12 : x11 = -s1*u1 + u1*x9 := by linear_combination ex11 + (u1)*ex10
  have h13 : x12 = s0 - s1*u1 + u1*x9 := by linear_combination ex12 + h12
  have h14 : y1 = s0 - s1*u1 - u0 + u1*x9 := by linear_combination ey1 + h13
  have h15 : (0:ℝ) < u1 := by linear_combination h6
  have h16 : (u1)*x5 = 1 := by linear_combination (rcp_rel ex5 h15.ne')
  have h17 : (0:ℝ) ≤ s0 - s1*u1 - u0 + u1*x9 := by linear_combination (mul_nonneg (pow_pos h15 1).le h10) + ((s0 - u0)*(u1)^(0:ℕ)*(((u1)*x5)^(0:ℕ)))*h16
  have h20 : y0 ≤ y1 := by linear_combination h17 + ey0 - h14
  exact h20

/-- nonnegative normal residual -/
def Fact2 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ ((n 0) - (u 0))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 2 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) (0:ℝ) _ (Graph.row wf s u 0 4 (.bin .sub 2 0) rfl rfl) (Graph.row wf s u 1 5 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 4 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 1 6) rfl rfl) (Graph.row wf s u 5 9 (.bin .max 7 8) rfl rfl) (Graph.row wf s u 6 10 (.bin .sub 9 1) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 11 15 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 6 ⟨.ge, 3, 15⟩ rfl) (by norm_num) rfl

theorem core3 (s0 s1 u0 u1 x4 x5 x6 x7 x8 x9 x10 x11 x12 x15 y0 y1 y2 : ℝ)
    (ex4 : x4 = (u0 - s0))
    (ex5 : x5 = u1⁻¹)
    (ex6 : x6 = (x4 * x5))
    (ex7 : x7 = (s1 + x6))
    (ex8 : x8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (max x7 x8))
    (ex10 : x10 = (x9 - s1))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (s0 + x11))
    (ex15 : x15 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x15 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x12 - u0))
    (ey1 : y1 = (x9 * y0))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 = y2 := by
  rcases lt_or_ge x7 x8 with c0 | c0
  · have h11 : x9 = 0 := by linear_combination (max_no ex9 c0.le) + ex8
    have h12 : x10 = -s1 := by linear_combination ex10 + h11
    have h13 : x11 = -s1*u1 := by linear_combination ex11 + (u1)*h12
    have h14 : x12 = s0 - s1*u1 := by linear_combination ex12 + h13
    have h15 : y0 = s0 - s1*u1 - u0 := by linear_combination ey0 + h14
    have h16 : y1 = 0 := by linear_combination ey1 + (y0)*h11 + (0)*h15
    have h17 : y1 = y2 := by linear_combination h16 - ey2
    exact h17
  · have h6 : (0:ℝ) ≤ -1 + u1 := by linear_combination g6 - ex15
    have h8 : x6 = -s0*x5 + u0*x5 := by linear_combination ex6 + (x5)*ex4
    have h9 : x7 = -s0*x5 + s1 + u0*x5 := by linear_combination ex7 + h8
    have h11 : x9 = -s0*x5 + s1 + u0*x5 := by linear_combination (max_yes ex9 c0) + h9
    have h12 : x10 = -s0*x5 + u0*x5 := by linear_combination ex10 + h11
    have h13 : x11 = -s0*u1*x5 + u0*u1*x5 := by linear_combination ex11 + (u1)*h12
    have h14 : x12 = s0 - s0*u1*x5 + u0*u1*x5 := by linear_combination ex12 + h13
    have h15 : y0 = s0 - s0*u1*x5 - u0 + u0*u1*x5 := by linear_combination ey0 + h14
    have h16 : y1 = s0*s1 - s0*s1*u1*x5 - 2*s0*u0*u1*x5^(2:ℕ) + 2*s0*u0*x5 + s0^(2:ℕ)*u1*x5^(2:ℕ) - s0^(2:ℕ)*x5 - s1*u0 + s1*u0*u1*x5 + u0^(2:ℕ)*u1*x5^(2:ℕ) - u0^(2:ℕ)*x5 := by linear_combination ey1 + (y0)*h11 + (-s0*x5 + s1 + u0*x5)*h15
    have h17 : (0:ℝ) < u1 := by linear_combination h6
    have h18 : (u1)*x5 = 1 := by linear_combination (rcp_rel ex5 h17.ne')
    have h19 : 1 - u1*x5 = 0 := zero_of_mul (pow_pos h17 1).ne' (by linear_combination ((-u1)*(u1)^(0:ℕ)*(((u1)*x5)^(0:ℕ)))*h18)
    have h20 : u1*x5^(2:ℕ) - x5 = 0 := zero_of_mul (pow_pos h17 2).ne' (by linear_combination ((-1)*(u1)^(1:ℕ)*(((u1)*x5)^(0:ℕ)) + (u1)*(u1)^(0:ℕ)*(((u1)*x5)^(0:ℕ) + ((u1)*x5)^(1:ℕ)))*h18)
    have h21 : s0*s1 - s0*s1*u1*x5 - 2*s0*u0*u1*x5^(2:ℕ) + 2*s0*u0*x5 + s0^(2:ℕ)*u1*x5^(2:ℕ) - s0^(2:ℕ)*x5 - s1*u0 + s1*u0*u1*x5 + u0^(2:ℕ)*u1*x5^(2:ℕ) - u0^(2:ℕ)*x5 = 0 := by linear_combination (s0*s1 - s1*u0)*h19 + (-2*s0*u0 + s0^(2:ℕ) + u0^(2:ℕ))*h20
    have h22 : y1 = y2 := by linear_combination h16 - ey2 + h21
    exact h22

/-- normal complementarity -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 1) * ((n 0) - (u 0))) = (0:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 2 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) _ _ (0:ℝ) (Graph.row wf s u 0 4 (.bin .sub 2 0) rfl rfl) (Graph.row wf s u 1 5 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 4 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 1 6) rfl rfl) (Graph.row wf s u 4 8 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 9 (.bin .max 7 8) rfl rfl) (Graph.row wf s u 6 10 (.bin .sub 9 1) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 11 15 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 6 ⟨.ge, 3, 15⟩ rfl) rfl rfl (by norm_num)

theorem core4 (s0 s1 u0 u1 x4 x5 x6 x7 x8 x9 x10 x11 x12 x15 y0 y1 y2 y3 : ℝ)
    (ex4 : x4 = (u0 - s0))
    (ex5 : x5 = u1⁻¹)
    (ex6 : x6 = (x4 * x5))
    (ex7 : x7 = (s1 + x6))
    (ex8 : x8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (max x7 x8))
    (ex10 : x10 = (x9 - s1))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (s0 + x11))
    (ex15 : x15 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x8 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x15 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x12 - u0))
    (ey1 : y1 = (s0 - u0))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (max y1 y2))
    : y0 ≤ y3 := by
  rcases lt_or_ge y1 y2 with c0 | c0
  · rcases lt_or_ge x7 x8 with c1 | c1
    · have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex8
      have h6 : (0:ℝ) ≤ -1 + u1 := by linear_combination g6 - ex15
      have h11 : (0:ℝ) < -s0 + u0 := by linear_combination c0 - ey1 + ey2
      have h12 : (0:ℝ) < u1 := by linear_combination h6
      have h15 : x9 = 0 := by linear_combination (max_no ex9 c1.le) + ex8
      have h16 : x10 = -s1 := by linear_combination ex10 + h15
      have h17 : x11 = -s1*u1 := by linear_combination ex11 + (u1)*h16
      have h18 : x12 = s0 - s1*u1 := by linear_combination ex12 + h17
      have h19 : y0 = s0 - s1*u1 - u0 := by linear_combination ey0 + h18
      have h20 : y3 = 0 := by linear_combination (max_no ey3 c0.le) + ey2
      have h21 : (0:ℝ) ≤ -s0 + s1*u1 + u0 := by linear_combination h11 + (mul_nonneg h2 h12.le)
      have h22 : y0 ≤ y3 := by linear_combination h21 + h19 - h20
      exact h22
    · have h6 : (0:ℝ) ≤ -1 + u1 := by linear_combination g6 - ex15
      have h8 : x6 = -s0*x5 + u0*x5 := by linear_combination ex6 + (x5)*ex4
      have h9 : x7 = -s0*x5 + s1 + u0*x5 := by linear_combination ex7 + h8
      have h12 : x9 = -s0*x5 + s1 + u0*x5 := by linear_combination (max_yes ex9 c1) + h9
      have h13 : x10 = -s0*x5 + u0*x5 := by linear_combination ex10 + h12
      have h14 : x11 = -s0*u1*x5 + u0*u1*x5 := by linear_combination ex11 + (u1)*h13
      have h15 : x12 = s0 - s0*u1*x5 + u0*u1*x5 := by linear_combination ex12 + h14
      have h16 : y0 = s0 - s0*u1*x5 - u0 + u0*u1*x5 := by linear_combination ey0 + h15
      have h17 : y3 = 0 := by linear_combination (max_no ey3 c0.le) + ey2
      have h18 : (0:ℝ) < u1 := by linear_combination h6
      have h19 : (u1)*x5 = 1 := by linear_combination (rcp_rel ex5 h18.ne')
      have h20 : (0:ℝ) ≤ 0 := by norm_num
      have h21 : (0:ℝ) ≤ -s0 + s0*u1*x5 + u0 - u0*u1*x5 := nonneg_of_mul (pow_pos h18 1) (by linear_combination h20 + (-((s0*u1 - u0*u1)*(u1)^(0:ℕ)*(((u1)*x5)^(0:ℕ))))*h19)
      have h22 : y0 ≤ y3 := by linear_combination h21 + h16 - h17
      exact h22
  · rcases lt_or_ge x7 x8 with c1 | c1
    · have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex8
      have h6 : (0:ℝ) ≤ -1 + u1 := by linear_combination g6 - ex15
      have h12 : x9 = 0 := by linear_combination (max_no ex9 c1.le) + ex8
      have h13 : x10 = -s1 := by linear_combination ex10 + h12
      have h14 : x11 = -s1*u1 := by linear_combination ex11 + (u1)*h13
      have h15 : x12 = s0 - s1*u1 := by linear_combination ex12 + h14
      have h16 : y0 = s0 - s1*u1 - u0 := by linear_combination ey0 + h15
      have h17 : y3 = s0 - u0 := by linear_combination (max_yes ey3 c0) + ey1
      have h18 : (0:ℝ) < u1 := by linear_combination h6
      have h19 : (0:ℝ) ≤ s1*u1 := by linear_combination (mul_nonneg h2 h18.le)
      have h20 : y0 ≤ y3 := by linear_combination h19 + h16 - h17
      exact h20
    · have h6 : (0:ℝ) ≤ -1 + u1 := by linear_combination g6 - ex15
      have h8 : x6 = -s0*x5 + u0*x5 := by linear_combination ex6 + (x5)*ex4
      have h9 : x7 = -s0*x5 + s1 + u0*x5 := by linear_combination ex7 + h8
      have h11 : (0:ℝ) ≤ s0 - u0 := by linear_combination c0 - ey2 + ey1
      have h12 : x9 = -s0*x5 + s1 + u0*x5 := by linear_combination (max_yes ex9 c1) + h9
      have h13 : x10 = -s0*x5 + u0*x5 := by linear_combination ex10 + h12
      have h14 : x11 = -s0*u1*x5 + u0*u1*x5 := by linear_combination ex11 + (u1)*h13
      have h15 : x12 = s0 - s0*u1*x5 + u0*u1*x5 := by linear_combination ex12 + h14
      have h16 : y0 = s0 - s0*u1*x5 - u0 + u0*u1*x5 := by linear_combination ey0 + h15
      have h17 : y3 = s0 - u0 := by linear_combination (max_yes ey3 c0) + ey1
      have h18 : (0:ℝ) < u1 := by linear_combination h6
      have h19 : (u1)*x5 = 1 := by linear_combination (rcp_rel ex5 h18.ne')
      have h20 : (0:ℝ) ≤ s0*u1 - u0*u1 := by linear_combination (mul_nonneg h18.le h11)
      have h21 : (0:ℝ) ≤ s0*u1*x5 - u0*u1*x5 := nonneg_of_mul (pow_pos h18 1) (by linear_combination h20 + (-((s0*u1 - u0*u1)*(u1)^(0:ℕ)*(((u1)*x5)^(0:ℕ))))*h19)
      have h22 : y0 ≤ y3 := by linear_combination h21 + h16 - h17
      exact h22

/-- normal residual bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 0) - (u 0)) ≤ (max ((s 0) - (u 0)) (0:ℝ))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) _ _ (0:ℝ) _ (Graph.row wf s u 0 4 (.bin .sub 2 0) rfl rfl) (Graph.row wf s u 1 5 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 6 (.bin .mul 4 5) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 1 6) rfl rfl) (Graph.row wf s u 4 8 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 9 (.bin .max 7 8) rfl rfl) (Graph.row wf s u 6 10 (.bin .sub 9 1) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 11 15 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 8⟩ rfl) (h.get 6 ⟨.ge, 3, 15⟩ rfl) rfl rfl (by norm_num) rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.cut [.fwd 4 12] (3) (5070602400912917605986812821504) (.cut [.fwd 5 1, .fwd 11 2] (3) (2535301200456458802993406410752) (.leaf [.fwd 5 1, .fwd 11 2]) (.leaf [.fwd 5 3, .fwd 9 4])) (.cut [.fwd 5 3, .fwd 9 4] (1) (5070602400912917605986812821504) (.leaf [.fwd 7 1, .fwd 9 4]) (.leaf [.fwd 7 1, .fwd 10 3])))
def gStep : StepCert := ⟨100, gPlan, [(0, 802817, 64), (1, 589825, 66)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(802817, 64), (589825, 66)], [], 1, [(802817, 64), (589825, 66)], []⟩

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
def stepSource : Source := ⟨2, 2, 0, [
    .state 0,
    .state 1,
    .inp 0,
    .inp 1,
    .bin .sub 2 0,
    .una .rcp 3,
    .bin .mul 4 5,
    .bin .add 1 6,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 7 8,
    .bin .sub 9 1,
    .bin .mul 3 10,
    .bin .add 0 11,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [12, 9], [⟨.ge, 0, 13⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 13⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 14⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
