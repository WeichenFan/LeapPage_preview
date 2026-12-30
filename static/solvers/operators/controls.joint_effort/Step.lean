import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 5, [
    .bin .mul 2 4,
    .bin .add 3 6,
    .bin .mul 1 7,
    .bin .sub 0 8,
    .una .neg 5,
    .bin .sub 9 10,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 11 12,
    .bin .add 10 13,
    .bin .sub 14 5,
    .bin .max 15 12,
    .bin .sub 14 16,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [17], [⟨.ge, 0, 18⟩, ⟨.le, 0, 19⟩, ⟨.ge, 1, 20⟩, ⟨.le, 1, 21⟩, ⟨.ge, 2, 22⟩, ⟨.le, 2, 23⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 24⟩, ⟨.le, 4, 25⟩, ⟨.ge, 5, 26⟩, ⟨.le, 5, 21⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 75, 73, 29, [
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
    .ldF 72 7 0,
    .cvta 10 2,
    .madw 12 1 40 10,
    .ldF 9 12 0,
    .ldF 10 12 8,
    .ldF 11 12 16,
    .ldF 12 12 24,
    .ldF 13 12 32,
    .bin .mul 14 10 12,
    .bin .add 17 11 14,
    .bin .mul 20 9 17,
    .una .neg 23 13,
    .immF 26 13839561654909534208,
    .bit .ge 15 9 26,
    .imm32 74 1,
    .and32 16 74 15,
    .immF 44 4616189618054758400,
    .bit .le 19 9 44,
    .and32 20 16 19,
    .immF 34 13835058055282163712,
    .bit .ge 23 10 34,
    .and32 24 20 23,
    .immF 36 4611686018427387904,
    .bit .le 27 10 36,
    .and32 28 24 27,
    .bit .ge 31 11 34,
    .and32 32 28 31,
    .bit .le 35 11 36,
    .and32 36 32 35,
    .immF 38 4598175219545276416,
    .bit .ge 39 12 38,
    .and32 40 36 39,
    .immF 40 4607182418800017408,
    .bit .le 43 12 40,
    .and32 44 40 43,
    .immF 42 4602678819172646912,
    .bit .ge 47 13 42,
    .and32 48 44 47,
    .bit .le 51 13 44,
    .and32 52 48 51,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 74 1,
    .imm32 72 0,
    .movF 71 72], .next⟩,
  ⟨some 3, true, [
    .and32 58 74 52,
    .bin .sub 45 71 20,
    .bin .sub 48 45 23,
    .immF 62 0,
    .bin .max 51 48 62,
    .bin .add 54 23 51,
    .bin .sub 57 54 13,
    .bin .max 60 57 62,
    .bin .sub 72 54 60,
    .immF 67 13844065254536904704,
    .bit .ge 61 71 67,
    .and32 62 58 61,
    .immF 69 4620693217682128896,
    .bit .le 65 71 69,
    .and32 74 62 65,
    .add32 72 72 1,
    .setpR .lt 3 72 8,
    .movF 71 72], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 19 3,
    .madw 21 1 8 19,
    .cvta 23 4,
    .madw 25 1 4 23,
    .stF 21 0 72,
    .st32 25 0 74], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 18, 19, 20, 21, 22, 23, 24, 25, 26],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 6, 0, 7, 0, 0, 8, 0, 0, 9, 0, 0, 10, 0, 11, 0, 0],
  [0, 0, 0],
  [0, 9, 11, 0, 13, 14, 15, 16, 17, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(71, (.val 0)), (20, (.val 8)), (23, (.val 10)), (13, (.val 5))], [(74, (.flg true 0)), (52, (.flg false 4092)), (72, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(72, (.val 0))], [(1, .env), (74, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex6 : x6 = (u1 * u3))
    (ex7 : x7 = (u2 + x6))
    (ex8 : x8 = (u0 * x7))
    (ex9 : x9 = (s0 - x8))
    (ex10 : x10 = (-u4))
    (ex11 : x11 = (x9 - x10))
    (ex12 : x12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (max x11 x12))
    (ex14 : x14 = (x10 + x13))
    (ex15 : x15 = (x14 - u4))
    (ex16 : x16 = (max x15 x12))
    (ex17 : x17 = (x14 - x16))
    (ey0 : y0 = (u1 * u3))
    (ey1 : y1 = (u2 + y0))
    (ey2 : y2 = (u0 * y1))
    (ey3 : y3 = (s0 - y2))
    (ey4 : y4 = (-u4))
    (ey5 : y5 = (y3 - y4))
    (ey6 : y6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey7 : y7 = (max y5 y6))
    (ey8 : y8 = (y4 + y7))
    (ey9 : y9 = (y8 - u4))
    (ey10 : y10 = (max y9 y6))
    (ey11 : y11 = (y8 - y10))
    : x17 = y11 := by
  have h12 : x7 = u1*u3 + u2 := by linear_combination ex7 + ex6
  have h13 : x8 = u0*u1*u3 + u0*u2 := by linear_combination ex8 + (u0)*h12
  have h14 : x9 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex9 - h13
  have h15 : x11 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination ex11 + h14 - ex10
  have h18 : x14 = -u4 + x13 := by linear_combination ex14 + ex10
  have h19 : x15 = -2*u4 + x13 := by linear_combination ex15 + h18
  have h22 : x17 = -u4 + x13 - x16 := by linear_combination ex17 + h18
  have h23 : y1 = u1*u3 + u2 := by linear_combination ey1 + ey0
  have h24 : y2 = u0*u1*u3 + u0*u2 := by linear_combination ey2 + (u0)*h23
  have h25 : y3 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ey3 - h24
  have h26 : y5 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination ey5 + h25 - ey4
  have h27 : y5 = x11 := by linear_combination h26 - h15
  have h28 : y6 = x12 := by linear_combination ey6 - ex12
  have h29 : y7 = x13 := ey7.trans ((congrArg₂ max h27 h28).trans ex13.symm)
  have h30 : y8 = -u4 + x13 := by linear_combination ey8 + ey4 + h29
  have h31 : y9 = -2*u4 + x13 := by linear_combination ey9 + h30
  have h32 : y9 = x15 := by linear_combination h31 - h19
  have h33 : y10 = x16 := ey10.trans ((congrArg₂ max h32 h28).trans ex16.symm)
  have h34 : y11 = -u4 + x13 - x16 := by linear_combination ey11 + h30 - h33
  have h35 : x17 = y11 := by linear_combination h22 - h34
  exact h35

/-- post solve drive clamp -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = (((-(u 4)) + (max (((s 0) - ((u 0) * ((u 2) + ((u 1) * (u 3))))) - (-(u 4))) (0:ℝ))) - (max (((-(u 4)) + (max (((s 0) - ((u 0) * ((u 2) + ((u 1) * (u 3))))) - (-(u 4))) (0:ℝ))) - (u 4)) (0:ℝ)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 4 5 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) _ _ _ _ _ _ (0:ℝ) _ _ _ _ _ (Graph.row wf s u 0 6 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 6) rfl rfl) (Graph.row wf s u 2 8 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 3 9 (.bin .sub 0 8) rfl rfl) (Graph.row wf s u 4 10 (.una .neg 5) rfl rfl) (Graph.row wf s u 5 11 (.bin .sub 9 10) rfl rfl) (Graph.row wf s u 6 12 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 7 13 (.bin .max 11 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 10 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .sub 14 5) rfl rfl) (Graph.row wf s u 10 16 (.bin .max 15 12) rfl rfl) (Graph.row wf s u 11 17 (.bin .sub 14 16) rfl rfl) rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core1 (u4 x10 x12 x13 x14 x15 x16 x17 : ℝ)
    (ex10 : x10 = (-u4))
    (ex14 : x14 = (x10 + x13))
    (ex15 : x15 = (x14 - u4))
    (ex16 : x16 = (max x15 x12))
    (ex17 : x17 = (x14 - x16))
    : x17 ≤ u4 := by
  have h18 : x14 = -u4 + x13 := by linear_combination ex14 + ex10
  have h19 : x15 = -2*u4 + x13 := by linear_combination ex15 + h18
  have h20 : (0:ℝ) ≤ 2*u4 - x13 + x16 := by linear_combination ((le_max_left _ _).trans_eq ex16.symm) - h19
  have h22 : x17 = -u4 + x13 - x16 := by linear_combination ex17 + h18
  have h23 : x17 ≤ u4 := by linear_combination h20 + h22
  exact h23

/-- effort below positive limit -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (u 4)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 4 5 rfl rfl)]
  exact core1 (g.valR s u 5) (g.valR s u 10) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (Graph.row wf s u 4 10 (.una .neg 5) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 10 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .sub 14 5) rfl rfl) (Graph.row wf s u 10 16 (.bin .max 15 12) rfl rfl) (Graph.row wf s u 11 17 (.bin .sub 14 16) rfl rfl)

theorem core2 (s0 u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x26 y0 : ℝ)
    (ex6 : x6 = (u1 * u3))
    (ex7 : x7 = (u2 + x6))
    (ex8 : x8 = (u0 * x7))
    (ex9 : x9 = (s0 - x8))
    (ex10 : x10 = (-u4))
    (ex11 : x11 = (x9 - x10))
    (ex12 : x12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (max x11 x12))
    (ex14 : x14 = (x10 + x13))
    (ex15 : x15 = (x14 - u4))
    (ex16 : x16 = (max x15 x12))
    (ex17 : x17 = (x14 - x16))
    (ex26 : x26 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g10 : x26 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u4))
    : y0 ≤ x17 := by
  rcases lt_or_ge x11 x12 with c0 | c0
  · have h10 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g10 - ex26
    have h17 : x13 = 0 := by linear_combination (max_no ex13 c0.le) + ex12
    have h18 : x14 = -u4 := by linear_combination ex14 + ex10 + h17
    have h19 : x15 = -2*u4 := by linear_combination ex15 + h18
    have h20 : (0:ℝ) ≤ 2*u4 := by linear_combination 2*h10
    have h21 : x15 ≤ x12 := by linear_combination h20 + h19 - ex12
    have h22 : x16 = 0 := by linear_combination (max_no ex16 h21) + ex12
    have h23 : x17 = -u4 := by linear_combination ex17 + h18 - h22
    have h24 : (0:ℝ) ≤ 0 := by norm_num
    have h25 : y0 ≤ x17 := by linear_combination h24 + ey0 - h23
    exact h25
  · rcases lt_or_ge x15 x12 with c1 | c1
    · have h12 : x7 = u1*u3 + u2 := by linear_combination ex7 + ex6
      have h13 : x8 = u0*u1*u3 + u0*u2 := by linear_combination ex8 + (u0)*h12
      have h14 : x9 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex9 - h13
      have h15 : x11 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination ex11 + h14 - ex10
      have h16 : (0:ℝ) ≤ s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination c0 - ex12 + h15
      have h17 : x13 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination (max_yes ex13 c0) + h15
      have h18 : x14 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex14 + ex10 + h17
      have h21 : x16 = 0 := by linear_combination (max_no ex16 c1.le) + ex12
      have h22 : x17 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex17 + h18 - h21
      have h23 : y0 ≤ x17 := by linear_combination h16 + ey0 - h22
      exact h23
    · have h10 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g10 - ex26
      have h12 : x7 = u1*u3 + u2 := by linear_combination ex7 + ex6
      have h13 : x8 = u0*u1*u3 + u0*u2 := by linear_combination ex8 + (u0)*h12
      have h14 : x9 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex9 - h13
      have h15 : x11 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination ex11 + h14 - ex10
      have h17 : x13 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination (max_yes ex13 c0) + h15
      have h18 : x14 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex14 + ex10 + h17
      have h19 : x15 = s0 - u0*u1*u3 - u0*u2 - u4 := by linear_combination ex15 + h18
      have h21 : x16 = s0 - u0*u1*u3 - u0*u2 - u4 := by linear_combination (max_yes ex16 c1) + h19
      have h22 : x17 = u4 := by linear_combination ex17 + h18 - h21
      have h23 : (0:ℝ) ≤ 2*u4 := by linear_combination 2*h10
      have h24 : y0 ≤ x17 := by linear_combination h23 + ey0 - h22
      exact h24

/-- effort above negative limit -/
def Fact2 (s u n : Nat → ℝ) : Prop := (-(u 4)) ≤ (n 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 4 5 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 26) _ (Graph.row wf s u 0 6 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 6) rfl rfl) (Graph.row wf s u 2 8 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 3 9 (.bin .sub 0 8) rfl rfl) (Graph.row wf s u 4 10 (.una .neg 5) rfl rfl) (Graph.row wf s u 5 11 (.bin .sub 9 10) rfl rfl) (Graph.row wf s u 6 12 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 7 13 (.bin .max 11 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 10 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .sub 14 5) rfl rfl) (Graph.row wf s u 10 16 (.bin .max 15 12) rfl rfl) (Graph.row wf s u 11 17 (.bin .sub 14 16) rfl rfl) (Graph.row wf s u 20 26 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 10 ⟨.ge, 5, 26⟩ rfl) rfl

theorem core3 (s0 u0 u1 u2 u3 u4 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x26 y0 : ℝ)
    (ex6 : x6 = (u1 * u3))
    (ex7 : x7 = (u2 + x6))
    (ex8 : x8 = (u0 * x7))
    (ex9 : x9 = (s0 - x8))
    (ex10 : x10 = (-u4))
    (ex11 : x11 = (x9 - x10))
    (ex12 : x12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (max x11 x12))
    (ex14 : x14 = (x10 + x13))
    (ex15 : x15 = (x14 - u4))
    (ex16 : x16 = (max x15 x12))
    (ex17 : x17 = (x14 - x16))
    (ex26 : x26 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g10 : x26 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = |x17|)
    : y0 ≤ u4 := by
  rcases lt_or_ge x11 x12 with c0 | c0
  · have h10 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g10 - ex26
    have h17 : x13 = 0 := by linear_combination (max_no ex13 c0.le) + ex12
    have h18 : x14 = -u4 := by linear_combination ex14 + ex10 + h17
    have h19 : x15 = -2*u4 := by linear_combination ex15 + h18
    have h20 : (0:ℝ) ≤ 2*u4 := by linear_combination 2*h10
    have h21 : x15 ≤ x12 := by linear_combination h20 + h19 - ex12
    have h22 : x16 = 0 := by linear_combination (max_no ex16 h21) + ex12
    have h23 : x17 = -u4 := by linear_combination ex17 + h18 - h22
    have h24 : (0:ℝ) ≤ u4 := by linear_combination h10
    have h25 : x17 ≤ 0 := by linear_combination h24 + h23
    have h26 : y0 = u4 := by linear_combination (abs_no ey0 h25) - h23
    have h27 : (0:ℝ) ≤ 0 := by norm_num
    have h28 : y0 ≤ u4 := by linear_combination h27 + h26
    exact h28
  · rcases lt_or_ge x15 x12 with c1 | c1
    · rcases lt_or_ge x17 0 with c2 | c2
      · have h12 : x7 = u1*u3 + u2 := by linear_combination ex7 + ex6
        have h13 : x8 = u0*u1*u3 + u0*u2 := by linear_combination ex8 + (u0)*h12
        have h14 : x9 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex9 - h13
        have h15 : x11 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination ex11 + h14 - ex10
        have h16 : (0:ℝ) ≤ s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination c0 - ex12 + h15
        have h17 : x13 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination (max_yes ex13 c0) + h15
        have h18 : x14 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex14 + ex10 + h17
        have h21 : x16 = 0 := by linear_combination (max_no ex16 c1.le) + ex12
        have h22 : x17 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex17 + h18 - h21
        have h24 : y0 = -s0 + u0*u1*u3 + u0*u2 := by linear_combination (abs_no ey0 c2.le) - h22
        have h25 : y0 ≤ u4 := by linear_combination h16 + h24
        exact h25
      · have h12 : x7 = u1*u3 + u2 := by linear_combination ex7 + ex6
        have h13 : x8 = u0*u1*u3 + u0*u2 := by linear_combination ex8 + (u0)*h12
        have h14 : x9 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex9 - h13
        have h15 : x11 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination ex11 + h14 - ex10
        have h17 : x13 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination (max_yes ex13 c0) + h15
        have h18 : x14 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex14 + ex10 + h17
        have h19 : x15 = s0 - u0*u1*u3 - u0*u2 - u4 := by linear_combination ex15 + h18
        have h20 : (0:ℝ) < -s0 + u0*u1*u3 + u0*u2 + u4 := by linear_combination c1 - h19 + ex12
        have h21 : x16 = 0 := by linear_combination (max_no ex16 c1.le) + ex12
        have h22 : x17 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex17 + h18 - h21
        have h24 : y0 = s0 - u0*u1*u3 - u0*u2 := by linear_combination (abs_yes ey0 c2) + h22
        have h25 : y0 ≤ u4 := by linear_combination h20.le + h24
        exact h25
    · have h10 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g10 - ex26
      have h12 : x7 = u1*u3 + u2 := by linear_combination ex7 + ex6
      have h13 : x8 = u0*u1*u3 + u0*u2 := by linear_combination ex8 + (u0)*h12
      have h14 : x9 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex9 - h13
      have h15 : x11 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination ex11 + h14 - ex10
      have h17 : x13 = s0 - u0*u1*u3 - u0*u2 + u4 := by linear_combination (max_yes ex13 c0) + h15
      have h18 : x14 = s0 - u0*u1*u3 - u0*u2 := by linear_combination ex14 + ex10 + h17
      have h19 : x15 = s0 - u0*u1*u3 - u0*u2 - u4 := by linear_combination ex15 + h18
      have h21 : x16 = s0 - u0*u1*u3 - u0*u2 - u4 := by linear_combination (max_yes ex16 c1) + h19
      have h22 : x17 = u4 := by linear_combination ex17 + h18 - h21
      have h23 : (0:ℝ) ≤ u4 := by linear_combination h10
      have h24 : 0 ≤ x17 := by linear_combination h23 - h22
      have h25 : y0 = u4 := by linear_combination (abs_yes ey0 h24) + h22
      have h26 : (0:ℝ) ≤ 0 := by norm_num
      have h27 : y0 ≤ u4 := by linear_combination h26 + h25
      exact h27

/-- bounded effort magnitude -/
def Fact3 (s u n : Nat → ℝ) : Prop := |(n 0)| ≤ (u 4)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 4 5 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 26) _ (Graph.row wf s u 0 6 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 1 7 (.bin .add 3 6) rfl rfl) (Graph.row wf s u 2 8 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 3 9 (.bin .sub 0 8) rfl rfl) (Graph.row wf s u 4 10 (.una .neg 5) rfl rfl) (Graph.row wf s u 5 11 (.bin .sub 9 10) rfl rfl) (Graph.row wf s u 6 12 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 7 13 (.bin .max 11 12) rfl rfl) (Graph.row wf s u 8 14 (.bin .add 10 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .sub 14 5) rfl rfl) (Graph.row wf s u 10 16 (.bin .max 15 12) rfl rfl) (Graph.row wf s u 11 17 (.bin .sub 14 16) rfl rfl) (Graph.row wf s u 20 26 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 10 ⟨.ge, 5, 26⟩ rfl) rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 6 21])
def gStep : StepCert := ⟨100, gPlan, [(0, 608257, 64)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(608257, 64)], [], 1, [(608257, 64)], []⟩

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
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .bin .mul 2 4,
    .bin .add 3 6,
    .bin .mul 1 7,
    .bin .sub 0 8,
    .una .neg 5,
    .bin .sub 9 10,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 11 12,
    .bin .add 10 13,
    .bin .sub 14 5,
    .bin .max 15 12,
    .bin .sub 14 16,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [17], [⟨.ge, 0, 18⟩, ⟨.le, 0, 19⟩, ⟨.ge, 1, 20⟩, ⟨.le, 1, 21⟩, ⟨.ge, 2, 22⟩, ⟨.le, 2, 23⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 24⟩, ⟨.le, 4, 25⟩, ⟨.ge, 5, 26⟩, ⟨.le, 5, 21⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
