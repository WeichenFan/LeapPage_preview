import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 2, [
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 1 4,
    .bin .add 2 5,
    .una .neg 6,
    .bin .mul 4 7,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 8 9,
    .bin .mul 4 10,
    .bin .add 3 11,
    .una .neg 12,
    .bin .mul 4 13,
    .bin .max 14 9,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc020000000000000 (-8) 1],
  [10, 15], [⟨.ge, 0, 9⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 17⟩, ⟨.le, 3, 16⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 65, 28, [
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
    .ldF 63 7 0,
    .ldF 64 7 8,
    .cvta 11 2,
    .madw 13 1 16 11,
    .ldF 13 13 0,
    .ldF 14 13 8,
    .immF 20 13844065254536904704,
    .bit .ge 15 13 20,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 22 4620693217682128896,
    .bit .le 19 13 22,
    .and32 20 16 19,
    .bit .ge 23 14 20,
    .and32 24 20 23,
    .bit .le 27 14 22,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0,
    .movF 61 64,
    .movF 62 63], .next⟩,
  ⟨some 3, true, [
    .and32 34 58 28,
    .immF 46 4602678819172646912,
    .bin .mul 23 61 46,
    .bin .add 26 13 23,
    .una .neg 29 26,
    .bin .mul 31 46 29,
    .immF 56 0,
    .bin .max 63 31 56,
    .bin .mul 37 46 63,
    .bin .add 40 14 37,
    .una .neg 43 40,
    .bin .mul 45 46 43,
    .bin .max 64 45 56,
    .bit .ge 37 62 56,
    .and32 38 34 37,
    .immF 58 4620693217682128896,
    .bit .le 41 62 58,
    .and32 42 38 41,
    .bit .ge 45 61 56,
    .and32 46 42 45,
    .bit .le 49 61 58,
    .and32 58 46 49,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 61 64,
    .movF 62 63], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 17 3,
    .madw 19 1 16 17,
    .cvta 21 4,
    .madw 23 1 4 21,
    .stF 19 0 63,
    .stF 19 8 64,
    .st32 23 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 9, 16, 17],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 0, 4, 0, 0, 0, 5, 0, 6, 0, 7, 0, 0],
  [0, 0, 0, 0],
  [0, 0, 5, 6, 7, 8, 0, 10, 11, 12, 13, 14, 15, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(61, (.val 1)), (13, (.val 2)), (14, (.val 3)), (62, (.val 0))], [(58, (.flg true 0)), (28, (.flg false 240)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(63, (.val 0)), (64, (.val 1))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s1 u0 x4 x5 x6 x7 x8 x9 x10 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex5 : x5 = (s1 * x4))
    (ex6 : x6 = (u0 + x5))
    (ex7 : x7 = (-x6))
    (ex8 : x8 = (x4 * x7))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (max x8 x9))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (s1 * y0))
    (ey3 : y3 = (u0 + y2))
    (ey4 : y4 = (x10 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey7 : y7 = (max y3 y6))
    : y5 = y7 := by
  rcases lt_or_ge y3 y6 with c0 | c0
  · rcases lt_or_ge x8 x9 with c1 | c1
    · have h4 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
      have h5 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h4
      have h6 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h5
      have h7 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h6
      have h8 : (0:ℝ) < 1/4*s1 + 1/2*u0 := by linear_combination c1 - h7 + ex9
      have h9 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
      have h10 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h9
      have h11 : (0:ℝ) < -1/2*s1 - u0 := by linear_combination c0 - h10 + ey6
      exact (lt_irrefl (0:ℝ) (by linear_combination 2/3*h8 + 1/3*h11)).elim
    · have h4 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
      have h5 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h4
      have h6 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h5
      have h7 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h6
      have h9 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
      have h10 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h9
      have h12 : x10 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ex10 c1) + h7
      have h13 : y4 = -1/2*s1 - u0 := by linear_combination ey4 + (y1)*h12 + (-1/4*s1 - 1/2*u0)*ey1
      have h14 : y5 = 0 := by linear_combination ey5 + h10 + h13
      have h15 : y7 = 0 := by linear_combination (max_no ey7 c0.le) + ey6
      have h16 : y5 = y7 := by linear_combination h14 - h15
      exact h16
  · rcases lt_or_ge x8 x9 with c1 | c1
    · have h9 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
      have h10 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h9
      have h12 : x10 = 0 := by linear_combination (max_no ex10 c1.le) + ex9
      have h13 : y4 = 0 := by linear_combination ey4 + (y1)*h12 + (0)*ey1
      have h14 : y5 = 1/2*s1 + u0 := by linear_combination ey5 + h10 + h13
      have h15 : y7 = 1/2*s1 + u0 := by linear_combination (max_yes ey7 c0) + h10
      have h16 : y5 = y7 := by linear_combination h14 - h15
      exact h16
    · have h4 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
      have h5 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h4
      have h6 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h5
      have h7 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h6
      have h8 : (0:ℝ) ≤ -1/4*s1 - 1/2*u0 := by linear_combination c1 - ex9 + h7
      have h9 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
      have h10 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h9
      have h12 : (0:ℝ) ≤ -1/2*s1 - u0 := by linear_combination 2*h8
      have h13 : y3 ≤ y6 := by linear_combination h12 + h10 - ey6
      have h14 : x10 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ex10 c1) + h7
      have h15 : y4 = -1/2*s1 - u0 := by linear_combination ey4 + (y1)*h14 + (-1/4*s1 - 1/2*u0)*ey1
      have h16 : y5 = 0 := by linear_combination ey5 + h10 + h15
      have h17 : y7 = 0 := by linear_combination (max_no ey7 h13) + ey6
      have h18 : y5 = y7 := by linear_combination h16 - h17
      exact h18

/-- coordinate 0 residual identity -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((u 0) + ((s 1) * (1/2:ℝ))) + ((n 0) * (2:ℝ))) = (max ((u 0) + ((s 1) * (1/2:ℝ))) (0:ℝ))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core0 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (1/2:ℝ) (2:ℝ) _ _ _ _ (0:ℝ) _ (Graph.row wf s u 0 4 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 2 5) rfl rfl) (Graph.row wf s u 3 7 (.una .neg 6) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 5 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 8 9) rfl rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl (by norm_num) rfl

theorem core1 (s1 u0 u1 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex5 : x5 = (s1 * x4))
    (ex6 : x6 = (u0 + x5))
    (ex7 : x7 = (-x6))
    (ex8 : x8 = (x4 * x7))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (max x8 x9))
    (ex11 : x11 = (x4 * x10))
    (ex12 : x12 = (u1 + x11))
    (ex13 : x13 = (-x12))
    (ex14 : x14 = (x4 * x13))
    (ex15 : x15 = (max x14 x9))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (s1 * y0))
    (ey3 : y3 = (u0 + y2))
    (ey4 : y4 = (-y3))
    (ey5 : y5 = (y0 * y4))
    (ey6 : y6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey7 : y7 = (max y5 y6))
    (ey8 : y8 = (y0 * y7))
    (ey9 : y9 = (u1 + y8))
    (ey10 : y10 = (x15 * y1))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (max y9 y6))
    : y11 = y12 := by
  rcases lt_or_ge y5 y6 with c0 | c0
  · rcases lt_or_ge y9 y6 with c1 | c1
    · rcases lt_or_ge x8 x9 with c2 | c2
      · rcases lt_or_ge x14 x9 with c3 | c3
        · have h11 : x10 = 0 := by linear_combination (max_no ex10 c2.le) + ex9
          have h12 : x11 = 0 := by linear_combination ex11 + (x10)*ex4 + (1/2)*h11
          have h13 : x12 = u1 := by linear_combination ex12 + h12
          have h14 : x13 = -u1 := by linear_combination ex13 - h13
          have h15 : x14 = -1/2*u1 := by linear_combination ex14 + (x13)*ex4 + (1/2)*h14
          have h16 : (0:ℝ) < 1/2*u1 := by linear_combination c3 - h15 + ex9
          have h21 : y7 = 0 := by linear_combination (max_no ey7 c0.le) + ey6
          have h22 : y8 = 0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h21
          have h23 : y9 = u1 := by linear_combination ey9 + h22
          have h24 : (0:ℝ) < -u1 := by linear_combination c1 - h23 + ey6
          exact (lt_irrefl (0:ℝ) (by linear_combination 2/3*h16 + 1/3*h24)).elim
        · have h11 : x10 = 0 := by linear_combination (max_no ex10 c2.le) + ex9
          have h12 : x11 = 0 := by linear_combination ex11 + (x10)*ex4 + (1/2)*h11
          have h13 : x12 = u1 := by linear_combination ex12 + h12
          have h14 : x13 = -u1 := by linear_combination ex13 - h13
          have h15 : x14 = -1/2*u1 := by linear_combination ex14 + (x13)*ex4 + (1/2)*h14
          have h21 : y7 = 0 := by linear_combination (max_no ey7 c0.le) + ey6
          have h22 : y8 = 0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h21
          have h23 : y9 = u1 := by linear_combination ey9 + h22
          have h25 : x15 = -1/2*u1 := by linear_combination (max_yes ex15 c3) + h15
          have h26 : y10 = -u1 := by linear_combination ey10 + (y1)*h25 + (-1/2*u1)*ey1
          have h27 : y11 = 0 := by linear_combination ey11 + h23 + h26
          have h28 : y12 = 0 := by linear_combination (max_no ey12 c1.le) + ey6
          have h29 : y11 = y12 := by linear_combination h27 - h28
          exact h29
      · have h6 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
        have h7 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h6
        have h8 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h7
        have h9 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h8
        have h10 : (0:ℝ) ≤ -1/4*s1 - 1/2*u0 := by linear_combination c2 - ex9 + h9
        have h16 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
        have h17 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h16
        have h18 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h17
        have h19 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h18
        have h20 : (0:ℝ) < 1/4*s1 + 1/2*u0 := by linear_combination c0 - h19 + ey6
        exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h20)).elim
    · rcases lt_or_ge x8 x9 with c2 | c2
      · rcases lt_or_ge x14 x9 with c3 | c3
        · have h21 : y7 = 0 := by linear_combination (max_no ey7 c0.le) + ey6
          have h22 : y8 = 0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h21
          have h23 : y9 = u1 := by linear_combination ey9 + h22
          have h25 : x15 = 0 := by linear_combination (max_no ex15 c3.le) + ex9
          have h26 : y10 = 0 := by linear_combination ey10 + (y1)*h25 + (0)*ey1
          have h27 : y11 = u1 := by linear_combination ey11 + h23 + h26
          have h28 : y12 = u1 := by linear_combination (max_yes ey12 c1) + h23
          have h29 : y11 = y12 := by linear_combination h27 - h28
          exact h29
        · have h11 : x10 = 0 := by linear_combination (max_no ex10 c2.le) + ex9
          have h12 : x11 = 0 := by linear_combination ex11 + (x10)*ex4 + (1/2)*h11
          have h13 : x12 = u1 := by linear_combination ex12 + h12
          have h14 : x13 = -u1 := by linear_combination ex13 - h13
          have h15 : x14 = -1/2*u1 := by linear_combination ex14 + (x13)*ex4 + (1/2)*h14
          have h16 : (0:ℝ) ≤ -1/2*u1 := by linear_combination c3 - ex9 + h15
          have h17 : (0:ℝ) ≤ -u1 := by linear_combination 2*h16
          have h22 : y7 = 0 := by linear_combination (max_no ey7 c0.le) + ey6
          have h23 : y8 = 0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h22
          have h24 : y9 = u1 := by linear_combination ey9 + h23
          have h26 : y9 ≤ y6 := by linear_combination h17 + h24 - ey6
          have h27 : x15 = -1/2*u1 := by linear_combination (max_yes ex15 c3) + h15
          have h28 : y10 = -u1 := by linear_combination ey10 + (y1)*h27 + (-1/2*u1)*ey1
          have h29 : y11 = 0 := by linear_combination ey11 + h24 + h28
          have h30 : y12 = 0 := by linear_combination (max_no ey12 h26) + ey6
          have h31 : y11 = y12 := by linear_combination h29 - h30
          exact h31
      · have h6 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
        have h7 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h6
        have h8 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h7
        have h9 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h8
        have h10 : (0:ℝ) ≤ -1/4*s1 - 1/2*u0 := by linear_combination c2 - ex9 + h9
        have h16 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
        have h17 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h16
        have h18 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h17
        have h19 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h18
        have h20 : (0:ℝ) < 1/4*s1 + 1/2*u0 := by linear_combination c0 - h19 + ey6
        exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h20)).elim
  · rcases lt_or_ge y9 y6 with c1 | c1
    · rcases lt_or_ge x8 x9 with c2 | c2
      · have h6 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
        have h7 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h6
        have h8 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h7
        have h9 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h8
        have h10 : (0:ℝ) < 1/4*s1 + 1/2*u0 := by linear_combination c2 - h9 + ex9
        have h16 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
        have h17 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h16
        have h18 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h17
        have h19 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h18
        have h20 : (0:ℝ) ≤ -1/4*s1 - 1/2*u0 := by linear_combination c0 - ey6 + h19
        exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h20)).elim
      · rcases lt_or_ge x14 x9 with c3 | c3
        · have h6 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
          have h7 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h6
          have h8 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h7
          have h9 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h8
          have h11 : x10 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ex10 c2) + h9
          have h12 : x11 = -1/8*s1 - 1/4*u0 := by linear_combination ex11 + (x10)*ex4 + (1/2)*h11
          have h13 : x12 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ex12 + h12
          have h14 : x13 = 1/8*s1 + 1/4*u0 - u1 := by linear_combination ex13 - h13
          have h15 : x14 = 1/16*s1 + 1/8*u0 - 1/2*u1 := by linear_combination ex14 + (x13)*ex4 + (1/2)*h14
          have h16 : (0:ℝ) < -1/16*s1 - 1/8*u0 + 1/2*u1 := by linear_combination c3 - h15 + ex9
          have h17 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
          have h18 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h17
          have h19 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h18
          have h20 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h19
          have h21 : y7 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ey7 c0) + h20
          have h22 : y8 = -1/8*s1 - 1/4*u0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h21
          have h23 : y9 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ey9 + h22
          have h24 : (0:ℝ) < 1/8*s1 + 1/4*u0 - u1 := by linear_combination c1 - h23 + ey6
          exact (lt_irrefl (0:ℝ) (by linear_combination 2/3*h16 + 1/3*h24)).elim
        · have h6 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
          have h7 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h6
          have h8 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h7
          have h9 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h8
          have h11 : x10 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ex10 c2) + h9
          have h12 : x11 = -1/8*s1 - 1/4*u0 := by linear_combination ex11 + (x10)*ex4 + (1/2)*h11
          have h13 : x12 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ex12 + h12
          have h14 : x13 = 1/8*s1 + 1/4*u0 - u1 := by linear_combination ex13 - h13
          have h15 : x14 = 1/16*s1 + 1/8*u0 - 1/2*u1 := by linear_combination ex14 + (x13)*ex4 + (1/2)*h14
          have h17 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
          have h18 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h17
          have h19 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h18
          have h20 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h19
          have h21 : y7 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ey7 c0) + h20
          have h22 : y8 = -1/8*s1 - 1/4*u0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h21
          have h23 : y9 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ey9 + h22
          have h25 : x15 = 1/16*s1 + 1/8*u0 - 1/2*u1 := by linear_combination (max_yes ex15 c3) + h15
          have h26 : y10 = 1/8*s1 + 1/4*u0 - u1 := by linear_combination ey10 + (y1)*h25 + (1/16*s1 + 1/8*u0 - 1/2*u1)*ey1
          have h27 : y11 = 0 := by linear_combination ey11 + h23 + h26
          have h28 : y12 = 0 := by linear_combination (max_no ey12 c1.le) + ey6
          have h29 : y11 = y12 := by linear_combination h27 - h28
          exact h29
    · rcases lt_or_ge x8 x9 with c2 | c2
      · have h6 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
        have h7 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h6
        have h8 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h7
        have h9 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h8
        have h10 : (0:ℝ) < 1/4*s1 + 1/2*u0 := by linear_combination c2 - h9 + ex9
        have h16 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
        have h17 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h16
        have h18 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h17
        have h19 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h18
        have h20 : (0:ℝ) ≤ -1/4*s1 - 1/2*u0 := by linear_combination c0 - ey6 + h19
        exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h20)).elim
      · rcases lt_or_ge x14 x9 with c3 | c3
        · have h17 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
          have h18 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h17
          have h19 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h18
          have h20 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h19
          have h21 : y7 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ey7 c0) + h20
          have h22 : y8 = -1/8*s1 - 1/4*u0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h21
          have h23 : y9 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ey9 + h22
          have h25 : x15 = 0 := by linear_combination (max_no ex15 c3.le) + ex9
          have h26 : y10 = 0 := by linear_combination ey10 + (y1)*h25 + (0)*ey1
          have h27 : y11 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ey11 + h23 + h26
          have h28 : y12 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination (max_yes ey12 c1) + h23
          have h29 : y11 = y12 := by linear_combination h27 - h28
          exact h29
        · have h6 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
          have h7 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h6
          have h8 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h7
          have h9 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h8
          have h11 : x10 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ex10 c2) + h9
          have h12 : x11 = -1/8*s1 - 1/4*u0 := by linear_combination ex11 + (x10)*ex4 + (1/2)*h11
          have h13 : x12 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ex12 + h12
          have h14 : x13 = 1/8*s1 + 1/4*u0 - u1 := by linear_combination ex13 - h13
          have h15 : x14 = 1/16*s1 + 1/8*u0 - 1/2*u1 := by linear_combination ex14 + (x13)*ex4 + (1/2)*h14
          have h16 : (0:ℝ) ≤ 1/16*s1 + 1/8*u0 - 1/2*u1 := by linear_combination c3 - ex9 + h15
          have h17 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
          have h18 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h17
          have h19 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h18
          have h20 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h19
          have h21 : y7 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ey7 c0) + h20
          have h22 : y8 = -1/8*s1 - 1/4*u0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h21
          have h23 : y9 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ey9 + h22
          have h25 : (0:ℝ) ≤ 1/8*s1 + 1/4*u0 - u1 := by linear_combination 2*h16
          have h26 : y9 ≤ y6 := by linear_combination h25 + h23 - ey6
          have h27 : x15 = 1/16*s1 + 1/8*u0 - 1/2*u1 := by linear_combination (max_yes ex15 c3) + h15
          have h28 : y10 = 1/8*s1 + 1/4*u0 - u1 := by linear_combination ey10 + (y1)*h27 + (1/16*s1 + 1/8*u0 - 1/2*u1)*ey1
          have h29 : y11 = 0 := by linear_combination ey11 + h23 + h28
          have h30 : y12 = 0 := by linear_combination (max_no ey12 h26) + ey6
          have h31 : y11 = y12 := by linear_combination h29 - h30
          exact h31

/-- coordinate 1 residual identity -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((u 1) + ((1/2:ℝ) * (max ((1/2:ℝ) * (-((u 0) + ((s 1) * (1/2:ℝ))))) (0:ℝ)))) + ((n 1) * (2:ℝ))) = (max ((u 1) + ((1/2:ℝ) * (max ((1/2:ℝ) * (-((u 0) + ((s 1) * (1/2:ℝ))))) (0:ℝ)))) (0:ℝ))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (1/2:ℝ) (2:ℝ) _ _ _ _ (0:ℝ) _ _ _ _ _ _ (Graph.row wf s u 0 4 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 2 5) rfl rfl) (Graph.row wf s u 3 7 (.una .neg 6) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 5 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 8 9) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 4 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 3 11) rfl rfl) (Graph.row wf s u 9 13 (.una .neg 12) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 4 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .max 14 9) rfl rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl

theorem core2 (s1 u0 x4 x5 x6 x7 x8 x9 x10 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex5 : x5 = (s1 * x4))
    (ex6 : x6 = (u0 + x5))
    (ex7 : x7 = (-x6))
    (ex8 : x8 = (x4 * x7))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (max x8 x9))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (s1 * y0))
    (ey3 : y3 = (u0 + y2))
    (ey4 : y4 = (x10 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (x10 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y6 = y7 := by
  rcases lt_or_ge x8 x9 with c0 | c0
  · have h9 : x10 = 0 := by linear_combination (max_no ex10 c0.le) + ex9
    have h10 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
    have h11 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h10
    have h12 : y4 = 0 := by linear_combination ey4 + (y1)*h9 + (0)*ey1
    have h13 : y5 = 1/2*s1 + u0 := by linear_combination ey5 + h11 + h12
    have h14 : y6 = 0 := by linear_combination ey6 + (y5)*h9 + (0)*h13
    have h15 : y6 = y7 := by linear_combination h14 - ey7
    exact h15
  · have h4 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
    have h5 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h4
    have h6 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h5
    have h7 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h6
    have h9 : x10 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ex10 c0) + h7
    have h10 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
    have h11 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h10
    have h12 : y4 = -1/2*s1 - u0 := by linear_combination ey4 + (y1)*h9 + (-1/4*s1 - 1/2*u0)*ey1
    have h13 : y5 = 0 := by linear_combination ey5 + h11 + h12
    have h14 : y6 = 0 := by linear_combination ey6 + (y5)*h9 + (-1/4*s1 - 1/2*u0)*h13
    have h15 : y6 = y7 := by linear_combination h14 - ey7
    exact h15

/-- coordinate 0 complementarity -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 0) * (((u 0) + ((s 1) * (1/2:ℝ))) + ((n 0) * (2:ℝ)))) = (0:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (1/2:ℝ) (2:ℝ) _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 4 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 2 5) rfl rfl) (Graph.row wf s u 3 7 (.una .neg 6) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 5 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 8 9) rfl rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl (by norm_num)

theorem core3 (s1 u0 u1 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex5 : x5 = (s1 * x4))
    (ex6 : x6 = (u0 + x5))
    (ex7 : x7 = (-x6))
    (ex8 : x8 = (x4 * x7))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (max x8 x9))
    (ex11 : x11 = (x4 * x10))
    (ex12 : x12 = (u1 + x11))
    (ex13 : x13 = (-x12))
    (ex14 : x14 = (x4 * x13))
    (ex15 : x15 = (max x14 x9))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (s1 * y0))
    (ey3 : y3 = (u0 + y2))
    (ey4 : y4 = (-y3))
    (ey5 : y5 = (y0 * y4))
    (ey6 : y6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey7 : y7 = (max y5 y6))
    (ey8 : y8 = (y0 * y7))
    (ey9 : y9 = (u1 + y8))
    (ey10 : y10 = (x15 * y1))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x15 * y11))
    : y12 = y6 := by
  rcases lt_or_ge y5 y6 with c0 | c0
  · rcases lt_or_ge x8 x9 with c1 | c1
    · rcases lt_or_ge x14 x9 with c2 | c2
      · have h21 : x15 = 0 := by linear_combination (max_no ex15 c2.le) + ex9
        have h22 : y7 = 0 := by linear_combination (max_no ey7 c0.le) + ey6
        have h23 : y8 = 0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h22
        have h24 : y9 = u1 := by linear_combination ey9 + h23
        have h25 : y10 = 0 := by linear_combination ey10 + (y1)*h21 + (0)*ey1
        have h26 : y11 = u1 := by linear_combination ey11 + h24 + h25
        have h27 : y12 = 0 := by linear_combination ey12 + (y11)*h21 + (0)*h26
        have h28 : y12 = y6 := by linear_combination h27 - ey6
        exact h28
      · have h11 : x10 = 0 := by linear_combination (max_no ex10 c1.le) + ex9
        have h12 : x11 = 0 := by linear_combination ex11 + (x10)*ex4 + (1/2)*h11
        have h13 : x12 = u1 := by linear_combination ex12 + h12
        have h14 : x13 = -u1 := by linear_combination ex13 - h13
        have h15 : x14 = -1/2*u1 := by linear_combination ex14 + (x13)*ex4 + (1/2)*h14
        have h21 : x15 = -1/2*u1 := by linear_combination (max_yes ex15 c2) + h15
        have h22 : y7 = 0 := by linear_combination (max_no ey7 c0.le) + ey6
        have h23 : y8 = 0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h22
        have h24 : y9 = u1 := by linear_combination ey9 + h23
        have h25 : y10 = -u1 := by linear_combination ey10 + (y1)*h21 + (-1/2*u1)*ey1
        have h26 : y11 = 0 := by linear_combination ey11 + h24 + h25
        have h27 : y12 = 0 := by linear_combination ey12 + (y11)*h21 + (-1/2*u1)*h26
        have h28 : y12 = y6 := by linear_combination h27 - ey6
        exact h28
    · have h6 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
      have h7 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h6
      have h8 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h7
      have h9 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h8
      have h10 : (0:ℝ) ≤ -1/4*s1 - 1/2*u0 := by linear_combination c1 - ex9 + h9
      have h16 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
      have h17 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h16
      have h18 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h17
      have h19 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h18
      have h20 : (0:ℝ) < 1/4*s1 + 1/2*u0 := by linear_combination c0 - h19 + ey6
      exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h20)).elim
  · rcases lt_or_ge x8 x9 with c1 | c1
    · have h6 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
      have h7 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h6
      have h8 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h7
      have h9 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h8
      have h10 : (0:ℝ) < 1/4*s1 + 1/2*u0 := by linear_combination c1 - h9 + ex9
      have h16 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
      have h17 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h16
      have h18 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h17
      have h19 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h18
      have h20 : (0:ℝ) ≤ -1/4*s1 - 1/2*u0 := by linear_combination c0 - ey6 + h19
      exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h20)).elim
    · rcases lt_or_ge x14 x9 with c2 | c2
      · have h17 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
        have h18 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h17
        have h19 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h18
        have h20 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h19
        have h21 : x15 = 0 := by linear_combination (max_no ex15 c2.le) + ex9
        have h22 : y7 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ey7 c0) + h20
        have h23 : y8 = -1/8*s1 - 1/4*u0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h22
        have h24 : y9 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ey9 + h23
        have h25 : y10 = 0 := by linear_combination ey10 + (y1)*h21 + (0)*ey1
        have h26 : y11 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ey11 + h24 + h25
        have h27 : y12 = 0 := by linear_combination ey12 + (y11)*h21 + (0)*h26
        have h28 : y12 = y6 := by linear_combination h27 - ey6
        exact h28
      · have h6 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
        have h7 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h6
        have h8 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h7
        have h9 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h8
        have h11 : x10 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ex10 c1) + h9
        have h12 : x11 = -1/8*s1 - 1/4*u0 := by linear_combination ex11 + (x10)*ex4 + (1/2)*h11
        have h13 : x12 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ex12 + h12
        have h14 : x13 = 1/8*s1 + 1/4*u0 - u1 := by linear_combination ex13 - h13
        have h15 : x14 = 1/16*s1 + 1/8*u0 - 1/2*u1 := by linear_combination ex14 + (x13)*ex4 + (1/2)*h14
        have h17 : y2 = 1/2*s1 := by linear_combination ey2 + (s1)*ey0
        have h18 : y3 = 1/2*s1 + u0 := by linear_combination ey3 + h17
        have h19 : y4 = -1/2*s1 - u0 := by linear_combination ey4 - h18
        have h20 : y5 = -1/4*s1 - 1/2*u0 := by linear_combination ey5 + (y4)*ey0 + (1/2)*h19
        have h21 : x15 = 1/16*s1 + 1/8*u0 - 1/2*u1 := by linear_combination (max_yes ex15 c2) + h15
        have h22 : y7 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ey7 c0) + h20
        have h23 : y8 = -1/8*s1 - 1/4*u0 := by linear_combination ey8 + (y7)*ey0 + (1/2)*h22
        have h24 : y9 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ey9 + h23
        have h25 : y10 = 1/8*s1 + 1/4*u0 - u1 := by linear_combination ey10 + (y1)*h21 + (1/16*s1 + 1/8*u0 - 1/2*u1)*ey1
        have h26 : y11 = 0 := by linear_combination ey11 + h24 + h25
        have h27 : y12 = 0 := by linear_combination ey12 + (y11)*h21 + (1/16*s1 + 1/8*u0 - 1/2*u1)*h26
        have h28 : y12 = y6 := by linear_combination h27 - ey6
        exact h28

/-- coordinate 1 complementarity -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 1) * (((u 1) + ((1/2:ℝ) * (max ((1/2:ℝ) * (-((u 0) + ((s 1) * (1/2:ℝ))))) (0:ℝ)))) + ((n 1) * (2:ℝ)))) = (0:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (1/2:ℝ) (2:ℝ) _ _ _ _ (0:ℝ) _ _ _ _ _ _ (Graph.row wf s u 0 4 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 2 5) rfl rfl) (Graph.row wf s u 3 7 (.una .neg 6) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 5 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 8 9) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 4 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 3 11) rfl rfl) (Graph.row wf s u 9 13 (.una .neg 12) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 4 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .max 14 9) rfl rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl

theorem core4 (x8 x9 x10 y0 : ℝ)
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (max x8 x9))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x10 := by
  have h9 : (0:ℝ) ≤ x10 := by linear_combination ((le_max_right _ _).trans_eq ex10.symm) - ex9
  have h10 : y0 ≤ x10 := by linear_combination h9 + ey0
  exact h10

/-- coordinate 0 nonnegative -/
def Fact4 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (0:ℝ) (Graph.row wf s u 5 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 8 9) rfl rfl) (by norm_num)

theorem core5 (x9 x14 x15 y0 : ℝ)
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (max x14 x9))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x15 := by
  have h17 : (0:ℝ) ≤ x15 := by linear_combination ((le_max_right _ _).trans_eq ex15.symm) - ex9
  have h18 : y0 ≤ x15 := by linear_combination h17 + ey0
  exact h18

/-- coordinate 1 nonnegative -/
def Fact5 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 1)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 9) (g.valR s u 14) (g.valR s u 15) (0:ℝ) (Graph.row wf s u 5 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 11 15 (.bin .max 14 9) rfl rfl) (by norm_num)

theorem core6 (s1 u0 x4 x5 x6 x7 x8 x9 x10 x17 y0 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex5 : x5 = (s1 * x4))
    (ex6 : x6 = (u0 + x5))
    (ex7 : x7 = (-x6))
    (ex8 : x8 = (x4 * x7))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (max x8 x9))
    (ex17 : x17 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x9 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x17 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    : x10 ≤ y0 := by
  rcases lt_or_ge x8 x9 with c0 | c0
  · have h9 : x10 = 0 := by linear_combination (max_no ex10 c0.le) + ex9
    have h10 : (0:ℝ) ≤ 4 := by norm_num
    have h11 : x10 ≤ y0 := by linear_combination h10 + h9 - ey0
    exact h11
  · have h0 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex9
    have h2 : (0:ℝ) ≤ 8 + u0 := by linear_combination g4 - ex17
    have h4 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
    have h5 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h4
    have h6 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h5
    have h7 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h6
    have h9 : x10 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ex10 c0) + h7
    have h10 : (0:ℝ) ≤ 4 + 1/4*s1 + 1/2*u0 := by linear_combination 1/4*h0 + 1/2*h2
    have h11 : x10 ≤ y0 := by linear_combination h10 + h9 - ey0
    exact h11

/-- coordinate 0 sweep bound -/
def Fact6 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (4:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 17) (4:ℝ) (Graph.row wf s u 0 4 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 2 5) rfl rfl) (Graph.row wf s u 3 7 (.una .neg 6) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 5 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 8 9) rfl rfl) (Graph.row wf s u 13 17 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 9⟩ rfl) (h.get 4 ⟨.ge, 2, 17⟩ rfl) (by norm_num)

theorem core7 (s1 u0 u1 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x17 y0 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex5 : x5 = (s1 * x4))
    (ex6 : x6 = (u0 + x5))
    (ex7 : x7 = (-x6))
    (ex8 : x8 = (x4 * x7))
    (ex9 : x9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (max x8 x9))
    (ex11 : x11 = (x4 * x10))
    (ex12 : x12 = (u1 + x11))
    (ex13 : x13 = (-x12))
    (ex14 : x14 = (x4 * x13))
    (ex15 : x15 = (max x14 x9))
    (ex17 : x17 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x17 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    : x15 ≤ y0 := by
  rcases lt_or_ge x8 x9 with c0 | c0
  · rcases lt_or_ge x14 x9 with c1 | c1
    · have h17 : x15 = 0 := by linear_combination (max_no ex15 c1.le) + ex9
      have h18 : (0:ℝ) ≤ 4 := by norm_num
      have h19 : x15 ≤ y0 := by linear_combination h18 + h17 - ey0
      exact h19
    · have h4 : (0:ℝ) ≤ 8 + u1 := by linear_combination g6 - ex17
      have h11 : x10 = 0 := by linear_combination (max_no ex10 c0.le) + ex9
      have h12 : x11 = 0 := by linear_combination ex11 + (x10)*ex4 + (1/2)*h11
      have h13 : x12 = u1 := by linear_combination ex12 + h12
      have h14 : x13 = -u1 := by linear_combination ex13 - h13
      have h15 : x14 = -1/2*u1 := by linear_combination ex14 + (x13)*ex4 + (1/2)*h14
      have h17 : x15 = -1/2*u1 := by linear_combination (max_yes ex15 c1) + h15
      have h18 : (0:ℝ) ≤ 4 + 1/2*u1 := by linear_combination 1/2*h4
      have h19 : x15 ≤ y0 := by linear_combination h18 + h17 - ey0
      exact h19
  · rcases lt_or_ge x14 x9 with c1 | c1
    · have h17 : x15 = 0 := by linear_combination (max_no ex15 c1.le) + ex9
      have h18 : (0:ℝ) ≤ 4 := by norm_num
      have h19 : x15 ≤ y0 := by linear_combination h18 + h17 - ey0
      exact h19
    · have h4 : (0:ℝ) ≤ 8 + u1 := by linear_combination g6 - ex17
      have h6 : x5 = 1/2*s1 := by linear_combination ex5 + (s1)*ex4
      have h7 : x6 = 1/2*s1 + u0 := by linear_combination ex6 + h6
      have h8 : x7 = -1/2*s1 - u0 := by linear_combination ex7 - h7
      have h9 : x8 = -1/4*s1 - 1/2*u0 := by linear_combination ex8 + (x7)*ex4 + (1/2)*h8
      have h10 : (0:ℝ) ≤ -1/4*s1 - 1/2*u0 := by linear_combination c0 - ex9 + h9
      have h11 : x10 = -1/4*s1 - 1/2*u0 := by linear_combination (max_yes ex10 c0) + h9
      have h12 : x11 = -1/8*s1 - 1/4*u0 := by linear_combination ex11 + (x10)*ex4 + (1/2)*h11
      have h13 : x12 = -1/8*s1 - 1/4*u0 + u1 := by linear_combination ex12 + h12
      have h14 : x13 = 1/8*s1 + 1/4*u0 - u1 := by linear_combination ex13 - h13
      have h15 : x14 = 1/16*s1 + 1/8*u0 - 1/2*u1 := by linear_combination ex14 + (x13)*ex4 + (1/2)*h14
      have h17 : x15 = 1/16*s1 + 1/8*u0 - 1/2*u1 := by linear_combination (max_yes ex15 c1) + h15
      have h18 : (0:ℝ) ≤ 4 - 1/16*s1 - 1/8*u0 + 1/2*u1 := by linear_combination 1/2*h4 + 1/4*h10
      have h19 : x15 ≤ y0 := by linear_combination h18 + h17 - ey0
      exact h19

/-- coordinate 1 sweep bound -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (4:ℝ)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 17) (4:ℝ) (Graph.row wf s u 0 4 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 2 5) rfl rfl) (Graph.row wf s u 3 7 (.una .neg 6) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 4 7) rfl rfl) (Graph.row wf s u 5 9 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 8 9) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 4 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 3 11) rfl rfl) (Graph.row wf s u 9 13 (.una .neg 12) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 4 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .max 14 9) rfl rfl) (Graph.row wf s u 13 17 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 6 ⟨.ge, 3, 17⟩ rfl) (by norm_num)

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

def gPlan : Near.Plan := (.leaf [.fwd 4 14])
def gStep : StepCert := ⟨100, gPlan, [(0, 655361, 69), (1, 753665, 69)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(655361, 69), (753665, 69)], [], 1, [(655361, 69), (753665, 69)], []⟩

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
    .state 1,
    .inp 0,
    .inp 1,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 0 3,
    .bin .add 1 4,
    .una .neg 5,
    .bin .mul 3 6,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 7 8,
    .bin .mul 3 9,
    .bin .add 2 10,
    .una .neg 11,
    .bin .mul 3 12,
    .bin .max 13 8,
    .state 0,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc020000000000000 (-8) 1],
  [9, 14], [⟨.ge, 15, 8⟩, ⟨.le, 15, 16⟩, ⟨.ge, 0, 8⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 16⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 16, 17]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
