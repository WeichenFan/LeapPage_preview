import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 3, [
    .bin .sub 1 0,
    .bin .mul 2 4,
    .bin .add 0 5,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 3 7 6 0,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [8], [⟨.ge, 0, 7⟩, ⟨.le, 0, 9⟩, ⟨.ge, 1, 7⟩, ⟨.le, 1, 9⟩, ⟨.ge, 2, 7⟩, ⟨.le, 2, 10⟩, ⟨.ge, 3, 7⟩, ⟨.le, 3, 10⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 45, 27, [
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
    .ldF 44 7 0,
    .cvta 10 2,
    .madw 12 1 24 10,
    .ldF 9 12 0,
    .ldF 10 12 8,
    .ldF 11 12 16,
    .immF 21 0,
    .bit .ge 15 9 21,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 15 4652218415073722368,
    .bit .le 19 9 15,
    .and32 20 16 19,
    .bit .ge 23 10 21,
    .and32 24 20 23,
    .immF 23 4607182418800017408,
    .bit .le 27 10 23,
    .and32 28 24 27,
    .bit .ge 31 11 21,
    .and32 32 28 31,
    .bit .le 35 11 23,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0,
    .movF 43 44], .next⟩,
  ⟨some 3, true, [
    .and32 42 58 36,
    .bin .sub 24 9 43,
    .bin .mul 27 10 24,
    .bin .add 30 43 27,
    .immF 39 0,
    .sel .gt 44 11 39 30 43,
    .bit .ge 45 43 39,
    .and32 46 42 45,
    .immF 41 4652218415073722368,
    .bit .le 49 43 41,
    .and32 58 46 49,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 43 44], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 17 3,
    .madw 19 1 8 17,
    .cvta 21 4,
    .madw 23 1 4 21,
    .stF 19 0 44,
    .st32 23 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 7, 9, 10],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 2, 0, 0, 0, 3, 0, 4, 0, 0, 5, 0, 6, 0, 7, 0, 0],
  [0, 0, 0],
  [0, 4, 5, 6, 0, 8, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(9, (.val 1)), (43, (.val 0)), (10, (.val 2)), (11, (.val 3))], [(58, (.flg true 0)), (36, (.flg false 252)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(44, (.val 0))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x10 y0 y1 y2 y3 : ℝ)
    (ex4 : x4 = (u0 - s0))
    (ex5 : x5 = (u1 * x4))
    (ex6 : x6 = (s0 + x5))
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8a : x7 < u2 → x8 = x6)
    (ex8b : u2 ≤ x7 → x8 = s0)
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x7 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x10 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - u0))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (s0 - y2))
    : y3 ≤ x8 := by
  rcases lt_or_ge y0 y1 with c0 | c0
  · rcases lt_or_ge x7 u2 with c1 | c1
    · have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex7
      have h9 : (0:ℝ) < -s0 + u0 := by linear_combination c0 - ey0 + ey1
      have h10 : y2 = 0 := by linear_combination (max_no ey2 c0.le) + ey1
      have h11 : y3 = s0 := by linear_combination ey3 - h10
      have h12 : x5 = -s0*u1 + u0*u1 := by linear_combination ex5 + (u1)*ex4
      have h13 : x6 = s0 - s0*u1 + u0*u1 := by linear_combination ex6 + h12
      have h14 : x8 = s0 - s0*u1 + u0*u1 := by linear_combination (ex8a c1) + h13
      have h15 : (0:ℝ) ≤ -s0*u1 + u0*u1 := by linear_combination (mul_nonneg h4 h9.le)
      have h16 : y3 ≤ x8 := by linear_combination h15 + h11 - h14
      exact h16
    · have h10 : y2 = 0 := by linear_combination (max_no ey2 c0.le) + ey1
      have h11 : y3 = s0 := by linear_combination ey3 - h10
      have h12 : (0:ℝ) ≤ 0 := by norm_num
      have h13 : y3 ≤ x8 := by linear_combination h12 + h11 - (ex8b c1)
      exact h13
  · rcases lt_or_ge x7 u2 with c1 | c1
    · have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex10
      have h9 : (0:ℝ) ≤ s0 - u0 := by linear_combination c0 - ey1 + ey0
      have h10 : y2 = s0 - u0 := by linear_combination (max_yes ey2 c0) + ey0
      have h11 : y3 = u0 := by linear_combination ey3 - h10
      have h12 : x5 = -s0*u1 + u0*u1 := by linear_combination ex5 + (u1)*ex4
      have h13 : x6 = s0 - s0*u1 + u0*u1 := by linear_combination ex6 + h12
      have h14 : x8 = s0 - s0*u1 + u0*u1 := by linear_combination (ex8a c1) + h13
      have h15 : (0:ℝ) ≤ s0 - s0*u1 - u0 + u0*u1 := by linear_combination (mul_nonneg h5 h9)
      have h16 : y3 ≤ x8 := by linear_combination h15 + h11 - h14
      exact h16
    · have h9 : (0:ℝ) ≤ s0 - u0 := by linear_combination c0 - ey1 + ey0
      have h10 : y2 = s0 - u0 := by linear_combination (max_yes ey2 c0) + ey0
      have h11 : y3 = u0 := by linear_combination ey3 - h10
      have h12 : y3 ≤ x8 := by linear_combination h9 + h11 - (ex8b c1)
      exact h12

/-- reading stays above the lower endpoint -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((s 0) - (max ((s 0) - (u 0)) (0:ℝ))) ≤ (n 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) _ (0:ℝ) _ _ (Graph.row wf s u 0 4 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s u 3 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 4 ⟨.ge, 2, 7⟩ rfl) (h.get 5 ⟨.le, 2, 10⟩ rfl) rfl (by norm_num) rfl rfl

theorem core1 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x10 y0 y1 y2 y3 : ℝ)
    (ex4 : x4 = (u0 - s0))
    (ex5 : x5 = (u1 * x4))
    (ex6 : x6 = (s0 + x5))
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8a : x7 < u2 → x8 = x6)
    (ex8b : u2 ≤ x7 → x8 = s0)
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x7 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x10 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - u0))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (u0 + y2))
    : x8 ≤ y3 := by
  rcases lt_or_ge y0 y1 with c0 | c0
  · rcases lt_or_ge x7 u2 with c1 | c1
    · have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex10
      have h9 : (0:ℝ) < -s0 + u0 := by linear_combination c0 - ey0 + ey1
      have h10 : x5 = -s0*u1 + u0*u1 := by linear_combination ex5 + (u1)*ex4
      have h11 : x6 = s0 - s0*u1 + u0*u1 := by linear_combination ex6 + h10
      have h12 : x8 = s0 - s0*u1 + u0*u1 := by linear_combination (ex8a c1) + h11
      have h13 : y2 = 0 := by linear_combination (max_no ey2 c0.le) + ey1
      have h14 : y3 = u0 := by linear_combination ey3 + h13
      have h15 : (0:ℝ) ≤ -s0 + s0*u1 + u0 - u0*u1 := by linear_combination (mul_nonneg h5 h9.le)
      have h16 : x8 ≤ y3 := by linear_combination h15 + h12 - h14
      exact h16
    · have h9 : (0:ℝ) < -s0 + u0 := by linear_combination c0 - ey0 + ey1
      have h10 : y2 = 0 := by linear_combination (max_no ey2 c0.le) + ey1
      have h11 : y3 = u0 := by linear_combination ey3 + h10
      have h12 : x8 ≤ y3 := by linear_combination h9.le + (ex8b c1) - h11
      exact h12
  · rcases lt_or_ge x7 u2 with c1 | c1
    · have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex7
      have h9 : (0:ℝ) ≤ s0 - u0 := by linear_combination c0 - ey1 + ey0
      have h10 : x5 = -s0*u1 + u0*u1 := by linear_combination ex5 + (u1)*ex4
      have h11 : x6 = s0 - s0*u1 + u0*u1 := by linear_combination ex6 + h10
      have h12 : x8 = s0 - s0*u1 + u0*u1 := by linear_combination (ex8a c1) + h11
      have h13 : y2 = s0 - u0 := by linear_combination (max_yes ey2 c0) + ey0
      have h14 : y3 = s0 := by linear_combination ey3 + h13
      have h15 : (0:ℝ) ≤ s0*u1 - u0*u1 := by linear_combination (mul_nonneg h4 h9)
      have h16 : x8 ≤ y3 := by linear_combination h15 + h12 - h14
      exact h16
    · have h10 : y2 = s0 - u0 := by linear_combination (max_yes ey2 c0) + ey0
      have h11 : y3 = s0 := by linear_combination ey3 + h10
      have h12 : (0:ℝ) ≤ 0 := by norm_num
      have h13 : x8 ≤ y3 := by linear_combination h12 + (ex8b c1) - h11
      exact h13

/-- reading stays below the upper endpoint -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 0) ≤ ((u 0) + (max ((s 0) - (u 0)) (0:ℝ)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) _ (0:ℝ) _ _ (Graph.row wf s u 0 4 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s u 3 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 4 ⟨.ge, 2, 7⟩ rfl) (h.get 5 ⟨.le, 2, 10⟩ rfl) rfl (by norm_num) rfl rfl

theorem core2 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x10 y0 y1 y2 y3 : ℝ)
    (ex4 : x4 = (u0 - s0))
    (ex5 : x5 = (u1 * x4))
    (ex6 : x6 = (s0 + x5))
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8a : x7 < u2 → x8 = x6)
    (ex8b : u2 ≤ x7 → x8 = s0)
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x7 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x10 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x8 - u0))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = (s0 - u0))
    (ey3 : y3 = |y2|)
    : y1 ≤ y3 := by
  rcases lt_or_ge y2 0 with c0 | c0
  · rcases lt_or_ge x7 u2 with c1 | c1
    · rcases lt_or_ge y0 0 with c2 | c2
      · have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex7
        have h9 : x5 = -s0*u1 + u0*u1 := by linear_combination ex5 + (u1)*ex4
        have h10 : x6 = s0 - s0*u1 + u0*u1 := by linear_combination ex6 + h9
        have h11 : x8 = s0 - s0*u1 + u0*u1 := by linear_combination (ex8a c1) + h10
        have h12 : y0 = s0 - s0*u1 - u0 + u0*u1 := by linear_combination ey0 + h11
        have h14 : (0:ℝ) < -s0 + u0 := by linear_combination c0 - ey2
        have h15 : y1 = -s0 + s0*u1 + u0 - u0*u1 := by linear_combination (abs_no ey1 c2.le) - h12
        have h16 : y3 = -s0 + u0 := by linear_combination (abs_no ey3 c0.le) - ey2
        have h17 : (0:ℝ) ≤ -s0*u1 + u0*u1 := by linear_combination (mul_nonneg h4 h14.le)
        have h18 : y1 ≤ y3 := by linear_combination h17 + h15 - h16
        exact h18
      · have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex10
        have h9 : x5 = -s0*u1 + u0*u1 := by linear_combination ex5 + (u1)*ex4
        have h10 : x6 = s0 - s0*u1 + u0*u1 := by linear_combination ex6 + h9
        have h11 : x8 = s0 - s0*u1 + u0*u1 := by linear_combination (ex8a c1) + h10
        have h12 : y0 = s0 - s0*u1 - u0 + u0*u1 := by linear_combination ey0 + h11
        have h14 : (0:ℝ) < -s0 + u0 := by linear_combination c0 - ey2
        have h15 : y1 = s0 - s0*u1 - u0 + u0*u1 := by linear_combination (abs_yes ey1 c2) + h12
        have h16 : y3 = -s0 + u0 := by linear_combination (abs_no ey3 c0.le) - ey2
        have h17 : (0:ℝ) ≤ 2 - u1 := by linear_combination h5
        have h18 : (0:ℝ) ≤ -2*s0 + s0*u1 + 2*u0 - u0*u1 := by linear_combination (mul_nonneg h14.le h17)
        have h19 : y1 ≤ y3 := by linear_combination h18 + h15 - h16
        exact h19
    · rcases lt_or_ge y0 0 with c2 | c2
      · have h9 : y0 = s0 - u0 := by linear_combination ey0 + (ex8b c1)
        have h11 : y1 = -s0 + u0 := by linear_combination (abs_no ey1 c2.le) - h9
        have h12 : y3 = -s0 + u0 := by linear_combination (abs_no ey3 c0.le) - ey2
        have h13 : (0:ℝ) ≤ 0 := by norm_num
        have h14 : y1 ≤ y3 := by linear_combination h13 + h11 - h12
        exact h14
      · have h9 : y0 = s0 - u0 := by linear_combination ey0 + (ex8b c1)
        have h10 : (0:ℝ) ≤ s0 - u0 := by linear_combination c2 + h9
        have h11 : (0:ℝ) < -s0 + u0 := by linear_combination c0 - ey2
        exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h11)).elim
  · rcases lt_or_ge x7 u2 with c1 | c1
    · rcases lt_or_ge y0 0 with c2 | c2
      · have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex10
        have h9 : x5 = -s0*u1 + u0*u1 := by linear_combination ex5 + (u1)*ex4
        have h10 : x6 = s0 - s0*u1 + u0*u1 := by linear_combination ex6 + h9
        have h11 : x8 = s0 - s0*u1 + u0*u1 := by linear_combination (ex8a c1) + h10
        have h12 : y0 = s0 - s0*u1 - u0 + u0*u1 := by linear_combination ey0 + h11
        have h14 : (0:ℝ) ≤ s0 - u0 := by linear_combination c0 + ey2
        have h15 : y1 = -s0 + s0*u1 + u0 - u0*u1 := by linear_combination (abs_no ey1 c2.le) - h12
        have h16 : y3 = s0 - u0 := by linear_combination (abs_yes ey3 c0) + ey2
        have h17 : (0:ℝ) ≤ 2 - u1 := by linear_combination h5
        have h18 : (0:ℝ) ≤ 2*s0 - s0*u1 - 2*u0 + u0*u1 := by linear_combination (mul_nonneg h14 h17)
        have h19 : y1 ≤ y3 := by linear_combination h18 + h15 - h16
        exact h19
      · have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex7
        have h9 : x5 = -s0*u1 + u0*u1 := by linear_combination ex5 + (u1)*ex4
        have h10 : x6 = s0 - s0*u1 + u0*u1 := by linear_combination ex6 + h9
        have h11 : x8 = s0 - s0*u1 + u0*u1 := by linear_combination (ex8a c1) + h10
        have h12 : y0 = s0 - s0*u1 - u0 + u0*u1 := by linear_combination ey0 + h11
        have h14 : (0:ℝ) ≤ s0 - u0 := by linear_combination c0 + ey2
        have h15 : y1 = s0 - s0*u1 - u0 + u0*u1 := by linear_combination (abs_yes ey1 c2) + h12
        have h16 : y3 = s0 - u0 := by linear_combination (abs_yes ey3 c0) + ey2
        have h17 : (0:ℝ) ≤ s0*u1 - u0*u1 := by linear_combination (mul_nonneg h4 h14)
        have h18 : y1 ≤ y3 := by linear_combination h17 + h15 - h16
        exact h18
    · rcases lt_or_ge y0 0 with c2 | c2
      · have h9 : y0 = s0 - u0 := by linear_combination ey0 + (ex8b c1)
        have h10 : (0:ℝ) < -s0 + u0 := by linear_combination c2 - h9
        have h11 : (0:ℝ) ≤ s0 - u0 := by linear_combination c0 + ey2
        exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h11)).elim
      · have h9 : y0 = s0 - u0 := by linear_combination ey0 + (ex8b c1)
        have h11 : y1 = s0 - u0 := by linear_combination (abs_yes ey1 c2) + h9
        have h12 : y3 = s0 - u0 := by linear_combination (abs_yes ey3 c0) + ey2
        have h13 : (0:ℝ) ≤ 0 := by norm_num
        have h14 : y1 ≤ y3 := by linear_combination h13 + h11 - h12
        exact h14

/-- absolute target error does not grow -/
def Fact2 (s u n : Nat → ℝ) : Prop := |((n 0) - (u 0))| ≤ |((s 0) - (u 0))|

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) _ _ _ _ (Graph.row wf s u 0 4 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s u 3 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 4 ⟨.ge, 2, 7⟩ rfl) (h.get 5 ⟨.le, 2, 10⟩ rfl) rfl rfl rfl rfl

theorem core3 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x10 y0 : ℝ)
    (ex4 : x4 = (u0 - s0))
    (ex5 : x5 = (u1 * x4))
    (ex6 : x6 = (s0 + x5))
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8a : x7 < u2 → x8 = x6)
    (ex8b : u2 ≤ x7 → x8 = s0)
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x7 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x7 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x7 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x10 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x8 := by
  rcases lt_or_ge x7 u2 with c0 | c0
  · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex7
    have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex7
    have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex7
    have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex10
    have h9 : x5 = -s0*u1 + u0*u1 := by linear_combination ex5 + (u1)*ex4
    have h10 : x6 = s0 - s0*u1 + u0*u1 := by linear_combination ex6 + h9
    have h11 : x8 = s0 - s0*u1 + u0*u1 := by linear_combination (ex8a c0) + h10
    have h12 : (0:ℝ) ≤ s0 - s0*u1 + u0*u1 := by linear_combination (mul_nonneg h2 h4) + (mul_nonneg h0 h5)
    have h13 : y0 ≤ x8 := by linear_combination h12 + ey0 - h11
    exact h13
  · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex7
    have h9 : y0 ≤ x8 := by linear_combination h0 + ey0 - (ex8b c0)
    exact h9

/-- reading remains nonnegative -/
def Fact3 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (0:ℝ) (Graph.row wf s u 0 4 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s u 3 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 7⟩ rfl) (h.get 2 ⟨.ge, 1, 7⟩ rfl) (h.get 4 ⟨.ge, 2, 7⟩ rfl) (h.get 5 ⟨.le, 2, 10⟩ rfl) (by norm_num)

theorem core4 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x10 S0 U0 U1 U2 X4 X5 X6 X7 X8 : ℝ)
    (ex4 : x4 = (u0 - s0))
    (ex5 : x5 = (u1 * x4))
    (ex6 : x6 = (s0 + x5))
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8a : x7 < u2 → x8 = x6)
    (ex8b : u2 ≤ x7 → x8 = s0)
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g5 : u1 ≤ x10 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eX4 : X4 = (U0 - S0))
    (eX5 : X5 = (U1 * X4))
    (eX6 : X6 = (S0 + X5))
    (eX7 : X7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX8a : X7 < U2 → X8 = X6)
    (eX8b : U2 ≤ X7 → X8 = S0)
    (hl : s0 ≤ S0)
    : x8 ≤ X8 := by
  rcases lt_or_ge X7 U2 with c0 | c0
  · rcases lt_or_ge x7 u2 with c1 | c1
    · have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex10
      have h11 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
      have h12 : x5 = -s0*u1 + u0*u1 := by linear_combination ex5 + (u1)*ex4
      have h13 : x6 = s0 - s0*u1 + u0*u1 := by linear_combination ex6 + h12
      have h14 : x8 = s0 - s0*u1 + u0*u1 := by linear_combination (ex8a c1) + h13
      have h15 : X4 = -S0 + u0 := by linear_combination eX4 + eU0
      have h16 : X5 = -S0*u1 + u0*u1 := by linear_combination eX5 + (X4)*eU1 + (u1)*h15
      have h17 : X6 = S0 - S0*u1 + u0*u1 := by linear_combination eX6 + h16
      have h18 : X8 = S0 - S0*u1 + u0*u1 := by linear_combination (eX8a c0) + h17
      have h19 : (0:ℝ) ≤ S0 - S0*u1 - s0 + s0*u1 := by linear_combination (mul_nonneg h5 h11)
      have h20 : x8 ≤ X8 := by linear_combination h19 + h14 - h18
      exact h20
    · have h6 : (0:ℝ) ≤ -u2 := by linear_combination c1 + ex7
      have h12 : (0:ℝ) < u2 := by linear_combination c0 - eX7 + eU2
      exact (lt_irrefl (0:ℝ) (by linear_combination h6 + h12)).elim
  · rcases lt_or_ge x7 u2 with c1 | c1
    · have h6 : (0:ℝ) < u2 := by linear_combination c1 - ex7
      have h12 : (0:ℝ) ≤ -u2 := by linear_combination c0 - eU2 + eX7
      exact (lt_irrefl (0:ℝ) (by linear_combination h6 + h12)).elim
    · have h11 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
      have h12 : x8 ≤ X8 := by linear_combination h11 + (ex8b c1) - (eX8b c0)
      exact h12

/-- reading grows with the prior reading -/
def Fact4 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 0) ≤ (n' 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact4 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact4
  intro hs hu le
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (Graph.row wf s u 0 4 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s u 3 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 5 ⟨.le, 2, 10⟩ rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2).trans (Graph.input wf s u 2 3 rfl rfl).symm)) (Graph.row wf s' u' 0 4 (.bin .sub 1 0) rfl rfl) (Graph.row wf s' u' 1 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s' u' 2 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s' u' 3 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s' u' 4 8 (.ite .gt 3 7 6 0) rfl rfl) h) (fun h => ite_no (Graph.row wf s' u' 4 8 (.ite .gt 3 7 6 0) rfl rfl) (not_lt.2 h)) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

theorem core5 (s0 u0 u1 u2 x4 x5 x6 x7 x8 S0 U0 U1 U2 X4 X5 X6 X7 X8 : ℝ)
    (ex4 : x4 = (u0 - s0))
    (ex5 : x5 = (u1 * x4))
    (ex6 : x6 = (s0 + x5))
    (ex7 : x7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8a : x7 < u2 → x8 = x6)
    (ex8b : u2 ≤ x7 → x8 = s0)
    (g4 : x7 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eX4 : X4 = (U0 - S0))
    (eX5 : X5 = (U1 * X4))
    (eX6 : X6 = (S0 + X5))
    (eX7 : X7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX8a : X7 < U2 → X8 = X6)
    (eX8b : U2 ≤ X7 → X8 = S0)
    (hl : u0 ≤ U0)
    : x8 ≤ X8 := by
  rcases lt_or_ge X7 U2 with c0 | c0
  · rcases lt_or_ge x7 u2 with c1 | c1
    · have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex7
      have h11 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
      have h12 : x5 = -s0*u1 + u0*u1 := by linear_combination ex5 + (u1)*ex4
      have h13 : x6 = s0 - s0*u1 + u0*u1 := by linear_combination ex6 + h12
      have h14 : x8 = s0 - s0*u1 + u0*u1 := by linear_combination (ex8a c1) + h13
      have h15 : X4 = U0 - s0 := by linear_combination eX4 - eS0
      have h16 : X5 = U0*u1 - s0*u1 := by linear_combination eX5 + (X4)*eU1 + (u1)*h15
      have h17 : X6 = U0*u1 + s0 - s0*u1 := by linear_combination eX6 + eS0 + h16
      have h18 : X8 = U0*u1 + s0 - s0*u1 := by linear_combination (eX8a c0) + h17
      have h19 : (0:ℝ) ≤ U0*u1 - u0*u1 := by linear_combination (mul_nonneg h4 h11)
      have h20 : x8 ≤ X8 := by linear_combination h19 + h14 - h18
      exact h20
    · have h6 : (0:ℝ) ≤ -u2 := by linear_combination c1 + ex7
      have h12 : (0:ℝ) < u2 := by linear_combination c0 - eX7 + eU2
      exact (lt_irrefl (0:ℝ) (by linear_combination h6 + h12)).elim
  · rcases lt_or_ge x7 u2 with c1 | c1
    · have h6 : (0:ℝ) < u2 := by linear_combination c1 - ex7
      have h12 : (0:ℝ) ≤ -u2 := by linear_combination c0 - eU2 + eX7
      exact (lt_irrefl (0:ℝ) (by linear_combination h6 + h12)).elim
    · have h12 : X8 = s0 := by linear_combination (eX8b c0) + eS0
      have h13 : (0:ℝ) ≤ 0 := by norm_num
      have h14 : x8 ≤ X8 := by linear_combination h13 + (ex8b c1) - h12
      exact h14

/-- reading grows with the end temperature -/
def Fact5 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n 0) ≤ (n' 0)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact5 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact5
  intro hs hu le
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (Graph.row wf s u 0 4 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s u 3 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 8 (.ite .gt 3 7 6 0) rfl rfl) (not_lt.2 h)) (h.get 4 ⟨.ge, 2, 7⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) (Graph.row wf s' u' 0 4 (.bin .sub 1 0) rfl rfl) (Graph.row wf s' u' 1 5 (.bin .mul 2 4) rfl rfl) (Graph.row wf s' u' 2 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s' u' 3 7 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s' u' 4 8 (.ite .gt 3 7 6 0) rfl rfl) h) (fun h => ite_no (Graph.row wf s' u' 4 8 (.ite .gt 3 7 6 0) rfl rfl) (not_lt.2 h)) ((Graph.input wf s u 0 1 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 1 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact4 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact5 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fun _ _ h' => fact4 h h', fun _ _ h' => fact5 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 4 7])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 60)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [(4, 0, 0)], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(524289, 60)], [], 1, [(524289, 60)], []⟩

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
def stepSource : Source := ⟨1, 3, 0, [
    .state 0,
    .inp 1,
    .inp 0,
    .bin .sub 2 0,
    .bin .mul 1 3,
    .bin .add 0 4,
    .inp 2,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 6 7 5 0,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [8], [⟨.ge, 0, 7⟩, ⟨.le, 0, 9⟩, ⟨.ge, 2, 7⟩, ⟨.le, 2, 9⟩, ⟨.ge, 1, 7⟩, ⟨.le, 1, 10⟩, ⟨.ge, 6, 7⟩, ⟨.le, 6, 10⟩]⟩
def stepIds : List Nat := [0, 2, 1, 4, 5, 6, 3, 7, 8, 9, 10]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
