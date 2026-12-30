import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 3, [
    .bin .add 1 2,
    .bin .sub 1 2,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 5 6,
    .bin .add 2 7,
    .ite .gt 3 6 4 8,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 9 10,
    .bin .add 0 11,
    .lit 0x41f0000000000000 (4294967296) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [12], [⟨.ge, 0, 6⟩, ⟨.le, 0, 13⟩, ⟨.ge, 1, 6⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 6⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 6⟩, ⟨.le, 3, 10⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 52, 27, [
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
    .madw 12 1 24 10,
    .ldF 7 12 0,
    .ldF 8 12 8,
    .ldF 9 12 16,
    .bin .add 10 7 8,
    .bin .sub 13 7 8,
    .immF 39 0,
    .bin .max 16 13 39,
    .bin .add 19 8 16,
    .sel .gt 22 9 39 10 19,
    .immF 41 4607182418800017408,
    .bin .add 27 22 41,
    .bit .ge 15 7 39,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 37 4679240012837945344,
    .bit .le 19 7 37,
    .and32 20 16 19,
    .bit .ge 23 8 39,
    .and32 24 20 23,
    .bit .le 27 8 37,
    .and32 28 24 27,
    .bit .ge 31 9 39,
    .and32 32 28 31,
    .bit .le 35 9 41,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0,
    .movF 50 51], .next⟩,
  ⟨some 3, true, [
    .and32 42 58 36,
    .bin .add 51 50 27,
    .immF 46 0,
    .bit .ge 45 50 46,
    .and32 46 42 45,
    .immF 48 4751297606875873280,
    .bit .le 49 50 48,
    .and32 58 46 49,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 50 51], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 17 3,
    .madw 19 1 8 17,
    .cvta 21 4,
    .madw 23 1 4 21,
    .stF 19 0 51,
    .st32 23 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 0, 7, 8, 9, 0, 11, 2, 0, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0],
  [0, 0, 0],
  [0, 12, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(50, (.val 0)), (27, (.val 11))], [(58, (.flg true 0)), (36, (.flg false 252)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(51, (.val 0))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex4 : x4 = (u0 + u1))
    (ex5 : x5 = (u0 - u1))
    (ex6 : x6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (max x5 x6))
    (ex8 : x8 = (u1 + x7))
    (ex9a : x6 < u2 → x9 = x4)
    (ex9b : u2 ≤ x6 → x9 = x8)
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = (s0 + x11))
    (ey0 : y0 = (u0 - u1))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (x12 - s0))
    (ey5 : y5 = (y4 - y3))
    (ey6 : y6 = (u0 - y2))
    (ey7a : y1 < u2 → y7 = y1)
    (ey7b : u2 ≤ y1 → y7 = y6)
    (ey8 : y8 = (y5 + y7))
    (ey9 : y9 = (u0 + u1))
    : y8 = y9 := by
  rcases lt_or_ge y1 u2 with c0 | c0
  · have h6 : (0:ℝ) < u2 := by linear_combination c0 - ey1
    have h9 : x6 < u2 := by linear_combination h6 + ex6
    have h10 : x9 = u0 + u1 := by linear_combination (ex9a h9) + ex4
    have h11 : x11 = 1 + u0 + u1 := by linear_combination ex11 + h10 + ex10
    have h12 : x12 = 1 + s0 + u0 + u1 := by linear_combination ex12 + h11
    have h13 : y4 = 1 + u0 + u1 := by linear_combination ey4 + h12
    have h14 : y5 = u0 + u1 := by linear_combination ey5 + h13 - ey3
    have h15 : y7 = 0 := by linear_combination (ey7a c0) + ey1
    have h16 : y8 = u0 + u1 := by linear_combination ey8 + h14 + h15
    have h17 : y8 = y9 := by linear_combination h16 - ey9
    exact h17
  · have h6 : (0:ℝ) ≤ -u2 := by linear_combination c0 + ey1
    have h9 : u2 ≤ x6 := by linear_combination h6 - ex6
    have h12 : x9 = u1 + x7 := by linear_combination (ex9b h9) + ex8
    have h13 : x11 = 1 + u1 + x7 := by linear_combination ex11 + h12 + ex10
    have h14 : x12 = 1 + s0 + u1 + x7 := by linear_combination ex12 + h13
    have h15 : y0 = x5 := by linear_combination ey0 - ex5
    have h16 : y1 = x6 := by linear_combination ey1 - ex6
    have h17 : y2 = x7 := ey2.trans ((congrArg₂ max h15 h16).trans ex7.symm)
    have h18 : y6 = u0 - x7 := by linear_combination ey6 - h17
    have h19 : y4 = 1 + u1 + x7 := by linear_combination ey4 + h14
    have h20 : y5 = u1 + x7 := by linear_combination ey5 + h19 - ey3
    have h21 : y7 = u0 - x7 := by linear_combination (ey7b c0) + h18
    have h22 : y8 = u0 + u1 := by linear_combination ey8 + h20 + h21
    have h23 : y8 = y9 := by linear_combination h22 - ey9
    exact h23

/-- delay balance with hidden overlap -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((((n 0) - (s 0)) - (1:ℝ)) + (if (0:ℝ) < (u 2) then (0:ℝ) else ((u 0) - (max ((u 0) - (u 1)) (0:ℝ))))) = ((u 0) + (u 1))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) _ (0:ℝ) _ (1:ℝ) _ _ _ (if (0:ℝ) < (g.valR s u 3) then (0:ℝ) else ((g.valR s u 1) - (max ((g.valR s u 1) - (g.valR s u 2)) (0:ℝ)))) _ _ (Graph.row wf s u 0 4 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 5 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 2 6 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 7 (.bin .max 5 6) rfl rfl) (Graph.row wf s u 4 8 (.bin .add 2 7) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 9 (.ite .gt 3 6 4 8) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 9 (.ite .gt 3 6 4 8) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 7 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) rfl (by norm_num) rfl (by norm_num) rfl rfl rfl (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core1 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 y0 y1 y2 : ℝ)
    (ex4 : x4 = (u0 + u1))
    (ex5 : x5 = (u0 - u1))
    (ex6 : x6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (max x5 x6))
    (ex8 : x8 = (u1 + x7))
    (ex9a : x6 < u2 → x9 = x4)
    (ex9b : u2 ≤ x6 → x9 = x8)
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = (s0 + x11))
    (g4 : x6 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x12 - s0))
    (ey2 : y2 = (y1 - y0))
    : u0 ≤ y2 := by
  rcases lt_or_ge x6 u2 with c0 | c0
  · have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex6
    have h9 : x9 = u0 + u1 := by linear_combination (ex9a c0) + ex4
    have h10 : x11 = 1 + u0 + u1 := by linear_combination ex11 + h9 + ex10
    have h11 : x12 = 1 + s0 + u0 + u1 := by linear_combination ex12 + h10
    have h12 : y1 = 1 + u0 + u1 := by linear_combination ey1 + h11
    have h13 : y2 = u0 + u1 := by linear_combination ey2 + h12 - ey0
    have h14 : u0 ≤ y2 := by linear_combination h4 - h13
    exact h14
  · have h9 : (0:ℝ) ≤ -u0 + u1 + x7 := by linear_combination ((le_max_left _ _).trans_eq ex7.symm) - ex5
    have h11 : x9 = u1 + x7 := by linear_combination (ex9b c0) + ex8
    have h12 : x11 = 1 + u1 + x7 := by linear_combination ex11 + h11 + ex10
    have h13 : x12 = 1 + s0 + u1 + x7 := by linear_combination ex12 + h12
    have h14 : y1 = 1 + u1 + x7 := by linear_combination ey1 + h13
    have h15 : y2 = u1 + x7 := by linear_combination ey2 + h14 - ey0
    have h16 : u0 ≤ y2 := by linear_combination h9 - h15
    exact h16

/-- execute delay is covered -/
def Fact1 (s u n : Nat → ℝ) : Prop := (u 0) ≤ (((n 0) - (s 0)) - (1:ℝ))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (1:ℝ) _ _ (Graph.row wf s u 0 4 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 5 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 2 6 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 7 (.bin .max 5 6) rfl rfl) (Graph.row wf s u 4 8 (.bin .add 2 7) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 9 (.ite .gt 3 6 4 8) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 9 (.ite .gt 3 6 4 8) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 7 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) (h.get 4 ⟨.ge, 2, 6⟩ rfl) (by norm_num) rfl rfl

theorem core2 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 y0 y1 y2 : ℝ)
    (ex4 : x4 = (u0 + u1))
    (ex6 : x6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (max x5 x6))
    (ex8 : x8 = (u1 + x7))
    (ex9a : x6 < u2 → x9 = x4)
    (ex9b : u2 ≤ x6 → x9 = x8)
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = (s0 + x11))
    (g2 : x6 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x12 - s0))
    (ey2 : y2 = (y1 - y0))
    : u1 ≤ y2 := by
  rcases lt_or_ge x6 u2 with c0 | c0
  · have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex6
    have h9 : x9 = u0 + u1 := by linear_combination (ex9a c0) + ex4
    have h10 : x11 = 1 + u0 + u1 := by linear_combination ex11 + h9 + ex10
    have h11 : x12 = 1 + s0 + u0 + u1 := by linear_combination ex12 + h10
    have h12 : y1 = 1 + u0 + u1 := by linear_combination ey1 + h11
    have h13 : y2 = u0 + u1 := by linear_combination ey2 + h12 - ey0
    have h14 : u1 ≤ y2 := by linear_combination h2 - h13
    exact h14
  · have h10 : (0:ℝ) ≤ x7 := by linear_combination ((le_max_right _ _).trans_eq ex7.symm) - ex6
    have h11 : x9 = u1 + x7 := by linear_combination (ex9b c0) + ex8
    have h12 : x11 = 1 + u1 + x7 := by linear_combination ex11 + h11 + ex10
    have h13 : x12 = 1 + s0 + u1 + x7 := by linear_combination ex12 + h12
    have h14 : y1 = 1 + u1 + x7 := by linear_combination ey1 + h13
    have h15 : y2 = u1 + x7 := by linear_combination ey2 + h14 - ey0
    have h16 : u1 ≤ y2 := by linear_combination h10 - h15
    exact h16

/-- next fetch delay is covered -/
def Fact2 (s u n : Nat → ℝ) : Prop := (u 1) ≤ (((n 0) - (s 0)) - (1:ℝ))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (1:ℝ) _ _ (Graph.row wf s u 0 4 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 2 6 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 7 (.bin .max 5 6) rfl rfl) (Graph.row wf s u 4 8 (.bin .add 2 7) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 9 (.ite .gt 3 6 4 8) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 9 (.ite .gt 3 6 4 8) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 7 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) (h.get 2 ⟨.ge, 1, 6⟩ rfl) (by norm_num) rfl rfl

theorem core3 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 y0 y1 y2 y3 : ℝ)
    (ex4 : x4 = (u0 + u1))
    (ex5 : x5 = (u0 - u1))
    (ex6 : x6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (max x5 x6))
    (ex8 : x8 = (u1 + x7))
    (ex9a : x6 < u2 → x9 = x4)
    (ex9b : u2 ≤ x6 → x9 = x8)
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = (s0 + x11))
    (g2 : x6 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x6 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x12 - s0))
    (ey2 : y2 = (y1 - y0))
    (ey3 : y3 = (u0 + u1))
    : y2 ≤ y3 := by
  rcases lt_or_ge x6 u2 with c0 | c0
  · have h9 : x9 = u0 + u1 := by linear_combination (ex9a c0) + ex4
    have h10 : x11 = 1 + u0 + u1 := by linear_combination ex11 + h9 + ex10
    have h11 : x12 = 1 + s0 + u0 + u1 := by linear_combination ex12 + h10
    have h12 : y1 = 1 + u0 + u1 := by linear_combination ey1 + h11
    have h13 : y2 = u0 + u1 := by linear_combination ey2 + h12 - ey0
    have h14 : (0:ℝ) ≤ 0 := by norm_num
    have h15 : y2 ≤ y3 := by linear_combination h14 + h13 - ey3
    exact h15
  · rcases lt_or_ge x5 x6 with c1 | c1
    · have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex6
      have h10 : x7 = 0 := by linear_combination (max_no ex7 c1.le) + ex6
      have h11 : x8 = u1 := by linear_combination ex8 + h10
      have h12 : x9 = u1 := by linear_combination (ex9b c0) + h11
      have h13 : x11 = 1 + u1 := by linear_combination ex11 + h12 + ex10
      have h14 : x12 = 1 + s0 + u1 := by linear_combination ex12 + h13
      have h15 : y1 = 1 + u1 := by linear_combination ey1 + h14
      have h16 : y2 = u1 := by linear_combination ey2 + h15 - ey0
      have h17 : y2 ≤ y3 := by linear_combination h2 + h16 - ey3
      exact h17
    · have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex6
      have h10 : x7 = u0 - u1 := by linear_combination (max_yes ex7 c1) + ex5
      have h11 : x8 = u0 := by linear_combination ex8 + h10
      have h12 : x9 = u0 := by linear_combination (ex9b c0) + h11
      have h13 : x11 = 1 + u0 := by linear_combination ex11 + h12 + ex10
      have h14 : x12 = 1 + s0 + u0 := by linear_combination ex12 + h13
      have h15 : y1 = 1 + u0 := by linear_combination ey1 + h14
      have h16 : y2 = u0 := by linear_combination ey2 + h15 - ey0
      have h17 : y2 ≤ y3 := by linear_combination h4 + h16 - ey3
      exact h17

/-- serialized delay is an upper bound -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 0) - (s 0)) - (1:ℝ)) ≤ ((u 0) + (u 1))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (1:ℝ) _ _ _ (Graph.row wf s u 0 4 (.bin .add 1 2) rfl rfl) (Graph.row wf s u 1 5 (.bin .sub 1 2) rfl rfl) (Graph.row wf s u 2 6 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 7 (.bin .max 5 6) rfl rfl) (Graph.row wf s u 4 8 (.bin .add 2 7) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 9 (.ite .gt 3 6 4 8) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 9 (.ite .gt 3 6 4 8) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 7 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) (h.get 2 ⟨.ge, 1, 6⟩ rfl) (h.get 4 ⟨.ge, 2, 6⟩ rfl) (by norm_num) rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 4 11])
def gStep : StepCert := ⟨100, gPlan, [(0, 524305, 38)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [(5, 0, 0)], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(524305, 38)], [], 1, [(524305, 38)], []⟩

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
def stepSource : Source := ⟨1, 0, 3, [
    .act 0,
    .act 1,
    .act 2,
    .bin .add 0 1,
    .bin .sub 0 1,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 4 5,
    .bin .add 1 6,
    .ite .gt 2 5 3 7,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 8 9,
    .state 0,
    .bin .add 10 11,
    .lit 0x41f0000000000000 (4294967296) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [12], [⟨.ge, 11, 5⟩, ⟨.le, 11, 13⟩, ⟨.ge, 0, 5⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 5⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 5⟩, ⟨.le, 2, 9⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 12, 13, 14]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
