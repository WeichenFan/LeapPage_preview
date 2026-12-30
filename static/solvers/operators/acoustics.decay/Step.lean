import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 1, [
    .bin .sub 0 2,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 3 4 5 4,
    .bin .mul 0 6,
    .bin .sub 5 6,
    .bin .mul 2 8,
    .bin .add 7 9,
    .bin .sub 2 1,
    .ite .gt 11 4 5 4,
    .bin .mul 1 12,
    .bin .sub 5 12,
    .bin .mul 2 14,
    .bin .add 13 15,
    .lit 0xc0f0000000000000 (-65536) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [10, 16], [⟨.ge, 0, 17⟩, ⟨.le, 0, 18⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 18⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 18⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 51, 71, 27, [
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
    .ldF 69 7 0,
    .ldF 70 7 8,
    .cvta 11 2,
    .madw 13 1 8 11,
    .ldF 12 13 0,
    .immF 14 13902612049692721152,
    .bit .ge 15 12 14,
    .imm32 50 1,
    .and32 16 50 15,
    .immF 16 4679240012837945344,
    .bit .le 19 12 16,
    .and32 20 16 19,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 50 1,
    .imm32 48 0,
    .movF 67 70,
    .movF 68 69], .next⟩,
  ⟨some 3, true, [
    .and32 26 50 20,
    .bin .sub 17 68 12,
    .immF 49 4607182418800017408,
    .immF 44 0,
    .sel .gt 20 17 44 49 44,
    .bin .mul 25 68 20,
    .bin .sub 28 49 20,
    .bin .mul 31 12 28,
    .bin .add 69 25 31,
    .bin .sub 37 12 67,
    .sel .gt 40 37 44 49 44,
    .bin .mul 45 67 40,
    .bin .sub 48 49 40,
    .bin .mul 51 12 48,
    .bin .add 70 45 51,
    .immF 62 13902612049692721152,
    .bit .ge 29 68 62,
    .and32 30 26 29,
    .immF 64 4679240012837945344,
    .bit .le 33 68 64,
    .and32 34 30 33,
    .bit .ge 37 67 62,
    .and32 38 34 37,
    .bit .le 41 67 64,
    .and32 50 38 41,
    .add32 48 48 1,
    .setpR .lt 3 48 8,
    .movF 67 70,
    .movF 68 69], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 16 3,
    .madw 18 1 16 16,
    .cvta 20 4,
    .madw 22 1 4 20,
    .stF 18 0 69,
    .stF 18 8 70,
    .st32 22 0 50], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 4, 5, 17, 18],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 0, 4, 0, 0, 0, 5, 0, 0],
  [0, 0, 0, 0],
  [0, 3, 0, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(68, (.val 0)), (12, (.val 2)), (67, (.val 1))], [(50, (.flg true 0)), (20, (.flg false 48)), (48, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(69, (.val 0)), (70, (.val 1))], [(1, .env), (50, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ)
    (ex3 : x3 = (s0 - u0))
    (ex4 : x4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6a : x4 < x3 → x6 = x5)
    (ex6b : x3 ≤ x4 → x6 = x4)
    (ex7 : x7 = (s0 * x6))
    (ex8 : x8 = (x5 - x6))
    (ex9 : x9 = (u0 * x8))
    (ex10 : x10 = (x7 + x9))
    : s0 ≤ x10 := by
  rcases lt_or_ge x4 x3 with c0 | c0
  · have h5 : x6 = 1 := by linear_combination (ex6a c0) + ex5
    have h6 : x7 = s0 := by linear_combination ex7 + (s0)*h5
    have h7 : x8 = 0 := by linear_combination ex8 + ex5 - h5
    have h8 : x9 = 0 := by linear_combination ex9 + (u0)*h7
    have h9 : x10 = s0 := by linear_combination ex10 + h6 + h8
    have h10 : (0:ℝ) ≤ 0 := by norm_num
    have h11 : s0 ≤ x10 := by linear_combination h10 - h9
    exact h11
  · have h4 : (0:ℝ) ≤ -s0 + u0 := by linear_combination c0 - ex3 + ex4
    have h5 : x6 = 0 := by linear_combination (ex6b c0) + ex4
    have h6 : x7 = 0 := by linear_combination ex7 + (s0)*h5
    have h7 : x8 = 1 := by linear_combination ex8 + ex5 - h5
    have h8 : x9 = u0 := by linear_combination ex9 + (u0)*h7
    have h9 : x10 = u0 := by linear_combination ex10 + h6 + h8
    have h10 : s0 ≤ x10 := by linear_combination h4 - h9
    exact h10

/-- Peak retains the previous peak -/
def Fact0 (s u n : Nat → ℝ) : Prop := (s 0) ≤ (n 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (Graph.row wf s u 0 3 (.bin .sub 0 2) rfl rfl) (Graph.row wf s u 1 4 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 3 6 (.ite .gt 3 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 3 6 (.ite .gt 3 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 4 7 (.bin .mul 0 6) rfl rfl) (Graph.row wf s u 5 8 (.bin .sub 5 6) rfl rfl) (Graph.row wf s u 6 9 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 7 10 (.bin .add 7 9) rfl rfl)

theorem core1 (s0 u0 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ)
    (ex3 : x3 = (s0 - u0))
    (ex4 : x4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6a : x4 < x3 → x6 = x5)
    (ex6b : x3 ≤ x4 → x6 = x4)
    (ex7 : x7 = (s0 * x6))
    (ex8 : x8 = (x5 - x6))
    (ex9 : x9 = (u0 * x8))
    (ex10 : x10 = (x7 + x9))
    : u0 ≤ x10 := by
  rcases lt_or_ge x4 x3 with c0 | c0
  · have h4 : (0:ℝ) < s0 - u0 := by linear_combination c0 - ex4 + ex3
    have h5 : x6 = 1 := by linear_combination (ex6a c0) + ex5
    have h6 : x7 = s0 := by linear_combination ex7 + (s0)*h5
    have h7 : x8 = 0 := by linear_combination ex8 + ex5 - h5
    have h8 : x9 = 0 := by linear_combination ex9 + (u0)*h7
    have h9 : x10 = s0 := by linear_combination ex10 + h6 + h8
    have h10 : u0 ≤ x10 := by linear_combination h4.le - h9
    exact h10
  · have h5 : x6 = 0 := by linear_combination (ex6b c0) + ex4
    have h6 : x7 = 0 := by linear_combination ex7 + (s0)*h5
    have h7 : x8 = 1 := by linear_combination ex8 + ex5 - h5
    have h8 : x9 = u0 := by linear_combination ex9 + (u0)*h7
    have h9 : x10 = u0 := by linear_combination ex10 + h6 + h8
    have h10 : (0:ℝ) ≤ 0 := by norm_num
    have h11 : u0 ≤ x10 := by linear_combination h10 - h9
    exact h11

/-- Peak bounds the sample -/
def Fact1 (s u n : Nat → ℝ) : Prop := (u 0) ≤ (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 2 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (Graph.row wf s u 0 3 (.bin .sub 0 2) rfl rfl) (Graph.row wf s u 1 4 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 3 6 (.ite .gt 3 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 3 6 (.ite .gt 3 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 4 7 (.bin .mul 0 6) rfl rfl) (Graph.row wf s u 5 8 (.bin .sub 5 6) rfl rfl) (Graph.row wf s u 6 9 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 7 10 (.bin .add 7 9) rfl rfl)

theorem core2 (s0 u0 x3 x4 x5 x6 x7 x8 x9 x10 y0 y1 y2 y3 : ℝ)
    (ex4 : x4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6a : x4 < x3 → x6 = x5)
    (ex6b : x3 ≤ x4 → x6 = x4)
    (ex7 : x7 = (s0 * x6))
    (ex8 : x8 = (x5 - x6))
    (ex9 : x9 = (u0 * x8))
    (ex10 : x10 = (x7 + x9))
    (ey0 : y0 = (x10 - s0))
    (ey1 : y1 = (x10 - u0))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 = y3 := by
  rcases lt_or_ge x4 x3 with c0 | c0
  · have h5 : x6 = 1 := by linear_combination (ex6a c0) + ex5
    have h6 : x7 = s0 := by linear_combination ex7 + (s0)*h5
    have h7 : x8 = 0 := by linear_combination ex8 + ex5 - h5
    have h8 : x9 = 0 := by linear_combination ex9 + (u0)*h7
    have h9 : x10 = s0 := by linear_combination ex10 + h6 + h8
    have h10 : y0 = 0 := by linear_combination ey0 + h9
    have h11 : y1 = s0 - u0 := by linear_combination ey1 + h9
    have h12 : y2 = 0 := by linear_combination ey2 + (y1)*h10 + (0)*h11
    have h13 : y2 = y3 := by linear_combination h12 - ey3
    exact h13
  · have h5 : x6 = 0 := by linear_combination (ex6b c0) + ex4
    have h6 : x7 = 0 := by linear_combination ex7 + (s0)*h5
    have h7 : x8 = 1 := by linear_combination ex8 + ex5 - h5
    have h8 : x9 = u0 := by linear_combination ex9 + (u0)*h7
    have h9 : x10 = u0 := by linear_combination ex10 + h6 + h8
    have h10 : y0 = -s0 + u0 := by linear_combination ey0 + h9
    have h11 : y1 = 0 := by linear_combination ey1 + h9
    have h12 : y2 = 0 := by linear_combination ey2 + (y1)*h10 + (-s0 + u0)*h11
    have h13 : y2 = y3 := by linear_combination h12 - ey3
    exact h13

/-- Peak is attained -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 0) - (s 0)) * ((n 0) - (u 0))) = (0:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 2 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) _ _ _ (0:ℝ) (Graph.row wf s u 1 4 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 3 6 (.ite .gt 3 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 3 6 (.ite .gt 3 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 4 7 (.bin .mul 0 6) rfl rfl) (Graph.row wf s u 5 8 (.bin .sub 5 6) rfl rfl) (Graph.row wf s u 6 9 (.bin .mul 2 8) rfl rfl) (Graph.row wf s u 7 10 (.bin .add 7 9) rfl rfl) rfl rfl rfl (by norm_num)

theorem core3 (s1 u0 x4 x5 x11 x12 x13 x14 x15 x16 : ℝ)
    (ex4 : x4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u0 - s1))
    (ex12a : x4 < x11 → x12 = x5)
    (ex12b : x11 ≤ x4 → x12 = x4)
    (ex13 : x13 = (s1 * x12))
    (ex14 : x14 = (x5 - x12))
    (ex15 : x15 = (u0 * x14))
    (ex16 : x16 = (x13 + x15))
    : x16 ≤ s1 := by
  rcases lt_or_ge x4 x11 with c0 | c0
  · have h5 : x12 = 1 := by linear_combination (ex12a c0) + ex5
    have h6 : x13 = s1 := by linear_combination ex13 + (s1)*h5
    have h7 : x14 = 0 := by linear_combination ex14 + ex5 - h5
    have h8 : x15 = 0 := by linear_combination ex15 + (u0)*h7
    have h9 : x16 = s1 := by linear_combination ex16 + h6 + h8
    have h10 : (0:ℝ) ≤ 0 := by norm_num
    have h11 : x16 ≤ s1 := by linear_combination h10 + h9
    exact h11
  · have h4 : (0:ℝ) ≤ s1 - u0 := by linear_combination c0 - ex11 + ex4
    have h5 : x12 = 0 := by linear_combination (ex12b c0) + ex4
    have h6 : x13 = 0 := by linear_combination ex13 + (s1)*h5
    have h7 : x14 = 1 := by linear_combination ex14 + ex5 - h5
    have h8 : x15 = u0 := by linear_combination ex15 + (u0)*h7
    have h9 : x16 = u0 := by linear_combination ex16 + h6 + h8
    have h10 : x16 ≤ s1 := by linear_combination h4 + h9
    exact h10

/-- Trough retains the previous trough -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (s 1)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 1 rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (Graph.row wf s u 1 4 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 11 (.bin .sub 2 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 12 (.ite .gt 11 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 9 12 (.ite .gt 11 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 10 13 (.bin .mul 1 12) rfl rfl) (Graph.row wf s u 11 14 (.bin .sub 5 12) rfl rfl) (Graph.row wf s u 12 15 (.bin .mul 2 14) rfl rfl) (Graph.row wf s u 13 16 (.bin .add 13 15) rfl rfl)

theorem core4 (s1 u0 x4 x5 x11 x12 x13 x14 x15 x16 : ℝ)
    (ex4 : x4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u0 - s1))
    (ex12a : x4 < x11 → x12 = x5)
    (ex12b : x11 ≤ x4 → x12 = x4)
    (ex13 : x13 = (s1 * x12))
    (ex14 : x14 = (x5 - x12))
    (ex15 : x15 = (u0 * x14))
    (ex16 : x16 = (x13 + x15))
    : x16 ≤ u0 := by
  rcases lt_or_ge x4 x11 with c0 | c0
  · have h4 : (0:ℝ) < -s1 + u0 := by linear_combination c0 - ex4 + ex11
    have h5 : x12 = 1 := by linear_combination (ex12a c0) + ex5
    have h6 : x13 = s1 := by linear_combination ex13 + (s1)*h5
    have h7 : x14 = 0 := by linear_combination ex14 + ex5 - h5
    have h8 : x15 = 0 := by linear_combination ex15 + (u0)*h7
    have h9 : x16 = s1 := by linear_combination ex16 + h6 + h8
    have h10 : x16 ≤ u0 := by linear_combination h4.le + h9
    exact h10
  · have h5 : x12 = 0 := by linear_combination (ex12b c0) + ex4
    have h6 : x13 = 0 := by linear_combination ex13 + (s1)*h5
    have h7 : x14 = 1 := by linear_combination ex14 + ex5 - h5
    have h8 : x15 = u0 := by linear_combination ex15 + (u0)*h7
    have h9 : x16 = u0 := by linear_combination ex16 + h6 + h8
    have h10 : (0:ℝ) ≤ 0 := by norm_num
    have h11 : x16 ≤ u0 := by linear_combination h10 + h9
    exact h11

/-- Trough bounds the sample -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (u 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 0 2 rfl rfl)]
  exact core4 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (Graph.row wf s u 1 4 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 11 (.bin .sub 2 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 12 (.ite .gt 11 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 9 12 (.ite .gt 11 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 10 13 (.bin .mul 1 12) rfl rfl) (Graph.row wf s u 11 14 (.bin .sub 5 12) rfl rfl) (Graph.row wf s u 12 15 (.bin .mul 2 14) rfl rfl) (Graph.row wf s u 13 16 (.bin .add 13 15) rfl rfl)

theorem core5 (s1 u0 x4 x5 x11 x12 x13 x14 x15 x16 y0 y1 y2 y3 : ℝ)
    (ex4 : x4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12a : x4 < x11 → x12 = x5)
    (ex12b : x11 ≤ x4 → x12 = x4)
    (ex13 : x13 = (s1 * x12))
    (ex14 : x14 = (x5 - x12))
    (ex15 : x15 = (u0 * x14))
    (ex16 : x16 = (x13 + x15))
    (ey0 : y0 = (x16 - s1))
    (ey1 : y1 = (x16 - u0))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 = y3 := by
  rcases lt_or_ge x4 x11 with c0 | c0
  · have h5 : x12 = 1 := by linear_combination (ex12a c0) + ex5
    have h6 : x13 = s1 := by linear_combination ex13 + (s1)*h5
    have h7 : x14 = 0 := by linear_combination ex14 + ex5 - h5
    have h8 : x15 = 0 := by linear_combination ex15 + (u0)*h7
    have h9 : x16 = s1 := by linear_combination ex16 + h6 + h8
    have h10 : y0 = 0 := by linear_combination ey0 + h9
    have h11 : y1 = s1 - u0 := by linear_combination ey1 + h9
    have h12 : y2 = 0 := by linear_combination ey2 + (y1)*h10 + (0)*h11
    have h13 : y2 = y3 := by linear_combination h12 - ey3
    exact h13
  · have h5 : x12 = 0 := by linear_combination (ex12b c0) + ex4
    have h6 : x13 = 0 := by linear_combination ex13 + (s1)*h5
    have h7 : x14 = 1 := by linear_combination ex14 + ex5 - h5
    have h8 : x15 = u0 := by linear_combination ex15 + (u0)*h7
    have h9 : x16 = u0 := by linear_combination ex16 + h6 + h8
    have h10 : y0 = -s1 + u0 := by linear_combination ey0 + h9
    have h11 : y1 = 0 := by linear_combination ey1 + h9
    have h12 : y2 = 0 := by linear_combination ey2 + (y1)*h10 + (-s1 + u0)*h11
    have h13 : y2 = y3 := by linear_combination h12 - ey3
    exact h13

/-- Trough is attained -/
def Fact5 (s u n : Nat → ℝ) : Prop := (((n 1) - (s 1)) * ((n 1) - (u 0))) = (0:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 2 rfl rfl)]
  exact core5 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 5) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) _ _ _ (0:ℝ) (Graph.row wf s u 1 4 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 12 (.ite .gt 11 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 9 12 (.ite .gt 11 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 10 13 (.bin .mul 1 12) rfl rfl) (Graph.row wf s u 11 14 (.bin .sub 5 12) rfl rfl) (Graph.row wf s u 12 15 (.bin .mul 2 14) rfl rfl) (Graph.row wf s u 13 16 (.bin .add 13 15) rfl rfl) rfl rfl rfl (by norm_num)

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

def gPlan : Near.Plan := (.branch [.fwd 3 16] (6) (.branch [.fwd 6 1, .fwd 8 3] (12) (.leaf [.fwd 12 1, .fwd 14 3]) (.leaf [.fwd 12 3, .fwd 16 1])) (.branch [.fwd 6 3, .fwd 10 1] (12) (.leaf [.fwd 12 1, .fwd 14 3]) (.leaf [.fwd 12 3, .fwd 16 1])))
def gStep : StepCert := ⟨100, gPlan, [(0, 786433, 55), (1, 786433, 55)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0)], [(3, 524289, 55), (9, 524289, 55)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(786433, 55), (786433, 55)], [(3, 524289, 55), (9, 524289, 55)], 1, [(786433, 55), (786433, 55)], [(3, 524289, 55), (9, 524289, 55)]⟩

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
def stepSource : Source := ⟨2, 1, 0, [
    .state 0,
    .state 1,
    .inp 0,
    .bin .sub 0 2,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 3 4 5 4,
    .bin .sub 2 1,
    .ite .gt 7 4 5 4,
    .bin .mul 0 6,
    .bin .sub 5 6,
    .bin .mul 2 10,
    .bin .add 9 11,
    .bin .mul 1 8,
    .bin .sub 5 8,
    .bin .mul 2 14,
    .bin .add 13 15,
    .lit 0xc0f0000000000000 (-65536) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [12, 16], [⟨.ge, 0, 17⟩, ⟨.le, 0, 18⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 18⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 18⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 11, 12, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
