import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 0, [
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 0 4 5 4,
    .bin .mul 3 6,
    .bin .sub 1 2,
    .ite .gt 8 4 5 4,
    .bin .sub 5 9,
    .bin .mul 7 10,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0xc090000000000000 (-1024) 1,
    .bin .sub 5 3,
    .bin .mul 3 14,
    .bin .mul 0 14,
    .bin .mul 1 14],
  [0, 1, 2, 11], [⟨.ge, 0, 4⟩, ⟨.le, 0, 12⟩, ⟨.ge, 1, 13⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 4⟩, ⟨.le, 2, 12⟩, ⟨.ge, 3, 4⟩, ⟨.le, 3, 5⟩, ⟨.ge, 15, 4⟩, ⟨.le, 15, 4⟩, ⟨.ge, 16, 4⟩, ⟨.le, 16, 4⟩, ⟨.ge, 17, 4⟩, ⟨.le, 17, 4⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 82, 82, 25, [
  ⟨none, false, [
    .param32 9 0,
    .param32 8 1,
    .param64 1 2,
    .param64 2 4,
    .param64 3 5,
    .special 10 .ctaid,
    .special 11 .ntid,
    .special 12 .tid,
    .mad32 1 10 11 12,
    .setpR .ge 1 1 9], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 4 1,
    .madw 6 1 32 4,
    .ldF 10 6 0,
    .ldF 11 6 8,
    .ldF 12 6 16,
    .ldF 81 6 24,
    .immF 28 4607182418800017408,
    .immF 39 0,
    .sel .gt 14 10 39 28 39,
    .bin .sub 19 11 12,
    .sel .gt 22 19 39 28 39,
    .bin .sub 27 28 22,
    .bit .ge 14 10 39,
    .imm32 81 1,
    .and32 15 81 14,
    .immF 41 4652218415073722368,
    .bit .le 18 10 41,
    .and32 19 15 18,
    .immF 35 13875590451928498176,
    .bit .ge 22 11 35,
    .and32 23 19 22,
    .bit .le 26 11 41,
    .and32 27 23 26,
    .bit .ge 30 12 39,
    .and32 31 27 30,
    .bit .le 34 12 41,
    .and32 35 31 34,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 81 1,
    .imm32 79 0,
    .movF 80 81], .next⟩,
  ⟨some 3, true, [
    .and32 41 81 35,
    .bin .mul 42 80 14,
    .bin .mul 81 42 27,
    .immF 63 4607182418800017408,
    .bin .sub 48 63 80,
    .bin .mul 51 80 48,
    .bin .mul 54 10 48,
    .bin .mul 57 11 48,
    .immF 75 0,
    .bit .ge 44 80 75,
    .and32 45 41 44,
    .bit .le 48 80 63,
    .and32 49 45 48,
    .bit .ge 52 51 75,
    .and32 53 49 52,
    .bit .le 56 51 75,
    .and32 57 53 56,
    .bit .ge 60 54 75,
    .and32 61 57 60,
    .bit .le 64 54 75,
    .and32 65 61 64,
    .bit .ge 68 57 75,
    .and32 69 65 68,
    .bit .le 72 57 75,
    .and32 81 69 72,
    .add32 79 79 1,
    .setpR .lt 3 79 8,
    .movF 80 81], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 12 2,
    .madw 14 1 32 12,
    .cvta 16 3,
    .madw 18 1 4 16,
    .stF 14 0 10,
    .stF 14 8 11,
    .stF 14 16 12,
    .stF 14 24 81,
    .st32 18 0 81], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 6, 8, 9, 10, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0],
  [0, 0, 0],
  [0, 7, 11, 0, 14, 15, 16, 17, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(80, (.val 3)), (14, (.val 6)), (27, (.val 10)), (10, (.val 0)), (11, (.val 1)), (12, (.val 2))], [(81, (.flg true 0)), (35, (.flg false 63)), (79, (.ctr 0)), (8, .TT), (1, .env)], [(2, .xO, 0), (3, .flag, 0)]⟩,
  ⟨[(10, (.val 0)), (11, (.val 1)), (12, (.val 2)), (81, (.val 3))], [(1, .env), (81, (.flg true 0))], [(2, .xO, 0), (3, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 639), (3, 639), (513, 638), (513, 638), (513, 638), (513, 638)]

theorem core0 (s0 n0 : ℝ)
    (en0 : n0 = s0)
    : n0 = s0 := by
  have h2 : n0 = s0 := by linear_combination en0
  exact h2

/-- impulse is preserved -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = (s 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) _ rfl

theorem core1 (s1 n1 : ℝ)
    (en1 : n1 = s1)
    : n1 = s1 := by
  have h2 : n1 = s1 := by linear_combination en1
  exact h2

/-- gap is preserved -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 1) = (s 1)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 1) _ rfl

theorem core2 (s2 n2 : ℝ)
    (en2 : n2 = s2)
    : n2 = s2 := by
  have h2 : n2 = s2 := by linear_combination en2
  exact h2

/-- tolerance is preserved -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 2) = (s 2)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 2 rfl)]
  exact core2 (g.valR s u 2) _ rfl

theorem core3 (s0 s3 x4 x5 x6 x7 x8 x9 x10 x11 y0 : ℝ)
    (ex4 : x4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6a : x4 < s0 → x6 = x5)
    (ex6b : s0 ≤ x4 → x6 = x4)
    (ex7 : x7 = (s3 * x6))
    (ex9a : x4 < x8 → x9 = x5)
    (ex9b : x8 ≤ x4 → x9 = x4)
    (ex10 : x10 = (x5 - x9))
    (ex11 : x11 = (x7 * x10))
    (g6 : x4 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x11 := by
  rcases lt_or_ge x4 x8 with c0 | c0
  · have h9 : x9 = 1 := by linear_combination (ex9a c0) + ex5
    have h10 : x10 = 0 := by linear_combination ex10 + ex5 - h9
    have h11 : x11 = 0 := by linear_combination ex11 + (x10)*ex7 + (s3*x6)*h10
    have h12 : (0:ℝ) ≤ 0 := by norm_num
    have h13 : y0 ≤ x11 := by linear_combination h12 + ey0 - h11
    exact h13
  · rcases lt_or_ge x4 s0 with c1 | c1
    · have h7 : (0:ℝ) ≤ s3 := by linear_combination g6 - ex4
      have h10 : x6 = 1 := by linear_combination (ex6a c1) + ex5
      have h11 : x7 = s3 := by linear_combination ex7 + (s3)*h10
      have h12 : x9 = 0 := by linear_combination (ex9b c0) + ex4
      have h13 : x10 = 1 := by linear_combination ex10 + ex5 - h12
      have h14 : x11 = s3 := by linear_combination ex11 + (x10)*h11 + (s3)*h13
      have h15 : y0 ≤ x11 := by linear_combination h7 + ey0 - h14
      exact h15
    · have h10 : x6 = 0 := by linear_combination (ex6b c1) + ex4
      have h11 : x7 = 0 := by linear_combination ex7 + (s3)*h10
      have h12 : x9 = 0 := by linear_combination (ex9b c0) + ex4
      have h13 : x10 = 1 := by linear_combination ex10 + ex5 - h12
      have h14 : x11 = 0 := by linear_combination ex11 + (x10)*h11 + (0)*h13
      have h15 : (0:ℝ) ≤ 0 := by norm_num
      have h16 : y0 ≤ x11 := by linear_combination h15 + ey0 - h14
      exact h16

/-- contact is nonnegative -/
def Fact3 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 3)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 0) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (0:ℝ) (Graph.row wf s u 0 4 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 2 6 (.ite .gt 0 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 2 6 (.ite .gt 0 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 3 7 (.bin .mul 3 6) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 9 (.ite .gt 8 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 9 (.ite .gt 8 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 7 10) rfl rfl) (h.get 6 ⟨.ge, 3, 4⟩ rfl) (by norm_num)

theorem core4 (s0 s3 x4 x5 x6 x7 x8 x9 x10 x11 : ℝ)
    (ex4 : x4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6a : x4 < s0 → x6 = x5)
    (ex6b : s0 ≤ x4 → x6 = x4)
    (ex7 : x7 = (s3 * x6))
    (ex9a : x4 < x8 → x9 = x5)
    (ex9b : x8 ≤ x4 → x9 = x4)
    (ex10 : x10 = (x5 - x9))
    (ex11 : x11 = (x7 * x10))
    (g6 : x4 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    : x11 ≤ s3 := by
  rcases lt_or_ge x4 x8 with c0 | c0
  · have h6 : (0:ℝ) ≤ s3 := by linear_combination g6 - ex4
    have h9 : x9 = 1 := by linear_combination (ex9a c0) + ex5
    have h10 : x10 = 0 := by linear_combination ex10 + ex5 - h9
    have h11 : x11 = 0 := by linear_combination ex11 + (x10)*ex7 + (s3*x6)*h10
    have h12 : x11 ≤ s3 := by linear_combination h6 + h11
    exact h12
  · rcases lt_or_ge x4 s0 with c1 | c1
    · have h10 : x6 = 1 := by linear_combination (ex6a c1) + ex5
      have h11 : x7 = s3 := by linear_combination ex7 + (s3)*h10
      have h12 : x9 = 0 := by linear_combination (ex9b c0) + ex4
      have h13 : x10 = 1 := by linear_combination ex10 + ex5 - h12
      have h14 : x11 = s3 := by linear_combination ex11 + (x10)*h11 + (s3)*h13
      have h15 : (0:ℝ) ≤ 0 := by norm_num
      have h16 : x11 ≤ s3 := by linear_combination h15 + h14
      exact h16
    · have h7 : (0:ℝ) ≤ s3 := by linear_combination g6 - ex4
      have h10 : x6 = 0 := by linear_combination (ex6b c1) + ex4
      have h11 : x7 = 0 := by linear_combination ex7 + (s3)*h10
      have h12 : x9 = 0 := by linear_combination (ex9b c0) + ex4
      have h13 : x10 = 1 := by linear_combination ex10 + ex5 - h12
      have h14 : x11 = 0 := by linear_combination ex11 + (x10)*h11 + (0)*h13
      have h15 : x11 ≤ s3 := by linear_combination h7 + h14
      exact h15

/-- contact is no larger than accepted -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 3) ≤ (s 3)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 3 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (Graph.row wf s u 0 4 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 2 6 (.ite .gt 0 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 2 6 (.ite .gt 0 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 3 7 (.bin .mul 3 6) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 9 (.ite .gt 8 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 9 (.ite .gt 8 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 7 10) rfl rfl) (h.get 6 ⟨.ge, 3, 4⟩ rfl)

theorem core5 (s0 s3 x4 x5 x6 x7 x8 x9 x10 x11 y0 : ℝ)
    (ex4 : x4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6a : x4 < s0 → x6 = x5)
    (ex6b : s0 ≤ x4 → x6 = x4)
    (ex7 : x7 = (s3 * x6))
    (ex9a : x4 < x8 → x9 = x5)
    (ex9b : x8 ≤ x4 → x9 = x4)
    (ex10 : x10 = (x5 - x9))
    (ex11 : x11 = (x7 * x10))
    (g7 : s3 ≤ x5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x11 ≤ y0 := by
  rcases lt_or_ge x4 x8 with c0 | c0
  · have h9 : x9 = 1 := by linear_combination (ex9a c0) + ex5
    have h10 : x10 = 0 := by linear_combination ex10 + ex5 - h9
    have h11 : x11 = 0 := by linear_combination ex11 + (x10)*ex7 + (s3*x6)*h10
    have h12 : (0:ℝ) ≤ 1 := by norm_num
    have h13 : x11 ≤ y0 := by linear_combination h12 + h11 - ey0
    exact h13
  · rcases lt_or_ge x4 s0 with c1 | c1
    · have h8 : (0:ℝ) ≤ 1 - s3 := by linear_combination g7 + ex5
      have h10 : x6 = 1 := by linear_combination (ex6a c1) + ex5
      have h11 : x7 = s3 := by linear_combination ex7 + (s3)*h10
      have h12 : x9 = 0 := by linear_combination (ex9b c0) + ex4
      have h13 : x10 = 1 := by linear_combination ex10 + ex5 - h12
      have h14 : x11 = s3 := by linear_combination ex11 + (x10)*h11 + (s3)*h13
      have h15 : x11 ≤ y0 := by linear_combination h8 + h14 - ey0
      exact h15
    · have h10 : x6 = 0 := by linear_combination (ex6b c1) + ex4
      have h11 : x7 = 0 := by linear_combination ex7 + (s3)*h10
      have h12 : x9 = 0 := by linear_combination (ex9b c0) + ex4
      have h13 : x10 = 1 := by linear_combination ex10 + ex5 - h12
      have h14 : x11 = 0 := by linear_combination ex11 + (x10)*h11 + (0)*h13
      have h15 : (0:ℝ) ≤ 1 := by norm_num
      have h16 : x11 ≤ y0 := by linear_combination h15 + h14 - ey0
      exact h16

/-- contact is at most one -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 3) ≤ (1:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 0) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (1:ℝ) (Graph.row wf s u 0 4 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 2 6 (.ite .gt 0 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 2 6 (.ite .gt 0 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 3 7 (.bin .mul 3 6) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 9 (.ite .gt 8 4 5 4) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 9 (.ite .gt 8 4 5 4) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 10 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 7 11 (.bin .mul 7 10) rfl rfl) (h.get 7 ⟨.le, 3, 5⟩ rfl) (by norm_num)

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

def gPlan : Near.Plan := (.leaf [.fwd 4 14, .test 8, .test 9, .test 10, .test 11, .test 12, .test 13])
def gStep : StepCert := ⟨640, gPlan, [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 786433, 71)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 3, 639), (9, 3, 639), (10, 513, 638), (11, 513, 638), (12, 513, 638), (13, 513, 638)], [(2, 0, 0), (5, 524289, 61)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 639), (3, 639), (513, 638), (513, 638), (513, 638), (513, 638)], [(0, 0), (0, 0), (0, 0), (786433, 71)], [(2, 0, 0), (5, 524289, 61)], 1, [(0, 0), (0, 0), (0, 0), (786433, 71)], [(2, 0, 0), (5, 524289, 61)]⟩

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
def stepSource : Source := ⟨4, 0, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 0 4 5 4,
    .bin .mul 3 6,
    .bin .sub 1 2,
    .ite .gt 8 4 5 4,
    .bin .sub 5 9,
    .bin .mul 7 10,
    .bin .sub 5 3,
    .bin .mul 3 12,
    .bin .mul 0 12,
    .bin .mul 1 12,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0xc090000000000000 (-1024) 1],
  [0, 1, 2, 11], [⟨.ge, 0, 4⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 17⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 4⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 4⟩, ⟨.le, 3, 5⟩, ⟨.ge, 13, 4⟩, ⟨.le, 13, 4⟩, ⟨.ge, 14, 4⟩, ⟨.le, 14, 4⟩, ⟨.ge, 15, 4⟩, ⟨.le, 15, 4⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 12, 13]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
