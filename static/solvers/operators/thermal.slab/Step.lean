import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 3, [
    .bin .sub 4 0,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 7 8,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 6 10 9 7,
    .bin .sub 0 5,
    .bin .sub 11 12,
    .lit 0x4071100000000000 (273) 1,
    .lit 0x4072c00000000000 (300) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [0, 13, 11, 10], [⟨.ge, 0, 14⟩, ⟨.le, 0, 15⟩, ⟨.ge, 4, 14⟩, ⟨.le, 4, 15⟩, ⟨.ge, 5, 14⟩, ⟨.le, 5, 15⟩, ⟨.ge, 6, 10⟩, ⟨.le, 6, 16⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 58, 33, [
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
    .madw 7 1 32 5,
    .ldF 10 7 0,
    .ldF 55 7 8,
    .ldF 56 7 16,
    .ldF 57 7 24,
    .cvta 13 2,
    .madw 15 1 24 13,
    .ldF 14 15 0,
    .ldF 15 15 8,
    .ldF 16 15 16,
    .bin .sub 17 14 10,
    .immF 22 4611686018427387904,
    .bin .mul 20 17 22,
    .immF 47 0,
    .sel .gt 23 16 47 20 17,
    .bin .sub 28 10 15,
    .bin .sub 31 23 28,
    .immF 43 4643510282981736448,
    .bit .ge 15 10 43,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 45 4643985272004935680,
    .bit .le 19 10 45,
    .and32 20 16 19,
    .bit .ge 23 14 43,
    .and32 24 20 23,
    .bit .le 27 14 45,
    .and32 28 24 27,
    .bit .ge 31 15 43,
    .and32 32 28 31,
    .bit .le 35 15 45,
    .and32 36 32 35,
    .bit .ge 39 16 47,
    .and32 40 36 39,
    .immF 49 4607182418800017408,
    .bit .le 43 16 49,
    .and32 44 40 43,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0], .next⟩,
  ⟨some 3, true, [
    .and32 58 58 44,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .immF 57 0,
    .movF 55 31,
    .movF 56 23], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 20 3,
    .madw 22 1 32 20,
    .cvta 24 4,
    .madw 26 1 4 24,
    .stF 22 0 10,
    .stF 22 8 55,
    .stF 22 16 56,
    .stF 22 24 57,
    .st32 26 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 0, 9, 0, 11, 12, 13, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 0, 7, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(31, (.val 13)), (23, (.val 11)), (10, (.val 0))], [(58, (.flg true 0)), (44, (.flg false 255)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(10, (.val 0)), (55, (.val 1)), (56, (.val 2)), (57, (.val 3))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 n0 : ℝ)
    (en0 : n0 = s0)
    : n0 = s0 := by
  have h2 : n0 = s0 := by linear_combination en0
  exact h2

/-- temperature pass through -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = (s 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) _ rfl

theorem core1 (s0 u0 u1 u2 x7 x8 x9 x10 x11 x12 x13 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex7 : x7 = (u0 - s0))
    (ex8 : x8 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x7 * x8))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x10 < u2 → x11 = x9)
    (ex11b : u2 ≤ x10 → x11 = x7)
    (ex12 : x12 = (s0 - u1))
    (ex13 : x13 = (x11 - x12))
    (ey0 : y0 = (u0 - s0))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4a : y3 < u2 → y4 = y2)
    (ey4b : u2 ≤ y3 → y4 = y0)
    (ey5 : y5 = (s0 - u1))
    (ey6 : y6 = (y4 - y5))
    : x13 = y6 := by
  rcases lt_or_ge y3 u2 with c0 | c0
  · have h6 : (0:ℝ) < u2 := by linear_combination c0 - ey3
    have h9 : x10 < u2 := by linear_combination h6 + ex10
    have h10 : x9 = -2*s0 + 2*u0 := by linear_combination ex9 + (x8)*ex7 + (-s0 + u0)*ex8
    have h11 : x11 = -2*s0 + 2*u0 := by linear_combination (ex11a h9) + h10
    have h12 : x13 = -3*s0 + 2*u0 + u1 := by linear_combination ex13 + h11 - ex12
    have h13 : y2 = -2*s0 + 2*u0 := by linear_combination ey2 + (y1)*ey0 + (-s0 + u0)*ey1
    have h14 : y4 = -2*s0 + 2*u0 := by linear_combination (ey4a c0) + h13
    have h15 : y6 = -3*s0 + 2*u0 + u1 := by linear_combination ey6 + h14 - ey5
    have h16 : x13 = y6 := by linear_combination h12 - h15
    exact h16
  · have h6 : (0:ℝ) ≤ -u2 := by linear_combination c0 + ey3
    have h9 : u2 ≤ x10 := by linear_combination h6 - ex10
    have h10 : x11 = -s0 + u0 := by linear_combination (ex11b h9) + ex7
    have h11 : x13 = -2*s0 + u0 + u1 := by linear_combination ex13 + h10 - ex12
    have h12 : y4 = -s0 + u0 := by linear_combination (ey4b c0) + ey0
    have h13 : y6 = -2*s0 + u0 + u1 := by linear_combination ey6 + h12 - ey5
    have h14 : x13 = y6 := by linear_combination h11 - h13
    exact h14

/-- flux balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 1) = ((if (0:ℝ) < (u 2) then (((u 0) - (s 0)) * (2:ℝ)) else ((u 0) - (s 0))) - ((s 0) - (u 1)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 1 5 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) _ (2:ℝ) _ (0:ℝ) (if (0:ℝ) < (g.valR s u 6) then (((g.valR s u 4) - (g.valR s u 0)) * (2:ℝ)) else ((g.valR s u 4) - (g.valR s u 0))) _ _ (Graph.row wf s u 0 7 (.bin .sub 4 0) rfl rfl) (Graph.row wf s u 1 8 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 3 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 11 (.ite .gt 6 10 9 7) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 11 (.ite .gt 6 10 9 7) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 12 (.bin .sub 0 5) rfl rfl) (Graph.row wf s u 6 13 (.bin .sub 11 12) rfl rfl) rfl (by norm_num) rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core2 (x10 y0 : ℝ)
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : x10 = y0 := by
  have h0 : x10 = y0 := by linear_combination ex10 - ey0
  exact h0

/-- outside flag is zero -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 3) = (0:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 10) (0:ℝ) (Graph.row wf s u 3 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (by norm_num)

theorem core3 (s0 x14 n0 y0 : ℝ)
    (ex14 : x14 = ((273:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x14 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (en0 : n0 = s0)
    (ey0 : y0 = ((273:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ n0 := by
  have h0 : (0:ℝ) ≤ -273 + s0 := by linear_combination g0 - ex14
  have h2 : y0 ≤ n0 := by linear_combination h0 + ey0 - en0
  exact h2

/-- temperature lower bound -/
def Fact3 (s u n : Nat → ℝ) : Prop := (273:ℝ) ≤ (n 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 0) (g.valR s u 14) _ (273:ℝ) (Graph.row wf s u 7 14 (.lit 0x4071100000000000 (273) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 14⟩ rfl) rfl (by norm_num)

theorem core4 (s0 x15 n0 y0 : ℝ)
    (ex15 : x15 = ((300:ℤ):ℝ)/((1:ℕ):ℝ))
    (g1 : s0 ≤ x15 + ((0:ℕ):ℝ)/2^0)
    (en0 : n0 = s0)
    (ey0 : y0 = ((300:ℤ):ℝ)/((1:ℕ):ℝ))
    : n0 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 300 - s0 := by linear_combination g1 + ex15
  have h2 : n0 ≤ y0 := by linear_combination h1 + en0 - ey0
  exact h2

/-- temperature upper bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (300:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 0) (g.valR s u 15) _ (300:ℝ) (Graph.row wf s u 8 15 (.lit 0x4072c00000000000 (300) 1) rfl rfl) (h.get 1 ⟨.le, 0, 15⟩ rfl) rfl (by norm_num)

theorem core5 (s0 u0 u2 x7 x8 x9 x10 x11 x14 x15 y0 : ℝ)
    (ex7 : x7 = (u0 - s0))
    (ex8 : x8 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x7 * x8))
    (ex11a : x10 < u2 → x11 = x9)
    (ex11b : u2 ≤ x10 → x11 = x7)
    (ex14 : x14 = ((273:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = ((300:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x14 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x14 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x15 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((54:ℤ):ℝ)/((1:ℕ):ℝ))
    : x11 ≤ y0 := by
  rcases lt_or_ge x10 u2 with c0 | c0
  · have h0 : (0:ℝ) ≤ -273 + s0 := by linear_combination g0 - ex14
    have h2 : (0:ℝ) ≤ -273 + u0 := by linear_combination g2 - ex14
    have h3 : (0:ℝ) ≤ 300 - u0 := by linear_combination g3 + ex15
    have h7 : x9 = -2*s0 + 2*u0 := by linear_combination ex9 + (x8)*ex7 + (-s0 + u0)*ex8
    have h8 : x11 = -2*s0 + 2*u0 := by linear_combination (ex11a c0) + h7
    have h9 : (0:ℝ) < u0 := by linear_combination h2
    have h10 : (0:ℝ) < s0 := by linear_combination h0
    have h11 : (0:ℝ) ≤ 54 + 2*s0 - 2*u0 := by linear_combination 9/50*h3 + 1/150*(mul_nonneg h9.le h0) + 1/150*(mul_nonneg h10.le h3)
    have h12 : x11 ≤ y0 := by linear_combination h11 + h8 - ey0
    exact h12
  · have h0 : (0:ℝ) ≤ -273 + s0 := by linear_combination g0 - ex14
    have h2 : (0:ℝ) ≤ -273 + u0 := by linear_combination g2 - ex14
    have h3 : (0:ℝ) ≤ 300 - u0 := by linear_combination g3 + ex15
    have h7 : x11 = -s0 + u0 := by linear_combination (ex11b c0) + ex7
    have h8 : (0:ℝ) < u0 := by linear_combination h2
    have h9 : (0:ℝ) < s0 := by linear_combination h0
    have h10 : (0:ℝ) ≤ 54 + s0 - u0 := by linear_combination 9/50*h3 + 9/91*h9 + 41/13650*(mul_nonneg h8.le h0) + 41/13650*(mul_nonneg h9.le h3)
    have h11 : x11 ≤ y0 := by linear_combination h10 + h7 - ey0
    exact h11

/-- incoming flux upper bound -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 2) ≤ (54:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 0) (g.valR s u 4) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 14) (g.valR s u 15) (54:ℝ) (Graph.row wf s u 0 7 (.bin .sub 4 0) rfl rfl) (Graph.row wf s u 1 8 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 7 8) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 11 (.ite .gt 6 10 9 7) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 11 (.ite .gt 6 10 9 7) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 14 (.lit 0x4071100000000000 (273) 1) rfl rfl) (Graph.row wf s u 8 15 (.lit 0x4072c00000000000 (300) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 14⟩ rfl) (h.get 2 ⟨.ge, 4, 14⟩ rfl) (h.get 3 ⟨.le, 4, 15⟩ rfl) (by norm_num)

theorem core6 (s0 u0 u2 x7 x8 x9 x10 x11 x14 x15 y0 : ℝ)
    (ex7 : x7 = (u0 - s0))
    (ex8 : x8 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x7 * x8))
    (ex11a : x10 < u2 → x11 = x9)
    (ex11b : u2 ≤ x10 → x11 = x7)
    (ex14 : x14 = ((273:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = ((300:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x14 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x15 + ((0:ℕ):ℝ)/2^0)
    (g2 : x14 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-54:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x11 := by
  rcases lt_or_ge x10 u2 with c0 | c0
  · have h0 : (0:ℝ) ≤ -273 + s0 := by linear_combination g0 - ex14
    have h1 : (0:ℝ) ≤ 300 - s0 := by linear_combination g1 + ex15
    have h2 : (0:ℝ) ≤ -273 + u0 := by linear_combination g2 - ex14
    have h7 : x9 = -2*s0 + 2*u0 := by linear_combination ex9 + (x8)*ex7 + (-s0 + u0)*ex8
    have h8 : x11 = -2*s0 + 2*u0 := by linear_combination (ex11a c0) + h7
    have h9 : (0:ℝ) < u0 := by linear_combination h2
    have h10 : (0:ℝ) < s0 := by linear_combination h0
    have h11 : (0:ℝ) ≤ 54 - 2*s0 + 2*u0 := by linear_combination 9/50*h1 + 1/150*(mul_nonneg h9.le h1) + 1/150*(mul_nonneg h10.le h2)
    have h12 : y0 ≤ x11 := by linear_combination h11 + ey0 - h8
    exact h12
  · have h0 : (0:ℝ) ≤ -273 + s0 := by linear_combination g0 - ex14
    have h1 : (0:ℝ) ≤ 300 - s0 := by linear_combination g1 + ex15
    have h2 : (0:ℝ) ≤ -273 + u0 := by linear_combination g2 - ex14
    have h7 : x11 = -s0 + u0 := by linear_combination (ex11b c0) + ex7
    have h8 : (0:ℝ) < u0 := by linear_combination h2
    have h9 : (0:ℝ) < s0 := by linear_combination h0
    have h10 : (0:ℝ) ≤ 54 - s0 + u0 := by linear_combination 9/50*h1 + 9/91*h8 + 41/13650*(mul_nonneg h8.le h1) + 41/13650*(mul_nonneg h9.le h2)
    have h11 : y0 ≤ x11 := by linear_combination h10 + ey0 - h7
    exact h11

/-- incoming flux lower bound -/
def Fact6 (s u n : Nat → ℝ) : Prop := (-54:ℝ) ≤ (n 2)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 0) (g.valR s u 4) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 14) (g.valR s u 15) (-54:ℝ) (Graph.row wf s u 0 7 (.bin .sub 4 0) rfl rfl) (Graph.row wf s u 1 8 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 7 8) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 11 (.ite .gt 6 10 9 7) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 11 (.ite .gt 6 10 9 7) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 14 (.lit 0x4071100000000000 (273) 1) rfl rfl) (Graph.row wf s u 8 15 (.lit 0x4072c00000000000 (300) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 14⟩ rfl) (h.get 1 ⟨.le, 0, 15⟩ rfl) (h.get 2 ⟨.ge, 4, 14⟩ rfl) (by norm_num)

theorem core7 (s0 u0 u1 u2 x7 x8 x9 x10 x11 x12 x13 x14 x15 y0 : ℝ)
    (ex7 : x7 = (u0 - s0))
    (ex8 : x8 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x7 * x8))
    (ex11a : x10 < u2 → x11 = x9)
    (ex11b : u2 ≤ x10 → x11 = x7)
    (ex12 : x12 = (s0 - u1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = ((273:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = ((300:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x14 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x14 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u0 ≤ x15 + ((0:ℕ):ℝ)/2^0)
    (g4 : x14 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x15 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((81:ℤ):ℝ)/((1:ℕ):ℝ))
    : x13 ≤ y0 := by
  rcases lt_or_ge x10 u2 with c0 | c0
  · have h0 : (0:ℝ) ≤ -273 + s0 := by linear_combination g0 - ex14
    have h2 : (0:ℝ) ≤ -273 + u0 := by linear_combination g2 - ex14
    have h3 : (0:ℝ) ≤ 300 - u0 := by linear_combination g3 + ex15
    have h4 : (0:ℝ) ≤ -273 + u1 := by linear_combination g4 - ex14
    have h5 : (0:ℝ) ≤ 300 - u1 := by linear_combination g5 + ex15
    have h9 : x9 = -2*s0 + 2*u0 := by linear_combination ex9 + (x8)*ex7 + (-s0 + u0)*ex8
    have h10 : x11 = -2*s0 + 2*u0 := by linear_combination (ex11a c0) + h9
    have h11 : x13 = -3*s0 + 2*u0 + u1 := by linear_combination ex13 + h10 - ex12
    have h12 : (0:ℝ) < u0 := by linear_combination h2
    have h13 : (0:ℝ) < s0 := by linear_combination h0
    have h14 : (0:ℝ) < u1 := by linear_combination h4
    have h15 : (0:ℝ) ≤ 81 + 3*s0 - 2*u0 - u1 := by linear_combination 27/100*h3 + 173/27300*(mul_nonneg h12.le h0) + 173/27300*(mul_nonneg h13.le h3) + 1/273*(mul_nonneg h13.le h5) + 1/273*(mul_nonneg h14.le h0)
    have h16 : x13 ≤ y0 := by linear_combination h15 + h11 - ey0
    exact h16
  · have h0 : (0:ℝ) ≤ -273 + s0 := by linear_combination g0 - ex14
    have h2 : (0:ℝ) ≤ -273 + u0 := by linear_combination g2 - ex14
    have h3 : (0:ℝ) ≤ 300 - u0 := by linear_combination g3 + ex15
    have h4 : (0:ℝ) ≤ -273 + u1 := by linear_combination g4 - ex14
    have h5 : (0:ℝ) ≤ 300 - u1 := by linear_combination g5 + ex15
    have h9 : x11 = -s0 + u0 := by linear_combination (ex11b c0) + ex7
    have h10 : x13 = -2*s0 + u0 + u1 := by linear_combination ex13 + h9 - ex12
    have h11 : (0:ℝ) < u0 := by linear_combination h2
    have h12 : (0:ℝ) < s0 := by linear_combination h0
    have h13 : (0:ℝ) < u1 := by linear_combination h4
    have h14 : (0:ℝ) ≤ 81 + 2*s0 - u0 - u1 := by linear_combination 27/100*h3 + 9/91*h12 + 73/27300*(mul_nonneg h11.le h0) + 73/27300*(mul_nonneg h12.le h3) + 1/273*(mul_nonneg h12.le h5) + 1/273*(mul_nonneg h13.le h0)
    have h15 : x13 ≤ y0 := by linear_combination h14 + h10 - ey0
    exact h15

/-- net flux upper bound -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (81:ℝ)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (81:ℝ) (Graph.row wf s u 0 7 (.bin .sub 4 0) rfl rfl) (Graph.row wf s u 1 8 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 7 8) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 11 (.ite .gt 6 10 9 7) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 11 (.ite .gt 6 10 9 7) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 12 (.bin .sub 0 5) rfl rfl) (Graph.row wf s u 6 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 7 14 (.lit 0x4071100000000000 (273) 1) rfl rfl) (Graph.row wf s u 8 15 (.lit 0x4072c00000000000 (300) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 14⟩ rfl) (h.get 2 ⟨.ge, 4, 14⟩ rfl) (h.get 3 ⟨.le, 4, 15⟩ rfl) (h.get 4 ⟨.ge, 5, 14⟩ rfl) (h.get 5 ⟨.le, 5, 15⟩ rfl) (by norm_num)

theorem core8 (s0 u0 u1 u2 x7 x8 x9 x10 x11 x12 x13 x14 x15 y0 : ℝ)
    (ex7 : x7 = (u0 - s0))
    (ex8 : x8 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x7 * x8))
    (ex11a : x10 < u2 → x11 = x9)
    (ex11b : u2 ≤ x10 → x11 = x7)
    (ex12 : x12 = (s0 - u1))
    (ex13 : x13 = (x11 - x12))
    (ex14 : x14 = ((273:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = ((300:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x14 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x15 + ((0:ℕ):ℝ)/2^0)
    (g2 : x14 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x14 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-81:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x13 := by
  rcases lt_or_ge x10 u2 with c0 | c0
  · have h0 : (0:ℝ) ≤ -273 + s0 := by linear_combination g0 - ex14
    have h1 : (0:ℝ) ≤ 300 - s0 := by linear_combination g1 + ex15
    have h2 : (0:ℝ) ≤ -273 + u0 := by linear_combination g2 - ex14
    have h4 : (0:ℝ) ≤ -273 + u1 := by linear_combination g4 - ex14
    have h9 : x9 = -2*s0 + 2*u0 := by linear_combination ex9 + (x8)*ex7 + (-s0 + u0)*ex8
    have h10 : x11 = -2*s0 + 2*u0 := by linear_combination (ex11a c0) + h9
    have h11 : x13 = -3*s0 + 2*u0 + u1 := by linear_combination ex13 + h10 - ex12
    have h12 : (0:ℝ) < u0 := by linear_combination h2
    have h13 : (0:ℝ) < s0 := by linear_combination h0
    have h14 : (0:ℝ) < u1 := by linear_combination h4
    have h15 : (0:ℝ) ≤ 81 - 3*s0 + 2*u0 + u1 := by linear_combination 27/100*h1 + 1/150*(mul_nonneg h12.le h1) + 1/150*(mul_nonneg h13.le h2) + 1/300*(mul_nonneg h13.le h4) + 1/300*(mul_nonneg h14.le h1)
    have h16 : y0 ≤ x13 := by linear_combination h15 + ey0 - h11
    exact h16
  · have h0 : (0:ℝ) ≤ -273 + s0 := by linear_combination g0 - ex14
    have h1 : (0:ℝ) ≤ 300 - s0 := by linear_combination g1 + ex15
    have h2 : (0:ℝ) ≤ -273 + u0 := by linear_combination g2 - ex14
    have h4 : (0:ℝ) ≤ -273 + u1 := by linear_combination g4 - ex14
    have h9 : x11 = -s0 + u0 := by linear_combination (ex11b c0) + ex7
    have h10 : x13 = -2*s0 + u0 + u1 := by linear_combination ex13 + h9 - ex12
    have h11 : (0:ℝ) < u0 := by linear_combination h2
    have h12 : (0:ℝ) < s0 := by linear_combination h0
    have h13 : (0:ℝ) < u1 := by linear_combination h4
    have h14 : (0:ℝ) ≤ 81 - 2*s0 + u0 + u1 := by linear_combination 27/100*h1 + 9/91*h11 + 41/13650*(mul_nonneg h11.le h1) + 41/13650*(mul_nonneg h12.le h2) + 1/300*(mul_nonneg h12.le h4) + 1/300*(mul_nonneg h13.le h1)
    have h15 : y0 ≤ x13 := by linear_combination h14 + ey0 - h10
    exact h15

/-- net flux lower bound -/
def Fact8 (s u n : Nat → ℝ) : Prop := (-81:ℝ) ≤ (n 1)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  exact core8 (g.valR s u 0) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (-81:ℝ) (Graph.row wf s u 0 7 (.bin .sub 4 0) rfl rfl) (Graph.row wf s u 1 8 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 2 9 (.bin .mul 7 8) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 11 (.ite .gt 6 10 9 7) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 11 (.ite .gt 6 10 9 7) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 12 (.bin .sub 0 5) rfl rfl) (Graph.row wf s u 6 13 (.bin .sub 11 12) rfl rfl) (Graph.row wf s u 7 14 (.lit 0x4071100000000000 (273) 1) rfl rfl) (Graph.row wf s u 8 15 (.lit 0x4072c00000000000 (300) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 14⟩ rfl) (h.get 1 ⟨.le, 0, 15⟩ rfl) (h.get 2 ⟨.ge, 4, 14⟩ rfl) (h.get 4 ⟨.ge, 5, 14⟩ rfl) (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s) ∧
    Fact8 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 7 10])
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 884737, 65), (2, 884737, 66), (3, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [(4, 0, 0)], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (884737, 65), (884737, 66), (0, 0)], [], 1, [(0, 0), (884737, 65), (884737, 66), (0, 0)], []⟩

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
def stepSource : Source := ⟨4, 3, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .bin .sub 1 0,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 4 5,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 3 7 6 4,
    .bin .sub 0 2,
    .bin .sub 8 9,
    .lit 0x4071100000000000 (273) 1,
    .lit 0x4072c00000000000 (300) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [0, 10, 8, 7], [⟨.ge, 0, 11⟩, ⟨.le, 0, 12⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩, ⟨.ge, 3, 7⟩, ⟨.le, 3, 13⟩]⟩
def stepIds : List Nat := [0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
