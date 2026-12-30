import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 5, [
    .bin .mul 3 4,
    .bin .add 2 7,
    .bin .sub 6 8,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 9 10 8 6,
    .bin .sub 11 5,
    .ite .gt 12 10 11 5,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 6 5,
    .bin .sub 2 5,
    .bin .sub 6 2],
  [2, 13], [⟨.ge, 2, 14⟩, ⟨.le, 2, 15⟩, ⟨.ge, 3, 10⟩, ⟨.le, 3, 15⟩, ⟨.ge, 4, 14⟩, ⟨.le, 4, 15⟩, ⟨.ge, 5, 14⟩, ⟨.le, 5, 15⟩, ⟨.ge, 6, 14⟩, ⟨.le, 6, 15⟩, ⟨.ge, 16, 10⟩, ⟨.ge, 17, 10⟩, ⟨.ge, 18, 10⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 79, 75, 31, [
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
    .ldF 73 7 0,
    .ldF 74 7 8,
    .cvta 11 2,
    .madw 13 1 40 11,
    .ldF 9 13 0,
    .ldF 10 13 8,
    .ldF 11 13 16,
    .ldF 12 13 24,
    .ldF 13 13 32,
    .bin .mul 14 10 11,
    .bin .add 17 9 14,
    .bin .sub 20 13 17,
    .immF 70 0,
    .sel .gt 23 20 70 17 13,
    .bin .sub 28 23 12,
    .sel .gt 31 28 70 23 12,
    .bin .sub 36 13 12,
    .bin .sub 39 9 12,
    .bin .sub 42 13 9,
    .immF 62 13835058055282163712,
    .bit .ge 15 9 62,
    .imm32 78 1,
    .and32 16 78 15,
    .immF 64 4611686018427387904,
    .bit .le 19 9 64,
    .and32 20 16 19,
    .bit .ge 23 10 70,
    .and32 24 20 23,
    .bit .le 27 10 64,
    .and32 28 24 27,
    .bit .ge 31 11 62,
    .and32 32 28 31,
    .bit .le 35 11 64,
    .and32 36 32 35,
    .bit .ge 39 12 62,
    .and32 40 36 39,
    .bit .le 43 12 64,
    .and32 44 40 43,
    .bit .ge 47 13 62,
    .and32 48 44 47,
    .bit .le 51 13 64,
    .and32 52 48 51,
    .bit .ge 55 36 70,
    .and32 56 52 55,
    .bit .ge 59 39 70,
    .and32 60 56 59,
    .bit .ge 63 42 70,
    .and32 64 60 63,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 78 1,
    .imm32 76 0], .next⟩,
  ⟨some 3, true, [
    .and32 78 78 64,
    .add32 76 76 1,
    .setpR .lt 3 76 8,
    .movF 73 9,
    .movF 74 31], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 20 3,
    .madw 22 1 16 20,
    .cvta 24 4,
    .madw 26 1 4 24,
    .stF 22 0 73,
    .stF 22 8 74,
    .st32 26 0 78], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 16, 17, 18, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(9, (.val 2)), (31, (.val 13))], [(78, (.flg true 0)), (64, (.flg false 8191)), (76, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(73, (.val 0)), (74, (.val 1))], [(1, .env), (78, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 70), (524289, 70), (524289, 70)]

theorem core0 (u0 n0 : ℝ)
    (en0 : n0 = u0)
    : n0 = u0 := by
  have h2 : n0 = u0 := by linear_combination en0
  exact h2

/-- seed copies mean -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = (u 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 2 rfl rfl)]
  exact core0 (g.valR s u 2) _ rfl

theorem core1 (u0 u1 u2 u4 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ey0 : y0 = (u1 * u2))
    (ey1 : y1 = (u0 + y0))
    (ey2 : y2 = (u4 - y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4a : y3 < y2 → y4 = y1)
    (ey4b : y2 ≤ y3 → y4 = u4)
    (ey5 : y5 = (u4 - y4))
    (ey6 : y6 = (max y2 y3))
    : y5 = y6 := by
  rcases lt_or_ge y2 y3 with c0 | c0
  · have h11 : y5 = 0 := by linear_combination ey5 - (ey4b c0.le)
    have h12 : y6 = 0 := by linear_combination (max_no ey6 c0.le) + ey3
    have h13 : y5 = y6 := by linear_combination h11 - h12
    exact h13
  · rcases lt_or_ge y3 y2 with c1 | c1
    · have h8 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
      have h9 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h8
      have h12 : y4 = u0 + u1*u2 := by linear_combination (ey4a c1) + h8
      have h13 : y5 = -u0 - u1*u2 + u4 := by linear_combination ey5 - h12
      have h14 : y6 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey6 c0) + h9
      have h15 : y5 = y6 := by linear_combination h13 - h14
      exact h15
    · have h12 : y5 = 0 := by linear_combination ey5 - (ey4b c1)
      have h13 : y6 = 0 := by linear_combination (max_no ey6 c1) + ey3
      have h14 : y5 = y6 := by linear_combination h12 - h13
      exact h14

/-- headroom after upper clipping -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((u 4) - (if (0:ℝ) < ((u 4) - ((u 0) + ((u 1) * (u 2)))) then ((u 0) + ((u 1) * (u 2))) else (u 4))) = (max ((u 4) - ((u 0) + ((u 1) * (u 2)))) (0:ℝ))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 4 6 rfl rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl)]
  exact core1 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 6) _ _ _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 6) - ((g.valR s u 2) + ((g.valR s u 3) * (g.valR s u 4)))) then ((g.valR s u 2) + ((g.valR s u 3) * (g.valR s u 4))) else (g.valR s u 6)) _ _ rfl rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core2 (u0 u1 u2 u3 u4 x7 x8 x9 x10 x11 x12 x13 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex7 : x7 = (u1 * u2))
    (ex8 : x8 = (u0 + x7))
    (ex9 : x9 = (u4 - x8))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x10 < x9 → x11 = x8)
    (ex11b : x9 ≤ x10 → x11 = u4)
    (ex12 : x12 = (x11 - u3))
    (ex13a : x10 < x12 → x13 = x11)
    (ex13b : x12 ≤ x10 → x13 = u3)
    (ey0 : y0 = (u1 * u2))
    (ey1 : y1 = (u0 + y0))
    (ey2 : y2 = (u4 - y1))
    (ey3 : y3 = (u4 - u3))
    (ey4 : y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (max y2 y4))
    (ey6 : y6 = (y3 - y5))
    (ey7 : y7 = (max y6 y4))
    (ey8 : y8 = (u3 + y7))
    : x13 = y8 := by
  rcases lt_or_ge y2 y4 with c0 | c0
  · rcases lt_or_ge y6 y4 with c1 | c1
    · rcases lt_or_ge x10 x9 with c2 | c2
      · have h10 : x8 = u0 + u1*u2 := by linear_combination ex8 + ex7
        have h11 : x9 = -u0 - u1*u2 + u4 := by linear_combination ex9 - h10
        have h12 : (0:ℝ) < -u0 - u1*u2 + u4 := by linear_combination c2 - ex10 + h11
        have h15 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
        have h16 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h15
        have h17 : (0:ℝ) < u0 + u1*u2 - u4 := by linear_combination c0 - h16 + ey4
        exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h12 + 1/2*h17)).elim
      · rcases lt_or_ge x10 x12 with c3 | c3
        · have h13 : x12 = -u3 + u4 := by linear_combination ex12 + (ex11b c2)
          have h14 : (0:ℝ) < -u3 + u4 := by linear_combination c3 - ex10 + h13
          have h18 : y5 = 0 := by linear_combination (max_no ey5 c0.le) + ey4
          have h19 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h18
          have h20 : (0:ℝ) < u3 - u4 := by linear_combination c1 - h19 + ey4
          exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h14 + 1/2*h20)).elim
        · have h21 : y7 = 0 := by linear_combination (max_no ey7 c1.le) + ey4
          have h22 : y8 = u3 := by linear_combination ey8 + h21
          have h23 : x13 = y8 := by linear_combination (ex13b c3) - h22
          exact h23
    · rcases lt_or_ge x10 x9 with c2 | c2
      · have h10 : x8 = u0 + u1*u2 := by linear_combination ex8 + ex7
        have h11 : x9 = -u0 - u1*u2 + u4 := by linear_combination ex9 - h10
        have h12 : (0:ℝ) < -u0 - u1*u2 + u4 := by linear_combination c2 - ex10 + h11
        have h15 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
        have h16 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h15
        have h17 : (0:ℝ) < u0 + u1*u2 - u4 := by linear_combination c0 - h16 + ey4
        exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h12 + 1/2*h17)).elim
      · rcases lt_or_ge x10 x12 with c3 | c3
        · have h18 : y5 = 0 := by linear_combination (max_no ey5 c0.le) + ey4
          have h19 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h18
          have h21 : x13 = u4 := by linear_combination (ex13a c3) + (ex11b c2)
          have h22 : y7 = -u3 + u4 := by linear_combination (max_yes ey7 c1) + h19
          have h23 : y8 = u4 := by linear_combination ey8 + h22
          have h24 : x13 = y8 := by linear_combination h21 - h23
          exact h24
        · have h13 : x12 = -u3 + u4 := by linear_combination ex12 + (ex11b c2)
          have h14 : (0:ℝ) ≤ u3 - u4 := by linear_combination c3 - h13 + ex10
          have h18 : y5 = 0 := by linear_combination (max_no ey5 c0.le) + ey4
          have h19 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h18
          have h21 : y6 ≤ y4 := by linear_combination h14 + h19 - ey4
          have h22 : y7 = 0 := by linear_combination (max_no ey7 h21) + ey4
          have h23 : y8 = u3 := by linear_combination ey8 + h22
          have h24 : x13 = y8 := by linear_combination (ex13b c3) - h23
          exact h24
  · rcases lt_or_ge y6 y4 with c1 | c1
    · rcases lt_or_ge x10 x9 with c2 | c2
      · rcases lt_or_ge x10 x12 with c3 | c3
        · have h10 : x8 = u0 + u1*u2 := by linear_combination ex8 + ex7
          have h13 : x11 = u0 + u1*u2 := by linear_combination (ex11a c2) + h10
          have h14 : x12 = u0 + u1*u2 - u3 := by linear_combination ex12 + h13
          have h15 : (0:ℝ) < u0 + u1*u2 - u3 := by linear_combination c3 - ex10 + h14
          have h16 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h17 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h16
          have h19 : y5 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey5 c0) + h17
          have h20 : y6 = u0 + u1*u2 - u3 := by linear_combination ey6 + ey3 - h19
          have h21 : (0:ℝ) < -u0 - u1*u2 + u3 := by linear_combination c1 - h20 + ey4
          exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h15 + 1/2*h21)).elim
        · have h22 : y7 = 0 := by linear_combination (max_no ey7 c1.le) + ey4
          have h23 : y8 = u3 := by linear_combination ey8 + h22
          have h24 : x13 = y8 := by linear_combination (ex13b c3) - h23
          exact h24
      · rcases lt_or_ge x10 x12 with c3 | c3
        · have h10 : x8 = u0 + u1*u2 := by linear_combination ex8 + ex7
          have h11 : x9 = -u0 - u1*u2 + u4 := by linear_combination ex9 - h10
          have h12 : (0:ℝ) ≤ u0 + u1*u2 - u4 := by linear_combination c2 - h11 + ex10
          have h13 : x12 = -u3 + u4 := by linear_combination ex12 + (ex11b c2)
          have h14 : (0:ℝ) < -u3 + u4 := by linear_combination c3 - ex10 + h13
          have h15 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h16 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h15
          have h18 : y2 ≤ y4 := by linear_combination h12 + h16 - ey4
          have h19 : y5 = 0 := by linear_combination (max_no ey5 h18) + ey4
          have h20 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h19
          have h21 : (0:ℝ) < u3 - u4 := by linear_combination c1 - h20 + ey4
          exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h14 + 1/2*h21)).elim
        · have h22 : y7 = 0 := by linear_combination (max_no ey7 c1.le) + ey4
          have h23 : y8 = u3 := by linear_combination ey8 + h22
          have h24 : x13 = y8 := by linear_combination (ex13b c3) - h23
          exact h24
    · rcases lt_or_ge x10 x9 with c2 | c2
      · rcases lt_or_ge x10 x12 with c3 | c3
        · have h10 : x8 = u0 + u1*u2 := by linear_combination ex8 + ex7
          have h13 : x11 = u0 + u1*u2 := by linear_combination (ex11a c2) + h10
          have h16 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h17 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h16
          have h19 : y5 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey5 c0) + h17
          have h20 : y6 = u0 + u1*u2 - u3 := by linear_combination ey6 + ey3 - h19
          have h22 : x13 = u0 + u1*u2 := by linear_combination (ex13a c3) + h13
          have h23 : y7 = u0 + u1*u2 - u3 := by linear_combination (max_yes ey7 c1) + h20
          have h24 : y8 = u0 + u1*u2 := by linear_combination ey8 + h23
          have h25 : x13 = y8 := by linear_combination h22 - h24
          exact h25
        · have h10 : x8 = u0 + u1*u2 := by linear_combination ex8 + ex7
          have h13 : x11 = u0 + u1*u2 := by linear_combination (ex11a c2) + h10
          have h14 : x12 = u0 + u1*u2 - u3 := by linear_combination ex12 + h13
          have h15 : (0:ℝ) ≤ -u0 - u1*u2 + u3 := by linear_combination c3 - h14 + ex10
          have h16 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h17 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h16
          have h19 : y5 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey5 c0) + h17
          have h20 : y6 = u0 + u1*u2 - u3 := by linear_combination ey6 + ey3 - h19
          have h22 : y6 ≤ y4 := by linear_combination h15 + h20 - ey4
          have h23 : y7 = 0 := by linear_combination (max_no ey7 h22) + ey4
          have h24 : y8 = u3 := by linear_combination ey8 + h23
          have h25 : x13 = y8 := by linear_combination (ex13b c3) - h24
          exact h25
      · rcases lt_or_ge x10 x12 with c3 | c3
        · have h10 : x8 = u0 + u1*u2 := by linear_combination ex8 + ex7
          have h11 : x9 = -u0 - u1*u2 + u4 := by linear_combination ex9 - h10
          have h12 : (0:ℝ) ≤ u0 + u1*u2 - u4 := by linear_combination c2 - h11 + ex10
          have h15 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h16 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h15
          have h18 : y2 ≤ y4 := by linear_combination h12 + h16 - ey4
          have h19 : y5 = 0 := by linear_combination (max_no ey5 h18) + ey4
          have h20 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h19
          have h22 : x13 = u4 := by linear_combination (ex13a c3) + (ex11b c2)
          have h23 : y7 = -u3 + u4 := by linear_combination (max_yes ey7 c1) + h20
          have h24 : y8 = u4 := by linear_combination ey8 + h23
          have h25 : x13 = y8 := by linear_combination h22 - h24
          exact h25
        · have h10 : x8 = u0 + u1*u2 := by linear_combination ex8 + ex7
          have h11 : x9 = -u0 - u1*u2 + u4 := by linear_combination ex9 - h10
          have h12 : (0:ℝ) ≤ u0 + u1*u2 - u4 := by linear_combination c2 - h11 + ex10
          have h13 : x12 = -u3 + u4 := by linear_combination ex12 + (ex11b c2)
          have h14 : (0:ℝ) ≤ u3 - u4 := by linear_combination c3 - h13 + ex10
          have h15 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h16 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h15
          have h18 : y2 ≤ y4 := by linear_combination h12 + h16 - ey4
          have h19 : y5 = 0 := by linear_combination (max_no ey5 h18) + ey4
          have h20 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h19
          have h22 : y6 ≤ y4 := by linear_combination h14 + h20 - ey4
          have h23 : y7 = 0 := by linear_combination (max_no ey7 h22) + ey4
          have h24 : y8 = u3 := by linear_combination ey8 + h23
          have h25 : x13 = y8 := by linear_combination (ex13b c3) - h24
          exact h25

/-- draw from available width -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 1) = ((u 3) + (max (((u 4) - (u 3)) - (max ((u 4) - ((u 0) + ((u 1) * (u 2)))) (0:ℝ))) (0:ℝ)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 3 5 rfl rfl), ← (Graph.input wf s u 4 6 rfl rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl)]
  exact core2 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) _ _ _ _ (0:ℝ) _ _ _ _ (Graph.row wf s u 0 7 (.bin .mul 3 4) rfl rfl) (Graph.row wf s u 1 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s u 2 9 (.bin .sub 6 8) rfl rfl) (Graph.row wf s u 3 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 11 (.ite .gt 9 10 8 6) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 11 (.ite .gt 9 10 8 6) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 12 (.bin .sub 11 5) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 13 (.ite .gt 12 10 11 5) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 13 (.ite .gt 12 10 11 5) rfl rfl) (not_lt.2 h)) rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core3 (u0 u1 u2 u3 u4 x7 x8 x9 x10 x11 x12 x13 : ℝ)
    (ex7 : x7 = (u1 * u2))
    (ex8 : x8 = (u0 + x7))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x10 < x9 → x11 = x8)
    (ex11b : x9 ≤ x10 → x11 = u4)
    (ex12 : x12 = (x11 - u3))
    (ex13a : x10 < x12 → x13 = x11)
    (ex13b : x12 ≤ x10 → x13 = u3)
    : u3 ≤ x13 := by
  rcases lt_or_ge x10 x9 with c0 | c0
  · rcases lt_or_ge x10 x12 with c1 | c1
    · have h10 : x8 = u0 + u1*u2 := by linear_combination ex8 + ex7
      have h13 : x11 = u0 + u1*u2 := by linear_combination (ex11a c0) + h10
      have h14 : x12 = u0 + u1*u2 - u3 := by linear_combination ex12 + h13
      have h15 : (0:ℝ) < u0 + u1*u2 - u3 := by linear_combination c1 - ex10 + h14
      have h16 : x13 = u0 + u1*u2 := by linear_combination (ex13a c1) + h13
      have h17 : u3 ≤ x13 := by linear_combination h15.le - h16
      exact h17
    · have h16 : (0:ℝ) ≤ 0 := by norm_num
      have h17 : u3 ≤ x13 := by linear_combination h16 - (ex13b c1)
      exact h17
  · rcases lt_or_ge x10 x12 with c1 | c1
    · have h13 : x12 = -u3 + u4 := by linear_combination ex12 + (ex11b c0)
      have h14 : (0:ℝ) < -u3 + u4 := by linear_combination c1 - ex10 + h13
      have h15 : x13 = u4 := by linear_combination (ex13a c1) + (ex11b c0)
      have h16 : u3 ≤ x13 := by linear_combination h14.le - h15
      exact h16
    · have h15 : (0:ℝ) ≤ 0 := by norm_num
      have h16 : u3 ≤ x13 := by linear_combination h15 - (ex13b c1)
      exact h16

/-- draw respects lower bound -/
def Fact3 (s u n : Nat → ℝ) : Prop := (u 3) ≤ (n 1)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 3 5 rfl rfl)]
  exact core3 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (Graph.row wf s u 0 7 (.bin .mul 3 4) rfl rfl) (Graph.row wf s u 1 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s u 3 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 11 (.ite .gt 9 10 8 6) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 11 (.ite .gt 9 10 8 6) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 12 (.bin .sub 11 5) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 13 (.ite .gt 12 10 11 5) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 13 (.ite .gt 12 10 11 5) rfl rfl) (not_lt.2 h))

theorem core4 (u0 u1 u2 u3 u4 x7 x8 x9 x10 x11 x12 x13 y0 y1 y2 y3 : ℝ)
    (ex7 : x7 = (u1 * u2))
    (ex8 : x8 = (u0 + x7))
    (ex9 : x9 = (u4 - x8))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x10 < x9 → x11 = x8)
    (ex11b : x9 ≤ x10 → x11 = u4)
    (ex12 : x12 = (x11 - u3))
    (ex13a : x10 < x12 → x13 = x11)
    (ex13b : x12 ≤ x10 → x13 = u3)
    (ey0 : y0 = (x13 - u3))
    (ey1 : y1 = (u4 - u3))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (max y1 y2))
    : y0 ≤ y3 := by
  rcases lt_or_ge y1 y2 with c0 | c0
  · rcases lt_or_ge x10 x9 with c1 | c1
    · rcases lt_or_ge x10 x12 with c2 | c2
      · have h10 : x8 = u0 + u1*u2 := by linear_combination ex8 + ex7
        have h11 : x9 = -u0 - u1*u2 + u4 := by linear_combination ex9 - h10
        have h12 : (0:ℝ) < -u0 - u1*u2 + u4 := by linear_combination c1 - ex10 + h11
        have h13 : x11 = u0 + u1*u2 := by linear_combination (ex11a c1) + h10
        have h14 : x12 = u0 + u1*u2 - u3 := by linear_combination ex12 + h13
        have h15 : (0:ℝ) < u0 + u1*u2 - u3 := by linear_combination c2 - ex10 + h14
        have h16 : (0:ℝ) < u3 - u4 := by linear_combination c0 - ey1 + ey2
        exact (lt_irrefl (0:ℝ) (by linear_combination 1/3*h12 + 1/3*h15 + 1/3*h16)).elim
      · have h17 : y0 = 0 := by linear_combination ey0 + (ex13b c2)
        have h18 : y3 = 0 := by linear_combination (max_no ey3 c0.le) + ey2
        have h19 : (0:ℝ) ≤ 0 := by norm_num
        have h20 : y0 ≤ y3 := by linear_combination h19 + h17 - h18
        exact h20
    · rcases lt_or_ge x10 x12 with c2 | c2
      · have h13 : x12 = -u3 + u4 := by linear_combination ex12 + (ex11b c1)
        have h14 : (0:ℝ) < -u3 + u4 := by linear_combination c2 - ex10 + h13
        have h15 : (0:ℝ) < u3 - u4 := by linear_combination c0 - ey1 + ey2
        exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h14 + 1/2*h15)).elim
      · have h16 : y0 = 0 := by linear_combination ey0 + (ex13b c2)
        have h17 : y3 = 0 := by linear_combination (max_no ey3 c0.le) + ey2
        have h18 : (0:ℝ) ≤ 0 := by norm_num
        have h19 : y0 ≤ y3 := by linear_combination h18 + h16 - h17
        exact h19
  · rcases lt_or_ge x10 x9 with c1 | c1
    · rcases lt_or_ge x10 x12 with c2 | c2
      · have h10 : x8 = u0 + u1*u2 := by linear_combination ex8 + ex7
        have h11 : x9 = -u0 - u1*u2 + u4 := by linear_combination ex9 - h10
        have h12 : (0:ℝ) < -u0 - u1*u2 + u4 := by linear_combination c1 - ex10 + h11
        have h13 : x11 = u0 + u1*u2 := by linear_combination (ex11a c1) + h10
        have h17 : x13 = u0 + u1*u2 := by linear_combination (ex13a c2) + h13
        have h18 : y0 = u0 + u1*u2 - u3 := by linear_combination ey0 + h17
        have h19 : y3 = -u3 + u4 := by linear_combination (max_yes ey3 c0) + ey1
        have h20 : y0 ≤ y3 := by linear_combination h12.le + h18 - h19
        exact h20
      · have h16 : (0:ℝ) ≤ -u3 + u4 := by linear_combination c0 - ey2 + ey1
        have h17 : y0 = 0 := by linear_combination ey0 + (ex13b c2)
        have h18 : y3 = -u3 + u4 := by linear_combination (max_yes ey3 c0) + ey1
        have h19 : y0 ≤ y3 := by linear_combination h16 + h17 - h18
        exact h19
    · rcases lt_or_ge x10 x12 with c2 | c2
      · have h16 : x13 = u4 := by linear_combination (ex13a c2) + (ex11b c1)
        have h17 : y0 = -u3 + u4 := by linear_combination ey0 + h16
        have h18 : y3 = -u3 + u4 := by linear_combination (max_yes ey3 c0) + ey1
        have h19 : (0:ℝ) ≤ 0 := by norm_num
        have h20 : y0 ≤ y3 := by linear_combination h19 + h17 - h18
        exact h20
      · have h13 : x12 = -u3 + u4 := by linear_combination ex12 + (ex11b c1)
        have h14 : (0:ℝ) ≤ u3 - u4 := by linear_combination c2 - h13 + ex10
        have h16 : y1 ≤ y2 := by linear_combination h14 + ey1 - ey2
        have h17 : y0 = 0 := by linear_combination ey0 + (ex13b c2)
        have h18 : y3 = 0 := by linear_combination (max_no ey3 h16) + ey2
        have h19 : (0:ℝ) ≤ 0 := by norm_num
        have h20 : y0 ≤ y3 := by linear_combination h19 + h17 - h18
        exact h20

/-- draw respects upper bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 1) - (u 3)) ≤ (max ((u 4) - (u 3)) (0:ℝ))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 3 5 rfl rfl), ← (Graph.input wf s u 4 6 rfl rfl)]
  exact core4 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) _ _ (0:ℝ) _ (Graph.row wf s u 0 7 (.bin .mul 3 4) rfl rfl) (Graph.row wf s u 1 8 (.bin .add 2 7) rfl rfl) (Graph.row wf s u 2 9 (.bin .sub 6 8) rfl rfl) (Graph.row wf s u 3 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 11 (.ite .gt 9 10 8 6) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 11 (.ite .gt 9 10 8 6) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 12 (.bin .sub 11 5) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 13 (.ite .gt 12 10 11 5) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 13 (.ite .gt 12 10 11 5) rfl rfl) (not_lt.2 h)) rfl rfl (by norm_num) rfl

theorem core5 (u0 u1 u2 u3 u4 U0 U1 U2 U3 U4 y0 y1 y2 y3 y4 y5 y6 y7 y8 Y0 Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 : ℝ)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (ey0 : y0 = (u1 * u2))
    (ey1 : y1 = (u0 + y0))
    (ey2 : y2 = (u4 - y1))
    (ey3 : y3 = (u4 - u3))
    (ey4 : y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (max y2 y4))
    (ey6 : y6 = (y3 - y5))
    (ey7 : y7 = (max y6 y4))
    (ey8 : y8 = (u3 + y7))
    (eY0 : Y0 = (U1 * U2))
    (eY1 : Y1 = (U0 + Y0))
    (eY2 : Y2 = (U4 - Y1))
    (eY3 : Y3 = (U4 - U3))
    (eY4 : Y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eY5 : Y5 = (max Y2 Y4))
    (eY6 : Y6 = (Y3 - Y5))
    (eY7 : Y7 = (max Y6 Y4))
    (eY8 : Y8 = (U3 + Y7))
    (hl : u0 ≤ U0)
    : y8 ≤ Y8 := by
  rcases lt_or_ge Y2 Y4 with c0 | c0
  · rcases lt_or_ge Y6 Y4 with c1 | c1
    · rcases lt_or_ge y2 y4 with c2 | c2
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h26 : y7 = 0 := by linear_combination (max_no ey7 c3.le) + ey4
          have h27 : y8 = u3 := by linear_combination ey8 + h26
          have h28 : Y7 = 0 := by linear_combination (max_no eY7 c1.le) + eY4
          have h29 : Y8 = u3 := by linear_combination eY8 + eU3 + h28
          have h30 : (0:ℝ) ≤ 0 := by norm_num
          have h31 : y8 ≤ Y8 := by linear_combination h30 + h27 - h29
          exact h31
        · have h16 : y5 = 0 := by linear_combination (max_no ey5 c2.le) + ey4
          have h17 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h16
          have h18 : (0:ℝ) ≤ -u3 + u4 := by linear_combination c3 - ey4 + h17
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) < u3 - u4 := by linear_combination c1 - h25 + eY4
          exact (lt_irrefl (0:ℝ) (by linear_combination h18 + h26)).elim
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h27 : y7 = 0 := by linear_combination (max_no ey7 c3.le) + ey4
          have h28 : y8 = u3 := by linear_combination ey8 + h27
          have h29 : Y7 = 0 := by linear_combination (max_no eY7 c1.le) + eY4
          have h30 : Y8 = u3 := by linear_combination eY8 + eU3 + h29
          have h31 : (0:ℝ) ≤ 0 := by norm_num
          have h32 : y8 ≤ Y8 := by linear_combination h31 + h28 - h30
          exact h32
        · have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
          have h15 : (0:ℝ) ≤ -u0 - u1*u2 + u4 := by linear_combination c2 - ey4 + h14
          have h16 : y5 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey5 c2) + h14
          have h17 : y6 = u0 + u1*u2 - u3 := by linear_combination ey6 + ey3 - h16
          have h18 : (0:ℝ) ≤ u0 + u1*u2 - u3 := by linear_combination c3 - ey4 + h17
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) < u3 - u4 := by linear_combination c1 - h25 + eY4
          exact (lt_irrefl (0:ℝ) (by linear_combination h15 + h18 + h26)).elim
    · rcases lt_or_ge y2 y4 with c2 | c2
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h16 : y5 = 0 := by linear_combination (max_no ey5 c2.le) + ey4
          have h17 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h16
          have h18 : (0:ℝ) < u3 - u4 := by linear_combination c3 - h17 + ey4
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) ≤ -u3 + u4 := by linear_combination c1 - eY4 + h25
          exact (lt_irrefl (0:ℝ) (by linear_combination h18 + h26)).elim
        · have h16 : y5 = 0 := by linear_combination (max_no ey5 c2.le) + ey4
          have h17 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h16
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h26 : y7 = -u3 + u4 := by linear_combination (max_yes ey7 c3) + h17
          have h27 : y8 = u4 := by linear_combination ey8 + h26
          have h28 : Y7 = -u3 + u4 := by linear_combination (max_yes eY7 c1) + h25
          have h29 : Y8 = u4 := by linear_combination eY8 + eU3 + h28
          have h30 : (0:ℝ) ≤ 0 := by norm_num
          have h31 : y8 ≤ Y8 := by linear_combination h30 + h27 - h29
          exact h31
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) ≤ -u3 + u4 := by linear_combination c1 - eY4 + h25
          have h27 : y7 = 0 := by linear_combination (max_no ey7 c3.le) + ey4
          have h28 : y8 = u3 := by linear_combination ey8 + h27
          have h29 : Y7 = -u3 + u4 := by linear_combination (max_yes eY7 c1) + h25
          have h30 : Y8 = u4 := by linear_combination eY8 + eU3 + h29
          have h31 : y8 ≤ Y8 := by linear_combination h26 + h28 - h30
          exact h31
        · have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
          have h15 : (0:ℝ) ≤ -u0 - u1*u2 + u4 := by linear_combination c2 - ey4 + h14
          have h16 : y5 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey5 c2) + h14
          have h17 : y6 = u0 + u1*u2 - u3 := by linear_combination ey6 + ey3 - h16
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h27 : y7 = u0 + u1*u2 - u3 := by linear_combination (max_yes ey7 c3) + h17
          have h28 : y8 = u0 + u1*u2 := by linear_combination ey8 + h27
          have h29 : Y7 = -u3 + u4 := by linear_combination (max_yes eY7 c1) + h25
          have h30 : Y8 = u4 := by linear_combination eY8 + eU3 + h29
          have h31 : y8 ≤ Y8 := by linear_combination h15 + h28 - h30
          exact h31
  · rcases lt_or_ge Y6 Y4 with c1 | c1
    · rcases lt_or_ge y2 y4 with c2 | c2
      · have h12 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
        have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
        have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
        have h15 : (0:ℝ) < u0 + u1*u2 - u4 := by linear_combination c2 - h14 + ey4
        have h18 : Y0 = u1*u2 := by linear_combination eY0 + (U2)*eU1 + (u1)*eU2
        have h19 : Y1 = U0 + u1*u2 := by linear_combination eY1 + h18
        have h20 : Y2 = -U0 - u1*u2 + u4 := by linear_combination eY2 + eU4 - h19
        have h21 : (0:ℝ) ≤ -U0 - u1*u2 + u4 := by linear_combination c0 - eY4 + h20
        exact (lt_irrefl (0:ℝ) (by linear_combination h12 + h15 + h21)).elim
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h27 : y7 = 0 := by linear_combination (max_no ey7 c3.le) + ey4
          have h28 : y8 = u3 := by linear_combination ey8 + h27
          have h29 : Y7 = 0 := by linear_combination (max_no eY7 c1.le) + eY4
          have h30 : Y8 = u3 := by linear_combination eY8 + eU3 + h29
          have h31 : (0:ℝ) ≤ 0 := by norm_num
          have h32 : y8 ≤ Y8 := by linear_combination h31 + h28 - h30
          exact h32
        · have h12 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
          have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
          have h16 : y5 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey5 c2) + h14
          have h17 : y6 = u0 + u1*u2 - u3 := by linear_combination ey6 + ey3 - h16
          have h18 : (0:ℝ) ≤ u0 + u1*u2 - u3 := by linear_combination c3 - ey4 + h17
          have h19 : Y0 = u1*u2 := by linear_combination eY0 + (U2)*eU1 + (u1)*eU2
          have h20 : Y1 = U0 + u1*u2 := by linear_combination eY1 + h19
          have h21 : Y2 = -U0 - u1*u2 + u4 := by linear_combination eY2 + eU4 - h20
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = -U0 - u1*u2 + u4 := by linear_combination (max_yes eY5 c0) + h21
          have h25 : Y6 = U0 + u1*u2 - u3 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) < -U0 - u1*u2 + u3 := by linear_combination c1 - h25 + eY4
          exact (lt_irrefl (0:ℝ) (by linear_combination h12 + h18 + h26)).elim
    · rcases lt_or_ge y2 y4 with c2 | c2
      · have h12 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
        have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
        have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
        have h15 : (0:ℝ) < u0 + u1*u2 - u4 := by linear_combination c2 - h14 + ey4
        have h18 : Y0 = u1*u2 := by linear_combination eY0 + (U2)*eU1 + (u1)*eU2
        have h19 : Y1 = U0 + u1*u2 := by linear_combination eY1 + h18
        have h20 : Y2 = -U0 - u1*u2 + u4 := by linear_combination eY2 + eU4 - h19
        have h21 : (0:ℝ) ≤ -U0 - u1*u2 + u4 := by linear_combination c0 - eY4 + h20
        exact (lt_irrefl (0:ℝ) (by linear_combination h12 + h15 + h21)).elim
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h19 : Y0 = u1*u2 := by linear_combination eY0 + (U2)*eU1 + (u1)*eU2
          have h20 : Y1 = U0 + u1*u2 := by linear_combination eY1 + h19
          have h21 : Y2 = -U0 - u1*u2 + u4 := by linear_combination eY2 + eU4 - h20
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = -U0 - u1*u2 + u4 := by linear_combination (max_yes eY5 c0) + h21
          have h25 : Y6 = U0 + u1*u2 - u3 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) ≤ U0 + u1*u2 - u3 := by linear_combination c1 - eY4 + h25
          have h27 : y7 = 0 := by linear_combination (max_no ey7 c3.le) + ey4
          have h28 : y8 = u3 := by linear_combination ey8 + h27
          have h29 : Y7 = U0 + u1*u2 - u3 := by linear_combination (max_yes eY7 c1) + h25
          have h30 : Y8 = U0 + u1*u2 := by linear_combination eY8 + eU3 + h29
          have h31 : y8 ≤ Y8 := by linear_combination h26 + h28 - h30
          exact h31
        · have h12 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
          have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
          have h16 : y5 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey5 c2) + h14
          have h17 : y6 = u0 + u1*u2 - u3 := by linear_combination ey6 + ey3 - h16
          have h19 : Y0 = u1*u2 := by linear_combination eY0 + (U2)*eU1 + (u1)*eU2
          have h20 : Y1 = U0 + u1*u2 := by linear_combination eY1 + h19
          have h21 : Y2 = -U0 - u1*u2 + u4 := by linear_combination eY2 + eU4 - h20
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = -U0 - u1*u2 + u4 := by linear_combination (max_yes eY5 c0) + h21
          have h25 : Y6 = U0 + u1*u2 - u3 := by linear_combination eY6 + h23 - h24
          have h27 : y7 = u0 + u1*u2 - u3 := by linear_combination (max_yes ey7 c3) + h17
          have h28 : y8 = u0 + u1*u2 := by linear_combination ey8 + h27
          have h29 : Y7 = U0 + u1*u2 - u3 := by linear_combination (max_yes eY7 c1) + h25
          have h30 : Y8 = U0 + u1*u2 := by linear_combination eY8 + eU3 + h29
          have h31 : y8 ≤ Y8 := by linear_combination h12 + h28 - h30
          exact h31

/-- draw grows with mean -/
def Fact5 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → ((u 3) + (max (((u 4) - (u 3)) - (max ((u 4) - ((u 0) + ((u 1) * (u 2)))) (0:ℝ))) (0:ℝ))) ≤ ((u' 3) + (max (((u' 4) - (u' 3)) - (max ((u' 4) - ((u' 0) + ((u' 1) * (u' 2)))) (0:ℝ))) (0:ℝ)))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact5 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact5
  intro hs hu le
  rw [← (Graph.input wf s u 3 5 rfl rfl), ← (Graph.input wf s u 4 6 rfl rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.input wf s' u' 3 5 rfl rfl), ← (Graph.input wf s' u' 4 6 rfl rfl), ← (Graph.input wf s' u' 0 2 rfl rfl), ← (Graph.input wf s' u' 1 3 rfl rfl), ← (Graph.input wf s' u' 2 4 rfl rfl)]
  exact core5 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) _ _ _ _ (0:ℝ) _ _ _ _ _ _ _ _ (0:ℝ) _ _ _ _ ((Graph.input wf s' u' 1 3 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 3 rfl rfl).symm)) ((Graph.input wf s' u' 2 4 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 4 rfl rfl).symm)) ((Graph.input wf s' u' 3 5 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 5 rfl rfl).symm)) ((Graph.input wf s' u' 4 6 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 6 rfl rfl).symm)) rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl ((Graph.input wf s u 0 2 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 2 rfl rfl).symm))

theorem core6 (u0 u1 u2 u3 u4 x10 U0 U1 U2 U3 U4 y0 y1 y2 y3 y4 y5 y6 y7 y8 Y0 Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 : ℝ)
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x10 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (ey0 : y0 = (u1 * u2))
    (ey1 : y1 = (u0 + y0))
    (ey2 : y2 = (u4 - y1))
    (ey3 : y3 = (u4 - u3))
    (ey4 : y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (max y2 y4))
    (ey6 : y6 = (y3 - y5))
    (ey7 : y7 = (max y6 y4))
    (ey8 : y8 = (u3 + y7))
    (eY0 : Y0 = (U1 * U2))
    (eY1 : Y1 = (U0 + Y0))
    (eY2 : Y2 = (U4 - Y1))
    (eY3 : Y3 = (U4 - U3))
    (eY4 : Y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eY5 : Y5 = (max Y2 Y4))
    (eY6 : Y6 = (Y3 - Y5))
    (eY7 : Y7 = (max Y6 Y4))
    (eY8 : Y8 = (U3 + Y7))
    (hl : u2 ≤ U2)
    : y8 ≤ Y8 := by
  rcases lt_or_ge Y2 Y4 with c0 | c0
  · rcases lt_or_ge Y6 Y4 with c1 | c1
    · rcases lt_or_ge y2 y4 with c2 | c2
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h26 : y7 = 0 := by linear_combination (max_no ey7 c3.le) + ey4
          have h27 : y8 = u3 := by linear_combination ey8 + h26
          have h28 : Y7 = 0 := by linear_combination (max_no eY7 c1.le) + eY4
          have h29 : Y8 = u3 := by linear_combination eY8 + eU3 + h28
          have h30 : (0:ℝ) ≤ 0 := by norm_num
          have h31 : y8 ≤ Y8 := by linear_combination h30 + h27 - h29
          exact h31
        · have h16 : y5 = 0 := by linear_combination (max_no ey5 c2.le) + ey4
          have h17 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h16
          have h18 : (0:ℝ) ≤ -u3 + u4 := by linear_combination c3 - ey4 + h17
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) < u3 - u4 := by linear_combination c1 - h25 + eY4
          exact (lt_irrefl (0:ℝ) (by linear_combination h18 + h26)).elim
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h27 : y7 = 0 := by linear_combination (max_no ey7 c3.le) + ey4
          have h28 : y8 = u3 := by linear_combination ey8 + h27
          have h29 : Y7 = 0 := by linear_combination (max_no eY7 c1.le) + eY4
          have h30 : Y8 = u3 := by linear_combination eY8 + eU3 + h29
          have h31 : (0:ℝ) ≤ 0 := by norm_num
          have h32 : y8 ≤ Y8 := by linear_combination h31 + h28 - h30
          exact h32
        · have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
          have h15 : (0:ℝ) ≤ -u0 - u1*u2 + u4 := by linear_combination c2 - ey4 + h14
          have h16 : y5 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey5 c2) + h14
          have h17 : y6 = u0 + u1*u2 - u3 := by linear_combination ey6 + ey3 - h16
          have h18 : (0:ℝ) ≤ u0 + u1*u2 - u3 := by linear_combination c3 - ey4 + h17
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) < u3 - u4 := by linear_combination c1 - h25 + eY4
          exact (lt_irrefl (0:ℝ) (by linear_combination h15 + h18 + h26)).elim
    · rcases lt_or_ge y2 y4 with c2 | c2
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h16 : y5 = 0 := by linear_combination (max_no ey5 c2.le) + ey4
          have h17 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h16
          have h18 : (0:ℝ) < u3 - u4 := by linear_combination c3 - h17 + ey4
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) ≤ -u3 + u4 := by linear_combination c1 - eY4 + h25
          exact (lt_irrefl (0:ℝ) (by linear_combination h18 + h26)).elim
        · have h16 : y5 = 0 := by linear_combination (max_no ey5 c2.le) + ey4
          have h17 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h16
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h26 : y7 = -u3 + u4 := by linear_combination (max_yes ey7 c3) + h17
          have h27 : y8 = u4 := by linear_combination ey8 + h26
          have h28 : Y7 = -u3 + u4 := by linear_combination (max_yes eY7 c1) + h25
          have h29 : Y8 = u4 := by linear_combination eY8 + eU3 + h28
          have h30 : (0:ℝ) ≤ 0 := by norm_num
          have h31 : y8 ≤ Y8 := by linear_combination h30 + h27 - h29
          exact h31
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) ≤ -u3 + u4 := by linear_combination c1 - eY4 + h25
          have h27 : y7 = 0 := by linear_combination (max_no ey7 c3.le) + ey4
          have h28 : y8 = u3 := by linear_combination ey8 + h27
          have h29 : Y7 = -u3 + u4 := by linear_combination (max_yes eY7 c1) + h25
          have h30 : Y8 = u4 := by linear_combination eY8 + eU3 + h29
          have h31 : y8 ≤ Y8 := by linear_combination h26 + h28 - h30
          exact h31
        · have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
          have h15 : (0:ℝ) ≤ -u0 - u1*u2 + u4 := by linear_combination c2 - ey4 + h14
          have h16 : y5 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey5 c2) + h14
          have h17 : y6 = u0 + u1*u2 - u3 := by linear_combination ey6 + ey3 - h16
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = 0 := by linear_combination (max_no eY5 c0.le) + eY4
          have h25 : Y6 = -u3 + u4 := by linear_combination eY6 + h23 - h24
          have h27 : y7 = u0 + u1*u2 - u3 := by linear_combination (max_yes ey7 c3) + h17
          have h28 : y8 = u0 + u1*u2 := by linear_combination ey8 + h27
          have h29 : Y7 = -u3 + u4 := by linear_combination (max_yes eY7 c1) + h25
          have h30 : Y8 = u4 := by linear_combination eY8 + eU3 + h29
          have h31 : y8 ≤ Y8 := by linear_combination h15 + h28 - h30
          exact h31
  · rcases lt_or_ge Y6 Y4 with c1 | c1
    · rcases lt_or_ge y2 y4 with c2 | c2
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h28 : y7 = 0 := by linear_combination (max_no ey7 c3.le) + ey4
          have h29 : y8 = u3 := by linear_combination ey8 + h28
          have h30 : Y7 = 0 := by linear_combination (max_no eY7 c1.le) + eY4
          have h31 : Y8 = u3 := by linear_combination eY8 + eU3 + h30
          have h32 : (0:ℝ) ≤ 0 := by norm_num
          have h33 : y8 ≤ Y8 := by linear_combination h32 + h29 - h31
          exact h33
        · have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex10
          have h12 : (0:ℝ) ≤ U2 - u2 := by linear_combination hl
          have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
          have h15 : (0:ℝ) < u0 + u1*u2 - u4 := by linear_combination c2 - h14 + ey4
          have h16 : y5 = 0 := by linear_combination (max_no ey5 c2.le) + ey4
          have h17 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h16
          have h18 : (0:ℝ) ≤ -u3 + u4 := by linear_combination c3 - ey4 + h17
          have h19 : Y0 = U2*u1 := by linear_combination eY0 + (U2)*eU1
          have h20 : Y1 = U2*u1 + u0 := by linear_combination eY1 + eU0 + h19
          have h21 : Y2 = -U2*u1 - u0 + u4 := by linear_combination eY2 + eU4 - h20
          have h23 : (0:ℝ) ≤ U2*u1 + u0 - u4 := by linear_combination h15 + (mul_nonneg h2 h12)
          have h24 : Y2 ≤ Y4 := by linear_combination h23 + h21 - eY4
          have h25 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h26 : Y5 = 0 := by linear_combination (max_no eY5 h24) + eY4
          have h27 : Y6 = -u3 + u4 := by linear_combination eY6 + h25 - h26
          have h28 : (0:ℝ) < u3 - u4 := by linear_combination c1 - h27 + eY4
          exact (lt_irrefl (0:ℝ) (by linear_combination h18 + h28)).elim
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h27 : y7 = 0 := by linear_combination (max_no ey7 c3.le) + ey4
          have h28 : y8 = u3 := by linear_combination ey8 + h27
          have h29 : Y7 = 0 := by linear_combination (max_no eY7 c1.le) + eY4
          have h30 : Y8 = u3 := by linear_combination eY8 + eU3 + h29
          have h31 : (0:ℝ) ≤ 0 := by norm_num
          have h32 : y8 ≤ Y8 := by linear_combination h31 + h28 - h30
          exact h32
        · have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex10
          have h12 : (0:ℝ) ≤ U2 - u2 := by linear_combination hl
          have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
          have h16 : y5 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey5 c2) + h14
          have h17 : y6 = u0 + u1*u2 - u3 := by linear_combination ey6 + ey3 - h16
          have h19 : Y0 = U2*u1 := by linear_combination eY0 + (U2)*eU1
          have h20 : Y1 = U2*u1 + u0 := by linear_combination eY1 + eU0 + h19
          have h21 : Y2 = -U2*u1 - u0 + u4 := by linear_combination eY2 + eU4 - h20
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = -U2*u1 - u0 + u4 := by linear_combination (max_yes eY5 c0) + h21
          have h25 : Y6 = U2*u1 + u0 - u3 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) < -U2*u1 - u0 + u3 := by linear_combination c1 - h25 + eY4
          have h27 : y7 = u0 + u1*u2 - u3 := by linear_combination (max_yes ey7 c3) + h17
          have h28 : y8 = u0 + u1*u2 := by linear_combination ey8 + h27
          have h29 : Y7 = 0 := by linear_combination (max_no eY7 c1.le) + eY4
          have h30 : Y8 = u3 := by linear_combination eY8 + eU3 + h29
          have h31 : (0:ℝ) ≤ -u0 - u1*u2 + u3 := by linear_combination h26 + (mul_nonneg h2 h12)
          have h32 : y8 ≤ Y8 := by linear_combination h31 + h28 - h30
          exact h32
    · rcases lt_or_ge y2 y4 with c2 | c2
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex10
          have h12 : (0:ℝ) ≤ U2 - u2 := by linear_combination hl
          have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
          have h15 : (0:ℝ) < u0 + u1*u2 - u4 := by linear_combination c2 - h14 + ey4
          have h16 : y5 = 0 := by linear_combination (max_no ey5 c2.le) + ey4
          have h17 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h16
          have h18 : (0:ℝ) < u3 - u4 := by linear_combination c3 - h17 + ey4
          have h19 : Y0 = U2*u1 := by linear_combination eY0 + (U2)*eU1
          have h20 : Y1 = U2*u1 + u0 := by linear_combination eY1 + eU0 + h19
          have h21 : Y2 = -U2*u1 - u0 + u4 := by linear_combination eY2 + eU4 - h20
          have h23 : (0:ℝ) ≤ U2*u1 + u0 - u4 := by linear_combination h15 + (mul_nonneg h2 h12)
          have h24 : Y2 ≤ Y4 := by linear_combination h23 + h21 - eY4
          have h25 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h26 : Y5 = 0 := by linear_combination (max_no eY5 h24) + eY4
          have h27 : Y6 = -u3 + u4 := by linear_combination eY6 + h25 - h26
          have h28 : (0:ℝ) ≤ -u3 + u4 := by linear_combination c1 - eY4 + h27
          exact (lt_irrefl (0:ℝ) (by linear_combination h18 + h28)).elim
        · have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex10
          have h12 : (0:ℝ) ≤ U2 - u2 := by linear_combination hl
          have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
          have h15 : (0:ℝ) < u0 + u1*u2 - u4 := by linear_combination c2 - h14 + ey4
          have h16 : y5 = 0 := by linear_combination (max_no ey5 c2.le) + ey4
          have h17 : y6 = -u3 + u4 := by linear_combination ey6 + ey3 - h16
          have h19 : Y0 = U2*u1 := by linear_combination eY0 + (U2)*eU1
          have h20 : Y1 = U2*u1 + u0 := by linear_combination eY1 + eU0 + h19
          have h21 : Y2 = -U2*u1 - u0 + u4 := by linear_combination eY2 + eU4 - h20
          have h23 : (0:ℝ) ≤ U2*u1 + u0 - u4 := by linear_combination h15 + (mul_nonneg h2 h12)
          have h24 : Y2 ≤ Y4 := by linear_combination h23 + h21 - eY4
          have h25 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h26 : Y5 = 0 := by linear_combination (max_no eY5 h24) + eY4
          have h27 : Y6 = -u3 + u4 := by linear_combination eY6 + h25 - h26
          have h28 : y7 = -u3 + u4 := by linear_combination (max_yes ey7 c3) + h17
          have h29 : y8 = u4 := by linear_combination ey8 + h28
          have h30 : Y7 = -u3 + u4 := by linear_combination (max_yes eY7 c1) + h27
          have h31 : Y8 = u4 := by linear_combination eY8 + eU3 + h30
          have h32 : (0:ℝ) ≤ 0 := by norm_num
          have h33 : y8 ≤ Y8 := by linear_combination h32 + h29 - h31
          exact h33
      · rcases lt_or_ge y6 y4 with c3 | c3
        · have h19 : Y0 = U2*u1 := by linear_combination eY0 + (U2)*eU1
          have h20 : Y1 = U2*u1 + u0 := by linear_combination eY1 + eU0 + h19
          have h21 : Y2 = -U2*u1 - u0 + u4 := by linear_combination eY2 + eU4 - h20
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = -U2*u1 - u0 + u4 := by linear_combination (max_yes eY5 c0) + h21
          have h25 : Y6 = U2*u1 + u0 - u3 := by linear_combination eY6 + h23 - h24
          have h26 : (0:ℝ) ≤ U2*u1 + u0 - u3 := by linear_combination c1 - eY4 + h25
          have h27 : y7 = 0 := by linear_combination (max_no ey7 c3.le) + ey4
          have h28 : y8 = u3 := by linear_combination ey8 + h27
          have h29 : Y7 = U2*u1 + u0 - u3 := by linear_combination (max_yes eY7 c1) + h25
          have h30 : Y8 = U2*u1 + u0 := by linear_combination eY8 + eU3 + h29
          have h31 : y8 ≤ Y8 := by linear_combination h26 + h28 - h30
          exact h31
        · have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex10
          have h12 : (0:ℝ) ≤ U2 - u2 := by linear_combination hl
          have h13 : y1 = u0 + u1*u2 := by linear_combination ey1 + ey0
          have h14 : y2 = -u0 - u1*u2 + u4 := by linear_combination ey2 - h13
          have h16 : y5 = -u0 - u1*u2 + u4 := by linear_combination (max_yes ey5 c2) + h14
          have h17 : y6 = u0 + u1*u2 - u3 := by linear_combination ey6 + ey3 - h16
          have h19 : Y0 = U2*u1 := by linear_combination eY0 + (U2)*eU1
          have h20 : Y1 = U2*u1 + u0 := by linear_combination eY1 + eU0 + h19
          have h21 : Y2 = -U2*u1 - u0 + u4 := by linear_combination eY2 + eU4 - h20
          have h23 : Y3 = -u3 + u4 := by linear_combination eY3 + eU4 - eU3
          have h24 : Y5 = -U2*u1 - u0 + u4 := by linear_combination (max_yes eY5 c0) + h21
          have h25 : Y6 = U2*u1 + u0 - u3 := by linear_combination eY6 + h23 - h24
          have h27 : y7 = u0 + u1*u2 - u3 := by linear_combination (max_yes ey7 c3) + h17
          have h28 : y8 = u0 + u1*u2 := by linear_combination ey8 + h27
          have h29 : Y7 = U2*u1 + u0 - u3 := by linear_combination (max_yes eY7 c1) + h25
          have h30 : Y8 = U2*u1 + u0 := by linear_combination eY8 + eU3 + h29
          have h31 : (0:ℝ) ≤ U2*u1 - u1*u2 := by linear_combination (mul_nonneg h2 h12)
          have h32 : y8 ≤ Y8 := by linear_combination h31 + h28 - h30
          exact h32

/-- draw grows with innovation -/
def Fact6 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 2 → u' i = u i) → u 2 ≤ u' 2 → ((u 3) + (max (((u 4) - (u 3)) - (max ((u 4) - ((u 0) + ((u 1) * (u 2)))) (0:ℝ))) (0:ℝ))) ≤ ((u' 3) + (max (((u' 4) - (u' 3)) - (max ((u' 4) - ((u' 0) + ((u' 1) * (u' 2)))) (0:ℝ))) (0:ℝ)))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact6 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact6
  intro hs hu le
  rw [← (Graph.input wf s u 3 5 rfl rfl), ← (Graph.input wf s u 4 6 rfl rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.input wf s' u' 3 5 rfl rfl), ← (Graph.input wf s' u' 4 6 rfl rfl), ← (Graph.input wf s' u' 0 2 rfl rfl), ← (Graph.input wf s' u' 1 3 rfl rfl), ← (Graph.input wf s' u' 2 4 rfl rfl)]
  exact core6 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 10) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) _ _ _ _ (0:ℝ) _ _ _ _ _ _ _ _ (0:ℝ) _ _ _ _ (Graph.row wf s u 3 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 2 ⟨.ge, 3, 10⟩ rfl) ((Graph.input wf s' u' 0 2 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 2 rfl rfl).symm)) ((Graph.input wf s' u' 1 3 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 3 rfl rfl).symm)) ((Graph.input wf s' u' 3 5 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 5 rfl rfl).symm)) ((Graph.input wf s' u' 4 6 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 6 rfl rfl).symm)) rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl ((Graph.input wf s u 2 4 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 2 4 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact5 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact6 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fun _ _ h' => fact5 h h', fun _ _ h' => fact6 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 7 12, .test 10, .test 11, .test 12])
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 655361, 69)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 524289, 70), (11, 524289, 70), (12, 524289, 70)], [(4, 589825, 68), (6, 589825, 68)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 70), (524289, 70), (524289, 70)], [(0, 0), (655361, 69)], [(4, 589825, 68), (6, 589825, 68)], 1, [(0, 0), (655361, 69)], [(4, 589825, 68), (6, 589825, 68)]⟩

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
def stepSource : Source := ⟨2, 5, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .bin .mul 1 2,
    .bin .add 0 5,
    .bin .sub 4 6,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 7 8 6 4,
    .bin .sub 9 3,
    .ite .gt 10 8 9 3,
    .bin .sub 4 3,
    .bin .sub 0 3,
    .bin .sub 4 0,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1],
  [0, 11], [⟨.ge, 0, 15⟩, ⟨.le, 0, 16⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 15⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 15⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 15⟩, ⟨.le, 4, 16⟩, ⟨.ge, 12, 8⟩, ⟨.ge, 13, 8⟩, ⟨.ge, 14, 8⟩]⟩
def stepIds : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 14, 15]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
