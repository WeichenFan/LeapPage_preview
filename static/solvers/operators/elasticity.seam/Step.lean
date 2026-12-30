import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨7, 6, [
    .bin .add 7 8,
    .bin .add 9 13,
    .bin .add 10 14,
    .bin .add 11 15,
    .bin .add 12 16,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 17 18 19 18,
    .bin .sub 19 20,
    .bin .add 19 21,
    .bin .mul 7 8,
    .bin .mul 8 9,
    .bin .mul 9 10,
    .bin .mul 10 11,
    .bin .mul 11 12],
  [22, 21, 23, 24, 25, 26, 27], [⟨.ge, 7, 18⟩, ⟨.le, 7, 18⟩, ⟨.ge, 8, 18⟩, ⟨.le, 8, 19⟩, ⟨.ge, 9, 18⟩, ⟨.le, 9, 19⟩, ⟨.ge, 10, 18⟩, ⟨.le, 10, 19⟩, ⟨.ge, 11, 18⟩, ⟨.le, 11, 19⟩, ⟨.ge, 12, 18⟩, ⟨.le, 12, 19⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 78, 114, 42, [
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
    .madw 7 1 56 5,
    .ldF 107 7 0,
    .ldF 108 7 8,
    .ldF 109 7 16,
    .ldF 110 7 24,
    .ldF 111 7 32,
    .ldF 112 7 40,
    .ldF 113 7 48,
    .cvta 16 2,
    .madw 18 1 48 16,
    .ldF 29 18 0,
    .ldF 30 18 8,
    .ldF 31 18 16,
    .ldF 32 18 24,
    .ldF 33 18 32,
    .ldF 34 18 40,
    .bin .add 35 29 30,
    .bin .add 38 31 35,
    .bin .add 41 32 38,
    .bin .add 44 33 41,
    .bin .add 47 34 44,
    .immF 99 4607182418800017408,
    .immF 97 0,
    .sel .gt 50 47 97 99 97,
    .bin .sub 55 99 50,
    .bin .add 58 99 55,
    .bin .mul 61 29 30,
    .bin .mul 64 30 31,
    .bin .mul 67 31 32,
    .bin .mul 70 32 33,
    .bin .mul 73 33 34,
    .bit .ge 15 29 97,
    .imm32 77 1,
    .and32 16 77 15,
    .bit .le 19 29 97,
    .and32 20 16 19,
    .bit .ge 23 30 97,
    .and32 24 20 23,
    .bit .le 27 30 99,
    .and32 28 24 27,
    .bit .ge 31 31 97,
    .and32 32 28 31,
    .bit .le 35 31 99,
    .and32 36 32 35,
    .bit .ge 39 32 97,
    .and32 40 36 39,
    .bit .le 43 32 99,
    .and32 44 40 43,
    .bit .ge 47 33 97,
    .and32 48 44 47,
    .bit .le 51 33 99,
    .and32 52 48 51,
    .bit .ge 55 34 97,
    .and32 56 52 55,
    .bit .le 59 34 99,
    .and32 60 56 59,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 77 1,
    .imm32 75 0], .next⟩,
  ⟨some 3, true, [
    .and32 77 77 60,
    .add32 75 75 1,
    .setpR .lt 3 75 8,
    .movF 107 58,
    .movF 108 55,
    .movF 109 61,
    .movF 110 64,
    .movF 111 67,
    .movF 112 70,
    .movF 113 73], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 26 3,
    .madw 28 1 56 26,
    .cvta 30 4,
    .madw 32 1 4 30,
    .stF 28 0 107,
    .stF 28 8 108,
    .stF 28 16 109,
    .stF 28 24 110,
    .stF 28 32 111,
    .stF 28 40 112,
    .stF 28 48 113,
    .st32 32 0 77], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 0, 20, 21, 22, 23, 24, 25, 26, 27, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(58, (.val 22)), (55, (.val 21)), (61, (.val 23)), (64, (.val 24)), (67, (.val 25)), (70, (.val 26)), (73, (.val 27))], [(77, (.flg true 0)), (60, (.flg false 4095)), (75, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(107, (.val 0)), (108, (.val 1)), (109, (.val 2)), (110, (.val 3)), (111, (.val 4)), (112, (.val 5)), (113, (.val 6))], [(1, .env), (77, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (x19 x20 x21 x22 y0 y1 : ℝ)
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21 : x21 = (x19 - x20))
    (ex22 : x22 = (x19 + x21))
    (ey0 : y0 = (x22 - x21))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 = y1 := by
  have h12 : x21 = 1 - x20 := by linear_combination ex21 + ex19
  have h13 : x22 = 2 - x20 := by linear_combination ex22 + ex19 + h12
  have h18 : y0 = 1 := by linear_combination ey0 + h13 - h12
  have h19 : y0 = y1 := by linear_combination h18 - ey1
  exact h19

/-- left component contributes one piece -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) - (n 1)) = (1:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) _ (1:ℝ) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 21 (.bin .sub 19 20) rfl rfl) (Graph.row wf s u 9 22 (.bin .add 19 21) rfl rfl) rfl (by norm_num)

theorem core1 (u0 u1 u2 u3 u4 u5 x13 x14 x15 x16 x17 x18 x19 x20 x21 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 : ℝ)
    (ex13 : x13 = (u0 + u1))
    (ex14 : x14 = (u2 + x13))
    (ex15 : x15 = (u3 + x14))
    (ex16 : x16 = (u4 + x15))
    (ex17 : x17 = (u5 + x16))
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20a : x18 < x17 → x20 = x19)
    (ex20b : x17 ≤ x18 → x20 = x18)
    (ex21 : x21 = (x19 - x20))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x18 + ((0:ℕ):ℝ)/2^0)
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2b : u0 ≤ y1 → y2 = y1)
    (ey3 : y3 = (y0 - y2))
    (ey4a : y1 < u1 → y4 = y0)
    (ey4b : u1 ≤ y1 → y4 = y1)
    (ey5 : y5 = (y0 - y4))
    (ey6 : y6 = (y3 * y5))
    (ey7a : y1 < u2 → y7 = y0)
    (ey7b : u2 ≤ y1 → y7 = y1)
    (ey8 : y8 = (y0 - y7))
    (ey9 : y9 = (y6 * y8))
    (ey10a : y1 < u3 → y10 = y0)
    (ey10b : u3 ≤ y1 → y10 = y1)
    (ey11 : y11 = (y0 - y10))
    (ey12 : y12 = (y9 * y11))
    (ey13a : y1 < u4 → y13 = y0)
    (ey13b : u4 ≤ y1 → y13 = y1)
    (ey14 : y14 = (y0 - y13))
    (ey15 : y15 = (y12 * y14))
    (ey16a : y1 < u5 → y16 = y0)
    (ey16b : u5 ≤ y1 → y16 = y1)
    (ey17 : y17 = (y0 - y16))
    (ey18 : y18 = (y15 * y17))
    : x21 = y18 := by
  rcases lt_or_ge y1 u5 with c0 | c0
  · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex18
    have h1 : (0:ℝ) ≤ -u0 := by linear_combination g1 + ex18
    have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex18
    have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex18
    have h6 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex18
    have h8 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex18
    have h10 : (0:ℝ) < u5 := by linear_combination c0 - ey1
    have h13 : x14 = u0 + u1 + u2 := by linear_combination ex14 + ex13
    have h14 : x15 = u0 + u1 + u2 + u3 := by linear_combination ex15 + h13
    have h15 : x16 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex16 + h14
    have h16 : x17 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex17 + h15
    have h17 : (0:ℝ) < u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination h10 + h8 + h6 + h4 + h0 + h2
    have h18 : x18 < x17 := by linear_combination h17 + ex18 - h16
    have h19 : u0 ≤ y1 := by linear_combination h1 - ey1
    have h20 : x20 = 1 := by linear_combination (ex20a h18) + ex19
    have h21 : x21 = 0 := by linear_combination ex21 + ex19 - h20
    have h22 : y2 = 0 := by linear_combination (ey2b h19) + ey1
    have h23 : y3 = 1 := by linear_combination ey3 + ey0 - h22
    have h24 : y5 = 1 - y4 := by linear_combination ey5 + ey0
    have h25 : y6 = 1 - y4 := by linear_combination ey6 + (y5)*h23 + (1)*h24
    have h26 : y8 = 1 - y7 := by linear_combination ey8 + ey0
    have h27 : y9 = 1 - y4 + y4*y7 - y7 := by linear_combination ey9 + (y8)*h25 + (1 - y4)*h26
    have h28 : y11 = 1 - y10 := by linear_combination ey11 + ey0
    have h29 : y12 = 1 - y10 + y10*y4 - y10*y4*y7 + y10*y7 - y4 + y4*y7 - y7 := by linear_combination ey12 + (y11)*h27 + (1 - y4 + y4*y7 - y7)*h28
    have h30 : y14 = 1 - y13 := by linear_combination ey14 + ey0
    have h31 : y15 = 1 - y10 + y10*y13 - y10*y13*y4 + y10*y13*y4*y7 - y10*y13*y7 + y10*y4 - y10*y4*y7 + y10*y7 - y13 + y13*y4 - y13*y4*y7 + y13*y7 - y4 + y4*y7 - y7 := by linear_combination ey15 + (y14)*h29 + (1 - y10 + y10*y4 - y10*y4*y7 + y10*y7 - y4 + y4*y7 - y7)*h30
    have h32 : y16 = 1 := by linear_combination (ey16a c0) + ey0
    have h33 : y17 = 0 := by linear_combination ey17 + ey0 - h32
    have h34 : y18 = 0 := by linear_combination ey18 + (y17)*h31 + (1 - y10 + y10*y13 - y10*y13*y4 + y10*y13*y4*y7 - y10*y13*y7 + y10*y4 - y10*y4*y7 + y10*y7 - y13 + y13*y4 - y13*y4*y7 + y13*y7 - y4 + y4*y7 - y7)*h33
    have h35 : x21 = y18 := by linear_combination h21 - h34
    exact h35
  · rcases lt_or_ge y1 u4 with c1 | c1
    · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex18
      have h1 : (0:ℝ) ≤ -u0 := by linear_combination g1 + ex18
      have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex18
      have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex18
      have h6 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex18
      have h8 : (0:ℝ) < u4 := by linear_combination c1 - ey1
      have h12 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex18
      have h14 : x14 = u0 + u1 + u2 := by linear_combination ex14 + ex13
      have h15 : x15 = u0 + u1 + u2 + u3 := by linear_combination ex15 + h14
      have h16 : x16 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex16 + h15
      have h17 : x17 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex17 + h16
      have h18 : (0:ℝ) < u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination h12 + h8 + h6 + h4 + h0 + h2
      have h19 : x18 < x17 := by linear_combination h18 + ex18 - h17
      have h20 : u0 ≤ y1 := by linear_combination h1 - ey1
      have h21 : x20 = 1 := by linear_combination (ex20a h19) + ex19
      have h22 : x21 = 0 := by linear_combination ex21 + ex19 - h21
      have h23 : y2 = 0 := by linear_combination (ey2b h20) + ey1
      have h24 : y3 = 1 := by linear_combination ey3 + ey0 - h23
      have h25 : y5 = 1 - y4 := by linear_combination ey5 + ey0
      have h26 : y6 = 1 - y4 := by linear_combination ey6 + (y5)*h24 + (1)*h25
      have h27 : y8 = 1 - y7 := by linear_combination ey8 + ey0
      have h28 : y9 = 1 - y4 + y4*y7 - y7 := by linear_combination ey9 + (y8)*h26 + (1 - y4)*h27
      have h29 : y11 = 1 - y10 := by linear_combination ey11 + ey0
      have h30 : y12 = 1 - y10 + y10*y4 - y10*y4*y7 + y10*y7 - y4 + y4*y7 - y7 := by linear_combination ey12 + (y11)*h28 + (1 - y4 + y4*y7 - y7)*h29
      have h31 : y13 = 1 := by linear_combination (ey13a c1) + ey0
      have h32 : y14 = 0 := by linear_combination ey14 + ey0 - h31
      have h33 : y15 = 0 := by linear_combination ey15 + (y14)*h30 + (1 - y10 + y10*y4 - y10*y4*y7 + y10*y7 - y4 + y4*y7 - y7)*h32
      have h34 : y16 = 0 := by linear_combination (ey16b c0) + ey1
      have h35 : y17 = 1 := by linear_combination ey17 + ey0 - h34
      have h36 : y18 = 0 := by linear_combination ey18 + (y17)*h33 + (0)*h35
      have h37 : x21 = y18 := by linear_combination h22 - h36
      exact h37
    · rcases lt_or_ge y1 u3 with c2 | c2
      · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex18
        have h1 : (0:ℝ) ≤ -u0 := by linear_combination g1 + ex18
        have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex18
        have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex18
        have h6 : (0:ℝ) < u3 := by linear_combination c2 - ey1
        have h10 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex18
        have h13 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex18
        have h15 : x14 = u0 + u1 + u2 := by linear_combination ex14 + ex13
        have h16 : x15 = u0 + u1 + u2 + u3 := by linear_combination ex15 + h15
        have h17 : x16 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex16 + h16
        have h18 : x17 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex17 + h17
        have h19 : (0:ℝ) < u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination h13 + h10 + h6 + h4 + h0 + h2
        have h20 : x18 < x17 := by linear_combination h19 + ex18 - h18
        have h21 : u0 ≤ y1 := by linear_combination h1 - ey1
        have h22 : x20 = 1 := by linear_combination (ex20a h20) + ex19
        have h23 : x21 = 0 := by linear_combination ex21 + ex19 - h22
        have h24 : y2 = 0 := by linear_combination (ey2b h21) + ey1
        have h25 : y3 = 1 := by linear_combination ey3 + ey0 - h24
        have h26 : y5 = 1 - y4 := by linear_combination ey5 + ey0
        have h27 : y6 = 1 - y4 := by linear_combination ey6 + (y5)*h25 + (1)*h26
        have h28 : y8 = 1 - y7 := by linear_combination ey8 + ey0
        have h29 : y9 = 1 - y4 + y4*y7 - y7 := by linear_combination ey9 + (y8)*h27 + (1 - y4)*h28
        have h30 : y10 = 1 := by linear_combination (ey10a c2) + ey0
        have h31 : y11 = 0 := by linear_combination ey11 + ey0 - h30
        have h32 : y12 = 0 := by linear_combination ey12 + (y11)*h29 + (1 - y4 + y4*y7 - y7)*h31
        have h33 : y13 = 0 := by linear_combination (ey13b c1) + ey1
        have h34 : y14 = 1 := by linear_combination ey14 + ey0 - h33
        have h35 : y15 = 0 := by linear_combination ey15 + (y14)*h32 + (0)*h34
        have h36 : y16 = 0 := by linear_combination (ey16b c0) + ey1
        have h37 : y17 = 1 := by linear_combination ey17 + ey0 - h36
        have h38 : y18 = 0 := by linear_combination ey18 + (y17)*h35 + (0)*h37
        have h39 : x21 = y18 := by linear_combination h23 - h38
        exact h39
      · rcases lt_or_ge y1 u2 with c3 | c3
        · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex18
          have h1 : (0:ℝ) ≤ -u0 := by linear_combination g1 + ex18
          have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex18
          have h4 : (0:ℝ) < u2 := by linear_combination c3 - ey1
          have h8 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex18
          have h11 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex18
          have h14 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex18
          have h16 : x14 = u0 + u1 + u2 := by linear_combination ex14 + ex13
          have h17 : x15 = u0 + u1 + u2 + u3 := by linear_combination ex15 + h16
          have h18 : x16 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex16 + h17
          have h19 : x17 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex17 + h18
          have h20 : (0:ℝ) < u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination h14 + h11 + h8 + h4 + h0 + h2
          have h21 : x18 < x17 := by linear_combination h20 + ex18 - h19
          have h22 : u0 ≤ y1 := by linear_combination h1 - ey1
          have h23 : x20 = 1 := by linear_combination (ex20a h21) + ex19
          have h24 : x21 = 0 := by linear_combination ex21 + ex19 - h23
          have h25 : y2 = 0 := by linear_combination (ey2b h22) + ey1
          have h26 : y3 = 1 := by linear_combination ey3 + ey0 - h25
          have h27 : y5 = 1 - y4 := by linear_combination ey5 + ey0
          have h28 : y6 = 1 - y4 := by linear_combination ey6 + (y5)*h26 + (1)*h27
          have h29 : y7 = 1 := by linear_combination (ey7a c3) + ey0
          have h30 : y8 = 0 := by linear_combination ey8 + ey0 - h29
          have h31 : y9 = 0 := by linear_combination ey9 + (y8)*h28 + (1 - y4)*h30
          have h32 : y10 = 0 := by linear_combination (ey10b c2) + ey1
          have h33 : y11 = 1 := by linear_combination ey11 + ey0 - h32
          have h34 : y12 = 0 := by linear_combination ey12 + (y11)*h31 + (0)*h33
          have h35 : y13 = 0 := by linear_combination (ey13b c1) + ey1
          have h36 : y14 = 1 := by linear_combination ey14 + ey0 - h35
          have h37 : y15 = 0 := by linear_combination ey15 + (y14)*h34 + (0)*h36
          have h38 : y16 = 0 := by linear_combination (ey16b c0) + ey1
          have h39 : y17 = 1 := by linear_combination ey17 + ey0 - h38
          have h40 : y18 = 0 := by linear_combination ey18 + (y17)*h37 + (0)*h39
          have h41 : x21 = y18 := by linear_combination h24 - h40
          exact h41
        · rcases lt_or_ge y1 u1 with c4 | c4
          · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex18
            have h1 : (0:ℝ) ≤ -u0 := by linear_combination g1 + ex18
            have h2 : (0:ℝ) < u1 := by linear_combination c4 - ey1
            have h6 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex18
            have h9 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex18
            have h12 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex18
            have h15 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex18
            have h17 : x14 = u0 + u1 + u2 := by linear_combination ex14 + ex13
            have h18 : x15 = u0 + u1 + u2 + u3 := by linear_combination ex15 + h17
            have h19 : x16 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex16 + h18
            have h20 : x17 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex17 + h19
            have h21 : (0:ℝ) < u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination h15 + h12 + h9 + h6 + h0 + h2
            have h22 : x18 < x17 := by linear_combination h21 + ex18 - h20
            have h23 : u0 ≤ y1 := by linear_combination h1 - ey1
            have h24 : x20 = 1 := by linear_combination (ex20a h22) + ex19
            have h25 : x21 = 0 := by linear_combination ex21 + ex19 - h24
            have h26 : y2 = 0 := by linear_combination (ey2b h23) + ey1
            have h27 : y3 = 1 := by linear_combination ey3 + ey0 - h26
            have h28 : y4 = 1 := by linear_combination (ey4a c4) + ey0
            have h29 : y5 = 0 := by linear_combination ey5 + ey0 - h28
            have h30 : y6 = 0 := by linear_combination ey6 + (y5)*h27 + (1)*h29
            have h31 : y7 = 0 := by linear_combination (ey7b c3) + ey1
            have h32 : y8 = 1 := by linear_combination ey8 + ey0 - h31
            have h33 : y9 = 0 := by linear_combination ey9 + (y8)*h30 + (0)*h32
            have h34 : y10 = 0 := by linear_combination (ey10b c2) + ey1
            have h35 : y11 = 1 := by linear_combination ey11 + ey0 - h34
            have h36 : y12 = 0 := by linear_combination ey12 + (y11)*h33 + (0)*h35
            have h37 : y13 = 0 := by linear_combination (ey13b c1) + ey1
            have h38 : y14 = 1 := by linear_combination ey14 + ey0 - h37
            have h39 : y15 = 0 := by linear_combination ey15 + (y14)*h36 + (0)*h38
            have h40 : y16 = 0 := by linear_combination (ey16b c0) + ey1
            have h41 : y17 = 1 := by linear_combination ey17 + ey0 - h40
            have h42 : y18 = 0 := by linear_combination ey18 + (y17)*h39 + (0)*h41
            have h43 : x21 = y18 := by linear_combination h25 - h42
            exact h43
          · have h1 : (0:ℝ) ≤ -u0 := by linear_combination g1 + ex18
            have h2 : (0:ℝ) ≤ -u1 := by linear_combination c4 + ey1
            have h5 : (0:ℝ) ≤ -u2 := by linear_combination c3 + ey1
            have h8 : (0:ℝ) ≤ -u3 := by linear_combination c2 + ey1
            have h11 : (0:ℝ) ≤ -u4 := by linear_combination c1 + ey1
            have h14 : (0:ℝ) ≤ -u5 := by linear_combination c0 + ey1
            have h17 : x14 = u0 + u1 + u2 := by linear_combination ex14 + ex13
            have h18 : x15 = u0 + u1 + u2 + u3 := by linear_combination ex15 + h17
            have h19 : x16 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex16 + h18
            have h20 : x17 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex17 + h19
            have h21 : (0:ℝ) ≤ -u0 - u1 - u2 - u3 - u4 - u5 := by linear_combination h1 + h2 + h5 + h8 + h11 + h14
            have h22 : x17 ≤ x18 := by linear_combination h21 + h20 - ex18
            have h23 : u0 ≤ y1 := by linear_combination h1 - ey1
            have h24 : x20 = 0 := by linear_combination (ex20b h22) + ex18
            have h25 : x21 = 1 := by linear_combination ex21 + ex19 - h24
            have h26 : y2 = 0 := by linear_combination (ey2b h23) + ey1
            have h27 : y3 = 1 := by linear_combination ey3 + ey0 - h26
            have h28 : y4 = 0 := by linear_combination (ey4b c4) + ey1
            have h29 : y5 = 1 := by linear_combination ey5 + ey0 - h28
            have h30 : y6 = 1 := by linear_combination ey6 + (y5)*h27 + (1)*h29
            have h31 : y7 = 0 := by linear_combination (ey7b c3) + ey1
            have h32 : y8 = 1 := by linear_combination ey8 + ey0 - h31
            have h33 : y9 = 1 := by linear_combination ey9 + (y8)*h30 + (1)*h32
            have h34 : y10 = 0 := by linear_combination (ey10b c2) + ey1
            have h35 : y11 = 1 := by linear_combination ey11 + ey0 - h34
            have h36 : y12 = 1 := by linear_combination ey12 + (y11)*h33 + (1)*h35
            have h37 : y13 = 0 := by linear_combination (ey13b c1) + ey1
            have h38 : y14 = 1 := by linear_combination ey14 + ey0 - h37
            have h39 : y15 = 1 := by linear_combination ey15 + (y14)*h36 + (1)*h38
            have h40 : y16 = 0 := by linear_combination (ey16b c0) + ey1
            have h41 : y17 = 1 := by linear_combination ey17 + ey0 - h40
            have h42 : y18 = 1 := by linear_combination ey18 + (y17)*h39 + (1)*h41
            have h43 : x21 = y18 := by linear_combination h25 - h42
            exact h43

/-- split exactly when every tie is absent -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 1) = (((((((1:ℝ) - (if (0:ℝ) < (u 0) then (1:ℝ) else (0:ℝ))) * ((1:ℝ) - (if (0:ℝ) < (u 1) then (1:ℝ) else (0:ℝ)))) * ((1:ℝ) - (if (0:ℝ) < (u 2) then (1:ℝ) else (0:ℝ)))) * ((1:ℝ) - (if (0:ℝ) < (u 3) then (1:ℝ) else (0:ℝ)))) * ((1:ℝ) - (if (0:ℝ) < (u 4) then (1:ℝ) else (0:ℝ)))) * ((1:ℝ) - (if (0:ℝ) < (u 5) then (1:ℝ) else (0:ℝ))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.input wf s u 2 9 rfl rfl), ← (Graph.input wf s u 3 10 rfl rfl), ← (Graph.input wf s u 4 11 rfl rfl), ← (Graph.input wf s u 5 12 rfl rfl)]
  exact core1 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (1:ℝ) (0:ℝ) (if (0:ℝ) < (g.valR s u 7) then (1:ℝ) else (0:ℝ)) _ (if (0:ℝ) < (g.valR s u 8) then (1:ℝ) else (0:ℝ)) _ _ (if (0:ℝ) < (g.valR s u 9) then (1:ℝ) else (0:ℝ)) _ _ (if (0:ℝ) < (g.valR s u 10) then (1:ℝ) else (0:ℝ)) _ _ (if (0:ℝ) < (g.valR s u 11) then (1:ℝ) else (0:ℝ)) _ _ (if (0:ℝ) < (g.valR s u 12) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 13 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 1 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 2 15 (.bin .add 10 14) rfl rfl) (Graph.row wf s u 3 16 (.bin .add 11 15) rfl rfl) (Graph.row wf s u 4 17 (.bin .add 12 16) rfl rfl) (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 7 20 (.ite .gt 17 18 19 18) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 7 20 (.ite .gt 17 18 19 18) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 8 21 (.bin .sub 19 20) rfl rfl) (h.get 0 ⟨.ge, 7, 18⟩ rfl) (h.get 1 ⟨.le, 7, 18⟩ rfl) (h.get 2 ⟨.ge, 8, 18⟩ rfl) (h.get 4 ⟨.ge, 9, 18⟩ rfl) (h.get 6 ⟨.ge, 10, 18⟩ rfl) (h.get 8 ⟨.ge, 11, 18⟩ rfl) (h.get 10 ⟨.ge, 12, 18⟩ rfl) (by norm_num) (by norm_num) (fun h => ite_no rfl (not_lt.2 h)) rfl (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core2 (u0 u1 u2 u3 u4 u5 x23 x24 x25 x26 x27 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 : ℝ)
    (ex23 : x23 = (u0 * u1))
    (ex24 : x24 = (u1 * u2))
    (ex25 : x25 = (u2 * u3))
    (ex26 : x26 = (u3 * u4))
    (ex27 : x27 = (u4 * u5))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u0))
    (ey2 : y2 = (u1 * y1))
    (ey3 : y3 = (y0 - u1))
    (ey4 : y4 = (u2 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (y0 - u2))
    (ey7 : y7 = (u3 * y6))
    (ey8 : y8 = (y5 + y7))
    (ey9 : y9 = (y0 - u3))
    (ey10 : y10 = (u4 * y9))
    (ey11 : y11 = (y8 + y10))
    (ey12 : y12 = (y0 - u4))
    (ey13 : y13 = (u5 * y12))
    (ey14 : y14 = (y11 + y13))
    (ey15 : y15 = (u0 + y14))
    (ey16 : y16 = (x23 + x24))
    (ey17 : y17 = (x25 + y16))
    (ey18 : y18 = (x26 + y17))
    (ey19 : y19 = (x27 + y18))
    (ey20 : y20 = (y15 + y19))
    (ey21 : y21 = (u0 + u1))
    (ey22 : y22 = (u2 + y21))
    (ey23 : y23 = (u3 + y22))
    (ey24 : y24 = (u4 + y23))
    (ey25 : y25 = (u5 + y24))
    : y20 = y25 := by
  have h12 : y1 = 1 - u0 := by linear_combination ey1 + ey0
  have h13 : y2 = -u0*u1 + u1 := by linear_combination ey2 + (u1)*h12
  have h14 : y3 = 1 - u1 := by linear_combination ey3 + ey0
  have h15 : y4 = -u1*u2 + u2 := by linear_combination ey4 + (u2)*h14
  have h16 : y5 = -u0*u1 + u1 - u1*u2 + u2 := by linear_combination ey5 + h13 + h15
  have h17 : y6 = 1 - u2 := by linear_combination ey6 + ey0
  have h18 : y7 = -u2*u3 + u3 := by linear_combination ey7 + (u3)*h17
  have h19 : y8 = -u0*u1 + u1 - u1*u2 + u2 - u2*u3 + u3 := by linear_combination ey8 + h16 + h18
  have h20 : y9 = 1 - u3 := by linear_combination ey9 + ey0
  have h21 : y10 = -u3*u4 + u4 := by linear_combination ey10 + (u4)*h20
  have h22 : y11 = -u0*u1 + u1 - u1*u2 + u2 - u2*u3 + u3 - u3*u4 + u4 := by linear_combination ey11 + h19 + h21
  have h23 : y12 = 1 - u4 := by linear_combination ey12 + ey0
  have h24 : y13 = -u4*u5 + u5 := by linear_combination ey13 + (u5)*h23
  have h25 : y14 = -u0*u1 + u1 - u1*u2 + u2 - u2*u3 + u3 - u3*u4 + u4 - u4*u5 + u5 := by linear_combination ey14 + h22 + h24
  have h26 : y15 = u0 - u0*u1 + u1 - u1*u2 + u2 - u2*u3 + u3 - u3*u4 + u4 - u4*u5 + u5 := by linear_combination ey15 + h25
  have h27 : y16 = u0*u1 + u1*u2 := by linear_combination ey16 + ex23 + ex24
  have h28 : y17 = u0*u1 + u1*u2 + u2*u3 := by linear_combination ey17 + ex25 + h27
  have h29 : y18 = u0*u1 + u1*u2 + u2*u3 + u3*u4 := by linear_combination ey18 + ex26 + h28
  have h30 : y19 = u0*u1 + u1*u2 + u2*u3 + u3*u4 + u4*u5 := by linear_combination ey19 + ex27 + h29
  have h31 : y22 = u0 + u1 + u2 := by linear_combination ey22 + ey21
  have h32 : y23 = u0 + u1 + u2 + u3 := by linear_combination ey23 + h31
  have h33 : y24 = u0 + u1 + u2 + u3 + u4 := by linear_combination ey24 + h32
  have h34 : y20 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ey20 + h26 + h30
  have h35 : y25 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ey25 + h33
  have h36 : y20 = y25 := by linear_combination h34 - h35
  exact h36

/-- tie count by runs and bends -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((u 0) + ((((((u 1) * ((1:ℝ) - (u 0))) + ((u 2) * ((1:ℝ) - (u 1)))) + ((u 3) * ((1:ℝ) - (u 2)))) + ((u 4) * ((1:ℝ) - (u 3)))) + ((u 5) * ((1:ℝ) - (u 4))))) + ((n 6) + ((n 5) + ((n 4) + ((n 2) + (n 3)))))) = ((u 5) + ((u 4) + ((u 3) + ((u 2) + ((u 0) + (u 1))))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.input wf s u 2 9 rfl rfl), ← (Graph.input wf s u 3 10 rfl rfl), ← (Graph.input wf s u 4 11 rfl rfl), ← (Graph.input wf s u 5 12 rfl rfl)]
  exact core2 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 10 23 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 11 24 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 12 25 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 13 26 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 14 27 (.bin .mul 11 12) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (u0 u1 u2 u3 u4 u5 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex13 : x13 = (u0 + u1))
    (ex14 : x14 = (u2 + x13))
    (ex15 : x15 = (u3 + x14))
    (ex16 : x16 = (u4 + x15))
    (ex17 : x17 = (u5 + x16))
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20a : x18 < x17 → x20 = x19)
    (ex20b : x17 ≤ x18 → x20 = x18)
    (ex21 : x21 = (x19 - x20))
    (ex22 : x22 = (x19 + x21))
    (ex23 : x23 = (u0 * u1))
    (ex24 : x24 = (u1 * u2))
    (ex25 : x25 = (u2 * u3))
    (ex26 : x26 = (u3 * u4))
    (ex27 : x27 = (u4 * u5))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x18 + ((0:ℕ):ℝ)/2^0)
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x23 + x24))
    (ey2 : y2 = (x25 + y1))
    (ey3 : y3 = (x26 + y2))
    (ey4 : y4 = (x27 + y3))
    (ey5 : y5 = (x22 - y0))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y6 = y7 := by
  rcases lt_or_ge x18 x17 with c0 | c0
  · have h17 : x20 = 1 := by linear_combination (ex20a c0) + ex19
    have h18 : x21 = 0 := by linear_combination ex21 + ex19 - h17
    have h19 : x22 = 1 := by linear_combination ex22 + ex19 + h18
    have h20 : y1 = u0*u1 + u1*u2 := by linear_combination ey1 + ex23 + ex24
    have h21 : y2 = u0*u1 + u1*u2 + u2*u3 := by linear_combination ey2 + ex25 + h20
    have h22 : y3 = u0*u1 + u1*u2 + u2*u3 + u3*u4 := by linear_combination ey3 + ex26 + h21
    have h23 : y4 = u0*u1 + u1*u2 + u2*u3 + u3*u4 + u4*u5 := by linear_combination ey4 + ex27 + h22
    have h24 : y5 = 0 := by linear_combination ey5 + h19 - ey0
    have h25 : y6 = 0 := by linear_combination ey6 + (y5)*h23 + (u0*u1 + u1*u2 + u2*u3 + u3*u4 + u4*u5)*h24
    have h26 : y6 = y7 := by linear_combination h25 - ey7
    exact h26
  · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex18
    have h1 : (0:ℝ) ≤ -u0 := by linear_combination g1 + ex18
    have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex18
    have h3 : (0:ℝ) ≤ 1 - u1 := by linear_combination g3 + ex19
    have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex18
    have h5 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex19
    have h6 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex18
    have h7 : (0:ℝ) ≤ 1 - u3 := by linear_combination g7 + ex19
    have h8 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex18
    have h9 : (0:ℝ) ≤ 1 - u4 := by linear_combination g9 + ex19
    have h10 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex18
    have h11 : (0:ℝ) ≤ 1 - u5 := by linear_combination g11 + ex19
    have h12 : x14 = u0 + u1 + u2 := by linear_combination ex14 + ex13
    have h13 : x15 = u0 + u1 + u2 + u3 := by linear_combination ex15 + h12
    have h14 : x16 = u0 + u1 + u2 + u3 + u4 := by linear_combination ex16 + h13
    have h15 : x17 = u0 + u1 + u2 + u3 + u4 + u5 := by linear_combination ex17 + h14
    have h16 : (0:ℝ) ≤ -u0 - u1 - u2 - u3 - u4 - u5 := by linear_combination c0 - h15 + ex18
    have h17 : y1 = u0*u1 + u1*u2 := by linear_combination ey1 + ex23 + ex24
    have h18 : y2 = u0*u1 + u1*u2 + u2*u3 := by linear_combination ey2 + ex25 + h17
    have h19 : y3 = u0*u1 + u1*u2 + u2*u3 + u3*u4 := by linear_combination ey3 + ex26 + h18
    have h20 : y4 = u0*u1 + u1*u2 + u2*u3 + u3*u4 + u4*u5 := by linear_combination ey4 + ex27 + h19
    have h21 : x20 = 0 := by linear_combination (ex20b c0) + ex18
    have h22 : x21 = 1 := by linear_combination ex21 + ex19 - h21
    have h23 : x22 = 2 := by linear_combination ex22 + ex19 + h22
    have h24 : y5 = 1 := by linear_combination ey5 + h23 - ey0
    have h25 : y6 = u0*u1 + u1*u2 + u2*u3 + u3*u4 + u4*u5 := by linear_combination ey6 + (y5)*h20 + (u0*u1 + u1*u2 + u2*u3 + u3*u4 + u4*u5)*h24
    have h26 : (0:ℝ) ≤ -u0*u1 - u1*u2 - u2*u3 - u3*u4 - u4*u5 := by linear_combination 4/5*h0 + 4/5*h16 + 4/5*(mul_nonneg h10 h9) + 1/5*(mul_nonneg h8 h11) + 3/5*(mul_nonneg h8 h7) + 2/5*(mul_nonneg h6 h9) + 2/5*(mul_nonneg h6 h5) + 3/5*(mul_nonneg h4 h7) + (mul_nonneg h2 h1) + 1/5*(mul_nonneg h4 h3) + 4/5*(mul_nonneg h2 h5)
    have h27 : y6 ≤ y7 := by linear_combination h26 + h25 - ey7
    have h28 : (0:ℝ) ≤ u0*u1 + u1*u2 + u2*u3 + u3*u4 + u4*u5 := by linear_combination (mul_nonneg h8 h10) + (mul_nonneg h6 h8) + (mul_nonneg h4 h6) + (mul_nonneg h0 h2) + (mul_nonneg h2 h4)
    have h29 : y7 ≤ y6 := by linear_combination h28 + ey7 - h25
    exact (le_antisymm h27 h29)

/-- separated strips have no crossing bends -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 6) + ((n 5) + ((n 4) + ((n 2) + (n 3))))) * ((n 0) - (1:ℝ))) = (0:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (1:ℝ) _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 13 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 1 14 (.bin .add 9 13) rfl rfl) (Graph.row wf s u 2 15 (.bin .add 10 14) rfl rfl) (Graph.row wf s u 3 16 (.bin .add 11 15) rfl rfl) (Graph.row wf s u 4 17 (.bin .add 12 16) rfl rfl) (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 7 20 (.ite .gt 17 18 19 18) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 7 20 (.ite .gt 17 18 19 18) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 8 21 (.bin .sub 19 20) rfl rfl) (Graph.row wf s u 9 22 (.bin .add 19 21) rfl rfl) (Graph.row wf s u 10 23 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 11 24 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 12 25 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 13 26 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 14 27 (.bin .mul 11 12) rfl rfl) (h.get 0 ⟨.ge, 7, 18⟩ rfl) (h.get 1 ⟨.le, 7, 18⟩ rfl) (h.get 2 ⟨.ge, 8, 18⟩ rfl) (h.get 3 ⟨.le, 8, 19⟩ rfl) (h.get 4 ⟨.ge, 9, 18⟩ rfl) (h.get 5 ⟨.le, 9, 19⟩ rfl) (h.get 6 ⟨.ge, 10, 18⟩ rfl) (h.get 7 ⟨.le, 10, 19⟩ rfl) (h.get 8 ⟨.ge, 11, 18⟩ rfl) (h.get 9 ⟨.le, 11, 19⟩ rfl) (h.get 10 ⟨.ge, 12, 18⟩ rfl) (h.get 11 ⟨.le, 12, 19⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core4 (u0 u1 x18 x19 x23 y0 y1 y2 y3 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex23 : x23 = (u0 * u1))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x18 + ((0:ℕ):ℝ)/2^0)
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u1))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (u0 - y2))
    : x23 ≤ y3 := by
  have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex18
  have h1 : (0:ℝ) ≤ -u0 := by linear_combination g1 + ex18
  have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex18
  have h3 : (0:ℝ) ≤ 1 - u1 := by linear_combination g3 + ex19
  have h4 : (0:ℝ) ≤ -u0 + u1 := by linear_combination h1 + h2
  have h5 : y0 ≤ y1 := by linear_combination h4 + ey0 - ey1
  have h6 : y2 = 0 := by linear_combination (max_no ey2 h5) + ey1
  have h7 : y3 = u0 := by linear_combination ey3 - h6
  have h8 : (0:ℝ) ≤ u0 - u0*u1 := by linear_combination (mul_nonneg h0 h3)
  have h9 : x23 ≤ y3 := by linear_combination h8 + ex23 - h7
  exact h9

/-- bend 0 requires both ties -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 2) ≤ ((u 0) - (max ((u 0) - (u 1)) (0:ℝ)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.input wf s u 1 8 rfl rfl)]
  exact core4 (g.valR s u 7) (g.valR s u 8) (g.valR s u 18) (g.valR s u 19) (g.valR s u 23) _ (0:ℝ) _ _ (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 10 23 (.bin .mul 7 8) rfl rfl) (h.get 0 ⟨.ge, 7, 18⟩ rfl) (h.get 1 ⟨.le, 7, 18⟩ rfl) (h.get 2 ⟨.ge, 8, 18⟩ rfl) (h.get 3 ⟨.le, 8, 19⟩ rfl) rfl (by norm_num) rfl rfl

theorem core5 (u0 u1 x18 x19 x23 y0 y1 y2 y3 y4 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex23 : x23 = (u0 * u1))
    (g0 : x18 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x18 + ((0:ℕ):ℝ)/2^0)
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 + u1))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (max y2 y3))
    : y4 ≤ x23 := by
  have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex18
  have h1 : (0:ℝ) ≤ -u0 := by linear_combination g1 + ex18
  have h2 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex18
  have h3 : (0:ℝ) ≤ 1 - u1 := by linear_combination g3 + ex19
  have h4 : y2 = -1 + u0 + u1 := by linear_combination ey2 + ey0 - ey1
  have h5 : (0:ℝ) ≤ 1 - u0 - u1 := by linear_combination h1 + h3
  have h6 : y2 ≤ y3 := by linear_combination h5 + h4 - ey3
  have h7 : y4 = 0 := by linear_combination (max_no ey4 h6) + ey3
  have h8 : (0:ℝ) ≤ u0*u1 := by linear_combination (mul_nonneg h0 h2)
  have h9 : y4 ≤ x23 := by linear_combination h8 + h7 - ex23
  exact h9

/-- bend 0 lower bound -/
def Fact5 (s u n : Nat → ℝ) : Prop := (max (((u 0) + (u 1)) - (1:ℝ)) (0:ℝ)) ≤ (n 2)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.input wf s u 1 8 rfl rfl)]
  exact core5 (g.valR s u 7) (g.valR s u 8) (g.valR s u 18) (g.valR s u 19) (g.valR s u 23) _ (1:ℝ) _ (0:ℝ) _ (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 10 23 (.bin .mul 7 8) rfl rfl) (h.get 0 ⟨.ge, 7, 18⟩ rfl) (h.get 1 ⟨.le, 7, 18⟩ rfl) (h.get 2 ⟨.ge, 8, 18⟩ rfl) (h.get 3 ⟨.le, 8, 19⟩ rfl) rfl (by norm_num) rfl (by norm_num) rfl

theorem core6 (u1 u2 x18 x19 x24 y0 y1 y2 y3 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (u1 * u2))
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u1 - u2))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (u1 - y2))
    : x24 ≤ y3 := by
  rcases lt_or_ge y0 y1 with c0 | c0
  · have h0 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex18
    have h3 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex19
    have h5 : y2 = 0 := by linear_combination (max_no ey2 c0.le) + ey1
    have h6 : y3 = u1 := by linear_combination ey3 - h5
    have h7 : (0:ℝ) ≤ u1 - u1*u2 := by linear_combination (mul_nonneg h0 h3)
    have h8 : x24 ≤ y3 := by linear_combination h7 + ex24 - h6
    exact h8
  · have h1 : (0:ℝ) ≤ 1 - u1 := by linear_combination g3 + ex19
    have h2 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex18
    have h5 : y2 = u1 - u2 := by linear_combination (max_yes ey2 c0) + ey0
    have h6 : y3 = u2 := by linear_combination ey3 - h5
    have h7 : (0:ℝ) ≤ -u1*u2 + u2 := by linear_combination (mul_nonneg h2 h1)
    have h8 : x24 ≤ y3 := by linear_combination h7 + ex24 - h6
    exact h8

/-- bend 1 requires both ties -/
def Fact6 (s u n : Nat → ℝ) : Prop := (n 3) ≤ ((u 1) - (max ((u 1) - (u 2)) (0:ℝ)))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.input wf s u 2 9 rfl rfl)]
  exact core6 (g.valR s u 8) (g.valR s u 9) (g.valR s u 18) (g.valR s u 19) (g.valR s u 24) _ (0:ℝ) _ _ (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 11 24 (.bin .mul 8 9) rfl rfl) (h.get 2 ⟨.ge, 8, 18⟩ rfl) (h.get 3 ⟨.le, 8, 19⟩ rfl) (h.get 4 ⟨.ge, 9, 18⟩ rfl) (h.get 5 ⟨.le, 9, 19⟩ rfl) rfl (by norm_num) rfl rfl

theorem core7 (u1 u2 x18 x19 x24 y0 y1 y2 y3 y4 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (u1 * u2))
    (g2 : x18 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g4 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u1 + u2))
    (ey2 : y2 = (y1 - y0))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (max y2 y3))
    : y4 ≤ x24 := by
  rcases lt_or_ge y2 y3 with c0 | c0
  · have h0 : (0:ℝ) ≤ u1 := by linear_combination g2 - ex18
    have h2 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex18
    have h6 : y4 = 0 := by linear_combination (max_no ey4 c0.le) + ey3
    have h7 : (0:ℝ) ≤ u1*u2 := by linear_combination (mul_nonneg h0 h2)
    have h8 : y4 ≤ x24 := by linear_combination h7 + h6 - ex24
    exact h8
  · have h1 : (0:ℝ) ≤ 1 - u1 := by linear_combination g3 + ex19
    have h3 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex19
    have h4 : y2 = -1 + u1 + u2 := by linear_combination ey2 + ey1 - ey0
    have h6 : y4 = -1 + u1 + u2 := by linear_combination (max_yes ey4 c0) + h4
    have h7 : (0:ℝ) ≤ 1 - u1 + u1*u2 - u2 := by linear_combination (mul_nonneg h1 h3)
    have h8 : y4 ≤ x24 := by linear_combination h7 + h6 - ex24
    exact h8

/-- bend 1 lower bound -/
def Fact7 (s u n : Nat → ℝ) : Prop := (max (((u 1) + (u 2)) - (1:ℝ)) (0:ℝ)) ≤ (n 3)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.input wf s u 2 9 rfl rfl)]
  exact core7 (g.valR s u 8) (g.valR s u 9) (g.valR s u 18) (g.valR s u 19) (g.valR s u 24) (1:ℝ) _ _ (0:ℝ) _ (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 11 24 (.bin .mul 8 9) rfl rfl) (h.get 2 ⟨.ge, 8, 18⟩ rfl) (h.get 3 ⟨.le, 8, 19⟩ rfl) (h.get 4 ⟨.ge, 9, 18⟩ rfl) (h.get 5 ⟨.le, 9, 19⟩ rfl) (by norm_num) rfl rfl (by norm_num) rfl

theorem core8 (u2 u3 x18 x19 x25 y0 y1 y2 y3 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (u2 * u3))
    (g4 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u2 - u3))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (u2 - y2))
    : x25 ≤ y3 := by
  rcases lt_or_ge y0 y1 with c0 | c0
  · have h0 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex18
    have h3 : (0:ℝ) ≤ 1 - u3 := by linear_combination g7 + ex19
    have h5 : y2 = 0 := by linear_combination (max_no ey2 c0.le) + ey1
    have h6 : y3 = u2 := by linear_combination ey3 - h5
    have h7 : (0:ℝ) ≤ u2 - u2*u3 := by linear_combination (mul_nonneg h0 h3)
    have h8 : x25 ≤ y3 := by linear_combination h7 + ex25 - h6
    exact h8
  · have h1 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex19
    have h2 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex18
    have h5 : y2 = u2 - u3 := by linear_combination (max_yes ey2 c0) + ey0
    have h6 : y3 = u3 := by linear_combination ey3 - h5
    have h7 : (0:ℝ) ≤ -u2*u3 + u3 := by linear_combination (mul_nonneg h2 h1)
    have h8 : x25 ≤ y3 := by linear_combination h7 + ex25 - h6
    exact h8

/-- bend 2 requires both ties -/
def Fact8 (s u n : Nat → ℝ) : Prop := (n 4) ≤ ((u 2) - (max ((u 2) - (u 3)) (0:ℝ)))

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.input wf s u 2 9 rfl rfl), ← (Graph.input wf s u 3 10 rfl rfl)]
  exact core8 (g.valR s u 9) (g.valR s u 10) (g.valR s u 18) (g.valR s u 19) (g.valR s u 25) _ (0:ℝ) _ _ (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 12 25 (.bin .mul 9 10) rfl rfl) (h.get 4 ⟨.ge, 9, 18⟩ rfl) (h.get 5 ⟨.le, 9, 19⟩ rfl) (h.get 6 ⟨.ge, 10, 18⟩ rfl) (h.get 7 ⟨.le, 10, 19⟩ rfl) rfl (by norm_num) rfl rfl

theorem core9 (u2 u3 x18 x19 x25 y0 y1 y2 y3 y4 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (u2 * u3))
    (g4 : x18 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g6 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u2 + u3))
    (ey2 : y2 = (y1 - y0))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (max y2 y3))
    : y4 ≤ x25 := by
  rcases lt_or_ge y2 y3 with c0 | c0
  · have h0 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex18
    have h2 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex18
    have h6 : y4 = 0 := by linear_combination (max_no ey4 c0.le) + ey3
    have h7 : (0:ℝ) ≤ u2*u3 := by linear_combination (mul_nonneg h0 h2)
    have h8 : y4 ≤ x25 := by linear_combination h7 + h6 - ex25
    exact h8
  · have h1 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex19
    have h3 : (0:ℝ) ≤ 1 - u3 := by linear_combination g7 + ex19
    have h4 : y2 = -1 + u2 + u3 := by linear_combination ey2 + ey1 - ey0
    have h6 : y4 = -1 + u2 + u3 := by linear_combination (max_yes ey4 c0) + h4
    have h7 : (0:ℝ) ≤ 1 - u2 + u2*u3 - u3 := by linear_combination (mul_nonneg h1 h3)
    have h8 : y4 ≤ x25 := by linear_combination h7 + h6 - ex25
    exact h8

/-- bend 2 lower bound -/
def Fact9 (s u n : Nat → ℝ) : Prop := (max (((u 2) + (u 3)) - (1:ℝ)) (0:ℝ)) ≤ (n 4)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 2 9 rfl rfl), ← (Graph.input wf s u 3 10 rfl rfl)]
  exact core9 (g.valR s u 9) (g.valR s u 10) (g.valR s u 18) (g.valR s u 19) (g.valR s u 25) (1:ℝ) _ _ (0:ℝ) _ (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 12 25 (.bin .mul 9 10) rfl rfl) (h.get 4 ⟨.ge, 9, 18⟩ rfl) (h.get 5 ⟨.le, 9, 19⟩ rfl) (h.get 6 ⟨.ge, 10, 18⟩ rfl) (h.get 7 ⟨.le, 10, 19⟩ rfl) (by norm_num) rfl rfl (by norm_num) rfl

theorem core10 (u3 u4 x18 x19 x26 y0 y1 y2 y3 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = (u3 * u4))
    (g6 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u3 - u4))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (u3 - y2))
    : x26 ≤ y3 := by
  rcases lt_or_ge y0 y1 with c0 | c0
  · have h0 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex18
    have h3 : (0:ℝ) ≤ 1 - u4 := by linear_combination g9 + ex19
    have h5 : y2 = 0 := by linear_combination (max_no ey2 c0.le) + ey1
    have h6 : y3 = u3 := by linear_combination ey3 - h5
    have h7 : (0:ℝ) ≤ u3 - u3*u4 := by linear_combination (mul_nonneg h0 h3)
    have h8 : x26 ≤ y3 := by linear_combination h7 + ex26 - h6
    exact h8
  · have h1 : (0:ℝ) ≤ 1 - u3 := by linear_combination g7 + ex19
    have h2 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex18
    have h5 : y2 = u3 - u4 := by linear_combination (max_yes ey2 c0) + ey0
    have h6 : y3 = u4 := by linear_combination ey3 - h5
    have h7 : (0:ℝ) ≤ -u3*u4 + u4 := by linear_combination (mul_nonneg h2 h1)
    have h8 : x26 ≤ y3 := by linear_combination h7 + ex26 - h6
    exact h8

/-- bend 3 requires both ties -/
def Fact10 (s u n : Nat → ℝ) : Prop := (n 5) ≤ ((u 3) - (max ((u 3) - (u 4)) (0:ℝ)))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.input wf s u 3 10 rfl rfl), ← (Graph.input wf s u 4 11 rfl rfl)]
  exact core10 (g.valR s u 10) (g.valR s u 11) (g.valR s u 18) (g.valR s u 19) (g.valR s u 26) _ (0:ℝ) _ _ (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 26 (.bin .mul 10 11) rfl rfl) (h.get 6 ⟨.ge, 10, 18⟩ rfl) (h.get 7 ⟨.le, 10, 19⟩ rfl) (h.get 8 ⟨.ge, 11, 18⟩ rfl) (h.get 9 ⟨.le, 11, 19⟩ rfl) rfl (by norm_num) rfl rfl

theorem core11 (u3 u4 x18 x19 x26 y0 y1 y2 y3 y4 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = (u3 * u4))
    (g6 : x18 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g8 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u3 + u4))
    (ey2 : y2 = (y1 - y0))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (max y2 y3))
    : y4 ≤ x26 := by
  rcases lt_or_ge y2 y3 with c0 | c0
  · have h0 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex18
    have h2 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex18
    have h6 : y4 = 0 := by linear_combination (max_no ey4 c0.le) + ey3
    have h7 : (0:ℝ) ≤ u3*u4 := by linear_combination (mul_nonneg h0 h2)
    have h8 : y4 ≤ x26 := by linear_combination h7 + h6 - ex26
    exact h8
  · have h1 : (0:ℝ) ≤ 1 - u3 := by linear_combination g7 + ex19
    have h3 : (0:ℝ) ≤ 1 - u4 := by linear_combination g9 + ex19
    have h4 : y2 = -1 + u3 + u4 := by linear_combination ey2 + ey1 - ey0
    have h6 : y4 = -1 + u3 + u4 := by linear_combination (max_yes ey4 c0) + h4
    have h7 : (0:ℝ) ≤ 1 - u3 + u3*u4 - u4 := by linear_combination (mul_nonneg h1 h3)
    have h8 : y4 ≤ x26 := by linear_combination h7 + h6 - ex26
    exact h8

/-- bend 3 lower bound -/
def Fact11 (s u n : Nat → ℝ) : Prop := (max (((u 3) + (u 4)) - (1:ℝ)) (0:ℝ)) ≤ (n 5)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.input wf s u 3 10 rfl rfl), ← (Graph.input wf s u 4 11 rfl rfl)]
  exact core11 (g.valR s u 10) (g.valR s u 11) (g.valR s u 18) (g.valR s u 19) (g.valR s u 26) (1:ℝ) _ _ (0:ℝ) _ (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 13 26 (.bin .mul 10 11) rfl rfl) (h.get 6 ⟨.ge, 10, 18⟩ rfl) (h.get 7 ⟨.le, 10, 19⟩ rfl) (h.get 8 ⟨.ge, 11, 18⟩ rfl) (h.get 9 ⟨.le, 11, 19⟩ rfl) (by norm_num) rfl rfl (by norm_num) rfl

theorem core12 (u4 u5 x18 x19 x27 y0 y1 y2 y3 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = (u4 * u5))
    (g8 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u4 - u5))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (u4 - y2))
    : x27 ≤ y3 := by
  rcases lt_or_ge y0 y1 with c0 | c0
  · have h0 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex18
    have h3 : (0:ℝ) ≤ 1 - u5 := by linear_combination g11 + ex19
    have h5 : y2 = 0 := by linear_combination (max_no ey2 c0.le) + ey1
    have h6 : y3 = u4 := by linear_combination ey3 - h5
    have h7 : (0:ℝ) ≤ u4 - u4*u5 := by linear_combination (mul_nonneg h0 h3)
    have h8 : x27 ≤ y3 := by linear_combination h7 + ex27 - h6
    exact h8
  · have h1 : (0:ℝ) ≤ 1 - u4 := by linear_combination g9 + ex19
    have h2 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex18
    have h5 : y2 = u4 - u5 := by linear_combination (max_yes ey2 c0) + ey0
    have h6 : y3 = u5 := by linear_combination ey3 - h5
    have h7 : (0:ℝ) ≤ -u4*u5 + u5 := by linear_combination (mul_nonneg h2 h1)
    have h8 : x27 ≤ y3 := by linear_combination h7 + ex27 - h6
    exact h8

/-- bend 4 requires both ties -/
def Fact12 (s u n : Nat → ℝ) : Prop := (n 6) ≤ ((u 4) - (max ((u 4) - (u 5)) (0:ℝ)))

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.input wf s u 4 11 rfl rfl), ← (Graph.input wf s u 5 12 rfl rfl)]
  exact core12 (g.valR s u 11) (g.valR s u 12) (g.valR s u 18) (g.valR s u 19) (g.valR s u 27) _ (0:ℝ) _ _ (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 14 27 (.bin .mul 11 12) rfl rfl) (h.get 8 ⟨.ge, 11, 18⟩ rfl) (h.get 9 ⟨.le, 11, 19⟩ rfl) (h.get 10 ⟨.ge, 12, 18⟩ rfl) (h.get 11 ⟨.le, 12, 19⟩ rfl) rfl (by norm_num) rfl rfl

theorem core13 (u4 u5 x18 x19 x27 y0 y1 y2 y3 y4 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = (u4 * u5))
    (g8 : x18 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (g10 : x18 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x19 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u4 + u5))
    (ey2 : y2 = (y1 - y0))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (max y2 y3))
    : y4 ≤ x27 := by
  rcases lt_or_ge y2 y3 with c0 | c0
  · have h0 : (0:ℝ) ≤ u4 := by linear_combination g8 - ex18
    have h2 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex18
    have h6 : y4 = 0 := by linear_combination (max_no ey4 c0.le) + ey3
    have h7 : (0:ℝ) ≤ u4*u5 := by linear_combination (mul_nonneg h0 h2)
    have h8 : y4 ≤ x27 := by linear_combination h7 + h6 - ex27
    exact h8
  · have h1 : (0:ℝ) ≤ 1 - u4 := by linear_combination g9 + ex19
    have h3 : (0:ℝ) ≤ 1 - u5 := by linear_combination g11 + ex19
    have h4 : y2 = -1 + u4 + u5 := by linear_combination ey2 + ey1 - ey0
    have h6 : y4 = -1 + u4 + u5 := by linear_combination (max_yes ey4 c0) + h4
    have h7 : (0:ℝ) ≤ 1 - u4 + u4*u5 - u5 := by linear_combination (mul_nonneg h1 h3)
    have h8 : y4 ≤ x27 := by linear_combination h7 + h6 - ex27
    exact h8

/-- bend 4 lower bound -/
def Fact13 (s u n : Nat → ℝ) : Prop := (max (((u 4) + (u 5)) - (1:ℝ)) (0:ℝ)) ≤ (n 6)

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  rw [← (Graph.input wf s u 4 11 rfl rfl), ← (Graph.input wf s u 5 12 rfl rfl)]
  exact core13 (g.valR s u 11) (g.valR s u 12) (g.valR s u 18) (g.valR s u 19) (g.valR s u 27) (1:ℝ) _ _ (0:ℝ) _ (Graph.row wf s u 5 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 19 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 14 27 (.bin .mul 11 12) rfl rfl) (h.get 8 ⟨.ge, 11, 18⟩ rfl) (h.get 9 ⟨.le, 11, 19⟩ rfl) (h.get 10 ⟨.ge, 12, 18⟩ rfl) (h.get 11 ⟨.le, 12, 19⟩ rfl) (by norm_num) rfl rfl (by norm_num) rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s) ∧
    Fact8 s u (g.stepR u s) ∧
    Fact9 s u (g.stepR u s) ∧
    Fact10 s u (g.stepR u s) ∧
    Fact11 s u (g.stepR u s) ∧
    Fact12 s u (g.stepR u s) ∧
    Fact13 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 13 15])
def gStep : StepCert := ⟨100, gPlan, [(0, 786433, 71), (1, 524289, 72), (2, 0, 0), (3, 524289, 72), (4, 524289, 72), (5, 524289, 72), (6, 524289, 72)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0)], [(7, 819201, 68)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(786433, 71), (524289, 72), (0, 0), (524289, 72), (524289, 72), (524289, 72), (524289, 72)], [(7, 819201, 68)], 1, [(786433, 71), (524289, 72), (0, 0), (524289, 72), (524289, 72), (524289, 72), (524289, 72)], [(7, 819201, 68)]⟩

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
def stepSource : Source := ⟨7, 0, 6, [
    .act 0,
    .act 1,
    .act 2,
    .act 3,
    .act 4,
    .act 5,
    .bin .add 0 1,
    .bin .add 2 6,
    .bin .add 3 7,
    .bin .add 4 8,
    .bin .add 5 9,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 10 11 12 11,
    .bin .sub 12 13,
    .bin .add 12 14,
    .bin .mul 0 1,
    .bin .mul 1 2,
    .bin .mul 2 3,
    .bin .mul 3 4,
    .bin .mul 4 5],
  [15, 14, 16, 17, 18, 19, 20], [⟨.ge, 0, 11⟩, ⟨.le, 0, 11⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 12⟩, ⟨.ge, 4, 11⟩, ⟨.le, 4, 12⟩, ⟨.ge, 5, 11⟩, ⟨.le, 5, 12⟩]⟩
def stepIds : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
