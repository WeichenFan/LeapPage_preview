import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨8, 3, [
    .lit 0x0000000000000000 (0) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1],
  [8, 1, 9, 10, 4, 11, 6, 11], [⟨.ge, 0, 12⟩, ⟨.le, 0, 13⟩, ⟨.ge, 1, 12⟩, ⟨.le, 1, 13⟩, ⟨.ge, 2, 12⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 13⟩, ⟨.ge, 4, 12⟩, ⟨.le, 4, 13⟩, ⟨.ge, 5, 12⟩, ⟨.le, 5, 13⟩, ⟨.ge, 6, 12⟩, ⟨.le, 6, 13⟩, ⟨.ge, 7, 12⟩, ⟨.le, 7, 13⟩, ⟨.ge, 8, 12⟩, ⟨.le, 8, 13⟩, ⟨.ge, 9, 12⟩, ⟨.le, 9, 13⟩, ⟨.ge, 10, 12⟩, ⟨.le, 10, 13⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 118, 99, 41, [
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
    .madw 7 1 64 5,
    .ldF 93 7 0,
    .ldF 23 7 8,
    .ldF 92 7 16,
    .ldF 91 7 24,
    .ldF 26 7 32,
    .ldF 90 7 40,
    .ldF 28 7 48,
    .ldF 98 7 56,
    .cvta 17 2,
    .madw 19 1 24 17,
    .ldF 30 19 0,
    .ldF 31 19 8,
    .ldF 32 19 16,
    .immF 54 13844065254536904704,
    .bit .ge 15 23 54,
    .imm32 117 1,
    .and32 16 117 15,
    .immF 56 4620693217682128896,
    .bit .le 19 23 56,
    .and32 20 16 19,
    .bit .ge 23 26 54,
    .and32 24 20 23,
    .bit .le 27 26 56,
    .and32 28 24 27,
    .bit .ge 31 28 54,
    .and32 32 28 31,
    .bit .le 35 28 56,
    .and32 36 32 35,
    .bit .ge 39 30 54,
    .and32 40 36 39,
    .bit .le 43 30 56,
    .and32 44 40 43,
    .bit .ge 47 31 54,
    .and32 48 44 47,
    .bit .le 51 31 56,
    .and32 52 48 51,
    .bit .ge 55 32 54,
    .and32 56 52 55,
    .bit .le 59 32 56,
    .and32 60 56 59,
    .setpK .lt 2 8 1,
    .movF 97 90], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 117 1,
    .imm32 115 0,
    .movF 97 98], .next⟩,
  ⟨some 3, true, [
    .and32 66 117 60,
    .immF 74 13844065254536904704,
    .bit .ge 69 93 74,
    .and32 70 66 69,
    .immF 76 4620693217682128896,
    .bit .le 73 93 76,
    .and32 74 70 73,
    .bit .ge 77 92 74,
    .and32 78 74 77,
    .bit .le 81 92 76,
    .and32 82 78 81,
    .bit .ge 85 91 74,
    .and32 86 82 85,
    .bit .le 89 91 76,
    .and32 90 86 89,
    .bit .ge 93 90 74,
    .and32 94 90 93,
    .bit .le 97 90 76,
    .and32 98 94 97,
    .bit .ge 101 97 74,
    .and32 102 98 101,
    .bit .le 105 97 76,
    .and32 117 102 105,
    .add32 115 115 1,
    .setpR .lt 3 115 8,
    .immF 97 0,
    .movF 90 97,
    .movF 91 32,
    .movF 92 31,
    .movF 93 30,
    .movF 98 97], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 24 3,
    .madw 26 1 64 24,
    .cvta 28 4,
    .madw 30 1 4 28,
    .stF 26 0 93,
    .stF 26 8 23,
    .stF 26 16 92,
    .stF 26 24 91,
    .stF 26 32 26,
    .stF 26 40 97,
    .stF 26 48 28,
    .stF 26 56 98,
    .st32 30 0 117], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 4, 6, 8, 9, 10, 11, 12, 13],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 8, 9, 10, 0, 2, 0, 0, 0, 3, 0, 8, 0, 9, 0, 12, 0, 13, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 0, 0],
  [0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 4, 0, 5, 0, 6, 0, 7, 0, 10, 0, 11, 0, 14, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(93, (.val 0)), (92, (.val 2)), (91, (.val 3)), (90, (.val 5)), (97, (.val 7)), (32, (.val 10)), (31, (.val 9)), (30, (.val 8)), (23, (.val 1)), (26, (.val 4)), (28, (.val 6))], [(117, (.flg true 0)), (60, (.flg false 4141836)), (115, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(93, (.val 0)), (23, (.val 1)), (92, (.val 2)), (91, (.val 3)), (26, (.val 4)), (97, (.val 5)), (28, (.val 6)), (98, (.val 7))], [(1, .env), (117, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 x11 n0 n2 n3 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (en0 : n0 = u0)
    (en2 : n2 = u1)
    (en3 : n3 = u2)
    (ey0 : y0 = (n0 - u0))
    (ey1 : y1 = (n2 - u1))
    (ey2 : y2 = (n3 - u2))
    (ey3 : y3 = (y0 * y0))
    (ey4 : y4 = (y1 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (y2 * y2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (x11 * x11))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (x11 * x11))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y11 = y12 := by
  have h6 : y0 = 0 := by linear_combination ey0 + en0
  have h7 : y1 = 0 := by linear_combination ey1 + en2
  have h8 : y2 = 0 := by linear_combination ey2 + en3
  have h9 : y3 = 0 := by linear_combination ey3 + (y0)*h6 + (0)*h6
  have h10 : y4 = 0 := by linear_combination ey4 + (y1)*h7 + (0)*h7
  have h11 : y5 = 0 := by linear_combination ey5 + h9 + h10
  have h12 : y6 = 0 := by linear_combination ey6 + (y2)*h8 + (0)*h8
  have h13 : y7 = 0 := by linear_combination ey7 + h11 + h12
  have h14 : y8 = 0 := by linear_combination ey8 + (x11)*ex11 + (0)*ex11
  have h15 : y9 = 0 := by linear_combination ey9 + h13 + h14
  have h16 : y10 = 0 := by linear_combination ey10 + (x11)*ex11 + (0)*ex11
  have h17 : y11 = 0 := by linear_combination ey11 + h15 + h16
  have h18 : y11 = y12 := by linear_combination h17 - ey12
  exact h18

/-- Target and reset residual -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((((((n 0) - (u 0)) * ((n 0) - (u 0))) + (((n 2) - (u 1)) * ((n 2) - (u 1)))) + (((n 3) - (u 2)) * ((n 3) - (u 2)))) + ((n 5) * (n 5))) + ((n 7) * (n 7))) = (0:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 8 rfl rfl), ← (Graph.input wf s u 1 9 rfl rfl), ← (Graph.input wf s u 2 10 rfl rfl)]
  exact core0 (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core1 (s1 s4 s6 n1 n4 n6 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (en1 : n1 = s1)
    (en4 : n4 = s4)
    (en6 : n6 = s6)
    (ey0 : y0 = (n1 - s1))
    (ey1 : y1 = (n4 - s4))
    (ey2 : y2 = (n6 - s6))
    (ey3 : y3 = (y0 * y0))
    (ey4 : y4 = (y1 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (y2 * y2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y7 = y8 := by
  have h6 : y0 = 0 := by linear_combination ey0 + en1
  have h7 : y1 = 0 := by linear_combination ey1 + en4
  have h8 : y2 = 0 := by linear_combination ey2 + en6
  have h9 : y3 = 0 := by linear_combination ey3 + (y0)*h6 + (0)*h6
  have h10 : y4 = 0 := by linear_combination ey4 + (y1)*h7 + (0)*h7
  have h11 : y5 = 0 := by linear_combination ey5 + h9 + h10
  have h12 : y6 = 0 := by linear_combination ey6 + (y2)*h8 + (0)*h8
  have h13 : y7 = 0 := by linear_combination ey7 + h11 + h12
  have h14 : y7 = y8 := by linear_combination h13 - ey8
  exact h14

/-- Preservation residual -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((((n 1) - (s 1)) * ((n 1) - (s 1))) + (((n 4) - (s 4)) * ((n 4) - (s 4)))) + (((n 6) - (s 6)) * ((n 6) - (s 6)))) = (0:ℝ)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 6 rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 4) (g.valR s u 6) _ _ _ _ _ _ _ _ _ _ _ (0:ℝ) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core2 (s0 s1 s2 s3 u0 u1 u2 n0 n1 n2 n3 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (en0 : n0 = u0)
    (en1 : n1 = s1)
    (en2 : n2 = u1)
    (en3 : n3 = u2)
    (ey0 : y0 = (n0 * n0))
    (ey1 : y1 = (n1 * n1))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (n2 * n2))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (n3 * n3))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (s0 * s0))
    (ey8 : y8 = (s2 * s2))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (s3 * s3))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (y6 + y11))
    (ey13 : y13 = (s1 * s1))
    (ey14 : y14 = (y7 + y13))
    (ey15 : y15 = (y8 + y14))
    (ey16 : y16 = (y10 + y15))
    (ey17 : y17 = (u0 * u0))
    (ey18 : y18 = (u1 * u1))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (u2 * u2))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (y16 + y21))
    : y12 = y22 := by
  have h14 : y0 = u0^(2:ℕ) := by linear_combination ey0 + (n0)*en0 + (u0)*en0
  have h15 : y1 = s1^(2:ℕ) := by linear_combination ey1 + (n1)*en1 + (s1)*en1
  have h16 : y2 = s1^(2:ℕ) + u0^(2:ℕ) := by linear_combination ey2 + h14 + h15
  have h17 : y3 = u1^(2:ℕ) := by linear_combination ey3 + (n2)*en2 + (u1)*en2
  have h18 : y4 = s1^(2:ℕ) + u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey4 + h16 + h17
  have h19 : y5 = u2^(2:ℕ) := by linear_combination ey5 + (n3)*en3 + (u2)*en3
  have h20 : y6 = s1^(2:ℕ) + u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey6 + h18 + h19
  have h21 : y9 = s0^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey9 + ey7 + ey8
  have h22 : y11 = s0^(2:ℕ) + s2^(2:ℕ) + s3^(2:ℕ) := by linear_combination ey11 + h21 + ey10
  have h23 : y14 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ey14 + ey7 + ey13
  have h24 : y15 = s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey15 + ey8 + h23
  have h25 : y16 = s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ) + s3^(2:ℕ) := by linear_combination ey16 + ey10 + h24
  have h26 : y19 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey19 + ey17 + ey18
  have h27 : y21 = u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey21 + h26 + ey20
  have h28 : y12 = s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ) + s3^(2:ℕ) + u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey12 + h20 + h22
  have h29 : y22 = s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ) + s3^(2:ℕ) + u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey22 + h25 + h27
  have h30 : y12 = y22 := by linear_combination h28 - h29
  exact h30

/-- Target replacement balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((((((n 0) * (n 0)) + ((n 1) * (n 1))) + ((n 2) * (n 2))) + ((n 3) * (n 3))) + ((((s 0) * (s 0)) + ((s 2) * (s 2))) + ((s 3) * (s 3)))) = ((((s 3) * (s 3)) + (((s 2) * (s 2)) + (((s 0) * (s 0)) + ((s 1) * (s 1))))) + ((((u 0) * (u 0)) + ((u 1) * (u 1))) + ((u 2) * (u 2))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 8 rfl rfl), ← (Graph.input wf s u 1 9 rfl rfl), ← (Graph.input wf s u 2 10 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s4 s5 s6 s7 x11 n4 n6 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 : ℝ)
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (en4 : n4 = s4)
    (en6 : n6 = s6)
    (ey0 : y0 = (n4 - s4))
    (ey1 : y1 = (n6 - s6))
    (ey2 : y2 = (x11 - s5))
    (ey3 : y3 = (x11 - s7))
    (ey4 : y4 = (x11 * x11))
    (ey5 : y5 = (x11 * x11))
    (ey6 : y6 = (y0 * y0))
    (ey7 : y7 = (y1 * y1))
    (ey8 : y8 = (n4 * n4))
    (ey9 : y9 = (y4 + y8))
    (ey10 : y10 = (n6 * n6))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (y5 + y11))
    (ey13 : y13 = (y2 * y2))
    (ey14 : y14 = (y6 + y13))
    (ey15 : y15 = (y7 + y14))
    (ey16 : y16 = (y3 * y3))
    (ey17 : y17 = (y15 + y16))
    (ey18 : y18 = (y12 + y17))
    (ey19 : y19 = (s4 * s4))
    (ey20 : y20 = (s5 * s5))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (s6 * s6))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (s7 * s7))
    (ey25 : y25 = (y23 + y24))
    : y18 = y25 := by
  have h8 : y4 = 0 := by linear_combination ey4 + (x11)*ex11 + (0)*ex11
  have h9 : y8 = s4^(2:ℕ) := by linear_combination ey8 + (n4)*en4 + (s4)*en4
  have h10 : y9 = s4^(2:ℕ) := by linear_combination ey9 + h8 + h9
  have h11 : y10 = s6^(2:ℕ) := by linear_combination ey10 + (n6)*en6 + (s6)*en6
  have h12 : y11 = s4^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey11 + h10 + h11
  have h13 : y1 = 0 := by linear_combination ey1 + en6
  have h14 : y7 = 0 := by linear_combination ey7 + (y1)*h13 + (0)*h13
  have h15 : y0 = 0 := by linear_combination ey0 + en4
  have h16 : y6 = 0 := by linear_combination ey6 + (y0)*h15 + (0)*h15
  have h17 : y2 = -s5 := by linear_combination ey2 + ex11
  have h18 : y13 = s5^(2:ℕ) := by linear_combination ey13 + (y2)*h17 + (-s5)*h17
  have h19 : y14 = s5^(2:ℕ) := by linear_combination ey14 + h16 + h18
  have h20 : y15 = s5^(2:ℕ) := by linear_combination ey15 + h14 + h19
  have h21 : y3 = -s7 := by linear_combination ey3 + ex11
  have h22 : y16 = s7^(2:ℕ) := by linear_combination ey16 + (y3)*h21 + (-s7)*h21
  have h23 : y17 = s5^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey17 + h20 + h22
  have h24 : y21 = s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey21 + ey19 + ey20
  have h25 : y23 = s4^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey23 + h24 + ey22
  have h26 : y5 = 0 := by linear_combination ey5 + (x11)*ex11 + (0)*ex11
  have h27 : y12 = s4^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey12 + h26 + h12
  have h28 : y18 = s4^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey18 + h27 + h23
  have h29 : y25 = s4^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey25 + h25 + ey24
  have h30 : y18 = y25 := by linear_combination h28 - h29
  exact h30

/-- Counter projection balance -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((((n 7) * (n 7)) + ((((n 5) * (n 5)) + ((n 4) * (n 4))) + ((n 6) * (n 6)))) + (((((n 6) - (s 6)) * ((n 6) - (s 6))) + ((((n 4) - (s 4)) * ((n 4) - (s 4))) + (((n 5) - (s 5)) * ((n 5) - (s 5))))) + (((n 7) - (s 7)) * ((n 7) - (s 7))))) = (((((s 4) * (s 4)) + ((s 5) * (s 5))) + ((s 6) * (s 6))) + ((s 7) * (s 7)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 7 rfl)]
  exact core3 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 11) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s4 s5 s6 s7 x11 n4 n6 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (en4 : n4 = s4)
    (en6 : n6 = s6)
    (ey0 : y0 = (x11 * x11))
    (ey1 : y1 = (x11 * x11))
    (ey2 : y2 = (n4 * n4))
    (ey3 : y3 = (y0 + y2))
    (ey4 : y4 = (n6 * n6))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (y1 + y5))
    (ey7 : y7 = (s4 * s4))
    (ey8 : y8 = (s5 * s5))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (s6 * s6))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (s7 * s7))
    (ey13 : y13 = (y11 + y12))
    : y6 ≤ y13 := by
  have h8 : y1 = 0 := by linear_combination ey1 + (x11)*ex11 + (0)*ex11
  have h9 : y0 = 0 := by linear_combination ey0 + (x11)*ex11 + (0)*ex11
  have h10 : y2 = s4^(2:ℕ) := by linear_combination ey2 + (n4)*en4 + (s4)*en4
  have h11 : y3 = s4^(2:ℕ) := by linear_combination ey3 + h9 + h10
  have h12 : y4 = s6^(2:ℕ) := by linear_combination ey4 + (n6)*en6 + (s6)*en6
  have h13 : y5 = s4^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey5 + h11 + h12
  have h14 : y6 = s4^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey6 + h8 + h13
  have h15 : y9 = s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey9 + ey7 + ey8
  have h16 : y11 = s4^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey11 + h15 + ey10
  have h17 : y13 = s4^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey13 + h16 + ey12
  have h18 : (0:ℝ) ≤ s5^(2:ℕ) + s7^(2:ℕ) := by linear_combination (sq_nonneg (s5^(1:ℕ))) + (sq_nonneg (s7^(1:ℕ)))
  have h19 : y6 ≤ y13 := by linear_combination h18 + h14 - h17
  exact h19

/-- Counter squared norm cannot increase -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((n 7) * (n 7)) + ((((n 5) * (n 5)) + ((n 4) * (n 4))) + ((n 6) * (n 6)))) ≤ (((((s 4) * (s 4)) + ((s 5) * (s 5))) + ((s 6) * (s 6))) + ((s 7) * (s 7)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 7 rfl)]
  exact core4 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 11) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 11 3])
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [], 1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], []⟩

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
def stepSource : Source := ⟨8, 3, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .inp 0,
    .inp 1,
    .inp 2,
    .lit 0x0000000000000000 (0) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1],
  [8, 1, 9, 10, 4, 11, 6, 11], [⟨.ge, 0, 12⟩, ⟨.le, 0, 13⟩, ⟨.ge, 1, 12⟩, ⟨.le, 1, 13⟩, ⟨.ge, 2, 12⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 13⟩, ⟨.ge, 4, 12⟩, ⟨.le, 4, 13⟩, ⟨.ge, 5, 12⟩, ⟨.le, 5, 13⟩, ⟨.ge, 6, 12⟩, ⟨.le, 6, 13⟩, ⟨.ge, 7, 12⟩, ⟨.le, 7, 13⟩, ⟨.ge, 8, 12⟩, ⟨.le, 8, 13⟩, ⟨.ge, 9, 12⟩, ⟨.le, 9, 13⟩, ⟨.ge, 10, 12⟩, ⟨.le, 10, 13⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
