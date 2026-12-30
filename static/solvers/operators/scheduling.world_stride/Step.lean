import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 2, [
    .lit 0x4020000000000000 (8) 1,
    .bin .mul 2 3,
    .lit 0x4048000000000000 (48) 1,
    .bin .mul 1 5,
    .bin .add 4 6,
    .lit 0x4092000000000000 (1152) 1,
    .bin .add 7 8,
    .lit 0x4075000000000000 (336) 1,
    .bin .add 9 10,
    .lit 0x4010000000000000 (4) 1,
    .bin .add 11 12,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [13], [⟨.ge, 1, 14⟩, ⟨.le, 1, 15⟩, ⟨.ge, 2, 14⟩, ⟨.le, 2, 15⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 43, 35, 26, [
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
    .ldF 34 7 0,
    .cvta 10 2,
    .madw 12 1 16 10,
    .ldF 5 12 0,
    .ldF 6 12 8,
    .immF 9 4620693217682128896,
    .bin .mul 7 6 9,
    .immF 12 4631952216750555136,
    .bin .mul 10 5 12,
    .bin .add 13 7 10,
    .immF 18 4652781365027143680,
    .bin .add 16 13 18,
    .immF 21 4644618590702534656,
    .bin .add 19 16 21,
    .immF 24 4616189618054758400,
    .bin .add 22 19 24,
    .immF 30 0,
    .bit .ge 15 5 30,
    .imm32 42 1,
    .and32 16 42 15,
    .immF 32 4679240012837945344,
    .bit .le 19 5 32,
    .and32 20 16 19,
    .bit .ge 23 6 30,
    .and32 24 20 23,
    .bit .le 27 6 32,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 42 1,
    .imm32 40 0], .next⟩,
  ⟨some 3, true, [
    .and32 42 42 28,
    .add32 40 40 1,
    .setpR .lt 3 40 8,
    .movF 34 22], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 16 3,
    .madw 18 1 8 16,
    .cvta 20 4,
    .madw 22 1 4 20,
    .stF 18 0 34,
    .st32 22 0 42], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 4, 0, 6, 7, 0, 9, 0, 11, 0, 13, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0],
  [0, 0],
  [0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(22, (.val 13))], [(42, (.flg true 0)), (28, (.flg false 15)), (40, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(34, (.val 0))], [(1, .env), (42, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 : ℝ)
    (ex3 : x3 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex4 : x4 = (u1 * x3))
    (ex5 : x5 = ((48:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (u0 * x5))
    (ex7 : x7 = (x4 + x6))
    (ex8 : x8 = ((1152:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x7 + x8))
    (ex10 : x10 = ((336:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x11 + x12))
    (ey0 : y0 = ((1152:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((336:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (u1 * y3))
    (ey5 : y5 = (y4 + y4))
    (ey6 : y6 = (u1 * y2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9 : y9 = (u0 * y8))
    (ey10 : y10 = ((9:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey11 : y11 = (u0 * y10))
    (ey12 : y12 = (y9 + y11))
    (ey13 : y13 = ((36:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey14 : y14 = (u0 * y13))
    (ey15 : y15 = (y12 + y14))
    (ey16 : y16 = (y7 + y15))
    (ey17 : y17 = (y0 + y16))
    (ey18 : y18 = (y1 + y17))
    (ey19 : y19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (x13 - y21))
    : y22 = y3 := by
  have h4 : x4 = 8*u1 := by linear_combination ex4 + (u1)*ex3
  have h5 : x6 = 48*u0 := by linear_combination ex6 + (u0)*ex5
  have h6 : x7 = 48*u0 + 8*u1 := by linear_combination ex7 + h4 + h5
  have h7 : x9 = 1152 + 48*u0 + 8*u1 := by linear_combination ex9 + h6 + ex8
  have h8 : x11 = 1488 + 48*u0 + 8*u1 := by linear_combination ex11 + h7 + ex10
  have h9 : x13 = 1492 + 48*u0 + 8*u1 := by linear_combination ex13 + h8 + ex12
  have h10 : y4 = 2*u1 := by linear_combination ey4 + (u1)*ey3
  have h11 : y5 = 4*u1 := by linear_combination ey5 + h10 + h10
  have h12 : y6 = 4*u1 := by linear_combination ey6 + (u1)*ey2
  have h13 : y7 = 8*u1 := by linear_combination ey7 + h11 + h12
  have h14 : y9 = 3*u0 := by linear_combination ey9 + (u0)*ey8
  have h15 : y11 = 9*u0 := by linear_combination ey11 + (u0)*ey10
  have h16 : y12 = 12*u0 := by linear_combination ey12 + h14 + h15
  have h17 : y14 = 36*u0 := by linear_combination ey14 + (u0)*ey13
  have h18 : y15 = 48*u0 := by linear_combination ey15 + h16 + h17
  have h19 : y16 = 48*u0 + 8*u1 := by linear_combination ey16 + h13 + h18
  have h20 : y17 = 1152 + 48*u0 + 8*u1 := by linear_combination ey17 + ey0 + h19
  have h21 : y18 = 1488 + 48*u0 + 8*u1 := by linear_combination ey18 + ey1 + h20
  have h22 : y20 = 1489 + 48*u0 + 8*u1 := by linear_combination ey20 + h21 + ey19
  have h23 : y21 = 1490 + 48*u0 + 8*u1 := by linear_combination ey21 + ey19 + h22
  have h24 : y22 = 2 := by linear_combination ey22 + h9 - h23
  have h25 : y22 = y3 := by linear_combination h24 - ey3
  exact h25

/-- two spare elements after ncon -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) - ((1:ℝ) + (((336:ℝ) + ((1152:ℝ) + (((((u 1) * (2:ℝ)) + ((u 1) * (2:ℝ))) + ((u 1) * (4:ℝ))) + ((((u 0) * (3:ℝ)) + ((u 0) * (9:ℝ))) + ((u 0) * (36:ℝ)))))) + (1:ℝ)))) = (2:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core0 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (1152:ℝ) (336:ℝ) (4:ℝ) (2:ℝ) _ _ _ _ (3:ℝ) _ (9:ℝ) _ _ (36:ℝ) _ _ _ _ _ (1:ℝ) _ _ _ (Graph.row wf s u 0 3 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x4048000000000000 (48) 1) rfl rfl) (Graph.row wf s u 3 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 4 7 (.bin .add 4 6) rfl rfl) (Graph.row wf s u 5 8 (.lit 0x4092000000000000 (1152) 1) rfl rfl) (Graph.row wf s u 6 9 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 7 10 (.lit 0x4075000000000000 (336) 1) rfl rfl) (Graph.row wf s u 8 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 9 12 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 10 13 (.bin .add 11 12) rfl rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl rfl (by norm_num) rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl

theorem core1 (u0 u1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 : ℝ)
    (ex3 : x3 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex4 : x4 = (u1 * x3))
    (ex5 : x5 = ((48:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (u0 * x5))
    (ex7 : x7 = (x4 + x6))
    (ex8 : x8 = ((1152:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x7 + x8))
    (ex10 : x10 = ((336:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x11 + x12))
    (ey0 : y0 = ((1152:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((336:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (u1 * y3))
    (ey5 : y5 = (y4 + y4))
    (ey6 : y6 = (u1 * y2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9 : y9 = (u0 * y8))
    (ey10 : y10 = ((9:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey11 : y11 = (u0 * y10))
    (ey12 : y12 = (y9 + y11))
    (ey13 : y13 = ((36:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey14 : y14 = (u0 * y13))
    (ey15 : y15 = (y12 + y14))
    (ey16 : y16 = (y7 + y15))
    (ey17 : y17 = (y0 + y16))
    (ey18 : y18 = (y1 + y17))
    (ey19 : y19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey20 : y20 = (y18 + y19))
    : y20 < x13 := by
  have h4 : y4 = 2*u1 := by linear_combination ey4 + (u1)*ey3
  have h5 : y5 = 4*u1 := by linear_combination ey5 + h4 + h4
  have h6 : y6 = 4*u1 := by linear_combination ey6 + (u1)*ey2
  have h7 : y7 = 8*u1 := by linear_combination ey7 + h5 + h6
  have h8 : y9 = 3*u0 := by linear_combination ey9 + (u0)*ey8
  have h9 : y11 = 9*u0 := by linear_combination ey11 + (u0)*ey10
  have h10 : y12 = 12*u0 := by linear_combination ey12 + h8 + h9
  have h11 : y14 = 36*u0 := by linear_combination ey14 + (u0)*ey13
  have h12 : y15 = 48*u0 := by linear_combination ey15 + h10 + h11
  have h13 : y16 = 48*u0 + 8*u1 := by linear_combination ey16 + h7 + h12
  have h14 : y17 = 1152 + 48*u0 + 8*u1 := by linear_combination ey17 + ey0 + h13
  have h15 : y18 = 1488 + 48*u0 + 8*u1 := by linear_combination ey18 + ey1 + h14
  have h16 : y20 = 1489 + 48*u0 + 8*u1 := by linear_combination ey20 + h15 + ey19
  have h17 : x4 = 8*u1 := by linear_combination ex4 + (u1)*ex3
  have h18 : x6 = 48*u0 := by linear_combination ex6 + (u0)*ex5
  have h19 : x7 = 48*u0 + 8*u1 := by linear_combination ex7 + h17 + h18
  have h20 : x9 = 1152 + 48*u0 + 8*u1 := by linear_combination ex9 + h19 + ex8
  have h21 : x11 = 1488 + 48*u0 + 8*u1 := by linear_combination ex11 + h20 + ex10
  have h22 : x13 = 1492 + 48*u0 + 8*u1 := by linear_combination ex13 + h21 + ex12
  have h23 : (0:ℝ) < 3 := by norm_num
  have h24 : y20 < x13 := by linear_combination h23 + h16 - h22
  exact h24

/-- contact count lies inside the record -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((336:ℝ) + ((1152:ℝ) + (((((u 1) * (2:ℝ)) + ((u 1) * (2:ℝ))) + ((u 1) * (4:ℝ))) + ((((u 0) * (3:ℝ)) + ((u 0) * (9:ℝ))) + ((u 0) * (36:ℝ)))))) + (1:ℝ)) < (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (1152:ℝ) (336:ℝ) (4:ℝ) (2:ℝ) _ _ _ _ (3:ℝ) _ (9:ℝ) _ _ (36:ℝ) _ _ _ _ _ (1:ℝ) _ (Graph.row wf s u 0 3 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x4048000000000000 (48) 1) rfl rfl) (Graph.row wf s u 3 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 4 7 (.bin .add 4 6) rfl rfl) (Graph.row wf s u 5 8 (.lit 0x4092000000000000 (1152) 1) rfl rfl) (Graph.row wf s u 6 9 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 7 10 (.lit 0x4075000000000000 (336) 1) rfl rfl) (Graph.row wf s u 8 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 9 12 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 10 13 (.bin .add 11 12) rfl rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl rfl (by norm_num) rfl rfl rfl rfl rfl (by norm_num) rfl

theorem core2 (u0 u1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x15 y0 : ℝ)
    (ex3 : x3 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex4 : x4 = (u1 * x3))
    (ex5 : x5 = ((48:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (u0 * x5))
    (ex7 : x7 = (x4 + x6))
    (ex8 : x8 = ((1152:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x7 + x8))
    (ex10 : x10 = ((336:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x11 + x12))
    (ex15 : x15 = ((65536:ℤ):ℝ)/((1:ℕ):ℝ))
    (g1 : u0 ≤ x15 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x15 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((4194304:ℤ):ℝ)/((1:ℕ):ℝ))
    : x13 < y0 := by
  have h1 : (0:ℝ) ≤ 65536 - u0 := by linear_combination g1 + ex15
  have h3 : (0:ℝ) ≤ 65536 - u1 := by linear_combination g3 + ex15
  have h4 : x4 = 8*u1 := by linear_combination ex4 + (u1)*ex3
  have h5 : x6 = 48*u0 := by linear_combination ex6 + (u0)*ex5
  have h6 : x7 = 48*u0 + 8*u1 := by linear_combination ex7 + h4 + h5
  have h7 : x9 = 1152 + 48*u0 + 8*u1 := by linear_combination ex9 + h6 + ex8
  have h8 : x11 = 1488 + 48*u0 + 8*u1 := by linear_combination ex11 + h7 + ex10
  have h9 : x13 = 1492 + 48*u0 + 8*u1 := by linear_combination ex13 + h8 + ex12
  have h10 : (0:ℝ) < 4192812 - 48*u0 - 8*u1 := by linear_combination 48*h1 + 8*h3
  have h11 : x13 < y0 := by linear_combination h10 + h9 - ey0
  exact h11

/-- record length stays below 2 22 elements -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 0) < (4194304:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (4194304:ℝ) (Graph.row wf s u 0 3 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x4048000000000000 (48) 1) rfl rfl) (Graph.row wf s u 3 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 4 7 (.bin .add 4 6) rfl rfl) (Graph.row wf s u 5 8 (.lit 0x4092000000000000 (1152) 1) rfl rfl) (Graph.row wf s u 6 9 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 7 10 (.lit 0x4075000000000000 (336) 1) rfl rfl) (Graph.row wf s u 8 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 9 12 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 10 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 12 15 (.lit 0x40f0000000000000 (65536) 1) rfl rfl) (h.get 1 ⟨.le, 1, 15⟩ rfl) (h.get 3 ⟨.le, 2, 15⟩ rfl) (by norm_num)

theorem core3 (u0 u1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 U0 U1 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 : ℝ)
    (ex3 : x3 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex4 : x4 = (u1 * x3))
    (ex5 : x5 = ((48:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (u0 * x5))
    (ex7 : x7 = (x4 + x6))
    (ex8 : x8 = ((1152:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x7 + x8))
    (ex10 : x10 = ((336:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x11 + x12))
    (eU1 : U1 = u1)
    (eX3 : X3 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX4 : X4 = (U1 * X3))
    (eX5 : X5 = ((48:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX6 : X6 = (U0 * X5))
    (eX7 : X7 = (X4 + X6))
    (eX8 : X8 = ((1152:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX9 : X9 = (X7 + X8))
    (eX10 : X10 = ((336:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX11 : X11 = (X9 + X10))
    (eX12 : X12 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX13 : X13 = (X11 + X12))
    (hl : u0 ≤ U0)
    : x13 ≤ X13 := by
  have h6 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
  have h7 : x4 = 8*u1 := by linear_combination ex4 + (u1)*ex3
  have h8 : x6 = 48*u0 := by linear_combination ex6 + (u0)*ex5
  have h9 : x7 = 48*u0 + 8*u1 := by linear_combination ex7 + h7 + h8
  have h10 : x9 = 1152 + 48*u0 + 8*u1 := by linear_combination ex9 + h9 + ex8
  have h11 : x11 = 1488 + 48*u0 + 8*u1 := by linear_combination ex11 + h10 + ex10
  have h12 : x13 = 1492 + 48*u0 + 8*u1 := by linear_combination ex13 + h11 + ex12
  have h13 : X4 = 8*u1 := by linear_combination eX4 + (X3)*eU1 + (u1)*eX3
  have h14 : X6 = 48*U0 := by linear_combination eX6 + (U0)*eX5
  have h15 : X7 = 48*U0 + 8*u1 := by linear_combination eX7 + h13 + h14
  have h16 : X9 = 1152 + 48*U0 + 8*u1 := by linear_combination eX9 + h15 + eX8
  have h17 : X11 = 1488 + 48*U0 + 8*u1 := by linear_combination eX11 + h16 + eX10
  have h18 : X13 = 1492 + 48*U0 + 8*u1 := by linear_combination eX13 + h17 + eX12
  have h19 : (0:ℝ) ≤ 48*U0 - 48*u0 := by linear_combination 48*h6
  have h20 : x13 ≤ X13 := by linear_combination h19 + h12 - h18
  exact h20

/-- stride with free body capacity -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n 0) ≤ (n' 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (Graph.row wf s u 0 3 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x4048000000000000 (48) 1) rfl rfl) (Graph.row wf s u 3 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 4 7 (.bin .add 4 6) rfl rfl) (Graph.row wf s u 5 8 (.lit 0x4092000000000000 (1152) 1) rfl rfl) (Graph.row wf s u 6 9 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 7 10 (.lit 0x4075000000000000 (336) 1) rfl rfl) (Graph.row wf s u 8 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 9 12 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 10 13 (.bin .add 11 12) rfl rfl) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) (Graph.row wf s' u' 0 3 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s' u' 1 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s' u' 2 5 (.lit 0x4048000000000000 (48) 1) rfl rfl) (Graph.row wf s' u' 3 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s' u' 4 7 (.bin .add 4 6) rfl rfl) (Graph.row wf s' u' 5 8 (.lit 0x4092000000000000 (1152) 1) rfl rfl) (Graph.row wf s' u' 6 9 (.bin .add 7 8) rfl rfl) (Graph.row wf s' u' 7 10 (.lit 0x4075000000000000 (336) 1) rfl rfl) (Graph.row wf s' u' 8 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s' u' 9 12 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s' u' 10 13 (.bin .add 11 12) rfl rfl) ((Graph.input wf s u 0 1 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 1 rfl rfl).symm))

theorem core4 (u0 u1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 U0 U1 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 : ℝ)
    (ex3 : x3 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex4 : x4 = (u1 * x3))
    (ex5 : x5 = ((48:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (u0 * x5))
    (ex7 : x7 = (x4 + x6))
    (ex8 : x8 = ((1152:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x7 + x8))
    (ex10 : x10 = ((336:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x11 + x12))
    (eU0 : U0 = u0)
    (eX3 : X3 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX4 : X4 = (U1 * X3))
    (eX5 : X5 = ((48:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX6 : X6 = (U0 * X5))
    (eX7 : X7 = (X4 + X6))
    (eX8 : X8 = ((1152:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX9 : X9 = (X7 + X8))
    (eX10 : X10 = ((336:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX11 : X11 = (X9 + X10))
    (eX12 : X12 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX13 : X13 = (X11 + X12))
    (hl : u1 ≤ U1)
    : x13 ≤ X13 := by
  have h6 : (0:ℝ) ≤ U1 - u1 := by linear_combination hl
  have h7 : x4 = 8*u1 := by linear_combination ex4 + (u1)*ex3
  have h8 : x6 = 48*u0 := by linear_combination ex6 + (u0)*ex5
  have h9 : x7 = 48*u0 + 8*u1 := by linear_combination ex7 + h7 + h8
  have h10 : x9 = 1152 + 48*u0 + 8*u1 := by linear_combination ex9 + h9 + ex8
  have h11 : x11 = 1488 + 48*u0 + 8*u1 := by linear_combination ex11 + h10 + ex10
  have h12 : x13 = 1492 + 48*u0 + 8*u1 := by linear_combination ex13 + h11 + ex12
  have h13 : X4 = 8*U1 := by linear_combination eX4 + (U1)*eX3
  have h14 : X6 = 48*u0 := by linear_combination eX6 + (X5)*eU0 + (u0)*eX5
  have h15 : X7 = 8*U1 + 48*u0 := by linear_combination eX7 + h13 + h14
  have h16 : X9 = 1152 + 8*U1 + 48*u0 := by linear_combination eX9 + h15 + eX8
  have h17 : X11 = 1488 + 8*U1 + 48*u0 := by linear_combination eX11 + h16 + eX10
  have h18 : X13 = 1492 + 8*U1 + 48*u0 := by linear_combination eX13 + h17 + eX12
  have h19 : (0:ℝ) ≤ 8*U1 - 8*u1 := by linear_combination 8*h6
  have h20 : x13 ≤ X13 := by linear_combination h19 + h12 - h18
  exact h20

/-- stride with degree of freedom capacity -/
def Fact4 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 1 → u' i = u i) → u 1 ≤ u' 1 → (n 0) ≤ (n' 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact4 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact4
  intro hs hu le
  exact core4 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (Graph.row wf s u 0 3 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 1 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 2 5 (.lit 0x4048000000000000 (48) 1) rfl rfl) (Graph.row wf s u 3 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 4 7 (.bin .add 4 6) rfl rfl) (Graph.row wf s u 5 8 (.lit 0x4092000000000000 (1152) 1) rfl rfl) (Graph.row wf s u 6 9 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 7 10 (.lit 0x4075000000000000 (336) 1) rfl rfl) (Graph.row wf s u 8 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 9 12 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 10 13 (.bin .add 11 12) rfl rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) (Graph.row wf s' u' 0 3 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s' u' 1 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s' u' 2 5 (.lit 0x4048000000000000 (48) 1) rfl rfl) (Graph.row wf s' u' 3 6 (.bin .mul 1 5) rfl rfl) (Graph.row wf s' u' 4 7 (.bin .add 4 6) rfl rfl) (Graph.row wf s' u' 5 8 (.lit 0x4092000000000000 (1152) 1) rfl rfl) (Graph.row wf s' u' 6 9 (.bin .add 7 8) rfl rfl) (Graph.row wf s' u' 7 10 (.lit 0x4075000000000000 (336) 1) rfl rfl) (Graph.row wf s' u' 8 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s' u' 9 12 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s' u' 10 13 (.bin .add 11 12) rfl rfl) ((Graph.input wf s u 1 2 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 1 2 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact4 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fun _ _ h' => fact3 h h', fun _ _ h' => fact4 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 3 13])
def gStep : StepCert := ⟨100, gPlan, [(0, 286837, 47)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0)], [(286837, 47)], [], 1, [(286837, 47)], []⟩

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
def stepSource : Source := ⟨1, 2, 0, [
    .inp 0,
    .inp 1,
    .lit 0x4020000000000000 (8) 1,
    .bin .mul 1 2,
    .lit 0x4048000000000000 (48) 1,
    .bin .mul 0 4,
    .bin .add 3 5,
    .lit 0x4092000000000000 (1152) 1,
    .bin .add 6 7,
    .lit 0x4075000000000000 (336) 1,
    .bin .add 8 9,
    .lit 0x4010000000000000 (4) 1,
    .bin .add 10 11,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [12], [⟨.ge, 0, 13⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 13⟩, ⟨.le, 1, 14⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
