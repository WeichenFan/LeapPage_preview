import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 8, [
    .bin .add 5 7,
    .bin .mul 3 11,
    .bin .add 6 8,
    .bin .mul 4 13,
    .bin .add 12 14,
    .lit 0xbfe0000000000000 (-1) 2,
    .bin .mul 15 16,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 17 18,
    .bin .add 9 10,
    .una .rcp 20,
    .bin .mul 9 21,
    .bin .mul 19 22,
    .bin .sub 19 23,
    .una .neg 17,
    .bin .max 25 18,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4040000000000000 (32) 1],
  [23, 24, 26], [⟨.ge, 3, 27⟩, ⟨.le, 3, 28⟩, ⟨.ge, 4, 27⟩, ⟨.le, 4, 28⟩, ⟨.ge, 5, 27⟩, ⟨.le, 5, 28⟩, ⟨.ge, 6, 27⟩, ⟨.le, 6, 28⟩, ⟨.ge, 7, 27⟩, ⟨.le, 7, 28⟩, ⟨.ge, 8, 27⟩, ⟨.le, 8, 28⟩, ⟨.ge, 9, 29⟩, ⟨.le, 9, 28⟩, ⟨.ge, 10, 29⟩, ⟨.le, 10, 28⟩, ⟨.ge, 20, 30⟩, ⟨.le, 20, 31⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 99, 103, 36, [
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
    .madw 7 1 24 5,
    .ldF 100 7 0,
    .ldF 101 7 8,
    .ldF 102 7 16,
    .cvta 12 2,
    .madw 14 1 64 12,
    .ldF 13 14 0,
    .ldF 14 14 8,
    .ldF 15 14 16,
    .ldF 16 14 24,
    .ldF 17 14 32,
    .ldF 18 14 40,
    .ldF 19 14 48,
    .ldF 20 14 56,
    .bin .add 21 15 17,
    .bin .mul 24 13 21,
    .bin .add 27 16 18,
    .bin .mul 30 14 27,
    .bin .add 33 24 30,
    .immF 38 13826050856027422720,
    .bin .mul 36 33 38,
    .immF 60 0,
    .bin .max 39 36 60,
    .bin .add 42 19 20,
    .una .rcp 45 42,
    .bin .mul 47 19 45,
    .bin .mul 50 39 47,
    .bin .sub 53 39 50,
    .una .neg 56 36,
    .bin .max 58 56 60,
    .immF 82 13848568854164275200,
    .bit .ge 15 13 82,
    .imm32 98 1,
    .and32 16 98 15,
    .immF 92 4625196817309499392,
    .bit .le 19 13 92,
    .and32 20 16 19,
    .bit .ge 23 14 82,
    .and32 24 20 23,
    .bit .le 27 14 92,
    .and32 28 24 27,
    .bit .ge 31 15 82,
    .and32 32 28 31,
    .bit .le 35 15 92,
    .and32 36 32 35,
    .bit .ge 39 16 82,
    .and32 40 36 39,
    .bit .le 43 16 92,
    .and32 44 40 43,
    .bit .ge 47 17 82,
    .and32 48 44 47,
    .bit .le 51 17 92,
    .and32 52 48 51,
    .bit .ge 55 18 82,
    .and32 56 52 55,
    .bit .le 59 18 92,
    .and32 60 56 59,
    .immF 90 4607182418800017408,
    .bit .ge 63 19 90,
    .and32 64 60 63,
    .bit .le 67 19 92,
    .and32 68 64 67,
    .bit .ge 71 20 90,
    .and32 72 68 71,
    .bit .le 75 20 92,
    .and32 76 72 75,
    .immF 94 4611686018427387904,
    .bit .ge 79 42 94,
    .and32 80 76 79,
    .immF 96 4629700416936869888,
    .bit .le 83 42 96,
    .and32 84 80 83,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 98 1,
    .imm32 96 0], .next⟩,
  ⟨some 3, true, [
    .and32 98 98 84,
    .add32 96 96 1,
    .setpR .lt 3 96 8,
    .movF 100 50,
    .movF 101 53,
    .movF 102 58], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 24 3,
    .madw 26 1 24 24,
    .cvta 28 4,
    .madw 30 1 4 28,
    .stF 26 0 100,
    .stF 26 8 101,
    .stF 26 16 102,
    .st32 30 0 98], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 17, 0, 19, 20, 21, 22, 23, 24, 25, 26, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0, 12, 0, 13, 0, 14, 0, 15, 0, 0, 16, 0, 0, 17, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(50, (.val 23)), (53, (.val 24)), (58, (.val 26))], [(98, (.flg true 0)), (84, (.flg false 262143)), (96, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(100, (.val 0)), (101, (.val 1)), (102, (.val 2))], [(1, .env), (98, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 67), (524289, 67)]

theorem core0 (u0 u1 u2 u3 u4 u5 u6 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex11 : x11 = (u2 + u4))
    (ex12 : x12 = (u0 * x11))
    (ex13 : x13 = (u3 + u5))
    (ex14 : x14 = (u1 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex17 : x17 = (x15 * x16))
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (max x17 x18))
    (ex22 : x22 = (u6 * x21))
    (ex23 : x23 = (x19 * x22))
    (ex24 : x24 = (x19 - x23))
    (ey0 : y0 = (x23 + x24))
    (ey1 : y1 = (u2 + u4))
    (ey2 : y2 = (u0 * y1))
    (ey3 : y3 = (u3 + u5))
    (ey4 : y4 = (u1 * y3))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey7 : y7 = (y5 * y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9 : y9 = (max y7 y8))
    : y0 = y9 := by
  have h18 : x12 = u0*u2 + u0*u4 := by linear_combination ex12 + (u0)*ex11
  have h19 : x14 = u1*u3 + u1*u5 := by linear_combination ex14 + (u1)*ex13
  have h20 : x15 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ex15 + h18 + h19
  have h21 : x17 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ex17 + (x16)*h20 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ex16
  have h24 : x23 = u6*x19*x21 := by linear_combination ex23 + (x19)*ex22
  have h25 : x24 = -u6*x19*x21 + x19 := by linear_combination ex24 - h24
  have h26 : y0 = x19 := by linear_combination ey0 + h24 + h25
  have h27 : y2 = u0*u2 + u0*u4 := by linear_combination ey2 + (u0)*ey1
  have h28 : y4 = u1*u3 + u1*u5 := by linear_combination ey4 + (u1)*ey3
  have h29 : y5 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ey5 + h27 + h28
  have h30 : y7 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey7 + (y6)*h29 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ey6
  have h31 : y7 = x17 := by linear_combination h30 - h21
  have h32 : y8 = x18 := by linear_combination ey8 - ex18
  have h33 : y9 = x19 := ey9.trans ((congrArg₂ max h31 h32).trans ex19.symm)
  have h34 : y0 = y9 := by linear_combination h26 - h33
  exact h34

/-- heat split -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) + (n 1)) = (max ((((u 0) * ((u 2) + (u 4))) + ((u 1) * ((u 3) + (u 5)))) * (-1/2:ℝ)) (0:ℝ))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl)]
  exact core0 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) _ _ _ _ _ _ (-1/2:ℝ) _ (0:ℝ) _ (Graph.row wf s u 0 11 (.bin .add 5 7) rfl rfl) (Graph.row wf s u 1 12 (.bin .mul 3 11) rfl rfl) (Graph.row wf s u 2 13 (.bin .add 6 8) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 4 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 5 16 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 15 16) rfl rfl) (Graph.row wf s u 7 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 19 (.bin .max 17 18) rfl rfl) (Graph.row wf s u 11 22 (.bin .mul 9 21) rfl rfl) (Graph.row wf s u 12 23 (.bin .mul 19 22) rfl rfl) (Graph.row wf s u 13 24 (.bin .sub 19 23) rfl rfl) rfl rfl rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl

theorem core1 (u0 u1 u2 u3 u4 u5 x11 x12 x13 x14 x15 x16 x17 x18 x25 x26 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex11 : x11 = (u2 + u4))
    (ex12 : x12 = (u0 * x11))
    (ex13 : x13 = (u3 + u5))
    (ex14 : x14 = (u1 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex17 : x17 = (x15 * x16))
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (-x17))
    (ex26 : x26 = (max x25 x18))
    (ey0 : y0 = (u2 + u4))
    (ey1 : y1 = (u0 * y0))
    (ey2 : y2 = (u3 + u5))
    (ey3 : y3 = (u1 * y2))
    (ey4 : y4 = (y1 + y3))
    (ey5 : y5 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = (-y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9 : y9 = (max y7 y8))
    : x26 = y9 := by
  have h12 : x12 = u0*u2 + u0*u4 := by linear_combination ex12 + (u0)*ex11
  have h13 : x14 = u1*u3 + u1*u5 := by linear_combination ex14 + (u1)*ex13
  have h14 : x15 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ex15 + h12 + h13
  have h15 : x17 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ex17 + (x16)*h14 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ex16
  have h16 : x25 = 1/2*u0*u2 + 1/2*u0*u4 + 1/2*u1*u3 + 1/2*u1*u5 := by linear_combination ex25 - h15
  have h19 : y1 = u0*u2 + u0*u4 := by linear_combination ey1 + (u0)*ey0
  have h20 : y3 = u1*u3 + u1*u5 := by linear_combination ey3 + (u1)*ey2
  have h21 : y4 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ey4 + h19 + h20
  have h22 : y6 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey6 + (y5)*h21 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ey5
  have h23 : y7 = 1/2*u0*u2 + 1/2*u0*u4 + 1/2*u1*u3 + 1/2*u1*u5 := by linear_combination ey7 - h22
  have h24 : y7 = x25 := by linear_combination h23 - h16
  have h25 : y8 = x18 := by linear_combination ey8 - ex18
  have h26 : y9 = x26 := ey9.trans ((congrArg₂ max h24 h25).trans ex26.symm)
  have h27 : x26 = y9 := by linear_combination -h26
  exact h27

/-- positive work output -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 2) = (max (-((((u 0) * ((u 2) + (u 4))) + ((u 1) * ((u 3) + (u 5)))) * (-1/2:ℝ))) (0:ℝ))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl)]
  exact core1 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 25) (g.valR s u 26) _ _ _ _ _ (-1/2:ℝ) _ _ (0:ℝ) _ (Graph.row wf s u 0 11 (.bin .add 5 7) rfl rfl) (Graph.row wf s u 1 12 (.bin .mul 3 11) rfl rfl) (Graph.row wf s u 2 13 (.bin .add 6 8) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 4 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 5 16 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 15 16) rfl rfl) (Graph.row wf s u 7 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 14 25 (.una .neg 17) rfl rfl) (Graph.row wf s u 15 26 (.bin .max 25 18) rfl rfl) rfl rfl rfl rfl rfl (by norm_num) rfl rfl (by norm_num) rfl

theorem core2 (u0 u1 u2 u3 u4 u5 u6 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex11 : x11 = (u2 + u4))
    (ex12 : x12 = (u0 * x11))
    (ex13 : x13 = (u3 + u5))
    (ex14 : x14 = (u1 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex17 : x17 = (x15 * x16))
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (max x17 x18))
    (ex22 : x22 = (u6 * x21))
    (ex23 : x23 = (x19 * x22))
    (ex24 : x24 = (x19 - x23))
    (ex25 : x25 = (-x17))
    (ex26 : x26 = (max x25 x18))
    (ey0 : y0 = (x23 + x24))
    (ey1 : y1 = (y0 - x26))
    (ey2 : y2 = (u2 + u4))
    (ey3 : y3 = (u0 * y2))
    (ey4 : y4 = (u3 + u5))
    (ey5 : y5 = (u1 * y4))
    (ey6 : y6 = (y3 + y5))
    (ey7 : y7 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey8 : y8 = (y6 * y7))
    : y1 = y8 := by
  rcases lt_or_ge x25 x18 with c0 | c0
  · rcases lt_or_ge x17 x18 with c1 | c1
    · have h16 : x12 = u0*u2 + u0*u4 := by linear_combination ex12 + (u0)*ex11
      have h17 : x14 = u1*u3 + u1*u5 := by linear_combination ex14 + (u1)*ex13
      have h18 : x15 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ex15 + h16 + h17
      have h19 : x17 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ex17 + (x16)*h18 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ex16
      have h20 : (0:ℝ) < 1/2*u0*u2 + 1/2*u0*u4 + 1/2*u1*u3 + 1/2*u1*u5 := by linear_combination c1 - h19 + ex18
      have h23 : x25 = 1/2*u0*u2 + 1/2*u0*u4 + 1/2*u1*u3 + 1/2*u1*u5 := by linear_combination ex25 - h19
      have h24 : (0:ℝ) < -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination c0 - h23 + ex18
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h20 + 1/2*h24)).elim
    · have h16 : x12 = u0*u2 + u0*u4 := by linear_combination ex12 + (u0)*ex11
      have h17 : x14 = u1*u3 + u1*u5 := by linear_combination ex14 + (u1)*ex13
      have h18 : x15 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ex15 + h16 + h17
      have h19 : x17 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ex17 + (x16)*h18 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ex16
      have h25 : x19 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination (max_yes ex19 c1) + h19
      have h26 : x23 = -1/2*u0*u2*u6*x21 - 1/2*u0*u4*u6*x21 - 1/2*u1*u3*u6*x21 - 1/2*u1*u5*u6*x21 := by linear_combination ex23 + (x22)*h25 + (-1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5)*ex22
      have h27 : x24 = -1/2*u0*u2 + 1/2*u0*u2*u6*x21 - 1/2*u0*u4 + 1/2*u0*u4*u6*x21 - 1/2*u1*u3 + 1/2*u1*u3*u6*x21 - 1/2*u1*u5 + 1/2*u1*u5*u6*x21 := by linear_combination ex24 + h25 - h26
      have h28 : x26 = 0 := by linear_combination (max_no ex26 c0.le) + ex18
      have h29 : y0 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey0 + h26 + h27
      have h30 : y1 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey1 + h29 - h28
      have h31 : y3 = u0*u2 + u0*u4 := by linear_combination ey3 + (u0)*ey2
      have h32 : y5 = u1*u3 + u1*u5 := by linear_combination ey5 + (u1)*ey4
      have h33 : y6 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ey6 + h31 + h32
      have h34 : y8 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey8 + (y7)*h33 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ey7
      have h35 : y1 = y8 := by linear_combination h30 - h34
      exact h35
  · rcases lt_or_ge x17 x18 with c1 | c1
    · have h16 : x12 = u0*u2 + u0*u4 := by linear_combination ex12 + (u0)*ex11
      have h17 : x14 = u1*u3 + u1*u5 := by linear_combination ex14 + (u1)*ex13
      have h18 : x15 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ex15 + h16 + h17
      have h19 : x17 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ex17 + (x16)*h18 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ex16
      have h23 : x25 = 1/2*u0*u2 + 1/2*u0*u4 + 1/2*u1*u3 + 1/2*u1*u5 := by linear_combination ex25 - h19
      have h25 : x19 = 0 := by linear_combination (max_no ex19 c1.le) + ex18
      have h26 : x23 = 0 := by linear_combination ex23 + (x22)*h25 + (0)*ex22
      have h27 : x24 = 0 := by linear_combination ex24 + h25 - h26
      have h28 : x26 = 1/2*u0*u2 + 1/2*u0*u4 + 1/2*u1*u3 + 1/2*u1*u5 := by linear_combination (max_yes ex26 c0) + h23
      have h29 : y0 = 0 := by linear_combination ey0 + h26 + h27
      have h30 : y1 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey1 + h29 - h28
      have h31 : y3 = u0*u2 + u0*u4 := by linear_combination ey3 + (u0)*ey2
      have h32 : y5 = u1*u3 + u1*u5 := by linear_combination ey5 + (u1)*ey4
      have h33 : y6 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ey6 + h31 + h32
      have h34 : y8 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey8 + (y7)*h33 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ey7
      have h35 : y1 = y8 := by linear_combination h30 - h34
      exact h35
    · have h16 : x12 = u0*u2 + u0*u4 := by linear_combination ex12 + (u0)*ex11
      have h17 : x14 = u1*u3 + u1*u5 := by linear_combination ex14 + (u1)*ex13
      have h18 : x15 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ex15 + h16 + h17
      have h19 : x17 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ex17 + (x16)*h18 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ex16
      have h20 : (0:ℝ) ≤ -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination c1 - ex18 + h19
      have h23 : x25 = 1/2*u0*u2 + 1/2*u0*u4 + 1/2*u1*u3 + 1/2*u1*u5 := by linear_combination ex25 - h19
      have h25 : x25 ≤ x18 := by linear_combination h20 + h23 - ex18
      have h26 : x19 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination (max_yes ex19 c1) + h19
      have h27 : x23 = -1/2*u0*u2*u6*x21 - 1/2*u0*u4*u6*x21 - 1/2*u1*u3*u6*x21 - 1/2*u1*u5*u6*x21 := by linear_combination ex23 + (x22)*h26 + (-1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5)*ex22
      have h28 : x24 = -1/2*u0*u2 + 1/2*u0*u2*u6*x21 - 1/2*u0*u4 + 1/2*u0*u4*u6*x21 - 1/2*u1*u3 + 1/2*u1*u3*u6*x21 - 1/2*u1*u5 + 1/2*u1*u5*u6*x21 := by linear_combination ex24 + h26 - h27
      have h29 : x26 = 0 := by linear_combination (max_no ex26 h25) + ex18
      have h30 : y0 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey0 + h27 + h28
      have h31 : y1 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey1 + h30 - h29
      have h32 : y3 = u0*u2 + u0*u4 := by linear_combination ey3 + (u0)*ey2
      have h33 : y5 = u1*u3 + u1*u5 := by linear_combination ey5 + (u1)*ey4
      have h34 : y6 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ey6 + h32 + h33
      have h35 : y8 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey8 + (y7)*h34 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ey7
      have h36 : y1 = y8 := by linear_combination h31 - h35
      exact h36

/-- signed work balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 0) + (n 1)) - (n 2)) = ((((u 0) * ((u 2) + (u 4))) + ((u 1) * ((u 3) + (u 5)))) * (-1/2:ℝ))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl)]
  exact core2 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) _ _ _ _ _ _ _ (-1/2:ℝ) _ (Graph.row wf s u 0 11 (.bin .add 5 7) rfl rfl) (Graph.row wf s u 1 12 (.bin .mul 3 11) rfl rfl) (Graph.row wf s u 2 13 (.bin .add 6 8) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 4 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 5 16 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 15 16) rfl rfl) (Graph.row wf s u 7 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 19 (.bin .max 17 18) rfl rfl) (Graph.row wf s u 11 22 (.bin .mul 9 21) rfl rfl) (Graph.row wf s u 12 23 (.bin .mul 19 22) rfl rfl) (Graph.row wf s u 13 24 (.bin .sub 19 23) rfl rfl) (Graph.row wf s u 14 25 (.una .neg 17) rfl rfl) (Graph.row wf s u 15 26 (.bin .max 25 18) rfl rfl) rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl

theorem core3 (u6 u7 x17 x18 x19 x20 x21 x22 x23 x29 y0 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (max x17 x18))
    (ex20 : x20 = (u6 + u7))
    (ex21 : x21 = x20⁻¹)
    (ex22 : x22 = (u6 * x21))
    (ex23 : x23 = (x19 * x22))
    (ex29 : x29 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g12 : x29 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x29 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x23 := by
  have h12 : (0:ℝ) ≤ -1 + u6 := by linear_combination g12 - ex29
  have h14 : (0:ℝ) ≤ -1 + u7 := by linear_combination g14 - ex29
  have h23 : (0:ℝ) ≤ x19 := by linear_combination ((le_max_right _ _).trans_eq ex19.symm) - ex18
  have h24 : x23 = u6*x19*x21 := by linear_combination ex23 + (x19)*ex22
  have h25 : (0:ℝ) < u6 := by linear_combination h12
  have h28 : (0:ℝ) < u7 := by linear_combination h14
  have h29 : (0:ℝ) < x20 := by linear_combination h25 + h28 - ex20
  have h30 : (0:ℝ) < x21 := rcp_pos ex21 h29
  have h31 : (0:ℝ) ≤ u6*x19*x21 := by linear_combination (mul_nonneg (mul_nonneg h25.le h23) h30.le)
  have h32 : y0 ≤ x23 := by linear_combination h31 + ey0 - h24
  exact h32

/-- a heat is nonnegative -/
def Fact3 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 9) (g.valR s u 10) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 29) (0:ℝ) (Graph.row wf s u 7 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 19 (.bin .max 17 18) rfl rfl) (Graph.row wf s u 9 20 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 10 21 (.una .rcp 20) rfl rfl) (Graph.row wf s u 11 22 (.bin .mul 9 21) rfl rfl) (Graph.row wf s u 12 23 (.bin .mul 19 22) rfl rfl) (Graph.row wf s u 18 29 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 12 ⟨.ge, 9, 29⟩ rfl) (h.get 14 ⟨.ge, 10, 29⟩ rfl) (by norm_num)

theorem core4 (u6 u7 x17 x18 x19 x20 x21 x22 x23 x24 x29 y0 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (max x17 x18))
    (ex20 : x20 = (u6 + u7))
    (ex21 : x21 = x20⁻¹)
    (ex22 : x22 = (u6 * x21))
    (ex23 : x23 = (x19 * x22))
    (ex24 : x24 = (x19 - x23))
    (ex29 : x29 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g12 : x29 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x29 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x24 := by
  have h12 : (0:ℝ) ≤ -1 + u6 := by linear_combination g12 - ex29
  have h14 : (0:ℝ) ≤ -1 + u7 := by linear_combination g14 - ex29
  have h23 : (0:ℝ) ≤ x19 := by linear_combination ((le_max_right _ _).trans_eq ex19.symm) - ex18
  have h24 : x23 = u6*x19*x21 := by linear_combination ex23 + (x19)*ex22
  have h25 : x24 = -u6*x19*x21 + x19 := by linear_combination ex24 - h24
  have h28 : (0:ℝ) < u6 := by linear_combination h12
  have h29 : (0:ℝ) < u7 := by linear_combination h14
  have h30 : (0:ℝ) < x20 := by linear_combination h28 + h29 - ex20
  have h32 : (0:ℝ) < u6 + u7 := by linear_combination h30 + ex20
  have h33 : (u6 + u7)*x21 = 1 := by linear_combination (rcp_rel ex21 h30.ne') + (-x21)*ex20
  have h34 : (0:ℝ) ≤ u7*x19 := by linear_combination (mul_nonneg h29.le h23)
  have h35 : (0:ℝ) ≤ -u6*x19*x21 + x19 := nonneg_of_mul (pow_pos h32 1) (by linear_combination h34 + (-((-u6*x19)*(u6 + u7)^(0:ℕ)*(((u6 + u7)*x21)^(0:ℕ))))*h33)
  have h36 : y0 ≤ x24 := by linear_combination h35 + ey0 - h25
  exact h36

/-- b heat is nonnegative -/
def Fact4 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 1)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 9) (g.valR s u 10) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 29) (0:ℝ) (Graph.row wf s u 7 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 19 (.bin .max 17 18) rfl rfl) (Graph.row wf s u 9 20 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 10 21 (.una .rcp 20) rfl rfl) (Graph.row wf s u 11 22 (.bin .mul 9 21) rfl rfl) (Graph.row wf s u 12 23 (.bin .mul 19 22) rfl rfl) (Graph.row wf s u 13 24 (.bin .sub 19 23) rfl rfl) (Graph.row wf s u 18 29 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 12 ⟨.ge, 9, 29⟩ rfl) (h.get 14 ⟨.ge, 10, 29⟩ rfl) (by norm_num)

theorem core5 (x18 x25 x26 y0 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = (max x25 x18))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x26 := by
  have h18 : (0:ℝ) ≤ x26 := by linear_combination ((le_max_right _ _).trans_eq ex26.symm) - ex18
  have h19 : y0 ≤ x26 := by linear_combination h18 + ey0
  exact h19

/-- positive work is nonnegative -/
def Fact5 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 2)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 18) (g.valR s u 25) (g.valR s u 26) (0:ℝ) (Graph.row wf s u 7 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 15 26 (.bin .max 25 18) rfl rfl) (by norm_num)

theorem core6 (u0 u1 u2 u3 u4 u5 u6 u7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x29 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex11 : x11 = (u2 + u4))
    (ex12 : x12 = (u0 * x11))
    (ex13 : x13 = (u3 + u5))
    (ex14 : x14 = (u1 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex17 : x17 = (x15 * x16))
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (max x17 x18))
    (ex20 : x20 = (u6 + u7))
    (ex21 : x21 = x20⁻¹)
    (ex22 : x22 = (u6 * x21))
    (ex23 : x23 = (x19 * x22))
    (ex29 : x29 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g12 : x29 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x29 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u2 + u4))
    (ey1 : y1 = (u0 * y0))
    (ey2 : y2 = (u3 + u5))
    (ey3 : y3 = (u1 * y2))
    (ey4 : y4 = (y1 + y3))
    (ey5 : y5 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey8 : y8 = (max y6 y7))
    : x23 ≤ y8 := by
  have h12 : (0:ℝ) ≤ -1 + u6 := by linear_combination g12 - ex29
  have h14 : (0:ℝ) ≤ -1 + u7 := by linear_combination g14 - ex29
  have h18 : x12 = u0*u2 + u0*u4 := by linear_combination ex12 + (u0)*ex11
  have h19 : x14 = u1*u3 + u1*u5 := by linear_combination ex14 + (u1)*ex13
  have h20 : x15 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ex15 + h18 + h19
  have h21 : x17 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ex17 + (x16)*h20 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ex16
  have h23 : (0:ℝ) ≤ x19 := by linear_combination ((le_max_right _ _).trans_eq ex19.symm) - ex18
  have h24 : x23 = u6*x19*x21 := by linear_combination ex23 + (x19)*ex22
  have h25 : y1 = u0*u2 + u0*u4 := by linear_combination ey1 + (u0)*ey0
  have h26 : y3 = u1*u3 + u1*u5 := by linear_combination ey3 + (u1)*ey2
  have h27 : y4 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ey4 + h25 + h26
  have h28 : y6 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey6 + (y5)*h27 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ey5
  have h29 : y6 = x17 := by linear_combination h28 - h21
  have h30 : y7 = x18 := by linear_combination ey7 - ex18
  have h31 : y8 = x19 := ey8.trans ((congrArg₂ max h29 h30).trans ex19.symm)
  have h34 : (0:ℝ) < u6 := by linear_combination h12
  have h35 : (0:ℝ) < u7 := by linear_combination h14
  have h36 : (0:ℝ) < x20 := by linear_combination h34 + h35 - ex20
  have h38 : (0:ℝ) < u6 + u7 := by linear_combination h36 + ex20
  have h39 : (u6 + u7)*x21 = 1 := by linear_combination (rcp_rel ex21 h36.ne') + (-x21)*ex20
  have h40 : (0:ℝ) ≤ u7*x19 := by linear_combination (mul_nonneg h35.le h23)
  have h41 : (0:ℝ) ≤ -u6*x19*x21 + x19 := nonneg_of_mul (pow_pos h38 1) (by linear_combination h40 + (-((-u6*x19)*(u6 + u7)^(0:ℕ)*(((u6 + u7)*x21)^(0:ℕ))))*h39)
  have h42 : x23 ≤ y8 := by linear_combination h41 + h24 - h31
  exact h42

/-- a heat is at most total heat -/
def Fact6 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (max ((((u 0) * ((u 2) + (u 4))) + ((u 1) * ((u 3) + (u 5)))) * (-1/2:ℝ)) (0:ℝ))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl)]
  exact core6 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 29) _ _ _ _ _ (-1/2:ℝ) _ (0:ℝ) _ (Graph.row wf s u 0 11 (.bin .add 5 7) rfl rfl) (Graph.row wf s u 1 12 (.bin .mul 3 11) rfl rfl) (Graph.row wf s u 2 13 (.bin .add 6 8) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 4 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 5 16 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 15 16) rfl rfl) (Graph.row wf s u 7 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 19 (.bin .max 17 18) rfl rfl) (Graph.row wf s u 9 20 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 10 21 (.una .rcp 20) rfl rfl) (Graph.row wf s u 11 22 (.bin .mul 9 21) rfl rfl) (Graph.row wf s u 12 23 (.bin .mul 19 22) rfl rfl) (Graph.row wf s u 18 29 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 12 ⟨.ge, 9, 29⟩ rfl) (h.get 14 ⟨.ge, 10, 29⟩ rfl) rfl rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl

theorem core7 (u0 u1 u2 u3 u4 u5 u6 u7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x29 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex11 : x11 = (u2 + u4))
    (ex12 : x12 = (u0 * x11))
    (ex13 : x13 = (u3 + u5))
    (ex14 : x14 = (u1 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex17 : x17 = (x15 * x16))
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (max x17 x18))
    (ex20 : x20 = (u6 + u7))
    (ex21 : x21 = x20⁻¹)
    (ex22 : x22 = (u6 * x21))
    (ex23 : x23 = (x19 * x22))
    (ex24 : x24 = (x19 - x23))
    (ex29 : x29 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g12 : x29 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x29 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u2 + u4))
    (ey1 : y1 = (u0 * y0))
    (ey2 : y2 = (u3 + u5))
    (ey3 : y3 = (u1 * y2))
    (ey4 : y4 = (y1 + y3))
    (ey5 : y5 = ((-1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey8 : y8 = (max y6 y7))
    : x24 ≤ y8 := by
  have h12 : (0:ℝ) ≤ -1 + u6 := by linear_combination g12 - ex29
  have h14 : (0:ℝ) ≤ -1 + u7 := by linear_combination g14 - ex29
  have h18 : x12 = u0*u2 + u0*u4 := by linear_combination ex12 + (u0)*ex11
  have h19 : x14 = u1*u3 + u1*u5 := by linear_combination ex14 + (u1)*ex13
  have h20 : x15 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ex15 + h18 + h19
  have h21 : x17 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ex17 + (x16)*h20 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ex16
  have h23 : (0:ℝ) ≤ x19 := by linear_combination ((le_max_right _ _).trans_eq ex19.symm) - ex18
  have h24 : x23 = u6*x19*x21 := by linear_combination ex23 + (x19)*ex22
  have h25 : x24 = -u6*x19*x21 + x19 := by linear_combination ex24 - h24
  have h26 : y1 = u0*u2 + u0*u4 := by linear_combination ey1 + (u0)*ey0
  have h27 : y3 = u1*u3 + u1*u5 := by linear_combination ey3 + (u1)*ey2
  have h28 : y4 = u0*u2 + u0*u4 + u1*u3 + u1*u5 := by linear_combination ey4 + h26 + h27
  have h29 : y6 = -1/2*u0*u2 - 1/2*u0*u4 - 1/2*u1*u3 - 1/2*u1*u5 := by linear_combination ey6 + (y5)*h28 + (u0*u2 + u0*u4 + u1*u3 + u1*u5)*ey5
  have h30 : y6 = x17 := by linear_combination h29 - h21
  have h31 : y7 = x18 := by linear_combination ey7 - ex18
  have h32 : y8 = x19 := ey8.trans ((congrArg₂ max h30 h31).trans ex19.symm)
  have h33 : (0:ℝ) < u6 := by linear_combination h12
  have h36 : (0:ℝ) < u7 := by linear_combination h14
  have h37 : (0:ℝ) < x20 := by linear_combination h33 + h36 - ex20
  have h38 : (0:ℝ) < x21 := rcp_pos ex21 h37
  have h39 : (0:ℝ) ≤ u6*x19*x21 := by linear_combination (mul_nonneg (mul_nonneg h33.le h23) h38.le)
  have h40 : x24 ≤ y8 := by linear_combination h39 + h25 - h32
  exact h40

/-- b heat is at most total heat -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (max ((((u 0) * ((u 2) + (u 4))) + ((u 1) * ((u 3) + (u 5)))) * (-1/2:ℝ)) (0:ℝ))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl)]
  exact core7 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 29) _ _ _ _ _ (-1/2:ℝ) _ (0:ℝ) _ (Graph.row wf s u 0 11 (.bin .add 5 7) rfl rfl) (Graph.row wf s u 1 12 (.bin .mul 3 11) rfl rfl) (Graph.row wf s u 2 13 (.bin .add 6 8) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 4 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 5 16 (.lit 0xbfe0000000000000 (-1) 2) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 15 16) rfl rfl) (Graph.row wf s u 7 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 8 19 (.bin .max 17 18) rfl rfl) (Graph.row wf s u 9 20 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 10 21 (.una .rcp 20) rfl rfl) (Graph.row wf s u 11 22 (.bin .mul 9 21) rfl rfl) (Graph.row wf s u 12 23 (.bin .mul 19 22) rfl rfl) (Graph.row wf s u 13 24 (.bin .sub 19 23) rfl rfl) (Graph.row wf s u 18 29 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 12 ⟨.ge, 9, 29⟩ rfl) (h.get 14 ⟨.ge, 10, 29⟩ rfl) rfl rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl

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

def gPlan : Near.Plan := (.leaf [.fwd 11 21])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 60), (1, 851969, 60), (2, 524289, 61)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 524289, 67), (17, 524289, 67)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 67), (524289, 67)], [(524289, 60), (851969, 60), (524289, 61)], [], 1, [(524289, 60), (851969, 60), (524289, 61)], []⟩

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
def stepSource : Source := ⟨3, 0, 8, [
    .act 0,
    .act 1,
    .act 2,
    .act 3,
    .act 4,
    .act 5,
    .act 6,
    .act 7,
    .bin .add 2 4,
    .bin .mul 0 8,
    .bin .add 3 5,
    .bin .mul 1 10,
    .bin .add 9 11,
    .lit 0xbfe0000000000000 (-1) 2,
    .bin .mul 12 13,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 14 15,
    .bin .add 6 7,
    .una .rcp 17,
    .bin .mul 6 18,
    .bin .mul 16 19,
    .bin .sub 16 20,
    .una .neg 14,
    .bin .max 22 15,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4040000000000000 (32) 1],
  [20, 21, 23], [⟨.ge, 0, 24⟩, ⟨.le, 0, 25⟩, ⟨.ge, 1, 24⟩, ⟨.le, 1, 25⟩, ⟨.ge, 2, 24⟩, ⟨.le, 2, 25⟩, ⟨.ge, 3, 24⟩, ⟨.le, 3, 25⟩, ⟨.ge, 4, 24⟩, ⟨.le, 4, 25⟩, ⟨.ge, 5, 24⟩, ⟨.le, 5, 25⟩, ⟨.ge, 6, 26⟩, ⟨.le, 6, 25⟩, ⟨.ge, 7, 26⟩, ⟨.le, 7, 25⟩, ⟨.ge, 17, 27⟩, ⟨.le, 17, 28⟩]⟩
def stepIds : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
