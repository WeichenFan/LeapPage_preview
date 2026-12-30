import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 7, [
    .bin .sub 1 0,
    .bin .mul 8 9,
    .bin .add 2 10,
    .bin .sub 3 10,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 11 13,
    .bin .add 0 14,
    .lit 0x3fc0000000000000 (1) 8,
    .bin .mul 12 16,
    .bin .add 1 17,
    .bin .sub 18 15,
    .bin .mul 8 19,
    .bin .add 2 20,
    .bin .add 11 21,
    .bin .mul 16 22,
    .bin .add 0 23,
    .bin .sub 3 20,
    .bin .add 12 25,
    .lit 0x3fb0000000000000 (1) 16,
    .bin .mul 26 27,
    .bin .add 1 28,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x407f400000000000 (500) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4000000000000000 (2) 1],
  [24, 29], [⟨.ge, 0, 30⟩, ⟨.le, 0, 31⟩, ⟨.ge, 1, 30⟩, ⟨.le, 1, 31⟩, ⟨.ge, 2, 32⟩, ⟨.le, 2, 33⟩, ⟨.ge, 3, 32⟩, ⟨.le, 3, 33⟩, ⟨.ge, 4, 30⟩, ⟨.le, 4, 31⟩, ⟨.ge, 5, 30⟩, ⟨.le, 5, 31⟩, ⟨.ge, 6, 30⟩, ⟨.le, 6, 31⟩, ⟨.ge, 7, 30⟩, ⟨.le, 7, 31⟩, ⟨.ge, 8, 32⟩, ⟨.le, 8, 34⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 99, 117, 33, [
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
    .ldF 115 7 0,
    .ldF 116 7 8,
    .cvta 11 2,
    .madw 13 1 56 11,
    .ldF 14 13 0,
    .ldF 15 13 8,
    .ldF 16 13 16,
    .ldF 17 13 24,
    .ldF 18 13 32,
    .ldF 19 13 40,
    .ldF 20 13 48,
    .immF 46 0,
    .bit .ge 15 14 46,
    .imm32 98 1,
    .and32 16 98 15,
    .immF 28 4625196817309499392,
    .bit .le 19 14 28,
    .and32 20 16 19,
    .bit .ge 23 15 46,
    .and32 24 20 23,
    .bit .le 27 15 28,
    .and32 28 24 27,
    .immF 42 4641240890982006784,
    .bit .ge 31 16 42,
    .and32 32 28 31,
    .immF 44 4647503709213818880,
    .bit .le 35 16 44,
    .and32 36 32 35,
    .bit .ge 39 17 42,
    .and32 40 36 39,
    .bit .le 43 17 44,
    .and32 44 40 43,
    .bit .ge 47 18 42,
    .and32 48 44 47,
    .bit .le 51 18 44,
    .and32 52 48 51,
    .bit .ge 55 19 42,
    .and32 56 52 55,
    .bit .le 59 19 44,
    .and32 60 56 59,
    .bit .ge 63 20 46,
    .and32 64 60 63,
    .immF 48 4611686018427387904,
    .bit .le 67 20 48,
    .and32 68 64 67,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 98 1,
    .imm32 96 0,
    .movF 113 116,
    .movF 114 115], .next⟩,
  ⟨some 3, true, [
    .and32 74 98 68,
    .bin .sub 49 113 114,
    .bin .mul 52 20 49,
    .bin .add 55 14 52,
    .bin .sub 58 15 52,
    .immF 63 4598175219545276416,
    .bin .mul 61 55 63,
    .bin .add 64 114 61,
    .immF 86 4593671619917905920,
    .bin .mul 67 58 86,
    .bin .add 70 113 67,
    .bin .sub 73 70 64,
    .bin .mul 76 20 73,
    .bin .add 79 14 76,
    .bin .add 82 55 79,
    .bin .mul 85 86 82,
    .bin .add 115 114 85,
    .bin .sub 91 15 76,
    .bin .add 94 58 91,
    .immF 99 4589168020290535424,
    .bin .mul 97 94 99,
    .bin .add 116 113 97,
    .immF 108 4641240890982006784,
    .bit .ge 77 114 108,
    .and32 78 74 77,
    .immF 110 4647503709213818880,
    .bit .le 81 114 110,
    .and32 82 78 81,
    .bit .ge 85 113 108,
    .and32 86 82 85,
    .bit .le 89 113 110,
    .and32 98 86 89,
    .add32 96 96 1,
    .setpR .lt 3 96 8,
    .movF 113 116,
    .movF 114 115], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 22 3,
    .madw 24 1 16 22,
    .cvta 26 4,
    .madw 28 1 4 26,
    .stF 24 0 115,
    .stF 24 8 116,
    .st32 28 0 98], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 5, 6, 7, 8, 13, 16, 27, 30, 31, 32, 33, 34],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 4, 5, 6, 7, 8, 0, 4, 0, 0, 0, 5, 0, 6, 0, 7, 0, 0, 8, 0, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 0, 17, 0, 0],
  [0, 0, 0, 0],
  [0, 9, 10, 11, 12, 0, 14, 15, 0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 0, 28, 29, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(113, (.val 1)), (114, (.val 0)), (20, (.val 8)), (14, (.val 2)), (15, (.val 3))], [(98, (.flg true 0)), (68, (.flg false 262128)), (96, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(115, (.val 0)), (116, (.val 1))], [(1, .env), (98, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 u0 u1 u6 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex9 : x9 = (s1 - s0))
    (ex10 : x10 = (u6 * x9))
    (ex11 : x11 = (u0 + x10))
    (ex12 : x12 = (u1 - x10))
    (ex13 : x13 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex14 : x14 = (x11 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex16 : x16 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex17 : x17 = (x12 * x16))
    (ex18 : x18 = (s1 + x17))
    (ex19 : x19 = (x18 - x15))
    (ex20 : x20 = (u6 * x19))
    (ex21 : x21 = (u0 + x20))
    (ex22 : x22 = (x11 + x21))
    (ex23 : x23 = (x16 * x22))
    (ex24 : x24 = (s0 + x23))
    (ex25 : x25 = (u1 - x20))
    (ex26 : x26 = (x12 + x25))
    (ex27 : x27 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex28 : x28 = (x26 * x27))
    (ex29 : x29 = (s1 + x28))
    (ey0 : y0 = (x24 - s0))
    (ey1 : y1 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (x29 - s1))
    (ey4 : y4 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (y3 * y4))
    (ey6 : y6 = (y2 + y5))
    (ey7 : y7 = (u0 + u1))
    : y6 = y7 := by
  have h10 : x10 = -s0*u6 + s1*u6 := by linear_combination ex10 + (u6)*ex9
  have h11 : x11 = -s0*u6 + s1*u6 + u0 := by linear_combination ex11 + h10
  have h12 : x12 = s0*u6 - s1*u6 + u1 := by linear_combination ex12 - h10
  have h13 : x17 = 1/8*s0*u6 - 1/8*s1*u6 + 1/8*u1 := by linear_combination ex17 + (x16)*h12 + (s0*u6 - s1*u6 + u1)*ex16
  have h14 : x18 = 1/8*s0*u6 + s1 - 1/8*s1*u6 + 1/8*u1 := by linear_combination ex18 + h13
  have h15 : x14 = -1/4*s0*u6 + 1/4*s1*u6 + 1/4*u0 := by linear_combination ex14 + (x13)*h11 + (-s0*u6 + s1*u6 + u0)*ex13
  have h16 : x15 = s0 - 1/4*s0*u6 + 1/4*s1*u6 + 1/4*u0 := by linear_combination ex15 + h15
  have h17 : x19 = -s0 + 3/8*s0*u6 + s1 - 3/8*s1*u6 - 1/4*u0 + 1/8*u1 := by linear_combination ex19 + h14 - h16
  have h18 : x20 = -s0*u6 + 3/8*s0*u6^(2:ℕ) + s1*u6 - 3/8*s1*u6^(2:ℕ) - 1/4*u0*u6 + 1/8*u1*u6 := by linear_combination ex20 + (u6)*h17
  have h19 : x21 = -s0*u6 + 3/8*s0*u6^(2:ℕ) + s1*u6 - 3/8*s1*u6^(2:ℕ) + u0 - 1/4*u0*u6 + 1/8*u1*u6 := by linear_combination ex21 + h18
  have h20 : x22 = -2*s0*u6 + 3/8*s0*u6^(2:ℕ) + 2*s1*u6 - 3/8*s1*u6^(2:ℕ) + 2*u0 - 1/4*u0*u6 + 1/8*u1*u6 := by linear_combination ex22 + h11 + h19
  have h21 : x23 = -1/4*s0*u6 + 3/64*s0*u6^(2:ℕ) + 1/4*s1*u6 - 3/64*s1*u6^(2:ℕ) + 1/4*u0 - 1/32*u0*u6 + 1/64*u1*u6 := by linear_combination ex23 + (x22)*ex16 + (1/8)*h20
  have h22 : x24 = s0 - 1/4*s0*u6 + 3/64*s0*u6^(2:ℕ) + 1/4*s1*u6 - 3/64*s1*u6^(2:ℕ) + 1/4*u0 - 1/32*u0*u6 + 1/64*u1*u6 := by linear_combination ex24 + h21
  have h23 : x25 = s0*u6 - 3/8*s0*u6^(2:ℕ) - s1*u6 + 3/8*s1*u6^(2:ℕ) + 1/4*u0*u6 + u1 - 1/8*u1*u6 := by linear_combination ex25 - h18
  have h24 : x26 = 2*s0*u6 - 3/8*s0*u6^(2:ℕ) - 2*s1*u6 + 3/8*s1*u6^(2:ℕ) + 1/4*u0*u6 + 2*u1 - 1/8*u1*u6 := by linear_combination ex26 + h12 + h23
  have h25 : x28 = 1/8*s0*u6 - 3/128*s0*u6^(2:ℕ) - 1/8*s1*u6 + 3/128*s1*u6^(2:ℕ) + 1/64*u0*u6 + 1/8*u1 - 1/128*u1*u6 := by linear_combination ex28 + (x27)*h24 + (2*s0*u6 - 3/8*s0*u6^(2:ℕ) - 2*s1*u6 + 3/8*s1*u6^(2:ℕ) + 1/4*u0*u6 + 2*u1 - 1/8*u1*u6)*ex27
  have h26 : x29 = 1/8*s0*u6 - 3/128*s0*u6^(2:ℕ) + s1 - 1/8*s1*u6 + 3/128*s1*u6^(2:ℕ) + 1/64*u0*u6 + 1/8*u1 - 1/128*u1*u6 := by linear_combination ex29 + h25
  have h27 : y0 = -1/4*s0*u6 + 3/64*s0*u6^(2:ℕ) + 1/4*s1*u6 - 3/64*s1*u6^(2:ℕ) + 1/4*u0 - 1/32*u0*u6 + 1/64*u1*u6 := by linear_combination ey0 + h22
  have h28 : y2 = -s0*u6 + 3/16*s0*u6^(2:ℕ) + s1*u6 - 3/16*s1*u6^(2:ℕ) + u0 - 1/8*u0*u6 + 1/16*u1*u6 := by linear_combination ey2 + (y1)*h27 + (-1/4*s0*u6 + 3/64*s0*u6^(2:ℕ) + 1/4*s1*u6 - 3/64*s1*u6^(2:ℕ) + 1/4*u0 - 1/32*u0*u6 + 1/64*u1*u6)*ey1
  have h29 : y3 = 1/8*s0*u6 - 3/128*s0*u6^(2:ℕ) - 1/8*s1*u6 + 3/128*s1*u6^(2:ℕ) + 1/64*u0*u6 + 1/8*u1 - 1/128*u1*u6 := by linear_combination ey3 + h26
  have h30 : y5 = s0*u6 - 3/16*s0*u6^(2:ℕ) - s1*u6 + 3/16*s1*u6^(2:ℕ) + 1/8*u0*u6 + u1 - 1/16*u1*u6 := by linear_combination ey5 + (y4)*h29 + (1/8*s0*u6 - 3/128*s0*u6^(2:ℕ) - 1/8*s1*u6 + 3/128*s1*u6^(2:ℕ) + 1/64*u0*u6 + 1/8*u1 - 1/128*u1*u6)*ey4
  have h31 : y6 = u0 + u1 := by linear_combination ey6 + h28 + h30
  have h32 : y6 = y7 := by linear_combination h31 - ey7
  exact h32

/-- stored energy gain equals absorbed energy over one second -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((((n 0) - (s 0)) * (4:ℝ)) + (((n 1) - (s 1)) * (8:ℝ))) = ((u 0) + (u 1))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) _ (4:ℝ) _ _ (8:ℝ) _ _ _ (Graph.row wf s u 0 9 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 2 11 (.bin .add 2 10) rfl rfl) (Graph.row wf s u 3 12 (.bin .sub 3 10) rfl rfl) (Graph.row wf s u 4 13 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 5 14 (.bin .mul 11 13) rfl rfl) (Graph.row wf s u 6 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 7 16 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 8 17 (.bin .mul 12 16) rfl rfl) (Graph.row wf s u 9 18 (.bin .add 1 17) rfl rfl) (Graph.row wf s u 10 19 (.bin .sub 18 15) rfl rfl) (Graph.row wf s u 11 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 12 21 (.bin .add 2 20) rfl rfl) (Graph.row wf s u 13 22 (.bin .add 11 21) rfl rfl) (Graph.row wf s u 14 23 (.bin .mul 16 22) rfl rfl) (Graph.row wf s u 15 24 (.bin .add 0 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .sub 3 20) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 12 25) rfl rfl) (Graph.row wf s u 18 27 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 19 28 (.bin .mul 26 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 1 28) rfl rfl) rfl (by norm_num) rfl rfl (by norm_num) rfl rfl rfl

theorem core1 (s0 s1 u0 u1 u6 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : ℝ)
    (ex9 : x9 = (s1 - s0))
    (ex10 : x10 = (u6 * x9))
    (ex11 : x11 = (u0 + x10))
    (ex12 : x12 = (u1 - x10))
    (ex13 : x13 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex14 : x14 = (x11 * x13))
    (ex15 : x15 = (s0 + x14))
    (ex16 : x16 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex17 : x17 = (x12 * x16))
    (ex18 : x18 = (s1 + x17))
    (ex19 : x19 = (x18 - x15))
    (ex20 : x20 = (u6 * x19))
    (ex21 : x21 = (u0 + x20))
    (ex22 : x22 = (x11 + x21))
    (ex23 : x23 = (x16 * x22))
    (ex24 : x24 = (s0 + x23))
    (ex25 : x25 = (u1 - x20))
    (ex26 : x26 = (x12 + x25))
    (ex27 : x27 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex28 : x28 = (x26 * x27))
    (ex29 : x29 = (s1 + x28))
    (ey0 : y0 = (x24 - x29))
    (ey1 : y1 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ey2 : y2 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey3 : y3 = ((3:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey4 : y4 = (u6 * y3))
    (ey5 : y5 = (u0 * y1))
    (ey6 : y6 = (u1 * y2))
    (ey7 : y7 = (y5 - y6))
    (ey8 : y8 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9 : y9 = (y8 - y4))
    (ey10 : y10 = (y9 * y9))
    (ey11 : y11 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey12 : y12 = (y10 * y11))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (s0 - s1))
    (ey15 : y15 = (y13 * y14))
    (ey16 : y16 = (y4 * y11))
    (ey17 : y17 = (y8 - y16))
    (ey18 : y18 = (y7 * y17))
    (ey19 : y19 = (y15 + y18))
    : y0 = y19 := by
  have h10 : x10 = -s0*u6 + s1*u6 := by linear_combination ex10 + (u6)*ex9
  have h11 : x11 = -s0*u6 + s1*u6 + u0 := by linear_combination ex11 + h10
  have h12 : x12 = s0*u6 - s1*u6 + u1 := by linear_combination ex12 - h10
  have h13 : x14 = -1/4*s0*u6 + 1/4*s1*u6 + 1/4*u0 := by linear_combination ex14 + (x13)*h11 + (-s0*u6 + s1*u6 + u0)*ex13
  have h14 : x15 = s0 - 1/4*s0*u6 + 1/4*s1*u6 + 1/4*u0 := by linear_combination ex15 + h13
  have h15 : x17 = 1/8*s0*u6 - 1/8*s1*u6 + 1/8*u1 := by linear_combination ex17 + (x16)*h12 + (s0*u6 - s1*u6 + u1)*ex16
  have h16 : x18 = 1/8*s0*u6 + s1 - 1/8*s1*u6 + 1/8*u1 := by linear_combination ex18 + h15
  have h17 : x19 = -s0 + 3/8*s0*u6 + s1 - 3/8*s1*u6 - 1/4*u0 + 1/8*u1 := by linear_combination ex19 + h16 - h14
  have h18 : x20 = -s0*u6 + 3/8*s0*u6^(2:ℕ) + s1*u6 - 3/8*s1*u6^(2:ℕ) - 1/4*u0*u6 + 1/8*u1*u6 := by linear_combination ex20 + (u6)*h17
  have h19 : x21 = -s0*u6 + 3/8*s0*u6^(2:ℕ) + s1*u6 - 3/8*s1*u6^(2:ℕ) + u0 - 1/4*u0*u6 + 1/8*u1*u6 := by linear_combination ex21 + h18
  have h20 : x22 = -2*s0*u6 + 3/8*s0*u6^(2:ℕ) + 2*s1*u6 - 3/8*s1*u6^(2:ℕ) + 2*u0 - 1/4*u0*u6 + 1/8*u1*u6 := by linear_combination ex22 + h11 + h19
  have h21 : x23 = -1/4*s0*u6 + 3/64*s0*u6^(2:ℕ) + 1/4*s1*u6 - 3/64*s1*u6^(2:ℕ) + 1/4*u0 - 1/32*u0*u6 + 1/64*u1*u6 := by linear_combination ex23 + (x22)*ex16 + (1/8)*h20
  have h22 : x24 = s0 - 1/4*s0*u6 + 3/64*s0*u6^(2:ℕ) + 1/4*s1*u6 - 3/64*s1*u6^(2:ℕ) + 1/4*u0 - 1/32*u0*u6 + 1/64*u1*u6 := by linear_combination ex24 + h21
  have h23 : x25 = s0*u6 - 3/8*s0*u6^(2:ℕ) - s1*u6 + 3/8*s1*u6^(2:ℕ) + 1/4*u0*u6 + u1 - 1/8*u1*u6 := by linear_combination ex25 - h18
  have h24 : x26 = 2*s0*u6 - 3/8*s0*u6^(2:ℕ) - 2*s1*u6 + 3/8*s1*u6^(2:ℕ) + 1/4*u0*u6 + 2*u1 - 1/8*u1*u6 := by linear_combination ex26 + h12 + h23
  have h25 : x28 = 1/8*s0*u6 - 3/128*s0*u6^(2:ℕ) - 1/8*s1*u6 + 3/128*s1*u6^(2:ℕ) + 1/64*u0*u6 + 1/8*u1 - 1/128*u1*u6 := by linear_combination ex28 + (x27)*h24 + (2*s0*u6 - 3/8*s0*u6^(2:ℕ) - 2*s1*u6 + 3/8*s1*u6^(2:ℕ) + 1/4*u0*u6 + 2*u1 - 1/8*u1*u6)*ex27
  have h26 : x29 = 1/8*s0*u6 - 3/128*s0*u6^(2:ℕ) + s1 - 1/8*s1*u6 + 3/128*s1*u6^(2:ℕ) + 1/64*u0*u6 + 1/8*u1 - 1/128*u1*u6 := by linear_combination ex29 + h25
  have h27 : y4 = 3/8*u6 := by linear_combination ey4 + (u6)*ey3
  have h28 : y5 = 1/4*u0 := by linear_combination ey5 + (u0)*ey1
  have h29 : y6 = 1/8*u1 := by linear_combination ey6 + (u1)*ey2
  have h30 : y7 = 1/4*u0 - 1/8*u1 := by linear_combination ey7 + h28 - h29
  have h31 : y9 = 1 - 3/8*u6 := by linear_combination ey9 + ey8 - h27
  have h32 : y10 = 1 - 3/4*u6 + 9/64*u6^(2:ℕ) := by linear_combination ey10 + (y9)*h31 + (1 - 3/8*u6)*h31
  have h33 : y12 = 1/2 - 3/8*u6 + 9/128*u6^(2:ℕ) := by linear_combination ey12 + (y11)*h32 + (1 - 3/4*u6 + 9/64*u6^(2:ℕ))*ey11
  have h34 : y13 = 1 - 3/8*u6 + 9/128*u6^(2:ℕ) := by linear_combination ey13 + ey11 + h33
  have h35 : y15 = s0 - 3/8*s0*u6 + 9/128*s0*u6^(2:ℕ) - s1 + 3/8*s1*u6 - 9/128*s1*u6^(2:ℕ) := by linear_combination ey15 + (y14)*h34 + (1 - 3/8*u6 + 9/128*u6^(2:ℕ))*ey14
  have h36 : y16 = 3/16*u6 := by linear_combination ey16 + (y11)*h27 + (3/8*u6)*ey11
  have h37 : y17 = 1 - 3/16*u6 := by linear_combination ey17 + ey8 - h36
  have h38 : y18 = 1/4*u0 - 3/64*u0*u6 - 1/8*u1 + 3/128*u1*u6 := by linear_combination ey18 + (y17)*h30 + (1/4*u0 - 1/8*u1)*h37
  have h39 : y0 = s0 - 3/8*s0*u6 + 9/128*s0*u6^(2:ℕ) - s1 + 3/8*s1*u6 - 9/128*s1*u6^(2:ℕ) + 1/4*u0 - 3/64*u0*u6 - 1/8*u1 + 3/128*u1*u6 := by linear_combination ey0 + h22 - h26
  have h40 : y19 = s0 - 3/8*s0*u6 + 9/128*s0*u6^(2:ℕ) - s1 + 3/8*s1*u6 - 9/128*s1*u6^(2:ℕ) + 1/4*u0 - 3/64*u0*u6 - 1/8*u1 + 3/128*u1*u6 := by linear_combination ey19 + h35 + h38
  have h41 : y0 = y19 := by linear_combination h39 - h40
  exact h41

/-- temperature difference after one second -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 0) - (n 1)) = ((((1/2:ℝ) + ((((1:ℝ) - ((u 6) * (3/8:ℝ))) * ((1:ℝ) - ((u 6) * (3/8:ℝ)))) * (1/2:ℝ))) * ((s 0) - (s 1))) + ((((u 0) * (1/4:ℝ)) - ((u 1) * (1/8:ℝ))) * ((1:ℝ) - (((u 6) * (3/8:ℝ)) * (1/2:ℝ)))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 6 8 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) _ (1/4:ℝ) (1/8:ℝ) (3/8:ℝ) _ _ _ _ (1:ℝ) _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 9 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 10 (.bin .mul 8 9) rfl rfl) (Graph.row wf s u 2 11 (.bin .add 2 10) rfl rfl) (Graph.row wf s u 3 12 (.bin .sub 3 10) rfl rfl) (Graph.row wf s u 4 13 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 5 14 (.bin .mul 11 13) rfl rfl) (Graph.row wf s u 6 15 (.bin .add 0 14) rfl rfl) (Graph.row wf s u 7 16 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 8 17 (.bin .mul 12 16) rfl rfl) (Graph.row wf s u 9 18 (.bin .add 1 17) rfl rfl) (Graph.row wf s u 10 19 (.bin .sub 18 15) rfl rfl) (Graph.row wf s u 11 20 (.bin .mul 8 19) rfl rfl) (Graph.row wf s u 12 21 (.bin .add 2 20) rfl rfl) (Graph.row wf s u 13 22 (.bin .add 11 21) rfl rfl) (Graph.row wf s u 14 23 (.bin .mul 16 22) rfl rfl) (Graph.row wf s u 15 24 (.bin .add 0 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .sub 3 20) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 12 25) rfl rfl) (Graph.row wf s u 18 27 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 19 28 (.bin .mul 26 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 1 28) rfl rfl) rfl (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl (by norm_num) rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (u6 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = ((3:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey2 : y2 = (u6 * y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y3 - y2))
    (ey5 : y5 = (y4 * y4))
    (ey6 : y6 = (y0 * y5))
    (ey7 : y7 = (y0 + y6))
    : y0 ≤ y7 := by
  have h2 : y2 = 3/8*u6 := by linear_combination ey2 + (u6)*ey1
  have h3 : y4 = 1 - 3/8*u6 := by linear_combination ey4 + ey3 - h2
  have h4 : y5 = 1 - 3/4*u6 + 9/64*u6^(2:ℕ) := by linear_combination ey5 + (y4)*h3 + (1 - 3/8*u6)*h3
  have h5 : y6 = 1/2 - 3/8*u6 + 9/128*u6^(2:ℕ) := by linear_combination ey6 + (y5)*ey0 + (1/2)*h4
  have h6 : y7 = 1 - 3/8*u6 + 9/128*u6^(2:ℕ) := by linear_combination ey7 + ey0 + h5
  have h7 : (0:ℝ) ≤ 1/2 := by norm_num
  have h8 : (0:ℝ) ≤ 1/2 - 3/8*u6 + 9/128*u6^(2:ℕ) := by linear_combination (mul_nonneg (sq_nonneg (1 - 3/8*u6)) h7)
  have h9 : y0 ≤ y7 := by linear_combination h8 + ey0 - h6
  exact h9

/-- homogeneous gap multiplier stays positive -/
def Fact2 (s u n : Nat → ℝ) : Prop := (1/2:ℝ) ≤ ((1/2:ℝ) + ((1/2:ℝ) * (((1:ℝ) - ((u 6) * (3/8:ℝ))) * ((1:ℝ) - ((u 6) * (3/8:ℝ))))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 6 8 rfl rfl)]
  exact core2 (g.valR s u 8) (1/2:ℝ) (3/8:ℝ) _ (1:ℝ) _ _ _ _ (by norm_num) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl

theorem core3 (u6 x32 x34 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex32 : x32 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g16 : x32 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g17 : u6 ≤ x34 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((3:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey1 : y1 = (u6 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y2 - y1))
    (ey4 : y4 = (y3 * y3))
    (ey5 : y5 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = (y5 + y6))
    : y7 ≤ y2 := by
  have h0 : (0:ℝ) ≤ u6 := by linear_combination g16 - ex32
  have h1 : (0:ℝ) ≤ 2 - u6 := by linear_combination g17 + ex34
  have h2 : y1 = 3/8*u6 := by linear_combination ey1 + (u6)*ey0
  have h3 : y3 = 1 - 3/8*u6 := by linear_combination ey3 + ey2 - h2
  have h4 : y4 = 1 - 3/4*u6 + 9/64*u6^(2:ℕ) := by linear_combination ey4 + (y3)*h3 + (1 - 3/8*u6)*h3
  have h5 : y6 = 1/2 - 3/8*u6 + 9/128*u6^(2:ℕ) := by linear_combination ey6 + (y5)*h4 + (1 - 3/4*u6 + 9/64*u6^(2:ℕ))*ey5
  have h6 : y7 = 1 - 3/8*u6 + 9/128*u6^(2:ℕ) := by linear_combination ey7 + ey5 + h5
  have h7 : (0:ℝ) ≤ 3/8 - 9/128*u6 := by linear_combination 9/128*h1
  have h8 : (0:ℝ) ≤ 3/8*u6 - 9/128*u6^(2:ℕ) := by linear_combination (mul_nonneg h0 h7)
  have h9 : y7 ≤ y2 := by linear_combination h8 + h6 - ey2
  exact h9

/-- homogeneous gap does not amplify -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((1/2:ℝ) + ((((1:ℝ) - ((u 6) * (3/8:ℝ))) * ((1:ℝ) - ((u 6) * (3/8:ℝ)))) * (1/2:ℝ))) ≤ (1:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 6 8 rfl rfl)]
  exact core3 (g.valR s u 8) (g.valR s u 32) (g.valR s u 34) (3/8:ℝ) _ (1:ℝ) _ _ (1/2:ℝ) _ _ (Graph.row wf s u 23 32 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 25 34 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 16 ⟨.ge, 8, 32⟩ rfl) (h.get 17 ⟨.le, 8, 34⟩ rfl) (by norm_num) rfl (by norm_num) rfl rfl (by norm_num) rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 9 26])
def gStep : StepCert := ⟨100, gPlan, [(0, 587073, 61), (1, 715585, 62)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(587073, 61), (715585, 62)], [], 1, [(587073, 61), (715585, 62)], []⟩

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
def stepSource : Source := ⟨2, 7, 0, [
    .state 0,
    .state 1,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .bin .sub 1 0,
    .bin .mul 8 9,
    .bin .add 2 10,
    .bin .sub 3 10,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 11 13,
    .bin .add 0 14,
    .lit 0x3fc0000000000000 (1) 8,
    .bin .mul 12 16,
    .bin .add 1 17,
    .bin .sub 18 15,
    .bin .mul 8 19,
    .bin .add 2 20,
    .bin .sub 3 20,
    .bin .add 11 21,
    .bin .mul 16 23,
    .bin .add 0 24,
    .bin .add 12 22,
    .lit 0x3fb0000000000000 (1) 16,
    .bin .mul 26 27,
    .bin .add 1 28,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x407f400000000000 (500) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4000000000000000 (2) 1],
  [25, 29], [⟨.ge, 0, 30⟩, ⟨.le, 0, 31⟩, ⟨.ge, 1, 30⟩, ⟨.le, 1, 31⟩, ⟨.ge, 2, 32⟩, ⟨.le, 2, 33⟩, ⟨.ge, 3, 32⟩, ⟨.le, 3, 33⟩, ⟨.ge, 4, 30⟩, ⟨.le, 4, 31⟩, ⟨.ge, 5, 30⟩, ⟨.le, 5, 31⟩, ⟨.ge, 6, 30⟩, ⟨.le, 6, 31⟩, ⟨.ge, 7, 30⟩, ⟨.le, 7, 31⟩, ⟨.ge, 8, 32⟩, ⟨.le, 8, 34⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
