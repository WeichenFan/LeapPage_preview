import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 9, [
    .bin .sub 10 0,
    .bin .sub 0 11,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 13 14 14 2,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 12 14 16 15,
    .bin .sub 0 1,
    .bin .mul 4 18,
    .bin .mul 3 17,
    .bin .sub 5 0,
    .bin .mul 8 21,
    .bin .add 20 22,
    .bin .sub 23 19,
    .una .rcp 7,
    .bin .mul 24 25,
    .bin .sub 5 1,
    .bin .mul 9 27,
    .bin .add 19 28,
    .lit 0x4070000000000000 (256) 1,
    .lit 0x4080000000000000 (512) 1,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4060000000000000 (128) 1,
    .lit 0x40b0000000000000 (4096) 1,
    .lit 0x4074000000000000 (320) 1,
    .lit 0x4078000000000000 (384) 1,
    .bin .sub 16 2,
    .bin .mul 2 38],
  [26, 29, 17], [⟨.ge, 0, 30⟩, ⟨.le, 0, 31⟩, ⟨.ge, 1, 30⟩, ⟨.le, 1, 31⟩, ⟨.ge, 2, 14⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 32⟩, ⟨.ge, 4, 14⟩, ⟨.le, 4, 33⟩, ⟨.ge, 5, 30⟩, ⟨.le, 5, 31⟩, ⟨.ge, 6, 16⟩, ⟨.le, 6, 34⟩, ⟨.ge, 7, 16⟩, ⟨.le, 7, 35⟩, ⟨.ge, 8, 14⟩, ⟨.le, 8, 33⟩, ⟨.ge, 9, 14⟩, ⟨.le, 9, 33⟩, ⟨.ge, 10, 30⟩, ⟨.le, 10, 36⟩, ⟨.ge, 11, 37⟩, ⟨.le, 11, 31⟩, ⟨.ge, 39, 14⟩, ⟨.le, 39, 14⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 134, 151, 37, [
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
    .ldF 148 7 0,
    .ldF 149 7 8,
    .ldF 150 7 16,
    .cvta 12 2,
    .madw 14 1 72 12,
    .ldF 24 14 0,
    .ldF 25 14 8,
    .ldF 26 14 16,
    .ldF 27 14 24,
    .ldF 28 14 32,
    .ldF 29 14 40,
    .ldF 30 14 48,
    .ldF 31 14 56,
    .ldF 32 14 64,
    .una .rcp 33 28,
    .immF 60 0,
    .bit .ge 15 24 60,
    .imm32 133 1,
    .and32 16 133 15,
    .immF 38 4652218415073722368,
    .bit .le 19 24 38,
    .and32 20 16 19,
    .bit .ge 23 25 60,
    .and32 24 20 23,
    .immF 62 4625196817309499392,
    .bit .le 27 25 62,
    .and32 28 24 27,
    .immF 64 4643211215818981376,
    .bit .ge 31 26 64,
    .and32 32 28 31,
    .immF 70 4647714815446351872,
    .bit .le 35 26 70,
    .and32 36 32 35,
    .immF 52 4607182418800017408,
    .bit .ge 39 27 52,
    .and32 40 36 39,
    .immF 50 4638707616191610880,
    .bit .le 43 27 50,
    .and32 44 40 43,
    .bit .ge 47 28 52,
    .and32 48 44 47,
    .immF 54 4661225614328463360,
    .bit .le 51 28 54,
    .and32 52 48 51,
    .bit .ge 55 29 60,
    .and32 56 52 55,
    .bit .le 59 29 62,
    .and32 60 56 59,
    .bit .ge 63 30 60,
    .and32 64 60 63,
    .bit .le 67 30 62,
    .and32 68 64 67,
    .bit .ge 71 31 64,
    .and32 72 68 71,
    .immF 66 4644337115725824000,
    .bit .le 75 31 66,
    .and32 76 72 75,
    .immF 68 4645463015632666624,
    .bit .ge 79 32 68,
    .and32 80 76 79,
    .bit .le 83 32 70,
    .and32 84 80 83,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 133 1,
    .imm32 131 0,
    .movF 145 150,
    .movF 146 149,
    .movF 147 148], .next⟩,
  ⟨some 3, true, [
    .and32 90 133 84,
    .bin .sub 71 31 147,
    .bin .sub 74 147 32,
    .immF 141 0,
    .sel .gt 77 74 141 141 145,
    .immF 137 4607182418800017408,
    .sel .gt 150 71 141 137 77,
    .bin .sub 87 147 146,
    .bin .mul 90 25 87,
    .bin .mul 93 24 150,
    .bin .sub 96 26 147,
    .bin .mul 99 29 96,
    .bin .add 102 93 99,
    .bin .sub 105 102 90,
    .bin .mul 148 105 33,
    .bin .sub 111 26 146,
    .bin .mul 114 30 111,
    .bin .add 149 90 114,
    .bin .sub 120 137 145,
    .bin .mul 123 145 120,
    .immF 131 4643211215818981376,
    .bit .ge 93 147 131,
    .and32 94 90 93,
    .immF 133 4647714815446351872,
    .bit .le 97 147 133,
    .and32 98 94 97,
    .bit .ge 101 146 131,
    .and32 102 98 101,
    .bit .le 105 146 133,
    .and32 106 102 105,
    .bit .ge 109 145 141,
    .and32 110 106 109,
    .bit .le 113 145 137,
    .and32 114 110 113,
    .bit .ge 117 123 141,
    .and32 118 114 117,
    .bit .le 121 123 141,
    .and32 133 118 121,
    .add32 131 131 1,
    .setpR .lt 3 131 8,
    .movF 145 150,
    .movF 146 149,
    .movF 147 148], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 25 3,
    .madw 27 1 24 25,
    .cvta 29 4,
    .madw 31 1 4 29,
    .stF 27 0 148,
    .stF 27 8 149,
    .stF 27 16 150,
    .st32 31 0 133], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 25, 30, 31, 32, 33, 34, 35, 36, 37],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 25, 0, 6, 0, 0, 0, 7, 0, 8, 0, 0, 9, 0, 0, 10, 0, 0, 11, 0, 0, 12, 0, 0, 13, 0, 14, 0, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 0, 21, 0, 0, 22, 0, 23, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 12, 13, 0, 15, 0, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 38, 39, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 24, 0, 25, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(31, (.val 10)), (147, (.val 0)), (32, (.val 11)), (145, (.val 2)), (146, (.val 1)), (25, (.val 4)), (24, (.val 3)), (26, (.val 5)), (29, (.val 8)), (33, (.val 25)), (30, (.val 9))], [(133, (.flg true 0)), (84, (.flg false 16777152)), (131, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(148, (.val 0)), (149, (.val 1)), (150, (.val 2))], [(1, .env), (133, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 639), (3, 639)]

theorem core0 (s0 s1 u0 u1 u2 u4 u5 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (s0 - s1))
    (ex19 : x19 = (u1 * x18))
    (ex20 : x20 = (u0 * x17))
    (ex21 : x21 = (u2 - s0))
    (ex22 : x22 = (u5 * x21))
    (ex23 : x23 = (x20 + x22))
    (ex24 : x24 = (x23 - x19))
    (ex25 : x25 = u4⁻¹)
    (ex26 : x26 = (x24 * x25))
    (g14 : x16 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - s1))
    (ey1 : y1 = (u1 * y0))
    (ey2 : y2 = (s0 - u2))
    (ey3 : y3 = (u5 * y2))
    (ey4 : y4 = (x26 * u4))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (y1 + y5))
    (ey7 : y7 = (x17 * u0))
    : y6 = y7 := by
  have bd0 : (1:ℝ) ≤ u4 := by linear_combination g14 - ex16
  have bd1 : 0 < (1:ℝ) := by norm_num
  have bd2 : 0 < u4 := lt_of_lt_of_le bd1 bd0
  have bd3 : u4 * x25 = 1 := by rw [ex25]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination (-1) * ey7 + ey6 + ey5 + ey4 + ey3 + (u5) * ey2 + ey1 + (u1) * ey0 + (u4) * ex26 + (x24) * bd3 + ex24 + ex23 + ex22 + (u5) * ex21 + ex20 + (-1) * ex19 + (-u1) * ex18

/-- plate power balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((u 1) * ((s 0) - (s 1))) + (((u 5) * ((s 0) - (u 2))) + ((n 0) * (u 4)))) = ((n 2) * (u 0))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 5 8 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) _ _ _ _ _ _ _ _ (Graph.row wf s u 4 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 6 18 (.bin .sub 0 1) rfl rfl) (Graph.row wf s u 7 19 (.bin .mul 4 18) rfl rfl) (Graph.row wf s u 8 20 (.bin .mul 3 17) rfl rfl) (Graph.row wf s u 9 21 (.bin .sub 5 0) rfl rfl) (Graph.row wf s u 10 22 (.bin .mul 8 21) rfl rfl) (Graph.row wf s u 11 23 (.bin .add 20 22) rfl rfl) (Graph.row wf s u 12 24 (.bin .sub 23 19) rfl rfl) (Graph.row wf s u 13 25 (.una .rcp 7) rfl rfl) (Graph.row wf s u 14 26 (.bin .mul 24 25) rfl rfl) (h.get 14 ⟨.ge, 7, 16⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 u1 u2 u6 x18 x19 x27 x28 x29 y0 y1 y2 y3 y4 : ℝ)
    (ex18 : x18 = (s0 - s1))
    (ex19 : x19 = (u1 * x18))
    (ex27 : x27 = (u2 - s1))
    (ex28 : x28 = (u6 * x27))
    (ex29 : x29 = (x19 + x28))
    (ey0 : y0 = (s1 - u2))
    (ey1 : y1 = (u6 * y0))
    (ey2 : y2 = (x29 + y1))
    (ey3 : y3 = (s0 - s1))
    (ey4 : y4 = (u1 * y3))
    : y2 = y4 := by
  have h10 : x28 = -s1*u6 + u2*u6 := by linear_combination ex28 + (u6)*ex27
  have h11 : x19 = s0*u1 - s1*u1 := by linear_combination ex19 + (u1)*ex18
  have h12 : x29 = s0*u1 - s1*u1 - s1*u6 + u2*u6 := by linear_combination ex29 + h11 + h10
  have h13 : y1 = s1*u6 - u2*u6 := by linear_combination ey1 + (u6)*ey0
  have h14 : y2 = s0*u1 - s1*u1 := by linear_combination ey2 + h12 + h13
  have h15 : y4 = s0*u1 - s1*u1 := by linear_combination ey4 + (u1)*ey3
  have h16 : y2 = y4 := by linear_combination h14 - h15
  exact h16

/-- food power balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 1) + ((u 6) * ((s 1) - (u 2)))) = ((u 1) * ((s 0) - (s 1)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 6 9 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 4) (g.valR s u 5) (g.valR s u 9) (g.valR s u 18) (g.valR s u 19) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) _ _ _ _ _ (Graph.row wf s u 6 18 (.bin .sub 0 1) rfl rfl) (Graph.row wf s u 7 19 (.bin .mul 4 18) rfl rfl) (Graph.row wf s u 15 27 (.bin .sub 5 1) rfl rfl) (Graph.row wf s u 16 28 (.bin .mul 9 27) rfl rfl) (Graph.row wf s u 17 29 (.bin .add 19 28) rfl rfl) rfl rfl rfl rfl rfl

theorem core2 (s0 s1 u0 u2 u4 u5 u6 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = (u0 * x17))
    (ex21 : x21 = (u2 - s0))
    (ex22 : x22 = (u5 * x21))
    (ex23 : x23 = (x20 + x22))
    (ex24 : x24 = (x23 - x19))
    (ex25 : x25 = u4⁻¹)
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = (u2 - s1))
    (ex28 : x28 = (u6 * x27))
    (ex29 : x29 = (x19 + x28))
    (g14 : x16 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - u2))
    (ey1 : y1 = (u5 * y0))
    (ey2 : y2 = (s1 - u2))
    (ey3 : y3 = (u6 * y2))
    (ey4 : y4 = (x26 * u4))
    (ey5 : y5 = (x29 + y4))
    (ey6 : y6 = (y1 + y5))
    (ey7 : y7 = (y3 + y6))
    (ey8 : y8 = (x17 * u0))
    : y7 = y8 := by
  have bd0 : (1:ℝ) ≤ u4 := by linear_combination g14 - ex16
  have bd1 : 0 < (1:ℝ) := by norm_num
  have bd2 : 0 < u4 := lt_of_lt_of_le bd1 bd0
  have bd3 : u4 * x25 = 1 := by rw [ex25]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination (-1) * ey8 + ey7 + ey6 + ey5 + ey4 + ey3 + (u6) * ey2 + ey1 + (u5) * ey0 + ex29 + ex28 + (u6) * ex27 + (u4) * ex26 + (x24) * bd3 + ex24 + ex23 + ex22 + (u5) * ex21 + ex20

/-- internal contact power cancels -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((u 6) * ((s 1) - (u 2))) + (((u 5) * ((s 0) - (u 2))) + ((n 1) + ((n 0) * (u 4))))) = ((n 2) * (u 0))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 6 9 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 16) (g.valR s u 17) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 4 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 20 (.bin .mul 3 17) rfl rfl) (Graph.row wf s u 9 21 (.bin .sub 5 0) rfl rfl) (Graph.row wf s u 10 22 (.bin .mul 8 21) rfl rfl) (Graph.row wf s u 11 23 (.bin .add 20 22) rfl rfl) (Graph.row wf s u 12 24 (.bin .sub 23 19) rfl rfl) (Graph.row wf s u 13 25 (.una .rcp 7) rfl rfl) (Graph.row wf s u 14 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 15 27 (.bin .sub 5 1) rfl rfl) (Graph.row wf s u 16 28 (.bin .mul 9 27) rfl rfl) (Graph.row wf s u 17 29 (.bin .add 19 28) rfl rfl) (h.get 14 ⟨.ge, 7, 16⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s0 s2 u7 u8 x12 x13 x14 x15 x16 x17 x36 x37 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ)
    (ex12 : x12 = (u7 - s0))
    (ex13 : x13 = (s0 - u8))
    (ex14 : x14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15a : x14 < x13 → x15 = x14)
    (ex15b : x13 ≤ x14 → x15 = s2)
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17a : x14 < x12 → x17 = x16)
    (ex17b : x12 ≤ x14 → x17 = x15)
    (ex36 : x36 = ((320:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex37 : x37 = ((384:ℤ):ℝ)/((1:ℕ):ℝ))
    (g21 : u7 ≤ x36 + ((0:ℕ):ℝ)/2^0)
    (g22 : x37 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x17 - s2))
    (ey1 : y1 = (u7 - s0))
    (ey2 : y2 = (s0 - u8))
    (ey3 : y3 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y3 - s2))
    (ey5 : y5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6a : y5 < y1 → y6 = y3)
    (ey6b : y1 ≤ y5 → y6 = y5)
    (ey7a : y5 < y2 → y7 = y3)
    (ey7b : y2 ≤ y5 → y7 = y5)
    (ey8 : y8 = (y4 * y6))
    (ey9 : y9 = (s2 * y7))
    (ey10 : y10 = (y8 - y9))
    : y0 = y10 := by
  rcases lt_or_ge y5 y2 with c0 | c0
  · rcases lt_or_ge y5 y1 with c1 | c1
    · have h5 : (0:ℝ) ≤ 320 - u7 := by linear_combination g21 + ex36
      have h6 : (0:ℝ) ≤ -384 + u8 := by linear_combination g22 - ex37
      have h11 : (0:ℝ) < -s0 + u7 := by linear_combination c1 - ey5 + ey1
      have h12 : (0:ℝ) < s0 - u8 := by linear_combination c0 - ey5 + ey2
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/66*h5 + 1/66*h6 + 1/66*h11 + 1/66*h12)).elim
    · rcases lt_or_ge x14 x12 with c2 | c2
      · have h5 : (0:ℝ) ≤ 320 - u7 := by linear_combination g21 + ex36
        have h6 : (0:ℝ) ≤ -384 + u8 := by linear_combination g22 - ex37
        have h8 : (0:ℝ) < -s0 + u7 := by linear_combination c2 - ex14 + ex12
        have h12 : (0:ℝ) < s0 - u8 := by linear_combination c0 - ey5 + ey2
        exact (lt_irrefl (0:ℝ) (by linear_combination 1/66*h5 + 1/66*h6 + 1/66*h8 + 1/66*h12)).elim
      · rcases lt_or_ge x14 x13 with c3 | c3
        · have h10 : x15 = 0 := by linear_combination (ex15a c3) + ex14
          have h11 : x17 = 0 := by linear_combination (ex17b c2) + h10
          have h12 : y0 = -s2 := by linear_combination ey0 + h11
          have h13 : y4 = 1 - s2 := by linear_combination ey4 + ey3
          have h14 : y6 = 0 := by linear_combination (ey6b c1) + ey5
          have h15 : y7 = 1 := by linear_combination (ey7a c0) + ey3
          have h16 : y8 = 0 := by linear_combination ey8 + (y6)*h13 + (1 - s2)*h14
          have h17 : y9 = s2 := by linear_combination ey9 + (s2)*h15
          have h18 : y10 = -s2 := by linear_combination ey10 + h16 - h17
          have h19 : y0 = y10 := by linear_combination h12 - h18
          exact h19
        · have h9 : (0:ℝ) ≤ -s0 + u8 := by linear_combination c3 - ex13 + ex14
          have h13 : (0:ℝ) < s0 - u8 := by linear_combination c0 - ey5 + ey2
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h13)).elim
  · rcases lt_or_ge y5 y1 with c1 | c1
    · rcases lt_or_ge x14 x12 with c2 | c2
      · have h12 : x17 = 1 := by linear_combination (ex17a c2) + ex16
        have h13 : y0 = 1 - s2 := by linear_combination ey0 + h12
        have h14 : y4 = 1 - s2 := by linear_combination ey4 + ey3
        have h15 : y6 = 1 := by linear_combination (ey6a c1) + ey3
        have h16 : y7 = 0 := by linear_combination (ey7b c0) + ey5
        have h17 : y8 = 1 - s2 := by linear_combination ey8 + (y6)*h14 + (1 - s2)*h15
        have h18 : y9 = 0 := by linear_combination ey9 + (s2)*h16
        have h19 : y10 = 1 - s2 := by linear_combination ey10 + h17 - h18
        have h20 : y0 = y10 := by linear_combination h13 - h19
        exact h20
      · have h8 : (0:ℝ) ≤ s0 - u7 := by linear_combination c2 - ex12 + ex14
        have h12 : (0:ℝ) < -s0 + u7 := by linear_combination c1 - ey5 + ey1
        exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h12)).elim
    · rcases lt_or_ge x14 x12 with c2 | c2
      · have h8 : (0:ℝ) < -s0 + u7 := by linear_combination c2 - ex14 + ex12
        have h11 : (0:ℝ) ≤ s0 - u7 := by linear_combination c1 - ey1 + ey5
        exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h11)).elim
      · rcases lt_or_ge x14 x13 with c3 | c3
        · have h9 : (0:ℝ) < s0 - u8 := by linear_combination c3 - ex14 + ex13
          have h12 : (0:ℝ) ≤ -s0 + u8 := by linear_combination c0 - ey2 + ey5
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h12)).elim
        · have h10 : x17 = s2 := by linear_combination (ex17b c2) + (ex15b c3)
          have h11 : y0 = 0 := by linear_combination ey0 + h10
          have h12 : y4 = 1 - s2 := by linear_combination ey4 + ey3
          have h13 : y6 = 0 := by linear_combination (ey6b c1) + ey5
          have h14 : y7 = 0 := by linear_combination (ey7b c0) + ey5
          have h15 : y8 = 0 := by linear_combination ey8 + (y6)*h12 + (1 - s2)*h13
          have h16 : y9 = 0 := by linear_combination ey9 + (s2)*h14
          have h17 : y10 = 0 := by linear_combination ey10 + h15 - h16
          have h18 : y0 = y10 := by linear_combination h11 - h17
          exact h18

/-- strict thermostat switching -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 2) - (s 2)) = ((((1:ℝ) - (s 2)) * (if (0:ℝ) < ((u 7) - (s 0)) then (1:ℝ) else (0:ℝ))) - ((s 2) * (if (0:ℝ) < ((s 0) - (u 8)) then (1:ℝ) else (0:ℝ))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 7 10 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 8 11 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 2) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 36) (g.valR s u 37) _ _ _ (1:ℝ) _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 10) - (g.valR s u 0)) then (1:ℝ) else (0:ℝ)) (if (0:ℝ) < ((g.valR s u 0) - (g.valR s u 11)) then (1:ℝ) else (0:ℝ)) _ _ _ (Graph.row wf s u 0 12 (.bin .sub 10 0) rfl rfl) (Graph.row wf s u 1 13 (.bin .sub 0 11) rfl rfl) (Graph.row wf s u 2 14 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 3 15 (.ite .gt 13 14 14 2) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 3 15 (.ite .gt 13 14 14 2) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 4 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 17 (.ite .gt 12 14 16 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 17 (.ite .gt 12 14 16 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 24 36 (.lit 0x4074000000000000 (320) 1) rfl rfl) (Graph.row wf s u 25 37 (.lit 0x4078000000000000 (384) 1) rfl rfl) (h.get 21 ⟨.le, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 37⟩ rfl) rfl rfl rfl (by norm_num) rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl

theorem core4 (s0 s2 u7 u8 x12 x13 x14 x15 x16 x17 x36 x37 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex12 : x12 = (u7 - s0))
    (ex13 : x13 = (s0 - u8))
    (ex14 : x14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15a : x14 < x13 → x15 = x14)
    (ex15b : x13 ≤ x14 → x15 = s2)
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17a : x14 < x12 → x17 = x16)
    (ex17b : x12 ≤ x14 → x17 = x15)
    (ex36 : x36 = ((320:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex37 : x37 = ((384:ℤ):ℝ)/((1:ℕ):ℝ))
    (g21 : u7 ≤ x36 + ((0:ℕ):ℝ)/2^0)
    (g22 : x37 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - x17))
    (ey2 : y2 = (x17 * y1))
    (ey3 : y3 = (u7 - s0))
    (ey4 : y4 = (s0 - u8))
    (ey5 : y5 = (y0 - s2))
    (ey6 : y6 = (s2 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey8a : y7 < y3 → y8 = y0)
    (ey8b : y3 ≤ y7 → y8 = y7)
    (ey9a : y7 < y4 → y9 = y0)
    (ey9b : y4 ≤ y7 → y9 = y7)
    (ey10 : y10 = (y0 - y8))
    (ey11 : y11 = (y0 - y9))
    (ey12 : y12 = (y10 * y11))
    (ey13 : y13 = (y6 * y12))
    : y2 = y13 := by
  rcases lt_or_ge y7 y4 with c0 | c0
  · rcases lt_or_ge y7 y3 with c1 | c1
    · have h5 : (0:ℝ) ≤ 320 - u7 := by linear_combination g21 + ex36
      have h6 : (0:ℝ) ≤ -384 + u8 := by linear_combination g22 - ex37
      have h11 : (0:ℝ) < -s0 + u7 := by linear_combination c1 - ey7 + ey3
      have h12 : (0:ℝ) < s0 - u8 := by linear_combination c0 - ey7 + ey4
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/66*h5 + 1/66*h6 + 1/66*h11 + 1/66*h12)).elim
    · rcases lt_or_ge x14 x12 with c2 | c2
      · have h5 : (0:ℝ) ≤ 320 - u7 := by linear_combination g21 + ex36
        have h6 : (0:ℝ) ≤ -384 + u8 := by linear_combination g22 - ex37
        have h8 : (0:ℝ) < -s0 + u7 := by linear_combination c2 - ex14 + ex12
        have h12 : (0:ℝ) < s0 - u8 := by linear_combination c0 - ey7 + ey4
        exact (lt_irrefl (0:ℝ) (by linear_combination 1/66*h5 + 1/66*h6 + 1/66*h8 + 1/66*h12)).elim
      · rcases lt_or_ge x14 x13 with c3 | c3
        · have h10 : x15 = 0 := by linear_combination (ex15a c3) + ex14
          have h11 : x17 = 0 := by linear_combination (ex17b c2) + h10
          have h12 : y1 = 1 := by linear_combination ey1 + ey0 - h11
          have h13 : y2 = 0 := by linear_combination ey2 + (y1)*h11 + (0)*h12
          have h14 : y5 = 1 - s2 := by linear_combination ey5 + ey0
          have h15 : y6 = s2 - s2^(2:ℕ) := by linear_combination ey6 + (s2)*h14
          have h16 : y8 = 0 := by linear_combination (ey8b c1) + ey7
          have h17 : y9 = 1 := by linear_combination (ey9a c0) + ey0
          have h18 : y10 = 1 := by linear_combination ey10 + ey0 - h16
          have h19 : y11 = 0 := by linear_combination ey11 + ey0 - h17
          have h20 : y12 = 0 := by linear_combination ey12 + (y11)*h18 + (1)*h19
          have h21 : y13 = 0 := by linear_combination ey13 + (y12)*h15 + (s2 - s2^(2:ℕ))*h20
          have h22 : y2 = y13 := by linear_combination h13 - h21
          exact h22
        · have h9 : (0:ℝ) ≤ -s0 + u8 := by linear_combination c3 - ex13 + ex14
          have h13 : (0:ℝ) < s0 - u8 := by linear_combination c0 - ey7 + ey4
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h13)).elim
  · rcases lt_or_ge y7 y3 with c1 | c1
    · rcases lt_or_ge x14 x12 with c2 | c2
      · have h12 : x17 = 1 := by linear_combination (ex17a c2) + ex16
        have h13 : y1 = 0 := by linear_combination ey1 + ey0 - h12
        have h14 : y2 = 0 := by linear_combination ey2 + (y1)*h12 + (1)*h13
        have h15 : y5 = 1 - s2 := by linear_combination ey5 + ey0
        have h16 : y6 = s2 - s2^(2:ℕ) := by linear_combination ey6 + (s2)*h15
        have h17 : y8 = 1 := by linear_combination (ey8a c1) + ey0
        have h18 : y9 = 0 := by linear_combination (ey9b c0) + ey7
        have h19 : y10 = 0 := by linear_combination ey10 + ey0 - h17
        have h20 : y11 = 1 := by linear_combination ey11 + ey0 - h18
        have h21 : y12 = 0 := by linear_combination ey12 + (y11)*h19 + (0)*h20
        have h22 : y13 = 0 := by linear_combination ey13 + (y12)*h16 + (s2 - s2^(2:ℕ))*h21
        have h23 : y2 = y13 := by linear_combination h14 - h22
        exact h23
      · have h8 : (0:ℝ) ≤ s0 - u7 := by linear_combination c2 - ex12 + ex14
        have h12 : (0:ℝ) < -s0 + u7 := by linear_combination c1 - ey7 + ey3
        exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h12)).elim
    · rcases lt_or_ge x14 x12 with c2 | c2
      · have h8 : (0:ℝ) < -s0 + u7 := by linear_combination c2 - ex14 + ex12
        have h11 : (0:ℝ) ≤ s0 - u7 := by linear_combination c1 - ey3 + ey7
        exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h11)).elim
      · rcases lt_or_ge x14 x13 with c3 | c3
        · have h9 : (0:ℝ) < s0 - u8 := by linear_combination c3 - ex14 + ex13
          have h12 : (0:ℝ) ≤ -s0 + u8 := by linear_combination c0 - ey4 + ey7
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h12)).elim
        · have h10 : x17 = s2 := by linear_combination (ex17b c2) + (ex15b c3)
          have h11 : y1 = 1 - s2 := by linear_combination ey1 + ey0 - h10
          have h12 : y2 = s2 - s2^(2:ℕ) := by linear_combination ey2 + (y1)*h10 + (s2)*h11
          have h13 : y5 = 1 - s2 := by linear_combination ey5 + ey0
          have h14 : y6 = s2 - s2^(2:ℕ) := by linear_combination ey6 + (s2)*h13
          have h15 : y8 = 0 := by linear_combination (ey8b c1) + ey7
          have h16 : y9 = 0 := by linear_combination (ey9b c0) + ey7
          have h17 : y10 = 1 := by linear_combination ey10 + ey0 - h15
          have h18 : y11 = 1 := by linear_combination ey11 + ey0 - h16
          have h19 : y12 = 1 := by linear_combination ey12 + (y11)*h17 + (1)*h18
          have h20 : y13 = s2 - s2^(2:ℕ) := by linear_combination ey13 + (y12)*h14 + (s2 - s2^(2:ℕ))*h19
          have h21 : y2 = y13 := by linear_combination h12 - h20
          exact h21

/-- sampled heater is binary -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 2) * ((1:ℝ) - (n 2))) = (((s 2) * ((1:ℝ) - (s 2))) * (((1:ℝ) - (if (0:ℝ) < ((u 7) - (s 0)) then (1:ℝ) else (0:ℝ))) * ((1:ℝ) - (if (0:ℝ) < ((s 0) - (u 8)) then (1:ℝ) else (0:ℝ)))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 7 10 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 8 11 rfl rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 2) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 36) (g.valR s u 37) (1:ℝ) _ _ _ _ _ _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 10) - (g.valR s u 0)) then (1:ℝ) else (0:ℝ)) (if (0:ℝ) < ((g.valR s u 0) - (g.valR s u 11)) then (1:ℝ) else (0:ℝ)) _ _ _ _ (Graph.row wf s u 0 12 (.bin .sub 10 0) rfl rfl) (Graph.row wf s u 1 13 (.bin .sub 0 11) rfl rfl) (Graph.row wf s u 2 14 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 3 15 (.ite .gt 13 14 14 2) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 3 15 (.ite .gt 13 14 14 2) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 4 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 17 (.ite .gt 12 14 16 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 17 (.ite .gt 12 14 16 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 24 36 (.lit 0x4074000000000000 (320) 1) rfl rfl) (Graph.row wf s u 25 37 (.lit 0x4078000000000000 (384) 1) rfl rfl) (h.get 21 ⟨.le, 10, 36⟩ rfl) (h.get 22 ⟨.ge, 11, 37⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 12 28, .test 24, .test 25])
def gStep : StepCert := ⟨640, gPlan, [(0, 802817, 57), (1, 786433, 58), (2, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 3, 639), (25, 3, 639)], [(3, 524289, 64), (5, 524289, 64)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 639), (3, 639)], [(802817, 57), (786433, 58), (0, 0)], [(3, 524289, 64), (5, 524289, 64)], 1, [(802817, 57), (786433, 58), (0, 0)], [(3, 524289, 64), (5, 524289, 64)]⟩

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
def stepSource : Source := ⟨3, 9, 0, [
    .state 0,
    .state 1,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .state 2,
    .inp 7,
    .inp 8,
    .bin .sub 10 0,
    .bin .sub 0 11,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 13 14 14 9,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 12 14 16 15,
    .bin .sub 0 1,
    .bin .mul 3 18,
    .bin .mul 2 17,
    .bin .sub 4 0,
    .bin .mul 7 21,
    .bin .add 20 22,
    .bin .sub 23 19,
    .una .rcp 6,
    .bin .mul 24 25,
    .bin .sub 4 1,
    .bin .mul 8 27,
    .bin .add 19 28,
    .bin .sub 16 9,
    .bin .mul 9 30,
    .lit 0x4070000000000000 (256) 1,
    .lit 0x4080000000000000 (512) 1,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4060000000000000 (128) 1,
    .lit 0x40b0000000000000 (4096) 1,
    .lit 0x4074000000000000 (320) 1,
    .lit 0x4078000000000000 (384) 1],
  [26, 29, 17], [⟨.ge, 0, 32⟩, ⟨.le, 0, 33⟩, ⟨.ge, 1, 32⟩, ⟨.le, 1, 33⟩, ⟨.ge, 9, 14⟩, ⟨.le, 9, 16⟩, ⟨.ge, 2, 14⟩, ⟨.le, 2, 34⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 35⟩, ⟨.ge, 4, 32⟩, ⟨.le, 4, 33⟩, ⟨.ge, 5, 16⟩, ⟨.le, 5, 36⟩, ⟨.ge, 6, 16⟩, ⟨.le, 6, 37⟩, ⟨.ge, 7, 14⟩, ⟨.le, 7, 35⟩, ⟨.ge, 8, 14⟩, ⟨.le, 8, 35⟩, ⟨.ge, 10, 32⟩, ⟨.le, 10, 38⟩, ⟨.ge, 11, 39⟩, ⟨.le, 11, 33⟩, ⟨.ge, 31, 14⟩, ⟨.le, 31, 14⟩]⟩
def stepIds : List Nat := [0, 1, 3, 4, 5, 6, 7, 8, 9, 2, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 38, 39, 30, 31, 32, 33, 34, 35, 36, 37]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
