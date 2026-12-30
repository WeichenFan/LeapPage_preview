import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨6, 9, [
    .una .rcp 9,
    .bin .mul 10 11,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 17 16,
    .bin .mul 3 18,
    .bin .mul 6 15,
    .bin .add 12 20,
    .bin .mul 10 21,
    .bin .add 19 22,
    .bin .mul 10 23,
    .bin .add 0 24,
    .bin .mul 4 18,
    .bin .mul 7 15,
    .bin .add 13 27,
    .bin .mul 10 28,
    .bin .add 26 29,
    .bin .mul 10 30,
    .bin .add 1 31,
    .bin .mul 5 18,
    .bin .mul 8 15,
    .bin .add 14 34,
    .bin .mul 10 35,
    .bin .add 33 36,
    .bin .mul 10 37,
    .bin .add 2 38,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3f60000000000000 (1) 512,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0xc030000000000000 (-16) 1],
  [25, 32, 39, 23, 30, 37], [⟨.ge, 0, 40⟩, ⟨.le, 0, 41⟩, ⟨.ge, 1, 40⟩, ⟨.le, 1, 41⟩, ⟨.ge, 2, 40⟩, ⟨.le, 2, 41⟩, ⟨.ge, 3, 42⟩, ⟨.le, 3, 43⟩, ⟨.ge, 4, 42⟩, ⟨.le, 4, 43⟩, ⟨.ge, 5, 42⟩, ⟨.le, 5, 43⟩, ⟨.ge, 6, 44⟩, ⟨.le, 6, 17⟩, ⟨.ge, 7, 44⟩, ⟨.le, 7, 17⟩, ⟨.ge, 8, 44⟩, ⟨.le, 8, 17⟩, ⟨.ge, 9, 45⟩, ⟨.le, 9, 46⟩, ⟨.ge, 10, 47⟩, ⟨.le, 10, 46⟩, ⟨.ge, 11, 48⟩, ⟨.le, 11, 49⟩, ⟨.ge, 12, 50⟩, ⟨.le, 12, 49⟩, ⟨.ge, 13, 50⟩, ⟨.le, 13, 49⟩, ⟨.ge, 14, 50⟩, ⟨.le, 14, 49⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 150, 194, 43, [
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
    .madw 7 1 48 5,
    .ldF 188 7 0,
    .ldF 189 7 8,
    .ldF 190 7 16,
    .ldF 191 7 24,
    .ldF 192 7 32,
    .ldF 193 7 40,
    .cvta 15 2,
    .madw 17 1 72 15,
    .ldF 36 17 0,
    .ldF 37 17 8,
    .ldF 38 17 16,
    .ldF 39 17 24,
    .ldF 40 17 32,
    .ldF 41 17 40,
    .ldF 42 17 48,
    .ldF 43 17 56,
    .ldF 44 17 64,
    .una .rcp 45 39,
    .bin .mul 47 40 41,
    .immF 91 4607182418800017408,
    .bin .sub 50 91 47,
    .bin .mul 53 36 45,
    .bin .add 56 42 53,
    .bin .mul 59 40 56,
    .bin .mul 62 37 45,
    .bin .add 65 43 62,
    .bin .mul 68 40 65,
    .bin .mul 71 38 45,
    .bin .add 74 44 71,
    .bin .mul 77 40 74,
    .immF 89 13830554455654793216,
    .bit .ge 15 36 89,
    .imm32 149 1,
    .and32 16 149 15,
    .bit .le 19 36 91,
    .and32 20 16 19,
    .bit .ge 23 37 89,
    .and32 24 20 23,
    .bit .le 27 37 91,
    .and32 28 24 27,
    .bit .ge 31 38 89,
    .and32 32 28 31,
    .bit .le 35 38 91,
    .and32 36 32 35,
    .immF 93 4566650022153682944,
    .bit .ge 39 39 93,
    .and32 40 36 39,
    .immF 99 4580160821035794432,
    .bit .le 43 39 99,
    .and32 44 40 43,
    .immF 97 4562146422526312448,
    .bit .ge 47 40 97,
    .and32 48 44 47,
    .bit .le 51 40 99,
    .and32 52 48 51,
    .immF 101 0,
    .bit .ge 55 41 101,
    .and32 56 52 55,
    .immF 115 4625196817309499392,
    .bit .le 59 41 115,
    .and32 60 56 59,
    .immF 113 13848568854164275200,
    .bit .ge 63 42 113,
    .and32 64 60 63,
    .bit .le 67 42 115,
    .and32 68 64 67,
    .bit .ge 71 43 113,
    .and32 72 68 71,
    .bit .le 75 43 115,
    .and32 76 72 75,
    .bit .ge 79 44 113,
    .and32 80 76 79,
    .bit .le 83 44 115,
    .and32 84 80 83,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 149 1,
    .imm32 147 0,
    .movF 182 193,
    .movF 183 192,
    .movF 184 191,
    .movF 185 190,
    .movF 186 189,
    .movF 187 188], .next⟩,
  ⟨some 3, true, [
    .and32 90 149 84,
    .bin .mul 116 184 50,
    .bin .add 191 116 59,
    .bin .mul 122 40 191,
    .bin .add 188 187 122,
    .bin .mul 128 183 50,
    .bin .add 192 128 68,
    .bin .mul 134 40 192,
    .bin .add 189 186 134,
    .bin .mul 140 182 50,
    .bin .add 193 140 77,
    .bin .mul 146 40 193,
    .bin .add 190 185 146,
    .immF 161 13839561654909534208,
    .bit .ge 93 187 161,
    .and32 94 90 93,
    .immF 163 4616189618054758400,
    .bit .le 97 187 163,
    .and32 98 94 97,
    .bit .ge 101 186 161,
    .and32 102 98 101,
    .bit .le 105 186 163,
    .and32 106 102 105,
    .bit .ge 109 185 161,
    .and32 110 106 109,
    .bit .le 113 185 163,
    .and32 114 110 113,
    .immF 173 13844065254536904704,
    .bit .ge 117 184 173,
    .and32 118 114 117,
    .immF 175 4620693217682128896,
    .bit .le 121 184 175,
    .and32 122 118 121,
    .bit .ge 125 183 173,
    .and32 126 122 125,
    .bit .le 129 183 175,
    .and32 130 126 129,
    .bit .ge 133 182 173,
    .and32 134 130 133,
    .bit .le 137 182 175,
    .and32 149 134 137,
    .add32 147 147 1,
    .setpR .lt 3 147 8,
    .movF 182 193,
    .movF 183 192,
    .movF 184 191,
    .movF 185 190,
    .movF 186 189,
    .movF 187 188], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 28 3,
    .madw 30 1 48 28,
    .cvta 32 4,
    .madw 34 1 4 32,
    .stF 30 0 188,
    .stF 30 8 189,
    .stF 30 16 190,
    .stF 30 24 191,
    .stF 30 32 192,
    .stF 30 40 193,
    .st32 34 0 149], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 27, 28, 29, 34, 35, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 0, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 18, 20, 21, 22, 27, 28, 29, 34, 35, 36, 0, 12, 0, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 0, 18, 0, 0, 19, 0, 0, 20, 0, 21, 0, 0, 22, 0, 0, 23, 0, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 19, 23, 24, 25, 26, 30, 31, 32, 33, 37, 38, 39, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 6, 0, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(184, (.val 3)), (50, (.val 18)), (59, (.val 22)), (40, (.val 10)), (187, (.val 0)), (183, (.val 4)), (68, (.val 29)), (186, (.val 1)), (182, (.val 5)), (77, (.val 36)), (185, (.val 2))], [(149, (.flg true 0)), (84, (.flg false 1073737728)), (147, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(188, (.val 0)), (189, (.val 1)), (190, (.val 2)), (191, (.val 3)), (192, (.val 4)), (193, (.val 5))], [(1, .env), (149, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s3 u0 u3 u4 u5 u6 x15 x16 x17 x18 x19 x20 x21 x22 x23 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (u4 * u5))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x17 - x16))
    (ex19 : x19 = (s3 * x18))
    (ex20 : x20 = (u0 * x15))
    (ex21 : x21 = (u6 + x20))
    (ex22 : x22 = (u4 * x21))
    (ex23 : x23 = (x19 + x22))
    (ey0 : y0 = u3⁻¹)
    (ey1 : y1 = (u0 * y0))
    (ey2 : y2 = (u6 + y1))
    (ey3 : y3 = (x23 - s3))
    (ey4 : y4 = (s3 * u5))
    (ey5 : y5 = (y2 - y4))
    (ey6 : y6 = (u4 * y5))
    (ey7 : y7 = (y3 - y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y7 = y8 := by
  have h12 : x18 = 1 - u4*u5 := by linear_combination ex18 + ex17 - ex16
  have h13 : x19 = s3 - s3*u4*u5 := by linear_combination ex19 + (s3)*h12
  have h14 : x21 = u0*x15 + u6 := by linear_combination ex21 + ex20
  have h15 : x22 = u0*u4*x15 + u4*u6 := by linear_combination ex22 + (u4)*h14
  have h16 : x23 = s3 - s3*u4*u5 + u0*u4*x15 + u4*u6 := by linear_combination ex23 + h13 + h15
  have h17 : y0 = x15 := ey0.trans ((congrArg Inv.inv (rfl : u3 = u3)).trans ex15.symm)
  have h18 : y1 = u0*x15 := by linear_combination ey1 + (u0)*h17
  have h19 : y2 = u0*x15 + u6 := by linear_combination ey2 + h18
  have h20 : y3 = -s3*u4*u5 + u0*u4*x15 + u4*u6 := by linear_combination ey3 + h16
  have h21 : y5 = -s3*u5 + u0*x15 + u6 := by linear_combination ey5 + h19 - ey4
  have h22 : y6 = -s3*u4*u5 + u0*u4*x15 + u4*u6 := by linear_combination ey6 + (u4)*h21
  have h23 : y7 = 0 := by linear_combination ey7 + h20 - h22
  have h24 : y7 = y8 := by linear_combination h23 - ey8
  exact h24

/-- velocity residual x -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 3) - (s 3)) - ((u 4) * (((u 6) + ((u 0) * (u 3)⁻¹)) - ((s 3) * (u 5))))) = (0:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.input wf s u 6 12 rfl rfl), ← (Graph.input wf s u 0 6 rfl rfl), ← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.input wf s u 5 11 rfl rfl)]
  exact core0 (g.valR s u 3) (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 15 (.una .rcp 9) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 2 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 18 (.bin .sub 17 16) rfl rfl) (Graph.row wf s u 4 19 (.bin .mul 3 18) rfl rfl) (Graph.row wf s u 5 20 (.bin .mul 6 15) rfl rfl) (Graph.row wf s u 6 21 (.bin .add 12 20) rfl rfl) (Graph.row wf s u 7 22 (.bin .mul 10 21) rfl rfl) (Graph.row wf s u 8 23 (.bin .add 19 22) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core1 (s0 u4 x23 x24 x25 y0 y1 : ℝ)
    (ex24 : x24 = (u4 * x23))
    (ex25 : x25 = (s0 + x24))
    (ey0 : y0 = (x25 - s0))
    (ey1 : y1 = (x23 * u4))
    : y0 = y1 := by
  linear_combination (-1) * ey1 + ey0 + ex25 + ex24

/-- position displacement x -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) = ((n 3) * (u 4))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 4 10 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 10) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) _ _ (Graph.row wf s u 9 24 (.bin .mul 10 23) rfl rfl) (Graph.row wf s u 10 25 (.bin .add 0 24) rfl rfl) rfl rfl

theorem core2 (s3 u0 u3 u4 u5 u6 x15 x16 x17 x18 x19 x20 x21 x22 x23 x45 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (u4 * u5))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x17 - x16))
    (ex19 : x19 = (s3 * x18))
    (ex20 : x20 = (u0 * x15))
    (ex21 : x21 = (u6 + x20))
    (ex22 : x22 = (u4 * x21))
    (ex23 : x23 = (x19 + x22))
    (ex45 : x45 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (g18 : x45 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x23 - s3))
    (ey1 : y1 = (u3 * y0))
    (ey2 : y2 = (s3 * u5))
    (ey3 : y3 = (u6 - y2))
    (ey4 : y4 = (u3 * y3))
    (ey5 : y5 = (u0 + y4))
    (ey6 : y6 = (u4 * y5))
    : y1 = y6 := by
  have bd0 : (1/512:ℝ) ≤ u3 := by linear_combination g18 - ex45
  have bd1 : 0 < (1/512:ℝ) := by norm_num
  have bd2 : 0 < u3 := lt_of_lt_of_le bd1 bd0
  have bd3 : u3 * x15 = 1 := by rw [ex15]; exact mul_inv_cancel₀ bd2.ne'
  norm_num at ex17
  linear_combination (-1) * ey6 + (-u4) * ey5 + (-u4) * ey4 + (-u3*u4) * ey3 + (u3*u4) * ey2 + ey1 + (u3) * ey0 + (u3) * ex23 + (u3) * ex22 + (u3*u4) * ex21 + (u3*u4) * ex20 + (u0*u4) * bd3 + (u3) * ex19 + (s3*u3) * ex18 + (s3*u3) * ex17 + (-s3*u3) * ex16

/-- momentum balance x -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((u 3) * ((n 3) - (s 3))) = ((u 4) * ((u 0) + ((u 3) * ((u 6) - ((s 3) * (u 5))))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.input wf s u 0 6 rfl rfl), ← (Graph.input wf s u 6 12 rfl rfl), ← (Graph.input wf s u 5 11 rfl rfl)]
  exact core2 (g.valR s u 3) (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 45) _ _ _ _ _ _ _ (Graph.row wf s u 0 15 (.una .rcp 9) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 2 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 18 (.bin .sub 17 16) rfl rfl) (Graph.row wf s u 4 19 (.bin .mul 3 18) rfl rfl) (Graph.row wf s u 5 20 (.bin .mul 6 15) rfl rfl) (Graph.row wf s u 6 21 (.bin .add 12 20) rfl rfl) (Graph.row wf s u 7 22 (.bin .mul 10 21) rfl rfl) (Graph.row wf s u 8 23 (.bin .add 19 22) rfl rfl) (Graph.row wf s u 30 45 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (h.get 18 ⟨.ge, 9, 45⟩ rfl) rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s4 u1 u3 u4 u5 u7 x15 x16 x17 x18 x26 x27 x28 x29 x30 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (u4 * u5))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x17 - x16))
    (ex26 : x26 = (s4 * x18))
    (ex27 : x27 = (u1 * x15))
    (ex28 : x28 = (u7 + x27))
    (ex29 : x29 = (u4 * x28))
    (ex30 : x30 = (x26 + x29))
    (ey0 : y0 = u3⁻¹)
    (ey1 : y1 = (u1 * y0))
    (ey2 : y2 = (u7 + y1))
    (ey3 : y3 = (x30 - s4))
    (ey4 : y4 = (s4 * u5))
    (ey5 : y5 = (y2 - y4))
    (ey6 : y6 = (u4 * y5))
    (ey7 : y7 = (y3 - y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y7 = y8 := by
  have h12 : x18 = 1 - u4*u5 := by linear_combination ex18 + ex17 - ex16
  have h13 : x26 = s4 - s4*u4*u5 := by linear_combination ex26 + (s4)*h12
  have h14 : x28 = u1*x15 + u7 := by linear_combination ex28 + ex27
  have h15 : x29 = u1*u4*x15 + u4*u7 := by linear_combination ex29 + (u4)*h14
  have h16 : x30 = s4 - s4*u4*u5 + u1*u4*x15 + u4*u7 := by linear_combination ex30 + h13 + h15
  have h17 : y0 = x15 := ey0.trans ((congrArg Inv.inv (rfl : u3 = u3)).trans ex15.symm)
  have h18 : y1 = u1*x15 := by linear_combination ey1 + (u1)*h17
  have h19 : y2 = u1*x15 + u7 := by linear_combination ey2 + h18
  have h20 : y3 = -s4*u4*u5 + u1*u4*x15 + u4*u7 := by linear_combination ey3 + h16
  have h21 : y5 = -s4*u5 + u1*x15 + u7 := by linear_combination ey5 + h19 - ey4
  have h22 : y6 = -s4*u4*u5 + u1*u4*x15 + u4*u7 := by linear_combination ey6 + (u4)*h21
  have h23 : y7 = 0 := by linear_combination ey7 + h20 - h22
  have h24 : y7 = y8 := by linear_combination h23 - ey8
  exact h24

/-- velocity residual y -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 4) - (s 4)) - ((u 4) * (((u 7) + ((u 1) * (u 3)⁻¹)) - ((s 4) * (u 5))))) = (0:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.input wf s u 7 13 rfl rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.input wf s u 5 11 rfl rfl)]
  exact core3 (g.valR s u 4) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 15 (.una .rcp 9) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 2 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 18 (.bin .sub 17 16) rfl rfl) (Graph.row wf s u 11 26 (.bin .mul 4 18) rfl rfl) (Graph.row wf s u 12 27 (.bin .mul 7 15) rfl rfl) (Graph.row wf s u 13 28 (.bin .add 13 27) rfl rfl) (Graph.row wf s u 14 29 (.bin .mul 10 28) rfl rfl) (Graph.row wf s u 15 30 (.bin .add 26 29) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core4 (s1 u4 x30 x31 x32 y0 y1 : ℝ)
    (ex31 : x31 = (u4 * x30))
    (ex32 : x32 = (s1 + x31))
    (ey0 : y0 = (x32 - s1))
    (ey1 : y1 = (x30 * u4))
    : y0 = y1 := by
  linear_combination (-1) * ey1 + ey0 + ex32 + ex31

/-- position displacement y -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 1) - (s 1)) = ((n 4) * (u 4))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 4 10 rfl rfl)]
  exact core4 (g.valR s u 1) (g.valR s u 10) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) _ _ (Graph.row wf s u 16 31 (.bin .mul 10 30) rfl rfl) (Graph.row wf s u 17 32 (.bin .add 1 31) rfl rfl) rfl rfl

theorem core5 (s4 u1 u3 u4 u5 u7 x15 x16 x17 x18 x26 x27 x28 x29 x30 x45 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (u4 * u5))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x17 - x16))
    (ex26 : x26 = (s4 * x18))
    (ex27 : x27 = (u1 * x15))
    (ex28 : x28 = (u7 + x27))
    (ex29 : x29 = (u4 * x28))
    (ex30 : x30 = (x26 + x29))
    (ex45 : x45 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (g18 : x45 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x30 - s4))
    (ey1 : y1 = (u3 * y0))
    (ey2 : y2 = (s4 * u5))
    (ey3 : y3 = (u7 - y2))
    (ey4 : y4 = (u3 * y3))
    (ey5 : y5 = (u1 + y4))
    (ey6 : y6 = (u4 * y5))
    : y1 = y6 := by
  have bd0 : (1/512:ℝ) ≤ u3 := by linear_combination g18 - ex45
  have bd1 : 0 < (1/512:ℝ) := by norm_num
  have bd2 : 0 < u3 := lt_of_lt_of_le bd1 bd0
  have bd3 : u3 * x15 = 1 := by rw [ex15]; exact mul_inv_cancel₀ bd2.ne'
  norm_num at ex17
  linear_combination (-1) * ey6 + (-u4) * ey5 + (-u4) * ey4 + (-u3*u4) * ey3 + (u3*u4) * ey2 + ey1 + (u3) * ey0 + (u3) * ex30 + (u3) * ex29 + (u3*u4) * ex28 + (u3*u4) * ex27 + (u1*u4) * bd3 + (u3) * ex26 + (s4*u3) * ex18 + (s4*u3) * ex17 + (-s4*u3) * ex16

/-- momentum balance y -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((u 3) * ((n 4) - (s 4))) = ((u 4) * ((u 1) + ((u 3) * ((u 7) - ((s 4) * (u 5))))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.input wf s u 7 13 rfl rfl), ← (Graph.input wf s u 5 11 rfl rfl)]
  exact core5 (g.valR s u 4) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 45) _ _ _ _ _ _ _ (Graph.row wf s u 0 15 (.una .rcp 9) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 2 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 18 (.bin .sub 17 16) rfl rfl) (Graph.row wf s u 11 26 (.bin .mul 4 18) rfl rfl) (Graph.row wf s u 12 27 (.bin .mul 7 15) rfl rfl) (Graph.row wf s u 13 28 (.bin .add 13 27) rfl rfl) (Graph.row wf s u 14 29 (.bin .mul 10 28) rfl rfl) (Graph.row wf s u 15 30 (.bin .add 26 29) rfl rfl) (Graph.row wf s u 30 45 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (h.get 18 ⟨.ge, 9, 45⟩ rfl) rfl rfl rfl rfl rfl rfl rfl

theorem core6 (s5 u2 u3 u4 u5 u8 x15 x16 x17 x18 x33 x34 x35 x36 x37 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (u4 * u5))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x17 - x16))
    (ex33 : x33 = (s5 * x18))
    (ex34 : x34 = (u2 * x15))
    (ex35 : x35 = (u8 + x34))
    (ex36 : x36 = (u4 * x35))
    (ex37 : x37 = (x33 + x36))
    (ey0 : y0 = u3⁻¹)
    (ey1 : y1 = (u2 * y0))
    (ey2 : y2 = (u8 + y1))
    (ey3 : y3 = (x37 - s5))
    (ey4 : y4 = (s5 * u5))
    (ey5 : y5 = (y2 - y4))
    (ey6 : y6 = (u4 * y5))
    (ey7 : y7 = (y3 - y6))
    (ey8 : y8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y7 = y8 := by
  have h12 : x18 = 1 - u4*u5 := by linear_combination ex18 + ex17 - ex16
  have h13 : x33 = s5 - s5*u4*u5 := by linear_combination ex33 + (s5)*h12
  have h14 : x35 = u2*x15 + u8 := by linear_combination ex35 + ex34
  have h15 : x36 = u2*u4*x15 + u4*u8 := by linear_combination ex36 + (u4)*h14
  have h16 : x37 = s5 - s5*u4*u5 + u2*u4*x15 + u4*u8 := by linear_combination ex37 + h13 + h15
  have h17 : y0 = x15 := ey0.trans ((congrArg Inv.inv (rfl : u3 = u3)).trans ex15.symm)
  have h18 : y1 = u2*x15 := by linear_combination ey1 + (u2)*h17
  have h19 : y2 = u2*x15 + u8 := by linear_combination ey2 + h18
  have h20 : y3 = -s5*u4*u5 + u2*u4*x15 + u4*u8 := by linear_combination ey3 + h16
  have h21 : y5 = -s5*u5 + u2*x15 + u8 := by linear_combination ey5 + h19 - ey4
  have h22 : y6 = -s5*u4*u5 + u2*u4*x15 + u4*u8 := by linear_combination ey6 + (u4)*h21
  have h23 : y7 = 0 := by linear_combination ey7 + h20 - h22
  have h24 : y7 = y8 := by linear_combination h23 - ey8
  exact h24

/-- velocity residual z -/
def Fact6 (s u n : Nat → ℝ) : Prop := (((n 5) - (s 5)) - ((u 4) * (((u 8) + ((u 2) * (u 3)⁻¹)) - ((s 5) * (u 5))))) = (0:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.input wf s u 8 14 rfl rfl), ← (Graph.input wf s u 2 8 rfl rfl), ← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.input wf s u 5 11 rfl rfl)]
  exact core6 (g.valR s u 5) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 15 (.una .rcp 9) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 2 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 18 (.bin .sub 17 16) rfl rfl) (Graph.row wf s u 18 33 (.bin .mul 5 18) rfl rfl) (Graph.row wf s u 19 34 (.bin .mul 8 15) rfl rfl) (Graph.row wf s u 20 35 (.bin .add 14 34) rfl rfl) (Graph.row wf s u 21 36 (.bin .mul 10 35) rfl rfl) (Graph.row wf s u 22 37 (.bin .add 33 36) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core7 (s2 u4 x37 x38 x39 y0 y1 : ℝ)
    (ex38 : x38 = (u4 * x37))
    (ex39 : x39 = (s2 + x38))
    (ey0 : y0 = (x39 - s2))
    (ey1 : y1 = (x37 * u4))
    : y0 = y1 := by
  linear_combination (-1) * ey1 + ey0 + ex39 + ex38

/-- position displacement z -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((n 2) - (s 2)) = ((n 5) * (u 4))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 4 10 rfl rfl)]
  exact core7 (g.valR s u 2) (g.valR s u 10) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) _ _ (Graph.row wf s u 23 38 (.bin .mul 10 37) rfl rfl) (Graph.row wf s u 24 39 (.bin .add 2 38) rfl rfl) rfl rfl

theorem core8 (s5 u2 u3 u4 u5 u8 x15 x16 x17 x18 x33 x34 x35 x36 x37 x45 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (u4 * u5))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x17 - x16))
    (ex33 : x33 = (s5 * x18))
    (ex34 : x34 = (u2 * x15))
    (ex35 : x35 = (u8 + x34))
    (ex36 : x36 = (u4 * x35))
    (ex37 : x37 = (x33 + x36))
    (ex45 : x45 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (g18 : x45 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x37 - s5))
    (ey1 : y1 = (u3 * y0))
    (ey2 : y2 = (s5 * u5))
    (ey3 : y3 = (u8 - y2))
    (ey4 : y4 = (u3 * y3))
    (ey5 : y5 = (u2 + y4))
    (ey6 : y6 = (u4 * y5))
    : y1 = y6 := by
  have bd0 : (1/512:ℝ) ≤ u3 := by linear_combination g18 - ex45
  have bd1 : 0 < (1/512:ℝ) := by norm_num
  have bd2 : 0 < u3 := lt_of_lt_of_le bd1 bd0
  have bd3 : u3 * x15 = 1 := by rw [ex15]; exact mul_inv_cancel₀ bd2.ne'
  norm_num at ex17
  linear_combination (-1) * ey6 + (-u4) * ey5 + (-u4) * ey4 + (-u3*u4) * ey3 + (u3*u4) * ey2 + ey1 + (u3) * ey0 + (u3) * ex37 + (u3) * ex36 + (u3*u4) * ex35 + (u3*u4) * ex34 + (u2*u4) * bd3 + (u3) * ex33 + (s5*u3) * ex18 + (s5*u3) * ex17 + (-s5*u3) * ex16

/-- momentum balance z -/
def Fact8 (s u n : Nat → ℝ) : Prop := ((u 3) * ((n 5) - (s 5))) = ((u 4) * ((u 2) + ((u 3) * ((u 8) - ((s 5) * (u 5))))))

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.input wf s u 2 8 rfl rfl), ← (Graph.input wf s u 8 14 rfl rfl), ← (Graph.input wf s u 5 11 rfl rfl)]
  exact core8 (g.valR s u 5) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 45) _ _ _ _ _ _ _ (Graph.row wf s u 0 15 (.una .rcp 9) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 2 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 18 (.bin .sub 17 16) rfl rfl) (Graph.row wf s u 18 33 (.bin .mul 5 18) rfl rfl) (Graph.row wf s u 19 34 (.bin .mul 8 15) rfl rfl) (Graph.row wf s u 20 35 (.bin .add 14 34) rfl rfl) (Graph.row wf s u 21 36 (.bin .mul 10 35) rfl rfl) (Graph.row wf s u 22 37 (.bin .add 33 36) rfl rfl) (Graph.row wf s u 30 45 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (h.get 18 ⟨.ge, 9, 45⟩ rfl) rfl rfl rfl rfl rfl rfl rfl

theorem core9 (s0 s1 s2 s3 s4 s5 u0 u1 u2 u3 u4 u5 u6 u7 u8 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x45 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 : ℝ)
    (ex15 : x15 = u3⁻¹)
    (ex16 : x16 = (u4 * u5))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x17 - x16))
    (ex19 : x19 = (s3 * x18))
    (ex20 : x20 = (u0 * x15))
    (ex21 : x21 = (u6 + x20))
    (ex22 : x22 = (u4 * x21))
    (ex23 : x23 = (x19 + x22))
    (ex24 : x24 = (u4 * x23))
    (ex25 : x25 = (s0 + x24))
    (ex26 : x26 = (s4 * x18))
    (ex27 : x27 = (u1 * x15))
    (ex28 : x28 = (u7 + x27))
    (ex29 : x29 = (u4 * x28))
    (ex30 : x30 = (x26 + x29))
    (ex31 : x31 = (u4 * x30))
    (ex32 : x32 = (s1 + x31))
    (ex33 : x33 = (s5 * x18))
    (ex34 : x34 = (u2 * x15))
    (ex35 : x35 = (u8 + x34))
    (ex36 : x36 = (u4 * x35))
    (ex37 : x37 = (x33 + x36))
    (ex38 : x38 = (u4 * x37))
    (ex39 : x39 = (s2 + x38))
    (ex45 : x45 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (g18 : x45 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = (u3 * y0))
    (ey2 : y2 = (x23 * x23))
    (ey3 : y3 = (x30 * x30))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (x37 * x37))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (s3 * s3))
    (ey8 : y8 = (s4 * s4))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (s5 * s5))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (y6 - y11))
    (ey13 : y13 = (y1 * y12))
    (ey14 : y14 = (x25 - s0))
    (ey15 : y15 = (x32 - s1))
    (ey16 : y16 = (x39 - s2))
    (ey17 : y17 = (x23 - s3))
    (ey18 : y18 = (x30 - s4))
    (ey19 : y19 = (x37 - s5))
    (ey20 : y20 = (s3 * u5))
    (ey21 : y21 = (u6 - y20))
    (ey22 : y22 = (u3 * y21))
    (ey23 : y23 = (u0 + y22))
    (ey24 : y24 = (s4 * u5))
    (ey25 : y25 = (u7 - y24))
    (ey26 : y26 = (u3 * y25))
    (ey27 : y27 = (u1 + y26))
    (ey28 : y28 = (s5 * u5))
    (ey29 : y29 = (u8 - y28))
    (ey30 : y30 = (u3 * y29))
    (ey31 : y31 = (u2 + y30))
    (ey32 : y32 = (y14 * y23))
    (ey33 : y33 = (y15 * y27))
    (ey34 : y34 = (y32 + y33))
    (ey35 : y35 = (y16 * y31))
    (ey36 : y36 = (y34 + y35))
    (ey37 : y37 = (y17 * y17))
    (ey38 : y38 = (y18 * y18))
    (ey39 : y39 = (y37 + y38))
    (ey40 : y40 = (y19 * y19))
    (ey41 : y41 = (y39 + y40))
    (ey42 : y42 = (y1 * y41))
    (ey43 : y43 = (y36 - y42))
    : y13 = y43 := by
  have bd0 : (1/512:ℝ) ≤ u3 := by linear_combination g18 - ex45
  have bd1 : 0 < (1/512:ℝ) := by norm_num
  have bd2 : 0 < u3 := lt_of_lt_of_le bd1 bd0
  have bd3 : u3 * x15 = 1 := by rw [ex15]; exact mul_inv_cancel₀ bd2.ne'
  norm_num at ex17 ey0
  linear_combination (-1) * ey43 + ey42 + (y1) * ey41 + (y1) * ey40 + (y1) * ey39 + (y1) * ey38 + (y1) * ey37 + (-1) * ey36 + (-1) * ey35 + (-1) * ey34 + (-1) * ey33 + (-1) * ey32 + (-y16) * ey31 + (-y16) * ey30 + (-u3*y16) * ey29 + (u3*y16) * ey28 + (-y15) * ey27 + (-y15) * ey26 + (-u3*y15) * ey25 + (u3*y15) * ey24 + (-y14) * ey23 + (-y14) * ey22 + (-u3*y14) * ey21 + (u3*y14) * ey20 + (-s5*y1 + x37*y1 + y1*y19) * ey19 + (-s4*y1 + x30*y1 + y1*y18) * ey18 + (-s3*y1 + x23*y1 + y1*y17) * ey17 + (s5*u3*u5 - u2 - u3*u8) * ey16 + (s4*u3*u5 - u1 - u3*u7) * ey15 + (s3*u3*u5 - u0 - u3*u6) * ey14 + ey13 + (y1) * ey12 + (-y1) * ey11 + (-y1) * ey10 + (-y1) * ey9 + (-y1) * ey8 + (-y1) * ey7 + (y1) * ey6 + (y1) * ey5 + (y1) * ey4 + (y1) * ey3 + (y1) * ey2 + (-2*s3*x23 - 2*s4*x30 - 2*s5*x37 + 2*x23^(2:ℕ) + 2*x30^(2:ℕ) + 2*x37^(2:ℕ)) * ey1 + (-2*s3*u3*x23 - 2*s4*u3*x30 - 2*s5*u3*x37 + 2*u3*x23^(2:ℕ) + 2*u3*x30^(2:ℕ) + 2*u3*x37^(2:ℕ)) * ey0 + (s5*u3*u5 - u2 - u3*u8) * ex39 + (s5*u3*u5 - u2 - u3*u8) * ex38 + (-s5*u3 + s5*u3*u4*u5 - u2*u4 - u3*u4*u8 + u3*x33 + u3*x36 + u3*x37) * ex37 + (-s5*u3 + s5*u3*u4*u5 - u2*u4 - u3*u4*u8 + u3*u4*x35 + 2*u3*x33 + u3*x36) * ex36 + (-s5*u3*u4 + s5*u3*u4^(2:ℕ)*u5 - u2*u4^(2:ℕ) + 2*u3*u4*x33 + u3*u4^(2:ℕ)*x34 + u3*u4^(2:ℕ)*x35) * ex35 + (-s5*u3*u4 + s5*u3*u4^(2:ℕ)*u5 + u2*u3*u4^(2:ℕ)*x15 - u2*u4^(2:ℕ) + 2*u3*u4*x33 + u3*u4^(2:ℕ)*u8 + u3*u4^(2:ℕ)*x34) * ex34 + (-s3*u0*u4 + s3*u0*u4^(2:ℕ)*u5 - s4*u1*u4 + s4*u1*u4^(2:ℕ)*u5 - s5*u2*u4 + s5*u2*u4^(2:ℕ)*u5 + 2*u0*u4*x19 + u0*u4^(2:ℕ)*u6 + u0^(2:ℕ)*u4^(2:ℕ)*x15 + 2*u1*u4*x26 + u1*u4^(2:ℕ)*u7 + u1^(2:ℕ)*u4^(2:ℕ)*x15 + 2*u2*u4*x33 + u2*u4^(2:ℕ)*u8 + u2^(2:ℕ)*u4^(2:ℕ)*x15) * bd3 + (-s5*u3 + s5*u3*u4*u5 + s5*u3*x18 + u2*u4 + u3*u4*u8 + u3*x33) * ex33 + (s4*u3*u5 - u1 - u3*u7) * ex32 + (s4*u3*u5 - u1 - u3*u7) * ex31 + (-s4*u3 + s4*u3*u4*u5 - u1*u4 - u3*u4*u7 + u3*x26 + u3*x29 + u3*x30) * ex30 + (-s4*u3 + s4*u3*u4*u5 - u1*u4 - u3*u4*u7 + u3*u4*x28 + 2*u3*x26 + u3*x29) * ex29 + (-s4*u3*u4 + s4*u3*u4^(2:ℕ)*u5 - u1*u4^(2:ℕ) + 2*u3*u4*x26 + u3*u4^(2:ℕ)*x27 + u3*u4^(2:ℕ)*x28) * ex28 + (-s4*u3*u4 + s4*u3*u4^(2:ℕ)*u5 + u1*u3*u4^(2:ℕ)*x15 - u1*u4^(2:ℕ) + 2*u3*u4*x26 + u3*u4^(2:ℕ)*u7 + u3*u4^(2:ℕ)*x27) * ex27 + (-s4*u3 + s4*u3*u4*u5 + s4*u3*x18 + u1*u4 + u3*u4*u7 + u3*x26) * ex26 + (s3*u3*u5 - u0 - u3*u6) * ex25 + (s3*u3*u5 - u0 - u3*u6) * ex24 + (-s3*u3 + s3*u3*u4*u5 - u0*u4 - u3*u4*u6 + u3*x19 + u3*x22 + u3*x23) * ex23 + (-s3*u3 + s3*u3*u4*u5 - u0*u4 - u3*u4*u6 + u3*u4*x21 + 2*u3*x19 + u3*x22) * ex22 + (-s3*u3*u4 + s3*u3*u4^(2:ℕ)*u5 - u0*u4^(2:ℕ) + 2*u3*u4*x19 + u3*u4^(2:ℕ)*x20 + u3*u4^(2:ℕ)*x21) * ex21 + (-s3*u3*u4 + s3*u3*u4^(2:ℕ)*u5 + u0*u3*u4^(2:ℕ)*x15 - u0*u4^(2:ℕ) + 2*u3*u4*x19 + u3*u4^(2:ℕ)*u6 + u3*u4^(2:ℕ)*x20) * ex20 + (-s3*u3 + s3*u3*u4*u5 + s3*u3*x18 + u0*u4 + u3*u4*u6 + u3*x19) * ex19 + (s3*u0*u4 + s3*u3*u4*u6 - s3^(2:ℕ)*u3 + s3^(2:ℕ)*u3*u4*u5 - s3^(2:ℕ)*u3*x16 + s3^(2:ℕ)*u3*x17 + s3^(2:ℕ)*u3*x18 + s4*u1*u4 + s4*u3*u4*u7 - s4^(2:ℕ)*u3 + s4^(2:ℕ)*u3*u4*u5 - s4^(2:ℕ)*u3*x16 + s4^(2:ℕ)*u3*x17 + s4^(2:ℕ)*u3*x18 + s5*u2*u4 + s5*u3*u4*u8 - s5^(2:ℕ)*u3 + s5^(2:ℕ)*u3*u4*u5 - s5^(2:ℕ)*u3*x16 + s5^(2:ℕ)*u3*x17 + s5^(2:ℕ)*u3*x18) * ex18 + (s3*u0*u4 + s3*u3*u4*u6 + s3^(2:ℕ)*u3*u4*u5 - 2*s3^(2:ℕ)*u3*x16 + s3^(2:ℕ)*u3*x17 + s4*u1*u4 + s4*u3*u4*u7 + s4^(2:ℕ)*u3*u4*u5 - 2*s4^(2:ℕ)*u3*x16 + s4^(2:ℕ)*u3*x17 + s5*u2*u4 + s5*u3*u4*u8 + s5^(2:ℕ)*u3*u4*u5 - 2*s5^(2:ℕ)*u3*x16 + s5^(2:ℕ)*u3*x17) * ex17 + (-s3*u0*u4 - s3*u3*u4*u6 - s3^(2:ℕ)*u3 + s3^(2:ℕ)*u3*x16 - s4*u1*u4 - s4*u3*u4*u7 - s4^(2:ℕ)*u3 + s4^(2:ℕ)*u3*x16 - s5*u2*u4 - s5*u3*u4*u8 - s5^(2:ℕ)*u3 + s5^(2:ℕ)*u3*x16) * ex16

/-- kinetic work balance -/
def Fact9 (s u n : Nat → ℝ) : Prop := (((u 3) * (1/2:ℝ)) * (((((n 3) * (n 3)) + ((n 4) * (n 4))) + ((n 5) * (n 5))) - ((((s 3) * (s 3)) + ((s 4) * (s 4))) + ((s 5) * (s 5))))) = ((((((n 0) - (s 0)) * ((u 0) + ((u 3) * ((u 6) - ((s 3) * (u 5)))))) + (((n 1) - (s 1)) * ((u 1) + ((u 3) * ((u 7) - ((s 4) * (u 5))))))) + (((n 2) - (s 2)) * ((u 2) + ((u 3) * ((u 8) - ((s 5) * (u 5))))))) - (((u 3) * (1/2:ℝ)) * (((((n 3) - (s 3)) * ((n 3) - (s 3))) + (((n 4) - (s 4)) * ((n 4) - (s 4)))) + (((n 5) - (s 5)) * ((n 5) - (s 5))))))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 6 rfl rfl), ← (Graph.input wf s u 6 12 rfl rfl), ← (Graph.input wf s u 5 11 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.input wf s u 7 13 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 2 8 rfl rfl), ← (Graph.input wf s u 8 14 rfl rfl)]
  exact core9 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 45) (1/2:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 15 (.una .rcp 9) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 2 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 18 (.bin .sub 17 16) rfl rfl) (Graph.row wf s u 4 19 (.bin .mul 3 18) rfl rfl) (Graph.row wf s u 5 20 (.bin .mul 6 15) rfl rfl) (Graph.row wf s u 6 21 (.bin .add 12 20) rfl rfl) (Graph.row wf s u 7 22 (.bin .mul 10 21) rfl rfl) (Graph.row wf s u 8 23 (.bin .add 19 22) rfl rfl) (Graph.row wf s u 9 24 (.bin .mul 10 23) rfl rfl) (Graph.row wf s u 10 25 (.bin .add 0 24) rfl rfl) (Graph.row wf s u 11 26 (.bin .mul 4 18) rfl rfl) (Graph.row wf s u 12 27 (.bin .mul 7 15) rfl rfl) (Graph.row wf s u 13 28 (.bin .add 13 27) rfl rfl) (Graph.row wf s u 14 29 (.bin .mul 10 28) rfl rfl) (Graph.row wf s u 15 30 (.bin .add 26 29) rfl rfl) (Graph.row wf s u 16 31 (.bin .mul 10 30) rfl rfl) (Graph.row wf s u 17 32 (.bin .add 1 31) rfl rfl) (Graph.row wf s u 18 33 (.bin .mul 5 18) rfl rfl) (Graph.row wf s u 19 34 (.bin .mul 8 15) rfl rfl) (Graph.row wf s u 20 35 (.bin .add 14 34) rfl rfl) (Graph.row wf s u 21 36 (.bin .mul 10 35) rfl rfl) (Graph.row wf s u 22 37 (.bin .add 33 36) rfl rfl) (Graph.row wf s u 23 38 (.bin .mul 10 37) rfl rfl) (Graph.row wf s u 24 39 (.bin .add 2 38) rfl rfl) (Graph.row wf s u 30 45 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (h.get 18 ⟨.ge, 9, 45⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core10 (u4 u5 x46 x48 x49 y0 y1 y2 y3 : ℝ)
    (ex46 : x46 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    (ex48 : x48 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (g21 : u4 ≤ x46 + ((0:ℕ):ℝ)/2^0)
    (g22 : x48 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g23 : u5 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ey1 : y1 = (u4 * u5))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y2 - y1))
    : y0 ≤ y3 := by
  have h1 : (0:ℝ) ≤ 1/64 - u4 := by linear_combination g21 + ex46
  have h2 : (0:ℝ) ≤ u5 := by linear_combination g22 - ex48
  have h3 : (0:ℝ) ≤ 16 - u5 := by linear_combination g23 + ex49
  have h4 : y3 = 1 - u4*u5 := by linear_combination ey3 + ey2 - ey1
  have h6 : (0:ℝ) ≤ 1/4 - u4*u5 := by linear_combination 1/64*h3 + (mul_nonneg h2 h1)
  have h7 : y0 ≤ y3 := by linear_combination h6 + ey0 - h4
  exact h7

/-- damping factor lower bound -/
def Fact10 (s u n : Nat → ℝ) : Prop := (3/4:ℝ) ≤ ((1:ℝ) - ((u 4) * (u 5)))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.input wf s u 5 11 rfl rfl)]
  exact core10 (g.valR s u 10) (g.valR s u 11) (g.valR s u 46) (g.valR s u 48) (g.valR s u 49) (3/4:ℝ) _ (1:ℝ) _ (Graph.row wf s u 31 46 (.lit 0x3f90000000000000 (1) 64) rfl rfl) (Graph.row wf s u 33 48 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 34 49 (.lit 0x4030000000000000 (16) 1) rfl rfl) (h.get 21 ⟨.le, 10, 46⟩ rfl) (h.get 22 ⟨.ge, 11, 48⟩ rfl) (h.get 23 ⟨.le, 11, 49⟩ rfl) (by norm_num) rfl (by norm_num) rfl

theorem core11 (u4 u5 x47 x48 y0 y1 y2 : ℝ)
    (ex47 : x47 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex48 : x48 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g20 : x47 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g22 : x48 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u4 * u5))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y1 - y0))
    : y2 ≤ y1 := by
  have h0 : (0:ℝ) ≤ -1/1024 + u4 := by linear_combination g20 - ex47
  have h2 : (0:ℝ) ≤ u5 := by linear_combination g22 - ex48
  have h4 : y2 = 1 - u4*u5 := by linear_combination ey2 + ey1 - ey0
  have h5 : (0:ℝ) < u4 := by linear_combination h0
  have h6 : (0:ℝ) ≤ u4*u5 := by linear_combination (mul_nonneg h5.le h2)
  have h7 : y2 ≤ y1 := by linear_combination h6 + h4 - ey1
  exact h7

/-- damping factor upper bound -/
def Fact11 (s u n : Nat → ℝ) : Prop := ((1:ℝ) - ((u 4) * (u 5))) ≤ (1:ℝ)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.input wf s u 5 11 rfl rfl)]
  exact core11 (g.valR s u 10) (g.valR s u 11) (g.valR s u 47) (g.valR s u 48) _ (1:ℝ) _ (Graph.row wf s u 32 47 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 33 48 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 20 ⟨.ge, 10, 47⟩ rfl) (h.get 22 ⟨.ge, 11, 48⟩ rfl) rfl (by norm_num) rfl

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
    Fact11 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 15 36])
def gStep : StepCert := ⟨100, gPlan, [(0, 727553, 70), (1, 727553, 70), (2, 727553, 70), (3, 546817, 66), (4, 546817, 66), (5, 546817, 66)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(727553, 70), (727553, 70), (727553, 70), (546817, 66), (546817, 66), (546817, 66)], [], 1, [(727553, 70), (727553, 70), (727553, 70), (546817, 66), (546817, 66), (546817, 66)], []⟩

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
def stepSource : Source := ⟨6, 9, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .inp 7,
    .inp 8,
    .una .rcp 9,
    .bin .mul 10 11,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 17 16,
    .bin .mul 3 18,
    .bin .mul 6 15,
    .bin .add 12 20,
    .bin .mul 10 21,
    .bin .add 19 22,
    .bin .mul 4 18,
    .bin .mul 7 15,
    .bin .add 13 25,
    .bin .mul 10 26,
    .bin .add 24 27,
    .bin .mul 5 18,
    .bin .mul 8 15,
    .bin .add 14 30,
    .bin .mul 10 31,
    .bin .add 29 32,
    .bin .mul 10 23,
    .bin .add 0 34,
    .bin .mul 10 28,
    .bin .add 1 36,
    .bin .mul 10 33,
    .bin .add 2 38,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3f60000000000000 (1) 512,
    .lit 0x3f90000000000000 (1) 64,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0xc030000000000000 (-16) 1],
  [35, 37, 39, 23, 28, 33], [⟨.ge, 0, 40⟩, ⟨.le, 0, 41⟩, ⟨.ge, 1, 40⟩, ⟨.le, 1, 41⟩, ⟨.ge, 2, 40⟩, ⟨.le, 2, 41⟩, ⟨.ge, 3, 42⟩, ⟨.le, 3, 43⟩, ⟨.ge, 4, 42⟩, ⟨.le, 4, 43⟩, ⟨.ge, 5, 42⟩, ⟨.le, 5, 43⟩, ⟨.ge, 6, 44⟩, ⟨.le, 6, 17⟩, ⟨.ge, 7, 44⟩, ⟨.le, 7, 17⟩, ⟨.ge, 8, 44⟩, ⟨.le, 8, 17⟩, ⟨.ge, 9, 45⟩, ⟨.le, 9, 46⟩, ⟨.ge, 10, 47⟩, ⟨.le, 10, 46⟩, ⟨.ge, 11, 48⟩, ⟨.le, 11, 49⟩, ⟨.ge, 12, 50⟩, ⟨.le, 12, 49⟩, ⟨.ge, 13, 50⟩, ⟨.le, 13, 49⟩, ⟨.ge, 14, 50⟩, ⟨.le, 14, 49⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 24, 25, 31, 32, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
