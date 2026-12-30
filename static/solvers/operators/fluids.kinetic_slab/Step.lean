import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨5, 6, [
    .bin .mul 8 10,
    .bin .mul 9 11,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 12 13,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 14 15 16 15,
    .bin .sub 16 17,
    .una .sqrt 13,
    .bin .mul 18 19,
    .bin .sub 16 20,
    .una .rcp 21,
    .bin .mul 13 22,
    .bin .mul 18 23,
    .bin .sub 16 24,
    .bin .mul 5 21,
    .bin .add 0 26,
    .bin .mul 5 25,
    .bin .sub 16 25,
    .bin .mul 7 29,
    .bin .add 28 30,
    .bin .add 0 31,
    .bin .sub 22 16,
    .bin .sub 6 27,
    .bin .mul 33 34,
    .bin .add 32 35,
    .bin .mul 8 21,
    .bin .mul 9 37,
    .bin .mul 8 25,
    .bin .mul 8 29,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x40f0000000000000 (65536) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x4030000000000000 (16) 1],
  [36, 27, 38, 39, 40], [⟨.ge, 0, 41⟩, ⟨.le, 0, 42⟩, ⟨.ge, 5, 41⟩, ⟨.le, 5, 42⟩, ⟨.ge, 6, 41⟩, ⟨.le, 6, 42⟩, ⟨.ge, 7, 41⟩, ⟨.le, 7, 42⟩, ⟨.ge, 8, 15⟩, ⟨.le, 8, 16⟩, ⟨.ge, 9, 15⟩, ⟨.le, 9, 43⟩, ⟨.ge, 10, 44⟩, ⟨.le, 10, 45⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 83, 152, 38, [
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
    .madw 7 1 40 5,
    .ldF 147 7 0,
    .ldF 148 7 8,
    .ldF 149 7 16,
    .ldF 150 7 24,
    .ldF 151 7 32,
    .cvta 14 2,
    .madw 16 1 48 14,
    .ldF 26 16 0,
    .ldF 27 16 8,
    .ldF 28 16 16,
    .ldF 29 16 24,
    .ldF 30 16 32,
    .ldF 31 16 40,
    .bin .mul 32 29 31,
    .bin .mul 35 30 32,
    .immF 60 4602678819172646912,
    .bin .sub 38 35 60,
    .immF 113 4607182418800017408,
    .immF 115 0,
    .sel .gt 41 38 115 113 115,
    .bin .sub 46 113 41,
    .una .sqrt 49 60,
    .bin .mul 51 46 49,
    .bin .sub 54 113 51,
    .una .rcp 57 54,
    .bin .mul 59 60 57,
    .bin .mul 62 46 59,
    .bin .sub 65 113 62,
    .bin .mul 68 26 54,
    .bin .mul 71 26 65,
    .bin .sub 74 113 65,
    .bin .mul 77 28 74,
    .bin .add 80 71 77,
    .bin .sub 83 57 113,
    .bin .mul 86 29 54,
    .bin .mul 89 30 86,
    .bin .mul 92 29 65,
    .bin .mul 95 29 74,
    .immF 107 13844065254536904704,
    .bit .ge 15 26 107,
    .imm32 82 1,
    .and32 16 82 15,
    .immF 109 4620693217682128896,
    .bit .le 19 26 109,
    .and32 20 16 19,
    .bit .ge 23 27 107,
    .and32 24 20 23,
    .bit .le 27 27 109,
    .and32 28 24 27,
    .bit .ge 31 28 107,
    .and32 32 28 31,
    .bit .le 35 28 109,
    .and32 36 32 35,
    .bit .ge 39 29 115,
    .and32 40 36 39,
    .bit .le 43 29 113,
    .and32 44 40 43,
    .bit .ge 47 30 115,
    .and32 48 44 47,
    .immF 117 4679240012837945344,
    .bit .le 51 30 117,
    .and32 52 48 51,
    .immF 119 4589168020290535424,
    .bit .ge 55 31 119,
    .and32 56 52 55,
    .immF 121 4625196817309499392,
    .bit .le 59 31 121,
    .and32 60 56 59,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 82 1,
    .imm32 80 0,
    .movF 146 147], .next⟩,
  ⟨some 3, true, [
    .and32 66 82 60,
    .bin .add 148 146 68,
    .bin .add 125 146 80,
    .bin .sub 128 27 148,
    .bin .mul 131 83 128,
    .bin .add 147 125 131,
    .immF 138 13844065254536904704,
    .bit .ge 69 146 138,
    .and32 70 66 69,
    .immF 140 4620693217682128896,
    .bit .le 73 146 140,
    .and32 82 70 73,
    .add32 80 80 1,
    .setpR .lt 3 80 8,
    .movF 146 147,
    .movF 149 89,
    .movF 150 92,
    .movF 151 95], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 24 3,
    .madw 26 1 40 24,
    .cvta 28 4,
    .madw 30 1 4 28,
    .stF 26 0 147,
    .stF 26 8 148,
    .stF 26 16 149,
    .stF 26 24 150,
    .stF 26 32 151,
    .st32 30 0 82], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 37, 38, 39, 40, 41, 42, 43, 44, 45],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 0, 0, 5, 6, 7, 8, 9, 10, 11, 12, 0, 14, 0, 0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 33, 37, 38, 39, 40, 0, 2, 0, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 0, 11, 0, 0, 12, 0, 0, 13, 0, 0],
  [0, 0, 0],
  [0, 27, 32, 34, 35, 36, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(146, (.val 0)), (68, (.val 26)), (80, (.val 31)), (27, (.val 6)), (83, (.val 33)), (89, (.val 38)), (92, (.val 39)), (95, (.val 40))], [(82, (.flg true 0)), (60, (.flg false 16380)), (80, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(147, (.val 0)), (148, (.val 1)), (149, (.val 2)), (150, (.val 3)), (151, (.val 4))], [(1, .env), (82, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u3 x13 x16 x17 x18 x22 x23 x24 x25 x29 x39 x40 y0 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x16 - x17))
    (ex23 : x23 = (x13 * x22))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x16 - x24))
    (ex29 : x29 = (x16 - x25))
    (ex39 : x39 = (u3 * x25))
    (ex40 : x40 = (u3 * x29))
    (ey0 : y0 = (x39 + x40))
    : y0 = u3 := by
  have h6 : x18 = 1 - x17 := by linear_combination ex18 + ex16
  have h9 : x23 = 1/2*x22 := by linear_combination ex23 + (x22)*ex13
  have h10 : x24 = -1/2*x17*x22 + 1/2*x22 := by linear_combination ex24 + (x23)*h6 + (1 - x17)*h9
  have h11 : x25 = 1 + 1/2*x17*x22 - 1/2*x22 := by linear_combination ex25 + ex16 - h10
  have h12 : x39 = u3 + 1/2*u3*x17*x22 - 1/2*u3*x22 := by linear_combination ex39 + (u3)*h11
  have h13 : x29 = -1/2*x17*x22 + 1/2*x22 := by linear_combination ex29 + ex16 - h11
  have h14 : x40 = -1/2*u3*x17*x22 + 1/2*u3*x22 := by linear_combination ex40 + (u3)*h13
  have h17 : y0 = u3 := by linear_combination ey0 + h12 + h14
  exact h17

/-- wall weights span one step -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 3) + (n 4)) = (u 3)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 3 8 rfl rfl)]
  exact core0 (g.valR s u 8) (g.valR s u 13) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 29) (g.valR s u 39) (g.valR s u 40) _ (Graph.row wf s u 2 13 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 5 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 7 18 (.bin .sub 16 17) rfl rfl) (Graph.row wf s u 12 23 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 13 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 14 25 (.bin .sub 16 24) rfl rfl) (Graph.row wf s u 18 29 (.bin .sub 16 25) rfl rfl) (Graph.row wf s u 28 39 (.bin .mul 8 25) rfl rfl) (Graph.row wf s u 29 40 (.bin .mul 8 29) rfl rfl) rfl

theorem core1 (s0 u0 u3 u4 x16 x17 x18 x19 x20 x21 x26 x27 x37 x38 y0 y1 y2 y3 : ℝ)
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x16 - x17))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = (x16 - x20))
    (ex26 : x26 = (u0 * x21))
    (ex27 : x27 = (s0 + x26))
    (ex37 : x37 = (u3 * x21))
    (ex38 : x38 = (u4 * x37))
    (ey0 : y0 = (x27 - s0))
    (ey1 : y1 = (u3 * y0))
    (ey2 : y2 = (u4 * y1))
    (ey3 : y3 = (x38 * u0))
    : y2 = y3 := by
  have h10 : x18 = 1 - x17 := by linear_combination ex18 + ex16
  have h11 : x20 = -x17*x19 + x19 := by linear_combination ex20 + (x19)*h10
  have h12 : x21 = 1 + x17*x19 - x19 := by linear_combination ex21 + ex16 - h11
  have h13 : x26 = u0 + u0*x17*x19 - u0*x19 := by linear_combination ex26 + (u0)*h12
  have h14 : x27 = s0 + u0 + u0*x17*x19 - u0*x19 := by linear_combination ex27 + h13
  have h15 : x37 = u3 + u3*x17*x19 - u3*x19 := by linear_combination ex37 + (u3)*h12
  have h16 : x38 = u3*u4 + u3*u4*x17*x19 - u3*u4*x19 := by linear_combination ex38 + (u4)*h15
  have h17 : y0 = u0 + u0*x17*x19 - u0*x19 := by linear_combination ey0 + h14
  have h18 : y1 = u0*u3 + u0*u3*x17*x19 - u0*u3*x19 := by linear_combination ey1 + (u3)*h17
  have h21 : y2 = u0*u3*u4 + u0*u3*u4*x17*x19 - u0*u3*u4*x19 := by linear_combination ey2 + (u4)*h18
  have h22 : y3 = u0*u3*u4 + u0*u3*u4*x17*x19 - u0*u3*u4*x19 := by linear_combination ey3 + (u0)*h16
  have h23 : y2 = y3 := by linear_combination h21 - h22
  exact h23

/-- predictor and relaxation share a stage fraction -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((u 4) * ((u 3) * ((n 1) - (s 0)))) = ((n 2) * (u 0))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 4 9 rfl rfl), ← (Graph.input wf s u 3 8 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 5 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 5) (g.valR s u 8) (g.valR s u 9) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 26) (g.valR s u 27) (g.valR s u 37) (g.valR s u 38) _ _ _ _ (Graph.row wf s u 5 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 7 18 (.bin .sub 16 17) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 21 (.bin .sub 16 20) rfl rfl) (Graph.row wf s u 15 26 (.bin .mul 5 21) rfl rfl) (Graph.row wf s u 16 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 26 37 (.bin .mul 8 21) rfl rfl) (Graph.row wf s u 27 38 (.bin .mul 9 37) rfl rfl) rfl rfl rfl rfl

theorem core2 (u3 u4 u5 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x29 x37 x38 x40 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex11 : x11 = (u3 * u5))
    (ex12 : x12 = (u4 * x11))
    (ex13 : x13 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex14 : x14 = (x12 - x13))
    (ex15 : x15 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17a : x15 < x14 → x17 = x16)
    (ex17b : x14 ≤ x15 → x17 = x15)
    (ex18 : x18 = (x16 - x17))
    (ex19 : x19 = √x13)
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = (x16 - x20))
    (ex22 : x22 = x21⁻¹)
    (ex23 : x23 = (x13 * x22))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x16 - x24))
    (ex29 : x29 = (x16 - x25))
    (ex37 : x37 = (u3 * x21))
    (ex38 : x38 = (u4 * x37))
    (ex40 : x40 = (u3 * x29))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x40 * y0))
    (ey2 : y2 = (x38 * y1))
    (ey3 : y3 = (u3 * u5))
    (ey4 : y4 = (u4 * y3))
    (ey5 : y5 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey6 : y6 = (y4 - y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey8 : y8 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9a : y7 < y6 → y9 = y8)
    (ey9b : y6 ≤ y7 → y9 = y7)
    (ey10 : y10 = (y8 - y9))
    (ey11 : y11 = (u3 * y10))
    (ey12 : y12 = (u3 * y11))
    (ey13 : y13 = (u4 * y12))
    : y2 = y13 := by
  rcases lt_or_ge y7 y6 with c0 | c0
  · rcases lt_or_ge x15 x14 with c1 | c1
    · have h11 : x17 = 1 := by linear_combination (ex17a c1) + ex16
      have h12 : x18 = 0 := by linear_combination ex18 + ex16 - h11
      have h13 : x20 = 0 := by linear_combination ex20 + (x19)*h12
      have h14 : x21 = 1 := by linear_combination ex21 + ex16 - h13
      have h15 : x22 = 1 := (ex22.trans (congrArg Inv.inv h14)).trans (by norm_num)
      have h16 : x23 = 1/2 := by linear_combination ex23 + (x22)*ex13 + (1/2)*h15
      have h17 : x24 = 0 := by linear_combination ex24 + (x23)*h12 + (0)*h16
      have h18 : x25 = 1 := by linear_combination ex25 + ex16 - h17
      have h19 : x29 = 0 := by linear_combination ex29 + ex16 - h18
      have h20 : x37 = u3 := by linear_combination ex37 + (u3)*h14
      have h21 : x38 = u3*u4 := by linear_combination ex38 + (u4)*h20
      have h22 : x40 = 0 := by linear_combination ex40 + (u3)*h19
      have h23 : y1 = 0 := by linear_combination ey1 + (y0)*h22 + (0)*ey0
      have h24 : y2 = 0 := by linear_combination ey2 + (y1)*h21 + (u3*u4)*h23
      have h25 : y9 = 1 := by linear_combination (ey9a c0) + ey8
      have h26 : y10 = 0 := by linear_combination ey10 + ey8 - h25
      have h27 : y11 = 0 := by linear_combination ey11 + (u3)*h26
      have h28 : y12 = 0 := by linear_combination ey12 + (u3)*h27
      have h29 : y13 = 0 := by linear_combination ey13 + (u4)*h28
      have h30 : y2 = y13 := by linear_combination h24 - h29
      exact h30
    · have h6 : x12 = u3*u4*u5 := by linear_combination ex12 + (u4)*ex11
      have h7 : x14 = -1/2 + u3*u4*u5 := by linear_combination ex14 + h6 - ex13
      have h8 : (0:ℝ) ≤ 1/2 - u3*u4*u5 := by linear_combination c1 - h7 + ex15
      have h10 : y4 = u3*u4*u5 := by linear_combination ey4 + (u4)*ey3
      have h11 : y6 = -1/2 + u3*u4*u5 := by linear_combination ey6 + h10 - ey5
      have h12 : (0:ℝ) < -1/2 + u3*u4*u5 := by linear_combination c0 - ey7 + h11
      exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h12)).elim
  · rcases lt_or_ge x15 x14 with c1 | c1
    · have h6 : x12 = u3*u4*u5 := by linear_combination ex12 + (u4)*ex11
      have h7 : x14 = -1/2 + u3*u4*u5 := by linear_combination ex14 + h6 - ex13
      have h8 : (0:ℝ) < -1/2 + u3*u4*u5 := by linear_combination c1 - ex15 + h7
      have h9 : y4 = u3*u4*u5 := by linear_combination ey4 + (u4)*ey3
      have h10 : y6 = -1/2 + u3*u4*u5 := by linear_combination ey6 + h9 - ey5
      have h11 : (0:ℝ) ≤ 1/2 - u3*u4*u5 := by linear_combination c0 - h10 + ey7
      exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h11)).elim
    · have h11 : x17 = 0 := by linear_combination (ex17b c1) + ex15
      have h12 : x18 = 1 := by linear_combination ex18 + ex16 - h11
      have h13 : x20 = x19 := by linear_combination ex20 + (x19)*h12
      have h14 : x21 = 1 - x19 := by linear_combination ex21 + ex16 - h13
      have h15 : x23 = 1/2*x22 := by linear_combination ex23 + (x22)*ex13
      have h16 : x24 = 1/2*x22 := by linear_combination ex24 + (x23)*h12 + (1)*h15
      have h17 : x25 = 1 - 1/2*x22 := by linear_combination ex25 + ex16 - h16
      have h18 : x37 = u3 - u3*x19 := by linear_combination ex37 + (u3)*h14
      have h19 : x38 = u3*u4 - u3*u4*x19 := by linear_combination ex38 + (u4)*h18
      have h20 : x29 = 1/2*x22 := by linear_combination ex29 + ex16 - h17
      have h21 : x40 = 1/2*u3*x22 := by linear_combination ex40 + (u3)*h20
      have h22 : y1 = u3*x22 := by linear_combination ey1 + (y0)*h21 + (1/2*u3*x22)*ey0
      have h23 : y9 = 0 := by linear_combination (ey9b c0) + ey7
      have h24 : y10 = 1 := by linear_combination ey10 + ey8 - h23
      have h25 : y11 = u3 := by linear_combination ey11 + (u3)*h24
      have h26 : y12 = u3^(2:ℕ) := by linear_combination ey12 + (u3)*h25
      have h27 : y2 = -u3^(2:ℕ)*u4*x19*x22 + u3^(2:ℕ)*u4*x22 := by linear_combination ey2 + (y1)*h19 + (u3*u4 - u3*u4*x19)*h22
      have h28 : y13 = u3^(2:ℕ)*u4 := by linear_combination ey13 + (u4)*h26
      have h29 : (0:ℝ) < x13 := by linear_combination -ex13
      have h30 : (0:ℝ) < 1/2 := by linear_combination h29 + ex13
      have h31 : x19^(2:ℕ) = 1/2 := by linear_combination (sqrt_rel ex19 h29.le) + ex13
      have h34 : (0:ℝ) < 1 := by norm_num
      have h35 : (0:ℝ) < 1 - x19 := by have := add_root_pos (A := 1) (B := -1) (R := 1/2) h31 h34 (by linear_combination h30); linear_combination this
      have h36 : (0:ℝ) < x21 := by linear_combination h35 - h14
      have h37 : (1 - x19)*x22 = 1 := by linear_combination (rcp_rel ex22 h36.ne') + (-x22)*h14
      have h38 : 1 + x19*x22 - x22 = 0 := zero_of_mul (pow_pos h35 1).ne' (by linear_combination ((-1 + x19)*(1 - x19)^(0:ℕ)*(((1 - x19)*x22)^(0:ℕ)))*h37)
      have h39 : -u3^(2:ℕ)*u4 - u3^(2:ℕ)*u4*x19*x22 + u3^(2:ℕ)*u4*x22 = 0 := by linear_combination (-u3^(2:ℕ)*u4)*h38
      have h40 : y2 = y13 := by linear_combination h27 - h28 + h39
      exact h40

/-- second wall weight and relaxation rate -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 2) * ((n 4) * (2:ℝ))) = ((u 4) * ((u 3) * ((u 3) * ((1:ℝ) - (if (0:ℝ) < (((u 4) * ((u 3) * (u 5))) - (1/2:ℝ)) then (1:ℝ) else (0:ℝ))))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 4 9 rfl rfl), ← (Graph.input wf s u 3 8 rfl rfl), ← (Graph.input wf s u 5 10 rfl rfl)]
  exact core2 (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 29) (g.valR s u 37) (g.valR s u 38) (g.valR s u 40) (2:ℝ) _ _ _ _ (1/2:ℝ) _ (0:ℝ) (1:ℝ) (if (0:ℝ) < (((g.valR s u 9) * ((g.valR s u 8) * (g.valR s u 10))) - (1/2:ℝ)) then (1:ℝ) else (0:ℝ)) _ _ _ _ (Graph.row wf s u 0 11 (.bin .mul 8 10) rfl rfl) (Graph.row wf s u 1 12 (.bin .mul 9 11) rfl rfl) (Graph.row wf s u 2 13 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 14 (.bin .sub 12 13) rfl rfl) (Graph.row wf s u 4 15 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 17 (.ite .gt 14 15 16 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 17 (.ite .gt 14 15 16 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 18 (.bin .sub 16 17) rfl rfl) (Graph.row wf s u 8 19 (.una .sqrt 13) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 21 (.bin .sub 16 20) rfl rfl) (Graph.row wf s u 11 22 (.una .rcp 21) rfl rfl) (Graph.row wf s u 12 23 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 13 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 14 25 (.bin .sub 16 24) rfl rfl) (Graph.row wf s u 18 29 (.bin .sub 16 25) rfl rfl) (Graph.row wf s u 26 37 (.bin .mul 8 21) rfl rfl) (Graph.row wf s u 27 38 (.bin .mul 9 37) rfl rfl) (Graph.row wf s u 29 40 (.bin .mul 8 29) rfl rfl) (by norm_num) rfl rfl rfl rfl (by norm_num) rfl (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl

theorem core3 (s0 u0 u1 u2 u3 u4 u5 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 : ℝ)
    (ex11 : x11 = (u3 * u5))
    (ex12 : x12 = (u4 * x11))
    (ex13 : x13 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex14 : x14 = (x12 - x13))
    (ex15 : x15 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17a : x15 < x14 → x17 = x16)
    (ex17b : x14 ≤ x15 → x17 = x15)
    (ex18 : x18 = (x16 - x17))
    (ex19 : x19 = √x13)
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = (x16 - x20))
    (ex22 : x22 = x21⁻¹)
    (ex23 : x23 = (x13 * x22))
    (ex24 : x24 = (x18 * x23))
    (ex25 : x25 = (x16 - x24))
    (ex26 : x26 = (u0 * x21))
    (ex27 : x27 = (s0 + x26))
    (ex28 : x28 = (u0 * x25))
    (ex29 : x29 = (x16 - x25))
    (ex30 : x30 = (u2 * x29))
    (ex31 : x31 = (x28 + x30))
    (ex32 : x32 = (s0 + x31))
    (ex33 : x33 = (x22 - x16))
    (ex34 : x34 = (u1 - x27))
    (ex35 : x35 = (x33 * x34))
    (ex36 : x36 = (x32 + x35))
    (ey0 : y0 = (u3 * u5))
    (ey1 : y1 = (u4 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey3 : y3 = (y1 - y2))
    (ey4 : y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6a : y4 < y3 → y6 = y5)
    (ey6b : y3 ≤ y4 → y6 = y4)
    (ey7 : y7 = (y5 - y6))
    (ey8 : y8 = √y2)
    (ey9 : y9 = (y7 * y8))
    (ey10 : y10 = (y5 - y9))
    (ey11 : y11 = (x27 - s0))
    (ey12 : y12 = (x36 - s0))
    (ey13 : y13 = (y10 * y12))
    (ey14 : y14 = (y13 - y11))
    (ey15 : y15 = (u2 - u0))
    (ey16 : y16 = (y7 * y15))
    (ey17 : y17 = (y2 * y16))
    (ey18 : y18 = (y5 - y10))
    (ey19 : y19 = (u1 - x27))
    (ey20 : y20 = (y18 * y19))
    (ey21 : y21 = (y17 + y20))
    : y14 = y21 := by
  rcases lt_or_ge y4 y3 with c0 | c0
  · rcases lt_or_ge x15 x14 with c1 | c1
    · have h19 : x17 = 1 := by linear_combination (ex17a c1) + ex16
      have h20 : x18 = 0 := by linear_combination ex18 + ex16 - h19
      have h21 : x20 = 0 := by linear_combination ex20 + (x19)*h20
      have h22 : x21 = 1 := by linear_combination ex21 + ex16 - h21
      have h23 : x22 = 1 := (ex22.trans (congrArg Inv.inv h22)).trans (by norm_num)
      have h24 : x23 = 1/2 := by linear_combination ex23 + (x22)*ex13 + (1/2)*h23
      have h25 : x24 = 0 := by linear_combination ex24 + (x23)*h20 + (0)*h24
      have h26 : x25 = 1 := by linear_combination ex25 + ex16 - h25
      have h27 : x26 = u0 := by linear_combination ex26 + (u0)*h22
      have h28 : x27 = s0 + u0 := by linear_combination ex27 + h27
      have h29 : x28 = u0 := by linear_combination ex28 + (u0)*h26
      have h30 : x29 = 0 := by linear_combination ex29 + ex16 - h26
      have h31 : x30 = 0 := by linear_combination ex30 + (u2)*h30
      have h32 : x31 = u0 := by linear_combination ex31 + h29 + h31
      have h33 : x32 = s0 + u0 := by linear_combination ex32 + h32
      have h34 : x33 = 0 := by linear_combination ex33 + h23 - ex16
      have h35 : x34 = -s0 - u0 + u1 := by linear_combination ex34 - h28
      have h36 : x35 = 0 := by linear_combination ex35 + (x34)*h34 + (0)*h35
      have h37 : x36 = s0 + u0 := by linear_combination ex36 + h33 + h36
      have h38 : y6 = 1 := by linear_combination (ey6a c0) + ey5
      have h39 : y7 = 0 := by linear_combination ey7 + ey5 - h38
      have h40 : y2 = x13 := by linear_combination ey2 - ex13
      have h41 : y8 = x19 := ey8.trans ((congrArg Real.sqrt h40).trans ex19.symm)
      have h42 : y9 = 0 := by linear_combination ey9 + (y8)*h39 + (0)*h41
      have h43 : y10 = 1 := by linear_combination ey10 + ey5 - h42
      have h44 : y11 = u0 := by linear_combination ey11 + h28
      have h45 : y12 = u0 := by linear_combination ey12 + h37
      have h46 : y13 = u0 := by linear_combination ey13 + (y12)*h43 + (1)*h45
      have h47 : y14 = 0 := by linear_combination ey14 + h46 - h44
      have h48 : y16 = 0 := by linear_combination ey16 + (y15)*h39 + (0)*ey15
      have h49 : y17 = 0 := by linear_combination ey17 + (y16)*ey2 + (1/2)*h48
      have h50 : y18 = 0 := by linear_combination ey18 + ey5 - h43
      have h51 : y19 = -s0 - u0 + u1 := by linear_combination ey19 - h28
      have h52 : y20 = 0 := by linear_combination ey20 + (y19)*h50 + (0)*h51
      have h53 : y21 = 0 := by linear_combination ey21 + h49 + h52
      have h54 : y14 = y21 := by linear_combination h47 - h53
      exact h54
    · have h14 : x12 = u3*u4*u5 := by linear_combination ex12 + (u4)*ex11
      have h15 : x14 = -1/2 + u3*u4*u5 := by linear_combination ex14 + h14 - ex13
      have h16 : (0:ℝ) ≤ 1/2 - u3*u4*u5 := by linear_combination c1 - h15 + ex15
      have h18 : y1 = u3*u4*u5 := by linear_combination ey1 + (u4)*ey0
      have h19 : y3 = -1/2 + u3*u4*u5 := by linear_combination ey3 + h18 - ey2
      have h20 : (0:ℝ) < -1/2 + u3*u4*u5 := by linear_combination c0 - ey4 + h19
      exact (lt_irrefl (0:ℝ) (by linear_combination h16 + h20)).elim
  · rcases lt_or_ge x15 x14 with c1 | c1
    · have h14 : x12 = u3*u4*u5 := by linear_combination ex12 + (u4)*ex11
      have h15 : x14 = -1/2 + u3*u4*u5 := by linear_combination ex14 + h14 - ex13
      have h16 : (0:ℝ) < -1/2 + u3*u4*u5 := by linear_combination c1 - ex15 + h15
      have h17 : y1 = u3*u4*u5 := by linear_combination ey1 + (u4)*ey0
      have h18 : y3 = -1/2 + u3*u4*u5 := by linear_combination ey3 + h17 - ey2
      have h19 : (0:ℝ) ≤ 1/2 - u3*u4*u5 := by linear_combination c0 - h18 + ey4
      exact (lt_irrefl (0:ℝ) (by linear_combination h16 + h19)).elim
    · have h19 : x17 = 0 := by linear_combination (ex17b c1) + ex15
      have h20 : x18 = 1 := by linear_combination ex18 + ex16 - h19
      have h21 : x20 = x19 := by linear_combination ex20 + (x19)*h20
      have h22 : x21 = 1 - x19 := by linear_combination ex21 + ex16 - h21
      have h23 : x23 = 1/2*x22 := by linear_combination ex23 + (x22)*ex13
      have h24 : x24 = 1/2*x22 := by linear_combination ex24 + (x23)*h20 + (1)*h23
      have h25 : x25 = 1 - 1/2*x22 := by linear_combination ex25 + ex16 - h24
      have h26 : x26 = u0 - u0*x19 := by linear_combination ex26 + (u0)*h22
      have h27 : x27 = s0 + u0 - u0*x19 := by linear_combination ex27 + h26
      have h28 : x28 = u0 - 1/2*u0*x22 := by linear_combination ex28 + (u0)*h25
      have h29 : x29 = 1/2*x22 := by linear_combination ex29 + ex16 - h25
      have h30 : x30 = 1/2*u2*x22 := by linear_combination ex30 + (u2)*h29
      have h31 : x31 = u0 - 1/2*u0*x22 + 1/2*u2*x22 := by linear_combination ex31 + h28 + h30
      have h32 : x32 = s0 + u0 - 1/2*u0*x22 + 1/2*u2*x22 := by linear_combination ex32 + h31
      have h33 : x33 = -1 + x22 := by linear_combination ex33 - ex16
      have h34 : x34 = -s0 - u0 + u0*x19 + u1 := by linear_combination ex34 - h27
      have h35 : x35 = s0 - s0*x22 + u0 - u0*x19 + u0*x19*x22 - u0*x22 - u1 + u1*x22 := by linear_combination ex35 + (x34)*h33 + (-1 + x22)*h34
      have h36 : x36 = 2*s0 - s0*x22 + 2*u0 - u0*x19 + u0*x19*x22 - 3/2*u0*x22 - u1 + u1*x22 + 1/2*u2*x22 := by linear_combination ex36 + h32 + h35
      have h37 : y12 = s0 - s0*x22 + 2*u0 - u0*x19 + u0*x19*x22 - 3/2*u0*x22 - u1 + u1*x22 + 1/2*u2*x22 := by linear_combination ey12 + h36
      have h38 : y6 = 0 := by linear_combination (ey6b c0) + ey4
      have h39 : y7 = 1 := by linear_combination ey7 + ey5 - h38
      have h40 : y2 = x13 := by linear_combination ey2 - ex13
      have h41 : y8 = x19 := ey8.trans ((congrArg Real.sqrt h40).trans ex19.symm)
      have h42 : y9 = x19 := by linear_combination ey9 + (y8)*h39 + (1)*h41
      have h43 : y10 = 1 - x19 := by linear_combination ey10 + ey5 - h42
      have h44 : y13 = s0 - s0*x19 + s0*x19*x22 - s0*x22 + 2*u0 - 3*u0*x19 + 5/2*u0*x19*x22 + u0*x19^(2:ℕ) - u0*x19^(2:ℕ)*x22 - 3/2*u0*x22 - u1 + u1*x19 - u1*x19*x22 + u1*x22 - 1/2*u2*x19*x22 + 1/2*u2*x22 := by linear_combination ey13 + (y12)*h43 + (1 - x19)*h37
      have h45 : y16 = -u0 + u2 := by linear_combination ey16 + (y15)*h39 + (1)*ey15
      have h46 : y17 = -1/2*u0 + 1/2*u2 := by linear_combination ey17 + (y16)*ey2 + (1/2)*h45
      have h47 : y18 = x19 := by linear_combination ey18 + ey5 - h43
      have h48 : y19 = -s0 - u0 + u0*x19 + u1 := by linear_combination ey19 - h27
      have h49 : y20 = -s0*x19 - u0*x19 + u0*x19^(2:ℕ) + u1*x19 := by linear_combination ey20 + (y19)*h47 + (x19)*h48
      have h50 : y11 = u0 - u0*x19 := by linear_combination ey11 + h27
      have h51 : y14 = s0 - s0*x19 + s0*x19*x22 - s0*x22 + u0 - 2*u0*x19 + 5/2*u0*x19*x22 + u0*x19^(2:ℕ) - u0*x19^(2:ℕ)*x22 - 3/2*u0*x22 - u1 + u1*x19 - u1*x19*x22 + u1*x22 - 1/2*u2*x19*x22 + 1/2*u2*x22 := by linear_combination ey14 + h44 - h50
      have h52 : y21 = -s0*x19 - 1/2*u0 - u0*x19 + u0*x19^(2:ℕ) + u1*x19 + 1/2*u2 := by linear_combination ey21 + h46 + h49
      have h54 : (0:ℝ) < x13 := by linear_combination -ex13
      have h56 : (0:ℝ) < 1/2 := by linear_combination h54 + ex13
      have h57 : x19^(2:ℕ) = 1/2 := by linear_combination (sqrt_rel ex19 h54.le) + ex13
      have h58 : (0:ℝ) < 1 := by norm_num
      have h59 : (0:ℝ) < 1 - x19 := by have := add_root_pos (A := 1) (B := -1) (R := 1/2) h57 h58 (by linear_combination h56); linear_combination this
      have h60 : (0:ℝ) < x21 := by linear_combination h59 - h22
      have h61 : (1 - x19)*x22 = 1 := by linear_combination (rcp_rel ex22 h60.ne') + (-x22)*h22
      have h62 : 1 + x19*x22 - x22 = 0 := zero_of_mul (pow_pos h59 1).ne' (by linear_combination ((-1 + x19)*(1 - x19)^(0:ℕ)*(((1 - x19)*x22)^(0:ℕ)))*h61)
      have h63 : 1 - 2/3*x19 + 5/3*x19*x22 - 2/3*x19^(2:ℕ)*x22 - x22 = 0 := zero_of_mul (pow_pos h59 1).ne' (by linear_combination ((-1 + 5/3*x19 - 2/3*x19^(2:ℕ))*(1 - x19)^(0:ℕ)*(((1 - x19)*x22)^(0:ℕ)))*h61)
      have h64 : s0 + s0*x19*x22 - s0*x22 + 3/2*u0 - u0*x19 + 5/2*u0*x19*x22 - u0*x19^(2:ℕ)*x22 - 3/2*u0*x22 - u1 - u1*x19*x22 + u1*x22 - 1/2*u2 - 1/2*u2*x19*x22 + 1/2*u2*x22 = 0 := by linear_combination (s0 - u1 - 1/2*u2)*h62 + (3/2*u0)*h63
      have h65 : y14 = y21 := by linear_combination h51 - h52 + h64
      exact h65

/-- weighted transport and relaxation balance -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((((1:ℝ) - (((1:ℝ) - (if (0:ℝ) < (((u 4) * ((u 3) * (u 5))) - (1/2:ℝ)) then (1:ℝ) else (0:ℝ))) * √(1/2:ℝ))) * ((n 0) - (s 0))) - ((n 1) - (s 0))) = (((1/2:ℝ) * (((1:ℝ) - (if (0:ℝ) < (((u 4) * ((u 3) * (u 5))) - (1/2:ℝ)) then (1:ℝ) else (0:ℝ))) * ((u 2) - (u 0)))) + (((1:ℝ) - ((1:ℝ) - (((1:ℝ) - (if (0:ℝ) < (((u 4) * ((u 3) * (u 5))) - (1/2:ℝ)) then (1:ℝ) else (0:ℝ))) * √(1/2:ℝ)))) * ((u 1) - (n 1))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 4 9 rfl rfl), ← (Graph.input wf s u 3 8 rfl rfl), ← (Graph.input wf s u 5 10 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 2 7 rfl rfl), ← (Graph.input wf s u 0 5 rfl rfl), ← (Graph.input wf s u 1 6 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) _ _ (1/2:ℝ) _ (0:ℝ) (1:ℝ) (if (0:ℝ) < (((g.valR s u 9) * ((g.valR s u 8) * (g.valR s u 10))) - (1/2:ℝ)) then (1:ℝ) else (0:ℝ)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 11 (.bin .mul 8 10) rfl rfl) (Graph.row wf s u 1 12 (.bin .mul 9 11) rfl rfl) (Graph.row wf s u 2 13 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 3 14 (.bin .sub 12 13) rfl rfl) (Graph.row wf s u 4 15 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 17 (.ite .gt 14 15 16 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 17 (.ite .gt 14 15 16 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 18 (.bin .sub 16 17) rfl rfl) (Graph.row wf s u 8 19 (.una .sqrt 13) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 21 (.bin .sub 16 20) rfl rfl) (Graph.row wf s u 11 22 (.una .rcp 21) rfl rfl) (Graph.row wf s u 12 23 (.bin .mul 13 22) rfl rfl) (Graph.row wf s u 13 24 (.bin .mul 18 23) rfl rfl) (Graph.row wf s u 14 25 (.bin .sub 16 24) rfl rfl) (Graph.row wf s u 15 26 (.bin .mul 5 21) rfl rfl) (Graph.row wf s u 16 27 (.bin .add 0 26) rfl rfl) (Graph.row wf s u 17 28 (.bin .mul 5 25) rfl rfl) (Graph.row wf s u 18 29 (.bin .sub 16 25) rfl rfl) (Graph.row wf s u 19 30 (.bin .mul 7 29) rfl rfl) (Graph.row wf s u 20 31 (.bin .add 28 30) rfl rfl) (Graph.row wf s u 21 32 (.bin .add 0 31) rfl rfl) (Graph.row wf s u 22 33 (.bin .sub 22 16) rfl rfl) (Graph.row wf s u 23 34 (.bin .sub 6 27) rfl rfl) (Graph.row wf s u 24 35 (.bin .mul 33 34) rfl rfl) (Graph.row wf s u 25 36 (.bin .add 32 35) rfl rfl) rfl rfl (by norm_num) rfl (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s0 u0 x13 x14 x15 x16 x17 x18 x19 x20 x21 x26 x27 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex15 : x15 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17a : x15 < x14 → x17 = x16)
    (ex17b : x14 ≤ x15 → x17 = x15)
    (ex18 : x18 = (x16 - x17))
    (ex19 : x19 = √x13)
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = (x16 - x20))
    (ex26 : x26 = (u0 * x21))
    (ex27 : x27 = (s0 + x26))
    (ey0 : y0 = (x27 - s0))
    (ey1 : y1 = (y0 - u0))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 ≤ y3 := by
  rcases lt_or_ge x15 x14 with c0 | c0
  · have h13 : x17 = 1 := by linear_combination (ex17a c0) + ex16
    have h14 : x18 = 0 := by linear_combination ex18 + ex16 - h13
    have h15 : x20 = 0 := by linear_combination ex20 + (x19)*h14
    have h16 : x21 = 1 := by linear_combination ex21 + ex16 - h15
    have h17 : x26 = u0 := by linear_combination ex26 + (u0)*h16
    have h18 : x27 = s0 + u0 := by linear_combination ex27 + h17
    have h19 : y0 = u0 := by linear_combination ey0 + h18
    have h20 : y1 = 0 := by linear_combination ey1 + h19
    have h21 : y2 = 0 := by linear_combination ey2 + (y1)*h19 + (u0)*h20
    have h22 : (0:ℝ) ≤ 0 := by norm_num
    have h23 : y2 ≤ y3 := by linear_combination h22 + h21 - ey3
    exact h23
  · have h13 : x17 = 0 := by linear_combination (ex17b c0) + ex15
    have h14 : x18 = 1 := by linear_combination ex18 + ex16 - h13
    have h15 : x20 = x19 := by linear_combination ex20 + (x19)*h14
    have h16 : x21 = 1 - x19 := by linear_combination ex21 + ex16 - h15
    have h17 : x26 = u0 - u0*x19 := by linear_combination ex26 + (u0)*h16
    have h18 : x27 = s0 + u0 - u0*x19 := by linear_combination ex27 + h17
    have h19 : y0 = u0 - u0*x19 := by linear_combination ey0 + h18
    have h20 : y1 = -u0*x19 := by linear_combination ey1 + h19
    have h21 : y2 = -u0^(2:ℕ)*x19 + u0^(2:ℕ)*x19^(2:ℕ) := by linear_combination ey2 + (y1)*h19 + (u0 - u0*x19)*h20
    have h22 : (0:ℝ) < x13 := by linear_combination -ex13
    have h23 : (0:ℝ) < x19 := sqrt_pos' ex19 h22
    have h25 : x19^(2:ℕ) = 1/2 := by linear_combination (sqrt_rel ex19 h22.le) + ex13
    have h26 : (0:ℝ) ≤ 1 := by norm_num
    have h27 : (0:ℝ) ≤ 1/4 := by norm_num
    have h28 : (0:ℝ) ≤ -1/2 + x19 := by have := root_add (A := -1/2) (B := 1) (R := 1/2) h23.le h25 h26 (by linear_combination h27); linear_combination this
    have h29 : (0:ℝ) ≤ -1/2*u0^(2:ℕ) + u0^(2:ℕ)*x19 := by linear_combination (mul_nonneg (sq_nonneg (u0^(1:ℕ))) h28)
    have h30 : (0:ℝ) ≤ u0^(2:ℕ)*x19 - u0^(2:ℕ)*x19^(2:ℕ) := by linear_combination h29 + (-((-u0^(2:ℕ))*(x19^(0:ℕ)*(1/2)^(0:ℕ))))*h25
    have h31 : y2 ≤ y3 := by linear_combination h30 + h21 - ey3
    exact h31

/-- predictor stays between transport endpoints -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((n 1) - (s 0)) * (((n 1) - (s 0)) - (u 0))) ≤ (0:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 5 rfl rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 5) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 26) (g.valR s u 27) _ _ _ (0:ℝ) (Graph.row wf s u 2 13 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 4 15 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 16 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 17 (.ite .gt 14 15 16 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 17 (.ite .gt 14 15 16 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 18 (.bin .sub 16 17) rfl rfl) (Graph.row wf s u 8 19 (.una .sqrt 13) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 21 (.bin .sub 16 20) rfl rfl) (Graph.row wf s u 15 26 (.bin .mul 5 21) rfl rfl) (Graph.row wf s u 16 27 (.bin .add 0 26) rfl rfl) rfl rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.branch [.fwd 11 35] (17) (.leaf [.back 14, .fwd 17 2, .fwd 20 21]) (.leaf [.back 14, .fwd 14 1, .fwd 17 2, .fwd 20 21]))
def gStep : StepCert := ⟨100, gPlan, [(0, 329213, 61), (1, 524289, 67), (2, 786433, 55), (3, 91397, 65), (4, 102555, 65)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0)], [(6, 3, 33)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(329213, 61), (524289, 67), (786433, 55), (91397, 65), (102555, 65)], [(6, 3, 33)], 1, [(329213, 61), (524289, 67), (786433, 55), (91397, 65), (102555, 65)], [(6, 3, 33)]⟩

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
def stepSource : Source := ⟨5, 6, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .bin .mul 4 6,
    .bin .mul 5 7,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 8 9,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 10 11 12 11,
    .bin .sub 12 13,
    .una .sqrt 9,
    .bin .mul 14 15,
    .bin .sub 12 16,
    .una .rcp 17,
    .bin .mul 9 18,
    .bin .mul 14 19,
    .bin .sub 12 20,
    .bin .mul 1 17,
    .bin .add 0 22,
    .bin .mul 1 21,
    .bin .sub 12 21,
    .bin .mul 3 25,
    .bin .add 24 26,
    .bin .add 0 27,
    .bin .sub 18 12,
    .bin .sub 2 23,
    .bin .mul 29 30,
    .bin .add 28 31,
    .bin .mul 4 17,
    .bin .mul 5 33,
    .bin .mul 4 21,
    .bin .mul 4 25,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x40f0000000000000 (65536) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x4030000000000000 (16) 1],
  [32, 23, 34, 35, 36], [⟨.ge, 0, 37⟩, ⟨.le, 0, 38⟩, ⟨.ge, 1, 37⟩, ⟨.le, 1, 38⟩, ⟨.ge, 2, 37⟩, ⟨.le, 2, 38⟩, ⟨.ge, 3, 37⟩, ⟨.le, 3, 38⟩, ⟨.ge, 4, 11⟩, ⟨.le, 4, 12⟩, ⟨.ge, 5, 11⟩, ⟨.le, 5, 39⟩, ⟨.ge, 6, 40⟩, ⟨.le, 6, 41⟩]⟩
def stepIds : List Nat := [0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
