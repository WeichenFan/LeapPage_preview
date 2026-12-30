import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨12, 1, [
    .lit 0x0000000000000000 (0) 1,
    .una .abs 0,
    .bin .add 6 14,
    .una .abs 1,
    .bin .add 7 16,
    .bin .add 15 17,
    .una .abs 2,
    .bin .add 8 19,
    .bin .add 18 20,
    .una .abs 3,
    .bin .add 9 22,
    .bin .add 21 23,
    .una .abs 4,
    .bin .add 10 25,
    .bin .add 24 26,
    .una .abs 5,
    .bin .add 11 28,
    .bin .add 27 29,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 30 31,
    .una .rcp 12,
    .bin .mul 32 33,
    .una .neg 34,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [13, 35, 35, 13, 35, 35, 34, 34, 34, 34, 34, 34], [⟨.ge, 0, 36⟩, ⟨.le, 0, 37⟩, ⟨.ge, 1, 36⟩, ⟨.le, 1, 37⟩, ⟨.ge, 2, 36⟩, ⟨.le, 2, 37⟩, ⟨.ge, 3, 36⟩, ⟨.le, 3, 37⟩, ⟨.ge, 4, 36⟩, ⟨.le, 4, 37⟩, ⟨.ge, 5, 36⟩, ⟨.le, 5, 37⟩, ⟨.ge, 6, 13⟩, ⟨.le, 6, 37⟩, ⟨.ge, 7, 13⟩, ⟨.le, 7, 37⟩, ⟨.ge, 8, 13⟩, ⟨.le, 8, 37⟩, ⟨.ge, 9, 13⟩, ⟨.le, 9, 37⟩, ⟨.ge, 10, 13⟩, ⟨.le, 10, 37⟩, ⟨.ge, 11, 13⟩, ⟨.le, 11, 37⟩, ⟨.ge, 12, 38⟩, ⟨.le, 12, 37⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 134, 200, 47, [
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
    .madw 7 1 96 5,
    .ldF 186 7 0,
    .ldF 188 7 8,
    .ldF 185 7 16,
    .ldF 191 7 24,
    .ldF 183 7 32,
    .ldF 182 7 40,
    .ldF 194 7 48,
    .ldF 180 7 56,
    .ldF 179 7 64,
    .ldF 178 7 72,
    .ldF 177 7 80,
    .ldF 176 7 88,
    .cvta 21 2,
    .madw 23 1 8 21,
    .ldF 52 23 0,
    .una .rcp 53 52,
    .immF 56 4602678819172646912,
    .bit .ge 15 52 56,
    .imm32 133 1,
    .and32 16 133 15,
    .immF 58 4620693217682128896,
    .bit .le 19 52 58,
    .and32 20 16 19,
    .setpK .lt 2 8 1,
    .movF 189 186], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 133 1,
    .imm32 131 0,
    .movF 181 194,
    .movF 189 191,
    .movF 187 188], .next⟩,
  ⟨some 3, true, [
    .and32 26 133 20,
    .una .abs 59 186,
    .bin .add 61 181 59,
    .una .abs 64 187,
    .bin .add 66 180 64,
    .bin .add 69 61 66,
    .una .abs 72 185,
    .bin .add 74 179 72,
    .bin .add 77 69 74,
    .una .abs 80 189,
    .bin .add 82 178 80,
    .bin .add 85 77 82,
    .una .abs 88 183,
    .bin .add 90 177 88,
    .bin .add 93 85 90,
    .una .abs 96 182,
    .bin .add 98 176 96,
    .bin .add 101 93 98,
    .immF 106 4611686018427387904,
    .bin .mul 104 101 106,
    .bin .mul 194 104 53,
    .una .neg 188 194,
    .immF 133 13844065254536904704,
    .bit .ge 29 186 133,
    .and32 30 26 29,
    .immF 159 4620693217682128896,
    .bit .le 33 186 159,
    .and32 34 30 33,
    .bit .ge 37 187 133,
    .and32 38 34 37,
    .bit .le 41 187 159,
    .and32 42 38 41,
    .bit .ge 45 185 133,
    .and32 46 42 45,
    .bit .le 49 185 159,
    .and32 50 46 49,
    .bit .ge 53 189 133,
    .and32 54 50 53,
    .bit .le 57 189 159,
    .and32 58 54 57,
    .bit .ge 61 183 133,
    .and32 62 58 61,
    .bit .le 65 183 159,
    .and32 66 62 65,
    .bit .ge 69 182 133,
    .and32 70 66 69,
    .bit .le 73 182 159,
    .and32 74 70 73,
    .immF 189 0,
    .bit .ge 77 181 189,
    .and32 78 74 77,
    .bit .le 81 181 159,
    .and32 82 78 81,
    .bit .ge 85 180 189,
    .and32 86 82 85,
    .bit .le 89 180 159,
    .and32 90 86 89,
    .bit .ge 93 179 189,
    .and32 94 90 93,
    .bit .le 97 179 159,
    .and32 98 94 97,
    .bit .ge 101 178 189,
    .and32 102 98 101,
    .bit .le 105 178 159,
    .and32 106 102 105,
    .bit .ge 109 177 189,
    .and32 110 106 109,
    .bit .le 113 177 159,
    .and32 114 110 113,
    .bit .ge 117 176 189,
    .and32 118 114 117,
    .bit .le 121 176 159,
    .and32 133 118 121,
    .add32 131 131 1,
    .setpR .lt 3 131 8,
    .movF 176 194,
    .movF 177 194,
    .movF 178 194,
    .movF 179 194,
    .movF 180 194,
    .movF 181 194,
    .movF 182 188,
    .movF 183 188,
    .movF 185 188,
    .movF 186 189,
    .movF 187 188,
    .movF 191 189], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 26 3,
    .madw 28 1 96 26,
    .cvta 30 4,
    .madw 32 1 4 30,
    .stF 28 0 189,
    .stF 28 8 188,
    .stF 28 16 185,
    .stF 28 24 191,
    .stF 28 32 183,
    .stF 28 40 182,
    .stF 28 48 194,
    .stF 28 56 180,
    .stF 28 64 179,
    .stF 28 72 178,
    .stF 28 80 177,
    .stF 28 88 176,
    .st32 32 0 133], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[12, 13, 31, 33, 36, 37, 38],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 12, 33, 0, 24, 0, 0, 0, 25, 0, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 0, 32, 34, 35, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(186, (.val 0)), (181, (.val 6)), (187, (.val 1)), (180, (.val 7)), (185, (.val 2)), (179, (.val 8)), (189, (.val 3)), (178, (.val 9)), (183, (.val 4)), (177, (.val 10)), (182, (.val 5)), (176, (.val 11)), (53, (.val 33))], [(133, (.flg true 0)), (20, (.flg false 50331648)), (131, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(189, (.val 0)), (188, (.val 1)), (185, (.val 2)), (191, (.val 3)), (183, (.val 4)), (182, (.val 5)), (194, (.val 6)), (180, (.val 7)), (179, (.val 8)), (178, (.val 9)), (177, (.val 10)), (176, (.val 11))], [(1, .env), (133, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u0 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x38 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 : ℝ)
    (ex14 : x14 = |s0|)
    (ex15 : x15 = (s6 + x14))
    (ex16 : x16 = |s1|)
    (ex17 : x17 = (s7 + x16))
    (ex18 : x18 = (x15 + x17))
    (ex19 : x19 = |s2|)
    (ex20 : x20 = (s8 + x19))
    (ex21 : x21 = (x18 + x20))
    (ex22 : x22 = |s3|)
    (ex23 : x23 = (s9 + x22))
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = |s4|)
    (ex26 : x26 = (s10 + x25))
    (ex27 : x27 = (x24 + x26))
    (ex28 : x28 = |s5|)
    (ex29 : x29 = (s11 + x28))
    (ex30 : x30 = (x27 + x29))
    (ex31 : x31 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex32 : x32 = (x30 * x31))
    (ex33 : x33 = u0⁻¹)
    (ex34 : x34 = (x32 * x33))
    (ex38 : x38 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g24 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x34 * u0))
    (ey1 : y1 = |s0|)
    (ey2 : y2 = |s1|)
    (ey3 : y3 = |s2|)
    (ey4 : y4 = |s3|)
    (ey5 : y5 = |s4|)
    (ey6 : y6 = |s5|)
    (ey7 : y7 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey8 : y8 = (y1 + y2))
    (ey9 : y9 = (y3 + y8))
    (ey10 : y10 = (y4 + y9))
    (ey11 : y11 = (y5 + y10))
    (ey12 : y12 = (y6 + y11))
    (ey13 : y13 = (y7 * y12))
    (ey14 : y14 = (s6 + s7))
    (ey15 : y15 = (s8 + y14))
    (ey16 : y16 = (s9 + y15))
    (ey17 : y17 = (s10 + y16))
    (ey18 : y18 = (s11 + y17))
    (ey19 : y19 = (y7 * y18))
    (ey20 : y20 = (y13 + y19))
    : y0 = y20 := by
  have h24 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
  have h30 : x18 = s6 + s7 + x14 + x16 := by linear_combination ex18 + ex15 + ex17
  have h33 : x21 = s6 + s7 + s8 + x14 + x16 + x19 := by linear_combination ex21 + h30 + ex20
  have h36 : x24 = s6 + s7 + s8 + s9 + x14 + x16 + x19 + x22 := by linear_combination ex24 + h33 + ex23
  have h39 : x27 = s10 + s6 + s7 + s8 + s9 + x14 + x16 + x19 + x22 + x25 := by linear_combination ex27 + h36 + ex26
  have h42 : x30 = s10 + s11 + s6 + s7 + s8 + s9 + x14 + x16 + x19 + x22 + x25 + x28 := by linear_combination ex30 + h39 + ex29
  have h43 : x32 = 2*s10 + 2*s11 + 2*s6 + 2*s7 + 2*s8 + 2*s9 + 2*x14 + 2*x16 + 2*x19 + 2*x22 + 2*x25 + 2*x28 := by linear_combination ex32 + (x31)*h42 + (s10 + s11 + s6 + s7 + s8 + s9 + x14 + x16 + x19 + x22 + x25 + x28)*ex31
  have h44 : x34 = 2*s10*x33 + 2*s11*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 + 2*x14*x33 + 2*x16*x33 + 2*x19*x33 + 2*x22*x33 + 2*x25*x33 + 2*x28*x33 := by linear_combination ex34 + (x33)*h43
  have h45 : y1 = x14 := ey1.trans ((congrArg abs (rfl : s0 = s0)).trans ex14.symm)
  have h46 : y2 = x16 := ey2.trans ((congrArg abs (rfl : s1 = s1)).trans ex16.symm)
  have h47 : y8 = x14 + x16 := by linear_combination ey8 + h45 + h46
  have h48 : y3 = x19 := ey3.trans ((congrArg abs (rfl : s2 = s2)).trans ex19.symm)
  have h49 : y9 = x14 + x16 + x19 := by linear_combination ey9 + h48 + h47
  have h50 : y4 = x22 := ey4.trans ((congrArg abs (rfl : s3 = s3)).trans ex22.symm)
  have h51 : y10 = x14 + x16 + x19 + x22 := by linear_combination ey10 + h50 + h49
  have h52 : y5 = x25 := ey5.trans ((congrArg abs (rfl : s4 = s4)).trans ex25.symm)
  have h53 : y11 = x14 + x16 + x19 + x22 + x25 := by linear_combination ey11 + h52 + h51
  have h54 : y6 = x28 := ey6.trans ((congrArg abs (rfl : s5 = s5)).trans ex28.symm)
  have h55 : y12 = x14 + x16 + x19 + x22 + x25 + x28 := by linear_combination ey12 + h54 + h53
  have h56 : y13 = 2*x14 + 2*x16 + 2*x19 + 2*x22 + 2*x25 + 2*x28 := by linear_combination ey13 + (y12)*ey7 + (2)*h55
  have h57 : y15 = s6 + s7 + s8 := by linear_combination ey15 + ey14
  have h58 : y16 = s6 + s7 + s8 + s9 := by linear_combination ey16 + h57
  have h59 : y17 = s10 + s6 + s7 + s8 + s9 := by linear_combination ey17 + h58
  have h60 : y18 = s10 + s11 + s6 + s7 + s8 + s9 := by linear_combination ey18 + h59
  have h61 : y19 = 2*s10 + 2*s11 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ey19 + (y18)*ey7 + (2)*h60
  have h62 : y0 = 2*s10*u0*x33 + 2*s11*u0*x33 + 2*s6*u0*x33 + 2*s7*u0*x33 + 2*s8*u0*x33 + 2*s9*u0*x33 + 2*u0*x14*x33 + 2*u0*x16*x33 + 2*u0*x19*x33 + 2*u0*x22*x33 + 2*u0*x25*x33 + 2*u0*x28*x33 := by linear_combination ey0 + (u0)*h44
  have h63 : y20 = 2*s10 + 2*s11 + 2*s6 + 2*s7 + 2*s8 + 2*s9 + 2*x14 + 2*x16 + 2*x19 + 2*x22 + 2*x25 + 2*x28 := by linear_combination ey20 + h56 + h61
  have h64 : (0:ℝ) < u0 := by linear_combination h24
  have h65 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h64.ne')
  have h66 : 1 - u0*x33 = 0 := zero_of_mul (pow_pos h64 1).ne' (by linear_combination ((-u0)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ)))*h65)
  have h67 : -2*s10 + 2*s10*u0*x33 - 2*s11 + 2*s11*u0*x33 - 2*s6 + 2*s6*u0*x33 - 2*s7 + 2*s7*u0*x33 - 2*s8 + 2*s8*u0*x33 - 2*s9 + 2*s9*u0*x33 + 2*u0*x14*x33 + 2*u0*x16*x33 + 2*u0*x19*x33 + 2*u0*x22*x33 + 2*u0*x25*x33 + 2*u0*x28*x33 - 2*x14 - 2*x16 - 2*x19 - 2*x22 - 2*x25 - 2*x28 = 0 := by linear_combination (-2*s10 - 2*s11 - 2*s6 - 2*s7 - 2*s8 - 2*s9 - 2*x14 - 2*x16 - 2*x19 - 2*x22 - 2*x25 - 2*x28)*h66
  have h68 : y0 = y20 := by linear_combination h62 - h63 + h67
  exact h68

/-- joint radius balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 6) * (u 0)) = (((2:ℝ) * (|(s 5)| + (|(s 4)| + (|(s 3)| + (|(s 2)| + (|(s 0)| + |(s 1)|)))))) + ((2:ℝ) * ((s 11) + ((s 10) + ((s 9) + ((s 8) + ((s 6) + (s 7))))))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 7 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 38) _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 1 14 (.una .abs 0) rfl rfl) (Graph.row wf s u 2 15 (.bin .add 6 14) rfl rfl) (Graph.row wf s u 3 16 (.una .abs 1) rfl rfl) (Graph.row wf s u 4 17 (.bin .add 7 16) rfl rfl) (Graph.row wf s u 5 18 (.bin .add 15 17) rfl rfl) (Graph.row wf s u 6 19 (.una .abs 2) rfl rfl) (Graph.row wf s u 7 20 (.bin .add 8 19) rfl rfl) (Graph.row wf s u 8 21 (.bin .add 18 20) rfl rfl) (Graph.row wf s u 9 22 (.una .abs 3) rfl rfl) (Graph.row wf s u 10 23 (.bin .add 9 22) rfl rfl) (Graph.row wf s u 11 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 12 25 (.una .abs 4) rfl rfl) (Graph.row wf s u 13 26 (.bin .add 10 25) rfl rfl) (Graph.row wf s u 14 27 (.bin .add 24 26) rfl rfl) (Graph.row wf s u 15 28 (.una .abs 5) rfl rfl) (Graph.row wf s u 16 29 (.bin .add 11 28) rfl rfl) (Graph.row wf s u 17 30 (.bin .add 27 29) rfl rfl) (Graph.row wf s u 18 31 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 19 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 20 33 (.una .rcp 12) rfl rfl) (Graph.row wf s u 21 34 (.bin .mul 32 33) rfl rfl) (Graph.row wf s u 25 38 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 24 ⟨.ge, 12, 38⟩ rfl) rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u0 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x38 y0 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = |s0|)
    (ex15 : x15 = (s6 + x14))
    (ex16 : x16 = |s1|)
    (ex17 : x17 = (s7 + x16))
    (ex18 : x18 = (x15 + x17))
    (ex19 : x19 = |s2|)
    (ex20 : x20 = (s8 + x19))
    (ex21 : x21 = (x18 + x20))
    (ex22 : x22 = |s3|)
    (ex23 : x23 = (s9 + x22))
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = |s4|)
    (ex26 : x26 = (s10 + x25))
    (ex27 : x27 = (x24 + x26))
    (ex28 : x28 = |s5|)
    (ex29 : x29 = (s11 + x28))
    (ex30 : x30 = (x27 + x29))
    (ex31 : x31 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex32 : x32 = (x30 * x31))
    (ex33 : x33 = u0⁻¹)
    (ex34 : x34 = (x32 * x33))
    (ex38 : x38 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g12 : x13 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g14 : x13 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (g16 : x13 ≤ s8 + ((0:ℕ):ℝ)/2^0)
    (g18 : x13 ≤ s9 + ((0:ℕ):ℝ)/2^0)
    (g20 : x13 ≤ s10 + ((0:ℕ):ℝ)/2^0)
    (g22 : x13 ≤ s11 + ((0:ℕ):ℝ)/2^0)
    (g24 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x34 := by
  have h12 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
  have h14 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
  have h16 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
  have h18 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
  have h20 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
  have h22 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
  have h24 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
  have h30 : x18 = s6 + s7 + x14 + x16 := by linear_combination ex18 + ex15 + ex17
  have h33 : x21 = s6 + s7 + s8 + x14 + x16 + x19 := by linear_combination ex21 + h30 + ex20
  have h36 : x24 = s6 + s7 + s8 + s9 + x14 + x16 + x19 + x22 := by linear_combination ex24 + h33 + ex23
  have h39 : x27 = s10 + s6 + s7 + s8 + s9 + x14 + x16 + x19 + x22 + x25 := by linear_combination ex27 + h36 + ex26
  have h42 : x30 = s10 + s11 + s6 + s7 + s8 + s9 + x14 + x16 + x19 + x22 + x25 + x28 := by linear_combination ex30 + h39 + ex29
  have h43 : x32 = 2*s10 + 2*s11 + 2*s6 + 2*s7 + 2*s8 + 2*s9 + 2*x14 + 2*x16 + 2*x19 + 2*x22 + 2*x25 + 2*x28 := by linear_combination ex32 + (x31)*h42 + (s10 + s11 + s6 + s7 + s8 + s9 + x14 + x16 + x19 + x22 + x25 + x28)*ex31
  have h44 : x34 = 2*s10*x33 + 2*s11*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 + 2*x14*x33 + 2*x16*x33 + 2*x19*x33 + 2*x22*x33 + 2*x25*x33 + 2*x28*x33 := by linear_combination ex34 + (x33)*h43
  have h45 : (0:ℝ) < u0 := by linear_combination h24
  have h46 : (0:ℝ) < x33 := rcp_pos ex33 h45
  have h47 : (0:ℝ) ≤ x14 := (abs_nonneg _).trans_eq ex14.symm
  have h48 : (0:ℝ) ≤ x16 := (abs_nonneg _).trans_eq ex16.symm
  have h49 : (0:ℝ) ≤ x19 := (abs_nonneg _).trans_eq ex19.symm
  have h50 : (0:ℝ) ≤ x22 := (abs_nonneg _).trans_eq ex22.symm
  have h51 : (0:ℝ) ≤ x25 := (abs_nonneg _).trans_eq ex25.symm
  have h52 : (0:ℝ) ≤ x28 := (abs_nonneg _).trans_eq ex28.symm
  have h53 : (0:ℝ) ≤ 2*s10*x33 + 2*s11*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 + 2*x14*x33 + 2*x16*x33 + 2*x19*x33 + 2*x22*x33 + 2*x25*x33 + 2*x28*x33 := by linear_combination 2*(mul_nonneg h12 h46.le) + 2*(mul_nonneg h47 h46.le) + 2*(mul_nonneg h14 h46.le) + 2*(mul_nonneg h48 h46.le) + 2*(mul_nonneg h16 h46.le) + 2*(mul_nonneg h49 h46.le) + 2*(mul_nonneg h18 h46.le) + 2*(mul_nonneg h50 h46.le) + 2*(mul_nonneg h20 h46.le) + 2*(mul_nonneg h51 h46.le) + 2*(mul_nonneg h22 h46.le) + 2*(mul_nonneg h52 h46.le)
  have h54 : y0 ≤ x34 := by linear_combination h53 + ey0 - h44
  exact h54

/-- nonnegative radius -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 6)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 38) (0:ℝ) (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 14 (.una .abs 0) rfl rfl) (Graph.row wf s u 2 15 (.bin .add 6 14) rfl rfl) (Graph.row wf s u 3 16 (.una .abs 1) rfl rfl) (Graph.row wf s u 4 17 (.bin .add 7 16) rfl rfl) (Graph.row wf s u 5 18 (.bin .add 15 17) rfl rfl) (Graph.row wf s u 6 19 (.una .abs 2) rfl rfl) (Graph.row wf s u 7 20 (.bin .add 8 19) rfl rfl) (Graph.row wf s u 8 21 (.bin .add 18 20) rfl rfl) (Graph.row wf s u 9 22 (.una .abs 3) rfl rfl) (Graph.row wf s u 10 23 (.bin .add 9 22) rfl rfl) (Graph.row wf s u 11 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 12 25 (.una .abs 4) rfl rfl) (Graph.row wf s u 13 26 (.bin .add 10 25) rfl rfl) (Graph.row wf s u 14 27 (.bin .add 24 26) rfl rfl) (Graph.row wf s u 15 28 (.una .abs 5) rfl rfl) (Graph.row wf s u 16 29 (.bin .add 11 28) rfl rfl) (Graph.row wf s u 17 30 (.bin .add 27 29) rfl rfl) (Graph.row wf s u 18 31 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 19 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 20 33 (.una .rcp 12) rfl rfl) (Graph.row wf s u 21 34 (.bin .mul 32 33) rfl rfl) (Graph.row wf s u 25 38 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 12 ⟨.ge, 6, 13⟩ rfl) (h.get 14 ⟨.ge, 7, 13⟩ rfl) (h.get 16 ⟨.ge, 8, 13⟩ rfl) (h.get 18 ⟨.ge, 9, 13⟩ rfl) (h.get 20 ⟨.ge, 10, 13⟩ rfl) (h.get 22 ⟨.ge, 11, 13⟩ rfl) (h.get 24 ⟨.ge, 12, 38⟩ rfl) (by norm_num)

theorem core2 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u0 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x36 x37 x38 y0 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = |s0|)
    (ex15 : x15 = (s6 + x14))
    (ex16 : x16 = |s1|)
    (ex17 : x17 = (s7 + x16))
    (ex18 : x18 = (x15 + x17))
    (ex19 : x19 = |s2|)
    (ex20 : x20 = (s8 + x19))
    (ex21 : x21 = (x18 + x20))
    (ex22 : x22 = |s3|)
    (ex23 : x23 = (s9 + x22))
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = |s4|)
    (ex26 : x26 = (s10 + x25))
    (ex27 : x27 = (x24 + x26))
    (ex28 : x28 = |s5|)
    (ex29 : x29 = (s11 + x28))
    (ex30 : x30 = (x27 + x29))
    (ex31 : x31 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex32 : x32 = (x30 * x31))
    (ex33 : x33 = u0⁻¹)
    (ex34 : x34 = (x32 * x33))
    (ex36 : x36 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex37 : x37 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x36 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g2 : x36 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g3 : s1 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g4 : x36 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g6 : x36 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g8 : x36 ≤ s4 + ((0:ℕ):ℝ)/2^0)
    (g9 : s4 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g10 : x36 ≤ s5 + ((0:ℕ):ℝ)/2^0)
    (g11 : s5 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g12 : x13 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g13 : s6 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g14 : x13 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (g15 : s7 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g16 : x13 ≤ s8 + ((0:ℕ):ℝ)/2^0)
    (g17 : s8 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g18 : x13 ≤ s9 + ((0:ℕ):ℝ)/2^0)
    (g19 : s9 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g20 : x13 ≤ s10 + ((0:ℕ):ℝ)/2^0)
    (g21 : s10 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g22 : x13 ≤ s11 + ((0:ℕ):ℝ)/2^0)
    (g23 : s11 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (g24 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((384:ℤ):ℝ)/((1:ℕ):ℝ))
    : x34 ≤ y0 := by
  rcases lt_or_ge s5 0 with c0 | c0
  · rcases lt_or_ge s4 0 with c1 | c1
    · rcases lt_or_ge s3 0 with c2 | c2
      · rcases lt_or_ge s2 0 with c3 | c3
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 - s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 - s1 + s10 - s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 - s1 + s10 + s11 - s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 - s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 - s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 - s1 + s10 - s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 - s1 + s10 + s11 - s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 - s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 + s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 + s1 + s10 - s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 + s1 + s10 + s11 - s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 - s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 + s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 + s1 + s10 - s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 + s1 + s10 + s11 - s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 - s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 - s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 - s1 + s10 + s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 - s1 + s10 + s11 + s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 + s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 - s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 - s1 + s10 + s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 - s1 + s10 + s11 + s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 + s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 + s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 + s1 + s10 + s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 + s1 + s10 + s11 + s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 + s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 + s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 + s1 + s10 + s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 + s1 + s10 + s11 + s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 + s2 - s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
      · rcases lt_or_ge s2 0 with c3 | c3
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 - s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 - s1 + s10 - s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 - s1 + s10 + s11 - s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 - s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 - s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 - s1 + s10 - s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 - s1 + s10 + s11 - s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 - s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 + s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 + s1 + s10 - s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 + s1 + s10 + s11 - s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 - s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 + s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 + s1 + s10 - s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 + s1 + s10 + s11 - s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 - s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 - s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 - s1 + s10 + s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 - s1 + s10 + s11 + s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 + s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 - s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 - s1 + s10 + s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 - s1 + s10 + s11 + s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 + s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 + s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 + s1 + s10 + s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 + s1 + s10 + s11 + s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 + s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 + s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 + s1 + s10 + s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 + s1 + s10 + s11 + s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 + s2 + s3 - s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
    · rcases lt_or_ge s3 0 with c2 | c2
      · rcases lt_or_ge s2 0 with c3 | c3
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 - s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 - s1 + s10 - s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 - s1 + s10 + s11 - s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 - s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 - s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 - s1 + s10 - s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 - s1 + s10 + s11 - s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 - s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 + s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 + s1 + s10 - s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 + s1 + s10 + s11 - s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 - s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 + s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 + s1 + s10 - s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 + s1 + s10 + s11 - s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 - s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 - s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 - s1 + s10 + s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 - s1 + s10 + s11 + s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 + s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 - s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 - s1 + s10 + s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 - s1 + s10 + s11 + s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 + s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 + s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 + s1 + s10 + s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 + s1 + s10 + s11 + s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 + s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 + s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 + s1 + s10 + s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 + s1 + s10 + s11 + s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 + s2 - s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
      · rcases lt_or_ge s2 0 with c3 | c3
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 - s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 - s1 + s10 - s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 - s1 + s10 + s11 - s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 - s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 - s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 - s1 + s10 - s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 - s1 + s10 + s11 - s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 - s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 + s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 + s1 + s10 - s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 + s1 + s10 + s11 - s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 - s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 + s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 + s1 + s10 - s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 + s1 + s10 + s11 - s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 - s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 - s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 - s1 + s10 + s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 - s1 + s10 + s11 + s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 + s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 - s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 - s1 + s10 + s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 - s1 + s10 + s11 + s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 + s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 + s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 + s1 + s10 + s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = -s0 + s1 + s10 + s11 + s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 + s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) < -s5 := by linear_combination c0
              have h16 : (0:ℝ) ≤ 8 + s5 := by linear_combination g10 - ex36
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 + s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 + s1 + s10 + s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 - s5 := by linear_combination ex29 + (abs_no ex28 c0.le)
              have h42 : x30 = s0 + s1 + s10 + s11 + s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 + s2 + s3 + s4 - s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h16) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15.le h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
  · rcases lt_or_ge s4 0 with c1 | c1
    · rcases lt_or_ge s3 0 with c2 | c2
      · rcases lt_or_ge s2 0 with c3 | c3
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 - s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 - s1 + s10 - s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 - s1 + s10 + s11 - s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 - s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 - s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 - s1 + s10 - s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 - s1 + s10 + s11 - s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 - s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 + s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 + s1 + s10 - s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 + s1 + s10 + s11 - s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 - s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 + s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 + s1 + s10 - s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 + s1 + s10 + s11 - s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 - s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 - s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 - s1 + s10 + s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 - s1 + s10 + s11 + s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 + s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 - s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 - s1 + s10 + s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 - s1 + s10 + s11 + s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 + s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 + s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 + s1 + s10 + s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 + s1 + s10 + s11 + s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 + s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 + s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 + s1 + s10 + s2 - s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 + s1 + s10 + s11 + s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 + s2 - s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
      · rcases lt_or_ge s2 0 with c3 | c3
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 - s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 - s1 + s10 - s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 - s1 + s10 + s11 - s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 - s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 - s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 - s1 + s10 - s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 - s1 + s10 + s11 - s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 - s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 + s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 + s1 + s10 - s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 + s1 + s10 + s11 - s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 - s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 + s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 + s1 + s10 - s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 + s1 + s10 + s11 - s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 - s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 - s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 - s1 + s10 + s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 - s1 + s10 + s11 + s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 + s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 - s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 - s1 + s10 + s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 - s1 + s10 + s11 + s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 + s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 + s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = -s0 + s1 + s10 + s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 + s1 + s10 + s11 + s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 + s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) < -s4 := by linear_combination c1
              have h13 : (0:ℝ) ≤ 8 + s4 := by linear_combination g8 - ex36
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 + s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 - s4 := by linear_combination ex26 + (abs_no ex25 c1.le)
              have h40 : x27 = s0 + s1 + s10 + s2 + s3 - s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 + s1 + s10 + s11 + s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 - 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 + s2 + s3 - s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h13) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12.le h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 + 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
    · rcases lt_or_ge s3 0 with c2 | c2
      · rcases lt_or_ge s2 0 with c3 | c3
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 - s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 - s1 + s10 - s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 - s1 + s10 + s11 - s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 - s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 - s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 - s1 + s10 - s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 - s1 + s10 + s11 - s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 - s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 + s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 + s1 + s10 - s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 + s1 + s10 + s11 - s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 - s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 + s1 - s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 + s1 + s10 - s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 + s1 + s10 + s11 - s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 - 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 - s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 - s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 - s1 + s10 + s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 - s1 + s10 + s11 + s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 + s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 - s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 - s1 + s10 + s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 - s1 + s10 + s11 + s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 + s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = -s0 + s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 + s1 + s10 + s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 + s1 + s10 + s11 + s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 + s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) < -s3 := by linear_combination c2
              have h10 : (0:ℝ) ≤ 8 + s3 := by linear_combination g6 - ex36
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = -s3 + s9 := by linear_combination ex23 + (abs_no ex22 c2.le)
              have h38 : x24 = s0 + s1 + s2 - s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 + s1 + s10 + s2 - s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 + s1 + s10 + s11 + s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 - 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 + s2 - s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 - 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h10) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9.le h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 + 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 + 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
      · rcases lt_or_ge s2 0 with c3 | c3
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 - s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 - s1 + s10 - s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 - s1 + s10 + s11 - s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 - s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 - s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 - s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 - s1 + s10 - s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 - s1 + s10 + s11 - s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 - s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = -s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 + s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 + s1 + s10 - s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 + s1 + s10 + s11 - s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 - s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) < -s2 := by linear_combination c3
              have h7 : (0:ℝ) ≤ 8 + s2 := by linear_combination g4 - ex36
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = -s2 + s8 := by linear_combination ex20 + (abs_no ex19 c3.le)
              have h36 : x21 = s0 + s1 - s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 + s1 - s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 + s1 + s10 - s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 + s1 + s10 + s11 - s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 - 2*s2 + 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 - s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 - 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h7) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6.le h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 + 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 + 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
        · rcases lt_or_ge s1 0 with c4 | c4
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = -s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 - s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 - s1 + s10 + s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 - s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 - s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) < -s1 := by linear_combination c4
              have h4 : (0:ℝ) ≤ 8 + s1 := by linear_combination g2 - ex36
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = -s1 + s7 := by linear_combination ex17 + (abs_no ex16 c4.le)
              have h34 : x18 = s0 - s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 - s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 - s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 - s1 + s10 + s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 - s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 - 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 - s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 - 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h4) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3.le h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 + 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 + 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
          · rcases lt_or_ge s0 0 with c5 | c5
            · have h0 : (0:ℝ) < -s0 := by linear_combination c5
              have h1 : (0:ℝ) ≤ 8 + s0 := by linear_combination g0 - ex36
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = -s0 + s6 := by linear_combination ex15 + (abs_no ex14 c5.le)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = -s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = -s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = -s0 + s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = -s0 + s1 + s10 + s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = -s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = -2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (-s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = -2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ 2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h1) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0.le h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 + 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50
            · have h0 : (0:ℝ) ≤ s0 := by linear_combination c5
              have h2 : (0:ℝ) ≤ 8 - s0 := by linear_combination g1 + ex37
              have h3 : (0:ℝ) ≤ s1 := by linear_combination c4
              have h5 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex37
              have h6 : (0:ℝ) ≤ s2 := by linear_combination c3
              have h8 : (0:ℝ) ≤ 8 - s2 := by linear_combination g5 + ex37
              have h9 : (0:ℝ) ≤ s3 := by linear_combination c2
              have h11 : (0:ℝ) ≤ 8 - s3 := by linear_combination g7 + ex37
              have h12 : (0:ℝ) ≤ s4 := by linear_combination c1
              have h14 : (0:ℝ) ≤ 8 - s4 := by linear_combination g9 + ex37
              have h15 : (0:ℝ) ≤ s5 := by linear_combination c0
              have h17 : (0:ℝ) ≤ 8 - s5 := by linear_combination g11 + ex37
              have h18 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
              have h19 : (0:ℝ) ≤ 8 - s6 := by linear_combination g13 + ex37
              have h20 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
              have h21 : (0:ℝ) ≤ 8 - s7 := by linear_combination g15 + ex37
              have h22 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
              have h23 : (0:ℝ) ≤ 8 - s8 := by linear_combination g17 + ex37
              have h24 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
              have h25 : (0:ℝ) ≤ 8 - s9 := by linear_combination g19 + ex37
              have h26 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
              have h27 : (0:ℝ) ≤ 8 - s10 := by linear_combination g21 + ex37
              have h28 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
              have h29 : (0:ℝ) ≤ 8 - s11 := by linear_combination g23 + ex37
              have h30 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g24 - ex38
              have h32 : x15 = s0 + s6 := by linear_combination ex15 + (abs_yes ex14 c5)
              have h33 : x17 = s1 + s7 := by linear_combination ex17 + (abs_yes ex16 c4)
              have h34 : x18 = s0 + s1 + s6 + s7 := by linear_combination ex18 + h32 + h33
              have h35 : x20 = s2 + s8 := by linear_combination ex20 + (abs_yes ex19 c3)
              have h36 : x21 = s0 + s1 + s2 + s6 + s7 + s8 := by linear_combination ex21 + h34 + h35
              have h37 : x23 = s3 + s9 := by linear_combination ex23 + (abs_yes ex22 c2)
              have h38 : x24 = s0 + s1 + s2 + s3 + s6 + s7 + s8 + s9 := by linear_combination ex24 + h36 + h37
              have h39 : x26 = s10 + s4 := by linear_combination ex26 + (abs_yes ex25 c1)
              have h40 : x27 = s0 + s1 + s10 + s2 + s3 + s4 + s6 + s7 + s8 + s9 := by linear_combination ex27 + h38 + h39
              have h41 : x29 = s11 + s5 := by linear_combination ex29 + (abs_yes ex28 c0)
              have h42 : x30 = s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex30 + h40 + h41
              have h43 : x32 = 2*s0 + 2*s1 + 2*s10 + 2*s11 + 2*s2 + 2*s3 + 2*s4 + 2*s5 + 2*s6 + 2*s7 + 2*s8 + 2*s9 := by linear_combination ex32 + (x31)*h42 + (s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9)*ex31
              have h44 : x34 = 2*s0*x33 + 2*s1*x33 + 2*s10*x33 + 2*s11*x33 + 2*s2*x33 + 2*s3*x33 + 2*s4*x33 + 2*s5*x33 + 2*s6*x33 + 2*s7*x33 + 2*s8*x33 + 2*s9*x33 := by linear_combination ex34 + (x33)*h43
              have h45 : (0:ℝ) < u0 := by linear_combination h30
              have h47 : (u0)*x33 = 1 := by linear_combination (rcp_rel ex33 h45.ne')
              have h48 : (0:ℝ) ≤ -2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9 + 384*u0 := by linear_combination 4*(mul_nonneg h45.le h2) + 4*(mul_nonneg h45.le h5) + 4*(mul_nonneg h45.le h8) + 4*(mul_nonneg h45.le h11) + 4*(mul_nonneg h45.le h14) + 4*(mul_nonneg h45.le h17) + 4*(mul_nonneg h45.le h19) + 4*(mul_nonneg h45.le h21) + 4*(mul_nonneg h45.le h23) + 4*(mul_nonneg h45.le h25) + 4*(mul_nonneg h45.le h27) + 4*(mul_nonneg h45.le h29) + 4*(mul_nonneg h18 h30) + 4*(mul_nonneg h0 h30) + 4*(mul_nonneg h20 h30) + 4*(mul_nonneg h3 h30) + 4*(mul_nonneg h22 h30) + 4*(mul_nonneg h6 h30) + 4*(mul_nonneg h24 h30) + 4*(mul_nonneg h9 h30) + 4*(mul_nonneg h26 h30) + 4*(mul_nonneg h12 h30) + 4*(mul_nonneg h28 h30) + 4*(mul_nonneg h15 h30)
              have h49 : (0:ℝ) ≤ 384 - 2*s0*x33 - 2*s1*x33 - 2*s10*x33 - 2*s11*x33 - 2*s2*x33 - 2*s3*x33 - 2*s4*x33 - 2*s5*x33 - 2*s6*x33 - 2*s7*x33 - 2*s8*x33 - 2*s9*x33 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h48 + (-((-2*s0 - 2*s1 - 2*s10 - 2*s11 - 2*s2 - 2*s3 - 2*s4 - 2*s5 - 2*s6 - 2*s7 - 2*s8 - 2*s9)*(u0)^(0:ℕ)*(((u0)*x33)^(0:ℕ))))*h47)
              have h50 : x34 ≤ y0 := by linear_combination h49 + h44 - ey0
              exact h50

/-- uniform radius ceiling -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 6) ≤ (384:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (384:ℝ) (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 14 (.una .abs 0) rfl rfl) (Graph.row wf s u 2 15 (.bin .add 6 14) rfl rfl) (Graph.row wf s u 3 16 (.una .abs 1) rfl rfl) (Graph.row wf s u 4 17 (.bin .add 7 16) rfl rfl) (Graph.row wf s u 5 18 (.bin .add 15 17) rfl rfl) (Graph.row wf s u 6 19 (.una .abs 2) rfl rfl) (Graph.row wf s u 7 20 (.bin .add 8 19) rfl rfl) (Graph.row wf s u 8 21 (.bin .add 18 20) rfl rfl) (Graph.row wf s u 9 22 (.una .abs 3) rfl rfl) (Graph.row wf s u 10 23 (.bin .add 9 22) rfl rfl) (Graph.row wf s u 11 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 12 25 (.una .abs 4) rfl rfl) (Graph.row wf s u 13 26 (.bin .add 10 25) rfl rfl) (Graph.row wf s u 14 27 (.bin .add 24 26) rfl rfl) (Graph.row wf s u 15 28 (.una .abs 5) rfl rfl) (Graph.row wf s u 16 29 (.bin .add 11 28) rfl rfl) (Graph.row wf s u 17 30 (.bin .add 27 29) rfl rfl) (Graph.row wf s u 18 31 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 19 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 20 33 (.una .rcp 12) rfl rfl) (Graph.row wf s u 21 34 (.bin .mul 32 33) rfl rfl) (Graph.row wf s u 23 36 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (Graph.row wf s u 24 37 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 25 38 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 0 ⟨.ge, 0, 36⟩ rfl) (h.get 1 ⟨.le, 0, 37⟩ rfl) (h.get 2 ⟨.ge, 1, 36⟩ rfl) (h.get 3 ⟨.le, 1, 37⟩ rfl) (h.get 4 ⟨.ge, 2, 36⟩ rfl) (h.get 5 ⟨.le, 2, 37⟩ rfl) (h.get 6 ⟨.ge, 3, 36⟩ rfl) (h.get 7 ⟨.le, 3, 37⟩ rfl) (h.get 8 ⟨.ge, 4, 36⟩ rfl) (h.get 9 ⟨.le, 4, 37⟩ rfl) (h.get 10 ⟨.ge, 5, 36⟩ rfl) (h.get 11 ⟨.le, 5, 37⟩ rfl) (h.get 12 ⟨.ge, 6, 13⟩ rfl) (h.get 13 ⟨.le, 6, 37⟩ rfl) (h.get 14 ⟨.ge, 7, 13⟩ rfl) (h.get 15 ⟨.le, 7, 37⟩ rfl) (h.get 16 ⟨.ge, 8, 13⟩ rfl) (h.get 17 ⟨.le, 8, 37⟩ rfl) (h.get 18 ⟨.ge, 9, 13⟩ rfl) (h.get 19 ⟨.le, 9, 37⟩ rfl) (h.get 20 ⟨.ge, 10, 13⟩ rfl) (h.get 21 ⟨.le, 10, 37⟩ rfl) (h.get 22 ⟨.ge, 11, 13⟩ rfl) (h.get 23 ⟨.le, 11, 37⟩ rfl) (h.get 24 ⟨.ge, 12, 38⟩ rfl) (by norm_num)

theorem core3 (x13 x34 x35 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35 : x35 = (-x34))
    (ey0 : y0 = (x34 + x34))
    (ey1 : y1 = (x34 + y0))
    (ey2 : y2 = (x34 + y1))
    (ey3 : y3 = (x34 + y2))
    (ey4 : y4 = (x34 + y3))
    (ey5 : y5 = (x13 + x35))
    (ey6 : y6 = (x35 + y5))
    (ey7 : y7 = (x13 + y6))
    (ey8 : y8 = (x35 + y7))
    (ey9 : y9 = (x35 + y8))
    (ey10 : y10 = (y4 - y9))
    (ey11 : y11 = ((10:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey12 : y12 = (x34 * y11))
    : y10 = y12 := by
  norm_num at ex13 ey11
  linear_combination (-1) * ey12 + (-x34) * ey11 + ey10 + (-1) * ey9 + (-1) * ey8 + (-1) * ey7 + (-2) * ex13 + (-1) * ey6 + (-1) * ey5 + ey4 + ey3 + ey2 + ey1 + ey0 + (-4) * ex35

/-- total normal and tangent width -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 11) + ((n 10) + ((n 9) + ((n 8) + ((n 6) + (n 7)))))) - ((n 5) + ((n 4) + ((n 3) + ((n 2) + ((n 0) + (n 1))))))) = ((n 6) * (10:ℝ))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 13) (g.valR s u 34) (g.valR s u 35) _ _ _ _ _ _ _ _ _ _ _ (10:ℝ) _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 35 (.una .neg 34) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl

theorem core4 (s0 s6 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g12 : x13 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - s6))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s0|)
    (ey3 : y3 = (s6 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s0 0 with c0 | c0
  · have h0 : (0:ℝ) < -s0 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
    have h5 : (0:ℝ) ≤ -s0 + s6 := by linear_combination h0 + h3
    have h6 : y0 ≤ 0 := by linear_combination h5 + ey0
    have h7 : y1 = -s0 + s6 := by linear_combination (abs_no ey1 h6) - ey0
    have h8 : y3 = -s0 + s6 := by linear_combination ey3 + (abs_no ey2 c0.le)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h0 : (0:ℝ) ≤ s0 := by linear_combination c0
      have h6 : y1 = -s0 + s6 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = s0 + s6 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s0 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h3 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
      have h6 : y1 = s0 - s6 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = s0 + s6 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s6 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9

/-- lower corner load 0_n -/
def Fact4 (s u n : Nat → ℝ) : Prop := |((s 0) - (s 6))| ≤ ((s 6) + |(s 0)|)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 6 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 6) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 12 ⟨.ge, 6, 13⟩ rfl) rfl rfl rfl rfl

theorem core5 (s0 s6 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g12 : x13 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 + s6))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s0|)
    (ey3 : y3 = (s6 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s0 0 with c0 | c0
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h3 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
      have h6 : y1 = -s0 - s6 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = -s0 + s6 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ 2*s6 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h0 : (0:ℝ) < -s0 := by linear_combination c0
      have h6 : y1 = s0 + s6 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = -s0 + s6 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ -2*s0 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
  · have h0 : (0:ℝ) ≤ s0 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s6 := by linear_combination g12 - ex13
    have h5 : (0:ℝ) ≤ s0 + s6 := by linear_combination h0 + h3
    have h6 : 0 ≤ y0 := by linear_combination h5 - ey0
    have h7 : y1 = s0 + s6 := by linear_combination (abs_yes ey1 h6) + ey0
    have h8 : y3 = s0 + s6 := by linear_combination ey3 + (abs_yes ey2 c0)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10

/-- upper corner load 0_n -/
def Fact5 (s u n : Nat → ℝ) : Prop := |((s 0) + (s 6))| ≤ ((s 6) + |(s 0)|)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 6 rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 6) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 12 ⟨.ge, 6, 13⟩ rfl) rfl rfl rfl rfl

theorem core6 (s0 s6 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ey0 : y0 = |s0|)
    (ey1 : y1 = (s6 + y0))
    (ey2 : y2 = (s0 - s6))
    (ey3 : y3 = (s0 + s6))
    (ey4 : y4 = (y1 + y2))
    (ey5 : y5 = (y1 - y3))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y6 = y7 := by
  rcases lt_or_ge s0 0 with c0 | c0
  · have h5 : y1 = -s0 + s6 := by linear_combination ey1 + (abs_no ey0 c0.le)
    have h6 : y4 = 0 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = -2*s0 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (0)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9
  · have h5 : y1 = s0 + s6 := by linear_combination ey1 + (abs_yes ey0 c0)
    have h6 : y4 = 2*s0 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = 0 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (2*s0)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9

/-- endpoint attainment 0_n -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((((s 6) + |(s 0)|) + ((s 0) - (s 6))) * (((s 6) + |(s 0)|) - ((s 0) + (s 6)))) = (0:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 0 rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 6) _ _ _ _ _ _ _ (0:ℝ) rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core7 (s1 s7 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g14 : x13 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s1 - s7))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s1|)
    (ey3 : y3 = (s7 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s1 0 with c0 | c0
  · have h0 : (0:ℝ) < -s1 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
    have h5 : (0:ℝ) ≤ -s1 + s7 := by linear_combination h0 + h3
    have h6 : y0 ≤ 0 := by linear_combination h5 + ey0
    have h7 : y1 = -s1 + s7 := by linear_combination (abs_no ey1 h6) - ey0
    have h8 : y3 = -s1 + s7 := by linear_combination ey3 + (abs_no ey2 c0.le)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h0 : (0:ℝ) ≤ s1 := by linear_combination c0
      have h6 : y1 = -s1 + s7 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = s1 + s7 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s1 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h3 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
      have h6 : y1 = s1 - s7 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = s1 + s7 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s7 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9

/-- lower corner load 0_t1 -/
def Fact7 (s u n : Nat → ℝ) : Prop := |((s 1) - (s 7))| ≤ ((s 7) + |(s 1)|)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 7 rfl)]
  exact core7 (g.valR s u 1) (g.valR s u 7) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 14 ⟨.ge, 7, 13⟩ rfl) rfl rfl rfl rfl

theorem core8 (s1 s7 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g14 : x13 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s1 + s7))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s1|)
    (ey3 : y3 = (s7 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s1 0 with c0 | c0
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h3 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
      have h6 : y1 = -s1 - s7 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = -s1 + s7 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ 2*s7 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h0 : (0:ℝ) < -s1 := by linear_combination c0
      have h6 : y1 = s1 + s7 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = -s1 + s7 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ -2*s1 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
  · have h0 : (0:ℝ) ≤ s1 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s7 := by linear_combination g14 - ex13
    have h5 : (0:ℝ) ≤ s1 + s7 := by linear_combination h0 + h3
    have h6 : 0 ≤ y0 := by linear_combination h5 - ey0
    have h7 : y1 = s1 + s7 := by linear_combination (abs_yes ey1 h6) + ey0
    have h8 : y3 = s1 + s7 := by linear_combination ey3 + (abs_yes ey2 c0)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10

/-- upper corner load 0_t1 -/
def Fact8 (s u n : Nat → ℝ) : Prop := |((s 1) + (s 7))| ≤ ((s 7) + |(s 1)|)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 7 rfl)]
  exact core8 (g.valR s u 1) (g.valR s u 7) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 14 ⟨.ge, 7, 13⟩ rfl) rfl rfl rfl rfl

theorem core9 (s1 s7 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ey0 : y0 = |s1|)
    (ey1 : y1 = (s7 + y0))
    (ey2 : y2 = (s1 - s7))
    (ey3 : y3 = (s1 + s7))
    (ey4 : y4 = (y1 + y2))
    (ey5 : y5 = (y1 - y3))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y6 = y7 := by
  rcases lt_or_ge s1 0 with c0 | c0
  · have h5 : y1 = -s1 + s7 := by linear_combination ey1 + (abs_no ey0 c0.le)
    have h6 : y4 = 0 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = -2*s1 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (0)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9
  · have h5 : y1 = s1 + s7 := by linear_combination ey1 + (abs_yes ey0 c0)
    have h6 : y4 = 2*s1 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = 0 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (2*s1)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9

/-- endpoint attainment 0_t1 -/
def Fact9 (s u n : Nat → ℝ) : Prop := ((((s 7) + |(s 1)|) + ((s 1) - (s 7))) * (((s 7) + |(s 1)|) - ((s 1) + (s 7)))) = (0:ℝ)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core9 (g.valR s u 1) (g.valR s u 7) _ _ _ _ _ _ _ (0:ℝ) rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core10 (s2 s8 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g16 : x13 ≤ s8 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s2 - s8))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s2|)
    (ey3 : y3 = (s8 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s2 0 with c0 | c0
  · have h0 : (0:ℝ) < -s2 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
    have h5 : (0:ℝ) ≤ -s2 + s8 := by linear_combination h0 + h3
    have h6 : y0 ≤ 0 := by linear_combination h5 + ey0
    have h7 : y1 = -s2 + s8 := by linear_combination (abs_no ey1 h6) - ey0
    have h8 : y3 = -s2 + s8 := by linear_combination ey3 + (abs_no ey2 c0.le)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h0 : (0:ℝ) ≤ s2 := by linear_combination c0
      have h6 : y1 = -s2 + s8 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = s2 + s8 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s2 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h3 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
      have h6 : y1 = s2 - s8 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = s2 + s8 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s8 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9

/-- lower corner load 0_t2 -/
def Fact10 (s u n : Nat → ℝ) : Prop := |((s 2) - (s 8))| ≤ ((s 8) + |(s 2)|)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 8 rfl)]
  exact core10 (g.valR s u 2) (g.valR s u 8) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 16 ⟨.ge, 8, 13⟩ rfl) rfl rfl rfl rfl

theorem core11 (s2 s8 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g16 : x13 ≤ s8 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s2 + s8))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s2|)
    (ey3 : y3 = (s8 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s2 0 with c0 | c0
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h3 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
      have h6 : y1 = -s2 - s8 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = -s2 + s8 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ 2*s8 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h0 : (0:ℝ) < -s2 := by linear_combination c0
      have h6 : y1 = s2 + s8 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = -s2 + s8 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ -2*s2 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
  · have h0 : (0:ℝ) ≤ s2 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s8 := by linear_combination g16 - ex13
    have h5 : (0:ℝ) ≤ s2 + s8 := by linear_combination h0 + h3
    have h6 : 0 ≤ y0 := by linear_combination h5 - ey0
    have h7 : y1 = s2 + s8 := by linear_combination (abs_yes ey1 h6) + ey0
    have h8 : y3 = s2 + s8 := by linear_combination ey3 + (abs_yes ey2 c0)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10

/-- upper corner load 0_t2 -/
def Fact11 (s u n : Nat → ℝ) : Prop := |((s 2) + (s 8))| ≤ ((s 8) + |(s 2)|)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 8 rfl)]
  exact core11 (g.valR s u 2) (g.valR s u 8) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 16 ⟨.ge, 8, 13⟩ rfl) rfl rfl rfl rfl

theorem core12 (s2 s8 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ey0 : y0 = |s2|)
    (ey1 : y1 = (s8 + y0))
    (ey2 : y2 = (s2 - s8))
    (ey3 : y3 = (s2 + s8))
    (ey4 : y4 = (y1 + y2))
    (ey5 : y5 = (y1 - y3))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y6 = y7 := by
  rcases lt_or_ge s2 0 with c0 | c0
  · have h5 : y1 = -s2 + s8 := by linear_combination ey1 + (abs_no ey0 c0.le)
    have h6 : y4 = 0 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = -2*s2 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (0)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9
  · have h5 : y1 = s2 + s8 := by linear_combination ey1 + (abs_yes ey0 c0)
    have h6 : y4 = 2*s2 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = 0 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (2*s2)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9

/-- endpoint attainment 0_t2 -/
def Fact12 (s u n : Nat → ℝ) : Prop := ((((s 8) + |(s 2)|) + ((s 2) - (s 8))) * (((s 8) + |(s 2)|) - ((s 2) + (s 8)))) = (0:ℝ)

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core12 (g.valR s u 2) (g.valR s u 8) _ _ _ _ _ _ _ (0:ℝ) rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core13 (s3 s9 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g18 : x13 ≤ s9 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s3 - s9))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s3|)
    (ey3 : y3 = (s9 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s3 0 with c0 | c0
  · have h0 : (0:ℝ) < -s3 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
    have h5 : (0:ℝ) ≤ -s3 + s9 := by linear_combination h0 + h3
    have h6 : y0 ≤ 0 := by linear_combination h5 + ey0
    have h7 : y1 = -s3 + s9 := by linear_combination (abs_no ey1 h6) - ey0
    have h8 : y3 = -s3 + s9 := by linear_combination ey3 + (abs_no ey2 c0.le)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h0 : (0:ℝ) ≤ s3 := by linear_combination c0
      have h6 : y1 = -s3 + s9 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = s3 + s9 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s3 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h3 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
      have h6 : y1 = s3 - s9 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = s3 + s9 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s9 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9

/-- lower corner load 1_n -/
def Fact13 (s u n : Nat → ℝ) : Prop := |((s 3) - (s 9))| ≤ ((s 9) + |(s 3)|)

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 9 rfl)]
  exact core13 (g.valR s u 3) (g.valR s u 9) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 18 ⟨.ge, 9, 13⟩ rfl) rfl rfl rfl rfl

theorem core14 (s3 s9 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g18 : x13 ≤ s9 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s3 + s9))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s3|)
    (ey3 : y3 = (s9 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s3 0 with c0 | c0
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h3 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
      have h6 : y1 = -s3 - s9 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = -s3 + s9 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ 2*s9 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h0 : (0:ℝ) < -s3 := by linear_combination c0
      have h6 : y1 = s3 + s9 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = -s3 + s9 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ -2*s3 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
  · have h0 : (0:ℝ) ≤ s3 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s9 := by linear_combination g18 - ex13
    have h5 : (0:ℝ) ≤ s3 + s9 := by linear_combination h0 + h3
    have h6 : 0 ≤ y0 := by linear_combination h5 - ey0
    have h7 : y1 = s3 + s9 := by linear_combination (abs_yes ey1 h6) + ey0
    have h8 : y3 = s3 + s9 := by linear_combination ey3 + (abs_yes ey2 c0)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10

/-- upper corner load 1_n -/
def Fact14 (s u n : Nat → ℝ) : Prop := |((s 3) + (s 9))| ≤ ((s 9) + |(s 3)|)

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 9 rfl)]
  exact core14 (g.valR s u 3) (g.valR s u 9) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 18 ⟨.ge, 9, 13⟩ rfl) rfl rfl rfl rfl

theorem core15 (s3 s9 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ey0 : y0 = |s3|)
    (ey1 : y1 = (s9 + y0))
    (ey2 : y2 = (s3 - s9))
    (ey3 : y3 = (s3 + s9))
    (ey4 : y4 = (y1 + y2))
    (ey5 : y5 = (y1 - y3))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y6 = y7 := by
  rcases lt_or_ge s3 0 with c0 | c0
  · have h5 : y1 = -s3 + s9 := by linear_combination ey1 + (abs_no ey0 c0.le)
    have h6 : y4 = 0 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = -2*s3 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (0)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9
  · have h5 : y1 = s3 + s9 := by linear_combination ey1 + (abs_yes ey0 c0)
    have h6 : y4 = 2*s3 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = 0 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (2*s3)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9

/-- endpoint attainment 1_n -/
def Fact15 (s u n : Nat → ℝ) : Prop := ((((s 9) + |(s 3)|) + ((s 3) - (s 9))) * (((s 9) + |(s 3)|) - ((s 3) + (s 9)))) = (0:ℝ)

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  rw [← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 3 rfl)]
  exact core15 (g.valR s u 3) (g.valR s u 9) _ _ _ _ _ _ _ (0:ℝ) rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core16 (s4 s10 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g20 : x13 ≤ s10 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s4 - s10))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s4|)
    (ey3 : y3 = (s10 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s4 0 with c0 | c0
  · have h0 : (0:ℝ) < -s4 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
    have h5 : (0:ℝ) ≤ s10 - s4 := by linear_combination h0 + h3
    have h6 : y0 ≤ 0 := by linear_combination h5 + ey0
    have h7 : y1 = s10 - s4 := by linear_combination (abs_no ey1 h6) - ey0
    have h8 : y3 = s10 - s4 := by linear_combination ey3 + (abs_no ey2 c0.le)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h0 : (0:ℝ) ≤ s4 := by linear_combination c0
      have h6 : y1 = s10 - s4 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = s10 + s4 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s4 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h3 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
      have h6 : y1 = -s10 + s4 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = s10 + s4 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s10 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9

/-- lower corner load 1_t1 -/
def Fact16 (s u n : Nat → ℝ) : Prop := |((s 4) - (s 10))| ≤ ((s 10) + |(s 4)|)

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 10 rfl)]
  exact core16 (g.valR s u 4) (g.valR s u 10) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 20 ⟨.ge, 10, 13⟩ rfl) rfl rfl rfl rfl

theorem core17 (s4 s10 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g20 : x13 ≤ s10 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s4 + s10))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s4|)
    (ey3 : y3 = (s10 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s4 0 with c0 | c0
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h3 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
      have h6 : y1 = -s10 - s4 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = s10 - s4 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ 2*s10 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h0 : (0:ℝ) < -s4 := by linear_combination c0
      have h6 : y1 = s10 + s4 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = s10 - s4 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ -2*s4 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
  · have h0 : (0:ℝ) ≤ s4 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s10 := by linear_combination g20 - ex13
    have h5 : (0:ℝ) ≤ s10 + s4 := by linear_combination h0 + h3
    have h6 : 0 ≤ y0 := by linear_combination h5 - ey0
    have h7 : y1 = s10 + s4 := by linear_combination (abs_yes ey1 h6) + ey0
    have h8 : y3 = s10 + s4 := by linear_combination ey3 + (abs_yes ey2 c0)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10

/-- upper corner load 1_t1 -/
def Fact17 (s u n : Nat → ℝ) : Prop := |((s 4) + (s 10))| ≤ ((s 10) + |(s 4)|)

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 10 rfl)]
  exact core17 (g.valR s u 4) (g.valR s u 10) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 20 ⟨.ge, 10, 13⟩ rfl) rfl rfl rfl rfl

theorem core18 (s4 s10 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ey0 : y0 = |s4|)
    (ey1 : y1 = (s10 + y0))
    (ey2 : y2 = (s4 - s10))
    (ey3 : y3 = (s4 + s10))
    (ey4 : y4 = (y1 + y2))
    (ey5 : y5 = (y1 - y3))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y6 = y7 := by
  rcases lt_or_ge s4 0 with c0 | c0
  · have h5 : y1 = s10 - s4 := by linear_combination ey1 + (abs_no ey0 c0.le)
    have h6 : y4 = 0 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = -2*s4 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (0)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9
  · have h5 : y1 = s10 + s4 := by linear_combination ey1 + (abs_yes ey0 c0)
    have h6 : y4 = 2*s4 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = 0 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (2*s4)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9

/-- endpoint attainment 1_t1 -/
def Fact18 (s u n : Nat → ℝ) : Prop := ((((s 10) + |(s 4)|) + ((s 4) - (s 10))) * (((s 10) + |(s 4)|) - ((s 4) + (s 10)))) = (0:ℝ)

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 4 rfl)]
  exact core18 (g.valR s u 4) (g.valR s u 10) _ _ _ _ _ _ _ (0:ℝ) rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core19 (s5 s11 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g22 : x13 ≤ s11 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s5 - s11))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s5|)
    (ey3 : y3 = (s11 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s5 0 with c0 | c0
  · have h0 : (0:ℝ) < -s5 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
    have h5 : (0:ℝ) ≤ s11 - s5 := by linear_combination h0 + h3
    have h6 : y0 ≤ 0 := by linear_combination h5 + ey0
    have h7 : y1 = s11 - s5 := by linear_combination (abs_no ey1 h6) - ey0
    have h8 : y3 = s11 - s5 := by linear_combination ey3 + (abs_no ey2 c0.le)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h0 : (0:ℝ) ≤ s5 := by linear_combination c0
      have h6 : y1 = s11 - s5 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = s11 + s5 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s5 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h3 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
      have h6 : y1 = -s11 + s5 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = s11 + s5 := by linear_combination ey3 + (abs_yes ey2 c0)
      have h8 : (0:ℝ) ≤ 2*s11 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9

/-- lower corner load 1_t2 -/
def Fact19 (s u n : Nat → ℝ) : Prop := |((s 5) - (s 11))| ≤ ((s 11) + |(s 5)|)

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 11 rfl)]
  exact core19 (g.valR s u 5) (g.valR s u 11) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 22 ⟨.ge, 11, 13⟩ rfl) rfl rfl rfl rfl

theorem core20 (s5 s11 x13 y0 y1 y2 y3 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g22 : x13 ≤ s11 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s5 + s11))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = |s5|)
    (ey3 : y3 = (s11 + y2))
    : y1 ≤ y3 := by
  rcases lt_or_ge s5 0 with c0 | c0
  · rcases lt_or_ge y0 0 with c1 | c1
    · have h3 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
      have h6 : y1 = -s11 - s5 := by linear_combination (abs_no ey1 c1.le) - ey0
      have h7 : y3 = s11 - s5 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ 2*s11 := by linear_combination 2*h3
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
    · have h0 : (0:ℝ) < -s5 := by linear_combination c0
      have h6 : y1 = s11 + s5 := by linear_combination (abs_yes ey1 c1) + ey0
      have h7 : y3 = s11 - s5 := by linear_combination ey3 + (abs_no ey2 c0.le)
      have h8 : (0:ℝ) ≤ -2*s5 := by linear_combination 2*h0
      have h9 : y1 ≤ y3 := by linear_combination h8 + h6 - h7
      exact h9
  · have h0 : (0:ℝ) ≤ s5 := by linear_combination c0
    have h3 : (0:ℝ) ≤ s11 := by linear_combination g22 - ex13
    have h5 : (0:ℝ) ≤ s11 + s5 := by linear_combination h0 + h3
    have h6 : 0 ≤ y0 := by linear_combination h5 - ey0
    have h7 : y1 = s11 + s5 := by linear_combination (abs_yes ey1 h6) + ey0
    have h8 : y3 = s11 + s5 := by linear_combination ey3 + (abs_yes ey2 c0)
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y1 ≤ y3 := by linear_combination h9 + h7 - h8
    exact h10

/-- upper corner load 1_t2 -/
def Fact20 (s u n : Nat → ℝ) : Prop := |((s 5) + (s 11))| ≤ ((s 11) + |(s 5)|)

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 11 rfl)]
  exact core20 (g.valR s u 5) (g.valR s u 11) (g.valR s u 13) _ _ _ _ (Graph.row wf s u 0 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 22 ⟨.ge, 11, 13⟩ rfl) rfl rfl rfl rfl

theorem core21 (s5 s11 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ey0 : y0 = |s5|)
    (ey1 : y1 = (s11 + y0))
    (ey2 : y2 = (s5 - s11))
    (ey3 : y3 = (s5 + s11))
    (ey4 : y4 = (y1 + y2))
    (ey5 : y5 = (y1 - y3))
    (ey6 : y6 = (y4 * y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y6 = y7 := by
  rcases lt_or_ge s5 0 with c0 | c0
  · have h5 : y1 = s11 - s5 := by linear_combination ey1 + (abs_no ey0 c0.le)
    have h6 : y4 = 0 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = -2*s5 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (0)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9
  · have h5 : y1 = s11 + s5 := by linear_combination ey1 + (abs_yes ey0 c0)
    have h6 : y4 = 2*s5 := by linear_combination ey4 + h5 + ey2
    have h7 : y5 = 0 := by linear_combination ey5 + h5 - ey3
    have h8 : y6 = 0 := by linear_combination ey6 + (y5)*h6 + (2*s5)*h7
    have h9 : y6 = y7 := by linear_combination h8 - ey7
    exact h9

/-- endpoint attainment 1_t2 -/
def Fact21 (s u n : Nat → ℝ) : Prop := ((((s 11) + |(s 5)|) + ((s 5) - (s 11))) * (((s 11) + |(s 5)|) - ((s 5) + (s 11)))) = (0:ℝ)

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  rw [← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 5 rfl)]
  exact core21 (g.valR s u 5) (g.valR s u 11) _ _ _ _ _ _ _ (0:ℝ) rfl rfl rfl rfl rfl rfl rfl (by norm_num)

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
    Fact13 s u (g.stepR u s) ∧
    Fact14 s u (g.stepR u s) ∧
    Fact15 s u (g.stepR u s) ∧
    Fact16 s u (g.stepR u s) ∧
    Fact17 s u (g.stepR u s) ∧
    Fact18 s u (g.stepR u s) ∧
    Fact19 s u (g.stepR u s) ∧
    Fact20 s u (g.stepR u s) ∧
    Fact21 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h, fact14 h, fact15 h, fact16 h, fact17 h, fact18 h, fact19 h, fact20 h, fact21 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 13 26])
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 884737, 61), (2, 884737, 61), (3, 0, 0), (4, 884737, 61), (5, 884737, 61), (6, 884737, 61), (7, 884737, 61), (8, 884737, 61), (9, 884737, 61), (10, 884737, 61), (11, 884737, 61)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (884737, 61), (884737, 61), (0, 0), (884737, 61), (884737, 61), (884737, 61), (884737, 61), (884737, 61), (884737, 61), (884737, 61), (884737, 61)], [], 1, [(0, 0), (884737, 61), (884737, 61), (0, 0), (884737, 61), (884737, 61), (884737, 61), (884737, 61), (884737, 61), (884737, 61), (884737, 61), (884737, 61)], []⟩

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
def stepSource : Source := ⟨12, 1, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .state 8,
    .state 9,
    .state 10,
    .state 11,
    .inp 0,
    .una .abs 0,
    .bin .add 6 13,
    .lit 0x0000000000000000 (0) 1,
    .una .abs 1,
    .bin .add 7 16,
    .bin .add 14 17,
    .una .abs 2,
    .bin .add 8 19,
    .bin .add 18 20,
    .una .abs 3,
    .bin .add 9 22,
    .bin .add 21 23,
    .una .abs 4,
    .bin .add 10 25,
    .bin .add 24 26,
    .una .abs 5,
    .bin .add 11 28,
    .bin .add 27 29,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 30 31,
    .una .rcp 12,
    .bin .mul 32 33,
    .una .neg 34,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [15, 35, 35, 15, 35, 35, 34, 34, 34, 34, 34, 34], [⟨.ge, 0, 36⟩, ⟨.le, 0, 37⟩, ⟨.ge, 1, 36⟩, ⟨.le, 1, 37⟩, ⟨.ge, 2, 36⟩, ⟨.le, 2, 37⟩, ⟨.ge, 3, 36⟩, ⟨.le, 3, 37⟩, ⟨.ge, 4, 36⟩, ⟨.le, 4, 37⟩, ⟨.ge, 5, 36⟩, ⟨.le, 5, 37⟩, ⟨.ge, 6, 15⟩, ⟨.le, 6, 37⟩, ⟨.ge, 7, 15⟩, ⟨.le, 7, 37⟩, ⟨.ge, 8, 15⟩, ⟨.le, 8, 37⟩, ⟨.ge, 9, 15⟩, ⟨.le, 9, 37⟩, ⟨.ge, 10, 15⟩, ⟨.le, 10, 37⟩, ⟨.ge, 11, 15⟩, ⟨.le, 11, 37⟩, ⟨.ge, 12, 38⟩, ⟨.le, 12, 37⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
