import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨9, 6, [
    .bin .sub 1 0,
    .bin .mul 11 15,
    .bin .mul 9 16,
    .bin .sub 2 1,
    .bin .mul 12 18,
    .bin .mul 9 19,
    .bin .sub 20 17,
    .bin .mul 10 21,
    .bin .add 1 22,
    .bin .sub 3 2,
    .bin .mul 13 24,
    .bin .mul 9 25,
    .bin .sub 26 20,
    .bin .mul 10 27,
    .bin .add 2 28,
    .bin .sub 4 3,
    .bin .mul 14 30,
    .bin .mul 9 31,
    .bin .sub 32 26,
    .bin .mul 10 33,
    .bin .add 3 34,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fa0000000000000 (1) 32,
    .lit 0x3fc0000000000000 (1) 8],
  [0, 23, 29, 35, 4, 17, 20, 26, 32], [⟨.ge, 0, 36⟩, ⟨.le, 0, 37⟩, ⟨.ge, 1, 36⟩, ⟨.le, 1, 37⟩, ⟨.ge, 2, 36⟩, ⟨.le, 2, 37⟩, ⟨.ge, 3, 36⟩, ⟨.le, 3, 37⟩, ⟨.ge, 4, 36⟩, ⟨.le, 4, 37⟩, ⟨.ge, 9, 38⟩, ⟨.le, 9, 39⟩, ⟨.ge, 10, 40⟩, ⟨.le, 10, 41⟩, ⟨.ge, 11, 41⟩, ⟨.le, 11, 38⟩, ⟨.ge, 12, 41⟩, ⟨.le, 12, 38⟩, ⟨.ge, 13, 41⟩, ⟨.le, 13, 38⟩, ⟨.ge, 14, 41⟩, ⟨.le, 14, 38⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 118, 174, 46, [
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
    .madw 7 1 72 5,
    .ldF 33 7 0,
    .ldF 167 7 8,
    .ldF 168 7 16,
    .ldF 169 7 24,
    .ldF 37 7 32,
    .ldF 170 7 40,
    .ldF 171 7 48,
    .ldF 172 7 56,
    .ldF 173 7 64,
    .cvta 18 2,
    .madw 20 1 48 18,
    .ldF 42 20 0,
    .ldF 43 20 8,
    .ldF 44 20 16,
    .ldF 45 20 24,
    .ldF 46 20 32,
    .ldF 47 20 40,
    .immF 53 13835058055282163712,
    .bit .ge 15 33 53,
    .imm32 117 1,
    .and32 16 117 15,
    .immF 55 4611686018427387904,
    .bit .le 19 33 55,
    .and32 20 16 19,
    .bit .ge 23 37 53,
    .and32 24 20 23,
    .bit .le 27 37 55,
    .and32 28 24 27,
    .immF 79 4607182418800017408,
    .bit .ge 31 42 79,
    .and32 32 28 31,
    .immF 59 4616189618054758400,
    .bit .le 35 42 59,
    .and32 36 32 35,
    .immF 61 4584664420663164928,
    .bit .ge 39 43 61,
    .and32 40 36 39,
    .immF 77 4593671619917905920,
    .bit .le 43 43 77,
    .and32 44 40 43,
    .bit .ge 47 44 77,
    .and32 48 44 47,
    .bit .le 51 44 79,
    .and32 52 48 51,
    .bit .ge 55 45 77,
    .and32 56 52 55,
    .bit .le 59 45 79,
    .and32 60 56 59,
    .bit .ge 63 46 77,
    .and32 64 60 63,
    .bit .le 67 46 79,
    .and32 68 64 67,
    .bit .ge 71 47 77,
    .and32 72 68 71,
    .bit .le 75 47 79,
    .and32 76 72 75,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 117 1,
    .imm32 115 0,
    .movF 164 169,
    .movF 165 168,
    .movF 166 167], .next⟩,
  ⟨some 3, true, [
    .and32 82 117 76,
    .bin .sub 80 166 33,
    .bin .mul 83 44 80,
    .bin .mul 170 42 83,
    .bin .sub 89 165 166,
    .bin .mul 92 45 89,
    .bin .mul 171 42 92,
    .bin .sub 98 171 170,
    .bin .mul 101 43 98,
    .bin .add 167 166 101,
    .bin .sub 107 164 165,
    .bin .mul 110 46 107,
    .bin .mul 172 42 110,
    .bin .sub 116 172 171,
    .bin .mul 119 43 116,
    .bin .add 168 165 119,
    .bin .sub 125 37 164,
    .bin .mul 128 47 125,
    .bin .mul 173 42 128,
    .bin .sub 134 173 172,
    .bin .mul 137 43 134,
    .bin .add 169 164 137,
    .immF 152 13835058055282163712,
    .bit .ge 85 166 152,
    .and32 86 82 85,
    .immF 154 4611686018427387904,
    .bit .le 89 166 154,
    .and32 90 86 89,
    .bit .ge 93 165 152,
    .and32 94 90 93,
    .bit .le 97 165 154,
    .and32 98 94 97,
    .bit .ge 101 164 152,
    .and32 102 98 101,
    .bit .le 105 164 154,
    .and32 117 102 105,
    .add32 115 115 1,
    .setpR .lt 3 115 8,
    .movF 164 169,
    .movF 165 168,
    .movF 166 167], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 28 3,
    .madw 30 1 72 28,
    .cvta 32 4,
    .madw 34 1 4 32,
    .stF 30 0 33,
    .stF 30 8 167,
    .stF 30 16 168,
    .stF 30 24 169,
    .stF 30 32 37,
    .stF 30 40 170,
    .stF 30 48 171,
    .stF 30 56 172,
    .stF 30 64 173,
    .st32 34 0 117], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[0, 4, 9, 10, 11, 12, 13, 14, 36, 37, 38, 39, 40, 41],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 9, 10, 11, 12, 13, 14, 0, 0, 0, 0, 0, 1, 0, 8, 0, 9, 0, 0, 10, 0, 0, 11, 0, 0, 12, 0, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(166, (.val 1)), (33, (.val 0)), (44, (.val 11)), (42, (.val 9)), (165, (.val 2)), (45, (.val 12)), (43, (.val 10)), (164, (.val 3)), (46, (.val 13)), (37, (.val 4)), (47, (.val 14))], [(117, (.flg true 0)), (76, (.flg false 4194051)), (115, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(33, (.val 0)), (167, (.val 1)), (168, (.val 2)), (169, (.val 3)), (37, (.val 4)), (170, (.val 5)), (171, (.val 6)), (172, (.val 7)), (173, (.val 8))], [(1, .env), (117, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 s3 s4 u0 u1 u2 u3 u4 u5 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex15 : x15 = (s1 - s0))
    (ex16 : x16 = (u2 * x15))
    (ex17 : x17 = (u0 * x16))
    (ex18 : x18 = (s2 - s1))
    (ex19 : x19 = (u3 * x18))
    (ex20 : x20 = (u0 * x19))
    (ex21 : x21 = (x20 - x17))
    (ex22 : x22 = (u1 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex24 : x24 = (s3 - s2))
    (ex25 : x25 = (u4 * x24))
    (ex26 : x26 = (u0 * x25))
    (ex27 : x27 = (x26 - x20))
    (ex28 : x28 = (u1 * x27))
    (ex29 : x29 = (s2 + x28))
    (ex30 : x30 = (s4 - s3))
    (ex31 : x31 = (u5 * x30))
    (ex32 : x32 = (u0 * x31))
    (ex33 : x33 = (x32 - x26))
    (ex34 : x34 = (u1 * x33))
    (ex35 : x35 = (s3 + x34))
    (ey0 : y0 = (x23 - s1))
    (ey1 : y1 = (x29 - s2))
    (ey2 : y2 = (x35 - s3))
    (ey3 : y3 = (y0 + y1))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (x32 - x17))
    (ey6 : y6 = (u1 * y5))
    : y4 = y6 := by
  have h22 : x19 = -s1*u3 + s2*u3 := by linear_combination ex19 + (u3)*ex18
  have h23 : x20 = -s1*u0*u3 + s2*u0*u3 := by linear_combination ex20 + (u0)*h22
  have h24 : x16 = -s0*u2 + s1*u2 := by linear_combination ex16 + (u2)*ex15
  have h25 : x17 = -s0*u0*u2 + s1*u0*u2 := by linear_combination ex17 + (u0)*h24
  have h26 : x21 = s0*u0*u2 - s1*u0*u2 - s1*u0*u3 + s2*u0*u3 := by linear_combination ex21 + h23 - h25
  have h27 : x22 = s0*u0*u1*u2 - s1*u0*u1*u2 - s1*u0*u1*u3 + s2*u0*u1*u3 := by linear_combination ex22 + (u1)*h26
  have h28 : x23 = s0*u0*u1*u2 + s1 - s1*u0*u1*u2 - s1*u0*u1*u3 + s2*u0*u1*u3 := by linear_combination ex23 + h27
  have h29 : x25 = -s2*u4 + s3*u4 := by linear_combination ex25 + (u4)*ex24
  have h30 : x26 = -s2*u0*u4 + s3*u0*u4 := by linear_combination ex26 + (u0)*h29
  have h31 : x27 = s1*u0*u3 - s2*u0*u3 - s2*u0*u4 + s3*u0*u4 := by linear_combination ex27 + h30 - h23
  have h32 : x28 = s1*u0*u1*u3 - s2*u0*u1*u3 - s2*u0*u1*u4 + s3*u0*u1*u4 := by linear_combination ex28 + (u1)*h31
  have h33 : x29 = s1*u0*u1*u3 + s2 - s2*u0*u1*u3 - s2*u0*u1*u4 + s3*u0*u1*u4 := by linear_combination ex29 + h32
  have h34 : x31 = -s3*u5 + s4*u5 := by linear_combination ex31 + (u5)*ex30
  have h35 : x32 = -s3*u0*u5 + s4*u0*u5 := by linear_combination ex32 + (u0)*h34
  have h36 : x33 = s2*u0*u4 - s3*u0*u4 - s3*u0*u5 + s4*u0*u5 := by linear_combination ex33 + h35 - h30
  have h37 : x34 = s2*u0*u1*u4 - s3*u0*u1*u4 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ex34 + (u1)*h36
  have h38 : x35 = s2*u0*u1*u4 + s3 - s3*u0*u1*u4 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ex35 + h37
  have h39 : y0 = s0*u0*u1*u2 - s1*u0*u1*u2 - s1*u0*u1*u3 + s2*u0*u1*u3 := by linear_combination ey0 + h28
  have h40 : y1 = s1*u0*u1*u3 - s2*u0*u1*u3 - s2*u0*u1*u4 + s3*u0*u1*u4 := by linear_combination ey1 + h33
  have h41 : y3 = s0*u0*u1*u2 - s1*u0*u1*u2 - s2*u0*u1*u4 + s3*u0*u1*u4 := by linear_combination ey3 + h39 + h40
  have h42 : y5 = s0*u0*u2 - s1*u0*u2 - s3*u0*u5 + s4*u0*u5 := by linear_combination ey5 + h35 - h25
  have h43 : y2 = s2*u0*u1*u4 - s3*u0*u1*u4 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ey2 + h38
  have h44 : y4 = s0*u0*u1*u2 - s1*u0*u1*u2 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ey4 + h43 + h41
  have h45 : y6 = s0*u0*u1*u2 - s1*u0*u1*u2 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ey6 + (u1)*h42
  have h46 : y4 = y6 := by linear_combination h44 - h45
  exact h46

/-- interior momentum balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 3) - (s 3)) + (((n 1) - (s 1)) + ((n 2) - (s 2)))) = ((u 1) * ((n 8) - (n 5)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 1 10 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) _ _ _ _ _ _ _ (Graph.row wf s u 0 15 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 11 15) rfl rfl) (Graph.row wf s u 2 17 (.bin .mul 9 16) rfl rfl) (Graph.row wf s u 3 18 (.bin .sub 2 1) rfl rfl) (Graph.row wf s u 4 19 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 5 20 (.bin .mul 9 19) rfl rfl) (Graph.row wf s u 6 21 (.bin .sub 20 17) rfl rfl) (Graph.row wf s u 7 22 (.bin .mul 10 21) rfl rfl) (Graph.row wf s u 8 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 9 24 (.bin .sub 3 2) rfl rfl) (Graph.row wf s u 10 25 (.bin .mul 13 24) rfl rfl) (Graph.row wf s u 11 26 (.bin .mul 9 25) rfl rfl) (Graph.row wf s u 12 27 (.bin .sub 26 20) rfl rfl) (Graph.row wf s u 13 28 (.bin .mul 10 27) rfl rfl) (Graph.row wf s u 14 29 (.bin .add 2 28) rfl rfl) (Graph.row wf s u 15 30 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 16 31 (.bin .mul 14 30) rfl rfl) (Graph.row wf s u 17 32 (.bin .mul 9 31) rfl rfl) (Graph.row wf s u 18 33 (.bin .sub 32 26) rfl rfl) (Graph.row wf s u 19 34 (.bin .mul 10 33) rfl rfl) (Graph.row wf s u 20 35 (.bin .add 3 34) rfl rfl) rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 s2 s3 s4 u0 u1 u2 u3 u4 u5 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 : ℝ)
    (ex15 : x15 = (s1 - s0))
    (ex16 : x16 = (u2 * x15))
    (ex17 : x17 = (u0 * x16))
    (ex18 : x18 = (s2 - s1))
    (ex19 : x19 = (u3 * x18))
    (ex20 : x20 = (u0 * x19))
    (ex21 : x21 = (x20 - x17))
    (ex22 : x22 = (u1 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex24 : x24 = (s3 - s2))
    (ex25 : x25 = (u4 * x24))
    (ex26 : x26 = (u0 * x25))
    (ex27 : x27 = (x26 - x20))
    (ex28 : x28 = (u1 * x27))
    (ex29 : x29 = (s2 + x28))
    (ex30 : x30 = (s4 - s3))
    (ex31 : x31 = (u5 * x30))
    (ex32 : x32 = (u0 * x31))
    (ex33 : x33 = (x32 - x26))
    (ex34 : x34 = (u1 * x33))
    (ex35 : x35 = (s3 + x34))
    (ey0 : y0 = (x23 - s1))
    (ey1 : y1 = (x29 - s2))
    (ey2 : y2 = (x35 - s3))
    (ey3 : y3 = (s1 * y0))
    (ey4 : y4 = (s2 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (s3 * y2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s1 - s0))
    (ey9 : y9 = (s2 - s1))
    (ey10 : y10 = (s3 - s2))
    (ey11 : y11 = (s4 - s3))
    (ey12 : y12 = (s4 * x32))
    (ey13 : y13 = (s0 * x17))
    (ey14 : y14 = (y12 - y13))
    (ey15 : y15 = (y8 * y8))
    (ey16 : y16 = (u2 * y15))
    (ey17 : y17 = (y9 * y9))
    (ey18 : y18 = (u3 * y17))
    (ey19 : y19 = (y16 + y18))
    (ey20 : y20 = (y10 * y10))
    (ey21 : y21 = (u4 * y20))
    (ey22 : y22 = (y19 + y21))
    (ey23 : y23 = (y11 * y11))
    (ey24 : y24 = (u5 * y23))
    (ey25 : y25 = (y22 + y24))
    (ey26 : y26 = (u0 * y25))
    (ey27 : y27 = (y14 - y26))
    (ey28 : y28 = (u1 * y27))
    : y7 = y28 := by
  have h22 : x16 = -s0*u2 + s1*u2 := by linear_combination ex16 + (u2)*ex15
  have h23 : x17 = -s0*u0*u2 + s1*u0*u2 := by linear_combination ex17 + (u0)*h22
  have h24 : x19 = -s1*u3 + s2*u3 := by linear_combination ex19 + (u3)*ex18
  have h25 : x20 = -s1*u0*u3 + s2*u0*u3 := by linear_combination ex20 + (u0)*h24
  have h26 : x21 = s0*u0*u2 - s1*u0*u2 - s1*u0*u3 + s2*u0*u3 := by linear_combination ex21 + h25 - h23
  have h27 : x22 = s0*u0*u1*u2 - s1*u0*u1*u2 - s1*u0*u1*u3 + s2*u0*u1*u3 := by linear_combination ex22 + (u1)*h26
  have h28 : x23 = s0*u0*u1*u2 + s1 - s1*u0*u1*u2 - s1*u0*u1*u3 + s2*u0*u1*u3 := by linear_combination ex23 + h27
  have h29 : x25 = -s2*u4 + s3*u4 := by linear_combination ex25 + (u4)*ex24
  have h30 : x26 = -s2*u0*u4 + s3*u0*u4 := by linear_combination ex26 + (u0)*h29
  have h31 : x27 = s1*u0*u3 - s2*u0*u3 - s2*u0*u4 + s3*u0*u4 := by linear_combination ex27 + h30 - h25
  have h32 : x28 = s1*u0*u1*u3 - s2*u0*u1*u3 - s2*u0*u1*u4 + s3*u0*u1*u4 := by linear_combination ex28 + (u1)*h31
  have h33 : x29 = s1*u0*u1*u3 + s2 - s2*u0*u1*u3 - s2*u0*u1*u4 + s3*u0*u1*u4 := by linear_combination ex29 + h32
  have h34 : x31 = -s3*u5 + s4*u5 := by linear_combination ex31 + (u5)*ex30
  have h35 : x32 = -s3*u0*u5 + s4*u0*u5 := by linear_combination ex32 + (u0)*h34
  have h36 : x33 = s2*u0*u4 - s3*u0*u4 - s3*u0*u5 + s4*u0*u5 := by linear_combination ex33 + h35 - h30
  have h37 : x34 = s2*u0*u1*u4 - s3*u0*u1*u4 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ex34 + (u1)*h36
  have h38 : x35 = s2*u0*u1*u4 + s3 - s3*u0*u1*u4 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ex35 + h37
  have h39 : y0 = s0*u0*u1*u2 - s1*u0*u1*u2 - s1*u0*u1*u3 + s2*u0*u1*u3 := by linear_combination ey0 + h28
  have h40 : y3 = s0*s1*u0*u1*u2 + s1*s2*u0*u1*u3 - s1^(2:ℕ)*u0*u1*u2 - s1^(2:ℕ)*u0*u1*u3 := by linear_combination ey3 + (s1)*h39
  have h41 : y1 = s1*u0*u1*u3 - s2*u0*u1*u3 - s2*u0*u1*u4 + s3*u0*u1*u4 := by linear_combination ey1 + h33
  have h42 : y4 = s1*s2*u0*u1*u3 + s2*s3*u0*u1*u4 - s2^(2:ℕ)*u0*u1*u3 - s2^(2:ℕ)*u0*u1*u4 := by linear_combination ey4 + (s2)*h41
  have h43 : y5 = s0*s1*u0*u1*u2 + 2*s1*s2*u0*u1*u3 - s1^(2:ℕ)*u0*u1*u2 - s1^(2:ℕ)*u0*u1*u3 + s2*s3*u0*u1*u4 - s2^(2:ℕ)*u0*u1*u3 - s2^(2:ℕ)*u0*u1*u4 := by linear_combination ey5 + h40 + h42
  have h44 : y2 = s2*u0*u1*u4 - s3*u0*u1*u4 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ey2 + h38
  have h45 : y6 = s2*s3*u0*u1*u4 + s3*s4*u0*u1*u5 - s3^(2:ℕ)*u0*u1*u4 - s3^(2:ℕ)*u0*u1*u5 := by linear_combination ey6 + (s3)*h44
  have h46 : y12 = -s3*s4*u0*u5 + s4^(2:ℕ)*u0*u5 := by linear_combination ey12 + (s4)*h35
  have h47 : y13 = s0*s1*u0*u2 - s0^(2:ℕ)*u0*u2 := by linear_combination ey13 + (s0)*h23
  have h48 : y14 = -s0*s1*u0*u2 + s0^(2:ℕ)*u0*u2 - s3*s4*u0*u5 + s4^(2:ℕ)*u0*u5 := by linear_combination ey14 + h46 - h47
  have h49 : y15 = -2*s0*s1 + s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ey15 + (y8)*ey8 + (-s0 + s1)*ey8
  have h50 : y16 = -2*s0*s1*u2 + s0^(2:ℕ)*u2 + s1^(2:ℕ)*u2 := by linear_combination ey16 + (u2)*h49
  have h51 : y17 = -2*s1*s2 + s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey17 + (y9)*ey9 + (-s1 + s2)*ey9
  have h52 : y18 = -2*s1*s2*u3 + s1^(2:ℕ)*u3 + s2^(2:ℕ)*u3 := by linear_combination ey18 + (u3)*h51
  have h53 : y19 = -2*s0*s1*u2 + s0^(2:ℕ)*u2 - 2*s1*s2*u3 + s1^(2:ℕ)*u2 + s1^(2:ℕ)*u3 + s2^(2:ℕ)*u3 := by linear_combination ey19 + h50 + h52
  have h54 : y20 = -2*s2*s3 + s2^(2:ℕ) + s3^(2:ℕ) := by linear_combination ey20 + (y10)*ey10 + (-s2 + s3)*ey10
  have h55 : y21 = -2*s2*s3*u4 + s2^(2:ℕ)*u4 + s3^(2:ℕ)*u4 := by linear_combination ey21 + (u4)*h54
  have h56 : y22 = -2*s0*s1*u2 + s0^(2:ℕ)*u2 - 2*s1*s2*u3 + s1^(2:ℕ)*u2 + s1^(2:ℕ)*u3 - 2*s2*s3*u4 + s2^(2:ℕ)*u3 + s2^(2:ℕ)*u4 + s3^(2:ℕ)*u4 := by linear_combination ey22 + h53 + h55
  have h57 : y23 = -2*s3*s4 + s3^(2:ℕ) + s4^(2:ℕ) := by linear_combination ey23 + (y11)*ey11 + (-s3 + s4)*ey11
  have h58 : y24 = -2*s3*s4*u5 + s3^(2:ℕ)*u5 + s4^(2:ℕ)*u5 := by linear_combination ey24 + (u5)*h57
  have h59 : y25 = -2*s0*s1*u2 + s0^(2:ℕ)*u2 - 2*s1*s2*u3 + s1^(2:ℕ)*u2 + s1^(2:ℕ)*u3 - 2*s2*s3*u4 + s2^(2:ℕ)*u3 + s2^(2:ℕ)*u4 - 2*s3*s4*u5 + s3^(2:ℕ)*u4 + s3^(2:ℕ)*u5 + s4^(2:ℕ)*u5 := by linear_combination ey25 + h56 + h58
  have h60 : y26 = -2*s0*s1*u0*u2 + s0^(2:ℕ)*u0*u2 - 2*s1*s2*u0*u3 + s1^(2:ℕ)*u0*u2 + s1^(2:ℕ)*u0*u3 - 2*s2*s3*u0*u4 + s2^(2:ℕ)*u0*u3 + s2^(2:ℕ)*u0*u4 - 2*s3*s4*u0*u5 + s3^(2:ℕ)*u0*u4 + s3^(2:ℕ)*u0*u5 + s4^(2:ℕ)*u0*u5 := by linear_combination ey26 + (u0)*h59
  have h61 : y27 = s0*s1*u0*u2 + 2*s1*s2*u0*u3 - s1^(2:ℕ)*u0*u2 - s1^(2:ℕ)*u0*u3 + 2*s2*s3*u0*u4 - s2^(2:ℕ)*u0*u3 - s2^(2:ℕ)*u0*u4 + s3*s4*u0*u5 - s3^(2:ℕ)*u0*u4 - s3^(2:ℕ)*u0*u5 := by linear_combination ey27 + h48 - h60
  have h62 : y7 = s0*s1*u0*u1*u2 + 2*s1*s2*u0*u1*u3 - s1^(2:ℕ)*u0*u1*u2 - s1^(2:ℕ)*u0*u1*u3 + 2*s2*s3*u0*u1*u4 - s2^(2:ℕ)*u0*u1*u3 - s2^(2:ℕ)*u0*u1*u4 + s3*s4*u0*u1*u5 - s3^(2:ℕ)*u0*u1*u4 - s3^(2:ℕ)*u0*u1*u5 := by linear_combination ey7 + h43 + h45
  have h63 : y28 = s0*s1*u0*u1*u2 + 2*s1*s2*u0*u1*u3 - s1^(2:ℕ)*u0*u1*u2 - s1^(2:ℕ)*u0*u1*u3 + 2*s2*s3*u0*u1*u4 - s2^(2:ℕ)*u0*u1*u3 - s2^(2:ℕ)*u0*u1*u4 + s3*s4*u0*u1*u5 - s3^(2:ℕ)*u0*u1*u4 - s3^(2:ℕ)*u0*u1*u5 := by linear_combination ey28 + (u1)*h61
  have h64 : y7 = y28 := by linear_combination h62 - h63
  exact h64

/-- work balance at incoming velocities -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((((s 1) * ((n 1) - (s 1))) + ((s 2) * ((n 2) - (s 2)))) + ((s 3) * ((n 3) - (s 3)))) = ((u 1) * ((((s 4) * (n 8)) - ((s 0) * (n 5))) - ((u 0) * (((((u 2) * (((s 1) - (s 0)) * ((s 1) - (s 0)))) + ((u 3) * (((s 2) - (s 1)) * ((s 2) - (s 1))))) + ((u 4) * (((s 3) - (s 2)) * ((s 3) - (s 2))))) + ((u 5) * (((s 4) - (s 3)) * ((s 4) - (s 3))))))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 1 10 rfl rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 9 rfl rfl), ← (Graph.input wf s u 2 11 rfl rfl), ← (Graph.input wf s u 3 12 rfl rfl), ← (Graph.input wf s u 4 13 rfl rfl), ← (Graph.input wf s u 5 14 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 15 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 11 15) rfl rfl) (Graph.row wf s u 2 17 (.bin .mul 9 16) rfl rfl) (Graph.row wf s u 3 18 (.bin .sub 2 1) rfl rfl) (Graph.row wf s u 4 19 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 5 20 (.bin .mul 9 19) rfl rfl) (Graph.row wf s u 6 21 (.bin .sub 20 17) rfl rfl) (Graph.row wf s u 7 22 (.bin .mul 10 21) rfl rfl) (Graph.row wf s u 8 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 9 24 (.bin .sub 3 2) rfl rfl) (Graph.row wf s u 10 25 (.bin .mul 13 24) rfl rfl) (Graph.row wf s u 11 26 (.bin .mul 9 25) rfl rfl) (Graph.row wf s u 12 27 (.bin .sub 26 20) rfl rfl) (Graph.row wf s u 13 28 (.bin .mul 10 27) rfl rfl) (Graph.row wf s u 14 29 (.bin .add 2 28) rfl rfl) (Graph.row wf s u 15 30 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 16 31 (.bin .mul 14 30) rfl rfl) (Graph.row wf s u 17 32 (.bin .mul 9 31) rfl rfl) (Graph.row wf s u 18 33 (.bin .sub 32 26) rfl rfl) (Graph.row wf s u 19 34 (.bin .mul 10 33) rfl rfl) (Graph.row wf s u 20 35 (.bin .add 3 34) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s0 s1 s2 u0 u1 u2 u3 x15 x16 x17 x18 x19 x20 x21 x22 x23 x38 x39 x40 x41 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex15 : x15 = (s1 - s0))
    (ex16 : x16 = (u2 * x15))
    (ex17 : x17 = (u0 * x16))
    (ex18 : x18 = (s2 - s1))
    (ex19 : x19 = (u3 * x18))
    (ex20 : x20 = (u0 * x19))
    (ex21 : x21 = (x20 - x17))
    (ex22 : x22 = (u1 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex38 : x38 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g10 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g11 : u0 ≤ x39 + ((0:ℕ):ℝ)/2^0)
    (g12 : x40 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g13 : u1 ≤ x41 + ((0:ℕ):ℝ)/2^0)
    (g14 : x41 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g15 : u2 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g16 : x41 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g17 : u3 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - s2))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (s0 - y2))
    (ey4 : y4 = (s1 - y3))
    (ey5 : y5 = (max y4 y1))
    (ey6 : y6 = (s1 - y5))
    : y6 ≤ x23 := by
  have h6 : (0:ℝ) ≤ -1 + u0 := by linear_combination g10 - ex38
  have h7 : (0:ℝ) ≤ 4 - u0 := by linear_combination g11 + ex39
  have h8 : (0:ℝ) ≤ -1/32 + u1 := by linear_combination g12 - ex40
  have h9 : (0:ℝ) ≤ 1/8 - u1 := by linear_combination g13 + ex41
  have h10 : (0:ℝ) ≤ -1/8 + u2 := by linear_combination g14 - ex41
  have h11 : (0:ℝ) ≤ 1 - u2 := by linear_combination g15 + ex38
  have h12 : (0:ℝ) ≤ -1/8 + u3 := by linear_combination g16 - ex41
  have h13 : (0:ℝ) ≤ 1 - u3 := by linear_combination g17 + ex38
  have h19 : x19 = -s1*u3 + s2*u3 := by linear_combination ex19 + (u3)*ex18
  have h20 : x20 = -s1*u0*u3 + s2*u0*u3 := by linear_combination ex20 + (u0)*h19
  have h21 : x16 = -s0*u2 + s1*u2 := by linear_combination ex16 + (u2)*ex15
  have h22 : x17 = -s0*u0*u2 + s1*u0*u2 := by linear_combination ex17 + (u0)*h21
  have h23 : x21 = s0*u0*u2 - s1*u0*u2 - s1*u0*u3 + s2*u0*u3 := by linear_combination ex21 + h20 - h22
  have h24 : x22 = s0*u0*u1*u2 - s1*u0*u1*u2 - s1*u0*u1*u3 + s2*u0*u1*u3 := by linear_combination ex22 + (u1)*h23
  have h25 : x23 = s0*u0*u1*u2 + s1 - s1*u0*u1*u2 - s1*u0*u1*u3 + s2*u0*u1*u3 := by linear_combination ex23 + h24
  have h28 : (0:ℝ) < u0 := by linear_combination h6
  have h29 : (0:ℝ) < u1 := by linear_combination h8
  have h30 : (0:ℝ) < u3 := by linear_combination h12
  have h31 : (0:ℝ) < u2 := by linear_combination h10
  have h32 : y6 ≤ s1 := by linear_combination ey6 + ((le_max_right y4 y1).trans_eq ey5.symm) - ey1
  have h33 : y6 ≤ y3 := by linear_combination ey6 + ((le_max_left y4 y1).trans_eq ey5.symm) - ey4
  have h34 : y3 ≤ s0 := by linear_combination ey3 + ((le_max_right y0 y1).trans_eq ey2.symm) - ey1
  have h35 : y6 ≤ s0 := le_trans h33 h34
  have h36 : y3 ≤ s2 := by linear_combination ey3 + ((le_max_left y0 y1).trans_eq ey2.symm) - ey0
  have h37 : y6 ≤ s2 := le_trans h33 h36
  have h38 : (0:ℝ) ≤ u0*u1*u3 := by linear_combination (mul_pos (mul_pos h28 h29) h30)
  have h39 : (0:ℝ) ≤ u0*u1*u2 := by linear_combination (mul_pos (mul_pos h28 h29) h31)
  have h40 : (0:ℝ) ≤ 1 - u0*u1*u2 - u0*u1*u3 := by linear_combination 1/2*h11 + 1/2*h13 + (mul_nonneg (mul_pos h29 h30).le h7) + (mul_nonneg (mul_pos h29 h31).le h7) + 4*(mul_nonneg h31.le h9) + 4*(mul_nonneg h30.le h9)
  have h41 : y6 ≤ x23 := by linear_combination -h25 + (mul_le_mul_of_nonneg_left h37 h38) + (mul_le_mul_of_nonneg_left h35 h39) + (mul_le_mul_of_nonneg_left h32 h40)
  exact h41

/-- node 1 respects the local minimum -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((s 1) - (max ((s 1) - ((s 0) - (max ((s 0) - (s 2)) (0:ℝ)))) (0:ℝ))) ≤ (n 1)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) _ (0:ℝ) _ _ _ _ _ (Graph.row wf s u 0 15 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 11 15) rfl rfl) (Graph.row wf s u 2 17 (.bin .mul 9 16) rfl rfl) (Graph.row wf s u 3 18 (.bin .sub 2 1) rfl rfl) (Graph.row wf s u 4 19 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 5 20 (.bin .mul 9 19) rfl rfl) (Graph.row wf s u 6 21 (.bin .sub 20 17) rfl rfl) (Graph.row wf s u 7 22 (.bin .mul 10 21) rfl rfl) (Graph.row wf s u 8 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 23 38 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 39 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 25 40 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 26 41 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 10 ⟨.ge, 9, 38⟩ rfl) (h.get 11 ⟨.le, 9, 39⟩ rfl) (h.get 12 ⟨.ge, 10, 40⟩ rfl) (h.get 13 ⟨.le, 10, 41⟩ rfl) (h.get 14 ⟨.ge, 11, 41⟩ rfl) (h.get 15 ⟨.le, 11, 38⟩ rfl) (h.get 16 ⟨.ge, 12, 41⟩ rfl) (h.get 17 ⟨.le, 12, 38⟩ rfl) rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core3 (s0 s1 s2 u0 u1 u2 u3 x15 x16 x17 x18 x19 x20 x21 x22 x23 x38 x39 x40 x41 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex15 : x15 = (s1 - s0))
    (ex16 : x16 = (u2 * x15))
    (ex17 : x17 = (u0 * x16))
    (ex18 : x18 = (s2 - s1))
    (ex19 : x19 = (u3 * x18))
    (ex20 : x20 = (u0 * x19))
    (ex21 : x21 = (x20 - x17))
    (ex22 : x22 = (u1 * x21))
    (ex23 : x23 = (s1 + x22))
    (ex38 : x38 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g10 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g11 : u0 ≤ x39 + ((0:ℕ):ℝ)/2^0)
    (g12 : x40 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g13 : u1 ≤ x41 + ((0:ℕ):ℝ)/2^0)
    (g14 : x41 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g15 : u2 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g16 : x41 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g17 : u3 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - s2))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (s2 + y2))
    (ey4 : y4 = (s1 - y3))
    (ey5 : y5 = (max y4 y1))
    (ey6 : y6 = (y3 + y5))
    : x23 ≤ y6 := by
  have h6 : (0:ℝ) ≤ -1 + u0 := by linear_combination g10 - ex38
  have h7 : (0:ℝ) ≤ 4 - u0 := by linear_combination g11 + ex39
  have h8 : (0:ℝ) ≤ -1/32 + u1 := by linear_combination g12 - ex40
  have h9 : (0:ℝ) ≤ 1/8 - u1 := by linear_combination g13 + ex41
  have h10 : (0:ℝ) ≤ -1/8 + u2 := by linear_combination g14 - ex41
  have h11 : (0:ℝ) ≤ 1 - u2 := by linear_combination g15 + ex38
  have h12 : (0:ℝ) ≤ -1/8 + u3 := by linear_combination g16 - ex41
  have h13 : (0:ℝ) ≤ 1 - u3 := by linear_combination g17 + ex38
  have h14 : x19 = -s1*u3 + s2*u3 := by linear_combination ex19 + (u3)*ex18
  have h15 : x20 = -s1*u0*u3 + s2*u0*u3 := by linear_combination ex20 + (u0)*h14
  have h16 : x16 = -s0*u2 + s1*u2 := by linear_combination ex16 + (u2)*ex15
  have h17 : x17 = -s0*u0*u2 + s1*u0*u2 := by linear_combination ex17 + (u0)*h16
  have h18 : x21 = s0*u0*u2 - s1*u0*u2 - s1*u0*u3 + s2*u0*u3 := by linear_combination ex21 + h15 - h17
  have h19 : x22 = s0*u0*u1*u2 - s1*u0*u1*u2 - s1*u0*u1*u3 + s2*u0*u1*u3 := by linear_combination ex22 + (u1)*h18
  have h20 : x23 = s0*u0*u1*u2 + s1 - s1*u0*u1*u2 - s1*u0*u1*u3 + s2*u0*u1*u3 := by linear_combination ex23 + h19
  have h29 : (0:ℝ) < u0 := by linear_combination h6
  have h30 : (0:ℝ) < u1 := by linear_combination h8
  have h31 : (0:ℝ) < u3 := by linear_combination h12
  have h32 : (0:ℝ) < u2 := by linear_combination h10
  have h33 : y3 ≤ y6 := by linear_combination -ey6 + ((le_max_right y4 y1).trans_eq ey5.symm) - ey1
  have h34 : s1 ≤ y6 := by linear_combination -ey6 + ((le_max_left y4 y1).trans_eq ey5.symm) - ey4
  have h35 : s2 ≤ y3 := by linear_combination -ey3 + ((le_max_right y0 y1).trans_eq ey2.symm) - ey1
  have h36 : s2 ≤ y6 := le_trans h35 h33
  have h37 : s0 ≤ y3 := by linear_combination -ey3 + ((le_max_left y0 y1).trans_eq ey2.symm) - ey0
  have h38 : s0 ≤ y6 := le_trans h37 h33
  have h39 : (0:ℝ) ≤ 1 - u0*u1*u2 - u0*u1*u3 := by linear_combination 1/2*h11 + 1/2*h13 + (mul_nonneg (mul_pos h30 h31).le h7) + (mul_nonneg (mul_pos h30 h32).le h7) + 4*(mul_nonneg h32.le h9) + 4*(mul_nonneg h31.le h9)
  have h40 : (0:ℝ) ≤ u0*u1*u2 := by linear_combination (mul_pos (mul_pos h29 h30) h32)
  have h41 : (0:ℝ) ≤ u0*u1*u3 := by linear_combination (mul_pos (mul_pos h29 h30) h31)
  have h42 : x23 ≤ y6 := by linear_combination h20 + (mul_le_mul_of_nonneg_left h34 h39) + (mul_le_mul_of_nonneg_left h38 h40) + (mul_le_mul_of_nonneg_left h36 h41)
  exact h42

/-- node 1 respects the local maximum -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (((s 2) + (max ((s 0) - (s 2)) (0:ℝ))) + (max ((s 1) - ((s 2) + (max ((s 0) - (s 2)) (0:ℝ)))) (0:ℝ)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) _ (0:ℝ) _ _ _ _ _ (Graph.row wf s u 0 15 (.bin .sub 1 0) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 11 15) rfl rfl) (Graph.row wf s u 2 17 (.bin .mul 9 16) rfl rfl) (Graph.row wf s u 3 18 (.bin .sub 2 1) rfl rfl) (Graph.row wf s u 4 19 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 5 20 (.bin .mul 9 19) rfl rfl) (Graph.row wf s u 6 21 (.bin .sub 20 17) rfl rfl) (Graph.row wf s u 7 22 (.bin .mul 10 21) rfl rfl) (Graph.row wf s u 8 23 (.bin .add 1 22) rfl rfl) (Graph.row wf s u 23 38 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 39 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 25 40 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 26 41 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 10 ⟨.ge, 9, 38⟩ rfl) (h.get 11 ⟨.le, 9, 39⟩ rfl) (h.get 12 ⟨.ge, 10, 40⟩ rfl) (h.get 13 ⟨.le, 10, 41⟩ rfl) (h.get 14 ⟨.ge, 11, 41⟩ rfl) (h.get 15 ⟨.le, 11, 38⟩ rfl) (h.get 16 ⟨.ge, 12, 41⟩ rfl) (h.get 17 ⟨.le, 12, 38⟩ rfl) rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core4 (s1 s2 s3 u0 u1 u3 u4 x18 x19 x20 x24 x25 x26 x27 x28 x29 x38 x39 x40 x41 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex18 : x18 = (s2 - s1))
    (ex19 : x19 = (u3 * x18))
    (ex20 : x20 = (u0 * x19))
    (ex24 : x24 = (s3 - s2))
    (ex25 : x25 = (u4 * x24))
    (ex26 : x26 = (u0 * x25))
    (ex27 : x27 = (x26 - x20))
    (ex28 : x28 = (u1 * x27))
    (ex29 : x29 = (s2 + x28))
    (ex38 : x38 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g10 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g11 : u0 ≤ x39 + ((0:ℕ):ℝ)/2^0)
    (g12 : x40 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g13 : u1 ≤ x41 + ((0:ℕ):ℝ)/2^0)
    (g16 : x41 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g17 : u3 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g18 : x41 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g19 : u4 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s1 - s3))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (s1 - y2))
    (ey4 : y4 = (s2 - y3))
    (ey5 : y5 = (max y4 y1))
    (ey6 : y6 = (s2 - y5))
    : y6 ≤ x29 := by
  have h6 : (0:ℝ) ≤ -1 + u0 := by linear_combination g10 - ex38
  have h7 : (0:ℝ) ≤ 4 - u0 := by linear_combination g11 + ex39
  have h8 : (0:ℝ) ≤ -1/32 + u1 := by linear_combination g12 - ex40
  have h9 : (0:ℝ) ≤ 1/8 - u1 := by linear_combination g13 + ex41
  have h10 : (0:ℝ) ≤ -1/8 + u3 := by linear_combination g16 - ex41
  have h11 : (0:ℝ) ≤ 1 - u3 := by linear_combination g17 + ex38
  have h12 : (0:ℝ) ≤ -1/8 + u4 := by linear_combination g18 - ex41
  have h13 : (0:ℝ) ≤ 1 - u4 := by linear_combination g19 + ex38
  have h19 : x25 = -s2*u4 + s3*u4 := by linear_combination ex25 + (u4)*ex24
  have h20 : x26 = -s2*u0*u4 + s3*u0*u4 := by linear_combination ex26 + (u0)*h19
  have h21 : x19 = -s1*u3 + s2*u3 := by linear_combination ex19 + (u3)*ex18
  have h22 : x20 = -s1*u0*u3 + s2*u0*u3 := by linear_combination ex20 + (u0)*h21
  have h23 : x27 = s1*u0*u3 - s2*u0*u3 - s2*u0*u4 + s3*u0*u4 := by linear_combination ex27 + h20 - h22
  have h24 : x28 = s1*u0*u1*u3 - s2*u0*u1*u3 - s2*u0*u1*u4 + s3*u0*u1*u4 := by linear_combination ex28 + (u1)*h23
  have h25 : x29 = s1*u0*u1*u3 + s2 - s2*u0*u1*u3 - s2*u0*u1*u4 + s3*u0*u1*u4 := by linear_combination ex29 + h24
  have h28 : (0:ℝ) < u0 := by linear_combination h6
  have h29 : (0:ℝ) < u1 := by linear_combination h8
  have h30 : (0:ℝ) < u4 := by linear_combination h12
  have h31 : (0:ℝ) < u3 := by linear_combination h10
  have h32 : y6 ≤ s2 := by linear_combination ey6 + ((le_max_right y4 y1).trans_eq ey5.symm) - ey1
  have h33 : y6 ≤ y3 := by linear_combination ey6 + ((le_max_left y4 y1).trans_eq ey5.symm) - ey4
  have h34 : y3 ≤ s1 := by linear_combination ey3 + ((le_max_right y0 y1).trans_eq ey2.symm) - ey1
  have h35 : y6 ≤ s1 := le_trans h33 h34
  have h36 : y3 ≤ s3 := by linear_combination ey3 + ((le_max_left y0 y1).trans_eq ey2.symm) - ey0
  have h37 : y6 ≤ s3 := le_trans h33 h36
  have h38 : (0:ℝ) ≤ u0*u1*u4 := by linear_combination (mul_pos (mul_pos h28 h29) h30)
  have h39 : (0:ℝ) ≤ u0*u1*u3 := by linear_combination (mul_pos (mul_pos h28 h29) h31)
  have h40 : (0:ℝ) ≤ 1 - u0*u1*u3 - u0*u1*u4 := by linear_combination 1/2*h11 + 1/2*h13 + (mul_nonneg (mul_pos h29 h30).le h7) + (mul_nonneg (mul_pos h29 h31).le h7) + 4*(mul_nonneg h31.le h9) + 4*(mul_nonneg h30.le h9)
  have h41 : y6 ≤ x29 := by linear_combination -h25 + (mul_le_mul_of_nonneg_left h37 h38) + (mul_le_mul_of_nonneg_left h35 h39) + (mul_le_mul_of_nonneg_left h32 h40)
  exact h41

/-- node 2 respects the local minimum -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((s 2) - (max ((s 2) - ((s 1) - (max ((s 1) - (s 3)) (0:ℝ)))) (0:ℝ))) ≤ (n 2)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 3 rfl)]
  exact core4 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 9) (g.valR s u 10) (g.valR s u 12) (g.valR s u 13) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) _ (0:ℝ) _ _ _ _ _ (Graph.row wf s u 3 18 (.bin .sub 2 1) rfl rfl) (Graph.row wf s u 4 19 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 5 20 (.bin .mul 9 19) rfl rfl) (Graph.row wf s u 9 24 (.bin .sub 3 2) rfl rfl) (Graph.row wf s u 10 25 (.bin .mul 13 24) rfl rfl) (Graph.row wf s u 11 26 (.bin .mul 9 25) rfl rfl) (Graph.row wf s u 12 27 (.bin .sub 26 20) rfl rfl) (Graph.row wf s u 13 28 (.bin .mul 10 27) rfl rfl) (Graph.row wf s u 14 29 (.bin .add 2 28) rfl rfl) (Graph.row wf s u 23 38 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 39 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 25 40 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 26 41 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 10 ⟨.ge, 9, 38⟩ rfl) (h.get 11 ⟨.le, 9, 39⟩ rfl) (h.get 12 ⟨.ge, 10, 40⟩ rfl) (h.get 13 ⟨.le, 10, 41⟩ rfl) (h.get 16 ⟨.ge, 12, 41⟩ rfl) (h.get 17 ⟨.le, 12, 38⟩ rfl) (h.get 18 ⟨.ge, 13, 41⟩ rfl) (h.get 19 ⟨.le, 13, 38⟩ rfl) rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core5 (s1 s2 s3 u0 u1 u3 u4 x18 x19 x20 x24 x25 x26 x27 x28 x29 x38 x39 x40 x41 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex18 : x18 = (s2 - s1))
    (ex19 : x19 = (u3 * x18))
    (ex20 : x20 = (u0 * x19))
    (ex24 : x24 = (s3 - s2))
    (ex25 : x25 = (u4 * x24))
    (ex26 : x26 = (u0 * x25))
    (ex27 : x27 = (x26 - x20))
    (ex28 : x28 = (u1 * x27))
    (ex29 : x29 = (s2 + x28))
    (ex38 : x38 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g10 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g11 : u0 ≤ x39 + ((0:ℕ):ℝ)/2^0)
    (g12 : x40 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g13 : u1 ≤ x41 + ((0:ℕ):ℝ)/2^0)
    (g16 : x41 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g17 : u3 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g18 : x41 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g19 : u4 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s1 - s3))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (s3 + y2))
    (ey4 : y4 = (s2 - y3))
    (ey5 : y5 = (max y4 y1))
    (ey6 : y6 = (y3 + y5))
    : x29 ≤ y6 := by
  have h6 : (0:ℝ) ≤ -1 + u0 := by linear_combination g10 - ex38
  have h7 : (0:ℝ) ≤ 4 - u0 := by linear_combination g11 + ex39
  have h8 : (0:ℝ) ≤ -1/32 + u1 := by linear_combination g12 - ex40
  have h9 : (0:ℝ) ≤ 1/8 - u1 := by linear_combination g13 + ex41
  have h10 : (0:ℝ) ≤ -1/8 + u3 := by linear_combination g16 - ex41
  have h11 : (0:ℝ) ≤ 1 - u3 := by linear_combination g17 + ex38
  have h12 : (0:ℝ) ≤ -1/8 + u4 := by linear_combination g18 - ex41
  have h13 : (0:ℝ) ≤ 1 - u4 := by linear_combination g19 + ex38
  have h14 : x25 = -s2*u4 + s3*u4 := by linear_combination ex25 + (u4)*ex24
  have h15 : x26 = -s2*u0*u4 + s3*u0*u4 := by linear_combination ex26 + (u0)*h14
  have h16 : x19 = -s1*u3 + s2*u3 := by linear_combination ex19 + (u3)*ex18
  have h17 : x20 = -s1*u0*u3 + s2*u0*u3 := by linear_combination ex20 + (u0)*h16
  have h18 : x27 = s1*u0*u3 - s2*u0*u3 - s2*u0*u4 + s3*u0*u4 := by linear_combination ex27 + h15 - h17
  have h19 : x28 = s1*u0*u1*u3 - s2*u0*u1*u3 - s2*u0*u1*u4 + s3*u0*u1*u4 := by linear_combination ex28 + (u1)*h18
  have h20 : x29 = s1*u0*u1*u3 + s2 - s2*u0*u1*u3 - s2*u0*u1*u4 + s3*u0*u1*u4 := by linear_combination ex29 + h19
  have h29 : (0:ℝ) < u0 := by linear_combination h6
  have h30 : (0:ℝ) < u1 := by linear_combination h8
  have h31 : (0:ℝ) < u4 := by linear_combination h12
  have h32 : (0:ℝ) < u3 := by linear_combination h10
  have h33 : y3 ≤ y6 := by linear_combination -ey6 + ((le_max_right y4 y1).trans_eq ey5.symm) - ey1
  have h34 : s2 ≤ y6 := by linear_combination -ey6 + ((le_max_left y4 y1).trans_eq ey5.symm) - ey4
  have h35 : s3 ≤ y3 := by linear_combination -ey3 + ((le_max_right y0 y1).trans_eq ey2.symm) - ey1
  have h36 : s3 ≤ y6 := le_trans h35 h33
  have h37 : s1 ≤ y3 := by linear_combination -ey3 + ((le_max_left y0 y1).trans_eq ey2.symm) - ey0
  have h38 : s1 ≤ y6 := le_trans h37 h33
  have h39 : (0:ℝ) ≤ 1 - u0*u1*u3 - u0*u1*u4 := by linear_combination 1/2*h11 + 1/2*h13 + (mul_nonneg (mul_pos h30 h31).le h7) + (mul_nonneg (mul_pos h30 h32).le h7) + 4*(mul_nonneg h32.le h9) + 4*(mul_nonneg h31.le h9)
  have h40 : (0:ℝ) ≤ u0*u1*u3 := by linear_combination (mul_pos (mul_pos h29 h30) h32)
  have h41 : (0:ℝ) ≤ u0*u1*u4 := by linear_combination (mul_pos (mul_pos h29 h30) h31)
  have h42 : x29 ≤ y6 := by linear_combination h20 + (mul_le_mul_of_nonneg_left h34 h39) + (mul_le_mul_of_nonneg_left h38 h40) + (mul_le_mul_of_nonneg_left h36 h41)
  exact h42

/-- node 2 respects the local maximum -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 2) ≤ (((s 3) + (max ((s 1) - (s 3)) (0:ℝ))) + (max ((s 2) - ((s 3) + (max ((s 1) - (s 3)) (0:ℝ)))) (0:ℝ)))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core5 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 9) (g.valR s u 10) (g.valR s u 12) (g.valR s u 13) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) _ (0:ℝ) _ _ _ _ _ (Graph.row wf s u 3 18 (.bin .sub 2 1) rfl rfl) (Graph.row wf s u 4 19 (.bin .mul 12 18) rfl rfl) (Graph.row wf s u 5 20 (.bin .mul 9 19) rfl rfl) (Graph.row wf s u 9 24 (.bin .sub 3 2) rfl rfl) (Graph.row wf s u 10 25 (.bin .mul 13 24) rfl rfl) (Graph.row wf s u 11 26 (.bin .mul 9 25) rfl rfl) (Graph.row wf s u 12 27 (.bin .sub 26 20) rfl rfl) (Graph.row wf s u 13 28 (.bin .mul 10 27) rfl rfl) (Graph.row wf s u 14 29 (.bin .add 2 28) rfl rfl) (Graph.row wf s u 23 38 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 39 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 25 40 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 26 41 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 10 ⟨.ge, 9, 38⟩ rfl) (h.get 11 ⟨.le, 9, 39⟩ rfl) (h.get 12 ⟨.ge, 10, 40⟩ rfl) (h.get 13 ⟨.le, 10, 41⟩ rfl) (h.get 16 ⟨.ge, 12, 41⟩ rfl) (h.get 17 ⟨.le, 12, 38⟩ rfl) (h.get 18 ⟨.ge, 13, 41⟩ rfl) (h.get 19 ⟨.le, 13, 38⟩ rfl) rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core6 (s2 s3 s4 u0 u1 u4 u5 x24 x25 x26 x30 x31 x32 x33 x34 x35 x38 x39 x40 x41 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex24 : x24 = (s3 - s2))
    (ex25 : x25 = (u4 * x24))
    (ex26 : x26 = (u0 * x25))
    (ex30 : x30 = (s4 - s3))
    (ex31 : x31 = (u5 * x30))
    (ex32 : x32 = (u0 * x31))
    (ex33 : x33 = (x32 - x26))
    (ex34 : x34 = (u1 * x33))
    (ex35 : x35 = (s3 + x34))
    (ex38 : x38 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g10 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g11 : u0 ≤ x39 + ((0:ℕ):ℝ)/2^0)
    (g12 : x40 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g13 : u1 ≤ x41 + ((0:ℕ):ℝ)/2^0)
    (g18 : x41 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g19 : u4 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g20 : x41 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g21 : u5 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s2 - s4))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (s2 - y2))
    (ey4 : y4 = (s3 - y3))
    (ey5 : y5 = (max y4 y1))
    (ey6 : y6 = (s3 - y5))
    : y6 ≤ x35 := by
  have h6 : (0:ℝ) ≤ -1 + u0 := by linear_combination g10 - ex38
  have h7 : (0:ℝ) ≤ 4 - u0 := by linear_combination g11 + ex39
  have h8 : (0:ℝ) ≤ -1/32 + u1 := by linear_combination g12 - ex40
  have h9 : (0:ℝ) ≤ 1/8 - u1 := by linear_combination g13 + ex41
  have h10 : (0:ℝ) ≤ -1/8 + u4 := by linear_combination g18 - ex41
  have h11 : (0:ℝ) ≤ 1 - u4 := by linear_combination g19 + ex38
  have h12 : (0:ℝ) ≤ -1/8 + u5 := by linear_combination g20 - ex41
  have h13 : (0:ℝ) ≤ 1 - u5 := by linear_combination g21 + ex38
  have h19 : x31 = -s3*u5 + s4*u5 := by linear_combination ex31 + (u5)*ex30
  have h20 : x32 = -s3*u0*u5 + s4*u0*u5 := by linear_combination ex32 + (u0)*h19
  have h21 : x25 = -s2*u4 + s3*u4 := by linear_combination ex25 + (u4)*ex24
  have h22 : x26 = -s2*u0*u4 + s3*u0*u4 := by linear_combination ex26 + (u0)*h21
  have h23 : x33 = s2*u0*u4 - s3*u0*u4 - s3*u0*u5 + s4*u0*u5 := by linear_combination ex33 + h20 - h22
  have h24 : x34 = s2*u0*u1*u4 - s3*u0*u1*u4 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ex34 + (u1)*h23
  have h25 : x35 = s2*u0*u1*u4 + s3 - s3*u0*u1*u4 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ex35 + h24
  have h28 : (0:ℝ) < u0 := by linear_combination h6
  have h29 : (0:ℝ) < u1 := by linear_combination h8
  have h30 : (0:ℝ) < u5 := by linear_combination h12
  have h31 : (0:ℝ) < u4 := by linear_combination h10
  have h32 : y6 ≤ s3 := by linear_combination ey6 + ((le_max_right y4 y1).trans_eq ey5.symm) - ey1
  have h33 : y6 ≤ y3 := by linear_combination ey6 + ((le_max_left y4 y1).trans_eq ey5.symm) - ey4
  have h34 : y3 ≤ s2 := by linear_combination ey3 + ((le_max_right y0 y1).trans_eq ey2.symm) - ey1
  have h35 : y6 ≤ s2 := le_trans h33 h34
  have h36 : y3 ≤ s4 := by linear_combination ey3 + ((le_max_left y0 y1).trans_eq ey2.symm) - ey0
  have h37 : y6 ≤ s4 := le_trans h33 h36
  have h38 : (0:ℝ) ≤ u0*u1*u5 := by linear_combination (mul_pos (mul_pos h28 h29) h30)
  have h39 : (0:ℝ) ≤ u0*u1*u4 := by linear_combination (mul_pos (mul_pos h28 h29) h31)
  have h40 : (0:ℝ) ≤ 1 - u0*u1*u4 - u0*u1*u5 := by linear_combination 1/2*h11 + 1/2*h13 + (mul_nonneg (mul_pos h29 h30).le h7) + (mul_nonneg (mul_pos h29 h31).le h7) + 4*(mul_nonneg h31.le h9) + 4*(mul_nonneg h30.le h9)
  have h41 : y6 ≤ x35 := by linear_combination -h25 + (mul_le_mul_of_nonneg_left h37 h38) + (mul_le_mul_of_nonneg_left h35 h39) + (mul_le_mul_of_nonneg_left h32 h40)
  exact h41

/-- node 3 respects the local minimum -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((s 3) - (max ((s 3) - ((s 2) - (max ((s 2) - (s 4)) (0:ℝ)))) (0:ℝ))) ≤ (n 3)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 4 rfl)]
  exact core6 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 9) (g.valR s u 10) (g.valR s u 13) (g.valR s u 14) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) _ (0:ℝ) _ _ _ _ _ (Graph.row wf s u 9 24 (.bin .sub 3 2) rfl rfl) (Graph.row wf s u 10 25 (.bin .mul 13 24) rfl rfl) (Graph.row wf s u 11 26 (.bin .mul 9 25) rfl rfl) (Graph.row wf s u 15 30 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 16 31 (.bin .mul 14 30) rfl rfl) (Graph.row wf s u 17 32 (.bin .mul 9 31) rfl rfl) (Graph.row wf s u 18 33 (.bin .sub 32 26) rfl rfl) (Graph.row wf s u 19 34 (.bin .mul 10 33) rfl rfl) (Graph.row wf s u 20 35 (.bin .add 3 34) rfl rfl) (Graph.row wf s u 23 38 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 39 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 25 40 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 26 41 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 10 ⟨.ge, 9, 38⟩ rfl) (h.get 11 ⟨.le, 9, 39⟩ rfl) (h.get 12 ⟨.ge, 10, 40⟩ rfl) (h.get 13 ⟨.le, 10, 41⟩ rfl) (h.get 18 ⟨.ge, 13, 41⟩ rfl) (h.get 19 ⟨.le, 13, 38⟩ rfl) (h.get 20 ⟨.ge, 14, 41⟩ rfl) (h.get 21 ⟨.le, 14, 38⟩ rfl) rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core7 (s2 s3 s4 u0 u1 u4 u5 x24 x25 x26 x30 x31 x32 x33 x34 x35 x38 x39 x40 x41 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex24 : x24 = (s3 - s2))
    (ex25 : x25 = (u4 * x24))
    (ex26 : x26 = (u0 * x25))
    (ex30 : x30 = (s4 - s3))
    (ex31 : x31 = (u5 * x30))
    (ex32 : x32 = (u0 * x31))
    (ex33 : x33 = (x32 - x26))
    (ex34 : x34 = (u1 * x33))
    (ex35 : x35 = (s3 + x34))
    (ex38 : x38 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex39 : x39 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (ex41 : x41 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g10 : x38 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g11 : u0 ≤ x39 + ((0:ℕ):ℝ)/2^0)
    (g12 : x40 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g13 : u1 ≤ x41 + ((0:ℕ):ℝ)/2^0)
    (g18 : x41 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g19 : u4 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (g20 : x41 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g21 : u5 ≤ x38 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s2 - s4))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (s4 + y2))
    (ey4 : y4 = (s3 - y3))
    (ey5 : y5 = (max y4 y1))
    (ey6 : y6 = (y3 + y5))
    : x35 ≤ y6 := by
  have h6 : (0:ℝ) ≤ -1 + u0 := by linear_combination g10 - ex38
  have h7 : (0:ℝ) ≤ 4 - u0 := by linear_combination g11 + ex39
  have h8 : (0:ℝ) ≤ -1/32 + u1 := by linear_combination g12 - ex40
  have h9 : (0:ℝ) ≤ 1/8 - u1 := by linear_combination g13 + ex41
  have h10 : (0:ℝ) ≤ -1/8 + u4 := by linear_combination g18 - ex41
  have h11 : (0:ℝ) ≤ 1 - u4 := by linear_combination g19 + ex38
  have h12 : (0:ℝ) ≤ -1/8 + u5 := by linear_combination g20 - ex41
  have h13 : (0:ℝ) ≤ 1 - u5 := by linear_combination g21 + ex38
  have h14 : x31 = -s3*u5 + s4*u5 := by linear_combination ex31 + (u5)*ex30
  have h15 : x32 = -s3*u0*u5 + s4*u0*u5 := by linear_combination ex32 + (u0)*h14
  have h16 : x25 = -s2*u4 + s3*u4 := by linear_combination ex25 + (u4)*ex24
  have h17 : x26 = -s2*u0*u4 + s3*u0*u4 := by linear_combination ex26 + (u0)*h16
  have h18 : x33 = s2*u0*u4 - s3*u0*u4 - s3*u0*u5 + s4*u0*u5 := by linear_combination ex33 + h15 - h17
  have h19 : x34 = s2*u0*u1*u4 - s3*u0*u1*u4 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ex34 + (u1)*h18
  have h20 : x35 = s2*u0*u1*u4 + s3 - s3*u0*u1*u4 - s3*u0*u1*u5 + s4*u0*u1*u5 := by linear_combination ex35 + h19
  have h29 : (0:ℝ) < u0 := by linear_combination h6
  have h30 : (0:ℝ) < u1 := by linear_combination h8
  have h31 : (0:ℝ) < u5 := by linear_combination h12
  have h32 : (0:ℝ) < u4 := by linear_combination h10
  have h33 : y3 ≤ y6 := by linear_combination -ey6 + ((le_max_right y4 y1).trans_eq ey5.symm) - ey1
  have h34 : s3 ≤ y6 := by linear_combination -ey6 + ((le_max_left y4 y1).trans_eq ey5.symm) - ey4
  have h35 : s4 ≤ y3 := by linear_combination -ey3 + ((le_max_right y0 y1).trans_eq ey2.symm) - ey1
  have h36 : s4 ≤ y6 := le_trans h35 h33
  have h37 : s2 ≤ y3 := by linear_combination -ey3 + ((le_max_left y0 y1).trans_eq ey2.symm) - ey0
  have h38 : s2 ≤ y6 := le_trans h37 h33
  have h39 : (0:ℝ) ≤ 1 - u0*u1*u4 - u0*u1*u5 := by linear_combination 1/2*h11 + 1/2*h13 + (mul_nonneg (mul_pos h30 h31).le h7) + (mul_nonneg (mul_pos h30 h32).le h7) + 4*(mul_nonneg h32.le h9) + 4*(mul_nonneg h31.le h9)
  have h40 : (0:ℝ) ≤ u0*u1*u4 := by linear_combination (mul_pos (mul_pos h29 h30) h32)
  have h41 : (0:ℝ) ≤ u0*u1*u5 := by linear_combination (mul_pos (mul_pos h29 h30) h31)
  have h42 : x35 ≤ y6 := by linear_combination h20 + (mul_le_mul_of_nonneg_left h34 h39) + (mul_le_mul_of_nonneg_left h38 h40) + (mul_le_mul_of_nonneg_left h36 h41)
  exact h42

/-- node 3 respects the local maximum -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 3) ≤ (((s 4) + (max ((s 2) - (s 4)) (0:ℝ))) + (max ((s 3) - ((s 4) + (max ((s 2) - (s 4)) (0:ℝ)))) (0:ℝ)))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 3 rfl)]
  exact core7 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 9) (g.valR s u 10) (g.valR s u 13) (g.valR s u 14) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) _ (0:ℝ) _ _ _ _ _ (Graph.row wf s u 9 24 (.bin .sub 3 2) rfl rfl) (Graph.row wf s u 10 25 (.bin .mul 13 24) rfl rfl) (Graph.row wf s u 11 26 (.bin .mul 9 25) rfl rfl) (Graph.row wf s u 15 30 (.bin .sub 4 3) rfl rfl) (Graph.row wf s u 16 31 (.bin .mul 14 30) rfl rfl) (Graph.row wf s u 17 32 (.bin .mul 9 31) rfl rfl) (Graph.row wf s u 18 33 (.bin .sub 32 26) rfl rfl) (Graph.row wf s u 19 34 (.bin .mul 10 33) rfl rfl) (Graph.row wf s u 20 35 (.bin .add 3 34) rfl rfl) (Graph.row wf s u 23 38 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 24 39 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 25 40 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (Graph.row wf s u 26 41 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 10 ⟨.ge, 9, 38⟩ rfl) (h.get 11 ⟨.le, 9, 39⟩ rfl) (h.get 12 ⟨.ge, 10, 40⟩ rfl) (h.get 13 ⟨.le, 10, 41⟩ rfl) (h.get 18 ⟨.ge, 13, 41⟩ rfl) (h.get 19 ⟨.le, 13, 38⟩ rfl) (h.get 20 ⟨.ge, 14, 41⟩ rfl) (h.get 21 ⟨.le, 14, 38⟩ rfl) rfl (by norm_num) rfl rfl rfl rfl rfl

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

def gPlan : Near.Plan := (.leaf [.fwd 15 27])
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 851969, 68), (2, 851969, 68), (3, 851969, 68), (4, 0, 0), (5, 786433, 67), (6, 786433, 67), (7, 786433, 67), (8, 786433, 67)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (851969, 68), (851969, 68), (851969, 68), (0, 0), (786433, 67), (786433, 67), (786433, 67), (786433, 67)], [], 1, [(0, 0), (851969, 68), (851969, 68), (851969, 68), (0, 0), (786433, 67), (786433, 67), (786433, 67), (786433, 67)], []⟩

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
def stepSource : Source := ⟨9, 6, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .inp 2,
    .bin .sub 1 0,
    .bin .mul 5 6,
    .inp 0,
    .bin .mul 7 8,
    .inp 3,
    .bin .sub 2 1,
    .bin .mul 10 11,
    .bin .mul 8 12,
    .inp 4,
    .bin .sub 3 2,
    .bin .mul 14 15,
    .bin .mul 8 16,
    .inp 5,
    .bin .sub 4 3,
    .bin .mul 18 19,
    .bin .mul 8 20,
    .inp 1,
    .bin .sub 13 9,
    .bin .mul 22 23,
    .bin .add 1 24,
    .bin .sub 17 13,
    .bin .mul 22 26,
    .bin .add 2 27,
    .bin .sub 21 17,
    .bin .mul 22 29,
    .bin .add 3 30,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fa0000000000000 (1) 32,
    .lit 0x3fc0000000000000 (1) 8],
  [0, 25, 28, 31, 4, 9, 13, 17, 21], [⟨.ge, 0, 32⟩, ⟨.le, 0, 33⟩, ⟨.ge, 1, 32⟩, ⟨.le, 1, 33⟩, ⟨.ge, 2, 32⟩, ⟨.le, 2, 33⟩, ⟨.ge, 3, 32⟩, ⟨.le, 3, 33⟩, ⟨.ge, 4, 32⟩, ⟨.le, 4, 33⟩, ⟨.ge, 8, 34⟩, ⟨.le, 8, 35⟩, ⟨.ge, 22, 36⟩, ⟨.le, 22, 37⟩, ⟨.ge, 5, 37⟩, ⟨.le, 5, 34⟩, ⟨.ge, 10, 37⟩, ⟨.le, 10, 34⟩, ⟨.ge, 14, 37⟩, ⟨.le, 14, 34⟩, ⟨.ge, 18, 37⟩, ⟨.le, 18, 34⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 11, 15, 16, 9, 17, 12, 18, 19, 20, 13, 24, 25, 26, 14, 30, 31, 32, 10, 21, 22, 23, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
