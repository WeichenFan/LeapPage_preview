import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨5, 4, [
    .lit 0x4136e36000000000 (1500000) 1,
    .bin .mul 5 9,
    .bin .mul 6 10,
    .una .neg 11,
    .lit 0x3f35d867c3ece2a5 (3333333333333333) 10000000000000000000,
    .bin .mul 12 13,
    .lit 0x3f80000000000000 (1) 128,
    .bin .mul 14 15,
    .bin .add 1 16,
    .lit 0xbfbeb851eb851eb8 (-1080863910568919) 9007199254740992,
    .bin .max 7 18,
    .lit 0x3fbeb851eb851eb8 (1080863910568919) 9007199254740992,
    .bin .min 19 20,
    .bin .sub 21 2,
    .lit 0x3fb7d16dcf69ea89 (9303938211261643) 100000000000000000,
    .bin .mul 22 23,
    .lit 0xbf53333333333333 (-5404319552844595) 4611686018427387904,
    .bin .max 24 25,
    .lit 0x3f53333333333333 (5404319552844595) 4611686018427387904,
    .bin .min 26 27,
    .bin .add 2 28,
    .bin .max 8 18,
    .bin .min 30 20,
    .bin .sub 31 3,
    .bin .mul 23 32,
    .bin .max 33 25,
    .bin .min 34 27,
    .bin .add 3 35,
    .bin .add 4 15,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x4170000000000000 (16777216) 1,
    .lit 0xbfc0000000000000 (-1) 8,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x0000000000000000 (0) 1],
  [0, 17, 29, 36, 37], [⟨.ge, 0, 38⟩, ⟨.le, 0, 39⟩, ⟨.ge, 1, 40⟩, ⟨.le, 1, 41⟩, ⟨.ge, 2, 42⟩, ⟨.le, 2, 43⟩, ⟨.ge, 3, 42⟩, ⟨.le, 3, 43⟩, ⟨.ge, 4, 44⟩, ⟨.le, 4, 40⟩, ⟨.ge, 5, 44⟩, ⟨.le, 5, 39⟩, ⟨.ge, 6, 44⟩, ⟨.le, 6, 39⟩, ⟨.ge, 7, 42⟩, ⟨.le, 7, 43⟩, ⟨.ge, 8, 42⟩, ⟨.le, 8, 43⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 102, 141, 36, [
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
    .ldF 21 7 0,
    .ldF 137 7 8,
    .ldF 138 7 16,
    .ldF 139 7 24,
    .ldF 140 7 32,
    .cvta 14 2,
    .madw 16 1 32 14,
    .ldF 26 16 0,
    .ldF 27 16 8,
    .ldF 28 16 16,
    .ldF 29 16 24,
    .immF 32 4699193262664056832,
    .bin .mul 30 26 32,
    .bin .mul 33 27 30,
    .una .neg 36 33,
    .immF 40 4554784538335437477,
    .bin .mul 38 36 40,
    .immF 43 4575657221408423936,
    .bin .mul 41 38 43,
    .immF 52 13816683368802492088,
    .bin .max 44 28 52,
    .immF 55 4593311331947716280,
    .bin .min 47 44 55,
    .bin .max 50 29 52,
    .bin .min 53 50 55,
    .immF 57 13830554455654793216,
    .bit .ge 15 21 57,
    .imm32 101 1,
    .and32 16 101 15,
    .immF 67 4607182418800017408,
    .bit .le 19 21 67,
    .and32 20 16 19,
    .immF 65 0,
    .bit .ge 23 26 65,
    .and32 24 20 23,
    .bit .le 27 26 67,
    .and32 28 24 27,
    .bit .ge 31 27 65,
    .and32 32 28 31,
    .bit .le 35 27 67,
    .and32 36 32 35,
    .immF 73 13817043656772681728,
    .bit .ge 39 28 73,
    .and32 40 36 39,
    .immF 75 4593671619917905920,
    .bit .le 43 28 75,
    .and32 44 40 43,
    .bit .ge 47 29 73,
    .and32 48 44 47,
    .bit .le 51 29 75,
    .and32 52 48 51,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 101 1,
    .imm32 99 0,
    .movF 133 140,
    .movF 134 139,
    .movF 135 138,
    .movF 136 137], .next⟩,
  ⟨some 3, true, [
    .and32 58 101 52,
    .bin .add 137 136 41,
    .bin .sub 79 47 135,
    .immF 98 4591368614688975497,
    .bin .mul 82 79 98,
    .immF 102 13786419179306562355,
    .bin .max 85 82 102,
    .immF 105 4563047142451786547,
    .bin .min 88 85 105,
    .bin .add 138 135 88,
    .bin .sub 94 53 134,
    .bin .mul 97 98 94,
    .bin .max 100 97 102,
    .bin .min 103 100 105,
    .bin .add 139 134 103,
    .immF 111 4575657221408423936,
    .bin .add 140 133 111,
    .immF 127 4652218415073722368,
    .bit .ge 61 136 127,
    .and32 62 58 61,
    .immF 115 4715268809856909312,
    .bit .le 65 136 115,
    .and32 66 62 65,
    .immF 121 13817043656772681728,
    .bit .ge 69 135 121,
    .and32 70 66 69,
    .immF 123 4593671619917905920,
    .bit .le 73 135 123,
    .and32 74 70 73,
    .bit .ge 77 134 121,
    .and32 78 74 77,
    .bit .le 81 134 123,
    .and32 82 78 81,
    .immF 125 0,
    .bit .ge 85 133 125,
    .and32 86 82 85,
    .bit .le 89 133 127,
    .and32 101 86 89,
    .add32 99 99 1,
    .setpR .lt 3 99 8,
    .movF 133 140,
    .movF 134 139,
    .movF 135 138,
    .movF 136 137], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 22 3,
    .madw 24 1 40 22,
    .cvta 26 4,
    .madw 28 1 4 26,
    .stF 24 0 21,
    .stF 24 8 137,
    .stF 24 16 138,
    .stF 24 24 139,
    .stF 24 32 140,
    .st32 28 0 101], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 27, 30, 31, 38, 39, 40, 41, 42, 43, 44],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 0, 0, 5, 6, 7, 8, 0, 10, 11, 12, 0, 14, 0, 16, 0, 19, 0, 21, 30, 31, 0, 0, 0, 0, 0, 1, 0, 0, 10, 0, 11, 0, 12, 0, 13, 0, 0, 14, 0, 0, 15, 0, 16, 0, 17, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 17, 22, 0, 24, 0, 26, 0, 28, 29, 32, 33, 34, 35, 36, 0, 37, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 6, 0, 7, 0, 0, 8, 0, 9, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(136, (.val 1)), (41, (.val 16)), (47, (.val 21)), (135, (.val 2)), (53, (.val 31)), (134, (.val 3)), (133, (.val 4)), (21, (.val 0))], [(101, (.flg true 0)), (52, (.flg false 261123)), (99, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(21, (.val 0)), (137, (.val 1)), (138, (.val 2)), (139, (.val 3)), (140, (.val 4))], [(1, .env), (101, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s4 x15 x37 y0 y1 : ℝ)
    (ex15 : x15 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex37 : x37 = (s4 + x15))
    (ey0 : y0 = (x37 - s4))
    (ey1 : y1 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    : y0 = y1 := by
  have h2 : x37 = 1/128 + s4 := by linear_combination ex37 + ex15
  have h3 : y0 = 1/128 := by linear_combination ey0 + h2
  have h4 : y0 = y1 := by linear_combination h3 - ey1
  exact h4

/-- clock increment -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 4) - (s 4)) = (1/128:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 4 rfl)]
  exact core0 (g.valR s u 4) (g.valR s u 15) (g.valR s u 37) _ (1/128:ℝ) (Graph.row wf s u 6 15 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 28 37 (.bin .add 4 15) rfl rfl) rfl (by norm_num)

theorem core1 (s1 u0 u1 x9 x10 x11 x12 x13 x14 x15 x16 x17 y0 y1 y2 y3 : ℝ)
    (ex9 : x9 = ((1500000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (u0 * x9))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (-x11))
    (ex13 : x13 = ((3333333333333333:ℤ):ℝ)/((10000000000000000000:ℕ):ℝ))
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (s1 + x16))
    (ey0 : y0 = (s1 - x17))
    (ey1 : y1 = ((9999999999999999:ℤ):ℝ)/((2560000000000000:ℕ):ℝ))
    (ey2 : y2 = (u0 * u1))
    (ey3 : y3 = (y1 * y2))
    : y0 = y3 := by
  have h6 : x10 = 1500000*u0 := by linear_combination ex10 + (u0)*ex9
  have h7 : x11 = 1500000*u0*u1 := by linear_combination ex11 + (u1)*h6
  have h8 : x12 = -1500000*u0*u1 := by linear_combination ex12 - h7
  have h9 : x14 = -9999999999999999/20000000000000*u0*u1 := by linear_combination ex14 + (x13)*h8 + (-1500000*u0*u1)*ex13
  have h10 : x16 = -9999999999999999/2560000000000000*u0*u1 := by linear_combination ex16 + (x15)*h9 + (-9999999999999999/20000000000000*u0*u1)*ex15
  have h11 : x17 = s1 - 9999999999999999/2560000000000000*u0*u1 := by linear_combination ex17 + h10
  have h12 : y0 = 9999999999999999/2560000000000000*u0*u1 := by linear_combination ey0 - h11
  have h13 : y3 = 9999999999999999/2560000000000000*u0*u1 := by linear_combination ey3 + (y2)*ey1 + (9999999999999999/2560000000000000)*ey2
  have h14 : y0 = y3 := by linear_combination h12 - h13
  exact h14

/-- mass balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((s 1) - (n 1)) = ((9999999999999999/2560000000000000:ℝ) * ((u 0) * (u 1)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 5 rfl rfl), ← (Graph.input wf s u 1 6 rfl rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 5) (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) _ (9999999999999999/2560000000000000:ℝ) _ _ (Graph.row wf s u 0 9 (.lit 0x4136e36000000000 (1500000) 1) rfl rfl) (Graph.row wf s u 1 10 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 2 11 (.bin .mul 6 10) rfl rfl) (Graph.row wf s u 3 12 (.una .neg 11) rfl rfl) (Graph.row wf s u 4 13 (.lit 0x3f35d867c3ece2a5 (3333333333333333) 10000000000000000000) rfl rfl) (Graph.row wf s u 5 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 6 15 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 8 17 (.bin .add 1 16) rfl rfl) rfl (by norm_num) rfl rfl

theorem core2 (s1 u0 u1 x9 x10 x11 x12 x13 x14 x15 x16 x17 x39 x44 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : ℝ)
    (ex9 : x9 = ((1500000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (u0 * x9))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (-x11))
    (ex13 : x13 = ((3333333333333333:ℤ):ℝ)/((10000000000000000000:ℕ):ℝ))
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (s1 + x16))
    (ex39 : x39 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g10 : x44 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g11 : u0 ≤ x39 + ((0:ℕ):ℝ)/2^0)
    (g13 : u1 ≤ x39 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((9999999999999999:ℤ):ℝ)/((2560000000000000:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y1 - u0))
    (ey3 : y3 = |y2|)
    (ey4 : y4 = |u0|)
    (ey5 : y5 = (y1 - u1))
    (ey6 : y6 = |y5|)
    (ey7 : y7 = (y4 * y6))
    (ey8 : y8 = (y3 + y7))
    (ey9 : y9 = ((2611440000000000001:ℤ):ℝ)/((2560000000000000:ℕ):ℝ))
    (ey10 : y10 = (y0 * y8))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (x17 - y11))
    (ey13 : y13 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey14 : y14 = (s1 - y13))
    : y12 = y14 := by
  have h2 : (0:ℝ) ≤ u0 := by linear_combination g10 - ex44
  have h3 : (0:ℝ) ≤ 1 - u0 := by linear_combination g11 + ex39
  have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g13 + ex39
  have h6 : y2 = 1 - u0 := by linear_combination ey2 + ey1
  have h7 : 0 ≤ y2 := by linear_combination h3 - h6
  have h8 : 0 ≤ u0 := by linear_combination h2
  have h9 : y5 = 1 - u1 := by linear_combination ey5 + ey1
  have h10 : 0 ≤ y5 := by linear_combination h5 - h9
  have h11 : x10 = 1500000*u0 := by linear_combination ex10 + (u0)*ex9
  have h12 : x11 = 1500000*u0*u1 := by linear_combination ex11 + (u1)*h11
  have h13 : x12 = -1500000*u0*u1 := by linear_combination ex12 - h12
  have h14 : x14 = -9999999999999999/20000000000000*u0*u1 := by linear_combination ex14 + (x13)*h13 + (-1500000*u0*u1)*ex13
  have h15 : x16 = -9999999999999999/2560000000000000*u0*u1 := by linear_combination ex16 + (x15)*h14 + (-9999999999999999/20000000000000*u0*u1)*ex15
  have h16 : x17 = s1 - 9999999999999999/2560000000000000*u0*u1 := by linear_combination ex17 + h15
  have h17 : y6 = 1 - u1 := by linear_combination (abs_yes ey6 h10) + h9
  have h18 : y7 = u0 - u0*u1 := by linear_combination ey7 + (y6)*(abs_yes ey4 h8) + (u0)*h17
  have h19 : y3 = 1 - u0 := by linear_combination (abs_yes ey3 h7) + h6
  have h20 : y8 = 1 - u0*u1 := by linear_combination ey8 + h19 + h18
  have h21 : y10 = 9999999999999999/2560000000000000 - 9999999999999999/2560000000000000*u0*u1 := by linear_combination ey10 + (y8)*ey0 + (9999999999999999/2560000000000000)*h20
  have h22 : y11 = 1024 - 9999999999999999/2560000000000000*u0*u1 := by linear_combination ey11 + ey9 + h21
  have h23 : y12 = -1024 + s1 := by linear_combination ey12 + h16 - h22
  have h24 : y14 = -1024 + s1 := by linear_combination ey14 - ey13
  have h25 : y12 = y14 := by linear_combination h23 - h24
  exact h25

/-- mass margin identity -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 1) - ((2611440000000000001/2560000000000000:ℝ) + ((9999999999999999/2560000000000000:ℝ) * (|((1:ℝ) - (u 0))| + (|(u 0)| * |((1:ℝ) - (u 1))|))))) = ((s 1) - (1024:ℝ))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 5 rfl rfl), ← (Graph.input wf s u 1 6 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 5) (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 39) (g.valR s u 44) (9999999999999999/2560000000000000:ℝ) (1:ℝ) _ _ _ _ _ _ _ (2611440000000000001/2560000000000000:ℝ) _ _ _ (1024:ℝ) _ (Graph.row wf s u 0 9 (.lit 0x4136e36000000000 (1500000) 1) rfl rfl) (Graph.row wf s u 1 10 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 2 11 (.bin .mul 6 10) rfl rfl) (Graph.row wf s u 3 12 (.una .neg 11) rfl rfl) (Graph.row wf s u 4 13 (.lit 0x3f35d867c3ece2a5 (3333333333333333) 10000000000000000000) rfl rfl) (Graph.row wf s u 5 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 6 15 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 8 17 (.bin .add 1 16) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 35 44 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 10 ⟨.ge, 5, 44⟩ rfl) (h.get 11 ⟨.le, 5, 39⟩ rfl) (h.get 13 ⟨.le, 6, 39⟩ rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl (by norm_num) rfl

theorem core3 (s1 u0 u1 x9 x10 x11 x12 x13 x14 x15 x16 x17 x39 x40 x44 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex9 : x9 = ((1500000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (u0 * x9))
    (ex11 : x11 = (u1 * x10))
    (ex12 : x12 = (-x11))
    (ex13 : x13 = ((3333333333333333:ℤ):ℝ)/((10000000000000000000:ℕ):ℝ))
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (s1 + x16))
    (ex39 : x39 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex44 : x44 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x40 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g10 : x44 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g11 : u0 ≤ x39 + ((0:ℕ):ℝ)/2^0)
    (g13 : u1 ≤ x39 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((9999999999999999:ℤ):ℝ)/((2560000000000000:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y1 - u0))
    (ey3 : y3 = |y2|)
    (ey4 : y4 = |u0|)
    (ey5 : y5 = (y1 - u1))
    (ey6 : y6 = |y5|)
    (ey7 : y7 = (y4 * y6))
    (ey8 : y8 = (y3 + y7))
    (ey9 : y9 = ((2611440000000000001:ℤ):ℝ)/((2560000000000000:ℕ):ℝ))
    (ey10 : y10 = (y0 * y8))
    (ey11 : y11 = (y9 + y10))
    : y11 ≤ x17 := by
  have h0 : (0:ℝ) ≤ -1024 + s1 := by linear_combination g2 - ex40
  have h2 : (0:ℝ) ≤ u0 := by linear_combination g10 - ex44
  have h3 : (0:ℝ) ≤ 1 - u0 := by linear_combination g11 + ex39
  have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g13 + ex39
  have h6 : y2 = 1 - u0 := by linear_combination ey2 + ey1
  have h7 : 0 ≤ y2 := by linear_combination h3 - h6
  have h8 : 0 ≤ u0 := by linear_combination h2
  have h9 : y5 = 1 - u1 := by linear_combination ey5 + ey1
  have h10 : 0 ≤ y5 := by linear_combination h5 - h9
  have h11 : y3 = 1 - u0 := by linear_combination (abs_yes ey3 h7) + h6
  have h12 : y6 = 1 - u1 := by linear_combination (abs_yes ey6 h10) + h9
  have h13 : y7 = u0 - u0*u1 := by linear_combination ey7 + (y6)*(abs_yes ey4 h8) + (u0)*h12
  have h14 : y8 = 1 - u0*u1 := by linear_combination ey8 + h11 + h13
  have h15 : y10 = 9999999999999999/2560000000000000 - 9999999999999999/2560000000000000*u0*u1 := by linear_combination ey10 + (y8)*ey0 + (9999999999999999/2560000000000000)*h14
  have h16 : y11 = 1024 - 9999999999999999/2560000000000000*u0*u1 := by linear_combination ey11 + ey9 + h15
  have h17 : x10 = 1500000*u0 := by linear_combination ex10 + (u0)*ex9
  have h18 : x11 = 1500000*u0*u1 := by linear_combination ex11 + (u1)*h17
  have h19 : x12 = -1500000*u0*u1 := by linear_combination ex12 - h18
  have h20 : x14 = -9999999999999999/20000000000000*u0*u1 := by linear_combination ex14 + (x13)*h19 + (-1500000*u0*u1)*ex13
  have h21 : x16 = -9999999999999999/2560000000000000*u0*u1 := by linear_combination ex16 + (x15)*h20 + (-9999999999999999/20000000000000*u0*u1)*ex15
  have h22 : x17 = s1 - 9999999999999999/2560000000000000*u0*u1 := by linear_combination ex17 + h21
  have h23 : y11 ≤ x17 := by linear_combination h0 + h16 - h22
  exact h23

/-- mass stays positive -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((2611440000000000001/2560000000000000:ℝ) + ((9999999999999999/2560000000000000:ℝ) * (|((1:ℝ) - (u 0))| + (|(u 0)| * |((1:ℝ) - (u 1))|)))) ≤ (n 1)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 5 rfl rfl), ← (Graph.input wf s u 1 6 rfl rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 5) (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 39) (g.valR s u 40) (g.valR s u 44) (9999999999999999/2560000000000000:ℝ) (1:ℝ) _ _ _ _ _ _ _ (2611440000000000001/2560000000000000:ℝ) _ _ (Graph.row wf s u 0 9 (.lit 0x4136e36000000000 (1500000) 1) rfl rfl) (Graph.row wf s u 1 10 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 2 11 (.bin .mul 6 10) rfl rfl) (Graph.row wf s u 3 12 (.una .neg 11) rfl rfl) (Graph.row wf s u 4 13 (.lit 0x3f35d867c3ece2a5 (3333333333333333) 10000000000000000000) rfl rfl) (Graph.row wf s u 5 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 6 15 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 8 17 (.bin .add 1 16) rfl rfl) (Graph.row wf s u 30 39 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 31 40 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (Graph.row wf s u 35 44 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 40⟩ rfl) (h.get 10 ⟨.ge, 5, 44⟩ rfl) (h.get 11 ⟨.le, 5, 39⟩ rfl) (h.get 13 ⟨.le, 6, 39⟩ rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl

theorem core4 (s0 n0 : ℝ)
    (en0 : n0 = s0)
    : n0 = s0 := by
  have h2 : n0 = s0 := by linear_combination en0
  exact h2

/-- z angular rate conserved -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 0) = (s 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 0 rfl)]
  exact core4 (g.valR s u 0) _ rfl

theorem core5 (s2 u2 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x42 x43 y0 y1 y2 : ℝ)
    (ex18 : x18 = ((-1080863910568919:ℤ):ℝ)/((9007199254740992:ℕ):ℝ))
    (ex19 : x19 = (max u2 x18))
    (ex20 : x20 = ((1080863910568919:ℤ):ℝ)/((9007199254740992:ℕ):ℝ))
    (ex21 : x21 = (min x19 x20))
    (ex22 : x22 = (x21 - s2))
    (ex23 : x23 = ((9303938211261643:ℤ):ℝ)/((100000000000000000:ℕ):ℝ))
    (ex24 : x24 = (x22 * x23))
    (ex25 : x25 = ((-5404319552844595:ℤ):ℝ)/((4611686018427387904:ℕ):ℝ))
    (ex26 : x26 = (max x24 x25))
    (ex27 : x27 = ((5404319552844595:ℤ):ℝ)/((4611686018427387904:ℕ):ℝ))
    (ex28 : x28 = (min x26 x27))
    (ex29 : x29 = (s2 + x28))
    (ex42 : x42 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex43 : x43 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g4 : x42 ≤ s2 + ((0:ℕ):ℝ)/2^0)
    (g5 : s2 ≤ x43 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x29 - s2))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((5404319552844595:ℤ):ℝ)/((4611686018427387904:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge u2 x18 with c0 | c0
  · rcases lt_or_ge x24 x25 with c1 | c1
    · have h12 : x26 = -5404319552844595/4611686018427387904 := by linear_combination (max_no ex26 c1.le) + ex25
      have h13 : (0:ℝ) ≤ 5404319552844595/2305843009213693952 := by norm_num
      have h14 : x26 ≤ x27 := by linear_combination h13 + h12 - ex27
      have h15 : x28 = -5404319552844595/4611686018427387904 := by linear_combination (min_no ex28 h14) + h12
      have h16 : x29 = -5404319552844595/4611686018427387904 + s2 := by linear_combination ex29 + h15
      have h17 : y0 = -5404319552844595/4611686018427387904 := by linear_combination ey0 + h16
      have h18 : (0:ℝ) ≤ 5404319552844595/4611686018427387904 := by norm_num
      have h19 : y0 ≤ 0 := by linear_combination h18 + h17
      have h20 : y1 = 5404319552844595/4611686018427387904 := by linear_combination (abs_no ey1 h19) - h17
      have h21 : (0:ℝ) ≤ 0 := by norm_num
      have h22 : y1 ≤ y2 := by linear_combination h21 + h20 - ey2
      exact h22
    · rcases lt_or_ge y0 0 with c2 | c2
      · have h0 : (0:ℝ) ≤ 1/8 + s2 := by linear_combination g4 - ex42
        have h5 : x19 = -1080863910568919/9007199254740992 := by linear_combination (max_no ex19 c0.le) + ex18
        have h6 : (0:ℝ) ≤ 1080863910568919/4503599627370496 := by norm_num
        have h7 : x19 ≤ x20 := by linear_combination h6 + h5 - ex20
        have h8 : x21 = -1080863910568919/9007199254740992 := by linear_combination (min_no ex21 h7) + h5
        have h9 : x22 = -1080863910568919/9007199254740992 - s2 := by linear_combination ex22 + h8
        have h10 : x24 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination ex24 + (x23)*h9 + (-1080863910568919/9007199254740992 - s2)*ex23
        have h11 : (0:ℝ) ≤ -9000759876050892748279392673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination c1 - ex25 + h10
        have h12 : x26 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination (max_yes ex26 c1) + h10
        have h13 : (0:ℝ) ≤ 11111822201380812670154392673917/900719925474099200000000000000000 + 9303938211261643/100000000000000000*s2 := by linear_combination 9303938211261643/100000000000000000*h0
        have h14 : x26 ≤ x27 := by linear_combination h13 + h12 - ex27
        have h15 : x28 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination (min_no ex28 h14) + h12
        have h16 : x29 = -10056291038715852709216892673917/900719925474099200000000000000000 + 90696061788738357/100000000000000000*s2 := by linear_combination ex29 + h15
        have h17 : y0 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination ey0 + h16
        have h19 : y1 = 10056291038715852709216892673917/900719925474099200000000000000000 + 9303938211261643/100000000000000000*s2 := by linear_combination (abs_no ey1 c2.le) - h17
        have h20 : y1 ≤ y2 := by linear_combination h11 + h19 - ey2
        exact h20
      · have h0 : (0:ℝ) ≤ 1/8 + s2 := by linear_combination g4 - ex42
        have h5 : x19 = -1080863910568919/9007199254740992 := by linear_combination (max_no ex19 c0.le) + ex18
        have h6 : (0:ℝ) ≤ 1080863910568919/4503599627370496 := by norm_num
        have h7 : x19 ≤ x20 := by linear_combination h6 + h5 - ex20
        have h8 : x21 = -1080863910568919/9007199254740992 := by linear_combination (min_no ex21 h7) + h5
        have h9 : x22 = -1080863910568919/9007199254740992 - s2 := by linear_combination ex22 + h8
        have h10 : x24 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination ex24 + (x23)*h9 + (-1080863910568919/9007199254740992 - s2)*ex23
        have h12 : x26 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination (max_yes ex26 c1) + h10
        have h13 : (0:ℝ) ≤ 11111822201380812670154392673917/900719925474099200000000000000000 + 9303938211261643/100000000000000000*s2 := by linear_combination 9303938211261643/100000000000000000*h0
        have h14 : x26 ≤ x27 := by linear_combination h13 + h12 - ex27
        have h15 : x28 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination (min_no ex28 h14) + h12
        have h16 : x29 = -10056291038715852709216892673917/900719925474099200000000000000000 + 90696061788738357/100000000000000000*s2 := by linear_combination ex29 + h15
        have h17 : y0 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination ey0 + h16
        have h19 : y1 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination (abs_yes ey1 c2) + h17
        have h20 : y1 ≤ y2 := by linear_combination h13 + h19 - ey2
        exact h20
  · rcases lt_or_ge x19 x20 with c1 | c1
    · rcases lt_or_ge x24 x25 with c2 | c2
      · have h10 : x26 = -5404319552844595/4611686018427387904 := by linear_combination (max_no ex26 c2.le) + ex25
        have h11 : (0:ℝ) ≤ 5404319552844595/2305843009213693952 := by norm_num
        have h12 : x26 ≤ x27 := by linear_combination h11 + h10 - ex27
        have h13 : x28 = -5404319552844595/4611686018427387904 := by linear_combination (min_no ex28 h12) + h10
        have h14 : x29 = -5404319552844595/4611686018427387904 + s2 := by linear_combination ex29 + h13
        have h15 : y0 = -5404319552844595/4611686018427387904 := by linear_combination ey0 + h14
        have h16 : (0:ℝ) ≤ 5404319552844595/4611686018427387904 := by norm_num
        have h17 : y0 ≤ 0 := by linear_combination h16 + h15
        have h18 : y1 = 5404319552844595/4611686018427387904 := by linear_combination (abs_no ey1 h17) - h15
        have h19 : (0:ℝ) ≤ 0 := by norm_num
        have h20 : y1 ≤ y2 := by linear_combination h19 + h18 - ey2
        exact h20
      · rcases lt_or_ge x26 x27 with c3 | c3
        · rcases lt_or_ge y0 0 with c4 | c4
          · have h6 : x21 = u2 := by linear_combination (min_no ex21 c1.le) + (max_yes ex19 c0)
            have h7 : x22 = -s2 + u2 := by linear_combination ex22 + h6
            have h8 : x24 = -9303938211261643/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination ex24 + (x23)*h7 + (-s2 + u2)*ex23
            have h9 : (0:ℝ) ≤ 5404319552844595/4611686018427387904 - 9303938211261643/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination c2 - ex25 + h8
            have h10 : x26 = -9303938211261643/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination (max_yes ex26 c2) + h8
            have h12 : x28 = -9303938211261643/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination (min_no ex28 c3.le) + h10
            have h13 : x29 = 90696061788738357/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination ex29 + h12
            have h14 : y0 = -9303938211261643/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination ey0 + h13
            have h16 : y1 = 9303938211261643/100000000000000000*s2 - 9303938211261643/100000000000000000*u2 := by linear_combination (abs_no ey1 c4.le) - h14
            have h17 : y1 ≤ y2 := by linear_combination h9 + h16 - ey2
            exact h17
          · have h6 : x21 = u2 := by linear_combination (min_no ex21 c1.le) + (max_yes ex19 c0)
            have h7 : x22 = -s2 + u2 := by linear_combination ex22 + h6
            have h8 : x24 = -9303938211261643/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination ex24 + (x23)*h7 + (-s2 + u2)*ex23
            have h10 : x26 = -9303938211261643/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination (max_yes ex26 c2) + h8
            have h11 : (0:ℝ) < 5404319552844595/4611686018427387904 + 9303938211261643/100000000000000000*s2 - 9303938211261643/100000000000000000*u2 := by linear_combination c3 - h10 + ex27
            have h12 : x28 = -9303938211261643/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination (min_no ex28 c3.le) + h10
            have h13 : x29 = 90696061788738357/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination ex29 + h12
            have h14 : y0 = -9303938211261643/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination ey0 + h13
            have h16 : y1 = -9303938211261643/100000000000000000*s2 + 9303938211261643/100000000000000000*u2 := by linear_combination (abs_yes ey1 c4) + h14
            have h17 : y1 ≤ y2 := by linear_combination h11.le + h16 - ey2
            exact h17
        · have h12 : x28 = 5404319552844595/4611686018427387904 := by linear_combination (min_yes ex28 c3) + ex27
          have h13 : x29 = 5404319552844595/4611686018427387904 + s2 := by linear_combination ex29 + h12
          have h14 : y0 = 5404319552844595/4611686018427387904 := by linear_combination ey0 + h13
          have h15 : (0:ℝ) ≤ 5404319552844595/4611686018427387904 := by norm_num
          have h16 : 0 ≤ y0 := by linear_combination h15 - h14
          have h17 : y1 = 5404319552844595/4611686018427387904 := by linear_combination (abs_yes ey1 h16) + h14
          have h18 : (0:ℝ) ≤ 0 := by norm_num
          have h19 : y1 ≤ y2 := by linear_combination h18 + h17 - ey2
          exact h19
    · rcases lt_or_ge x26 x27 with c2 | c2
      · rcases lt_or_ge y0 0 with c3 | c3
        · have h1 : (0:ℝ) ≤ 1/8 - s2 := by linear_combination g5 + ex43
          have h6 : x21 = 1080863910568919/9007199254740992 := by linear_combination (min_yes ex21 c1) + ex20
          have h7 : x22 = 1080863910568919/9007199254740992 - s2 := by linear_combination ex22 + h6
          have h8 : x24 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination ex24 + (x23)*h7 + (1080863910568919/9007199254740992 - s2)*ex23
          have h9 : (0:ℝ) ≤ 11111822201380812670154392673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination 9303938211261643/100000000000000000*h1
          have h10 : x25 ≤ x24 := by linear_combination h9 + ex25 - h8
          have h11 : x26 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination (max_yes ex26 h10) + h8
          have h13 : x28 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination (min_no ex28 c2.le) + h11
          have h14 : x29 = 10056291038715852709216892673917/900719925474099200000000000000000 + 90696061788738357/100000000000000000*s2 := by linear_combination ex29 + h13
          have h15 : y0 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination ey0 + h14
          have h17 : y1 = -10056291038715852709216892673917/900719925474099200000000000000000 + 9303938211261643/100000000000000000*s2 := by linear_combination (abs_no ey1 c3.le) - h15
          have h18 : y1 ≤ y2 := by linear_combination h9 + h17 - ey2
          exact h18
        · have h1 : (0:ℝ) ≤ 1/8 - s2 := by linear_combination g5 + ex43
          have h6 : x21 = 1080863910568919/9007199254740992 := by linear_combination (min_yes ex21 c1) + ex20
          have h7 : x22 = 1080863910568919/9007199254740992 - s2 := by linear_combination ex22 + h6
          have h8 : x24 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination ex24 + (x23)*h7 + (1080863910568919/9007199254740992 - s2)*ex23
          have h9 : (0:ℝ) ≤ 11111822201380812670154392673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination 9303938211261643/100000000000000000*h1
          have h10 : x25 ≤ x24 := by linear_combination h9 + ex25 - h8
          have h11 : x26 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination (max_yes ex26 h10) + h8
          have h12 : (0:ℝ) < -9000759876050892748279392673917/900719925474099200000000000000000 + 9303938211261643/100000000000000000*s2 := by linear_combination c2 - h11 + ex27
          have h13 : x28 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination (min_no ex28 c2.le) + h11
          have h14 : x29 = 10056291038715852709216892673917/900719925474099200000000000000000 + 90696061788738357/100000000000000000*s2 := by linear_combination ex29 + h13
          have h15 : y0 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination ey0 + h14
          have h17 : y1 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s2 := by linear_combination (abs_yes ey1 c3) + h15
          have h18 : y1 ≤ y2 := by linear_combination h12.le + h17 - ey2
          exact h18
      · have h13 : x28 = 5404319552844595/4611686018427387904 := by linear_combination (min_yes ex28 c2) + ex27
        have h14 : x29 = 5404319552844595/4611686018427387904 + s2 := by linear_combination ex29 + h13
        have h15 : y0 = 5404319552844595/4611686018427387904 := by linear_combination ey0 + h14
        have h16 : (0:ℝ) ≤ 5404319552844595/4611686018427387904 := by norm_num
        have h17 : 0 ≤ y0 := by linear_combination h16 - h15
        have h18 : y1 = 5404319552844595/4611686018427387904 := by linear_combination (abs_yes ey1 h17) + h15
        have h19 : (0:ℝ) ≤ 0 := by norm_num
        have h20 : y1 ≤ y2 := by linear_combination h19 + h18 - ey2
        exact h20

/-- a rate limit -/
def Fact5 (s u n : Nat → ℝ) : Prop := |((n 2) - (s 2))| ≤ (5404319552844595/4611686018427387904:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 2 rfl)]
  exact core5 (g.valR s u 2) (g.valR s u 7) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 42) (g.valR s u 43) _ _ (5404319552844595/4611686018427387904:ℝ) (Graph.row wf s u 9 18 (.lit 0xbfbeb851eb851eb8 (-1080863910568919) 9007199254740992) rfl rfl) (Graph.row wf s u 10 19 (.bin .max 7 18) rfl rfl) (Graph.row wf s u 11 20 (.lit 0x3fbeb851eb851eb8 (1080863910568919) 9007199254740992) rfl rfl) (Graph.row wf s u 12 21 (.bin .min 19 20) rfl rfl) (Graph.row wf s u 13 22 (.bin .sub 21 2) rfl rfl) (Graph.row wf s u 14 23 (.lit 0x3fb7d16dcf69ea89 (9303938211261643) 100000000000000000) rfl rfl) (Graph.row wf s u 15 24 (.bin .mul 22 23) rfl rfl) (Graph.row wf s u 16 25 (.lit 0xbf53333333333333 (-5404319552844595) 4611686018427387904) rfl rfl) (Graph.row wf s u 17 26 (.bin .max 24 25) rfl rfl) (Graph.row wf s u 18 27 (.lit 0x3f53333333333333 (5404319552844595) 4611686018427387904) rfl rfl) (Graph.row wf s u 19 28 (.bin .min 26 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 2 28) rfl rfl) (Graph.row wf s u 33 42 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (Graph.row wf s u 34 43 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 4 ⟨.ge, 2, 42⟩ rfl) (h.get 5 ⟨.le, 2, 43⟩ rfl) rfl rfl (by norm_num)

theorem core6 (s3 u3 x18 x20 x23 x25 x27 x30 x31 x32 x33 x34 x35 x36 x42 x43 y0 y1 y2 : ℝ)
    (ex18 : x18 = ((-1080863910568919:ℤ):ℝ)/((9007199254740992:ℕ):ℝ))
    (ex20 : x20 = ((1080863910568919:ℤ):ℝ)/((9007199254740992:ℕ):ℝ))
    (ex23 : x23 = ((9303938211261643:ℤ):ℝ)/((100000000000000000:ℕ):ℝ))
    (ex25 : x25 = ((-5404319552844595:ℤ):ℝ)/((4611686018427387904:ℕ):ℝ))
    (ex27 : x27 = ((5404319552844595:ℤ):ℝ)/((4611686018427387904:ℕ):ℝ))
    (ex30 : x30 = (max u3 x18))
    (ex31 : x31 = (min x30 x20))
    (ex32 : x32 = (x31 - s3))
    (ex33 : x33 = (x23 * x32))
    (ex34 : x34 = (max x33 x25))
    (ex35 : x35 = (min x34 x27))
    (ex36 : x36 = (s3 + x35))
    (ex42 : x42 = ((-1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex43 : x43 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g6 : x42 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (g7 : s3 ≤ x43 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x36 - s3))
    (ey1 : y1 = |y0|)
    (ey2 : y2 = ((5404319552844595:ℤ):ℝ)/((4611686018427387904:ℕ):ℝ))
    : y1 ≤ y2 := by
  rcases lt_or_ge u3 x18 with c0 | c0
  · rcases lt_or_ge x33 x25 with c1 | c1
    · have h12 : x34 = -5404319552844595/4611686018427387904 := by linear_combination (max_no ex34 c1.le) + ex25
      have h13 : (0:ℝ) ≤ 5404319552844595/2305843009213693952 := by norm_num
      have h14 : x34 ≤ x27 := by linear_combination h13 + h12 - ex27
      have h15 : x35 = -5404319552844595/4611686018427387904 := by linear_combination (min_no ex35 h14) + h12
      have h16 : x36 = -5404319552844595/4611686018427387904 + s3 := by linear_combination ex36 + h15
      have h17 : y0 = -5404319552844595/4611686018427387904 := by linear_combination ey0 + h16
      have h18 : (0:ℝ) ≤ 5404319552844595/4611686018427387904 := by norm_num
      have h19 : y0 ≤ 0 := by linear_combination h18 + h17
      have h20 : y1 = 5404319552844595/4611686018427387904 := by linear_combination (abs_no ey1 h19) - h17
      have h21 : (0:ℝ) ≤ 0 := by norm_num
      have h22 : y1 ≤ y2 := by linear_combination h21 + h20 - ey2
      exact h22
    · rcases lt_or_ge y0 0 with c2 | c2
      · have h0 : (0:ℝ) ≤ 1/8 + s3 := by linear_combination g6 - ex42
        have h5 : x30 = -1080863910568919/9007199254740992 := by linear_combination (max_no ex30 c0.le) + ex18
        have h6 : (0:ℝ) ≤ 1080863910568919/4503599627370496 := by norm_num
        have h7 : x30 ≤ x20 := by linear_combination h6 + h5 - ex20
        have h8 : x31 = -1080863910568919/9007199254740992 := by linear_combination (min_no ex31 h7) + h5
        have h9 : x32 = -1080863910568919/9007199254740992 - s3 := by linear_combination ex32 + h8
        have h10 : x33 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination ex33 + (x32)*ex23 + (9303938211261643/100000000000000000)*h9
        have h11 : (0:ℝ) ≤ -9000759876050892748279392673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination c1 - ex25 + h10
        have h12 : x34 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination (max_yes ex34 c1) + h10
        have h13 : (0:ℝ) ≤ 11111822201380812670154392673917/900719925474099200000000000000000 + 9303938211261643/100000000000000000*s3 := by linear_combination 9303938211261643/100000000000000000*h0
        have h14 : x34 ≤ x27 := by linear_combination h13 + h12 - ex27
        have h15 : x35 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination (min_no ex35 h14) + h12
        have h16 : x36 = -10056291038715852709216892673917/900719925474099200000000000000000 + 90696061788738357/100000000000000000*s3 := by linear_combination ex36 + h15
        have h17 : y0 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination ey0 + h16
        have h19 : y1 = 10056291038715852709216892673917/900719925474099200000000000000000 + 9303938211261643/100000000000000000*s3 := by linear_combination (abs_no ey1 c2.le) - h17
        have h20 : y1 ≤ y2 := by linear_combination h11 + h19 - ey2
        exact h20
      · have h0 : (0:ℝ) ≤ 1/8 + s3 := by linear_combination g6 - ex42
        have h5 : x30 = -1080863910568919/9007199254740992 := by linear_combination (max_no ex30 c0.le) + ex18
        have h6 : (0:ℝ) ≤ 1080863910568919/4503599627370496 := by norm_num
        have h7 : x30 ≤ x20 := by linear_combination h6 + h5 - ex20
        have h8 : x31 = -1080863910568919/9007199254740992 := by linear_combination (min_no ex31 h7) + h5
        have h9 : x32 = -1080863910568919/9007199254740992 - s3 := by linear_combination ex32 + h8
        have h10 : x33 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination ex33 + (x32)*ex23 + (9303938211261643/100000000000000000)*h9
        have h12 : x34 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination (max_yes ex34 c1) + h10
        have h13 : (0:ℝ) ≤ 11111822201380812670154392673917/900719925474099200000000000000000 + 9303938211261643/100000000000000000*s3 := by linear_combination 9303938211261643/100000000000000000*h0
        have h14 : x34 ≤ x27 := by linear_combination h13 + h12 - ex27
        have h15 : x35 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination (min_no ex35 h14) + h12
        have h16 : x36 = -10056291038715852709216892673917/900719925474099200000000000000000 + 90696061788738357/100000000000000000*s3 := by linear_combination ex36 + h15
        have h17 : y0 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination ey0 + h16
        have h19 : y1 = -10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination (abs_yes ey1 c2) + h17
        have h20 : y1 ≤ y2 := by linear_combination h13 + h19 - ey2
        exact h20
  · rcases lt_or_ge x30 x20 with c1 | c1
    · rcases lt_or_ge x33 x25 with c2 | c2
      · have h10 : x34 = -5404319552844595/4611686018427387904 := by linear_combination (max_no ex34 c2.le) + ex25
        have h11 : (0:ℝ) ≤ 5404319552844595/2305843009213693952 := by norm_num
        have h12 : x34 ≤ x27 := by linear_combination h11 + h10 - ex27
        have h13 : x35 = -5404319552844595/4611686018427387904 := by linear_combination (min_no ex35 h12) + h10
        have h14 : x36 = -5404319552844595/4611686018427387904 + s3 := by linear_combination ex36 + h13
        have h15 : y0 = -5404319552844595/4611686018427387904 := by linear_combination ey0 + h14
        have h16 : (0:ℝ) ≤ 5404319552844595/4611686018427387904 := by norm_num
        have h17 : y0 ≤ 0 := by linear_combination h16 + h15
        have h18 : y1 = 5404319552844595/4611686018427387904 := by linear_combination (abs_no ey1 h17) - h15
        have h19 : (0:ℝ) ≤ 0 := by norm_num
        have h20 : y1 ≤ y2 := by linear_combination h19 + h18 - ey2
        exact h20
      · rcases lt_or_ge x34 x27 with c3 | c3
        · rcases lt_or_ge y0 0 with c4 | c4
          · have h6 : x31 = u3 := by linear_combination (min_no ex31 c1.le) + (max_yes ex30 c0)
            have h7 : x32 = -s3 + u3 := by linear_combination ex32 + h6
            have h8 : x33 = -9303938211261643/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination ex33 + (x32)*ex23 + (9303938211261643/100000000000000000)*h7
            have h9 : (0:ℝ) ≤ 5404319552844595/4611686018427387904 - 9303938211261643/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination c2 - ex25 + h8
            have h10 : x34 = -9303938211261643/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination (max_yes ex34 c2) + h8
            have h12 : x35 = -9303938211261643/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination (min_no ex35 c3.le) + h10
            have h13 : x36 = 90696061788738357/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination ex36 + h12
            have h14 : y0 = -9303938211261643/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination ey0 + h13
            have h16 : y1 = 9303938211261643/100000000000000000*s3 - 9303938211261643/100000000000000000*u3 := by linear_combination (abs_no ey1 c4.le) - h14
            have h17 : y1 ≤ y2 := by linear_combination h9 + h16 - ey2
            exact h17
          · have h6 : x31 = u3 := by linear_combination (min_no ex31 c1.le) + (max_yes ex30 c0)
            have h7 : x32 = -s3 + u3 := by linear_combination ex32 + h6
            have h8 : x33 = -9303938211261643/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination ex33 + (x32)*ex23 + (9303938211261643/100000000000000000)*h7
            have h10 : x34 = -9303938211261643/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination (max_yes ex34 c2) + h8
            have h11 : (0:ℝ) < 5404319552844595/4611686018427387904 + 9303938211261643/100000000000000000*s3 - 9303938211261643/100000000000000000*u3 := by linear_combination c3 - h10 + ex27
            have h12 : x35 = -9303938211261643/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination (min_no ex35 c3.le) + h10
            have h13 : x36 = 90696061788738357/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination ex36 + h12
            have h14 : y0 = -9303938211261643/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination ey0 + h13
            have h16 : y1 = -9303938211261643/100000000000000000*s3 + 9303938211261643/100000000000000000*u3 := by linear_combination (abs_yes ey1 c4) + h14
            have h17 : y1 ≤ y2 := by linear_combination h11.le + h16 - ey2
            exact h17
        · have h12 : x35 = 5404319552844595/4611686018427387904 := by linear_combination (min_yes ex35 c3) + ex27
          have h13 : x36 = 5404319552844595/4611686018427387904 + s3 := by linear_combination ex36 + h12
          have h14 : y0 = 5404319552844595/4611686018427387904 := by linear_combination ey0 + h13
          have h15 : (0:ℝ) ≤ 5404319552844595/4611686018427387904 := by norm_num
          have h16 : 0 ≤ y0 := by linear_combination h15 - h14
          have h17 : y1 = 5404319552844595/4611686018427387904 := by linear_combination (abs_yes ey1 h16) + h14
          have h18 : (0:ℝ) ≤ 0 := by norm_num
          have h19 : y1 ≤ y2 := by linear_combination h18 + h17 - ey2
          exact h19
    · rcases lt_or_ge x34 x27 with c2 | c2
      · rcases lt_or_ge y0 0 with c3 | c3
        · have h1 : (0:ℝ) ≤ 1/8 - s3 := by linear_combination g7 + ex43
          have h6 : x31 = 1080863910568919/9007199254740992 := by linear_combination (min_yes ex31 c1) + ex20
          have h7 : x32 = 1080863910568919/9007199254740992 - s3 := by linear_combination ex32 + h6
          have h8 : x33 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination ex33 + (x32)*ex23 + (9303938211261643/100000000000000000)*h7
          have h9 : (0:ℝ) ≤ 11111822201380812670154392673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination 9303938211261643/100000000000000000*h1
          have h10 : x25 ≤ x33 := by linear_combination h9 + ex25 - h8
          have h11 : x34 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination (max_yes ex34 h10) + h8
          have h13 : x35 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination (min_no ex35 c2.le) + h11
          have h14 : x36 = 10056291038715852709216892673917/900719925474099200000000000000000 + 90696061788738357/100000000000000000*s3 := by linear_combination ex36 + h13
          have h15 : y0 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination ey0 + h14
          have h17 : y1 = -10056291038715852709216892673917/900719925474099200000000000000000 + 9303938211261643/100000000000000000*s3 := by linear_combination (abs_no ey1 c3.le) - h15
          have h18 : y1 ≤ y2 := by linear_combination h9 + h17 - ey2
          exact h18
        · have h1 : (0:ℝ) ≤ 1/8 - s3 := by linear_combination g7 + ex43
          have h6 : x31 = 1080863910568919/9007199254740992 := by linear_combination (min_yes ex31 c1) + ex20
          have h7 : x32 = 1080863910568919/9007199254740992 - s3 := by linear_combination ex32 + h6
          have h8 : x33 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination ex33 + (x32)*ex23 + (9303938211261643/100000000000000000)*h7
          have h9 : (0:ℝ) ≤ 11111822201380812670154392673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination 9303938211261643/100000000000000000*h1
          have h10 : x25 ≤ x33 := by linear_combination h9 + ex25 - h8
          have h11 : x34 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination (max_yes ex34 h10) + h8
          have h12 : (0:ℝ) < -9000759876050892748279392673917/900719925474099200000000000000000 + 9303938211261643/100000000000000000*s3 := by linear_combination c2 - h11 + ex27
          have h13 : x35 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination (min_no ex35 c2.le) + h11
          have h14 : x36 = 10056291038715852709216892673917/900719925474099200000000000000000 + 90696061788738357/100000000000000000*s3 := by linear_combination ex36 + h13
          have h15 : y0 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination ey0 + h14
          have h17 : y1 = 10056291038715852709216892673917/900719925474099200000000000000000 - 9303938211261643/100000000000000000*s3 := by linear_combination (abs_yes ey1 c3) + h15
          have h18 : y1 ≤ y2 := by linear_combination h12.le + h17 - ey2
          exact h18
      · have h13 : x35 = 5404319552844595/4611686018427387904 := by linear_combination (min_yes ex35 c2) + ex27
        have h14 : x36 = 5404319552844595/4611686018427387904 + s3 := by linear_combination ex36 + h13
        have h15 : y0 = 5404319552844595/4611686018427387904 := by linear_combination ey0 + h14
        have h16 : (0:ℝ) ≤ 5404319552844595/4611686018427387904 := by norm_num
        have h17 : 0 ≤ y0 := by linear_combination h16 - h15
        have h18 : y1 = 5404319552844595/4611686018427387904 := by linear_combination (abs_yes ey1 h17) + h15
        have h19 : (0:ℝ) ≤ 0 := by norm_num
        have h20 : y1 ≤ y2 := by linear_combination h19 + h18 - ey2
        exact h20

/-- b rate limit -/
def Fact6 (s u n : Nat → ℝ) : Prop := |((n 3) - (s 3))| ≤ (5404319552844595/4611686018427387904:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 3 rfl)]
  exact core6 (g.valR s u 3) (g.valR s u 8) (g.valR s u 18) (g.valR s u 20) (g.valR s u 23) (g.valR s u 25) (g.valR s u 27) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 42) (g.valR s u 43) _ _ (5404319552844595/4611686018427387904:ℝ) (Graph.row wf s u 9 18 (.lit 0xbfbeb851eb851eb8 (-1080863910568919) 9007199254740992) rfl rfl) (Graph.row wf s u 11 20 (.lit 0x3fbeb851eb851eb8 (1080863910568919) 9007199254740992) rfl rfl) (Graph.row wf s u 14 23 (.lit 0x3fb7d16dcf69ea89 (9303938211261643) 100000000000000000) rfl rfl) (Graph.row wf s u 16 25 (.lit 0xbf53333333333333 (-5404319552844595) 4611686018427387904) rfl rfl) (Graph.row wf s u 18 27 (.lit 0x3f53333333333333 (5404319552844595) 4611686018427387904) rfl rfl) (Graph.row wf s u 21 30 (.bin .max 8 18) rfl rfl) (Graph.row wf s u 22 31 (.bin .min 30 20) rfl rfl) (Graph.row wf s u 23 32 (.bin .sub 31 3) rfl rfl) (Graph.row wf s u 24 33 (.bin .mul 23 32) rfl rfl) (Graph.row wf s u 25 34 (.bin .max 33 25) rfl rfl) (Graph.row wf s u 26 35 (.bin .min 34 27) rfl rfl) (Graph.row wf s u 27 36 (.bin .add 3 35) rfl rfl) (Graph.row wf s u 33 42 (.lit 0xbfc0000000000000 (-1) 8) rfl rfl) (Graph.row wf s u 34 43 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 6 ⟨.ge, 3, 42⟩ rfl) (h.get 7 ⟨.le, 3, 43⟩ rfl) rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 9 36])
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 524289, 48), (2, 1123, 66), (3, 1123, 66), (4, 524293, 62)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (524289, 48), (1123, 66), (1123, 66), (524293, 62)], [], 1, [(0, 0), (524289, 48), (1123, 66), (1123, 66), (524293, 62)], []⟩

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
def stepSource : Source := ⟨5, 4, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .lit 0x4136e36000000000 (1500000) 1,
    .bin .mul 5 9,
    .bin .mul 6 10,
    .una .neg 11,
    .lit 0x3f35d867c3ece2a5 (3333333333333333) 10000000000000000000,
    .bin .mul 12 13,
    .lit 0xbfbeb851eb851eb8 (-1080863910568919) 9007199254740992,
    .bin .max 7 15,
    .lit 0x3fbeb851eb851eb8 (1080863910568919) 9007199254740992,
    .bin .min 16 17,
    .bin .sub 18 2,
    .bin .max 8 15,
    .bin .min 20 17,
    .bin .sub 21 3,
    .lit 0x3f80000000000000 (1) 128,
    .bin .mul 14 23,
    .bin .add 1 24,
    .lit 0x3fb7d16dcf69ea89 (9303938211261643) 100000000000000000,
    .bin .mul 19 26,
    .lit 0xbf53333333333333 (-5404319552844595) 4611686018427387904,
    .bin .max 27 28,
    .lit 0x3f53333333333333 (5404319552844595) 4611686018427387904,
    .bin .min 29 30,
    .bin .add 2 31,
    .bin .mul 22 26,
    .bin .max 33 28,
    .bin .min 34 30,
    .bin .add 3 35,
    .bin .add 4 23,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x4170000000000000 (16777216) 1,
    .lit 0xbfc0000000000000 (-1) 8,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x0000000000000000 (0) 1],
  [0, 25, 32, 36, 37], [⟨.ge, 0, 38⟩, ⟨.le, 0, 39⟩, ⟨.ge, 1, 40⟩, ⟨.le, 1, 41⟩, ⟨.ge, 2, 42⟩, ⟨.le, 2, 43⟩, ⟨.ge, 3, 42⟩, ⟨.le, 3, 43⟩, ⟨.ge, 4, 44⟩, ⟨.le, 4, 40⟩, ⟨.ge, 5, 44⟩, ⟨.le, 5, 39⟩, ⟨.ge, 6, 44⟩, ⟨.le, 6, 39⟩, ⟨.ge, 7, 42⟩, ⟨.le, 7, 43⟩, ⟨.ge, 8, 42⟩, ⟨.le, 8, 43⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 30, 31, 32, 15, 16, 17, 23, 24, 25, 26, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
