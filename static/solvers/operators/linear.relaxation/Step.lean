import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 8, [
    .bin .mul 1 6,
    .bin .sub 8 11,
    .una .rcp 3,
    .bin .mul 12 13,
    .bin .mul 6 14,
    .bin .sub 9 15,
    .bin .mul 2 7,
    .bin .sub 16 17,
    .una .rcp 4,
    .bin .mul 18 19,
    .bin .mul 7 20,
    .bin .sub 10 21,
    .una .rcp 5,
    .bin .mul 22 23,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4],
  [14, 20, 24], [⟨.ge, 0, 25⟩, ⟨.le, 0, 26⟩, ⟨.ge, 1, 25⟩, ⟨.le, 1, 26⟩, ⟨.ge, 2, 25⟩, ⟨.le, 2, 26⟩, ⟨.ge, 3, 27⟩, ⟨.le, 3, 26⟩, ⟨.ge, 4, 27⟩, ⟨.le, 4, 26⟩, ⟨.ge, 5, 27⟩, ⟨.le, 5, 26⟩, ⟨.ge, 6, 28⟩, ⟨.le, 6, 29⟩, ⟨.ge, 7, 28⟩, ⟨.le, 7, 29⟩, ⟨.ge, 8, 25⟩, ⟨.le, 8, 26⟩, ⟨.ge, 9, 25⟩, ⟨.le, 9, 26⟩, ⟨.ge, 10, 25⟩, ⟨.le, 10, 26⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 118, 124, 36, [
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
    .ldF 121 7 0,
    .ldF 122 7 8,
    .ldF 123 7 16,
    .cvta 12 2,
    .madw 14 1 64 12,
    .ldF 24 14 0,
    .ldF 25 14 8,
    .ldF 26 14 16,
    .ldF 27 14 24,
    .ldF 28 14 32,
    .ldF 29 14 40,
    .ldF 30 14 48,
    .ldF 31 14 56,
    .una .rcp 32 24,
    .una .rcp 34 25,
    .una .rcp 36 26,
    .immF 47 4611686018427387904,
    .bit .ge 15 24 47,
    .imm32 117 1,
    .and32 16 117 15,
    .immF 69 4616189618054758400,
    .bit .le 19 24 69,
    .and32 20 16 19,
    .bit .ge 23 25 47,
    .and32 24 20 23,
    .bit .le 27 25 69,
    .and32 28 24 27,
    .bit .ge 31 26 47,
    .and32 32 28 31,
    .bit .le 35 26 69,
    .and32 36 32 35,
    .immF 55 13821547256400052224,
    .bit .ge 39 27 55,
    .and32 40 36 39,
    .immF 57 4598175219545276416,
    .bit .le 43 27 57,
    .and32 44 40 43,
    .bit .ge 47 28 55,
    .and32 48 44 47,
    .bit .le 51 28 57,
    .and32 52 48 51,
    .immF 67 13839561654909534208,
    .bit .ge 55 29 67,
    .and32 56 52 55,
    .bit .le 59 29 69,
    .and32 60 56 59,
    .bit .ge 63 30 67,
    .and32 64 60 63,
    .bit .le 67 30 69,
    .and32 68 64 67,
    .bit .ge 71 31 67,
    .and32 72 68 71,
    .bit .le 75 31 69,
    .and32 76 72 75,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 117 1,
    .imm32 115 0,
    .movF 118 123,
    .movF 119 122,
    .movF 120 121], .next⟩,
  ⟨some 3, true, [
    .and32 82 117 76,
    .bin .mul 70 119 27,
    .bin .sub 73 29 70,
    .bin .mul 121 73 32,
    .bin .mul 79 27 121,
    .bin .sub 82 30 79,
    .bin .mul 85 118 28,
    .bin .sub 88 82 85,
    .bin .mul 122 88 34,
    .bin .mul 94 28 122,
    .bin .sub 97 31 94,
    .bin .mul 123 97 36,
    .immF 112 13839561654909534208,
    .bit .ge 85 120 112,
    .and32 86 82 85,
    .immF 114 4616189618054758400,
    .bit .le 89 120 114,
    .and32 90 86 89,
    .bit .ge 93 119 112,
    .and32 94 90 93,
    .bit .le 97 119 114,
    .and32 98 94 97,
    .bit .ge 101 118 112,
    .and32 102 98 101,
    .bit .le 105 118 114,
    .and32 117 102 105,
    .add32 115 115 1,
    .setpR .lt 3 115 8,
    .movF 118 123,
    .movF 119 122,
    .movF 120 121], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 24 3,
    .madw 26 1 24 24,
    .cvta 28 4,
    .madw 30 1 4 28,
    .stF 26 0 121,
    .stF 26 8 122,
    .stF 26 16 123,
    .st32 30 0 117], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 6, 7, 8, 9, 10, 13, 19, 23, 25, 26, 27, 28, 29],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10, 13, 19, 23, 0, 6, 0, 0, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0, 12, 0, 0, 13, 0, 14, 0, 15, 0, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 24, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(119, (.val 1)), (27, (.val 6)), (29, (.val 8)), (32, (.val 13)), (30, (.val 9)), (118, (.val 2)), (28, (.val 7)), (34, (.val 19)), (31, (.val 10)), (36, (.val 23)), (120, (.val 0))], [(117, (.flg true 0)), (76, (.flg false 4194240)), (115, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(121, (.val 0)), (122, (.val 1)), (123, (.val 2))], [(1, .env), (117, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s1 u0 u3 u5 x11 x12 x13 x14 x27 y0 y1 y2 : ℝ)
    (ex11 : x11 = (s1 * u3))
    (ex12 : x12 = (u5 - x11))
    (ex13 : x13 = u0⁻¹)
    (ex14 : x14 = (x12 * x13))
    (ex27 : x27 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x27 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s1 * u3))
    (ey1 : y1 = (x14 * u0))
    (ey2 : y2 = (y0 + y1))
    : y2 = u5 := by
  have h2 : (0:ℝ) ≤ -2 + u0 := by linear_combination g6 - ex27
  have h8 : x12 = -s1*u3 + u5 := by linear_combination ex12 - ex11
  have h9 : x14 = -s1*u3*x13 + u5*x13 := by linear_combination ex14 + (x13)*h8
  have h10 : y1 = -s1*u0*u3*x13 + u0*u5*x13 := by linear_combination ey1 + (u0)*h9
  have h11 : y2 = -s1*u0*u3*x13 + s1*u3 + u0*u5*x13 := by linear_combination ey2 + ey0 + h10
  have h12 : (0:ℝ) < u0 := by linear_combination h2
  have h13 : (u0)*x13 = 1 := by linear_combination (rcp_rel ex13 h12.ne')
  have h14 : 1 - u0*x13 = 0 := zero_of_mul (pow_pos h12 1).ne' (by linear_combination ((-u0)*(u0)^(0:ℕ)*(((u0)*x13)^(0:ℕ)))*h13)
  have h15 : -s1*u0*u3*x13 + s1*u3 + u0*u5*x13 - u5 = 0 := by linear_combination (s1*u3 - u5)*h14
  have h16 : y2 = u5 := by linear_combination h11 + h15
  exact h16

/-- row zero sweep balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((s 1) * (u 3)) + ((n 0) * (u 0))) = (u 5)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl)]
  exact core0 (g.valR s u 1) (g.valR s u 3) (g.valR s u 6) (g.valR s u 8) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 27) _ _ _ (Graph.row wf s u 0 11 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 1 12 (.bin .sub 8 11) rfl rfl) (Graph.row wf s u 2 13 (.una .rcp 3) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 16 27 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 6 ⟨.ge, 3, 27⟩ rfl) rfl rfl rfl

theorem core1 (s1 s2 u1 u3 u4 u5 u6 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x27 y0 y1 y2 y3 y4 : ℝ)
    (ex11 : x11 = (s1 * u3))
    (ex12 : x12 = (u5 - x11))
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = (u3 * x14))
    (ex16 : x16 = (u6 - x15))
    (ex17 : x17 = (s2 * u4))
    (ex18 : x18 = (x16 - x17))
    (ex19 : x19 = u1⁻¹)
    (ex20 : x20 = (x18 * x19))
    (ex27 : x27 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g8 : x27 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s2 * u4))
    (ey1 : y1 = (x20 * u1))
    (ey2 : y2 = (x14 * u3))
    (ey3 : y3 = (y1 + y2))
    (ey4 : y4 = (y0 + y3))
    : y4 = u6 := by
  have h6 : (0:ℝ) ≤ -2 + u1 := by linear_combination g8 - ex27
  have h16 : x12 = -s1*u3 + u5 := by linear_combination ex12 - ex11
  have h17 : x14 = -s1*u3*x13 + u5*x13 := by linear_combination ex14 + (x13)*h16
  have h18 : x15 = -s1*u3^(2:ℕ)*x13 + u3*u5*x13 := by linear_combination ex15 + (u3)*h17
  have h19 : x16 = s1*u3^(2:ℕ)*x13 - u3*u5*x13 + u6 := by linear_combination ex16 - h18
  have h20 : x18 = s1*u3^(2:ℕ)*x13 - s2*u4 - u3*u5*x13 + u6 := by linear_combination ex18 + h19 - ex17
  have h21 : x20 = s1*u3^(2:ℕ)*x13*x19 - s2*u4*x19 - u3*u5*x13*x19 + u6*x19 := by linear_combination ex20 + (x19)*h20
  have h22 : y1 = s1*u1*u3^(2:ℕ)*x13*x19 - s2*u1*u4*x19 - u1*u3*u5*x13*x19 + u1*u6*x19 := by linear_combination ey1 + (u1)*h21
  have h23 : y2 = -s1*u3^(2:ℕ)*x13 + u3*u5*x13 := by linear_combination ey2 + (u3)*h17
  have h24 : y3 = s1*u1*u3^(2:ℕ)*x13*x19 - s1*u3^(2:ℕ)*x13 - s2*u1*u4*x19 - u1*u3*u5*x13*x19 + u1*u6*x19 + u3*u5*x13 := by linear_combination ey3 + h22 + h23
  have h25 : y4 = s1*u1*u3^(2:ℕ)*x13*x19 - s1*u3^(2:ℕ)*x13 - s2*u1*u4*x19 + s2*u4 - u1*u3*u5*x13*x19 + u1*u6*x19 + u3*u5*x13 := by linear_combination ey4 + ey0 + h24
  have h28 : (0:ℝ) < u1 := by linear_combination h6
  have h29 : (u1)*x19 = 1 := by linear_combination (rcp_rel ex19 h28.ne')
  have h30 : 1 - u1*x19 = 0 := zero_of_mul (pow_pos h28 1).ne' (by linear_combination ((-u1)*(u1)^(0:ℕ)*(((u1)*x19)^(0:ℕ)))*h29)
  have h31 : u1*x13*x19 - x13 = 0 := zero_of_mul (pow_pos h28 1).ne' (by linear_combination ((u1*x13)*(u1)^(0:ℕ)*(((u1)*x19)^(0:ℕ)))*h29)
  have h32 : s1*u1*u3^(2:ℕ)*x13*x19 - s1*u3^(2:ℕ)*x13 - s2*u1*u4*x19 + s2*u4 - u1*u3*u5*x13*x19 + u1*u6*x19 + u3*u5*x13 - u6 = 0 := by linear_combination (s2*u4 - u6)*h30 + (s1*u3^(2:ℕ) - u3*u5)*h31
  have h33 : y4 = u6 := by linear_combination h25 + h32
  exact h33

/-- row one sweep balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((s 2) * (u 4)) + (((n 1) * (u 1)) + ((n 0) * (u 3)))) = (u 6)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 6 9 rfl rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 27) _ _ _ _ _ (Graph.row wf s u 0 11 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 1 12 (.bin .sub 8 11) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .mul 6 14) rfl rfl) (Graph.row wf s u 5 16 (.bin .sub 9 15) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 2 7) rfl rfl) (Graph.row wf s u 7 18 (.bin .sub 16 17) rfl rfl) (Graph.row wf s u 8 19 (.una .rcp 4) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 16 27 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 8 ⟨.ge, 4, 27⟩ rfl) rfl rfl rfl rfl rfl

theorem core2 (s1 s2 u2 u3 u4 u5 u6 u7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x27 y0 y1 y2 : ℝ)
    (ex11 : x11 = (s1 * u3))
    (ex12 : x12 = (u5 - x11))
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = (u3 * x14))
    (ex16 : x16 = (u6 - x15))
    (ex17 : x17 = (s2 * u4))
    (ex18 : x18 = (x16 - x17))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = (u4 * x20))
    (ex22 : x22 = (u7 - x21))
    (ex23 : x23 = u2⁻¹)
    (ex24 : x24 = (x22 * x23))
    (ex27 : x27 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g10 : x27 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x24 * u2))
    (ey1 : y1 = (x20 * u4))
    (ey2 : y2 = (y0 + y1))
    : y2 = u7 := by
  have h8 : (0:ℝ) ≤ -2 + u2 := by linear_combination g10 - ex27
  have h20 : x12 = -s1*u3 + u5 := by linear_combination ex12 - ex11
  have h21 : x14 = -s1*u3*x13 + u5*x13 := by linear_combination ex14 + (x13)*h20
  have h22 : x15 = -s1*u3^(2:ℕ)*x13 + u3*u5*x13 := by linear_combination ex15 + (u3)*h21
  have h23 : x16 = s1*u3^(2:ℕ)*x13 - u3*u5*x13 + u6 := by linear_combination ex16 - h22
  have h24 : x18 = s1*u3^(2:ℕ)*x13 - s2*u4 - u3*u5*x13 + u6 := by linear_combination ex18 + h23 - ex17
  have h25 : x20 = s1*u3^(2:ℕ)*x13*x19 - s2*u4*x19 - u3*u5*x13*x19 + u6*x19 := by linear_combination ex20 + (x19)*h24
  have h26 : x21 = s1*u3^(2:ℕ)*u4*x13*x19 - s2*u4^(2:ℕ)*x19 - u3*u4*u5*x13*x19 + u4*u6*x19 := by linear_combination ex21 + (u4)*h25
  have h27 : x22 = -s1*u3^(2:ℕ)*u4*x13*x19 + s2*u4^(2:ℕ)*x19 + u3*u4*u5*x13*x19 - u4*u6*x19 + u7 := by linear_combination ex22 - h26
  have h28 : x24 = -s1*u3^(2:ℕ)*u4*x13*x19*x23 + s2*u4^(2:ℕ)*x19*x23 + u3*u4*u5*x13*x19*x23 - u4*u6*x19*x23 + u7*x23 := by linear_combination ex24 + (x23)*h27
  have h29 : y0 = -s1*u2*u3^(2:ℕ)*u4*x13*x19*x23 + s2*u2*u4^(2:ℕ)*x19*x23 + u2*u3*u4*u5*x13*x19*x23 - u2*u4*u6*x19*x23 + u2*u7*x23 := by linear_combination ey0 + (u2)*h28
  have h30 : y1 = s1*u3^(2:ℕ)*u4*x13*x19 - s2*u4^(2:ℕ)*x19 - u3*u4*u5*x13*x19 + u4*u6*x19 := by linear_combination ey1 + (u4)*h25
  have h31 : y2 = -s1*u2*u3^(2:ℕ)*u4*x13*x19*x23 + s1*u3^(2:ℕ)*u4*x13*x19 + s2*u2*u4^(2:ℕ)*x19*x23 - s2*u4^(2:ℕ)*x19 + u2*u3*u4*u5*x13*x19*x23 - u2*u4*u6*x19*x23 + u2*u7*x23 - u3*u4*u5*x13*x19 + u4*u6*x19 := by linear_combination ey2 + h29 + h30
  have h32 : (0:ℝ) < u2 := by linear_combination h8
  have h33 : (u2)*x23 = 1 := by linear_combination (rcp_rel ex23 h32.ne')
  have h38 : 1 - u2*x23 = 0 := zero_of_mul (pow_pos h32 1).ne' (by linear_combination ((-u2)*(u2)^(0:ℕ)*(((u2)*x23)^(0:ℕ)))*h33)
  have h39 : u2*x19*x23 - x19 = 0 := zero_of_mul (pow_pos h32 1).ne' (by linear_combination ((u2*x19)*(u2)^(0:ℕ)*(((u2)*x23)^(0:ℕ)))*h33)
  have h40 : u2*x13*x19*x23 - x13*x19 = 0 := zero_of_mul (pow_pos h32 1).ne' (by linear_combination ((u2*x13*x19)*(u2)^(0:ℕ)*(((u2)*x23)^(0:ℕ)))*h33)
  have h41 : -s1*u2*u3^(2:ℕ)*u4*x13*x19*x23 + s1*u3^(2:ℕ)*u4*x13*x19 + s2*u2*u4^(2:ℕ)*x19*x23 - s2*u4^(2:ℕ)*x19 + u2*u3*u4*u5*x13*x19*x23 - u2*u4*u6*x19*x23 + u2*u7*x23 - u3*u4*u5*x13*x19 + u4*u6*x19 - u7 = 0 := by linear_combination (-u7)*h38 + (s2*u4^(2:ℕ) - u4*u6)*h39 + (-s1*u3^(2:ℕ)*u4 + u3*u4*u5)*h40
  have h42 : y2 = u7 := by linear_combination h31 + h41
  exact h42

/-- row two sweep balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 2) * (u 2)) + ((n 1) * (u 4))) = (u 7)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 7 10 rfl rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 27) _ _ _ (Graph.row wf s u 0 11 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 1 12 (.bin .sub 8 11) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .mul 6 14) rfl rfl) (Graph.row wf s u 5 16 (.bin .sub 9 15) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 2 7) rfl rfl) (Graph.row wf s u 7 18 (.bin .sub 16 17) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 21 (.bin .mul 7 20) rfl rfl) (Graph.row wf s u 11 22 (.bin .sub 10 21) rfl rfl) (Graph.row wf s u 12 23 (.una .rcp 5) rfl rfl) (Graph.row wf s u 13 24 (.bin .mul 22 23) rfl rfl) (Graph.row wf s u 16 27 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 10 ⟨.ge, 5, 27⟩ rfl) rfl rfl rfl

theorem core3 (s1 s2 u0 u3 u4 u5 u6 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x27 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex11 : x11 = (s1 * u3))
    (ex12 : x12 = (u5 - x11))
    (ex13 : x13 = u0⁻¹)
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = (u3 * x14))
    (ex16 : x16 = (u6 - x15))
    (ex17 : x17 = (s2 * u4))
    (ex18 : x18 = (x16 - x17))
    (ex20 : x20 = (x18 * x19))
    (ex27 : x27 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x27 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x14 * u0))
    (ey1 : y1 = (x20 * u3))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (y2 - u5))
    (ey4 : y4 = (x20 - s1))
    (ey5 : y5 = (u3 * y4))
    : y3 = y5 := by
  have h4 : (0:ℝ) ≤ -2 + u0 := by linear_combination g6 - ex27
  have h16 : x12 = -s1*u3 + u5 := by linear_combination ex12 - ex11
  have h17 : x14 = -s1*u3*x13 + u5*x13 := by linear_combination ex14 + (x13)*h16
  have h18 : x15 = -s1*u3^(2:ℕ)*x13 + u3*u5*x13 := by linear_combination ex15 + (u3)*h17
  have h19 : x16 = s1*u3^(2:ℕ)*x13 - u3*u5*x13 + u6 := by linear_combination ex16 - h18
  have h20 : x18 = s1*u3^(2:ℕ)*x13 - s2*u4 - u3*u5*x13 + u6 := by linear_combination ex18 + h19 - ex17
  have h21 : x20 = s1*u3^(2:ℕ)*x13*x19 - s2*u4*x19 - u3*u5*x13*x19 + u6*x19 := by linear_combination ex20 + (x19)*h20
  have h22 : y1 = s1*u3^(3:ℕ)*x13*x19 - s2*u3*u4*x19 + u3*u6*x19 - u3^(2:ℕ)*u5*x13*x19 := by linear_combination ey1 + (u3)*h21
  have h23 : y0 = -s1*u0*u3*x13 + u0*u5*x13 := by linear_combination ey0 + (u0)*h17
  have h24 : y2 = -s1*u0*u3*x13 + s1*u3^(3:ℕ)*x13*x19 - s2*u3*u4*x19 + u0*u5*x13 + u3*u6*x19 - u3^(2:ℕ)*u5*x13*x19 := by linear_combination ey2 + h23 + h22
  have h25 : y4 = -s1 + s1*u3^(2:ℕ)*x13*x19 - s2*u4*x19 - u3*u5*x13*x19 + u6*x19 := by linear_combination ey4 + h21
  have h26 : y3 = -s1*u0*u3*x13 + s1*u3^(3:ℕ)*x13*x19 - s2*u3*u4*x19 + u0*u5*x13 + u3*u6*x19 - u3^(2:ℕ)*u5*x13*x19 - u5 := by linear_combination ey3 + h24
  have h27 : y5 = -s1*u3 + s1*u3^(3:ℕ)*x13*x19 - s2*u3*u4*x19 + u3*u6*x19 - u3^(2:ℕ)*u5*x13*x19 := by linear_combination ey5 + (u3)*h25
  have h28 : (0:ℝ) < u0 := by linear_combination h4
  have h29 : (u0)*x13 = 1 := by linear_combination (rcp_rel ex13 h28.ne')
  have h30 : 1 - u0*x13 = 0 := zero_of_mul (pow_pos h28 1).ne' (by linear_combination ((-u0)*(u0)^(0:ℕ)*(((u0)*x13)^(0:ℕ)))*h29)
  have h31 : -s1*u0*u3*x13 + s1*u3 + u0*u5*x13 - u5 = 0 := by linear_combination (s1*u3 - u5)*h30
  have h32 : y3 = y5 := by linear_combination h26 - h27 + h31
  exact h32

/-- row zero final residual -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((((n 0) * (u 0)) + ((n 1) * (u 3))) - (u 5)) = ((u 3) * ((n 1) - (s 1)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 27) _ _ _ _ _ _ (Graph.row wf s u 0 11 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 1 12 (.bin .sub 8 11) rfl rfl) (Graph.row wf s u 2 13 (.una .rcp 3) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .mul 6 14) rfl rfl) (Graph.row wf s u 5 16 (.bin .sub 9 15) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 2 7) rfl rfl) (Graph.row wf s u 7 18 (.bin .sub 16 17) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 16 27 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 6 ⟨.ge, 3, 27⟩ rfl) rfl rfl rfl rfl rfl rfl

theorem core4 (s1 s2 u1 u3 u4 u5 u6 u7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x27 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex11 : x11 = (s1 * u3))
    (ex12 : x12 = (u5 - x11))
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = (u3 * x14))
    (ex16 : x16 = (u6 - x15))
    (ex17 : x17 = (s2 * u4))
    (ex18 : x18 = (x16 - x17))
    (ex19 : x19 = u1⁻¹)
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = (u4 * x20))
    (ex22 : x22 = (u7 - x21))
    (ex24 : x24 = (x22 * x23))
    (ex27 : x27 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g8 : x27 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x20 * u1))
    (ey1 : y1 = (x14 * u3))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x24 * u4))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (y4 - u6))
    (ey6 : y6 = (x24 - s2))
    (ey7 : y7 = (u4 * y6))
    : y5 = y7 := by
  have h6 : (0:ℝ) ≤ -2 + u1 := by linear_combination g8 - ex27
  have h20 : x12 = -s1*u3 + u5 := by linear_combination ex12 - ex11
  have h21 : x14 = -s1*u3*x13 + u5*x13 := by linear_combination ex14 + (x13)*h20
  have h22 : x15 = -s1*u3^(2:ℕ)*x13 + u3*u5*x13 := by linear_combination ex15 + (u3)*h21
  have h23 : x16 = s1*u3^(2:ℕ)*x13 - u3*u5*x13 + u6 := by linear_combination ex16 - h22
  have h24 : x18 = s1*u3^(2:ℕ)*x13 - s2*u4 - u3*u5*x13 + u6 := by linear_combination ex18 + h23 - ex17
  have h25 : x20 = s1*u3^(2:ℕ)*x13*x19 - s2*u4*x19 - u3*u5*x13*x19 + u6*x19 := by linear_combination ex20 + (x19)*h24
  have h26 : y0 = s1*u1*u3^(2:ℕ)*x13*x19 - s2*u1*u4*x19 - u1*u3*u5*x13*x19 + u1*u6*x19 := by linear_combination ey0 + (u1)*h25
  have h27 : y1 = -s1*u3^(2:ℕ)*x13 + u3*u5*x13 := by linear_combination ey1 + (u3)*h21
  have h28 : y2 = s1*u1*u3^(2:ℕ)*x13*x19 - s1*u3^(2:ℕ)*x13 - s2*u1*u4*x19 - u1*u3*u5*x13*x19 + u1*u6*x19 + u3*u5*x13 := by linear_combination ey2 + h26 + h27
  have h29 : x21 = s1*u3^(2:ℕ)*u4*x13*x19 - s2*u4^(2:ℕ)*x19 - u3*u4*u5*x13*x19 + u4*u6*x19 := by linear_combination ex21 + (u4)*h25
  have h30 : x22 = -s1*u3^(2:ℕ)*u4*x13*x19 + s2*u4^(2:ℕ)*x19 + u3*u4*u5*x13*x19 - u4*u6*x19 + u7 := by linear_combination ex22 - h29
  have h31 : x24 = -s1*u3^(2:ℕ)*u4*x13*x19*x23 + s2*u4^(2:ℕ)*x19*x23 + u3*u4*u5*x13*x19*x23 - u4*u6*x19*x23 + u7*x23 := by linear_combination ex24 + (x23)*h30
  have h32 : y3 = -s1*u3^(2:ℕ)*u4^(2:ℕ)*x13*x19*x23 + s2*u4^(3:ℕ)*x19*x23 + u3*u4^(2:ℕ)*u5*x13*x19*x23 + u4*u7*x23 - u4^(2:ℕ)*u6*x19*x23 := by linear_combination ey3 + (u4)*h31
  have h33 : y4 = s1*u1*u3^(2:ℕ)*x13*x19 - s1*u3^(2:ℕ)*u4^(2:ℕ)*x13*x19*x23 - s1*u3^(2:ℕ)*x13 - s2*u1*u4*x19 + s2*u4^(3:ℕ)*x19*x23 - u1*u3*u5*x13*x19 + u1*u6*x19 + u3*u4^(2:ℕ)*u5*x13*x19*x23 + u3*u5*x13 + u4*u7*x23 - u4^(2:ℕ)*u6*x19*x23 := by linear_combination ey4 + h28 + h32
  have h34 : y6 = -s1*u3^(2:ℕ)*u4*x13*x19*x23 - s2 + s2*u4^(2:ℕ)*x19*x23 + u3*u4*u5*x13*x19*x23 - u4*u6*x19*x23 + u7*x23 := by linear_combination ey6 + h31
  have h35 : y5 = s1*u1*u3^(2:ℕ)*x13*x19 - s1*u3^(2:ℕ)*u4^(2:ℕ)*x13*x19*x23 - s1*u3^(2:ℕ)*x13 - s2*u1*u4*x19 + s2*u4^(3:ℕ)*x19*x23 - u1*u3*u5*x13*x19 + u1*u6*x19 + u3*u4^(2:ℕ)*u5*x13*x19*x23 + u3*u5*x13 + u4*u7*x23 - u4^(2:ℕ)*u6*x19*x23 - u6 := by linear_combination ey5 + h33
  have h36 : y7 = -s1*u3^(2:ℕ)*u4^(2:ℕ)*x13*x19*x23 - s2*u4 + s2*u4^(3:ℕ)*x19*x23 + u3*u4^(2:ℕ)*u5*x13*x19*x23 + u4*u7*x23 - u4^(2:ℕ)*u6*x19*x23 := by linear_combination ey7 + (u4)*h34
  have h39 : (0:ℝ) < u1 := by linear_combination h6
  have h40 : (u1)*x19 = 1 := by linear_combination (rcp_rel ex19 h39.ne')
  have h41 : 1 - u1*x19 = 0 := zero_of_mul (pow_pos h39 1).ne' (by linear_combination ((-u1)*(u1)^(0:ℕ)*(((u1)*x19)^(0:ℕ)))*h40)
  have h42 : u1*x13*x19 - x13 = 0 := zero_of_mul (pow_pos h39 1).ne' (by linear_combination ((u1*x13)*(u1)^(0:ℕ)*(((u1)*x19)^(0:ℕ)))*h40)
  have h43 : s1*u1*u3^(2:ℕ)*x13*x19 - s1*u3^(2:ℕ)*x13 - s2*u1*u4*x19 + s2*u4 - u1*u3*u5*x13*x19 + u1*u6*x19 + u3*u5*x13 - u6 = 0 := by linear_combination (s2*u4 - u6)*h41 + (s1*u3^(2:ℕ) - u3*u5)*h42
  have h44 : y5 = y7 := by linear_combination h35 - h36 + h43
  exact h44

/-- row one final residual -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((((n 1) * (u 1)) + ((n 0) * (u 3))) + ((n 2) * (u 4))) - (u 6)) = ((u 4) * ((n 2) - (s 2)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 6 9 rfl rfl), ← (Graph.state wf s u 2 rfl)]
  exact core4 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 27) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 11 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 1 12 (.bin .sub 8 11) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .mul 6 14) rfl rfl) (Graph.row wf s u 5 16 (.bin .sub 9 15) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 2 7) rfl rfl) (Graph.row wf s u 7 18 (.bin .sub 16 17) rfl rfl) (Graph.row wf s u 8 19 (.una .rcp 4) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 21 (.bin .mul 7 20) rfl rfl) (Graph.row wf s u 11 22 (.bin .sub 10 21) rfl rfl) (Graph.row wf s u 13 24 (.bin .mul 22 23) rfl rfl) (Graph.row wf s u 16 27 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 8 ⟨.ge, 4, 27⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (s1 s2 u2 u3 u4 u5 u6 u7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x27 y0 y1 y2 y3 y4 : ℝ)
    (ex11 : x11 = (s1 * u3))
    (ex12 : x12 = (u5 - x11))
    (ex14 : x14 = (x12 * x13))
    (ex15 : x15 = (u3 * x14))
    (ex16 : x16 = (u6 - x15))
    (ex17 : x17 = (s2 * u4))
    (ex18 : x18 = (x16 - x17))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = (u4 * x20))
    (ex22 : x22 = (u7 - x21))
    (ex23 : x23 = u2⁻¹)
    (ex24 : x24 = (x22 * x23))
    (ex27 : x27 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g10 : x27 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x24 * u2))
    (ey1 : y1 = (x20 * u4))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (y2 - u7))
    (ey4 : y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y3 = y4 := by
  have h8 : (0:ℝ) ≤ -2 + u2 := by linear_combination g10 - ex27
  have h20 : x12 = -s1*u3 + u5 := by linear_combination ex12 - ex11
  have h21 : x14 = -s1*u3*x13 + u5*x13 := by linear_combination ex14 + (x13)*h20
  have h22 : x15 = -s1*u3^(2:ℕ)*x13 + u3*u5*x13 := by linear_combination ex15 + (u3)*h21
  have h23 : x16 = s1*u3^(2:ℕ)*x13 - u3*u5*x13 + u6 := by linear_combination ex16 - h22
  have h24 : x18 = s1*u3^(2:ℕ)*x13 - s2*u4 - u3*u5*x13 + u6 := by linear_combination ex18 + h23 - ex17
  have h25 : x20 = s1*u3^(2:ℕ)*x13*x19 - s2*u4*x19 - u3*u5*x13*x19 + u6*x19 := by linear_combination ex20 + (x19)*h24
  have h26 : x21 = s1*u3^(2:ℕ)*u4*x13*x19 - s2*u4^(2:ℕ)*x19 - u3*u4*u5*x13*x19 + u4*u6*x19 := by linear_combination ex21 + (u4)*h25
  have h27 : x22 = -s1*u3^(2:ℕ)*u4*x13*x19 + s2*u4^(2:ℕ)*x19 + u3*u4*u5*x13*x19 - u4*u6*x19 + u7 := by linear_combination ex22 - h26
  have h28 : x24 = -s1*u3^(2:ℕ)*u4*x13*x19*x23 + s2*u4^(2:ℕ)*x19*x23 + u3*u4*u5*x13*x19*x23 - u4*u6*x19*x23 + u7*x23 := by linear_combination ex24 + (x23)*h27
  have h29 : y0 = -s1*u2*u3^(2:ℕ)*u4*x13*x19*x23 + s2*u2*u4^(2:ℕ)*x19*x23 + u2*u3*u4*u5*x13*x19*x23 - u2*u4*u6*x19*x23 + u2*u7*x23 := by linear_combination ey0 + (u2)*h28
  have h30 : y1 = s1*u3^(2:ℕ)*u4*x13*x19 - s2*u4^(2:ℕ)*x19 - u3*u4*u5*x13*x19 + u4*u6*x19 := by linear_combination ey1 + (u4)*h25
  have h31 : y2 = -s1*u2*u3^(2:ℕ)*u4*x13*x19*x23 + s1*u3^(2:ℕ)*u4*x13*x19 + s2*u2*u4^(2:ℕ)*x19*x23 - s2*u4^(2:ℕ)*x19 + u2*u3*u4*u5*x13*x19*x23 - u2*u4*u6*x19*x23 + u2*u7*x23 - u3*u4*u5*x13*x19 + u4*u6*x19 := by linear_combination ey2 + h29 + h30
  have h32 : y3 = -s1*u2*u3^(2:ℕ)*u4*x13*x19*x23 + s1*u3^(2:ℕ)*u4*x13*x19 + s2*u2*u4^(2:ℕ)*x19*x23 - s2*u4^(2:ℕ)*x19 + u2*u3*u4*u5*x13*x19*x23 - u2*u4*u6*x19*x23 + u2*u7*x23 - u3*u4*u5*x13*x19 + u4*u6*x19 - u7 := by linear_combination ey3 + h31
  have h33 : (0:ℝ) < u2 := by linear_combination h8
  have h34 : (u2)*x23 = 1 := by linear_combination (rcp_rel ex23 h33.ne')
  have h39 : 1 - u2*x23 = 0 := zero_of_mul (pow_pos h33 1).ne' (by linear_combination ((-u2)*(u2)^(0:ℕ)*(((u2)*x23)^(0:ℕ)))*h34)
  have h40 : u2*x19*x23 - x19 = 0 := zero_of_mul (pow_pos h33 1).ne' (by linear_combination ((u2*x19)*(u2)^(0:ℕ)*(((u2)*x23)^(0:ℕ)))*h34)
  have h41 : u2*x13*x19*x23 - x13*x19 = 0 := zero_of_mul (pow_pos h33 1).ne' (by linear_combination ((u2*x13*x19)*(u2)^(0:ℕ)*(((u2)*x23)^(0:ℕ)))*h34)
  have h42 : -s1*u2*u3^(2:ℕ)*u4*x13*x19*x23 + s1*u3^(2:ℕ)*u4*x13*x19 + s2*u2*u4^(2:ℕ)*x19*x23 - s2*u4^(2:ℕ)*x19 + u2*u3*u4*u5*x13*x19*x23 - u2*u4*u6*x19*x23 + u2*u7*x23 - u3*u4*u5*x13*x19 + u4*u6*x19 - u7 = 0 := by linear_combination (-u7)*h39 + (s2*u4^(2:ℕ) - u4*u6)*h40 + (-s1*u3^(2:ℕ)*u4 + u3*u4*u5)*h41
  have h43 : y3 = y4 := by linear_combination h32 - ey4 + h42
  exact h43

/-- row two final residual -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((((n 2) * (u 2)) + ((n 1) * (u 4))) - (u 7)) = (0:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 7 10 rfl rfl)]
  exact core5 (g.valR s u 1) (g.valR s u 2) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 27) _ _ _ _ (0:ℝ) (Graph.row wf s u 0 11 (.bin .mul 1 6) rfl rfl) (Graph.row wf s u 1 12 (.bin .sub 8 11) rfl rfl) (Graph.row wf s u 3 14 (.bin .mul 12 13) rfl rfl) (Graph.row wf s u 4 15 (.bin .mul 6 14) rfl rfl) (Graph.row wf s u 5 16 (.bin .sub 9 15) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 2 7) rfl rfl) (Graph.row wf s u 7 18 (.bin .sub 16 17) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 21 (.bin .mul 7 20) rfl rfl) (Graph.row wf s u 11 22 (.bin .sub 10 21) rfl rfl) (Graph.row wf s u 12 23 (.una .rcp 5) rfl rfl) (Graph.row wf s u 13 24 (.bin .mul 22 23) rfl rfl) (Graph.row wf s u 16 27 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 10 ⟨.ge, 5, 27⟩ rfl) rfl rfl rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 11 19])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 69), (1, 823297, 69), (2, 588289, 69)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(524289, 69), (823297, 69), (588289, 69)], [], 1, [(524289, 69), (823297, 69), (588289, 69)], []⟩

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
def stepSource : Source := ⟨3, 8, 0, [
    .state 0,
    .state 1,
    .state 2,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .inp 7,
    .bin .mul 1 6,
    .bin .sub 8 11,
    .una .rcp 3,
    .bin .mul 12 13,
    .bin .mul 6 14,
    .bin .sub 9 15,
    .bin .mul 2 7,
    .bin .sub 16 17,
    .una .rcp 4,
    .bin .mul 18 19,
    .bin .mul 7 20,
    .bin .sub 10 21,
    .una .rcp 5,
    .bin .mul 22 23,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4],
  [14, 20, 24], [⟨.ge, 0, 25⟩, ⟨.le, 0, 26⟩, ⟨.ge, 1, 25⟩, ⟨.le, 1, 26⟩, ⟨.ge, 2, 25⟩, ⟨.le, 2, 26⟩, ⟨.ge, 3, 27⟩, ⟨.le, 3, 26⟩, ⟨.ge, 4, 27⟩, ⟨.le, 4, 26⟩, ⟨.ge, 5, 27⟩, ⟨.le, 5, 26⟩, ⟨.ge, 6, 28⟩, ⟨.le, 6, 29⟩, ⟨.ge, 7, 28⟩, ⟨.le, 7, 29⟩, ⟨.ge, 8, 25⟩, ⟨.le, 8, 26⟩, ⟨.ge, 9, 25⟩, ⟨.le, 9, 26⟩, ⟨.ge, 10, 25⟩, ⟨.le, 10, 26⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
