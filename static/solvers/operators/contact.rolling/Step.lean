import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 7, [
    .bin .mul 6 7,
    .bin .mul 3 3,
    .bin .mul 4 4,
    .bin .add 11 12,
    .una .sqrt 13,
    .una .rcp 10,
    .bin .mul 14 15,
    .bin .sub 16 5,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 17 18,
    .bin .add 5 19,
    .una .neg 3,
    .una .rcp 20,
    .bin .mul 21 22,
    .una .neg 4,
    .bin .mul 22 24,
    .bin .sub 23 0,
    .bin .mul 8 26,
    .bin .sub 25 1,
    .bin .mul 9 28,
    .bin .add 27 29,
    .bin .add 2 30,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f10000000000000 (1) 16384,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1],
  [23, 25, 31], [⟨.ge, 0, 32⟩, ⟨.le, 0, 33⟩, ⟨.ge, 1, 32⟩, ⟨.le, 1, 33⟩, ⟨.ge, 2, 34⟩, ⟨.le, 2, 35⟩, ⟨.ge, 3, 34⟩, ⟨.le, 3, 35⟩, ⟨.ge, 4, 34⟩, ⟨.le, 4, 35⟩, ⟨.ge, 5, 36⟩, ⟨.le, 5, 35⟩, ⟨.ge, 6, 37⟩, ⟨.le, 6, 38⟩, ⟨.ge, 7, 36⟩, ⟨.le, 7, 35⟩, ⟨.ge, 8, 39⟩, ⟨.le, 8, 40⟩, ⟨.ge, 9, 39⟩, ⟨.le, 9, 40⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 110, 132, 35, [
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
    .ldF 128 7 0,
    .ldF 127 7 8,
    .ldF 131 7 16,
    .cvta 12 2,
    .madw 14 1 56 12,
    .ldF 18 14 0,
    .ldF 19 14 8,
    .ldF 20 14 16,
    .ldF 21 14 24,
    .ldF 22 14 32,
    .ldF 23 14 40,
    .ldF 24 14 48,
    .bin .mul 25 21 22,
    .bin .mul 28 18 18,
    .bin .mul 31 19 19,
    .bin .add 34 28 31,
    .una .sqrt 37 34,
    .una .rcp 39 25,
    .bin .mul 41 37 39,
    .bin .sub 44 41 20,
    .immF 49 0,
    .bin .max 47 44 49,
    .bin .add 50 20 47,
    .una .neg 53 18,
    .una .rcp 55 50,
    .bin .mul 57 53 55,
    .una .neg 60 19,
    .bin .mul 62 55 60,
    .immF 70 13848568854164275200,
    .bit .ge 15 18 70,
    .imm32 109 1,
    .and32 16 109 15,
    .immF 84 4625196817309499392,
    .bit .le 19 18 84,
    .and32 20 16 19,
    .bit .ge 23 19 70,
    .and32 24 20 23,
    .bit .le 27 19 84,
    .and32 28 24 27,
    .immF 82 4598175219545276416,
    .bit .ge 31 20 82,
    .and32 32 28 31,
    .bit .le 35 20 84,
    .and32 36 32 35,
    .immF 78 4544132024016830464,
    .bit .ge 39 21 78,
    .and32 40 36 39,
    .immF 80 4593671619917905920,
    .bit .le 43 21 80,
    .and32 44 40 43,
    .bit .ge 47 22 82,
    .and32 48 44 47,
    .bit .le 51 22 84,
    .and32 52 48 51,
    .immF 90 13844065254536904704,
    .bit .ge 55 23 90,
    .and32 56 52 55,
    .immF 92 4620693217682128896,
    .bit .le 59 23 92,
    .and32 60 56 59,
    .bit .ge 63 24 90,
    .and32 64 60 63,
    .bit .le 67 24 92,
    .and32 68 64 67,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 109 1,
    .imm32 107 0,
    .movF 126 131], .next⟩,
  ⟨some 3, true, [
    .and32 74 109 68,
    .bin .sub 93 57 128,
    .bin .mul 96 23 93,
    .bin .sub 99 62 127,
    .bin .mul 102 24 99,
    .bin .add 105 96 102,
    .bin .add 131 126 105,
    .immF 116 13835058055282163712,
    .bit .ge 77 128 116,
    .and32 78 74 77,
    .immF 118 4611686018427387904,
    .bit .le 81 128 118,
    .and32 82 78 81,
    .bit .ge 85 127 116,
    .and32 86 82 85,
    .bit .le 89 127 118,
    .and32 90 86 89,
    .immF 120 13848568854164275200,
    .bit .ge 93 126 120,
    .and32 94 90 93,
    .immF 122 4625196817309499392,
    .bit .le 97 126 122,
    .and32 109 94 97,
    .add32 107 107 1,
    .setpR .lt 3 107 8,
    .movF 126 131,
    .movF 127 62,
    .movF 128 57], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 23 3,
    .madw 25 1 24 23,
    .cvta 27 4,
    .madw 29 1 4 27,
    .stF 25 0 128,
    .stF 25 8 127,
    .stF 25 16 131,
    .st32 29 0 109], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 32, 33, 34, 35, 36, 37, 38, 39, 40],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0, 19, 20, 21, 22, 23, 24, 25, 0, 6, 0, 0, 0, 7, 0, 8, 0, 9, 0, 0, 10, 0, 11, 0, 0, 12, 0, 0, 13, 0, 14, 0, 15, 0, 0, 16, 0, 0, 17, 0, 18, 0, 19, 0, 0],
  [0, 0, 0],
  [0, 26, 27, 28, 29, 30, 31, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(57, (.val 23)), (128, (.val 0)), (23, (.val 8)), (62, (.val 25)), (127, (.val 1)), (24, (.val 9)), (126, (.val 2))], [(109, (.flg true 0)), (68, (.flg false 1048512)), (107, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(128, (.val 0)), (127, (.val 1)), (131, (.val 2))], [(1, .env), (109, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 u3 u4 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x36 x37 y0 y1 y2 y3 y4 : ℝ)
    (ex10 : x10 = (u3 * u4))
    (ex11 : x11 = (u0 * u0))
    (ex12 : x12 = (u1 * u1))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = √x13)
    (ex15 : x15 = x10⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (x16 - u2))
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (max x17 x18))
    (ex20 : x20 = (u2 + x19))
    (ex21 : x21 = (-u0))
    (ex22 : x22 = x20⁻¹)
    (ex23 : x23 = (x21 * x22))
    (ex24 : x24 = (-u1))
    (ex25 : x25 = (x22 * x24))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = ((1:ℤ):ℝ)/((16384:ℕ):ℝ))
    (g10 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g12 : x37 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g14 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x23 * x23))
    (ey1 : y1 = (x25 * x25))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u3 * u4))
    (ey4 : y4 = (y3 * y3))
    : y2 ≤ y4 := by
  rcases lt_or_ge x17 x18 with c0 | c0
  · have h4 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g10 - ex36
    have h6 : (0:ℝ) ≤ -1/16384 + u3 := by linear_combination g12 - ex37
    have h8 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g14 - ex36
    have h10 : x13 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ex13 + ex11 + ex12
    have h11 : x17 = -u2 + x14*x15 := by linear_combination ex17 + ex16
    have h12 : (0:ℝ) < u2 - x14*x15 := by linear_combination c0 - h11 + ex18
    have h13 : x19 = 0 := by linear_combination (max_no ex19 c0.le) + ex18
    have h14 : x20 = u2 := by linear_combination ex20 + h13
    have h15 : x23 = -u0*x22 := by linear_combination ex23 + (x22)*ex21
    have h16 : y0 = u0^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey0 + (x23)*h15 + (-u0*x22)*h15
    have h17 : x25 = -u1*x22 := by linear_combination ex25 + (x22)*ex24
    have h18 : y1 = u1^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey1 + (x25)*h17 + (-u1*x22)*h17
    have h19 : y2 = u0^(2:ℕ)*x22^(2:ℕ) + u1^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey2 + h16 + h18
    have h20 : y4 = u3^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey4 + (y3)*ey3 + (u3*u4)*ey3
    have h21 : (0:ℝ) < u3 := by linear_combination h6
    have h22 : (0:ℝ) < u4 := by linear_combination h8
    have h23 : (0:ℝ) < u2 := by linear_combination h4
    have h24 : (0:ℝ) ≤ x18 := by linear_combination -ex18
    have h26 : (0:ℝ) ≤ x19 := by linear_combination h24 - (max_no ex19 c0.le)
    have h27 : (0:ℝ) < x20 := by linear_combination h23 + h26 - ex20
    have h29 : (u2)*x22 = 1 := by linear_combination (rcp_rel ex22 h27.ne') + (-x22)*h14
    have h30 : (0:ℝ) < x10 := by linear_combination (mul_pos h21 h22) - ex10
    have h31 : (0:ℝ) < u3*u4 := by linear_combination h30 + ex10
    have h32 : (u3*u4)*x15 = 1 := by linear_combination (rcp_rel ex15 h30.ne') + (-x15)*ex10
    have h33 : (0:ℝ) < u2*u3*u4 - x14 := by linear_combination (mul_pos (pow_pos h31 1) h12) + ((-x14)*(u3*u4)^(0:ℕ)*(((u3*u4)*x15)^(0:ℕ)))*h32
    have h34 : (0:ℝ) ≤ x11 := by linear_combination (mul_self_nonneg u0) - ex11
    have h36 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg u1) - ex12
    have h38 : (0:ℝ) ≤ x13 := by linear_combination h34 + h36 - ex13
    have h40 : x14^(2:ℕ) = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination (sqrt_rel ex14 h38) + h10
    have h41 : (0:ℝ) ≤ x14 := sqrt_nonneg' ex14
    have h42 : (0:ℝ) ≤ -u0^(2:ℕ) - u1^(2:ℕ) + u2^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) := by linear_combination (mul_pos (mul_pos (mul_pos h23 h21) h22) h33) + (mul_nonneg h33.le h41) + (1*((-1)*(x14^(0:ℕ)*(u0^(2:ℕ) + u1^(2:ℕ))^(0:ℕ))))*h40
    have h43 : (0:ℝ) ≤ -u0^(2:ℕ)*x22^(2:ℕ) - u1^(2:ℕ)*x22^(2:ℕ) + u3^(2:ℕ)*u4^(2:ℕ) := nonneg_of_mul (pow_pos h23 2) (by linear_combination h42 + (-((-u0^(2:ℕ) - u1^(2:ℕ))*(u2)^(0:ℕ)*(((u2)*x22)^(0:ℕ) + ((u2)*x22)^(1:ℕ))))*h29)
    have h44 : y2 ≤ y4 := by linear_combination h43 + h19 - h20
    exact h44
  · have h4 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g10 - ex36
    have h6 : (0:ℝ) ≤ -1/16384 + u3 := by linear_combination g12 - ex37
    have h8 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g14 - ex36
    have h10 : x13 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ex13 + ex11 + ex12
    have h11 : x17 = -u2 + x14*x15 := by linear_combination ex17 + ex16
    have h12 : (0:ℝ) ≤ -u2 + x14*x15 := by linear_combination c0 - ex18 + h11
    have h13 : x19 = -u2 + x14*x15 := by linear_combination (max_yes ex19 c0) + h11
    have h14 : x20 = x14*x15 := by linear_combination ex20 + h13
    have h15 : x23 = -u0*x22 := by linear_combination ex23 + (x22)*ex21
    have h16 : y0 = u0^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey0 + (x23)*h15 + (-u0*x22)*h15
    have h17 : x25 = -u1*x22 := by linear_combination ex25 + (x22)*ex24
    have h18 : y1 = u1^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey1 + (x25)*h17 + (-u1*x22)*h17
    have h19 : y2 = u0^(2:ℕ)*x22^(2:ℕ) + u1^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey2 + h16 + h18
    have h20 : y4 = u3^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey4 + (y3)*ey3 + (u3*u4)*ey3
    have h21 : (0:ℝ) < u3 := by linear_combination h6
    have h22 : (0:ℝ) < u4 := by linear_combination h8
    have h23 : (0:ℝ) < u2 := by linear_combination h4
    have h24 : (0:ℝ) ≤ x11 := by linear_combination (mul_self_nonneg u0) - ex11
    have h26 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg u1) - ex12
    have h28 : (0:ℝ) ≤ x13 := by linear_combination h24 + h26 - ex13
    have h29 : (0:ℝ) < x10 := by linear_combination (mul_pos h21 h22) - ex10
    have h30 : (0:ℝ) < u3*u4 := by linear_combination h29 + ex10
    have h31 : (u3*u4)*x15 = 1 := by linear_combination (rcp_rel ex15 h29.ne') + (-x15)*ex10
    have h37 : x14^(2:ℕ) = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination (sqrt_rel ex14 h28) + h10
    have h40 : (0:ℝ) ≤ x17 := by linear_combination h12 - h11
    have h41 : (0:ℝ) ≤ x19 := by linear_combination h40 - (max_yes ex19 c0)
    have h42 : (0:ℝ) < x20 := by linear_combination h23 + h41 - ex20
    have h44 : (0:ℝ) < x14*x15 := by linear_combination h42 + h14
    have h45 : (x14*x15)*x22 = 1 := by linear_combination (rcp_rel ex22 h42.ne') + (-x22)*h14
    have h47 : (0:ℝ) ≤ 0 := by norm_num
    have h48 : (0:ℝ) ≤ -u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) - u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + u3^(2:ℕ)*u4^(2:ℕ)*x14^(2:ℕ) := by linear_combination h47 + (-((u3^(2:ℕ)*u4^(2:ℕ))*(x14^(0:ℕ)*(u0^(2:ℕ) + u1^(2:ℕ))^(0:ℕ))))*h37
    have h49 : (0:ℝ) ≤ -u0^(2:ℕ) - u1^(2:ℕ) + u3^(2:ℕ)*u4^(2:ℕ)*x14^(2:ℕ)*x15^(2:ℕ) := nonneg_of_mul (pow_pos h30 2) (by linear_combination h48 + (-((u3^(2:ℕ)*u4^(2:ℕ)*x14^(2:ℕ))*(u3*u4)^(0:ℕ)*(((u3*u4)*x15)^(0:ℕ) + ((u3*u4)*x15)^(1:ℕ))))*h31)
    have h50 : (0:ℝ) ≤ -u0^(2:ℕ)*x22^(2:ℕ) - u1^(2:ℕ)*x22^(2:ℕ) + u3^(2:ℕ)*u4^(2:ℕ) := nonneg_of_mul (pow_pos h44 2) (by linear_combination h49 + (-((-u0^(2:ℕ) - u1^(2:ℕ))*(x14*x15)^(0:ℕ)*(((x14*x15)*x22)^(0:ℕ) + ((x14*x15)*x22)^(1:ℕ))))*h45)
    have h51 : y2 ≤ y4 := by linear_combination h50 + h19 - h20
    exact h51

/-- rolling impulse budget -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 0) * (n 0)) + ((n 1) * (n 1))) ≤ (((u 3) * (u 4)) * ((u 3) * (u 4)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl)]
  exact core0 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 36) (g.valR s u 37) _ _ _ _ _ (Graph.row wf s u 0 10 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 3 3) rfl rfl) (Graph.row wf s u 2 12 (.bin .mul 4 4) rfl rfl) (Graph.row wf s u 3 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 4 14 (.una .sqrt 13) rfl rfl) (Graph.row wf s u 5 15 (.una .rcp 10) rfl rfl) (Graph.row wf s u 6 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .sub 16 5) rfl rfl) (Graph.row wf s u 8 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 19 (.bin .max 17 18) rfl rfl) (Graph.row wf s u 10 20 (.bin .add 5 19) rfl rfl) (Graph.row wf s u 11 21 (.una .neg 3) rfl rfl) (Graph.row wf s u 12 22 (.una .rcp 20) rfl rfl) (Graph.row wf s u 13 23 (.bin .mul 21 22) rfl rfl) (Graph.row wf s u 14 24 (.una .neg 4) rfl rfl) (Graph.row wf s u 15 25 (.bin .mul 22 24) rfl rfl) (Graph.row wf s u 26 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 27 37 (.lit 0x3f10000000000000 (1) 16384) rfl rfl) (h.get 10 ⟨.ge, 5, 36⟩ rfl) (h.get 12 ⟨.ge, 6, 37⟩ rfl) (h.get 14 ⟨.ge, 7, 36⟩ rfl) rfl rfl rfl rfl rfl

theorem core1 (u0 u1 x21 x22 x23 x24 x25 y0 y1 : ℝ)
    (ex21 : x21 = (-u0))
    (ex23 : x23 = (x21 * x22))
    (ex24 : x24 = (-u1))
    (ex25 : x25 = (x22 * x24))
    (ey0 : y0 = (x25 * u0))
    (ey1 : y1 = (x23 * u1))
    : y0 = y1 := by
  have h14 : x23 = -u0*x22 := by linear_combination ex23 + (x22)*ex21
  have h15 : x25 = -u1*x22 := by linear_combination ex25 + (x22)*ex24
  have h16 : y0 = -u0*u1*x22 := by linear_combination ey0 + (u0)*h15
  have h17 : y1 = -u0*u1*x22 := by linear_combination ey1 + (u1)*h14
  have h18 : y0 = y1 := by linear_combination h16 - h17
  exact h18

/-- no transverse rolling impulse -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 1) * (u 0)) = ((n 0) * (u 1))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl)]
  exact core1 (g.valR s u 3) (g.valR s u 4) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) _ _ (Graph.row wf s u 11 21 (.una .neg 3) rfl rfl) (Graph.row wf s u 13 23 (.bin .mul 21 22) rfl rfl) (Graph.row wf s u 14 24 (.una .neg 4) rfl rfl) (Graph.row wf s u 15 25 (.bin .mul 22 24) rfl rfl) rfl rfl

theorem core2 (u0 u1 u2 x17 x18 x19 x20 x21 x22 x23 x24 x25 x36 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (max x17 x18))
    (ex20 : x20 = (u2 + x19))
    (ex21 : x21 = (-u0))
    (ex22 : x22 = x20⁻¹)
    (ex23 : x23 = (x21 * x22))
    (ex24 : x24 = (-u1))
    (ex25 : x25 = (x22 * x24))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g10 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x23 * u2))
    (ey1 : y1 = (u0 + y0))
    (ey2 : y2 = (x25 * u2))
    (ey3 : y3 = (u1 + y2))
    (ey4 : y4 = (x23 * y1))
    (ey5 : y5 = (x25 * y3))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y6 ≤ y7 := by
  have h4 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g10 - ex36
  have h13 : (0:ℝ) ≤ x19 := by linear_combination ((le_max_right _ _).trans_eq ex19.symm) - ex18
  have h14 : x23 = -u0*x22 := by linear_combination ex23 + (x22)*ex21
  have h15 : y0 = -u0*u2*x22 := by linear_combination ey0 + (u2)*h14
  have h16 : y1 = u0 - u0*u2*x22 := by linear_combination ey1 + h15
  have h17 : y4 = u0^(2:ℕ)*u2*x22^(2:ℕ) - u0^(2:ℕ)*x22 := by linear_combination ey4 + (y1)*h14 + (-u0*x22)*h16
  have h18 : x25 = -u1*x22 := by linear_combination ex25 + (x22)*ex24
  have h19 : y2 = -u1*u2*x22 := by linear_combination ey2 + (u2)*h18
  have h20 : y3 = u1 - u1*u2*x22 := by linear_combination ey3 + h19
  have h21 : y5 = u1^(2:ℕ)*u2*x22^(2:ℕ) - u1^(2:ℕ)*x22 := by linear_combination ey5 + (y3)*h18 + (-u1*x22)*h20
  have h22 : y6 = u0^(2:ℕ)*u2*x22^(2:ℕ) - u0^(2:ℕ)*x22 + u1^(2:ℕ)*u2*x22^(2:ℕ) - u1^(2:ℕ)*x22 := by linear_combination ey6 + h17 + h21
  have h23 : (0:ℝ) < u2 := by linear_combination h4
  have h26 : (0:ℝ) < x20 := by linear_combination h23 + h13 - ex20
  have h28 : (0:ℝ) < u2 + x19 := by linear_combination h26 + ex20
  have h29 : (u2 + x19)*x22 = 1 := by linear_combination (rcp_rel ex22 h26.ne') + (-x22)*ex20
  have h30 : (0:ℝ) ≤ u0^(2:ℕ)*x19 + u1^(2:ℕ)*x19 := by linear_combination (mul_nonneg (sq_nonneg (u0^(1:ℕ))) h13) + (mul_nonneg (sq_nonneg (u1^(1:ℕ))) h13)
  have h31 : (0:ℝ) ≤ -u0^(2:ℕ)*u2*x22^(2:ℕ) + u0^(2:ℕ)*x22 - u1^(2:ℕ)*u2*x22^(2:ℕ) + u1^(2:ℕ)*x22 := nonneg_of_mul (pow_pos h28 2) (by linear_combination h30 + (-((u0^(2:ℕ) + u1^(2:ℕ))*(u2 + x19)^(1:ℕ)*(((u2 + x19)*x22)^(0:ℕ)) + (-u0^(2:ℕ)*u2 - u1^(2:ℕ)*u2)*(u2 + x19)^(0:ℕ)*(((u2 + x19)*x22)^(0:ℕ) + ((u2 + x19)*x22)^(1:ℕ))))*h29)
  have h32 : y6 ≤ y7 := by linear_combination h31 + h22 - ey7
  exact h32

/-- trace residual opposes the impulse -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 0) * ((u 0) + ((n 0) * (u 2)))) + ((n 1) * ((u 1) + ((n 1) * (u 2))))) ≤ (0:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl)]
  exact core2 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 36) _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 8 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 19 (.bin .max 17 18) rfl rfl) (Graph.row wf s u 10 20 (.bin .add 5 19) rfl rfl) (Graph.row wf s u 11 21 (.una .neg 3) rfl rfl) (Graph.row wf s u 12 22 (.una .rcp 20) rfl rfl) (Graph.row wf s u 13 23 (.bin .mul 21 22) rfl rfl) (Graph.row wf s u 14 24 (.una .neg 4) rfl rfl) (Graph.row wf s u 15 25 (.bin .mul 22 24) rfl rfl) (Graph.row wf s u 26 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 10 ⟨.ge, 5, 36⟩ rfl) rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core3 (u0 u1 u2 u3 u4 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x36 x37 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : ℝ)
    (ex10 : x10 = (u3 * u4))
    (ex11 : x11 = (u0 * u0))
    (ex12 : x12 = (u1 * u1))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = √x13)
    (ex15 : x15 = x10⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (x16 - u2))
    (ex18 : x18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (max x17 x18))
    (ex20 : x20 = (u2 + x19))
    (ex21 : x21 = (-u0))
    (ex22 : x22 = x20⁻¹)
    (ex23 : x23 = (x21 * x22))
    (ex24 : x24 = (-u1))
    (ex25 : x25 = (x22 * x24))
    (ex36 : x36 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex37 : x37 = ((1:ℤ):ℝ)/((16384:ℕ):ℝ))
    (g10 : x36 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g12 : x37 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g14 : x36 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u3 * u4))
    (ey1 : y1 = (x23 * x23))
    (ey2 : y2 = (x25 * x25))
    (ey3 : y3 = (y1 + y2))
    (ey4 : y4 = (x23 * u2))
    (ey5 : y5 = (u0 + y4))
    (ey6 : y6 = (x25 * u2))
    (ey7 : y7 = (u1 + y6))
    (ey8 : y8 = (y0 * y0))
    (ey9 : y9 = (y8 - y3))
    (ey10 : y10 = (y5 * y5))
    (ey11 : y11 = (y7 * y7))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y9 * y12))
    (ey14 : y14 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y13 = y14 := by
  rcases lt_or_ge x17 x18 with c0 | c0
  · have h4 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g10 - ex36
    have h13 : x19 = 0 := by linear_combination (max_no ex19 c0.le) + ex18
    have h14 : x20 = u2 := by linear_combination ex20 + h13
    have h15 : x23 = -u0*x22 := by linear_combination ex23 + (x22)*ex21
    have h16 : x25 = -u1*x22 := by linear_combination ex25 + (x22)*ex24
    have h17 : y1 = u0^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey1 + (x23)*h15 + (-u0*x22)*h15
    have h18 : y2 = u1^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey2 + (x25)*h16 + (-u1*x22)*h16
    have h19 : y3 = u0^(2:ℕ)*x22^(2:ℕ) + u1^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey3 + h17 + h18
    have h20 : y4 = -u0*u2*x22 := by linear_combination ey4 + (u2)*h15
    have h21 : y5 = u0 - u0*u2*x22 := by linear_combination ey5 + h20
    have h22 : y6 = -u1*u2*x22 := by linear_combination ey6 + (u2)*h16
    have h23 : y7 = u1 - u1*u2*x22 := by linear_combination ey7 + h22
    have h24 : y8 = u3^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey8 + (y0)*ey0 + (u3*u4)*ey0
    have h25 : y9 = -u0^(2:ℕ)*x22^(2:ℕ) - u1^(2:ℕ)*x22^(2:ℕ) + u3^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey9 + h24 - h19
    have h26 : y10 = u0^(2:ℕ) - 2*u0^(2:ℕ)*u2*x22 + u0^(2:ℕ)*u2^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey10 + (y5)*h21 + (u0 - u0*u2*x22)*h21
    have h27 : y11 = u1^(2:ℕ) - 2*u1^(2:ℕ)*u2*x22 + u1^(2:ℕ)*u2^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey11 + (y7)*h23 + (u1 - u1*u2*x22)*h23
    have h28 : y12 = u0^(2:ℕ) - 2*u0^(2:ℕ)*u2*x22 + u0^(2:ℕ)*u2^(2:ℕ)*x22^(2:ℕ) + u1^(2:ℕ) - 2*u1^(2:ℕ)*u2*x22 + u1^(2:ℕ)*u2^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey12 + h26 + h27
    have h29 : y13 = 4*u0^(2:ℕ)*u1^(2:ℕ)*u2*x22^(3:ℕ) - 2*u0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - 2*u0^(2:ℕ)*u1^(2:ℕ)*x22^(2:ℕ) - 2*u0^(2:ℕ)*u2*u3^(2:ℕ)*u4^(2:ℕ)*x22 + u0^(2:ℕ)*u2^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + 2*u0^(4:ℕ)*u2*x22^(3:ℕ) - u0^(4:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - u0^(4:ℕ)*x22^(2:ℕ) - 2*u1^(2:ℕ)*u2*u3^(2:ℕ)*u4^(2:ℕ)*x22 + u1^(2:ℕ)*u2^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22^(2:ℕ) + u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + 2*u1^(4:ℕ)*u2*x22^(3:ℕ) - u1^(4:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - u1^(4:ℕ)*x22^(2:ℕ) := by linear_combination ey13 + (y12)*h25 + (-u0^(2:ℕ)*x22^(2:ℕ) - u1^(2:ℕ)*x22^(2:ℕ) + u3^(2:ℕ)*u4^(2:ℕ))*h28
    have h30 : (0:ℝ) < u2 := by linear_combination h4
    have h31 : (0:ℝ) ≤ x18 := by linear_combination -ex18
    have h33 : (0:ℝ) ≤ x19 := by linear_combination h31 - (max_no ex19 c0.le)
    have h34 : (0:ℝ) < x20 := by linear_combination h30 + h33 - ex20
    have h35 : (u2)*x22 = 1 := by linear_combination (rcp_rel ex22 h34.ne') + (-x22)*h14
    have h36 : 1 - 2*u2*x22 + u2^(2:ℕ)*x22^(2:ℕ) = 0 := zero_of_mul (pow_pos h30 2).ne' (by linear_combination ((-2*u2)*(u2)^(1:ℕ)*(((u2)*x22)^(0:ℕ)) + (u2^(2:ℕ))*(u2)^(0:ℕ)*(((u2)*x22)^(0:ℕ) + ((u2)*x22)^(1:ℕ)))*h35)
    have h37 : u2*x22^(3:ℕ) - 1/2*u2^(2:ℕ)*x22^(4:ℕ) - 1/2*x22^(2:ℕ) = 0 := zero_of_mul (pow_pos h30 4).ne' (by linear_combination ((-1/2)*(u2)^(2:ℕ)*(((u2)*x22)^(0:ℕ) + ((u2)*x22)^(1:ℕ)) + (u2)*(u2)^(1:ℕ)*(((u2)*x22)^(0:ℕ) + ((u2)*x22)^(1:ℕ) + ((u2)*x22)^(2:ℕ)) + (-1/2*u2^(2:ℕ))*(u2)^(0:ℕ)*(((u2)*x22)^(0:ℕ) + ((u2)*x22)^(1:ℕ) + ((u2)*x22)^(2:ℕ) + ((u2)*x22)^(3:ℕ)))*h35)
    have h38 : 4*u0^(2:ℕ)*u1^(2:ℕ)*u2*x22^(3:ℕ) - 2*u0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - 2*u0^(2:ℕ)*u1^(2:ℕ)*x22^(2:ℕ) - 2*u0^(2:ℕ)*u2*u3^(2:ℕ)*u4^(2:ℕ)*x22 + u0^(2:ℕ)*u2^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + 2*u0^(4:ℕ)*u2*x22^(3:ℕ) - u0^(4:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - u0^(4:ℕ)*x22^(2:ℕ) - 2*u1^(2:ℕ)*u2*u3^(2:ℕ)*u4^(2:ℕ)*x22 + u1^(2:ℕ)*u2^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22^(2:ℕ) + u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + 2*u1^(4:ℕ)*u2*x22^(3:ℕ) - u1^(4:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - u1^(4:ℕ)*x22^(2:ℕ) = 0 := by linear_combination (u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ))*h36 + (4*u0^(2:ℕ)*u1^(2:ℕ) + 2*u0^(4:ℕ) + 2*u1^(4:ℕ))*h37
    have h39 : y13 = y14 := by linear_combination h29 - ey14 + h38
    exact h39
  · have h4 : (0:ℝ) ≤ -1/4 + u2 := by linear_combination g10 - ex36
    have h6 : (0:ℝ) ≤ -1/16384 + u3 := by linear_combination g12 - ex37
    have h8 : (0:ℝ) ≤ -1/4 + u4 := by linear_combination g14 - ex36
    have h10 : x13 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ex13 + ex11 + ex12
    have h11 : x17 = -u2 + x14*x15 := by linear_combination ex17 + ex16
    have h12 : (0:ℝ) ≤ -u2 + x14*x15 := by linear_combination c0 - ex18 + h11
    have h13 : x19 = -u2 + x14*x15 := by linear_combination (max_yes ex19 c0) + h11
    have h14 : x20 = x14*x15 := by linear_combination ex20 + h13
    have h15 : x23 = -u0*x22 := by linear_combination ex23 + (x22)*ex21
    have h16 : x25 = -u1*x22 := by linear_combination ex25 + (x22)*ex24
    have h17 : y1 = u0^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey1 + (x23)*h15 + (-u0*x22)*h15
    have h18 : y2 = u1^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey2 + (x25)*h16 + (-u1*x22)*h16
    have h19 : y3 = u0^(2:ℕ)*x22^(2:ℕ) + u1^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey3 + h17 + h18
    have h20 : y4 = -u0*u2*x22 := by linear_combination ey4 + (u2)*h15
    have h21 : y5 = u0 - u0*u2*x22 := by linear_combination ey5 + h20
    have h22 : y6 = -u1*u2*x22 := by linear_combination ey6 + (u2)*h16
    have h23 : y7 = u1 - u1*u2*x22 := by linear_combination ey7 + h22
    have h24 : y8 = u3^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey8 + (y0)*ey0 + (u3*u4)*ey0
    have h25 : y9 = -u0^(2:ℕ)*x22^(2:ℕ) - u1^(2:ℕ)*x22^(2:ℕ) + u3^(2:ℕ)*u4^(2:ℕ) := by linear_combination ey9 + h24 - h19
    have h26 : y10 = u0^(2:ℕ) - 2*u0^(2:ℕ)*u2*x22 + u0^(2:ℕ)*u2^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey10 + (y5)*h21 + (u0 - u0*u2*x22)*h21
    have h27 : y11 = u1^(2:ℕ) - 2*u1^(2:ℕ)*u2*x22 + u1^(2:ℕ)*u2^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey11 + (y7)*h23 + (u1 - u1*u2*x22)*h23
    have h28 : y12 = u0^(2:ℕ) - 2*u0^(2:ℕ)*u2*x22 + u0^(2:ℕ)*u2^(2:ℕ)*x22^(2:ℕ) + u1^(2:ℕ) - 2*u1^(2:ℕ)*u2*x22 + u1^(2:ℕ)*u2^(2:ℕ)*x22^(2:ℕ) := by linear_combination ey12 + h26 + h27
    have h29 : y13 = 4*u0^(2:ℕ)*u1^(2:ℕ)*u2*x22^(3:ℕ) - 2*u0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - 2*u0^(2:ℕ)*u1^(2:ℕ)*x22^(2:ℕ) - 2*u0^(2:ℕ)*u2*u3^(2:ℕ)*u4^(2:ℕ)*x22 + u0^(2:ℕ)*u2^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + 2*u0^(4:ℕ)*u2*x22^(3:ℕ) - u0^(4:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - u0^(4:ℕ)*x22^(2:ℕ) - 2*u1^(2:ℕ)*u2*u3^(2:ℕ)*u4^(2:ℕ)*x22 + u1^(2:ℕ)*u2^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22^(2:ℕ) + u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + 2*u1^(4:ℕ)*u2*x22^(3:ℕ) - u1^(4:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - u1^(4:ℕ)*x22^(2:ℕ) := by linear_combination ey13 + (y12)*h25 + (-u0^(2:ℕ)*x22^(2:ℕ) - u1^(2:ℕ)*x22^(2:ℕ) + u3^(2:ℕ)*u4^(2:ℕ))*h28
    have h30 : (0:ℝ) < u2 := by linear_combination h4
    have h31 : (0:ℝ) ≤ x11 := by linear_combination (mul_self_nonneg u0) - ex11
    have h33 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg u1) - ex12
    have h35 : (0:ℝ) ≤ x13 := by linear_combination h31 + h33 - ex13
    have h36 : (0:ℝ) < u3 := by linear_combination h6
    have h37 : (0:ℝ) < u4 := by linear_combination h8
    have h38 : (0:ℝ) < x10 := by linear_combination (mul_pos h36 h37) - ex10
    have h39 : (0:ℝ) < u3*u4 := by linear_combination h38 + ex10
    have h40 : (u3*u4)*x15 = 1 := by linear_combination (rcp_rel ex15 h38.ne') + (-x15)*ex10
    have h46 : x14^(2:ℕ) = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination (sqrt_rel ex14 h35) + h10
    have h49 : (0:ℝ) ≤ x17 := by linear_combination h12 - h11
    have h50 : (0:ℝ) ≤ x19 := by linear_combination h49 - (max_yes ex19 c0)
    have h51 : (0:ℝ) < x20 := by linear_combination h30 + h50 - ex20
    have h52 : (0:ℝ) < x14*x15 := by linear_combination h51 + h14
    have h53 : (x14*x15)*x22 = 1 := by linear_combination (rcp_rel ex22 h51.ne') + (-x22)*h14
    have h54 : u0^(2:ℕ)*u1^(2:ℕ) - 1/2*u0^(2:ℕ)*x14^(2:ℕ) + 1/2*u0^(4:ℕ) - 1/2*u1^(2:ℕ)*x14^(2:ℕ) + 1/2*u1^(4:ℕ) = 0 := by linear_combination ((-1/2*u0^(2:ℕ) - 1/2*u1^(2:ℕ))*(x14^(0:ℕ)*(u0^(2:ℕ) + u1^(2:ℕ))^(0:ℕ)))*h46
    have h55 : u0^(2:ℕ)*u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) - 1/2*u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x14^(2:ℕ) + 1/2*u0^(4:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) - 1/2*u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x14^(2:ℕ) + 1/2*u1^(4:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) = 0 := by linear_combination (u3^(2:ℕ)*u4^(2:ℕ))*h54
    have h56 : u0^(2:ℕ)*u1^(2:ℕ) - 1/2*u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x14^(2:ℕ)*x15^(2:ℕ) + 1/2*u0^(4:ℕ) - 1/2*u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x14^(2:ℕ)*x15^(2:ℕ) + 1/2*u1^(4:ℕ) = 0 := zero_of_mul (pow_pos h39 2).ne' (by linear_combination h55 + ((-1/2*u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x14^(2:ℕ) - 1/2*u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x14^(2:ℕ))*(u3*u4)^(0:ℕ)*(((u3*u4)*x15)^(0:ℕ) + ((u3*u4)*x15)^(1:ℕ)))*h40)
    have h57 : u0^(2:ℕ)*u1^(2:ℕ)*x22^(2:ℕ) - 1/2*u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + 1/2*u0^(4:ℕ)*x22^(2:ℕ) - 1/2*u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + 1/2*u1^(4:ℕ)*x22^(2:ℕ) = 0 := zero_of_mul (pow_pos h52 2).ne' (by linear_combination h56 + ((u0^(2:ℕ)*u1^(2:ℕ) + 1/2*u0^(4:ℕ) + 1/2*u1^(4:ℕ))*(x14*x15)^(0:ℕ)*(((x14*x15)*x22)^(0:ℕ) + ((x14*x15)*x22)^(1:ℕ)))*h53)
    have h58 : u0^(2:ℕ)*u1^(2:ℕ)*x22^(3:ℕ) - 1/2*u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22 + 1/2*u0^(4:ℕ)*x22^(3:ℕ) - 1/2*u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22 + 1/2*u1^(4:ℕ)*x22^(3:ℕ) = 0 := zero_of_mul (pow_pos h52 3).ne' (by linear_combination h56 + ((-1/2*u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) - 1/2*u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ))*(x14*x15)^(2:ℕ)*(((x14*x15)*x22)^(0:ℕ)) + (u0^(2:ℕ)*u1^(2:ℕ) + 1/2*u0^(4:ℕ) + 1/2*u1^(4:ℕ))*(x14*x15)^(0:ℕ)*(((x14*x15)*x22)^(0:ℕ) + ((x14*x15)*x22)^(1:ℕ) + ((x14*x15)*x22)^(2:ℕ)))*h53)
    have h59 : u0^(2:ℕ)*u1^(2:ℕ)*x22^(4:ℕ) - 1/2*u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22^(2:ℕ) + 1/2*u0^(4:ℕ)*x22^(4:ℕ) - 1/2*u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22^(2:ℕ) + 1/2*u1^(4:ℕ)*x22^(4:ℕ) = 0 := zero_of_mul (pow_pos h52 4).ne' (by linear_combination h56 + ((-1/2*u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) - 1/2*u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ))*(x14*x15)^(2:ℕ)*(((x14*x15)*x22)^(0:ℕ) + ((x14*x15)*x22)^(1:ℕ)) + (u0^(2:ℕ)*u1^(2:ℕ) + 1/2*u0^(4:ℕ) + 1/2*u1^(4:ℕ))*(x14*x15)^(0:ℕ)*(((x14*x15)*x22)^(0:ℕ) + ((x14*x15)*x22)^(1:ℕ) + ((x14*x15)*x22)^(2:ℕ) + ((x14*x15)*x22)^(3:ℕ)))*h53)
    have h60 : 4*u0^(2:ℕ)*u1^(2:ℕ)*u2*x22^(3:ℕ) - 2*u0^(2:ℕ)*u1^(2:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - 2*u0^(2:ℕ)*u1^(2:ℕ)*x22^(2:ℕ) - 2*u0^(2:ℕ)*u2*u3^(2:ℕ)*u4^(2:ℕ)*x22 + u0^(2:ℕ)*u2^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + 2*u0^(4:ℕ)*u2*x22^(3:ℕ) - u0^(4:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - u0^(4:ℕ)*x22^(2:ℕ) - 2*u1^(2:ℕ)*u2*u3^(2:ℕ)*u4^(2:ℕ)*x22 + u1^(2:ℕ)*u2^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ)*x22^(2:ℕ) + u1^(2:ℕ)*u3^(2:ℕ)*u4^(2:ℕ) + 2*u1^(4:ℕ)*u2*x22^(3:ℕ) - u1^(4:ℕ)*u2^(2:ℕ)*x22^(4:ℕ) - u1^(4:ℕ)*x22^(2:ℕ) = 0 := by linear_combination (-2)*h57 + (4*u2)*h58 + (-2*u2^(2:ℕ))*h59
    have h61 : y13 = y14 := by linear_combination h29 - ey14 + h60
    exact h61

/-- trace residual vanishes inside the disk -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((((u 3) * (u 4)) * ((u 3) * (u 4))) - (((n 0) * (n 0)) + ((n 1) * (n 1)))) * ((((u 0) + ((n 0) * (u 2))) * ((u 0) + ((n 0) * (u 2)))) + (((u 1) + ((n 1) * (u 2))) * ((u 1) + ((n 1) * (u 2)))))) = (0:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl)]
  exact core3 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 36) (g.valR s u 37) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 10 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 3 3) rfl rfl) (Graph.row wf s u 2 12 (.bin .mul 4 4) rfl rfl) (Graph.row wf s u 3 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 4 14 (.una .sqrt 13) rfl rfl) (Graph.row wf s u 5 15 (.una .rcp 10) rfl rfl) (Graph.row wf s u 6 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .sub 16 5) rfl rfl) (Graph.row wf s u 8 18 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 19 (.bin .max 17 18) rfl rfl) (Graph.row wf s u 10 20 (.bin .add 5 19) rfl rfl) (Graph.row wf s u 11 21 (.una .neg 3) rfl rfl) (Graph.row wf s u 12 22 (.una .rcp 20) rfl rfl) (Graph.row wf s u 13 23 (.bin .mul 21 22) rfl rfl) (Graph.row wf s u 14 24 (.una .neg 4) rfl rfl) (Graph.row wf s u 15 25 (.bin .mul 22 24) rfl rfl) (Graph.row wf s u 26 36 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 27 37 (.lit 0x3f10000000000000 (1) 16384) rfl rfl) (h.get 10 ⟨.ge, 5, 36⟩ rfl) (h.get 12 ⟨.ge, 6, 37⟩ rfl) (h.get 14 ⟨.ge, 7, 36⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core4 (s0 s1 s2 u0 u1 u5 u6 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex21 : x21 = (-u0))
    (ex23 : x23 = (x21 * x22))
    (ex24 : x24 = (-u1))
    (ex25 : x25 = (x22 * x24))
    (ex26 : x26 = (x23 - s0))
    (ex27 : x27 = (u5 * x26))
    (ex28 : x28 = (x25 - s1))
    (ex29 : x29 = (u6 * x28))
    (ex30 : x30 = (x27 + x29))
    (ex31 : x31 = (s2 + x30))
    (ey0 : y0 = (x23 * u5))
    (ey1 : y1 = (x31 - y0))
    (ey2 : y2 = (x25 * u6))
    (ey3 : y3 = (y1 - y2))
    (ey4 : y4 = (s0 * u5))
    (ey5 : y5 = (s2 - y4))
    (ey6 : y6 = (s1 * u6))
    (ey7 : y7 = (y5 - y6))
    : y3 = y7 := by
  have h24 : x23 = -u0*x22 := by linear_combination ex23 + (x22)*ex21
  have h25 : x26 = -s0 - u0*x22 := by linear_combination ex26 + h24
  have h26 : x27 = -s0*u5 - u0*u5*x22 := by linear_combination ex27 + (u5)*h25
  have h27 : x25 = -u1*x22 := by linear_combination ex25 + (x22)*ex24
  have h28 : x28 = -s1 - u1*x22 := by linear_combination ex28 + h27
  have h29 : x29 = -s1*u6 - u1*u6*x22 := by linear_combination ex29 + (u6)*h28
  have h30 : x30 = -s0*u5 - s1*u6 - u0*u5*x22 - u1*u6*x22 := by linear_combination ex30 + h26 + h29
  have h31 : x31 = -s0*u5 - s1*u6 + s2 - u0*u5*x22 - u1*u6*x22 := by linear_combination ex31 + h30
  have h32 : y0 = -u0*u5*x22 := by linear_combination ey0 + (u5)*h24
  have h33 : y1 = -s0*u5 - s1*u6 + s2 - u1*u6*x22 := by linear_combination ey1 + h31 - h32
  have h34 : y2 = -u1*u6*x22 := by linear_combination ey2 + (u6)*h27
  have h35 : y5 = -s0*u5 + s2 := by linear_combination ey5 - ey4
  have h36 : y3 = -s0*u5 - s1*u6 + s2 := by linear_combination ey3 + h33 - h34
  have h37 : y7 = -s0*u5 - s1*u6 + s2 := by linear_combination ey7 + h35 - ey6
  have h38 : y3 = y7 := by linear_combination h36 - h37
  exact h38

/-- velocity excluding rolling is conserved -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((n 2) - ((n 0) * (u 5))) - ((n 1) * (u 6))) = (((s 2) - ((s 0) * (u 5))) - ((s 1) * (u 6)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 5 8 rfl rfl), ← (Graph.input wf s u 6 9 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 8) (g.valR s u 9) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) _ _ _ _ _ _ _ _ (Graph.row wf s u 11 21 (.una .neg 3) rfl rfl) (Graph.row wf s u 13 23 (.bin .mul 21 22) rfl rfl) (Graph.row wf s u 14 24 (.una .neg 4) rfl rfl) (Graph.row wf s u 15 25 (.bin .mul 22 24) rfl rfl) (Graph.row wf s u 16 26 (.bin .sub 23 0) rfl rfl) (Graph.row wf s u 17 27 (.bin .mul 8 26) rfl rfl) (Graph.row wf s u 18 28 (.bin .sub 25 1) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 9 28) rfl rfl) (Graph.row wf s u 20 30 (.bin .add 27 29) rfl rfl) (Graph.row wf s u 21 31 (.bin .add 2 30) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 10 31])
def gStep : StepCert := ⟨160, gPlan, [(0, 231705, 40), (1, 231705, 40), (2, 231705, 36)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(231705, 40), (231705, 40), (231705, 36)], [], 1, [(231705, 40), (231705, 40), (231705, 36)], []⟩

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
def stepSource : Source := ⟨3, 7, 0, [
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
    .bin .mul 6 7,
    .bin .mul 3 3,
    .bin .mul 4 4,
    .bin .add 11 12,
    .una .sqrt 13,
    .una .rcp 10,
    .bin .mul 14 15,
    .bin .sub 16 5,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 17 18,
    .bin .add 5 19,
    .una .neg 3,
    .una .rcp 20,
    .bin .mul 21 22,
    .una .neg 4,
    .bin .mul 22 24,
    .bin .sub 23 0,
    .bin .mul 8 26,
    .bin .sub 25 1,
    .bin .mul 9 28,
    .bin .add 27 29,
    .bin .add 2 30,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3f10000000000000 (1) 16384,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1],
  [23, 25, 31], [⟨.ge, 0, 32⟩, ⟨.le, 0, 33⟩, ⟨.ge, 1, 32⟩, ⟨.le, 1, 33⟩, ⟨.ge, 2, 34⟩, ⟨.le, 2, 35⟩, ⟨.ge, 3, 34⟩, ⟨.le, 3, 35⟩, ⟨.ge, 4, 34⟩, ⟨.le, 4, 35⟩, ⟨.ge, 5, 36⟩, ⟨.le, 5, 35⟩, ⟨.ge, 6, 37⟩, ⟨.le, 6, 38⟩, ⟨.ge, 7, 36⟩, ⟨.le, 7, 35⟩, ⟨.ge, 8, 39⟩, ⟨.le, 8, 40⟩, ⟨.ge, 9, 39⟩, ⟨.le, 9, 40⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
