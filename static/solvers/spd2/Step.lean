import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨5, 7, [
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 12 6,
    .bin .add 6 12,
    .bin .mul 13 14,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 5 16,
    .bin .mul 7 17,
    .lit 0x4020000000000000 (8) 1,
    .bin .add 18 19,
    .bin .sub 7 16,
    .bin .mul 16 21,
    .bin .add 20 22,
    .bin .add 15 23,
    .una .rcp 24,
    .bin .mul 7 8,
    .bin .mul 6 9,
    .bin .sub 26 27,
    .bin .mul 25 28,
    .bin .mul 5 9,
    .bin .mul 6 8,
    .bin .sub 30 31,
    .bin .mul 25 32,
    .bin .mul 5 10,
    .bin .mul 6 11,
    .bin .add 34 35,
    .bin .sub 36 8,
    .bin .mul 6 10,
    .bin .mul 7 11,
    .bin .add 38 39,
    .bin .sub 40 9,
    .bin .mul 37 37,
    .bin .mul 41 41,
    .bin .add 42 43,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 44 45,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1],
  [29, 33, 37, 41, 46], [⟨.ge, 5, 16⟩, ⟨.le, 5, 19⟩, ⟨.ge, 6, 47⟩, ⟨.le, 6, 12⟩, ⟨.ge, 7, 16⟩, ⟨.le, 7, 19⟩, ⟨.ge, 8, 48⟩, ⟨.le, 8, 49⟩, ⟨.ge, 9, 48⟩, ⟨.le, 9, 49⟩, ⟨.ge, 10, 48⟩, ⟨.le, 10, 49⟩, ⟨.ge, 11, 48⟩, ⟨.le, 11, 49⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 83, 158, 39, [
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
    .ldF 153 7 0,
    .ldF 154 7 8,
    .ldF 155 7 16,
    .ldF 156 7 24,
    .ldF 157 7 32,
    .cvta 14 2,
    .madw 16 1 56 14,
    .ldF 21 16 0,
    .ldF 22 16 8,
    .ldF 23 16 16,
    .ldF 24 16 24,
    .ldF 25 16 32,
    .ldF 26 16 40,
    .ldF 27 16 48,
    .immF 127 4607182418800017408,
    .bin .sub 28 127 22,
    .bin .add 31 22 127,
    .bin .mul 34 28 31,
    .immF 129 4613937818241073152,
    .bin .sub 37 21 129,
    .bin .mul 40 23 37,
    .immF 131 4620693217682128896,
    .bin .add 43 40 131,
    .bin .sub 46 23 129,
    .bin .mul 49 129 46,
    .bin .add 52 43 49,
    .bin .add 55 34 52,
    .una .rcp 58 55,
    .bin .mul 60 23 24,
    .bin .mul 63 22 25,
    .bin .sub 66 60 63,
    .bin .mul 69 58 66,
    .bin .mul 72 21 25,
    .bin .mul 75 22 24,
    .bin .sub 78 72 75,
    .bin .mul 81 58 78,
    .bin .mul 84 21 26,
    .bin .mul 87 22 27,
    .bin .add 90 84 87,
    .bin .sub 93 90 24,
    .bin .mul 96 22 26,
    .bin .mul 99 23 27,
    .bin .add 102 96 99,
    .bin .sub 105 102 25,
    .bin .mul 108 93 93,
    .bin .mul 111 105 105,
    .bin .add 114 108 111,
    .immF 119 4598175219545276416,
    .bin .mul 117 114 119,
    .bit .ge 15 21 129,
    .imm32 82 1,
    .and32 16 82 15,
    .bit .le 19 21 131,
    .and32 20 16 19,
    .immF 125 13830554455654793216,
    .bit .ge 23 22 125,
    .and32 24 20 23,
    .bit .le 27 22 127,
    .and32 28 24 27,
    .bit .ge 31 23 129,
    .and32 32 28 31,
    .bit .le 35 23 131,
    .and32 36 32 35,
    .immF 145 13848568854164275200,
    .bit .ge 39 24 145,
    .and32 40 36 39,
    .immF 147 4625196817309499392,
    .bit .le 43 24 147,
    .and32 44 40 43,
    .bit .ge 47 25 145,
    .and32 48 44 47,
    .bit .le 51 25 147,
    .and32 52 48 51,
    .bit .ge 55 26 145,
    .and32 56 52 55,
    .bit .le 59 26 147,
    .and32 60 56 59,
    .bit .ge 63 27 145,
    .and32 64 60 63,
    .bit .le 67 27 147,
    .and32 68 64 67,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 82 1,
    .imm32 80 0], .next⟩,
  ⟨some 3, true, [
    .and32 82 82 68,
    .add32 80 80 1,
    .setpR .lt 3 80 8,
    .movF 153 69,
    .movF 154 81,
    .movF 155 93,
    .movF 156 105,
    .movF 157 117], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 25 3,
    .madw 27 1 40 25,
    .cvta 29 4,
    .madw 31 1 4 29,
    .stF 27 0 153,
    .stF 27 8 154,
    .stF 27 16 155,
    .stF 27 24 156,
    .stF 27 32 157,
    .st32 31 0 82], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 0, 0, 5, 6, 7, 8, 9, 10, 11, 0, 13, 14, 15, 0, 17, 18, 0, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 0, 46, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 6, 0, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(69, (.val 29)), (81, (.val 33)), (93, (.val 37)), (105, (.val 41)), (117, (.val 46))], [(82, (.flg true 0)), (68, (.flg false 16383)), (80, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(153, (.val 0)), (154, (.val 1)), (155, (.val 2)), (156, (.val 3)), (157, (.val 4))], [(1, .env), (82, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 x12 x16 x47 y0 y1 y2 y3 : ℝ)
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex47 : x47 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x16 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x47 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (g4 : x16 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u0 * u2))
    (ey2 : y2 = (u1 * u1))
    (ey3 : y3 = (y1 - y2))
    : y0 ≤ y3 := by
  have h0 : (0:ℝ) ≤ -3 + u0 := by linear_combination g0 - ex16
  have h2 : (0:ℝ) ≤ 1 + u1 := by linear_combination g2 - ex47
  have h3 : (0:ℝ) ≤ 1 - u1 := by linear_combination g3 + ex12
  have h4 : (0:ℝ) ≤ -3 + u2 := by linear_combination g4 - ex16
  have h6 : y3 = u0*u2 - u1^(2:ℕ) := by linear_combination ey3 + ey1 - ey2
  have h7 : (0:ℝ) < u0 := by linear_combination h0
  have h8 : (0:ℝ) < u2 := by linear_combination h4
  have h9 : (0:ℝ) ≤ -8 + u0*u2 - u1^(2:ℕ) := by linear_combination 8/3*h4 + 8/9*(mul_nonneg h8.le h0) + 1/3*(mul_nonneg (sq_nonneg (u1^(1:ℕ))) h0) + 1/3*(mul_nonneg (sq_nonneg (u1^(1:ℕ))) h4) + 1/9*(mul_nonneg (mul_pos h7 h8).le (mul_nonneg h2 h3)) + 1/9*(mul_nonneg (sq_nonneg (u1^(1:ℕ))) (mul_nonneg h0 h4))
  have h10 : y0 ≤ y3 := by linear_combination h9 + ey0 - h6
  exact h10

/-- determinant floor -/
def Fact0 (s u n : Nat → ℝ) : Prop := (8:ℝ) ≤ (((u 0) * (u 2)) - ((u 1) * (u 1)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 5 rfl rfl), ← (Graph.input wf s u 2 7 rfl rfl), ← (Graph.input wf s u 1 6 rfl rfl)]
  exact core0 (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 12) (g.valR s u 16) (g.valR s u 47) (8:ℝ) _ _ _ (Graph.row wf s u 0 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 16 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 35 47 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 0 ⟨.ge, 5, 16⟩ rfl) (h.get 2 ⟨.ge, 6, 47⟩ rfl) (h.get 3 ⟨.le, 6, 12⟩ rfl) (h.get 4 ⟨.ge, 7, 16⟩ rfl) (by norm_num) rfl rfl rfl

theorem core1 (u1 x12 x47 y0 y1 y2 y3 y4 : ℝ)
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex47 : x47 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x47 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y1 - u1))
    (ey3 : y3 = (u1 + y1))
    (ey4 : y4 = (y2 * y3))
    : y0 ≤ y4 := by
  have h0 : (0:ℝ) ≤ 1 + u1 := by linear_combination g2 - ex47
  have h1 : (0:ℝ) ≤ 1 - u1 := by linear_combination g3 + ex12
  have h2 : y2 = 1 - u1 := by linear_combination ey2 + ey1
  have h3 : y3 = 1 + u1 := by linear_combination ey3 + ey1
  have h4 : y4 = 1 - u1^(2:ℕ) := by linear_combination ey4 + (y3)*h2 + (1 - u1)*h3
  have h5 : (0:ℝ) ≤ 1 - u1^(2:ℕ) := by linear_combination (mul_nonneg h0 h1)
  have h6 : y0 ≤ y4 := by linear_combination h5 + ey0 - h4
  exact h6

/-- nonnegative coupling weight -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (((1:ℝ) - (u 1)) * ((u 1) + (1:ℝ)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 6 rfl rfl)]
  exact core1 (g.valR s u 6) (g.valR s u 12) (g.valR s u 47) (0:ℝ) (1:ℝ) _ _ _ (Graph.row wf s u 0 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 35 47 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 2 ⟨.ge, 6, 47⟩ rfl) (h.get 3 ⟨.le, 6, 12⟩ rfl) (by norm_num) (by norm_num) rfl rfl rfl

theorem core2 (u0 u1 u2 u3 u4 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x47 y0 y1 y2 : ℝ)
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x12 - u1))
    (ex14 : x14 = (u1 + x12))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (u0 - x16))
    (ex18 : x18 = (u2 * x17))
    (ex19 : x19 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = (x18 + x19))
    (ex21 : x21 = (u2 - x16))
    (ex22 : x22 = (x16 * x21))
    (ex23 : x23 = (x20 + x22))
    (ex24 : x24 = (x15 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (u2 * u3))
    (ex27 : x27 = (u1 * u4))
    (ex28 : x28 = (x26 - x27))
    (ex29 : x29 = (x25 * x28))
    (ex30 : x30 = (u0 * u4))
    (ex31 : x31 = (u1 * u3))
    (ex32 : x32 = (x30 - x31))
    (ex33 : x33 = (x25 * x32))
    (ex47 : x47 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x16 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x47 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (g4 : x16 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x29 * u0))
    (ey1 : y1 = (x33 * u1))
    (ey2 : y2 = (y0 + y1))
    : y2 = u3 := by
  have h0 : (0:ℝ) ≤ -3 + u0 := by linear_combination g0 - ex16
  have h2 : (0:ℝ) ≤ 1 + u1 := by linear_combination g2 - ex47
  have h3 : (0:ℝ) ≤ 1 - u1 := by linear_combination g3 + ex12
  have h4 : (0:ℝ) ≤ -3 + u2 := by linear_combination g4 - ex16
  have h10 : x13 = 1 - u1 := by linear_combination ex13 + ex12
  have h11 : x14 = 1 + u1 := by linear_combination ex14 + ex12
  have h12 : x15 = 1 - u1^(2:ℕ) := by linear_combination ex15 + (x14)*h10 + (1 - u1)*h11
  have h13 : x17 = -3 + u0 := by linear_combination ex17 - ex16
  have h14 : x18 = u0*u2 - 3*u2 := by linear_combination ex18 + (u2)*h13
  have h15 : x20 = 8 + u0*u2 - 3*u2 := by linear_combination ex20 + h14 + ex19
  have h16 : x21 = -3 + u2 := by linear_combination ex21 - ex16
  have h17 : x22 = -9 + 3*u2 := by linear_combination ex22 + (x21)*ex16 + (3)*h16
  have h18 : x23 = -1 + u0*u2 := by linear_combination ex23 + h15 + h17
  have h19 : x24 = u0*u2 - u1^(2:ℕ) := by linear_combination ex24 + h12 + h18
  have h20 : x28 = -u1*u4 + u2*u3 := by linear_combination ex28 + ex26 - ex27
  have h21 : x29 = -u1*u4*x25 + u2*u3*x25 := by linear_combination ex29 + (x25)*h20
  have h22 : x32 = u0*u4 - u1*u3 := by linear_combination ex32 + ex30 - ex31
  have h23 : x33 = u0*u4*x25 - u1*u3*x25 := by linear_combination ex33 + (x25)*h22
  have h24 : y0 = -u0*u1*u4*x25 + u0*u2*u3*x25 := by linear_combination ey0 + (u0)*h21
  have h25 : y1 = u0*u1*u4*x25 - u1^(2:ℕ)*u3*x25 := by linear_combination ey1 + (u1)*h23
  have h26 : y2 = u0*u2*u3*x25 - u1^(2:ℕ)*u3*x25 := by linear_combination ey2 + h24 + h25
  have h28 : (0:ℝ) ≤ x13 := by linear_combination h3 - h10
  have h29 : (0:ℝ) ≤ x14 := by linear_combination h2 - h11
  have h30 : (0:ℝ) ≤ x15 := by linear_combination (mul_nonneg h28 h29) - ex15
  have h32 : (0:ℝ) < u2 := by linear_combination h4
  have h34 : (0:ℝ) ≤ x17 := by linear_combination h0 - h13
  have h35 : (0:ℝ) ≤ x18 := by linear_combination (mul_nonneg h32.le h34) - ex18
  have h37 : (0:ℝ) < x19 := by linear_combination -ex19
  have h38 : (0:ℝ) < x20 := by linear_combination h35 + h37 - ex20
  have h39 : (0:ℝ) < x16 := by linear_combination -ex16
  have h40 : (0:ℝ) ≤ x21 := by linear_combination h4 - h16
  have h41 : (0:ℝ) ≤ x22 := by linear_combination (mul_nonneg h39.le h40) - ex22
  have h43 : (0:ℝ) < x23 := by linear_combination h38 + h41 - ex23
  have h44 : (0:ℝ) < x24 := by linear_combination h30 + h43 - ex24
  have h45 : (0:ℝ) < u0*u2 - u1^(2:ℕ) := by linear_combination h44 + h19
  have h46 : (u0*u2 - u1^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h44.ne') + (-x25)*h19
  have h47 : 1 - u0*u2*x25 + u1^(2:ℕ)*x25 = 0 := zero_of_mul (pow_pos h45 1).ne' (by linear_combination ((-u0*u2 + u1^(2:ℕ))*(u0*u2 - u1^(2:ℕ))^(0:ℕ)*(((u0*u2 - u1^(2:ℕ))*x25)^(0:ℕ)))*h46)
  have h48 : u0*u2*u3*x25 - u1^(2:ℕ)*u3*x25 - u3 = 0 := by linear_combination (-u3)*h47
  have h49 : y2 = u3 := by linear_combination h26 + h48
  exact h49

/-- first equation -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 0) * (u 0)) + ((n 1) * (u 1))) = (u 3)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 5 rfl rfl), ← (Graph.input wf s u 1 6 rfl rfl), ← (Graph.input wf s u 3 8 rfl rfl)]
  exact core2 (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 47) _ _ _ (Graph.row wf s u 0 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 13 (.bin .sub 12 6) rfl rfl) (Graph.row wf s u 2 14 (.bin .add 6 12) rfl rfl) (Graph.row wf s u 3 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 4 16 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 5 17 (.bin .sub 5 16) rfl rfl) (Graph.row wf s u 6 18 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 7 19 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 8 20 (.bin .add 18 19) rfl rfl) (Graph.row wf s u 9 21 (.bin .sub 7 16) rfl rfl) (Graph.row wf s u 10 22 (.bin .mul 16 21) rfl rfl) (Graph.row wf s u 11 23 (.bin .add 20 22) rfl rfl) (Graph.row wf s u 12 24 (.bin .add 15 23) rfl rfl) (Graph.row wf s u 13 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 14 26 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 15 27 (.bin .mul 6 9) rfl rfl) (Graph.row wf s u 16 28 (.bin .sub 26 27) rfl rfl) (Graph.row wf s u 17 29 (.bin .mul 25 28) rfl rfl) (Graph.row wf s u 18 30 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 19 31 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 20 32 (.bin .sub 30 31) rfl rfl) (Graph.row wf s u 21 33 (.bin .mul 25 32) rfl rfl) (Graph.row wf s u 35 47 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 0 ⟨.ge, 5, 16⟩ rfl) (h.get 2 ⟨.ge, 6, 47⟩ rfl) (h.get 3 ⟨.le, 6, 12⟩ rfl) (h.get 4 ⟨.ge, 7, 16⟩ rfl) rfl rfl rfl

theorem core3 (u0 u1 u2 u3 u4 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x47 y0 y1 y2 : ℝ)
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x12 - u1))
    (ex14 : x14 = (u1 + x12))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (u0 - x16))
    (ex18 : x18 = (u2 * x17))
    (ex19 : x19 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = (x18 + x19))
    (ex21 : x21 = (u2 - x16))
    (ex22 : x22 = (x16 * x21))
    (ex23 : x23 = (x20 + x22))
    (ex24 : x24 = (x15 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (u2 * u3))
    (ex27 : x27 = (u1 * u4))
    (ex28 : x28 = (x26 - x27))
    (ex29 : x29 = (x25 * x28))
    (ex30 : x30 = (u0 * u4))
    (ex31 : x31 = (u1 * u3))
    (ex32 : x32 = (x30 - x31))
    (ex33 : x33 = (x25 * x32))
    (ex47 : x47 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x16 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x47 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (g4 : x16 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x29 * u1))
    (ey1 : y1 = (x33 * u2))
    (ey2 : y2 = (y0 + y1))
    : y2 = u4 := by
  have h0 : (0:ℝ) ≤ -3 + u0 := by linear_combination g0 - ex16
  have h2 : (0:ℝ) ≤ 1 + u1 := by linear_combination g2 - ex47
  have h3 : (0:ℝ) ≤ 1 - u1 := by linear_combination g3 + ex12
  have h4 : (0:ℝ) ≤ -3 + u2 := by linear_combination g4 - ex16
  have h10 : x13 = 1 - u1 := by linear_combination ex13 + ex12
  have h11 : x14 = 1 + u1 := by linear_combination ex14 + ex12
  have h12 : x15 = 1 - u1^(2:ℕ) := by linear_combination ex15 + (x14)*h10 + (1 - u1)*h11
  have h13 : x17 = -3 + u0 := by linear_combination ex17 - ex16
  have h14 : x18 = u0*u2 - 3*u2 := by linear_combination ex18 + (u2)*h13
  have h15 : x20 = 8 + u0*u2 - 3*u2 := by linear_combination ex20 + h14 + ex19
  have h16 : x21 = -3 + u2 := by linear_combination ex21 - ex16
  have h17 : x22 = -9 + 3*u2 := by linear_combination ex22 + (x21)*ex16 + (3)*h16
  have h18 : x23 = -1 + u0*u2 := by linear_combination ex23 + h15 + h17
  have h19 : x24 = u0*u2 - u1^(2:ℕ) := by linear_combination ex24 + h12 + h18
  have h20 : x28 = -u1*u4 + u2*u3 := by linear_combination ex28 + ex26 - ex27
  have h21 : x29 = -u1*u4*x25 + u2*u3*x25 := by linear_combination ex29 + (x25)*h20
  have h22 : x32 = u0*u4 - u1*u3 := by linear_combination ex32 + ex30 - ex31
  have h23 : x33 = u0*u4*x25 - u1*u3*x25 := by linear_combination ex33 + (x25)*h22
  have h24 : y0 = u1*u2*u3*x25 - u1^(2:ℕ)*u4*x25 := by linear_combination ey0 + (u1)*h21
  have h25 : y1 = u0*u2*u4*x25 - u1*u2*u3*x25 := by linear_combination ey1 + (u2)*h23
  have h26 : y2 = u0*u2*u4*x25 - u1^(2:ℕ)*u4*x25 := by linear_combination ey2 + h24 + h25
  have h28 : (0:ℝ) ≤ x13 := by linear_combination h3 - h10
  have h29 : (0:ℝ) ≤ x14 := by linear_combination h2 - h11
  have h30 : (0:ℝ) ≤ x15 := by linear_combination (mul_nonneg h28 h29) - ex15
  have h32 : (0:ℝ) < u2 := by linear_combination h4
  have h34 : (0:ℝ) ≤ x17 := by linear_combination h0 - h13
  have h35 : (0:ℝ) ≤ x18 := by linear_combination (mul_nonneg h32.le h34) - ex18
  have h37 : (0:ℝ) < x19 := by linear_combination -ex19
  have h38 : (0:ℝ) < x20 := by linear_combination h35 + h37 - ex20
  have h39 : (0:ℝ) < x16 := by linear_combination -ex16
  have h40 : (0:ℝ) ≤ x21 := by linear_combination h4 - h16
  have h41 : (0:ℝ) ≤ x22 := by linear_combination (mul_nonneg h39.le h40) - ex22
  have h43 : (0:ℝ) < x23 := by linear_combination h38 + h41 - ex23
  have h44 : (0:ℝ) < x24 := by linear_combination h30 + h43 - ex24
  have h45 : (0:ℝ) < u0*u2 - u1^(2:ℕ) := by linear_combination h44 + h19
  have h46 : (u0*u2 - u1^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h44.ne') + (-x25)*h19
  have h47 : 1 - u0*u2*x25 + u1^(2:ℕ)*x25 = 0 := zero_of_mul (pow_pos h45 1).ne' (by linear_combination ((-u0*u2 + u1^(2:ℕ))*(u0*u2 - u1^(2:ℕ))^(0:ℕ)*(((u0*u2 - u1^(2:ℕ))*x25)^(0:ℕ)))*h46)
  have h48 : u0*u2*u4*x25 - u1^(2:ℕ)*u4*x25 - u4 = 0 := by linear_combination (-u4)*h47
  have h49 : y2 = u4 := by linear_combination h26 + h48
  exact h49

/-- second equation -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 0) * (u 1)) + ((n 1) * (u 2))) = (u 4)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 1 6 rfl rfl), ← (Graph.input wf s u 2 7 rfl rfl), ← (Graph.input wf s u 4 9 rfl rfl)]
  exact core3 (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 47) _ _ _ (Graph.row wf s u 0 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 13 (.bin .sub 12 6) rfl rfl) (Graph.row wf s u 2 14 (.bin .add 6 12) rfl rfl) (Graph.row wf s u 3 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 4 16 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 5 17 (.bin .sub 5 16) rfl rfl) (Graph.row wf s u 6 18 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 7 19 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 8 20 (.bin .add 18 19) rfl rfl) (Graph.row wf s u 9 21 (.bin .sub 7 16) rfl rfl) (Graph.row wf s u 10 22 (.bin .mul 16 21) rfl rfl) (Graph.row wf s u 11 23 (.bin .add 20 22) rfl rfl) (Graph.row wf s u 12 24 (.bin .add 15 23) rfl rfl) (Graph.row wf s u 13 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 14 26 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 15 27 (.bin .mul 6 9) rfl rfl) (Graph.row wf s u 16 28 (.bin .sub 26 27) rfl rfl) (Graph.row wf s u 17 29 (.bin .mul 25 28) rfl rfl) (Graph.row wf s u 18 30 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 19 31 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 20 32 (.bin .sub 30 31) rfl rfl) (Graph.row wf s u 21 33 (.bin .mul 25 32) rfl rfl) (Graph.row wf s u 35 47 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 0 ⟨.ge, 5, 16⟩ rfl) (h.get 2 ⟨.ge, 6, 47⟩ rfl) (h.get 3 ⟨.le, 6, 12⟩ rfl) (h.get 4 ⟨.ge, 7, 16⟩ rfl) rfl rfl rfl

theorem core4 (u0 u1 u3 u5 u6 x34 x35 x36 x37 y0 y1 y2 y3 : ℝ)
    (ex34 : x34 = (u0 * u5))
    (ex35 : x35 = (u1 * u6))
    (ex36 : x36 = (x34 + x35))
    (ex37 : x37 = (x36 - u3))
    (ey0 : y0 = (u0 * u5))
    (ey1 : y1 = (u1 * u6))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (y2 - u3))
    : x37 = y3 := by
  have h10 : x36 = u0*u5 + u1*u6 := by linear_combination ex36 + ex34 + ex35
  have h11 : x37 = u0*u5 + u1*u6 - u3 := by linear_combination ex37 + h10
  have h12 : y2 = u0*u5 + u1*u6 := by linear_combination ey2 + ey0 + ey1
  have h13 : y3 = u0*u5 + u1*u6 - u3 := by linear_combination ey3 + h12
  have h14 : x37 = y3 := by linear_combination h11 - h13
  exact h14

/-- first trial residual -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 2) = ((((u 0) * (u 5)) + ((u 1) * (u 6))) - (u 3))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 0 5 rfl rfl), ← (Graph.input wf s u 5 10 rfl rfl), ← (Graph.input wf s u 1 6 rfl rfl), ← (Graph.input wf s u 6 11 rfl rfl), ← (Graph.input wf s u 3 8 rfl rfl)]
  exact core4 (g.valR s u 5) (g.valR s u 6) (g.valR s u 8) (g.valR s u 10) (g.valR s u 11) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) _ _ _ _ (Graph.row wf s u 22 34 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 23 35 (.bin .mul 6 11) rfl rfl) (Graph.row wf s u 24 36 (.bin .add 34 35) rfl rfl) (Graph.row wf s u 25 37 (.bin .sub 36 8) rfl rfl) rfl rfl rfl rfl

theorem core5 (u1 u2 u4 u5 u6 x38 x39 x40 x41 y0 y1 y2 y3 : ℝ)
    (ex38 : x38 = (u1 * u5))
    (ex39 : x39 = (u2 * u6))
    (ex40 : x40 = (x38 + x39))
    (ex41 : x41 = (x40 - u4))
    (ey0 : y0 = (u1 * u5))
    (ey1 : y1 = (u2 * u6))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (y2 - u4))
    : x41 = y3 := by
  have h10 : x40 = u1*u5 + u2*u6 := by linear_combination ex40 + ex38 + ex39
  have h11 : x41 = u1*u5 + u2*u6 - u4 := by linear_combination ex41 + h10
  have h12 : y2 = u1*u5 + u2*u6 := by linear_combination ey2 + ey0 + ey1
  have h13 : y3 = u1*u5 + u2*u6 - u4 := by linear_combination ey3 + h12
  have h14 : x41 = y3 := by linear_combination h11 - h13
  exact h14

/-- second trial residual -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 3) = ((((u 1) * (u 5)) + ((u 2) * (u 6))) - (u 4))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 1 6 rfl rfl), ← (Graph.input wf s u 5 10 rfl rfl), ← (Graph.input wf s u 2 7 rfl rfl), ← (Graph.input wf s u 6 11 rfl rfl), ← (Graph.input wf s u 4 9 rfl rfl)]
  exact core5 (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) _ _ _ _ (Graph.row wf s u 26 38 (.bin .mul 6 10) rfl rfl) (Graph.row wf s u 27 39 (.bin .mul 7 11) rfl rfl) (Graph.row wf s u 28 40 (.bin .add 38 39) rfl rfl) (Graph.row wf s u 29 41 (.bin .sub 40 9) rfl rfl) rfl rfl rfl rfl

theorem core6 (u0 u1 u2 u3 u4 u5 u6 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 y0 y1 y2 y3 y4 : ℝ)
    (ex34 : x34 = (u0 * u5))
    (ex35 : x35 = (u1 * u6))
    (ex36 : x36 = (x34 + x35))
    (ex37 : x37 = (x36 - u3))
    (ex38 : x38 = (u1 * u5))
    (ex39 : x39 = (u2 * u6))
    (ex40 : x40 = (x38 + x39))
    (ex41 : x41 = (x40 - u4))
    (ex42 : x42 = (x37 * x37))
    (ex43 : x43 = (x41 * x41))
    (ex44 : x44 = (x42 + x43))
    (ex45 : x45 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex46 : x46 = (x44 * x45))
    (ey0 : y0 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x46 * y0))
    (ey2 : y2 = (x37 * x37))
    (ey3 : y3 = (x41 * x41))
    (ey4 : y4 = (y2 + y3))
    : y1 = y4 := by
  have h14 : x36 = u0*u5 + u1*u6 := by linear_combination ex36 + ex34 + ex35
  have h15 : x37 = u0*u5 + u1*u6 - u3 := by linear_combination ex37 + h14
  have h16 : x42 = 2*u0*u1*u5*u6 - 2*u0*u3*u5 + u0^(2:ℕ)*u5^(2:ℕ) - 2*u1*u3*u6 + u1^(2:ℕ)*u6^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex42 + (x37)*h15 + (u0*u5 + u1*u6 - u3)*h15
  have h17 : x40 = u1*u5 + u2*u6 := by linear_combination ex40 + ex38 + ex39
  have h18 : x41 = u1*u5 + u2*u6 - u4 := by linear_combination ex41 + h17
  have h19 : x43 = 2*u1*u2*u5*u6 - 2*u1*u4*u5 + u1^(2:ℕ)*u5^(2:ℕ) - 2*u2*u4*u6 + u2^(2:ℕ)*u6^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex43 + (x41)*h18 + (u1*u5 + u2*u6 - u4)*h18
  have h20 : x44 = 2*u0*u1*u5*u6 - 2*u0*u3*u5 + u0^(2:ℕ)*u5^(2:ℕ) + 2*u1*u2*u5*u6 - 2*u1*u3*u6 - 2*u1*u4*u5 + u1^(2:ℕ)*u5^(2:ℕ) + u1^(2:ℕ)*u6^(2:ℕ) - 2*u2*u4*u6 + u2^(2:ℕ)*u6^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex44 + h16 + h19
  have h21 : x46 = 1/2*u0*u1*u5*u6 - 1/2*u0*u3*u5 + 1/4*u0^(2:ℕ)*u5^(2:ℕ) + 1/2*u1*u2*u5*u6 - 1/2*u1*u3*u6 - 1/2*u1*u4*u5 + 1/4*u1^(2:ℕ)*u5^(2:ℕ) + 1/4*u1^(2:ℕ)*u6^(2:ℕ) - 1/2*u2*u4*u6 + 1/4*u2^(2:ℕ)*u6^(2:ℕ) + 1/4*u3^(2:ℕ) + 1/4*u4^(2:ℕ) := by linear_combination ex46 + (x45)*h20 + (2*u0*u1*u5*u6 - 2*u0*u3*u5 + u0^(2:ℕ)*u5^(2:ℕ) + 2*u1*u2*u5*u6 - 2*u1*u3*u6 - 2*u1*u4*u5 + u1^(2:ℕ)*u5^(2:ℕ) + u1^(2:ℕ)*u6^(2:ℕ) - 2*u2*u4*u6 + u2^(2:ℕ)*u6^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ))*ex45
  have h22 : y1 = 2*u0*u1*u5*u6 - 2*u0*u3*u5 + u0^(2:ℕ)*u5^(2:ℕ) + 2*u1*u2*u5*u6 - 2*u1*u3*u6 - 2*u1*u4*u5 + u1^(2:ℕ)*u5^(2:ℕ) + u1^(2:ℕ)*u6^(2:ℕ) - 2*u2*u4*u6 + u2^(2:ℕ)*u6^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey1 + (y0)*h21 + (1/2*u0*u1*u5*u6 - 1/2*u0*u3*u5 + 1/4*u0^(2:ℕ)*u5^(2:ℕ) + 1/2*u1*u2*u5*u6 - 1/2*u1*u3*u6 - 1/2*u1*u4*u5 + 1/4*u1^(2:ℕ)*u5^(2:ℕ) + 1/4*u1^(2:ℕ)*u6^(2:ℕ) - 1/2*u2*u4*u6 + 1/4*u2^(2:ℕ)*u6^(2:ℕ) + 1/4*u3^(2:ℕ) + 1/4*u4^(2:ℕ))*ey0
  have h23 : y2 = 2*u0*u1*u5*u6 - 2*u0*u3*u5 + u0^(2:ℕ)*u5^(2:ℕ) - 2*u1*u3*u6 + u1^(2:ℕ)*u6^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey2 + (x37)*h15 + (u0*u5 + u1*u6 - u3)*h15
  have h24 : y3 = 2*u1*u2*u5*u6 - 2*u1*u4*u5 + u1^(2:ℕ)*u5^(2:ℕ) - 2*u2*u4*u6 + u2^(2:ℕ)*u6^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey3 + (x41)*h18 + (u1*u5 + u2*u6 - u4)*h18
  have h25 : y4 = 2*u0*u1*u5*u6 - 2*u0*u3*u5 + u0^(2:ℕ)*u5^(2:ℕ) + 2*u1*u2*u5*u6 - 2*u1*u3*u6 - 2*u1*u4*u5 + u1^(2:ℕ)*u5^(2:ℕ) + u1^(2:ℕ)*u6^(2:ℕ) - 2*u2*u4*u6 + u2^(2:ℕ)*u6^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey4 + h23 + h24
  have h26 : y1 = y4 := by linear_combination h22 - h25
  exact h26

/-- squared residual over four -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((n 4) * (4:ℝ)) = (((n 2) * (n 2)) + ((n 3) * (n 3)))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (4:ℝ) _ _ _ _ (Graph.row wf s u 22 34 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 23 35 (.bin .mul 6 11) rfl rfl) (Graph.row wf s u 24 36 (.bin .add 34 35) rfl rfl) (Graph.row wf s u 25 37 (.bin .sub 36 8) rfl rfl) (Graph.row wf s u 26 38 (.bin .mul 6 10) rfl rfl) (Graph.row wf s u 27 39 (.bin .mul 7 11) rfl rfl) (Graph.row wf s u 28 40 (.bin .add 38 39) rfl rfl) (Graph.row wf s u 29 41 (.bin .sub 40 9) rfl rfl) (Graph.row wf s u 30 42 (.bin .mul 37 37) rfl rfl) (Graph.row wf s u 31 43 (.bin .mul 41 41) rfl rfl) (Graph.row wf s u 32 44 (.bin .add 42 43) rfl rfl) (Graph.row wf s u 33 45 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 34 46 (.bin .mul 44 45) rfl rfl) (by norm_num) rfl rfl rfl rfl

theorem core7 (u0 u1 u2 u3 u4 u5 u6 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 : ℝ)
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x12 - u1))
    (ex14 : x14 = (u1 + x12))
    (ex15 : x15 = (x13 * x14))
    (ex16 : x16 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (u0 - x16))
    (ex18 : x18 = (u2 * x17))
    (ex19 : x19 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = (x18 + x19))
    (ex21 : x21 = (u2 - x16))
    (ex22 : x22 = (x16 * x21))
    (ex23 : x23 = (x20 + x22))
    (ex24 : x24 = (x15 + x23))
    (ex25 : x25 = x24⁻¹)
    (ex26 : x26 = (u2 * u3))
    (ex27 : x27 = (u1 * u4))
    (ex28 : x28 = (x26 - x27))
    (ex29 : x29 = (x25 * x28))
    (ex30 : x30 = (u0 * u4))
    (ex31 : x31 = (u1 * u3))
    (ex32 : x32 = (x30 - x31))
    (ex33 : x33 = (x25 * x32))
    (ex34 : x34 = (u0 * u5))
    (ex35 : x35 = (u1 * u6))
    (ex36 : x36 = (x34 + x35))
    (ex37 : x37 = (x36 - u3))
    (ex38 : x38 = (u1 * u5))
    (ex39 : x39 = (u2 * u6))
    (ex40 : x40 = (x38 + x39))
    (ex41 : x41 = (x40 - u4))
    (ex42 : x42 = (x37 * x37))
    (ex43 : x43 = (x41 * x41))
    (ex44 : x44 = (x42 + x43))
    (ex45 : x45 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex46 : x46 = (x44 * x45))
    (ex47 : x47 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x16 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x47 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (g4 : x16 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u1))
    (ey2 : y2 = (u1 + y0))
    (ey3 : y3 = (y1 * y2))
    (ey4 : y4 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (u0 - y4))
    (ey6 : y6 = (u2 - y4))
    (ey7 : y7 = (u5 - x29))
    (ey8 : y8 = (u6 - x33))
    (ey9 : y9 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey10 : y10 = (x37 * y9))
    (ey11 : y11 = (y10 - y7))
    (ey12 : y12 = (y11 * y11))
    (ey13 : y13 = (x41 * y9))
    (ey14 : y14 = (y13 - y8))
    (ey15 : y15 = (y14 * y14))
    (ey16 : y16 = (y12 + y15))
    (ey17 : y17 = (y7 * y7))
    (ey18 : y18 = (y5 * y17))
    (ey19 : y19 = (y16 + y18))
    (ey20 : y20 = (y8 * y8))
    (ey21 : y21 = (y6 * y20))
    (ey22 : y22 = (y19 + y21))
    (ey23 : y23 = (u1 * y8))
    (ey24 : y24 = (y7 + y23))
    (ey25 : y25 = (y24 * y24))
    (ey26 : y26 = (y22 + y25))
    (ey27 : y27 = (y3 * y20))
    (ey28 : y28 = (y26 + y27))
    (ey29 : y29 = (y17 + y20))
    (ey30 : y30 = (y28 + y29))
    : x46 = y30 := by
  have h0 : (0:ℝ) ≤ -3 + u0 := by linear_combination g0 - ex16
  have h2 : (0:ℝ) ≤ 1 + u1 := by linear_combination g2 - ex47
  have h3 : (0:ℝ) ≤ 1 - u1 := by linear_combination g3 + ex12
  have h4 : (0:ℝ) ≤ -3 + u2 := by linear_combination g4 - ex16
  have h14 : x13 = 1 - u1 := by linear_combination ex13 + ex12
  have h15 : x14 = 1 + u1 := by linear_combination ex14 + ex12
  have h16 : x15 = 1 - u1^(2:ℕ) := by linear_combination ex15 + (x14)*h14 + (1 - u1)*h15
  have h17 : x17 = -3 + u0 := by linear_combination ex17 - ex16
  have h18 : x18 = u0*u2 - 3*u2 := by linear_combination ex18 + (u2)*h17
  have h19 : x20 = 8 + u0*u2 - 3*u2 := by linear_combination ex20 + h18 + ex19
  have h20 : x21 = -3 + u2 := by linear_combination ex21 - ex16
  have h21 : x22 = -9 + 3*u2 := by linear_combination ex22 + (x21)*ex16 + (3)*h20
  have h22 : x23 = -1 + u0*u2 := by linear_combination ex23 + h19 + h21
  have h23 : x24 = u0*u2 - u1^(2:ℕ) := by linear_combination ex24 + h16 + h22
  have h24 : x28 = -u1*u4 + u2*u3 := by linear_combination ex28 + ex26 - ex27
  have h25 : x29 = -u1*u4*x25 + u2*u3*x25 := by linear_combination ex29 + (x25)*h24
  have h26 : x32 = u0*u4 - u1*u3 := by linear_combination ex32 + ex30 - ex31
  have h27 : x33 = u0*u4*x25 - u1*u3*x25 := by linear_combination ex33 + (x25)*h26
  have h28 : x36 = u0*u5 + u1*u6 := by linear_combination ex36 + ex34 + ex35
  have h29 : x37 = u0*u5 + u1*u6 - u3 := by linear_combination ex37 + h28
  have h30 : x40 = u1*u5 + u2*u6 := by linear_combination ex40 + ex38 + ex39
  have h31 : x41 = u1*u5 + u2*u6 - u4 := by linear_combination ex41 + h30
  have h32 : x42 = 2*u0*u1*u5*u6 - 2*u0*u3*u5 + u0^(2:ℕ)*u5^(2:ℕ) - 2*u1*u3*u6 + u1^(2:ℕ)*u6^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex42 + (x37)*h29 + (u0*u5 + u1*u6 - u3)*h29
  have h33 : x43 = 2*u1*u2*u5*u6 - 2*u1*u4*u5 + u1^(2:ℕ)*u5^(2:ℕ) - 2*u2*u4*u6 + u2^(2:ℕ)*u6^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex43 + (x41)*h31 + (u1*u5 + u2*u6 - u4)*h31
  have h34 : x44 = 2*u0*u1*u5*u6 - 2*u0*u3*u5 + u0^(2:ℕ)*u5^(2:ℕ) + 2*u1*u2*u5*u6 - 2*u1*u3*u6 - 2*u1*u4*u5 + u1^(2:ℕ)*u5^(2:ℕ) + u1^(2:ℕ)*u6^(2:ℕ) - 2*u2*u4*u6 + u2^(2:ℕ)*u6^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex44 + h32 + h33
  have h35 : y7 = u1*u4*x25 - u2*u3*x25 + u5 := by linear_combination ey7 - h25
  have h36 : y8 = -u0*u4*x25 + u1*u3*x25 + u6 := by linear_combination ey8 - h27
  have h37 : y10 = 1/2*u0*u5 + 1/2*u1*u6 - 1/2*u3 := by linear_combination ey10 + (y9)*h29 + (u0*u5 + u1*u6 - u3)*ey9
  have h38 : y11 = 1/2*u0*u5 - u1*u4*x25 + 1/2*u1*u6 + u2*u3*x25 - 1/2*u3 - u5 := by linear_combination ey11 + h37 - h35
  have h39 : y12 = -u0*u1*u4*u5*x25 + 1/2*u0*u1*u5*u6 + u0*u2*u3*u5*x25 - 1/2*u0*u3*u5 - u0*u5^(2:ℕ) + 1/4*u0^(2:ℕ)*u5^(2:ℕ) - 2*u1*u2*u3*u4*x25^(2:ℕ) + u1*u2*u3*u6*x25 + u1*u3*u4*x25 - 1/2*u1*u3*u6 + 2*u1*u4*u5*x25 - u1*u5*u6 - u1^(2:ℕ)*u4*u6*x25 + u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u1^(2:ℕ)*u6^(2:ℕ) - 2*u2*u3*u5*x25 - u2*u3^(2:ℕ)*x25 + u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u3*u5 + 1/4*u3^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey12 + (y11)*h38 + (1/2*u0*u5 - u1*u4*x25 + 1/2*u1*u6 + u2*u3*x25 - 1/2*u3 - u5)*h38
  have h40 : y13 = 1/2*u1*u5 + 1/2*u2*u6 - 1/2*u4 := by linear_combination ey13 + (y9)*h31 + (u1*u5 + u2*u6 - u4)*ey9
  have h41 : y14 = u0*u4*x25 - u1*u3*x25 + 1/2*u1*u5 + 1/2*u2*u6 - 1/2*u4 - u6 := by linear_combination ey14 + h40 - h36
  have h42 : y15 = -2*u0*u1*u3*u4*x25^(2:ℕ) + u0*u1*u4*u5*x25 + u0*u2*u4*u6*x25 - 2*u0*u4*u6*x25 - u0*u4^(2:ℕ)*x25 + u0^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - u1*u2*u3*u6*x25 + 1/2*u1*u2*u5*u6 + u1*u3*u4*x25 + 2*u1*u3*u6*x25 - 1/2*u1*u4*u5 - u1*u5*u6 - u1^(2:ℕ)*u3*u5*x25 + u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + 1/4*u1^(2:ℕ)*u5^(2:ℕ) - 1/2*u2*u4*u6 - u2*u6^(2:ℕ) + 1/4*u2^(2:ℕ)*u6^(2:ℕ) + u4*u6 + 1/4*u4^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey15 + (y14)*h41 + (u0*u4*x25 - u1*u3*x25 + 1/2*u1*u5 + 1/2*u2*u6 - 1/2*u4 - u6)*h41
  have h43 : y16 = -2*u0*u1*u3*u4*x25^(2:ℕ) + 1/2*u0*u1*u5*u6 + u0*u2*u3*u5*x25 + u0*u2*u4*u6*x25 - 1/2*u0*u3*u5 - 2*u0*u4*u6*x25 - u0*u4^(2:ℕ)*x25 - u0*u5^(2:ℕ) + u0^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u0^(2:ℕ)*u5^(2:ℕ) - 2*u1*u2*u3*u4*x25^(2:ℕ) + 1/2*u1*u2*u5*u6 + 2*u1*u3*u4*x25 - 1/2*u1*u3*u6 + 2*u1*u3*u6*x25 - 1/2*u1*u4*u5 + 2*u1*u4*u5*x25 - 2*u1*u5*u6 - u1^(2:ℕ)*u3*u5*x25 + u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - u1^(2:ℕ)*u4*u6*x25 + u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u1^(2:ℕ)*u5^(2:ℕ) + 1/4*u1^(2:ℕ)*u6^(2:ℕ) - 2*u2*u3*u5*x25 - u2*u3^(2:ℕ)*x25 - 1/2*u2*u4*u6 - u2*u6^(2:ℕ) + u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + 1/4*u2^(2:ℕ)*u6^(2:ℕ) + u3*u5 + 1/4*u3^(2:ℕ) + u4*u6 + 1/4*u4^(2:ℕ) + u5^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey16 + h39 + h42
  have h44 : y17 = -2*u1*u2*u3*u4*x25^(2:ℕ) + 2*u1*u4*u5*x25 + u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - 2*u2*u3*u5*x25 + u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey17 + (y7)*h35 + (u1*u4*x25 - u2*u3*x25 + u5)*h35
  have h45 : y5 = -3 + u0 := by linear_combination ey5 - ey4
  have h46 : y18 = -2*u0*u1*u2*u3*u4*x25^(2:ℕ) + 2*u0*u1*u4*u5*x25 + u0*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - 2*u0*u2*u3*u5*x25 + u0*u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u0*u5^(2:ℕ) + 6*u1*u2*u3*u4*x25^(2:ℕ) - 6*u1*u4*u5*x25 - 3*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 6*u2*u3*u5*x25 - 3*u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - 3*u5^(2:ℕ) := by linear_combination ey18 + (y17)*h45 + (-3 + u0)*h44
  have h47 : y19 = -2*u0*u1*u2*u3*u4*x25^(2:ℕ) - 2*u0*u1*u3*u4*x25^(2:ℕ) + 2*u0*u1*u4*u5*x25 + 1/2*u0*u1*u5*u6 + u0*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - u0*u2*u3*u5*x25 + u0*u2*u4*u6*x25 + u0*u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - 1/2*u0*u3*u5 - 2*u0*u4*u6*x25 - u0*u4^(2:ℕ)*x25 + u0^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u0^(2:ℕ)*u5^(2:ℕ) + 4*u1*u2*u3*u4*x25^(2:ℕ) + 1/2*u1*u2*u5*u6 + 2*u1*u3*u4*x25 - 1/2*u1*u3*u6 + 2*u1*u3*u6*x25 - 1/2*u1*u4*u5 - 4*u1*u4*u5*x25 - 2*u1*u5*u6 - u1^(2:ℕ)*u3*u5*x25 + u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - u1^(2:ℕ)*u4*u6*x25 - 2*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u1^(2:ℕ)*u5^(2:ℕ) + 1/4*u1^(2:ℕ)*u6^(2:ℕ) + 4*u2*u3*u5*x25 - u2*u3^(2:ℕ)*x25 - 1/2*u2*u4*u6 - u2*u6^(2:ℕ) - 2*u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + 1/4*u2^(2:ℕ)*u6^(2:ℕ) + u3*u5 + 1/4*u3^(2:ℕ) + u4*u6 + 1/4*u4^(2:ℕ) - 2*u5^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey19 + h43 + h46
  have h48 : y20 = -2*u0*u1*u3*u4*x25^(2:ℕ) - 2*u0*u4*u6*x25 + u0^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 2*u1*u3*u6*x25 + u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey20 + (y8)*h36 + (-u0*u4*x25 + u1*u3*x25 + u6)*h36
  have h49 : y6 = -3 + u2 := by linear_combination ey6 - ey4
  have h50 : y21 = -2*u0*u1*u2*u3*u4*x25^(2:ℕ) + 6*u0*u1*u3*u4*x25^(2:ℕ) - 2*u0*u2*u4*u6*x25 + 6*u0*u4*u6*x25 + u0^(2:ℕ)*u2*u4^(2:ℕ)*x25^(2:ℕ) - 3*u0^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 2*u1*u2*u3*u6*x25 - 6*u1*u3*u6*x25 + u1^(2:ℕ)*u2*u3^(2:ℕ)*x25^(2:ℕ) - 3*u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u2*u6^(2:ℕ) - 3*u6^(2:ℕ) := by linear_combination ey21 + (y20)*h49 + (-3 + u2)*h48
  have h51 : y22 = -4*u0*u1*u2*u3*u4*x25^(2:ℕ) + 4*u0*u1*u3*u4*x25^(2:ℕ) + 2*u0*u1*u4*u5*x25 + 1/2*u0*u1*u5*u6 + u0*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - u0*u2*u3*u5*x25 - u0*u2*u4*u6*x25 + u0*u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - 1/2*u0*u3*u5 + 4*u0*u4*u6*x25 - u0*u4^(2:ℕ)*x25 + u0^(2:ℕ)*u2*u4^(2:ℕ)*x25^(2:ℕ) - 2*u0^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u0^(2:ℕ)*u5^(2:ℕ) + 4*u1*u2*u3*u4*x25^(2:ℕ) + 2*u1*u2*u3*u6*x25 + 1/2*u1*u2*u5*u6 + 2*u1*u3*u4*x25 - 1/2*u1*u3*u6 - 4*u1*u3*u6*x25 - 1/2*u1*u4*u5 - 4*u1*u4*u5*x25 - 2*u1*u5*u6 + u1^(2:ℕ)*u2*u3^(2:ℕ)*x25^(2:ℕ) - u1^(2:ℕ)*u3*u5*x25 - 2*u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - u1^(2:ℕ)*u4*u6*x25 - 2*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u1^(2:ℕ)*u5^(2:ℕ) + 1/4*u1^(2:ℕ)*u6^(2:ℕ) + 4*u2*u3*u5*x25 - u2*u3^(2:ℕ)*x25 - 1/2*u2*u4*u6 - 2*u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + 1/4*u2^(2:ℕ)*u6^(2:ℕ) + u3*u5 + 1/4*u3^(2:ℕ) + u4*u6 + 1/4*u4^(2:ℕ) - 2*u5^(2:ℕ) - 2*u6^(2:ℕ) := by linear_combination ey22 + h47 + h50
  have h52 : y23 = -u0*u1*u4*x25 + u1*u6 + u1^(2:ℕ)*u3*x25 := by linear_combination ey23 + (u1)*h36
  have h53 : y24 = -u0*u1*u4*x25 + u1*u4*x25 + u1*u6 + u1^(2:ℕ)*u3*x25 - u2*u3*x25 + u5 := by linear_combination ey24 + h35 + h52
  have h54 : y25 = 2*u0*u1*u2*u3*u4*x25^(2:ℕ) - 2*u0*u1*u4*u5*x25 - 2*u0*u1^(2:ℕ)*u4*u6*x25 - 2*u0*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - 2*u0*u1^(3:ℕ)*u3*u4*x25^(2:ℕ) + u0^(2:ℕ)*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - 2*u1*u2*u3*u4*x25^(2:ℕ) - 2*u1*u2*u3*u6*x25 + 2*u1*u4*u5*x25 + 2*u1*u5*u6 - 2*u1^(2:ℕ)*u2*u3^(2:ℕ)*x25^(2:ℕ) + 2*u1^(2:ℕ)*u3*u5*x25 + 2*u1^(2:ℕ)*u4*u6*x25 + u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + u1^(2:ℕ)*u6^(2:ℕ) + 2*u1^(3:ℕ)*u3*u4*x25^(2:ℕ) + 2*u1^(3:ℕ)*u3*u6*x25 + u1^(4:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - 2*u2*u3*u5*x25 + u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey25 + (y24)*h53 + (-u0*u1*u4*x25 + u1*u4*x25 + u1*u6 + u1^(2:ℕ)*u3*x25 - u2*u3*x25 + u5)*h53
  have h55 : y26 = -2*u0*u1*u2*u3*u4*x25^(2:ℕ) + 4*u0*u1*u3*u4*x25^(2:ℕ) + 1/2*u0*u1*u5*u6 - 2*u0*u1^(2:ℕ)*u4*u6*x25 - u0*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - 2*u0*u1^(3:ℕ)*u3*u4*x25^(2:ℕ) - u0*u2*u3*u5*x25 - u0*u2*u4*u6*x25 + u0*u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - 1/2*u0*u3*u5 + 4*u0*u4*u6*x25 - u0*u4^(2:ℕ)*x25 + u0^(2:ℕ)*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + u0^(2:ℕ)*u2*u4^(2:ℕ)*x25^(2:ℕ) - 2*u0^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u0^(2:ℕ)*u5^(2:ℕ) + 2*u1*u2*u3*u4*x25^(2:ℕ) + 1/2*u1*u2*u5*u6 + 2*u1*u3*u4*x25 - 1/2*u1*u3*u6 - 4*u1*u3*u6*x25 - 1/2*u1*u4*u5 - 2*u1*u4*u5*x25 - u1^(2:ℕ)*u2*u3^(2:ℕ)*x25^(2:ℕ) + u1^(2:ℕ)*u3*u5*x25 - 2*u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u1^(2:ℕ)*u4*u6*x25 - u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u1^(2:ℕ)*u5^(2:ℕ) + 5/4*u1^(2:ℕ)*u6^(2:ℕ) + 2*u1^(3:ℕ)*u3*u4*x25^(2:ℕ) + 2*u1^(3:ℕ)*u3*u6*x25 + u1^(4:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + 2*u2*u3*u5*x25 - u2*u3^(2:ℕ)*x25 - 1/2*u2*u4*u6 - u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + 1/4*u2^(2:ℕ)*u6^(2:ℕ) + u3*u5 + 1/4*u3^(2:ℕ) + u4*u6 + 1/4*u4^(2:ℕ) - u5^(2:ℕ) - 2*u6^(2:ℕ) := by linear_combination ey26 + h51 + h54
  have h56 : y1 = 1 - u1 := by linear_combination ey1 + ey0
  have h57 : y2 = 1 + u1 := by linear_combination ey2 + ey0
  have h58 : y3 = 1 - u1^(2:ℕ) := by linear_combination ey3 + (y2)*h56 + (1 - u1)*h57
  have h59 : y27 = -2*u0*u1*u3*u4*x25^(2:ℕ) + 2*u0*u1^(2:ℕ)*u4*u6*x25 + 2*u0*u1^(3:ℕ)*u3*u4*x25^(2:ℕ) - 2*u0*u4*u6*x25 - u0^(2:ℕ)*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + u0^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 2*u1*u3*u6*x25 + u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - u1^(2:ℕ)*u6^(2:ℕ) - 2*u1^(3:ℕ)*u3*u6*x25 - u1^(4:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey27 + (y20)*h58 + (1 - u1^(2:ℕ))*h48
  have h60 : y28 = -2*u0*u1*u2*u3*u4*x25^(2:ℕ) + 2*u0*u1*u3*u4*x25^(2:ℕ) + 1/2*u0*u1*u5*u6 - u0*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - u0*u2*u3*u5*x25 - u0*u2*u4*u6*x25 + u0*u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - 1/2*u0*u3*u5 + 2*u0*u4*u6*x25 - u0*u4^(2:ℕ)*x25 + u0^(2:ℕ)*u2*u4^(2:ℕ)*x25^(2:ℕ) - u0^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u0^(2:ℕ)*u5^(2:ℕ) + 2*u1*u2*u3*u4*x25^(2:ℕ) + 1/2*u1*u2*u5*u6 + 2*u1*u3*u4*x25 - 1/2*u1*u3*u6 - 2*u1*u3*u6*x25 - 1/2*u1*u4*u5 - 2*u1*u4*u5*x25 - u1^(2:ℕ)*u2*u3^(2:ℕ)*x25^(2:ℕ) + u1^(2:ℕ)*u3*u5*x25 - u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u1^(2:ℕ)*u4*u6*x25 - u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u1^(2:ℕ)*u5^(2:ℕ) + 1/4*u1^(2:ℕ)*u6^(2:ℕ) + 2*u1^(3:ℕ)*u3*u4*x25^(2:ℕ) + 2*u2*u3*u5*x25 - u2*u3^(2:ℕ)*x25 - 1/2*u2*u4*u6 - u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + 1/4*u2^(2:ℕ)*u6^(2:ℕ) + u3*u5 + 1/4*u3^(2:ℕ) + u4*u6 + 1/4*u4^(2:ℕ) - u5^(2:ℕ) - u6^(2:ℕ) := by linear_combination ey28 + h55 + h59
  have h61 : y29 = -2*u0*u1*u3*u4*x25^(2:ℕ) - 2*u0*u4*u6*x25 + u0^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - 2*u1*u2*u3*u4*x25^(2:ℕ) + 2*u1*u3*u6*x25 + 2*u1*u4*u5*x25 + u1^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - 2*u2*u3*u5*x25 + u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u5^(2:ℕ) + u6^(2:ℕ) := by linear_combination ey29 + h44 + h48
  have h62 : x46 = 1/2*u0*u1*u5*u6 - 1/2*u0*u3*u5 + 1/4*u0^(2:ℕ)*u5^(2:ℕ) + 1/2*u1*u2*u5*u6 - 1/2*u1*u3*u6 - 1/2*u1*u4*u5 + 1/4*u1^(2:ℕ)*u5^(2:ℕ) + 1/4*u1^(2:ℕ)*u6^(2:ℕ) - 1/2*u2*u4*u6 + 1/4*u2^(2:ℕ)*u6^(2:ℕ) + 1/4*u3^(2:ℕ) + 1/4*u4^(2:ℕ) := by linear_combination ex46 + (x45)*h34 + (2*u0*u1*u5*u6 - 2*u0*u3*u5 + u0^(2:ℕ)*u5^(2:ℕ) + 2*u1*u2*u5*u6 - 2*u1*u3*u6 - 2*u1*u4*u5 + u1^(2:ℕ)*u5^(2:ℕ) + u1^(2:ℕ)*u6^(2:ℕ) - 2*u2*u4*u6 + u2^(2:ℕ)*u6^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ))*ex45
  have h63 : y30 = -2*u0*u1*u2*u3*u4*x25^(2:ℕ) + 1/2*u0*u1*u5*u6 - u0*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) - u0*u2*u3*u5*x25 - u0*u2*u4*u6*x25 + u0*u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) - 1/2*u0*u3*u5 - u0*u4^(2:ℕ)*x25 + u0^(2:ℕ)*u2*u4^(2:ℕ)*x25^(2:ℕ) + 1/4*u0^(2:ℕ)*u5^(2:ℕ) + 1/2*u1*u2*u5*u6 + 2*u1*u3*u4*x25 - 1/2*u1*u3*u6 - 1/2*u1*u4*u5 - u1^(2:ℕ)*u2*u3^(2:ℕ)*x25^(2:ℕ) + u1^(2:ℕ)*u3*u5*x25 + u1^(2:ℕ)*u4*u6*x25 + 1/4*u1^(2:ℕ)*u5^(2:ℕ) + 1/4*u1^(2:ℕ)*u6^(2:ℕ) + 2*u1^(3:ℕ)*u3*u4*x25^(2:ℕ) - u2*u3^(2:ℕ)*x25 - 1/2*u2*u4*u6 + 1/4*u2^(2:ℕ)*u6^(2:ℕ) + u3*u5 + 1/4*u3^(2:ℕ) + u4*u6 + 1/4*u4^(2:ℕ) := by linear_combination ey30 + h60 + h61
  have h65 : (0:ℝ) ≤ x13 := by linear_combination h3 - h14
  have h66 : (0:ℝ) ≤ x14 := by linear_combination h2 - h15
  have h67 : (0:ℝ) ≤ x15 := by linear_combination (mul_nonneg h65 h66) - ex15
  have h69 : (0:ℝ) < u2 := by linear_combination h4
  have h71 : (0:ℝ) ≤ x17 := by linear_combination h0 - h17
  have h72 : (0:ℝ) ≤ x18 := by linear_combination (mul_nonneg h69.le h71) - ex18
  have h74 : (0:ℝ) < x19 := by linear_combination -ex19
  have h75 : (0:ℝ) < x20 := by linear_combination h72 + h74 - ex20
  have h76 : (0:ℝ) < x16 := by linear_combination -ex16
  have h77 : (0:ℝ) ≤ x21 := by linear_combination h4 - h20
  have h78 : (0:ℝ) ≤ x22 := by linear_combination (mul_nonneg h76.le h77) - ex22
  have h80 : (0:ℝ) < x23 := by linear_combination h75 + h78 - ex23
  have h81 : (0:ℝ) < x24 := by linear_combination h67 + h80 - ex24
  have h82 : (0:ℝ) < u0*u2 - u1^(2:ℕ) := by linear_combination h81 + h23
  have h83 : (u0*u2 - u1^(2:ℕ))*x25 = 1 := by linear_combination (rcp_rel ex25 h81.ne') + (-x25)*h23
  have h84 : 1 - u0*u2*x25 + u1^(2:ℕ)*x25 = 0 := zero_of_mul (pow_pos h82 1).ne' (by linear_combination ((-u0*u2 + u1^(2:ℕ))*(u0*u2 - u1^(2:ℕ))^(0:ℕ)*(((u0*u2 - u1^(2:ℕ))*x25)^(0:ℕ)))*h83)
  have h85 : u0*u2^(2:ℕ)*x25^(2:ℕ) - u1^(2:ℕ)*u2*x25^(2:ℕ) - u2*x25 = 0 := zero_of_mul (pow_pos h82 2).ne' (by linear_combination ((-u2)*(u0*u2 - u1^(2:ℕ))^(1:ℕ)*(((u0*u2 - u1^(2:ℕ))*x25)^(0:ℕ)) + (u0*u2^(2:ℕ) - u1^(2:ℕ)*u2)*(u0*u2 - u1^(2:ℕ))^(0:ℕ)*(((u0*u2 - u1^(2:ℕ))*x25)^(0:ℕ) + ((u0*u2 - u1^(2:ℕ))*x25)^(1:ℕ)))*h83)
  have h86 : u0*u1*u2*x25^(2:ℕ) - u1*x25 - u1^(3:ℕ)*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h82 2).ne' (by linear_combination ((-u1)*(u0*u2 - u1^(2:ℕ))^(1:ℕ)*(((u0*u2 - u1^(2:ℕ))*x25)^(0:ℕ)) + (u0*u1*u2 - u1^(3:ℕ))*(u0*u2 - u1^(2:ℕ))^(0:ℕ)*(((u0*u2 - u1^(2:ℕ))*x25)^(0:ℕ) + ((u0*u2 - u1^(2:ℕ))*x25)^(1:ℕ)))*h83)
  have h87 : u0*u1^(2:ℕ)*x25^(2:ℕ) + u0*x25 - u0^(2:ℕ)*u2*x25^(2:ℕ) = 0 := zero_of_mul (pow_pos h82 2).ne' (by linear_combination ((u0)*(u0*u2 - u1^(2:ℕ))^(1:ℕ)*(((u0*u2 - u1^(2:ℕ))*x25)^(0:ℕ)) + (u0*u1^(2:ℕ) - u0^(2:ℕ)*u2)*(u0*u2 - u1^(2:ℕ))^(0:ℕ)*(((u0*u2 - u1^(2:ℕ))*x25)^(0:ℕ) + ((u0*u2 - u1^(2:ℕ))*x25)^(1:ℕ)))*h83)
  have h88 : 2*u0*u1*u2*u3*u4*x25^(2:ℕ) + u0*u1^(2:ℕ)*u4^(2:ℕ)*x25^(2:ℕ) + u0*u2*u3*u5*x25 + u0*u2*u4*u6*x25 - u0*u2^(2:ℕ)*u3^(2:ℕ)*x25^(2:ℕ) + u0*u4^(2:ℕ)*x25 - u0^(2:ℕ)*u2*u4^(2:ℕ)*x25^(2:ℕ) - 2*u1*u3*u4*x25 + u1^(2:ℕ)*u2*u3^(2:ℕ)*x25^(2:ℕ) - u1^(2:ℕ)*u3*u5*x25 - u1^(2:ℕ)*u4*u6*x25 - 2*u1^(3:ℕ)*u3*u4*x25^(2:ℕ) + u2*u3^(2:ℕ)*x25 - u3*u5 - u4*u6 = 0 := by linear_combination (-u3*u5 - u4*u6)*h84 + (-u3^(2:ℕ))*h85 + (2*u3*u4)*h86 + (u4^(2:ℕ))*h87
  have h89 : x46 = y30 := by linear_combination h62 - h63 + h88
  exact h89

/-- squared error plus nonnegative remainder -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 4) = ((((((((((n 2) * (1/2:ℝ)) - ((u 5) - (n 0))) * (((n 2) * (1/2:ℝ)) - ((u 5) - (n 0)))) + ((((n 3) * (1/2:ℝ)) - ((u 6) - (n 1))) * (((n 3) * (1/2:ℝ)) - ((u 6) - (n 1))))) + (((u 0) - (3:ℝ)) * (((u 5) - (n 0)) * ((u 5) - (n 0))))) + (((u 2) - (3:ℝ)) * (((u 6) - (n 1)) * ((u 6) - (n 1))))) + ((((u 5) - (n 0)) + ((u 1) * ((u 6) - (n 1)))) * (((u 5) - (n 0)) + ((u 1) * ((u 6) - (n 1)))))) + ((((1:ℝ) - (u 1)) * ((u 1) + (1:ℝ))) * (((u 6) - (n 1)) * ((u 6) - (n 1))))) + ((((u 5) - (n 0)) * ((u 5) - (n 0))) + (((u 6) - (n 1)) * ((u 6) - (n 1)))))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 5 10 rfl rfl), ← (Graph.input wf s u 6 11 rfl rfl), ← (Graph.input wf s u 0 5 rfl rfl), ← (Graph.input wf s u 2 7 rfl rfl), ← (Graph.input wf s u 1 6 rfl rfl)]
  exact core7 (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (1:ℝ) _ _ _ (3:ℝ) _ _ _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 13 (.bin .sub 12 6) rfl rfl) (Graph.row wf s u 2 14 (.bin .add 6 12) rfl rfl) (Graph.row wf s u 3 15 (.bin .mul 13 14) rfl rfl) (Graph.row wf s u 4 16 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 5 17 (.bin .sub 5 16) rfl rfl) (Graph.row wf s u 6 18 (.bin .mul 7 17) rfl rfl) (Graph.row wf s u 7 19 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 8 20 (.bin .add 18 19) rfl rfl) (Graph.row wf s u 9 21 (.bin .sub 7 16) rfl rfl) (Graph.row wf s u 10 22 (.bin .mul 16 21) rfl rfl) (Graph.row wf s u 11 23 (.bin .add 20 22) rfl rfl) (Graph.row wf s u 12 24 (.bin .add 15 23) rfl rfl) (Graph.row wf s u 13 25 (.una .rcp 24) rfl rfl) (Graph.row wf s u 14 26 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 15 27 (.bin .mul 6 9) rfl rfl) (Graph.row wf s u 16 28 (.bin .sub 26 27) rfl rfl) (Graph.row wf s u 17 29 (.bin .mul 25 28) rfl rfl) (Graph.row wf s u 18 30 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 19 31 (.bin .mul 6 8) rfl rfl) (Graph.row wf s u 20 32 (.bin .sub 30 31) rfl rfl) (Graph.row wf s u 21 33 (.bin .mul 25 32) rfl rfl) (Graph.row wf s u 22 34 (.bin .mul 5 10) rfl rfl) (Graph.row wf s u 23 35 (.bin .mul 6 11) rfl rfl) (Graph.row wf s u 24 36 (.bin .add 34 35) rfl rfl) (Graph.row wf s u 25 37 (.bin .sub 36 8) rfl rfl) (Graph.row wf s u 26 38 (.bin .mul 6 10) rfl rfl) (Graph.row wf s u 27 39 (.bin .mul 7 11) rfl rfl) (Graph.row wf s u 28 40 (.bin .add 38 39) rfl rfl) (Graph.row wf s u 29 41 (.bin .sub 40 9) rfl rfl) (Graph.row wf s u 30 42 (.bin .mul 37 37) rfl rfl) (Graph.row wf s u 31 43 (.bin .mul 41 41) rfl rfl) (Graph.row wf s u 32 44 (.bin .add 42 43) rfl rfl) (Graph.row wf s u 33 45 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 34 46 (.bin .mul 44 45) rfl rfl) (Graph.row wf s u 35 47 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 0 ⟨.ge, 5, 16⟩ rfl) (h.get 2 ⟨.ge, 6, 47⟩ rfl) (h.get 3 ⟨.le, 6, 12⟩ rfl) (h.get 4 ⟨.ge, 7, 16⟩ rfl) (by norm_num) rfl rfl rfl (by norm_num) rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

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

def gPlan : Near.Plan := (.leaf [.fwd 12 38])
def gStep : StepCert := ⟨100, gPlan, [(0, 628993, 63), (1, 628993, 63), (2, 917505, 64), (3, 917505, 64), (4, 880641, 56)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(628993, 63), (628993, 63), (917505, 64), (917505, 64), (880641, 56)], [], 1, [(628993, 63), (628993, 63), (917505, 64), (917505, 64), (880641, 56)], []⟩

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
def stepSource : Source := ⟨5, 7, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 7 1,
    .bin .add 1 7,
    .bin .mul 8 9,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 0 11,
    .bin .mul 2 12,
    .lit 0x4020000000000000 (8) 1,
    .bin .add 13 14,
    .bin .sub 2 11,
    .bin .mul 11 16,
    .bin .add 15 17,
    .bin .add 10 18,
    .una .rcp 19,
    .bin .mul 2 3,
    .bin .mul 1 4,
    .bin .sub 21 22,
    .bin .mul 20 23,
    .bin .mul 0 4,
    .bin .mul 1 3,
    .bin .sub 25 26,
    .bin .mul 20 27,
    .bin .mul 0 5,
    .bin .mul 1 6,
    .bin .add 29 30,
    .bin .sub 31 3,
    .bin .mul 1 5,
    .bin .mul 2 6,
    .bin .add 33 34,
    .bin .sub 35 4,
    .bin .mul 32 32,
    .bin .mul 36 36,
    .bin .add 37 38,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 39 40,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1],
  [24, 28, 32, 36, 41], [⟨.ge, 0, 11⟩, ⟨.le, 0, 14⟩, ⟨.ge, 1, 42⟩, ⟨.le, 1, 7⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 43⟩, ⟨.le, 3, 44⟩, ⟨.ge, 4, 43⟩, ⟨.le, 4, 44⟩, ⟨.ge, 5, 43⟩, ⟨.le, 5, 44⟩, ⟨.ge, 6, 43⟩, ⟨.le, 6, 44⟩]⟩
def stepIds : List Nat := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
