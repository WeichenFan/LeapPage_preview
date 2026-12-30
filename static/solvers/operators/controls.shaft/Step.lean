import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 3, [
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 2 5,
    .lit 0x3f80000000000000 (1) 128,
    .bin .mul 6 7,
    .bin .sub 4 8,
    .bin .max 9 5,
    .bin .min 10 4,
    .lit 0x4030000000000000 (16) 1,
    .bin .mul 11 12,
    .bin .mul 7 13,
    .bin .add 6 14,
    .bin .mul 13 15,
    .ite .gt 16 5 4 5,
    .bin .sub 4 17,
    .bin .add 16 18,
    .bin .mul 3 13,
    .una .rcp 19,
    .bin .mul 1 21,
    .bin .max 22 5,
    .bin .min 23 4,
    .bin .mul 20 24,
    .lit 0x40b0000000000000 (4096) 1,
    .lit 0xc060000000000000 (-128) 1,
    .lit 0x405fc00000000000 (127) 1],
  [25], [⟨.ge, 1, 5⟩, ⟨.le, 1, 26⟩, ⟨.ge, 2, 27⟩, ⟨.le, 2, 28⟩, ⟨.ge, 3, 5⟩, ⟨.le, 3, 4⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 51, 77, 27, [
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
    .madw 7 1 8 5,
    .ldF 76 7 0,
    .cvta 10 2,
    .madw 12 1 24 10,
    .ldF 5 12 0,
    .ldF 6 12 8,
    .ldF 7 12 16,
    .immF 72 0,
    .bin .max 8 6 72,
    .immF 27 4575657221408423936,
    .bin .mul 11 8 27,
    .immF 74 4607182418800017408,
    .bin .sub 14 74 11,
    .bin .max 17 14 72,
    .bin .min 20 17 74,
    .immF 25 4625196817309499392,
    .bin .mul 23 20 25,
    .bin .mul 26 27 23,
    .bin .add 29 8 26,
    .bin .mul 32 23 29,
    .sel .gt 35 32 72 74 72,
    .bin .sub 40 74 35,
    .bin .add 43 32 40,
    .bin .mul 46 7 23,
    .una .rcp 49 43,
    .bin .mul 51 5 49,
    .bin .max 54 51 72,
    .bin .min 57 54 74,
    .bin .mul 60 46 57,
    .bit .ge 15 5 72,
    .imm32 50 1,
    .and32 16 50 15,
    .immF 66 4661225614328463360,
    .bit .le 19 5 66,
    .and32 20 16 19,
    .immF 68 13862079653046386688,
    .bit .ge 23 6 68,
    .and32 24 20 23,
    .immF 70 4638637247447433216,
    .bit .le 27 6 70,
    .and32 28 24 27,
    .bit .ge 31 7 72,
    .and32 32 28 31,
    .bit .le 35 7 74,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 50 1,
    .imm32 48 0], .next⟩,
  ⟨some 3, true, [
    .and32 50 50 36,
    .add32 48 48 1,
    .setpR .lt 3 48 8,
    .movF 76 60], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 17 3,
    .madw 19 1 8 17,
    .cvta 21 4,
    .madw 23 1 4 21,
    .stF 19 0 76,
    .st32 23 0 50], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 0, 6, 0, 8, 0, 9, 10, 11, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 0],
  [0, 0],
  [0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(60, (.val 25))], [(50, (.flg true 0)), (36, (.flg false 63)), (48, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(76, (.val 0))], [(1, .env), (50, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u1 x28 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex28 : x28 = ((127:ℤ):ℝ)/((1:ℕ):ℝ))
    (g3 : u1 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max u1 y1))
    (ey3 : y3 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y0 * y2))
    (ey5 : y5 = (y3 - y4))
    : y0 ≤ y5 := by
  rcases lt_or_ge u1 y1 with c0 | c0
  · have h3 : y2 = 0 := by linear_combination (max_no ey2 c0.le) + ey1
    have h4 : y4 = 0 := by linear_combination ey4 + (y2)*ey0 + (1/8)*h3
    have h5 : y5 = 16 := by linear_combination ey5 + ey3 - h4
    have h6 : (0:ℝ) ≤ 127/8 := by norm_num
    have h7 : y0 ≤ y5 := by linear_combination h6 + ey0 - h5
    exact h7
  · have h2 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
    have h3 : y4 = 1/8*u1 := by linear_combination ey4 + (y2)*ey0 + (1/8)*(max_yes ey2 c0)
    have h4 : y5 = 16 - 1/8*u1 := by linear_combination ey5 + ey3 - h3
    have h5 : (0:ℝ) ≤ 127/8 - 1/8*u1 := by linear_combination 1/8*h2
    have h6 : y0 ≤ y5 := by linear_combination h5 + ey0 - h4
    exact h6

/-- preliminary request has a positive lower bound -/
def Fact0 (s u n : Nat → ℝ) : Prop := (1/8:ℝ) ≤ ((16:ℝ) - ((1/8:ℝ) * (max (u 1) (0:ℝ))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 1 2 rfl rfl)]
  exact core0 (g.valR s u 2) (g.valR s u 28) (1/8:ℝ) (0:ℝ) _ (16:ℝ) _ _ (Graph.row wf s u 24 28 (.lit 0x405fc00000000000 (127) 1) rfl rfl) (h.get 3 ⟨.le, 2, 28⟩ rfl) (by norm_num) (by norm_num) rfl (by norm_num) rfl rfl

theorem core1 (u1 y0 y1 y2 y3 y4 y5 : ℝ)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (max u1 y0))
    (ey2 : y2 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey4 : y4 = (y1 * y3))
    (ey5 : y5 = (y2 - y4))
    : y5 ≤ y2 := by
  have h3 : (0:ℝ) ≤ y1 := by linear_combination ((le_max_right _ _).trans_eq ey1.symm) - ey0
  have h4 : y4 = 1/8*y1 := by linear_combination ey4 + (y1)*ey3
  have h5 : y5 = 16 - 1/8*y1 := by linear_combination ey5 + ey2 - h4
  have h6 : (0:ℝ) ≤ 1/8*y1 := by linear_combination 1/8*h3
  have h7 : y5 ≤ y2 := by linear_combination h6 + h5 - ey2
  exact h7

/-- preliminary request respects stall torque -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((16:ℝ) - ((max (u 1) (0:ℝ)) * (1/8:ℝ))) ≤ (16:ℝ)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 2 rfl rfl)]
  exact core1 (g.valR s u 2) (0:ℝ) _ (16:ℝ) (1/8:ℝ) _ _ (by norm_num) rfl (by norm_num) (by norm_num) rfl rfl

theorem core2 (u1 x28 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ)
    (ex28 : x28 = ((127:ℤ):ℝ)/((1:ℕ):ℝ))
    (g3 : u1 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((8192:ℕ):ℝ))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max u1 y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ey4 : y4 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey6 : y6 = (y2 * y5))
    (ey7 : y7 = (y4 - y6))
    (ey8 : y8 = (y3 * y7))
    (ey9 : y9 = (y2 + y8))
    (ey10 : y10 = (y7 * y9))
    : y0 ≤ y10 := by
  rcases lt_or_ge u1 y1 with c0 | c0
  · have h3 : y2 = 0 := by linear_combination (max_no ey2 c0.le) + ey1
    have h4 : y6 = 0 := by linear_combination ey6 + (y5)*h3 + (0)*ey5
    have h5 : y7 = 16 := by linear_combination ey7 + ey4 - h4
    have h6 : y8 = 1/8 := by linear_combination ey8 + (y7)*ey3 + (1/128)*h5
    have h7 : y9 = 1/8 := by linear_combination ey9 + h3 + h6
    have h8 : y10 = 2 := by linear_combination ey10 + (y9)*h5 + (16)*h7
    have h9 : (0:ℝ) ≤ 16383/8192 := by norm_num
    have h10 : y0 ≤ y10 := by linear_combination h9 + ey0 - h8
    exact h10
  · have h0 : (0:ℝ) ≤ u1 := by linear_combination c0 - ey1
    have h2 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
    have h3 : y6 = 1/8*u1 := by linear_combination ey6 + (y5)*(max_yes ey2 c0) + (u1)*ey5
    have h4 : y7 = 16 - 1/8*u1 := by linear_combination ey7 + ey4 - h3
    have h5 : y8 = 1/8 - 1/1024*u1 := by linear_combination ey8 + (y7)*ey3 + (1/128)*h4
    have h6 : y9 = 1/8 + 1023/1024*u1 := by linear_combination ey9 + (max_yes ey2 c0) + h5
    have h7 : y10 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ey10 + (y9)*h4 + (16 - 1/8*u1)*h6
    have h8 : (0:ℝ) ≤ 16383/8192 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination 895/8192*h0 + 1023/8192*(mul_nonneg h0 h2)
    have h9 : y0 ≤ y10 := by linear_combination h8 + ey0 - h7
    exact h9

/-- required power has a positive lower bound -/
def Fact2 (s u n : Nat → ℝ) : Prop := (1/8192:ℝ) ≤ (((16:ℝ) - ((max (u 1) (0:ℝ)) * (1/8:ℝ))) * ((max (u 1) (0:ℝ)) + ((1/128:ℝ) * ((16:ℝ) - ((max (u 1) (0:ℝ)) * (1/8:ℝ))))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 1 2 rfl rfl)]
  exact core2 (g.valR s u 2) (g.valR s u 28) (1/8192:ℝ) (0:ℝ) _ (1/128:ℝ) (16:ℝ) (1/8:ℝ) _ _ _ _ _ (Graph.row wf s u 24 28 (.lit 0x405fc00000000000 (127) 1) rfl rfl) (h.get 3 ⟨.le, 2, 28⟩ rfl) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl

theorem core3 (u2 x4 x5 x9 x10 x11 x12 x13 x20 x22 x23 x24 x25 y0 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (max x9 x5))
    (ex11 : x11 = (min x10 x4))
    (ex12 : x12 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x11 * x12))
    (ex20 : x20 = (u2 * x13))
    (ex23 : x23 = (max x22 x5))
    (ex24 : x24 = (min x23 x4))
    (ex25 : x25 = (x20 * x24))
    (g4 : x5 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x25 := by
  have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex5
  have h13 : (0:ℝ) ≤ x10 := by linear_combination ((le_max_right _ _).trans_eq ex10.symm) - ex5
  have h14 : (0:ℝ) < x4 := by linear_combination -ex4
  have h17 : x13 = 16*x11 := by linear_combination ex13 + (x11)*ex12
  have h21 : (0:ℝ) ≤ x11 := (le_min h13 h14.le).trans_eq ex11.symm
  have h34 : x20 = 16*u2*x11 := by linear_combination ex20 + (u2)*h17
  have h36 : (0:ℝ) ≤ x23 := by linear_combination ((le_max_right _ _).trans_eq ex23.symm) - ex5
  have h39 : x25 = 16*u2*x11*x24 := by linear_combination ex25 + (x24)*h34
  have h40 : (0:ℝ) ≤ x24 := (le_min h36 h14.le).trans_eq ex24.symm
  have h41 : (0:ℝ) ≤ 16*u2*x11*x24 := by linear_combination 16*(mul_nonneg (mul_nonneg h4 h21) h40)
  have h42 : y0 ≤ x25 := by linear_combination h41 + ey0 - h39
  exact h42

/-- commanded torque is nonnegative -/
def Fact3 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 20) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (0:ℝ) (Graph.row wf s u 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 5 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 9 5) rfl rfl) (Graph.row wf s u 7 11 (.bin .min 10 4) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 9 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 16 20 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 19 23 (.bin .max 22 5) rfl rfl) (Graph.row wf s u 20 24 (.bin .min 23 4) rfl rfl) (Graph.row wf s u 21 25 (.bin .mul 20 24) rfl rfl) (h.get 4 ⟨.ge, 3, 5⟩ rfl) (by norm_num)

theorem core4 (u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x20 x23 x24 x25 x28 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (max u1 x5))
    (ex7 : x7 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex8 : x8 = (x6 * x7))
    (ex9 : x9 = (x4 - x8))
    (ex10 : x10 = (max x9 x5))
    (ex11 : x11 = (min x10 x4))
    (ex12 : x12 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x11 * x12))
    (ex20 : x20 = (u2 * x13))
    (ex24 : x24 = (min x23 x4))
    (ex25 : x25 = (x20 * x24))
    (ex28 : x28 = ((127:ℤ):ℝ)/((1:ℕ):ℝ))
    (g3 : u1 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g4 : x5 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (max u1 y0))
    (ey2 : y2 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey4 : y4 = (y1 * y3))
    (ey5 : y5 = (y2 - y4))
    (ey6 : y6 = (u2 * y5))
    : x25 ≤ y6 := by
  rcases lt_or_ge u1 y0 with c0 | c0
  · have h2 : (0:ℝ) < -u1 := by linear_combination c0 + ey0
    have h5 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex5
    have h7 : u1 ≤ x5 := by linear_combination h2.le - ex5
    have h8 : x6 = 0 := by linear_combination (max_no ex6 h7) + ex5
    have h9 : x8 = 0 := by linear_combination ex8 + (x7)*h8 + (0)*ex7
    have h10 : x9 = 1 := by linear_combination ex9 + ex4 - h9
    have h11 : (0:ℝ) ≤ 1 := by norm_num
    have h12 : x5 ≤ x9 := by linear_combination h11 + ex5 - h10
    have h13 : x10 = 1 := by linear_combination (max_yes ex10 h12) + h10
    have h14 : (0:ℝ) ≤ 0 := by norm_num
    have h15 : x10 ≤ x4 := by linear_combination h14 + h13 - ex4
    have h16 : x11 = 1 := by linear_combination (min_no ex11 h15) + h13
    have h17 : x13 = 16 := by linear_combination ex13 + (x12)*h16 + (1)*ex12
    have h30 : x20 = 16*u2 := by linear_combination ex20 + (u2)*h17
    have h33 : (0:ℝ) ≤ 1 - x24 := by linear_combination (ex24.trans_le (min_le_right _ _)) + ex4
    have h34 : x25 = 16*u2*x24 := by linear_combination ex25 + (x24)*h30
    have h35 : y1 = 0 := by linear_combination (max_no ey1 c0.le) + ey0
    have h36 : y4 = 0 := by linear_combination ey4 + (y3)*h35 + (0)*ey3
    have h37 : y5 = 16 := by linear_combination ey5 + ey2 - h36
    have h38 : y6 = 16*u2 := by linear_combination ey6 + (u2)*h37
    have h60 : (0:ℝ) ≤ 16 - 16*x24 := by linear_combination 16*h33
    have h61 : (0:ℝ) ≤ 16*u2 - 16*u2*x24 := by linear_combination (mul_nonneg h5 h60)
    have h62 : x25 ≤ y6 := by linear_combination h61 + h34 - h38
    exact h62
  · have h2 : (0:ℝ) ≤ u1 := by linear_combination c0 - ey0
    have h4 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
    have h5 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex5
    have h7 : x5 ≤ u1 := by linear_combination h2 + ex5
    have h8 : x8 = 1/128*u1 := by linear_combination ex8 + (x7)*(max_yes ex6 h7) + (u1)*ex7
    have h9 : x9 = 1 - 1/128*u1 := by linear_combination ex9 + ex4 - h8
    have h10 : (0:ℝ) ≤ 1 - 1/128*u1 := by linear_combination 1/128*h4
    have h11 : x5 ≤ x9 := by linear_combination h10 + ex5 - h9
    have h12 : x10 = 1 - 1/128*u1 := by linear_combination (max_yes ex10 h11) + h9
    have h13 : (0:ℝ) ≤ 1/128*u1 := by linear_combination 1/128*h2
    have h14 : x10 ≤ x4 := by linear_combination h13 + h12 - ex4
    have h15 : x11 = 1 - 1/128*u1 := by linear_combination (min_no ex11 h14) + h12
    have h16 : x13 = 16 - 1/8*u1 := by linear_combination ex13 + (x12)*h15 + (1 - 1/128*u1)*ex12
    have h43 : x20 = -1/8*u1*u2 + 16*u2 := by linear_combination ex20 + (u2)*h16
    have h46 : (0:ℝ) ≤ 1 - x24 := by linear_combination (ex24.trans_le (min_le_right _ _)) + ex4
    have h47 : x25 = -1/8*u1*u2*x24 + 16*u2*x24 := by linear_combination ex25 + (x24)*h43
    have h48 : y4 = 1/8*u1 := by linear_combination ey4 + (y3)*(max_yes ey1 c0) + (u1)*ey3
    have h49 : y5 = 16 - 1/8*u1 := by linear_combination ey5 + ey2 - h48
    have h50 : y6 = -1/8*u1*u2 + 16*u2 := by linear_combination ey6 + (u2)*h49
    have h53 : (0:ℝ) ≤ 16 - 1/8*u1 := by linear_combination 1/8*h4
    have h54 : (0:ℝ) ≤ 16 - 1/8*u1 + 1/8*u1*x24 - 16*x24 := by linear_combination (mul_nonneg h46 h53)
    have h55 : (0:ℝ) ≤ -1/8*u1*u2 + 1/8*u1*u2*x24 + 16*u2 - 16*u2*x24 := by linear_combination (mul_nonneg h5 h54)
    have h56 : x25 ≤ y6 := by linear_combination h55 + h47 - h50
    exact h56

/-- command respects the scaled request -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 0) ≤ ((u 2) * ((16:ℝ) - ((max (u 1) (0:ℝ)) * (1/8:ℝ))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core4 (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 20) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (0:ℝ) _ (16:ℝ) (1/8:ℝ) _ _ _ (Graph.row wf s u 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 5 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 6 (.bin .max 2 5) rfl rfl) (Graph.row wf s u 3 7 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 5 9 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 9 5) rfl rfl) (Graph.row wf s u 7 11 (.bin .min 10 4) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 9 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 16 20 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 20 24 (.bin .min 23 4) rfl rfl) (Graph.row wf s u 21 25 (.bin .mul 20 24) rfl rfl) (Graph.row wf s u 24 28 (.lit 0x405fc00000000000 (127) 1) rfl rfl) (h.get 3 ⟨.le, 2, 28⟩ rfl) (h.get 4 ⟨.ge, 3, 5⟩ rfl) (by norm_num) rfl (by norm_num) (by norm_num) rfl rfl rfl

theorem core5 (u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (max u1 x5))
    (ex7 : x7 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex8 : x8 = (x6 * x7))
    (ex9 : x9 = (x4 - x8))
    (ex10 : x10 = (max x9 x5))
    (ex11 : x11 = (min x10 x4))
    (ex12 : x12 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x7 * x13))
    (ex15 : x15 = (x6 + x14))
    (ex16 : x16 = (x13 * x15))
    (ex17a : x5 < x16 → x17 = x4)
    (ex18 : x18 = (x4 - x17))
    (ex19 : x19 = (x16 + x18))
    (ex20 : x20 = (u2 * x13))
    (ex21 : x21 = x19⁻¹)
    (ex22 : x22 = (u0 * x21))
    (ex23 : x23 = (max x22 x5))
    (ex24 : x24 = (min x23 x4))
    (ex25 : x25 = (x20 * x24))
    (ex28 : x28 = ((127:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x5 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g4 : x5 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (max u1 y0))
    (ey2 : y2 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey4 : y4 = (y1 * y3))
    (ey5 : y5 = (y2 - y4))
    : x25 ≤ y5 := by
  rcases lt_or_ge u1 y0 with c0 | c0
  · have h2 : (0:ℝ) < -u1 := by linear_combination c0 + ey0
    have h5 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex5
    have h6 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex4
    have h7 : u1 ≤ x5 := by linear_combination h2.le - ex5
    have h8 : x6 = 0 := by linear_combination (max_no ex6 h7) + ex5
    have h9 : x8 = 0 := by linear_combination ex8 + (x7)*h8 + (0)*ex7
    have h10 : x9 = 1 := by linear_combination ex9 + ex4 - h9
    have h11 : (0:ℝ) ≤ 1 := by norm_num
    have h12 : x5 ≤ x9 := by linear_combination h11 + ex5 - h10
    have h13 : x10 = 1 := by linear_combination (max_yes ex10 h12) + h10
    have h14 : (0:ℝ) ≤ 0 := by norm_num
    have h15 : x10 ≤ x4 := by linear_combination h14 + h13 - ex4
    have h16 : x11 = 1 := by linear_combination (min_no ex11 h15) + h13
    have h17 : x13 = 16 := by linear_combination ex13 + (x12)*h16 + (1)*ex12
    have h30 : x20 = 16*u2 := by linear_combination ex20 + (u2)*h17
    have h33 : (0:ℝ) ≤ 1 - x24 := by linear_combination (ex24.trans_le (min_le_right _ _)) + ex4
    have h34 : x25 = 16*u2*x24 := by linear_combination ex25 + (x24)*h30
    have h35 : y1 = 0 := by linear_combination (max_no ey1 c0.le) + ey0
    have h36 : y4 = 0 := by linear_combination ey4 + (y3)*h35 + (0)*ey3
    have h37 : y5 = 16 := by linear_combination ey5 + ey2 - h36
    have h59 : (0:ℝ) ≤ 16 - 16*u2*x24 := by linear_combination 16*h6 + 16*(mul_nonneg h5 h33)
    have h60 : x25 ≤ y5 := by linear_combination h59 + h34 - h37
    exact h60
  · rcases lt_or_ge x23 x4 with c1 | c1
    · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex5
      have h2 : (0:ℝ) ≤ u1 := by linear_combination c0 - ey0
      have h4 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
      have h5 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex5
      have h6 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex4
      have h7 : x5 ≤ u1 := by linear_combination h2 + ex5
      have h8 : x8 = 1/128*u1 := by linear_combination ex8 + (x7)*(max_yes ex6 h7) + (u1)*ex7
      have h9 : x9 = 1 - 1/128*u1 := by linear_combination ex9 + ex4 - h8
      have h10 : (0:ℝ) ≤ 1 - 1/128*u1 := by linear_combination 1/128*h4
      have h11 : x5 ≤ x9 := by linear_combination h10 + ex5 - h9
      have h12 : x10 = 1 - 1/128*u1 := by linear_combination (max_yes ex10 h11) + h9
      have h13 : (0:ℝ) ≤ 1/128*u1 := by linear_combination 1/128*h2
      have h14 : x10 ≤ x4 := by linear_combination h13 + h12 - ex4
      have h15 : x11 = 1 - 1/128*u1 := by linear_combination (min_no ex11 h14) + h12
      have h16 : x13 = 16 - 1/8*u1 := by linear_combination ex13 + (x12)*h15 + (1 - 1/128*u1)*ex12
      have h17 : x14 = 1/8 - 1/1024*u1 := by linear_combination ex14 + (x13)*ex7 + (1/128)*h16
      have h18 : x15 = 1/8 + 1023/1024*u1 := by linear_combination ex15 + (max_yes ex6 h7) + h17
      have h19 : x16 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex16 + (x15)*h16 + (16 - 1/8*u1)*h18
      have h20 : (0:ℝ) < 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination 895/8192*h2 + 1023/8192*(mul_nonneg h2 h4)
      have h21 : x5 < x16 := by linear_combination h20 + ex5 - h19
      have h22 : x17 = 1 := by linear_combination (ex17a h21) + ex4
      have h23 : x18 = 0 := by linear_combination ex18 + ex4 - h22
      have h24 : x19 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex19 + h19 + h23
      have h26 : (0:ℝ) < 1 - 1/128*u1 := by linear_combination 1/128*h4
      have h27 : (0:ℝ) < x9 := by linear_combination h26 - h9
      have h28 : (0:ℝ) < x10 := by linear_combination h27 - (max_yes ex10 h11)
      have h29 : (0:ℝ) < x11 := by linear_combination h28 - (min_no ex11 h14)
      have h30 : (0:ℝ) < x12 := by linear_combination -ex12
      have h31 : (0:ℝ) < x13 := by linear_combination (mul_pos h29 h30) - ex13
      have h32 : (0:ℝ) ≤ x6 := by linear_combination h2 - (max_yes ex6 h7)
      have h33 : (0:ℝ) < x7 := by linear_combination -ex7
      have h34 : (0:ℝ) < x14 := by linear_combination (mul_pos h33 h31) - ex14
      have h35 : (0:ℝ) < x15 := by linear_combination h32 + h34 - ex15
      have h36 : (0:ℝ) < x16 := by linear_combination (mul_pos h31 h35) - ex16
      have h37 : (0:ℝ) ≤ 0 := by norm_num
      have h38 : (0:ℝ) ≤ x18 := by linear_combination h37 - h23
      have h39 : (0:ℝ) < x19 := by linear_combination h36 + h38 - ex19
      have h40 : (0:ℝ) < x21 := rcp_pos ex21 h39
      have h41 : (0:ℝ) ≤ u0*x21 := by linear_combination (mul_nonneg h0 h40.le)
      have h42 : x5 ≤ x22 := by linear_combination h41 + ex5 - ex22
      have h43 : x23 = u0*x21 := by linear_combination (max_yes ex23 h42) + ex22
      have h44 : (0:ℝ) < 1 - u0*x21 := by linear_combination c1 - h43 + ex4
      have h45 : x20 = -1/8*u1*u2 + 16*u2 := by linear_combination ex20 + (u2)*h16
      have h46 : x24 = u0*x21 := by linear_combination (min_no ex24 c1.le) + h43
      have h47 : x25 = -1/8*u0*u1*u2*x21 + 16*u0*u2*x21 := by linear_combination ex25 + (x24)*h45 + (-1/8*u1*u2 + 16*u2)*h46
      have h48 : y4 = 1/8*u1 := by linear_combination ey4 + (y3)*(max_yes ey1 c0) + (u1)*ey3
      have h49 : y5 = 16 - 1/8*u1 := by linear_combination ey5 + ey2 - h48
      have h50 : (2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21 = 1 := by linear_combination (rcp_rel ex21 h39.ne') + (-x21)*h24
      have h51 : (0:ℝ) < 2 - u0 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination (mul_pos (pow_pos h20 1) h44) + ((-u0)*(2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))^(0:ℕ)*(((2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21)^(0:ℕ)))*h50
      have h52 : (0:ℝ) ≤ 32 + 1/8*u0*u1*u2 - 16*u0*u2 + 1021/4*u1 - 2045/512*u1^(2:ℕ) + 1023/65536*u1^(3:ℕ) := by linear_combination 1/8*(mul_nonneg h5 h51.le) + 1/8*(mul_nonneg h4 h51.le) + 1/8*(mul_nonneg h6 h20.le) + 1/8*(mul_nonneg h0 (mul_nonneg h4 h6))
      have h53 : (0:ℝ) ≤ 16 + 1/8*u0*u1*u2*x21 - 16*u0*u2*x21 - 1/8*u1 := nonneg_of_mul (pow_pos h20 1) (by linear_combination h52 + (-((1/8*u0*u1*u2 - 16*u0*u2)*(2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))^(0:ℕ)*(((2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21)^(0:ℕ))))*h50)
      have h54 : x25 ≤ y5 := by linear_combination h53 + h47 - h49
      exact h54
    · have h2 : (0:ℝ) ≤ u1 := by linear_combination c0 - ey0
      have h4 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
      have h6 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex4
      have h7 : x5 ≤ u1 := by linear_combination h2 + ex5
      have h8 : x8 = 1/128*u1 := by linear_combination ex8 + (x7)*(max_yes ex6 h7) + (u1)*ex7
      have h9 : x9 = 1 - 1/128*u1 := by linear_combination ex9 + ex4 - h8
      have h10 : (0:ℝ) ≤ 1 - 1/128*u1 := by linear_combination 1/128*h4
      have h11 : x5 ≤ x9 := by linear_combination h10 + ex5 - h9
      have h12 : x10 = 1 - 1/128*u1 := by linear_combination (max_yes ex10 h11) + h9
      have h13 : (0:ℝ) ≤ 1/128*u1 := by linear_combination 1/128*h2
      have h14 : x10 ≤ x4 := by linear_combination h13 + h12 - ex4
      have h15 : x11 = 1 - 1/128*u1 := by linear_combination (min_no ex11 h14) + h12
      have h16 : x13 = 16 - 1/8*u1 := by linear_combination ex13 + (x12)*h15 + (1 - 1/128*u1)*ex12
      have h45 : x20 = -1/8*u1*u2 + 16*u2 := by linear_combination ex20 + (u2)*h16
      have h46 : x24 = 1 := by linear_combination (min_yes ex24 c1) + ex4
      have h47 : x25 = -1/8*u1*u2 + 16*u2 := by linear_combination ex25 + (x24)*h45 + (-1/8*u1*u2 + 16*u2)*h46
      have h48 : y4 = 1/8*u1 := by linear_combination ey4 + (y3)*(max_yes ey1 c0) + (u1)*ey3
      have h49 : y5 = 16 - 1/8*u1 := by linear_combination ey5 + ey2 - h48
      have h52 : (0:ℝ) ≤ 16 - 1/8*u1 := by linear_combination 1/8*h4
      have h53 : (0:ℝ) ≤ 16 - 1/8*u1 + 1/8*u1*u2 - 16*u2 := by linear_combination (mul_nonneg h6 h52)
      have h54 : x25 ≤ y5 := by linear_combination h53 + h47 - h49
      exact h54

/-- command respects the preliminary request -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 0) ≤ ((16:ℝ) - ((max (u 1) (0:ℝ)) * (1/8:ℝ)))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 1 2 rfl rfl)]
  exact core5 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (0:ℝ) _ (16:ℝ) (1/8:ℝ) _ _ (Graph.row wf s u 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 5 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 6 (.bin .max 2 5) rfl rfl) (Graph.row wf s u 3 7 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 5 9 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 9 5) rfl rfl) (Graph.row wf s u 7 11 (.bin .min 10 4) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 9 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 7 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .add 6 14) rfl rfl) (Graph.row wf s u 12 16 (.bin .mul 13 15) rfl rfl) (fun h => ite_yes (Graph.row wf s u 13 17 (.ite .gt 16 5 4 5) rfl rfl) h) (Graph.row wf s u 14 18 (.bin .sub 4 17) rfl rfl) (Graph.row wf s u 15 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s u 16 20 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 17 21 (.una .rcp 19) rfl rfl) (Graph.row wf s u 18 22 (.bin .mul 1 21) rfl rfl) (Graph.row wf s u 19 23 (.bin .max 22 5) rfl rfl) (Graph.row wf s u 20 24 (.bin .min 23 4) rfl rfl) (Graph.row wf s u 21 25 (.bin .mul 20 24) rfl rfl) (Graph.row wf s u 24 28 (.lit 0x405fc00000000000 (127) 1) rfl rfl) (h.get 0 ⟨.ge, 1, 5⟩ rfl) (h.get 3 ⟨.le, 2, 28⟩ rfl) (h.get 4 ⟨.ge, 3, 5⟩ rfl) (h.get 5 ⟨.le, 3, 4⟩ rfl) (by norm_num) rfl (by norm_num) (by norm_num) rfl rfl

theorem core6 (u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 y0 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (max u1 x5))
    (ex7 : x7 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex8 : x8 = (x6 * x7))
    (ex9 : x9 = (x4 - x8))
    (ex10 : x10 = (max x9 x5))
    (ex11 : x11 = (min x10 x4))
    (ex12 : x12 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x7 * x13))
    (ex15 : x15 = (x6 + x14))
    (ex16 : x16 = (x13 * x15))
    (ex17a : x5 < x16 → x17 = x4)
    (ex18 : x18 = (x4 - x17))
    (ex19 : x19 = (x16 + x18))
    (ex20 : x20 = (u2 * x13))
    (ex21 : x21 = x19⁻¹)
    (ex22 : x22 = (u0 * x21))
    (ex23 : x23 = (max x22 x5))
    (ex24 : x24 = (min x23 x4))
    (ex25 : x25 = (x20 * x24))
    (ex28 : x28 = ((127:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x5 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g4 : x5 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    : x25 ≤ y0 := by
  rcases lt_or_ge u1 x5 with c0 | c0
  · have h5 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex5
    have h6 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex4
    have h7 : x6 = 0 := by linear_combination (max_no ex6 c0.le) + ex5
    have h8 : x8 = 0 := by linear_combination ex8 + (x7)*h7 + (0)*ex7
    have h9 : x9 = 1 := by linear_combination ex9 + ex4 - h8
    have h10 : (0:ℝ) ≤ 1 := by norm_num
    have h11 : x5 ≤ x9 := by linear_combination h10 + ex5 - h9
    have h12 : x10 = 1 := by linear_combination (max_yes ex10 h11) + h9
    have h13 : (0:ℝ) ≤ 0 := by norm_num
    have h14 : x10 ≤ x4 := by linear_combination h13 + h12 - ex4
    have h15 : x11 = 1 := by linear_combination (min_no ex11 h14) + h12
    have h16 : x13 = 16 := by linear_combination ex13 + (x12)*h15 + (1)*ex12
    have h29 : x20 = 16*u2 := by linear_combination ex20 + (u2)*h16
    have h32 : (0:ℝ) ≤ 1 - x24 := by linear_combination (ex24.trans_le (min_le_right _ _)) + ex4
    have h33 : x25 = 16*u2*x24 := by linear_combination ex25 + (x24)*h29
    have h55 : (0:ℝ) ≤ 16 - 16*u2*x24 := by linear_combination 16*h6 + 16*(mul_nonneg h5 h32)
    have h56 : x25 ≤ y0 := by linear_combination h55 + h33 - ey0
    exact h56
  · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex5
    have h2 : (0:ℝ) ≤ u1 := by linear_combination c0 - ex5
    have h4 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
    have h5 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex5
    have h6 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex4
    have h7 : x8 = 1/128*u1 := by linear_combination ex8 + (x7)*(max_yes ex6 c0) + (u1)*ex7
    have h8 : x9 = 1 - 1/128*u1 := by linear_combination ex9 + ex4 - h7
    have h9 : (0:ℝ) ≤ 1 - 1/128*u1 := by linear_combination 1/128*h4
    have h10 : x5 ≤ x9 := by linear_combination h9 + ex5 - h8
    have h11 : x10 = 1 - 1/128*u1 := by linear_combination (max_yes ex10 h10) + h8
    have h12 : (0:ℝ) ≤ 1/128*u1 := by linear_combination 1/128*h2
    have h13 : x10 ≤ x4 := by linear_combination h12 + h11 - ex4
    have h14 : x11 = 1 - 1/128*u1 := by linear_combination (min_no ex11 h13) + h11
    have h15 : x13 = 16 - 1/8*u1 := by linear_combination ex13 + (x12)*h14 + (1 - 1/128*u1)*ex12
    have h16 : x14 = 1/8 - 1/1024*u1 := by linear_combination ex14 + (x13)*ex7 + (1/128)*h15
    have h17 : x15 = 1/8 + 1023/1024*u1 := by linear_combination ex15 + (max_yes ex6 c0) + h16
    have h18 : x16 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex16 + (x15)*h15 + (16 - 1/8*u1)*h17
    have h19 : (0:ℝ) < 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination 895/8192*h2 + 1023/8192*(mul_nonneg h2 h4)
    have h20 : x5 < x16 := by linear_combination h19 + ex5 - h18
    have h21 : x17 = 1 := by linear_combination (ex17a h20) + ex4
    have h22 : x18 = 0 := by linear_combination ex18 + ex4 - h21
    have h24 : (0:ℝ) < x4 := by linear_combination -ex4
    have h25 : (0:ℝ) < 1 - 1/128*u1 := by linear_combination 1/128*h4
    have h26 : (0:ℝ) < x9 := by linear_combination h25 - h8
    have h27 : (0:ℝ) < x10 := by linear_combination h26 - (max_yes ex10 h10)
    have h28 : (0:ℝ) < x11 := by linear_combination h27 - (min_no ex11 h13)
    have h29 : (0:ℝ) < x12 := by linear_combination -ex12
    have h30 : (0:ℝ) < x13 := by linear_combination (mul_pos h28 h29) - ex13
    have h31 : (0:ℝ) ≤ x6 := by linear_combination h2 - (max_yes ex6 c0)
    have h32 : (0:ℝ) < x7 := by linear_combination -ex7
    have h33 : (0:ℝ) < x14 := by linear_combination (mul_pos h32 h30) - ex14
    have h34 : (0:ℝ) < x15 := by linear_combination h31 + h33 - ex15
    have h35 : (0:ℝ) < x16 := by linear_combination (mul_pos h30 h34) - ex16
    have h36 : (0:ℝ) ≤ 0 := by norm_num
    have h37 : (0:ℝ) ≤ x18 := by linear_combination h36 - h22
    have h38 : (0:ℝ) < x19 := by linear_combination h35 + h37 - ex19
    have h39 : (0:ℝ) < x21 := rcp_pos ex21 h38
    have h40 : (0:ℝ) ≤ u0*x21 := by linear_combination (mul_nonneg h0 h39.le)
    have h41 : x5 ≤ x22 := by linear_combination h40 + ex5 - ex22
    have h42 : x20 = -1/8*u1*u2 + 16*u2 := by linear_combination ex20 + (u2)*h15
    have h45 : (0:ℝ) ≤ 1 - x24 := by linear_combination (ex24.trans_le (min_le_right _ _)) + ex4
    have h46 : x25 = -1/8*u1*u2*x24 + 16*u2*x24 := by linear_combination ex25 + (x24)*h42
    have h47 : (0:ℝ) ≤ x22 := by linear_combination (mul_nonneg h0 h39.le) - ex22
    have h48 : (0:ℝ) ≤ x23 := by linear_combination h47 - (max_yes ex23 h41)
    have h49 : (0:ℝ) ≤ x24 := (le_min h48 h24.le).trans_eq ex24.symm
    have h52 : (0:ℝ) ≤ 16 + 1/8*u1*u2*x24 - 16*u2*x24 := by linear_combination 16*h6 + 1/8*(mul_nonneg (mul_nonneg h2 h5) h49) + 16*(mul_nonneg h5 h45)
    have h53 : x25 ≤ y0 := by linear_combination h52 + h46 - ey0
    exact h53

/-- command respects stall torque -/
def Fact6 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (16:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (16:ℝ) (Graph.row wf s u 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 5 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 6 (.bin .max 2 5) rfl rfl) (Graph.row wf s u 3 7 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 5 9 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 9 5) rfl rfl) (Graph.row wf s u 7 11 (.bin .min 10 4) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 9 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 7 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .add 6 14) rfl rfl) (Graph.row wf s u 12 16 (.bin .mul 13 15) rfl rfl) (fun h => ite_yes (Graph.row wf s u 13 17 (.ite .gt 16 5 4 5) rfl rfl) h) (Graph.row wf s u 14 18 (.bin .sub 4 17) rfl rfl) (Graph.row wf s u 15 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s u 16 20 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 17 21 (.una .rcp 19) rfl rfl) (Graph.row wf s u 18 22 (.bin .mul 1 21) rfl rfl) (Graph.row wf s u 19 23 (.bin .max 22 5) rfl rfl) (Graph.row wf s u 20 24 (.bin .min 23 4) rfl rfl) (Graph.row wf s u 21 25 (.bin .mul 20 24) rfl rfl) (Graph.row wf s u 24 28 (.lit 0x405fc00000000000 (127) 1) rfl rfl) (h.get 0 ⟨.ge, 1, 5⟩ rfl) (h.get 3 ⟨.le, 2, 28⟩ rfl) (h.get 4 ⟨.ge, 3, 5⟩ rfl) (h.get 5 ⟨.le, 3, 4⟩ rfl) (by norm_num)

theorem core7 (u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (max u1 x5))
    (ex7 : x7 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex8 : x8 = (x6 * x7))
    (ex9 : x9 = (x4 - x8))
    (ex10 : x10 = (max x9 x5))
    (ex11 : x11 = (min x10 x4))
    (ex12 : x12 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x7 * x13))
    (ex15 : x15 = (x6 + x14))
    (ex16 : x16 = (x13 * x15))
    (ex17a : x5 < x16 → x17 = x4)
    (ex18 : x18 = (x4 - x17))
    (ex19 : x19 = (x16 + x18))
    (ex20 : x20 = (u2 * x13))
    (ex21 : x21 = x19⁻¹)
    (ex22 : x22 = (u0 * x21))
    (ex23 : x23 = (max x22 x5))
    (ex24 : x24 = (min x23 x4))
    (ex25 : x25 = (x20 * x24))
    (ex28 : x28 = ((127:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x5 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (max u1 y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ey3 : y3 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey5 : y5 = (y1 * y4))
    (ey6 : y6 = (y3 - y5))
    (ey7 : y7 = (y2 * y6))
    (ey8 : y8 = (y1 + y7))
    (ey9 : y9 = (x25 * y8))
    (ey10 : y10 = (y6 * y8))
    (ey11 : y11 = (u0 - y10))
    (ey12 : y12 = (max y11 y0))
    (ey13 : y13 = (u0 - y12))
    (ey14 : y14 = (u2 * y13))
    : y9 = y14 := by
  rcases lt_or_ge u1 y0 with c0 | c0
  · rcases lt_or_ge y11 y0 with c1 | c1
    · rcases lt_or_ge x23 x4 with c2 | c2
      · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex5
        have h2 : (0:ℝ) < -u1 := by linear_combination c0 + ey0
        have h7 : u1 ≤ x5 := by linear_combination h2.le - ex5
        have h8 : x6 = 0 := by linear_combination (max_no ex6 h7) + ex5
        have h9 : x8 = 0 := by linear_combination ex8 + (x7)*h8 + (0)*ex7
        have h10 : x9 = 1 := by linear_combination ex9 + ex4 - h9
        have h11 : (0:ℝ) ≤ 1 := by norm_num
        have h12 : x5 ≤ x9 := by linear_combination h11 + ex5 - h10
        have h13 : x10 = 1 := by linear_combination (max_yes ex10 h12) + h10
        have h14 : (0:ℝ) ≤ 0 := by norm_num
        have h15 : x10 ≤ x4 := by linear_combination h14 + h13 - ex4
        have h16 : x11 = 1 := by linear_combination (min_no ex11 h15) + h13
        have h17 : x13 = 16 := by linear_combination ex13 + (x12)*h16 + (1)*ex12
        have h18 : x14 = 1/8 := by linear_combination ex14 + (x13)*ex7 + (1/128)*h17
        have h19 : x15 = 1/8 := by linear_combination ex15 + h8 + h18
        have h20 : x16 = 2 := by linear_combination ex16 + (x15)*h17 + (16)*h19
        have h21 : (0:ℝ) < 2 := by norm_num
        have h22 : x5 < x16 := by linear_combination h21 + ex5 - h20
        have h23 : x17 = 1 := by linear_combination (ex17a h22) + ex4
        have h24 : x18 = 0 := by linear_combination ex18 + ex4 - h23
        have h25 : x19 = 2 := by linear_combination ex19 + h20 + h24
        have h26 : x21 = 1/2 := (ex21.trans (congrArg Inv.inv h25)).trans (by norm_num)
        have h27 : x22 = 1/2*u0 := by linear_combination ex22 + (u0)*h26
        have h28 : (0:ℝ) ≤ 1/2*u0 := by linear_combination 1/2*h0
        have h29 : x5 ≤ x22 := by linear_combination h28 + ex5 - h27
        have h30 : x23 = 1/2*u0 := by linear_combination (max_yes ex23 h29) + h27
        have h32 : y1 = 0 := by linear_combination (max_no ey1 c0.le) + ey0
        have h33 : y5 = 0 := by linear_combination ey5 + (y4)*h32 + (0)*ey4
        have h34 : y6 = 16 := by linear_combination ey6 + ey3 - h33
        have h35 : y7 = 1/8 := by linear_combination ey7 + (y6)*ey2 + (1/128)*h34
        have h36 : y8 = 1/8 := by linear_combination ey8 + h32 + h35
        have h40 : x20 = 16*u2 := by linear_combination ex20 + (u2)*h17
        have h41 : x24 = 1/2*u0 := by linear_combination (min_no ex24 c2.le) + h30
        have h42 : x25 = 8*u0*u2 := by linear_combination ex25 + (x24)*h40 + (16*u2)*h41
        have h43 : y9 = u0*u2 := by linear_combination ey9 + (y8)*h42 + (8*u0*u2)*h36
        have h44 : y12 = 0 := by linear_combination (max_no ey12 c1.le) + ey0
        have h45 : y13 = u0 := by linear_combination ey13 - h44
        have h46 : y14 = u0*u2 := by linear_combination ey14 + (u2)*h45
        have h47 : y9 = y14 := by linear_combination h43 - h46
        exact h47
      · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex5
        have h2 : (0:ℝ) < -u1 := by linear_combination c0 + ey0
        have h7 : u1 ≤ x5 := by linear_combination h2.le - ex5
        have h8 : x6 = 0 := by linear_combination (max_no ex6 h7) + ex5
        have h9 : x8 = 0 := by linear_combination ex8 + (x7)*h8 + (0)*ex7
        have h10 : x9 = 1 := by linear_combination ex9 + ex4 - h9
        have h11 : (0:ℝ) ≤ 1 := by norm_num
        have h12 : x5 ≤ x9 := by linear_combination h11 + ex5 - h10
        have h13 : x10 = 1 := by linear_combination (max_yes ex10 h12) + h10
        have h14 : (0:ℝ) ≤ 0 := by norm_num
        have h15 : x10 ≤ x4 := by linear_combination h14 + h13 - ex4
        have h16 : x11 = 1 := by linear_combination (min_no ex11 h15) + h13
        have h17 : x13 = 16 := by linear_combination ex13 + (x12)*h16 + (1)*ex12
        have h18 : x14 = 1/8 := by linear_combination ex14 + (x13)*ex7 + (1/128)*h17
        have h19 : x15 = 1/8 := by linear_combination ex15 + h8 + h18
        have h20 : x16 = 2 := by linear_combination ex16 + (x15)*h17 + (16)*h19
        have h21 : (0:ℝ) < 2 := by norm_num
        have h22 : x5 < x16 := by linear_combination h21 + ex5 - h20
        have h23 : x17 = 1 := by linear_combination (ex17a h22) + ex4
        have h24 : x18 = 0 := by linear_combination ex18 + ex4 - h23
        have h25 : x19 = 2 := by linear_combination ex19 + h20 + h24
        have h26 : x21 = 1/2 := (ex21.trans (congrArg Inv.inv h25)).trans (by norm_num)
        have h27 : x22 = 1/2*u0 := by linear_combination ex22 + (u0)*h26
        have h28 : (0:ℝ) ≤ 1/2*u0 := by linear_combination 1/2*h0
        have h29 : x5 ≤ x22 := by linear_combination h28 + ex5 - h27
        have h30 : x23 = 1/2*u0 := by linear_combination (max_yes ex23 h29) + h27
        have h31 : (0:ℝ) ≤ -1 + 1/2*u0 := by linear_combination c2 - ex4 + h30
        have h33 : y1 = 0 := by linear_combination (max_no ey1 c0.le) + ey0
        have h34 : y5 = 0 := by linear_combination ey5 + (y4)*h33 + (0)*ey4
        have h35 : y6 = 16 := by linear_combination ey6 + ey3 - h34
        have h36 : y7 = 1/8 := by linear_combination ey7 + (y6)*ey2 + (1/128)*h35
        have h37 : y8 = 1/8 := by linear_combination ey8 + h33 + h36
        have h38 : y10 = 2 := by linear_combination ey10 + (y8)*h35 + (16)*h37
        have h39 : y11 = -2 + u0 := by linear_combination ey11 - h38
        have h40 : (0:ℝ) < 2 - u0 := by linear_combination c1 - h39 + ey0
        exact (lt_irrefl (0:ℝ) (by linear_combination 2*h31 + h40)).elim
    · rcases lt_or_ge x23 x4 with c2 | c2
      · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex5
        have h2 : (0:ℝ) < -u1 := by linear_combination c0 + ey0
        have h7 : u1 ≤ x5 := by linear_combination h2.le - ex5
        have h8 : x6 = 0 := by linear_combination (max_no ex6 h7) + ex5
        have h9 : x8 = 0 := by linear_combination ex8 + (x7)*h8 + (0)*ex7
        have h10 : x9 = 1 := by linear_combination ex9 + ex4 - h9
        have h11 : (0:ℝ) ≤ 1 := by norm_num
        have h12 : x5 ≤ x9 := by linear_combination h11 + ex5 - h10
        have h13 : x10 = 1 := by linear_combination (max_yes ex10 h12) + h10
        have h14 : (0:ℝ) ≤ 0 := by norm_num
        have h15 : x10 ≤ x4 := by linear_combination h14 + h13 - ex4
        have h16 : x11 = 1 := by linear_combination (min_no ex11 h15) + h13
        have h17 : x13 = 16 := by linear_combination ex13 + (x12)*h16 + (1)*ex12
        have h18 : x14 = 1/8 := by linear_combination ex14 + (x13)*ex7 + (1/128)*h17
        have h19 : x15 = 1/8 := by linear_combination ex15 + h8 + h18
        have h20 : x16 = 2 := by linear_combination ex16 + (x15)*h17 + (16)*h19
        have h21 : (0:ℝ) < 2 := by norm_num
        have h22 : x5 < x16 := by linear_combination h21 + ex5 - h20
        have h23 : x17 = 1 := by linear_combination (ex17a h22) + ex4
        have h24 : x18 = 0 := by linear_combination ex18 + ex4 - h23
        have h25 : x19 = 2 := by linear_combination ex19 + h20 + h24
        have h26 : x21 = 1/2 := (ex21.trans (congrArg Inv.inv h25)).trans (by norm_num)
        have h27 : x22 = 1/2*u0 := by linear_combination ex22 + (u0)*h26
        have h28 : (0:ℝ) ≤ 1/2*u0 := by linear_combination 1/2*h0
        have h29 : x5 ≤ x22 := by linear_combination h28 + ex5 - h27
        have h30 : x23 = 1/2*u0 := by linear_combination (max_yes ex23 h29) + h27
        have h31 : (0:ℝ) < 1 - 1/2*u0 := by linear_combination c2 - h30 + ex4
        have h32 : y1 = 0 := by linear_combination (max_no ey1 c0.le) + ey0
        have h33 : y5 = 0 := by linear_combination ey5 + (y4)*h32 + (0)*ey4
        have h34 : y6 = 16 := by linear_combination ey6 + ey3 - h33
        have h35 : y7 = 1/8 := by linear_combination ey7 + (y6)*ey2 + (1/128)*h34
        have h36 : y8 = 1/8 := by linear_combination ey8 + h32 + h35
        have h37 : y10 = 2 := by linear_combination ey10 + (y8)*h34 + (16)*h36
        have h38 : y11 = -2 + u0 := by linear_combination ey11 - h37
        have h39 : (0:ℝ) ≤ -2 + u0 := by linear_combination c1 - ey0 + h38
        exact (lt_irrefl (0:ℝ) (by linear_combination h31 + 1/2*h39)).elim
      · have h2 : (0:ℝ) < -u1 := by linear_combination c0 + ey0
        have h7 : u1 ≤ x5 := by linear_combination h2.le - ex5
        have h8 : x6 = 0 := by linear_combination (max_no ex6 h7) + ex5
        have h9 : x8 = 0 := by linear_combination ex8 + (x7)*h8 + (0)*ex7
        have h10 : x9 = 1 := by linear_combination ex9 + ex4 - h9
        have h11 : (0:ℝ) ≤ 1 := by norm_num
        have h12 : x5 ≤ x9 := by linear_combination h11 + ex5 - h10
        have h13 : x10 = 1 := by linear_combination (max_yes ex10 h12) + h10
        have h14 : (0:ℝ) ≤ 0 := by norm_num
        have h15 : x10 ≤ x4 := by linear_combination h14 + h13 - ex4
        have h16 : x11 = 1 := by linear_combination (min_no ex11 h15) + h13
        have h17 : x13 = 16 := by linear_combination ex13 + (x12)*h16 + (1)*ex12
        have h32 : y1 = 0 := by linear_combination (max_no ey1 c0.le) + ey0
        have h33 : y5 = 0 := by linear_combination ey5 + (y4)*h32 + (0)*ey4
        have h34 : y6 = 16 := by linear_combination ey6 + ey3 - h33
        have h35 : y7 = 1/8 := by linear_combination ey7 + (y6)*ey2 + (1/128)*h34
        have h36 : y8 = 1/8 := by linear_combination ey8 + h32 + h35
        have h37 : y10 = 2 := by linear_combination ey10 + (y8)*h34 + (16)*h36
        have h38 : y11 = -2 + u0 := by linear_combination ey11 - h37
        have h40 : x20 = 16*u2 := by linear_combination ex20 + (u2)*h17
        have h41 : x24 = 1 := by linear_combination (min_yes ex24 c2) + ex4
        have h42 : x25 = 16*u2 := by linear_combination ex25 + (x24)*h40 + (16*u2)*h41
        have h43 : y9 = 2*u2 := by linear_combination ey9 + (y8)*h42 + (16*u2)*h36
        have h44 : y12 = -2 + u0 := by linear_combination (max_yes ey12 c1) + h38
        have h45 : y13 = 2 := by linear_combination ey13 - h44
        have h46 : y14 = 2*u2 := by linear_combination ey14 + (u2)*h45
        have h47 : y9 = y14 := by linear_combination h43 - h46
        exact h47
  · rcases lt_or_ge y11 y0 with c1 | c1
    · rcases lt_or_ge x23 x4 with c2 | c2
      · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex5
        have h2 : (0:ℝ) ≤ u1 := by linear_combination c0 - ey0
        have h4 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
        have h7 : x5 ≤ u1 := by linear_combination h2 + ex5
        have h8 : x8 = 1/128*u1 := by linear_combination ex8 + (x7)*(max_yes ex6 h7) + (u1)*ex7
        have h9 : x9 = 1 - 1/128*u1 := by linear_combination ex9 + ex4 - h8
        have h10 : (0:ℝ) ≤ 1 - 1/128*u1 := by linear_combination 1/128*h4
        have h11 : x5 ≤ x9 := by linear_combination h10 + ex5 - h9
        have h12 : x10 = 1 - 1/128*u1 := by linear_combination (max_yes ex10 h11) + h9
        have h13 : (0:ℝ) ≤ 1/128*u1 := by linear_combination 1/128*h2
        have h14 : x10 ≤ x4 := by linear_combination h13 + h12 - ex4
        have h15 : x11 = 1 - 1/128*u1 := by linear_combination (min_no ex11 h14) + h12
        have h16 : x13 = 16 - 1/8*u1 := by linear_combination ex13 + (x12)*h15 + (1 - 1/128*u1)*ex12
        have h17 : x14 = 1/8 - 1/1024*u1 := by linear_combination ex14 + (x13)*ex7 + (1/128)*h16
        have h18 : x15 = 1/8 + 1023/1024*u1 := by linear_combination ex15 + (max_yes ex6 h7) + h17
        have h19 : x16 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex16 + (x15)*h16 + (16 - 1/8*u1)*h18
        have h20 : (0:ℝ) < 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination 895/8192*h2 + 1023/8192*(mul_nonneg h2 h4)
        have h21 : x5 < x16 := by linear_combination h20 + ex5 - h19
        have h22 : x17 = 1 := by linear_combination (ex17a h21) + ex4
        have h23 : x18 = 0 := by linear_combination ex18 + ex4 - h22
        have h24 : x19 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex19 + h19 + h23
        have h26 : (0:ℝ) < 1 - 1/128*u1 := by linear_combination 1/128*h4
        have h27 : (0:ℝ) < x9 := by linear_combination h26 - h9
        have h28 : (0:ℝ) < x10 := by linear_combination h27 - (max_yes ex10 h11)
        have h29 : (0:ℝ) < x11 := by linear_combination h28 - (min_no ex11 h14)
        have h30 : (0:ℝ) < x12 := by linear_combination -ex12
        have h31 : (0:ℝ) < x13 := by linear_combination (mul_pos h29 h30) - ex13
        have h32 : (0:ℝ) ≤ x6 := by linear_combination h2 - (max_yes ex6 h7)
        have h33 : (0:ℝ) < x7 := by linear_combination -ex7
        have h34 : (0:ℝ) < x14 := by linear_combination (mul_pos h33 h31) - ex14
        have h35 : (0:ℝ) < x15 := by linear_combination h32 + h34 - ex15
        have h36 : (0:ℝ) < x16 := by linear_combination (mul_pos h31 h35) - ex16
        have h37 : (0:ℝ) ≤ 0 := by norm_num
        have h38 : (0:ℝ) ≤ x18 := by linear_combination h37 - h23
        have h39 : (0:ℝ) < x19 := by linear_combination h36 + h38 - ex19
        have h40 : (0:ℝ) < x21 := rcp_pos ex21 h39
        have h41 : (0:ℝ) ≤ u0*x21 := by linear_combination (mul_nonneg h0 h40.le)
        have h42 : x5 ≤ x22 := by linear_combination h41 + ex5 - ex22
        have h43 : x23 = u0*x21 := by linear_combination (max_yes ex23 h42) + ex22
        have h45 : y5 = 1/8*u1 := by linear_combination ey5 + (y4)*(max_yes ey1 c0) + (u1)*ey4
        have h46 : y6 = 16 - 1/8*u1 := by linear_combination ey6 + ey3 - h45
        have h47 : y7 = 1/8 - 1/1024*u1 := by linear_combination ey7 + (y6)*ey2 + (1/128)*h46
        have h48 : y8 = 1/8 + 1023/1024*u1 := by linear_combination ey8 + (max_yes ey1 c0) + h47
        have h52 : x20 = -1/8*u1*u2 + 16*u2 := by linear_combination ex20 + (u2)*h16
        have h53 : x24 = u0*x21 := by linear_combination (min_no ex24 c2.le) + h43
        have h54 : x25 = -1/8*u0*u1*u2*x21 + 16*u0*u2*x21 := by linear_combination ex25 + (x24)*h52 + (-1/8*u1*u2 + 16*u2)*h53
        have h55 : y9 = 511/32*u0*u1*u2*x21 - 1023/8192*u0*u1^(2:ℕ)*u2*x21 + 2*u0*u2*x21 := by linear_combination ey9 + (y8)*h54 + (-1/8*u0*u1*u2*x21 + 16*u0*u2*x21)*h48
        have h56 : y12 = 0 := by linear_combination (max_no ey12 c1.le) + ey0
        have h57 : y13 = u0 := by linear_combination ey13 - h56
        have h58 : y14 = u0*u2 := by linear_combination ey14 + (u2)*h57
        have h59 : (2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21 = 1 := by linear_combination (rcp_rel ex21 h39.ne') + (-x21)*h24
        have h60 : 1 - 511/32*u1*x21 + 1023/8192*u1^(2:ℕ)*x21 - 2*x21 = 0 := zero_of_mul (pow_pos h20 1).ne' (by linear_combination ((-2 - 511/32*u1 + 1023/8192*u1^(2:ℕ))*(2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))^(0:ℕ)*(((2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21)^(0:ℕ)))*h59)
        have h61 : 511/32*u0*u1*u2*x21 - 1023/8192*u0*u1^(2:ℕ)*u2*x21 - u0*u2 + 2*u0*u2*x21 = 0 := by linear_combination (-u0*u2)*h60
        have h62 : y9 = y14 := by linear_combination h55 - h58 + h61
        exact h62
      · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex5
        have h2 : (0:ℝ) ≤ u1 := by linear_combination c0 - ey0
        have h4 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
        have h7 : x5 ≤ u1 := by linear_combination h2 + ex5
        have h8 : x8 = 1/128*u1 := by linear_combination ex8 + (x7)*(max_yes ex6 h7) + (u1)*ex7
        have h9 : x9 = 1 - 1/128*u1 := by linear_combination ex9 + ex4 - h8
        have h10 : (0:ℝ) ≤ 1 - 1/128*u1 := by linear_combination 1/128*h4
        have h11 : x5 ≤ x9 := by linear_combination h10 + ex5 - h9
        have h12 : x10 = 1 - 1/128*u1 := by linear_combination (max_yes ex10 h11) + h9
        have h13 : (0:ℝ) ≤ 1/128*u1 := by linear_combination 1/128*h2
        have h14 : x10 ≤ x4 := by linear_combination h13 + h12 - ex4
        have h15 : x11 = 1 - 1/128*u1 := by linear_combination (min_no ex11 h14) + h12
        have h16 : x13 = 16 - 1/8*u1 := by linear_combination ex13 + (x12)*h15 + (1 - 1/128*u1)*ex12
        have h17 : x14 = 1/8 - 1/1024*u1 := by linear_combination ex14 + (x13)*ex7 + (1/128)*h16
        have h18 : x15 = 1/8 + 1023/1024*u1 := by linear_combination ex15 + (max_yes ex6 h7) + h17
        have h19 : x16 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex16 + (x15)*h16 + (16 - 1/8*u1)*h18
        have h20 : (0:ℝ) < 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination 895/8192*h2 + 1023/8192*(mul_nonneg h2 h4)
        have h21 : x5 < x16 := by linear_combination h20 + ex5 - h19
        have h22 : x17 = 1 := by linear_combination (ex17a h21) + ex4
        have h23 : x18 = 0 := by linear_combination ex18 + ex4 - h22
        have h24 : x19 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex19 + h19 + h23
        have h26 : (0:ℝ) ≤ x6 := by linear_combination h2 - (max_yes ex6 h7)
        have h27 : (0:ℝ) < 1 - 1/128*u1 := by linear_combination 1/128*h4
        have h28 : (0:ℝ) < x9 := by linear_combination h27 - h9
        have h29 : (0:ℝ) < x10 := by linear_combination h28 - (max_yes ex10 h11)
        have h30 : (0:ℝ) < x11 := by linear_combination h29 - (min_no ex11 h14)
        have h31 : (0:ℝ) < x12 := by linear_combination -ex12
        have h32 : (0:ℝ) < x13 := by linear_combination (mul_pos h30 h31) - ex13
        have h33 : (0:ℝ) < x7 := by linear_combination -ex7
        have h34 : (0:ℝ) < x14 := by linear_combination (mul_pos h33 h32) - ex14
        have h35 : (0:ℝ) < x15 := by linear_combination h26 + h34 - ex15
        have h36 : (0:ℝ) < x16 := by linear_combination (mul_pos h32 h35) - ex16
        have h37 : (0:ℝ) ≤ 0 := by norm_num
        have h38 : (0:ℝ) ≤ x18 := by linear_combination h37 - h23
        have h39 : (0:ℝ) < x19 := by linear_combination h36 + h38 - ex19
        have h40 : (0:ℝ) < x21 := rcp_pos ex21 h39
        have h41 : (2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21 = 1 := by linear_combination (rcp_rel ex21 h39.ne') + (-x21)*h24
        have h42 : (0:ℝ) ≤ u0*x21 := by linear_combination (mul_nonneg h0 h40.le)
        have h43 : x5 ≤ x22 := by linear_combination h42 + ex5 - ex22
        have h44 : x23 = u0*x21 := by linear_combination (max_yes ex23 h43) + ex22
        have h45 : (0:ℝ) ≤ -1 + u0*x21 := by linear_combination c2 - ex4 + h44
        have h46 : (0:ℝ) ≤ -2 + u0 - 511/32*u1 + 1023/8192*u1^(2:ℕ) := by linear_combination (mul_nonneg (pow_pos h20 1).le h45) + ((u0)*(2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))^(0:ℕ)*(((2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21)^(0:ℕ)))*h41
        have h47 : y5 = 1/8*u1 := by linear_combination ey5 + (y4)*(max_yes ey1 c0) + (u1)*ey4
        have h48 : y6 = 16 - 1/8*u1 := by linear_combination ey6 + ey3 - h47
        have h49 : y7 = 1/8 - 1/1024*u1 := by linear_combination ey7 + (y6)*ey2 + (1/128)*h48
        have h50 : y8 = 1/8 + 1023/1024*u1 := by linear_combination ey8 + (max_yes ey1 c0) + h49
        have h51 : y10 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ey10 + (y8)*h48 + (16 - 1/8*u1)*h50
        have h52 : y11 = -2 + u0 - 511/32*u1 + 1023/8192*u1^(2:ℕ) := by linear_combination ey11 - h51
        have h53 : (0:ℝ) < 2 - u0 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination c1 - h52 + ey0
        exact (lt_irrefl (0:ℝ) (by linear_combination h46 + h53)).elim
    · rcases lt_or_ge x23 x4 with c2 | c2
      · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex5
        have h2 : (0:ℝ) ≤ u1 := by linear_combination c0 - ey0
        have h4 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
        have h7 : x5 ≤ u1 := by linear_combination h2 + ex5
        have h8 : x8 = 1/128*u1 := by linear_combination ex8 + (x7)*(max_yes ex6 h7) + (u1)*ex7
        have h9 : x9 = 1 - 1/128*u1 := by linear_combination ex9 + ex4 - h8
        have h10 : (0:ℝ) ≤ 1 - 1/128*u1 := by linear_combination 1/128*h4
        have h11 : x5 ≤ x9 := by linear_combination h10 + ex5 - h9
        have h12 : x10 = 1 - 1/128*u1 := by linear_combination (max_yes ex10 h11) + h9
        have h13 : (0:ℝ) ≤ 1/128*u1 := by linear_combination 1/128*h2
        have h14 : x10 ≤ x4 := by linear_combination h13 + h12 - ex4
        have h15 : x11 = 1 - 1/128*u1 := by linear_combination (min_no ex11 h14) + h12
        have h16 : x13 = 16 - 1/8*u1 := by linear_combination ex13 + (x12)*h15 + (1 - 1/128*u1)*ex12
        have h17 : x14 = 1/8 - 1/1024*u1 := by linear_combination ex14 + (x13)*ex7 + (1/128)*h16
        have h18 : x15 = 1/8 + 1023/1024*u1 := by linear_combination ex15 + (max_yes ex6 h7) + h17
        have h19 : x16 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex16 + (x15)*h16 + (16 - 1/8*u1)*h18
        have h20 : (0:ℝ) < 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination 895/8192*h2 + 1023/8192*(mul_nonneg h2 h4)
        have h21 : x5 < x16 := by linear_combination h20 + ex5 - h19
        have h22 : x17 = 1 := by linear_combination (ex17a h21) + ex4
        have h23 : x18 = 0 := by linear_combination ex18 + ex4 - h22
        have h24 : x19 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex19 + h19 + h23
        have h26 : (0:ℝ) ≤ x6 := by linear_combination h2 - (max_yes ex6 h7)
        have h27 : (0:ℝ) < 1 - 1/128*u1 := by linear_combination 1/128*h4
        have h28 : (0:ℝ) < x9 := by linear_combination h27 - h9
        have h29 : (0:ℝ) < x10 := by linear_combination h28 - (max_yes ex10 h11)
        have h30 : (0:ℝ) < x11 := by linear_combination h29 - (min_no ex11 h14)
        have h31 : (0:ℝ) < x12 := by linear_combination -ex12
        have h32 : (0:ℝ) < x13 := by linear_combination (mul_pos h30 h31) - ex13
        have h33 : (0:ℝ) < x7 := by linear_combination -ex7
        have h34 : (0:ℝ) < x14 := by linear_combination (mul_pos h33 h32) - ex14
        have h35 : (0:ℝ) < x15 := by linear_combination h26 + h34 - ex15
        have h36 : (0:ℝ) < x16 := by linear_combination (mul_pos h32 h35) - ex16
        have h37 : (0:ℝ) ≤ 0 := by norm_num
        have h38 : (0:ℝ) ≤ x18 := by linear_combination h37 - h23
        have h39 : (0:ℝ) < x19 := by linear_combination h36 + h38 - ex19
        have h40 : (0:ℝ) < x21 := rcp_pos ex21 h39
        have h41 : (2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21 = 1 := by linear_combination (rcp_rel ex21 h39.ne') + (-x21)*h24
        have h42 : (0:ℝ) ≤ u0*x21 := by linear_combination (mul_nonneg h0 h40.le)
        have h43 : x5 ≤ x22 := by linear_combination h42 + ex5 - ex22
        have h44 : x23 = u0*x21 := by linear_combination (max_yes ex23 h43) + ex22
        have h45 : (0:ℝ) < 1 - u0*x21 := by linear_combination c2 - h44 + ex4
        have h46 : (0:ℝ) < 2 - u0 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination (mul_pos (pow_pos h20 1) h45) + ((-u0)*(2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))^(0:ℕ)*(((2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21)^(0:ℕ)))*h41
        have h47 : y5 = 1/8*u1 := by linear_combination ey5 + (y4)*(max_yes ey1 c0) + (u1)*ey4
        have h48 : y6 = 16 - 1/8*u1 := by linear_combination ey6 + ey3 - h47
        have h49 : y7 = 1/8 - 1/1024*u1 := by linear_combination ey7 + (y6)*ey2 + (1/128)*h48
        have h50 : y8 = 1/8 + 1023/1024*u1 := by linear_combination ey8 + (max_yes ey1 c0) + h49
        have h51 : y10 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ey10 + (y8)*h48 + (16 - 1/8*u1)*h50
        have h52 : y11 = -2 + u0 - 511/32*u1 + 1023/8192*u1^(2:ℕ) := by linear_combination ey11 - h51
        have h53 : (0:ℝ) ≤ -2 + u0 - 511/32*u1 + 1023/8192*u1^(2:ℕ) := by linear_combination c1 - ey0 + h52
        exact (lt_irrefl (0:ℝ) (by linear_combination h46 + h53)).elim
      · have h2 : (0:ℝ) ≤ u1 := by linear_combination c0 - ey0
        have h4 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
        have h7 : x5 ≤ u1 := by linear_combination h2 + ex5
        have h8 : x8 = 1/128*u1 := by linear_combination ex8 + (x7)*(max_yes ex6 h7) + (u1)*ex7
        have h9 : x9 = 1 - 1/128*u1 := by linear_combination ex9 + ex4 - h8
        have h10 : (0:ℝ) ≤ 1 - 1/128*u1 := by linear_combination 1/128*h4
        have h11 : x5 ≤ x9 := by linear_combination h10 + ex5 - h9
        have h12 : x10 = 1 - 1/128*u1 := by linear_combination (max_yes ex10 h11) + h9
        have h13 : (0:ℝ) ≤ 1/128*u1 := by linear_combination 1/128*h2
        have h14 : x10 ≤ x4 := by linear_combination h13 + h12 - ex4
        have h15 : x11 = 1 - 1/128*u1 := by linear_combination (min_no ex11 h14) + h12
        have h16 : x13 = 16 - 1/8*u1 := by linear_combination ex13 + (x12)*h15 + (1 - 1/128*u1)*ex12
        have h45 : y5 = 1/8*u1 := by linear_combination ey5 + (y4)*(max_yes ey1 c0) + (u1)*ey4
        have h46 : y6 = 16 - 1/8*u1 := by linear_combination ey6 + ey3 - h45
        have h47 : y7 = 1/8 - 1/1024*u1 := by linear_combination ey7 + (y6)*ey2 + (1/128)*h46
        have h48 : y8 = 1/8 + 1023/1024*u1 := by linear_combination ey8 + (max_yes ey1 c0) + h47
        have h49 : y10 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ey10 + (y8)*h46 + (16 - 1/8*u1)*h48
        have h50 : y11 = -2 + u0 - 511/32*u1 + 1023/8192*u1^(2:ℕ) := by linear_combination ey11 - h49
        have h52 : x20 = -1/8*u1*u2 + 16*u2 := by linear_combination ex20 + (u2)*h16
        have h53 : x24 = 1 := by linear_combination (min_yes ex24 c2) + ex4
        have h54 : x25 = -1/8*u1*u2 + 16*u2 := by linear_combination ex25 + (x24)*h52 + (-1/8*u1*u2 + 16*u2)*h53
        have h55 : y9 = 511/32*u1*u2 - 1023/8192*u1^(2:ℕ)*u2 + 2*u2 := by linear_combination ey9 + (y8)*h54 + (-1/8*u1*u2 + 16*u2)*h48
        have h56 : y12 = -2 + u0 - 511/32*u1 + 1023/8192*u1^(2:ℕ) := by linear_combination (max_yes ey12 c1) + h50
        have h57 : y13 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ey13 - h56
        have h58 : y14 = 511/32*u1*u2 - 1023/8192*u1^(2:ℕ)*u2 + 2*u2 := by linear_combination ey14 + (u2)*h57
        have h59 : y9 = y14 := by linear_combination h55 - h58
        exact h59

/-- power balance at the estimated speed -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((n 0) * ((max (u 1) (0:ℝ)) + ((1/128:ℝ) * ((16:ℝ) - ((max (u 1) (0:ℝ)) * (1/8:ℝ)))))) = ((u 2) * ((u 0) - (max ((u 0) - (((16:ℝ) - ((max (u 1) (0:ℝ)) * (1/8:ℝ))) * ((max (u 1) (0:ℝ)) + ((1/128:ℝ) * ((16:ℝ) - ((max (u 1) (0:ℝ)) * (1/8:ℝ))))))) (0:ℝ))))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core7 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (0:ℝ) _ (1/128:ℝ) (16:ℝ) (1/8:ℝ) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 5 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 6 (.bin .max 2 5) rfl rfl) (Graph.row wf s u 3 7 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 5 9 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 9 5) rfl rfl) (Graph.row wf s u 7 11 (.bin .min 10 4) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 9 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 7 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .add 6 14) rfl rfl) (Graph.row wf s u 12 16 (.bin .mul 13 15) rfl rfl) (fun h => ite_yes (Graph.row wf s u 13 17 (.ite .gt 16 5 4 5) rfl rfl) h) (Graph.row wf s u 14 18 (.bin .sub 4 17) rfl rfl) (Graph.row wf s u 15 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s u 16 20 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 17 21 (.una .rcp 19) rfl rfl) (Graph.row wf s u 18 22 (.bin .mul 1 21) rfl rfl) (Graph.row wf s u 19 23 (.bin .max 22 5) rfl rfl) (Graph.row wf s u 20 24 (.bin .min 23 4) rfl rfl) (Graph.row wf s u 21 25 (.bin .mul 20 24) rfl rfl) (Graph.row wf s u 24 28 (.lit 0x405fc00000000000 (127) 1) rfl rfl) (h.get 0 ⟨.ge, 1, 5⟩ rfl) (h.get 3 ⟨.le, 2, 28⟩ rfl) (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core8 (u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 U0 U1 U2 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 : ℝ)
    (ex4 : x4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex5 : x5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (max u1 x5))
    (ex7 : x7 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex8 : x8 = (x6 * x7))
    (ex9 : x9 = (x4 - x8))
    (ex10 : x10 = (max x9 x5))
    (ex11 : x11 = (min x10 x4))
    (ex12 : x12 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = (x7 * x13))
    (ex15 : x15 = (x6 + x14))
    (ex16 : x16 = (x13 * x15))
    (ex17a : x5 < x16 → x17 = x4)
    (ex18 : x18 = (x4 - x17))
    (ex19 : x19 = (x16 + x18))
    (ex20 : x20 = (u2 * x13))
    (ex21 : x21 = x19⁻¹)
    (ex22 : x22 = (u0 * x21))
    (ex23 : x23 = (max x22 x5))
    (ex24 : x24 = (min x23 x4))
    (ex25 : x25 = (x20 * x24))
    (ex28 : x28 = ((127:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x5 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g3 : u1 ≤ x28 + ((0:ℕ):ℝ)/2^0)
    (g4 : x5 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eX4 : X4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX5 : X5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX6 : X6 = (max U1 X5))
    (eX7 : X7 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (eX8 : X8 = (X6 * X7))
    (eX9 : X9 = (X4 - X8))
    (eX10 : X10 = (max X9 X5))
    (eX11 : X11 = (min X10 X4))
    (eX12 : X12 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX13 : X13 = (X11 * X12))
    (eX14 : X14 = (X7 * X13))
    (eX15 : X15 = (X6 + X14))
    (eX16 : X16 = (X13 * X15))
    (eX17a : X5 < X16 → X17 = X4)
    (eX18 : X18 = (X4 - X17))
    (eX19 : X19 = (X16 + X18))
    (eX20 : X20 = (U2 * X13))
    (eX21 : X21 = X19⁻¹)
    (eX22 : X22 = (U0 * X21))
    (eX23 : X23 = (max X22 X5))
    (eX24 : X24 = (min X23 X4))
    (eX25 : X25 = (X20 * X24))
    (G0 : X5 ≤ U0 + ((0:ℕ):ℝ)/2^0)
    (hl : u0 ≤ U0)
    : x25 ≤ X25 := by
  rcases lt_or_ge U1 X5 with c0 | c0
  · rcases lt_or_ge X23 X4 with c1 | c1
    · rcases lt_or_ge u1 x5 with c2 | c2
      · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex5
        have h5 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex5
        have h7 : x6 = 0 := by linear_combination (max_no ex6 c2.le) + ex5
        have h8 : x8 = 0 := by linear_combination ex8 + (x7)*h7 + (0)*ex7
        have h9 : x9 = 1 := by linear_combination ex9 + ex4 - h8
        have h10 : (0:ℝ) ≤ 1 := by norm_num
        have h11 : x5 ≤ x9 := by linear_combination h10 + ex5 - h9
        have h12 : x10 = 1 := by linear_combination (max_yes ex10 h11) + h9
        have h13 : (0:ℝ) ≤ 0 := by norm_num
        have h14 : x10 ≤ x4 := by linear_combination h13 + h12 - ex4
        have h15 : x11 = 1 := by linear_combination (min_no ex11 h14) + h12
        have h16 : x13 = 16 := by linear_combination ex13 + (x12)*h15 + (1)*ex12
        have h17 : x14 = 1/8 := by linear_combination ex14 + (x13)*ex7 + (1/128)*h16
        have h18 : x15 = 1/8 := by linear_combination ex15 + h7 + h17
        have h19 : x16 = 2 := by linear_combination ex16 + (x15)*h16 + (16)*h18
        have h20 : (0:ℝ) < 2 := by norm_num
        have h21 : x5 < x16 := by linear_combination h20 + ex5 - h19
        have h22 : x17 = 1 := by linear_combination (ex17a h21) + ex4
        have h23 : x18 = 0 := by linear_combination ex18 + ex4 - h22
        have h24 : x19 = 2 := by linear_combination ex19 + h19 + h23
        have h25 : x21 = 1/2 := (ex21.trans (congrArg Inv.inv h24)).trans (by norm_num)
        have h26 : x22 = 1/2*u0 := by linear_combination ex22 + (u0)*h25
        have h27 : (0:ℝ) ≤ 1/2*u0 := by linear_combination 1/2*h0
        have h28 : x5 ≤ x22 := by linear_combination h27 + ex5 - h26
        have h29 : x23 = 1/2*u0 := by linear_combination (max_yes ex23 h28) + h26
        have h30 : (0:ℝ) ≤ U0 := by linear_combination G0 - eX5
        have h32 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
        have h33 : X6 = 0 := by linear_combination (max_no eX6 c0.le) + eX5
        have h34 : X8 = 0 := by linear_combination eX8 + (X7)*h33 + (0)*eX7
        have h35 : X9 = 1 := by linear_combination eX9 + eX4 - h34
        have h36 : X5 ≤ X9 := by linear_combination h10 + eX5 - h35
        have h37 : X10 = 1 := by linear_combination (max_yes eX10 h36) + h35
        have h38 : X10 ≤ X4 := by linear_combination h13 + h37 - eX4
        have h39 : X11 = 1 := by linear_combination (min_no eX11 h38) + h37
        have h40 : X13 = 16 := by linear_combination eX13 + (X12)*h39 + (1)*eX12
        have h41 : X14 = 1/8 := by linear_combination eX14 + (X13)*eX7 + (1/128)*h40
        have h42 : X15 = 1/8 := by linear_combination eX15 + h33 + h41
        have h43 : X16 = 2 := by linear_combination eX16 + (X15)*h40 + (16)*h42
        have h44 : X5 < X16 := by linear_combination h20 + eX5 - h43
        have h45 : X17 = 1 := by linear_combination (eX17a h44) + eX4
        have h46 : X18 = 0 := by linear_combination eX18 + eX4 - h45
        have h47 : X19 = 2 := by linear_combination eX19 + h43 + h46
        have h48 : X21 = 1/2 := (eX21.trans (congrArg Inv.inv h47)).trans (by norm_num)
        have h49 : X22 = 1/2*U0 := by linear_combination eX22 + (U0)*h48
        have h50 : (0:ℝ) ≤ 1/2*U0 := by linear_combination 1/2*h30
        have h51 : X5 ≤ X22 := by linear_combination h50 + eX5 - h49
        have h52 : X23 = 1/2*U0 := by linear_combination (max_yes eX23 h51) + h49
        have h54 : x20 = 16*u2 := by linear_combination ex20 + (u2)*h16
        have h55 : (0:ℝ) ≤ 1/2*u0 - x24 := by linear_combination (ex24.trans_le (min_le_left _ _)) + h29
        have h57 : x25 = 16*u2*x24 := by linear_combination ex25 + (x24)*h54
        have h58 : X20 = 16*u2 := by linear_combination eX20 + (X13)*eU2 + (u2)*h40
        have h59 : X24 = 1/2*U0 := by linear_combination (min_no eX24 c1.le) + h52
        have h60 : X25 = 8*U0*u2 := by linear_combination eX25 + (X24)*h58 + (16*u2)*h59
        have h82 : (0:ℝ) ≤ 8*U0 - 16*x24 := by linear_combination 8*h32 + 16*h55
        have h83 : (0:ℝ) ≤ 8*U0*u2 - 16*u2*x24 := by linear_combination (mul_nonneg h5 h82)
        have h84 : x25 ≤ X25 := by linear_combination h83 + h57 - h60
        exact h84
      · have h2 : (0:ℝ) ≤ u1 := by linear_combination c2 - ex5
        have h47 : (0:ℝ) < -u1 := by linear_combination c0 - eU1 + eX5
        exact (lt_irrefl (0:ℝ) (by linear_combination h2 + h47)).elim
    · have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex5
      have h11 : (0:ℝ) ≤ 0 := by norm_num
      have h14 : (0:ℝ) ≤ x10 := by linear_combination ((le_max_right _ _).trans_eq ex10.symm) - ex5
      have h15 : (0:ℝ) < x4 := by linear_combination -ex4
      have h17 : (0:ℝ) ≤ 1 - x11 := by linear_combination (ex11.trans_le (min_le_right _ _)) + ex4
      have h18 : x13 = 16*x11 := by linear_combination ex13 + (x11)*ex12
      have h22 : (0:ℝ) ≤ x11 := (le_min h14 h15.le).trans_eq ex11.symm
      have h39 : X6 = 0 := by linear_combination (max_no eX6 c0.le) + eX5
      have h40 : X8 = 0 := by linear_combination eX8 + (X7)*h39 + (0)*eX7
      have h41 : X9 = 1 := by linear_combination eX9 + eX4 - h40
      have h42 : (0:ℝ) ≤ 1 := by norm_num
      have h43 : X5 ≤ X9 := by linear_combination h42 + eX5 - h41
      have h44 : X10 = 1 := by linear_combination (max_yes eX10 h43) + h41
      have h45 : X10 ≤ X4 := by linear_combination h11 + h44 - eX4
      have h46 : X11 = 1 := by linear_combination (min_no eX11 h45) + h44
      have h47 : X13 = 16 := by linear_combination eX13 + (X12)*h46 + (1)*eX12
      have h62 : x20 = 16*u2*x11 := by linear_combination ex20 + (u2)*h18
      have h66 : (0:ℝ) ≤ 1 - x24 := by linear_combination (ex24.trans_le (min_le_right _ _)) + ex4
      have h67 : x25 = 16*u2*x11*x24 := by linear_combination ex25 + (x24)*h62
      have h68 : X20 = 16*u2 := by linear_combination eX20 + (X13)*eU2 + (u2)*h47
      have h69 : X24 = 1 := by linear_combination (min_yes eX24 c1) + eX4
      have h70 : X25 = 16*u2 := by linear_combination eX25 + (X24)*h68 + (16*u2)*h69
      have h72 : (0:ℝ) ≤ 16 - 16*x11*x24 := by linear_combination 16*h17 + 16*(mul_nonneg h22 h66)
      have h73 : (0:ℝ) ≤ 16*u2 - 16*u2*x11*x24 := by linear_combination (mul_nonneg h4 h72)
      have h74 : x25 ≤ X25 := by linear_combination h73 + h67 - h70
      exact h74
  · rcases lt_or_ge X23 X4 with c1 | c1
    · rcases lt_or_ge u1 x5 with c2 | c2
      · have h2 : (0:ℝ) < -u1 := by linear_combination c2 + ex5
        have h33 : (0:ℝ) ≤ u1 := by linear_combination c0 - eX5 + eU1
        exact (lt_irrefl (0:ℝ) (by linear_combination h2 + h33)).elim
      · rcases lt_or_ge x23 x4 with c3 | c3
        · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex5
          have h2 : (0:ℝ) ≤ u1 := by linear_combination c2 - ex5
          have h4 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
          have h5 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex5
          have h7 : x8 = 1/128*u1 := by linear_combination ex8 + (x7)*(max_yes ex6 c2) + (u1)*ex7
          have h8 : x9 = 1 - 1/128*u1 := by linear_combination ex9 + ex4 - h7
          have h9 : (0:ℝ) ≤ 1 - 1/128*u1 := by linear_combination 1/128*h4
          have h10 : x5 ≤ x9 := by linear_combination h9 + ex5 - h8
          have h11 : x10 = 1 - 1/128*u1 := by linear_combination (max_yes ex10 h10) + h8
          have h12 : (0:ℝ) ≤ 1/128*u1 := by linear_combination 1/128*h2
          have h13 : x10 ≤ x4 := by linear_combination h12 + h11 - ex4
          have h14 : x11 = 1 - 1/128*u1 := by linear_combination (min_no ex11 h13) + h11
          have h15 : x13 = 16 - 1/8*u1 := by linear_combination ex13 + (x12)*h14 + (1 - 1/128*u1)*ex12
          have h16 : x14 = 1/8 - 1/1024*u1 := by linear_combination ex14 + (x13)*ex7 + (1/128)*h15
          have h17 : x15 = 1/8 + 1023/1024*u1 := by linear_combination ex15 + (max_yes ex6 c2) + h16
          have h18 : x16 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex16 + (x15)*h15 + (16 - 1/8*u1)*h17
          have h19 : (0:ℝ) < 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination 895/8192*h2 + 1023/8192*(mul_nonneg h2 h4)
          have h20 : x5 < x16 := by linear_combination h19 + ex5 - h18
          have h21 : x17 = 1 := by linear_combination (ex17a h20) + ex4
          have h22 : x18 = 0 := by linear_combination ex18 + ex4 - h21
          have h23 : x19 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex19 + h18 + h22
          have h25 : (0:ℝ) < 1 - 1/128*u1 := by linear_combination 1/128*h4
          have h26 : (0:ℝ) < x9 := by linear_combination h25 - h8
          have h27 : (0:ℝ) < x10 := by linear_combination h26 - (max_yes ex10 h10)
          have h28 : (0:ℝ) < x11 := by linear_combination h27 - (min_no ex11 h13)
          have h29 : (0:ℝ) < x12 := by linear_combination -ex12
          have h30 : (0:ℝ) < x13 := by linear_combination (mul_pos h28 h29) - ex13
          have h31 : (0:ℝ) ≤ x6 := by linear_combination h2 - (max_yes ex6 c2)
          have h32 : (0:ℝ) < x7 := by linear_combination -ex7
          have h33 : (0:ℝ) < x14 := by linear_combination (mul_pos h32 h30) - ex14
          have h34 : (0:ℝ) < x15 := by linear_combination h31 + h33 - ex15
          have h35 : (0:ℝ) < x16 := by linear_combination (mul_pos h30 h34) - ex16
          have h36 : (0:ℝ) ≤ 0 := by norm_num
          have h37 : (0:ℝ) ≤ x18 := by linear_combination h36 - h22
          have h38 : (0:ℝ) < x19 := by linear_combination h35 + h37 - ex19
          have h39 : (0:ℝ) < x21 := rcp_pos ex21 h38
          have h40 : (0:ℝ) ≤ u0*x21 := by linear_combination (mul_nonneg h0 h39.le)
          have h41 : x5 ≤ x22 := by linear_combination h40 + ex5 - ex22
          have h42 : x23 = u0*x21 := by linear_combination (max_yes ex23 h41) + ex22
          have h44 : (0:ℝ) ≤ U0 := by linear_combination G0 - eX5
          have h46 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
          have h47 : X6 = u1 := by linear_combination (max_yes eX6 c0) + eU1
          have h48 : X8 = 1/128*u1 := by linear_combination eX8 + (X7)*h47 + (u1)*eX7
          have h49 : X9 = 1 - 1/128*u1 := by linear_combination eX9 + eX4 - h48
          have h50 : X5 ≤ X9 := by linear_combination h9 + eX5 - h49
          have h51 : X10 = 1 - 1/128*u1 := by linear_combination (max_yes eX10 h50) + h49
          have h52 : X10 ≤ X4 := by linear_combination h12 + h51 - eX4
          have h53 : X11 = 1 - 1/128*u1 := by linear_combination (min_no eX11 h52) + h51
          have h54 : X13 = 16 - 1/8*u1 := by linear_combination eX13 + (X12)*h53 + (1 - 1/128*u1)*eX12
          have h55 : X14 = 1/8 - 1/1024*u1 := by linear_combination eX14 + (X13)*eX7 + (1/128)*h54
          have h56 : X15 = 1/8 + 1023/1024*u1 := by linear_combination eX15 + h47 + h55
          have h57 : X16 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination eX16 + (X15)*h54 + (16 - 1/8*u1)*h56
          have h58 : X5 < X16 := by linear_combination h19 + eX5 - h57
          have h59 : X17 = 1 := by linear_combination (eX17a h58) + eX4
          have h60 : X18 = 0 := by linear_combination eX18 + eX4 - h59
          have h61 : X19 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination eX19 + h57 + h60
          have h62 : X19 = x19 := by linear_combination h61 - h23
          have h63 : X21 = x21 := eX21.trans ((congrArg Inv.inv h62).trans ex21.symm)
          have h64 : X22 = U0*x21 := by linear_combination eX22 + (U0)*h63
          have h65 : (0:ℝ) ≤ U0*x21 := by linear_combination (mul_nonneg h44 h39.le)
          have h66 : X5 ≤ X22 := by linear_combination h65 + eX5 - h64
          have h67 : X23 = U0*x21 := by linear_combination (max_yes eX23 h66) + h64
          have h69 : x20 = -1/8*u1*u2 + 16*u2 := by linear_combination ex20 + (u2)*h15
          have h70 : x24 = u0*x21 := by linear_combination (min_no ex24 c3.le) + h42
          have h71 : x25 = -1/8*u0*u1*u2*x21 + 16*u0*u2*x21 := by linear_combination ex25 + (x24)*h69 + (-1/8*u1*u2 + 16*u2)*h70
          have h72 : X20 = -1/8*u1*u2 + 16*u2 := by linear_combination eX20 + (X13)*eU2 + (u2)*h54
          have h73 : X24 = U0*x21 := by linear_combination (min_no eX24 c1.le) + h67
          have h74 : X25 = -1/8*U0*u1*u2*x21 + 16*U0*u2*x21 := by linear_combination eX25 + (X24)*h72 + (-1/8*u1*u2 + 16*u2)*h73
          have h75 : (2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21 = 1 := by linear_combination (rcp_rel ex21 h38.ne') + (-x21)*h23
          have h78 : (0:ℝ) ≤ 16 - 1/8*u1 := by linear_combination 1/8*h4
          have h79 : (0:ℝ) ≤ 16*U0 - 1/8*U0*u1 - 16*u0 + 1/8*u0*u1 := by linear_combination (mul_nonneg h46 h78)
          have h80 : (0:ℝ) ≤ -1/8*U0*u1*u2 + 16*U0*u2 + 1/8*u0*u1*u2 - 16*u0*u2 := by linear_combination (mul_nonneg h5 h79)
          have h81 : (0:ℝ) ≤ -1/8*U0*u1*u2*x21 + 16*U0*u2*x21 + 1/8*u0*u1*u2*x21 - 16*u0*u2*x21 := nonneg_of_mul (pow_pos h19 1) (by linear_combination h80 + (-((-1/8*U0*u1*u2 + 16*U0*u2 + 1/8*u0*u1*u2 - 16*u0*u2)*(2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))^(0:ℕ)*(((2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21)^(0:ℕ))))*h75)
          have h82 : x25 ≤ X25 := by linear_combination h81 + h71 - h74
          exact h82
        · have h0 : (0:ℝ) ≤ u0 := by linear_combination g0 - ex5
          have h2 : (0:ℝ) ≤ u1 := by linear_combination c2 - ex5
          have h4 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
          have h7 : x8 = 1/128*u1 := by linear_combination ex8 + (x7)*(max_yes ex6 c2) + (u1)*ex7
          have h8 : x9 = 1 - 1/128*u1 := by linear_combination ex9 + ex4 - h7
          have h9 : (0:ℝ) ≤ 1 - 1/128*u1 := by linear_combination 1/128*h4
          have h10 : x5 ≤ x9 := by linear_combination h9 + ex5 - h8
          have h11 : x10 = 1 - 1/128*u1 := by linear_combination (max_yes ex10 h10) + h8
          have h12 : (0:ℝ) ≤ 1/128*u1 := by linear_combination 1/128*h2
          have h13 : x10 ≤ x4 := by linear_combination h12 + h11 - ex4
          have h14 : x11 = 1 - 1/128*u1 := by linear_combination (min_no ex11 h13) + h11
          have h15 : x13 = 16 - 1/8*u1 := by linear_combination ex13 + (x12)*h14 + (1 - 1/128*u1)*ex12
          have h16 : x14 = 1/8 - 1/1024*u1 := by linear_combination ex14 + (x13)*ex7 + (1/128)*h15
          have h17 : x15 = 1/8 + 1023/1024*u1 := by linear_combination ex15 + (max_yes ex6 c2) + h16
          have h18 : x16 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex16 + (x15)*h15 + (16 - 1/8*u1)*h17
          have h19 : (0:ℝ) < 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination 895/8192*h2 + 1023/8192*(mul_nonneg h2 h4)
          have h20 : x5 < x16 := by linear_combination h19 + ex5 - h18
          have h21 : x17 = 1 := by linear_combination (ex17a h20) + ex4
          have h22 : x18 = 0 := by linear_combination ex18 + ex4 - h21
          have h23 : x19 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination ex19 + h18 + h22
          have h25 : (0:ℝ) ≤ x6 := by linear_combination h2 - (max_yes ex6 c2)
          have h26 : (0:ℝ) < 1 - 1/128*u1 := by linear_combination 1/128*h4
          have h27 : (0:ℝ) < x9 := by linear_combination h26 - h8
          have h28 : (0:ℝ) < x10 := by linear_combination h27 - (max_yes ex10 h10)
          have h29 : (0:ℝ) < x11 := by linear_combination h28 - (min_no ex11 h13)
          have h30 : (0:ℝ) < x12 := by linear_combination -ex12
          have h31 : (0:ℝ) < x13 := by linear_combination (mul_pos h29 h30) - ex13
          have h32 : (0:ℝ) < x7 := by linear_combination -ex7
          have h33 : (0:ℝ) < x14 := by linear_combination (mul_pos h32 h31) - ex14
          have h34 : (0:ℝ) < x15 := by linear_combination h25 + h33 - ex15
          have h35 : (0:ℝ) < x16 := by linear_combination (mul_pos h31 h34) - ex16
          have h36 : (0:ℝ) ≤ 0 := by norm_num
          have h37 : (0:ℝ) ≤ x18 := by linear_combination h36 - h22
          have h38 : (0:ℝ) < x19 := by linear_combination h35 + h37 - ex19
          have h39 : (0:ℝ) < x21 := rcp_pos ex21 h38
          have h40 : (2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21 = 1 := by linear_combination (rcp_rel ex21 h38.ne') + (-x21)*h23
          have h41 : (0:ℝ) ≤ u0*x21 := by linear_combination (mul_nonneg h0 h39.le)
          have h42 : x5 ≤ x22 := by linear_combination h41 + ex5 - ex22
          have h43 : x23 = u0*x21 := by linear_combination (max_yes ex23 h42) + ex22
          have h44 : (0:ℝ) ≤ -1 + u0*x21 := by linear_combination c3 - ex4 + h43
          have h45 : (0:ℝ) ≤ -2 + u0 - 511/32*u1 + 1023/8192*u1^(2:ℕ) := by linear_combination (mul_nonneg (pow_pos h19 1).le h44) + ((u0)*(2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))^(0:ℕ)*(((2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21)^(0:ℕ)))*h40
          have h46 : (0:ℝ) ≤ U0 := by linear_combination G0 - eX5
          have h48 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
          have h49 : X6 = u1 := by linear_combination (max_yes eX6 c0) + eU1
          have h50 : X8 = 1/128*u1 := by linear_combination eX8 + (X7)*h49 + (u1)*eX7
          have h51 : X9 = 1 - 1/128*u1 := by linear_combination eX9 + eX4 - h50
          have h52 : X5 ≤ X9 := by linear_combination h9 + eX5 - h51
          have h53 : X10 = 1 - 1/128*u1 := by linear_combination (max_yes eX10 h52) + h51
          have h54 : X10 ≤ X4 := by linear_combination h12 + h53 - eX4
          have h55 : X11 = 1 - 1/128*u1 := by linear_combination (min_no eX11 h54) + h53
          have h56 : X13 = 16 - 1/8*u1 := by linear_combination eX13 + (X12)*h55 + (1 - 1/128*u1)*eX12
          have h57 : X14 = 1/8 - 1/1024*u1 := by linear_combination eX14 + (X13)*eX7 + (1/128)*h56
          have h58 : X15 = 1/8 + 1023/1024*u1 := by linear_combination eX15 + h49 + h57
          have h59 : X16 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination eX16 + (X15)*h56 + (16 - 1/8*u1)*h58
          have h60 : X5 < X16 := by linear_combination h19 + eX5 - h59
          have h61 : X17 = 1 := by linear_combination (eX17a h60) + eX4
          have h62 : X18 = 0 := by linear_combination eX18 + eX4 - h61
          have h63 : X19 = 2 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination eX19 + h59 + h62
          have h64 : X19 = x19 := by linear_combination h63 - h23
          have h65 : X21 = x21 := eX21.trans ((congrArg Inv.inv h64).trans ex21.symm)
          have h66 : X22 = U0*x21 := by linear_combination eX22 + (U0)*h65
          have h67 : (0:ℝ) ≤ U0*x21 := by linear_combination (mul_nonneg h46 h39.le)
          have h68 : X5 ≤ X22 := by linear_combination h67 + eX5 - h66
          have h69 : X23 = U0*x21 := by linear_combination (max_yes eX23 h68) + h66
          have h70 : (0:ℝ) < 1 - U0*x21 := by linear_combination c1 - h69 + eX4
          have h71 : (0:ℝ) < 2 - U0 + 511/32*u1 - 1023/8192*u1^(2:ℕ) := by linear_combination (mul_pos (pow_pos h19 1) h70) + ((-U0)*(2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))^(0:ℕ)*(((2 + 511/32*u1 - 1023/8192*u1^(2:ℕ))*x21)^(0:ℕ)))*h40
          exact (lt_irrefl (0:ℝ) (by linear_combination h45 + h48 + h71)).elim
    · rcases lt_or_ge u1 x5 with c2 | c2
      · have h2 : (0:ℝ) < -u1 := by linear_combination c2 + ex5
        have h33 : (0:ℝ) ≤ u1 := by linear_combination c0 - eX5 + eU1
        exact (lt_irrefl (0:ℝ) (by linear_combination h2 + h33)).elim
      · have h2 : (0:ℝ) ≤ u1 := by linear_combination c2 - ex5
        have h4 : (0:ℝ) ≤ 127 - u1 := by linear_combination g3 + ex28
        have h5 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex5
        have h7 : x8 = 1/128*u1 := by linear_combination ex8 + (x7)*(max_yes ex6 c2) + (u1)*ex7
        have h8 : x9 = 1 - 1/128*u1 := by linear_combination ex9 + ex4 - h7
        have h9 : (0:ℝ) ≤ 1 - 1/128*u1 := by linear_combination 1/128*h4
        have h10 : x5 ≤ x9 := by linear_combination h9 + ex5 - h8
        have h11 : x10 = 1 - 1/128*u1 := by linear_combination (max_yes ex10 h10) + h8
        have h12 : (0:ℝ) ≤ 1/128*u1 := by linear_combination 1/128*h2
        have h13 : x10 ≤ x4 := by linear_combination h12 + h11 - ex4
        have h14 : x11 = 1 - 1/128*u1 := by linear_combination (min_no ex11 h13) + h11
        have h15 : x13 = 16 - 1/8*u1 := by linear_combination ex13 + (x12)*h14 + (1 - 1/128*u1)*ex12
        have h45 : X6 = u1 := by linear_combination (max_yes eX6 c0) + eU1
        have h46 : X8 = 1/128*u1 := by linear_combination eX8 + (X7)*h45 + (u1)*eX7
        have h47 : X9 = 1 - 1/128*u1 := by linear_combination eX9 + eX4 - h46
        have h48 : X5 ≤ X9 := by linear_combination h9 + eX5 - h47
        have h49 : X10 = 1 - 1/128*u1 := by linear_combination (max_yes eX10 h48) + h47
        have h50 : X10 ≤ X4 := by linear_combination h12 + h49 - eX4
        have h51 : X11 = 1 - 1/128*u1 := by linear_combination (min_no eX11 h50) + h49
        have h52 : X13 = 16 - 1/8*u1 := by linear_combination eX13 + (X12)*h51 + (1 - 1/128*u1)*eX12
        have h67 : x20 = -1/8*u1*u2 + 16*u2 := by linear_combination ex20 + (u2)*h15
        have h70 : (0:ℝ) ≤ 1 - x24 := by linear_combination (ex24.trans_le (min_le_right _ _)) + ex4
        have h71 : x25 = -1/8*u1*u2*x24 + 16*u2*x24 := by linear_combination ex25 + (x24)*h67
        have h72 : X20 = -1/8*u1*u2 + 16*u2 := by linear_combination eX20 + (X13)*eU2 + (u2)*h52
        have h73 : X24 = 1 := by linear_combination (min_yes eX24 c1) + eX4
        have h74 : X25 = -1/8*u1*u2 + 16*u2 := by linear_combination eX25 + (X24)*h72 + (-1/8*u1*u2 + 16*u2)*h73
        have h78 : (0:ℝ) ≤ 16 - 1/8*u1 := by linear_combination 1/8*h4
        have h79 : (0:ℝ) ≤ 16 - 1/8*u1 + 1/8*u1*x24 - 16*x24 := by linear_combination (mul_nonneg h70 h78)
        have h80 : (0:ℝ) ≤ -1/8*u1*u2 + 1/8*u1*u2*x24 + 16*u2 - 16*u2*x24 := by linear_combination (mul_nonneg h5 h79)
        have h81 : x25 ≤ X25 := by linear_combination h80 + h71 - h74
        exact h81

/-- command is nondecreasing in available power -/
def Fact8 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n 0) ≤ (n' 0)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact8 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact8
  intro hs hu le
  exact core8 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (Graph.row wf s u 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 5 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 6 (.bin .max 2 5) rfl rfl) (Graph.row wf s u 3 7 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 4 8 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 5 9 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 6 10 (.bin .max 9 5) rfl rfl) (Graph.row wf s u 7 11 (.bin .min 10 4) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 9 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 7 13) rfl rfl) (Graph.row wf s u 11 15 (.bin .add 6 14) rfl rfl) (Graph.row wf s u 12 16 (.bin .mul 13 15) rfl rfl) (fun h => ite_yes (Graph.row wf s u 13 17 (.ite .gt 16 5 4 5) rfl rfl) h) (Graph.row wf s u 14 18 (.bin .sub 4 17) rfl rfl) (Graph.row wf s u 15 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s u 16 20 (.bin .mul 3 13) rfl rfl) (Graph.row wf s u 17 21 (.una .rcp 19) rfl rfl) (Graph.row wf s u 18 22 (.bin .mul 1 21) rfl rfl) (Graph.row wf s u 19 23 (.bin .max 22 5) rfl rfl) (Graph.row wf s u 20 24 (.bin .min 23 4) rfl rfl) (Graph.row wf s u 21 25 (.bin .mul 20 24) rfl rfl) (Graph.row wf s u 24 28 (.lit 0x405fc00000000000 (127) 1) rfl rfl) (h.get 0 ⟨.ge, 1, 5⟩ rfl) (h.get 3 ⟨.le, 2, 28⟩ rfl) (h.get 4 ⟨.ge, 3, 5⟩ rfl) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) (Graph.row wf s' u' 0 4 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s' u' 1 5 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s' u' 2 6 (.bin .max 2 5) rfl rfl) (Graph.row wf s' u' 3 7 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s' u' 4 8 (.bin .mul 6 7) rfl rfl) (Graph.row wf s' u' 5 9 (.bin .sub 4 8) rfl rfl) (Graph.row wf s' u' 6 10 (.bin .max 9 5) rfl rfl) (Graph.row wf s' u' 7 11 (.bin .min 10 4) rfl rfl) (Graph.row wf s' u' 8 12 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s' u' 9 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s' u' 10 14 (.bin .mul 7 13) rfl rfl) (Graph.row wf s' u' 11 15 (.bin .add 6 14) rfl rfl) (Graph.row wf s' u' 12 16 (.bin .mul 13 15) rfl rfl) (fun h => ite_yes (Graph.row wf s' u' 13 17 (.ite .gt 16 5 4 5) rfl rfl) h) (Graph.row wf s' u' 14 18 (.bin .sub 4 17) rfl rfl) (Graph.row wf s' u' 15 19 (.bin .add 16 18) rfl rfl) (Graph.row wf s' u' 16 20 (.bin .mul 3 13) rfl rfl) (Graph.row wf s' u' 17 21 (.una .rcp 19) rfl rfl) (Graph.row wf s' u' 18 22 (.bin .mul 1 21) rfl rfl) (Graph.row wf s' u' 19 23 (.bin .max 22 5) rfl rfl) (Graph.row wf s' u' 20 24 (.bin .min 23 4) rfl rfl) (Graph.row wf s' u' 21 25 (.bin .mul 20 24) rfl rfl) (h'.get 0 ⟨.ge, 1, 5⟩ rfl) ((Graph.input wf s u 0 1 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 1 rfl rfl).symm))

theorem core9 (u1 U1 y0 y1 y2 y3 y4 y5 Y0 Y1 Y2 Y3 Y4 Y5 : ℝ)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (max u1 y0))
    (ey2 : y2 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ey4 : y4 = (y1 * y3))
    (ey5 : y5 = (y2 - y4))
    (eY0 : Y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eY1 : Y1 = (max U1 Y0))
    (eY2 : Y2 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (eY3 : Y3 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (eY4 : Y4 = (Y1 * Y3))
    (eY5 : Y5 = (Y2 - Y4))
    (hl : u1 ≤ U1)
    : Y5 ≤ y5 := by
  rcases lt_or_ge U1 Y0 with c0 | c0
  · rcases lt_or_ge u1 y0 with c1 | c1
    · have h7 : Y1 = 0 := by linear_combination (max_no eY1 c0.le) + eY0
      have h8 : Y4 = 0 := by linear_combination eY4 + (Y3)*h7 + (0)*eY3
      have h9 : Y5 = 16 := by linear_combination eY5 + eY2 - h8
      have h10 : y1 = 0 := by linear_combination (max_no ey1 c1.le) + ey0
      have h11 : y4 = 0 := by linear_combination ey4 + (y3)*h10 + (0)*ey3
      have h12 : y5 = 16 := by linear_combination ey5 + ey2 - h11
      have h13 : (0:ℝ) ≤ 0 := by norm_num
      have h14 : Y5 ≤ y5 := by linear_combination h13 + h9 - h12
      exact h14
    · have h0 : (0:ℝ) ≤ u1 := by linear_combination c1 - ey0
      have h3 : (0:ℝ) < -U1 := by linear_combination c0 + eY0
      have h6 : (0:ℝ) ≤ U1 - u1 := by linear_combination hl
      exact (lt_irrefl (0:ℝ) (by linear_combination h0 + h3 + h6)).elim
  · rcases lt_or_ge u1 y0 with c1 | c1
    · have h3 : (0:ℝ) ≤ U1 := by linear_combination c0 - eY0
      have h7 : Y4 = 1/8*U1 := by linear_combination eY4 + (Y3)*(max_yes eY1 c0) + (U1)*eY3
      have h8 : Y5 = 16 - 1/8*U1 := by linear_combination eY5 + eY2 - h7
      have h9 : y1 = 0 := by linear_combination (max_no ey1 c1.le) + ey0
      have h10 : y4 = 0 := by linear_combination ey4 + (y3)*h9 + (0)*ey3
      have h11 : y5 = 16 := by linear_combination ey5 + ey2 - h10
      have h12 : (0:ℝ) ≤ 1/8*U1 := by linear_combination 1/8*h3
      have h13 : Y5 ≤ y5 := by linear_combination h12 + h8 - h11
      exact h13
    · have h6 : (0:ℝ) ≤ U1 - u1 := by linear_combination hl
      have h7 : Y4 = 1/8*U1 := by linear_combination eY4 + (Y3)*(max_yes eY1 c0) + (U1)*eY3
      have h8 : Y5 = 16 - 1/8*U1 := by linear_combination eY5 + eY2 - h7
      have h9 : y4 = 1/8*u1 := by linear_combination ey4 + (y3)*(max_yes ey1 c1) + (u1)*ey3
      have h10 : y5 = 16 - 1/8*u1 := by linear_combination ey5 + ey2 - h9
      have h11 : (0:ℝ) ≤ 1/8*U1 - 1/8*u1 := by linear_combination 1/8*h6
      have h12 : Y5 ≤ y5 := by linear_combination h11 + h8 - h10
      exact h12

/-- preliminary request is nonincreasing in speed -/
def Fact9 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 1 → u' i = u i) → u 1 ≤ u' 1 → ((16:ℝ) - ((max (u' 1) (0:ℝ)) * (1/8:ℝ))) ≤ ((16:ℝ) - ((max (u 1) (0:ℝ)) * (1/8:ℝ)))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact9 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact9
  intro hs hu le
  rw [← (Graph.input wf s' u' 1 2 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core9 (g.valR s u 2) (g.valR s' u' 2) (0:ℝ) _ (16:ℝ) (1/8:ℝ) _ _ (0:ℝ) _ (16:ℝ) (1/8:ℝ) _ _ (by norm_num) rfl (by norm_num) (by norm_num) rfl rfl (by norm_num) rfl (by norm_num) (by norm_num) rfl rfl ((Graph.input wf s u 1 2 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 1 2 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact8 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact9 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fun _ _ h' => fact8 h h', fun _ _ h' => fact9 h h'⟩

def gPlan : Near.Plan := (.cut [.fwd 4 25] (6) (40564819207303340847894502572032) (.cut [.back 6, .fwd 8 4, .fwd 13 4, .fwd 19 7] (16) (81129638414606681695789005144064) (.leaf [.back 16, .back 15, .back 6, .fwd 8 4, .fwd 13 4, .fwd 19 7]) (.leaf [.back 16, .back 15, .fwd 8 4, .fwd 13 2, .fwd 16 1, .fwd 19 7])) (.cut [.fwd 8 4, .fwd 13 4, .fwd 19 7] (13) (1267650600228229401496703205376) (.cut [.back 13, .fwd 14 1, .fwd 16 1, .fwd 19 3, .fwd 25 1] (16) (20282409603651670423947251286016) (.leaf [.back 16, .back 13, .fwd 14 1, .fwd 19 3, .fwd 25 1]) (.leaf [.back 16, .back 13, .back 11, .fwd 14 1, .fwd 19 1, .fwd 21 5])) (.cut [.back 13, .back 11, .fwd 14 1, .fwd 16 1, .fwd 19 1, .fwd 21 5] (16) (162259276829213363391578010288128) (.leaf [.back 16, .back 13, .fwd 14 1, .fwd 19 3, .fwd 25 1]) (.cut [.back 16, .back 13, .back 11, .fwd 14 1, .fwd 19 1, .fwd 21 5] (13) (10141204801825835211973625643008) (.leaf [.back 13, .fwd 14 1, .fwd 16 1, .fwd 19 3, .fwd 25 1]) (.leaf [.back 13, .back 11, .fwd 14 3, .fwd 19 1, .fwd 21 5])))))
def gStep : StepCert := ⟨100, gPlan, [(0, 664055, 64)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0)], [(13, 812479, 59)], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(664055, 64)], [], 1, [(664055, 64)], []⟩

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
def stepSource : Source := ⟨1, 0, 3, [
    .act 0,
    .act 1,
    .act 2,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 1 4,
    .lit 0x3f80000000000000 (1) 128,
    .bin .mul 5 6,
    .bin .sub 3 7,
    .bin .max 8 4,
    .bin .min 9 3,
    .lit 0x4030000000000000 (16) 1,
    .bin .mul 10 11,
    .bin .mul 6 12,
    .bin .add 5 13,
    .bin .mul 12 14,
    .ite .gt 15 4 3 4,
    .bin .sub 3 16,
    .bin .add 15 17,
    .bin .mul 2 12,
    .una .rcp 18,
    .bin .mul 0 20,
    .bin .max 21 4,
    .bin .min 22 3,
    .bin .mul 19 23,
    .lit 0x40b0000000000000 (4096) 1,
    .lit 0xc060000000000000 (-128) 1,
    .lit 0x405fc00000000000 (127) 1],
  [24], [⟨.ge, 0, 4⟩, ⟨.le, 0, 25⟩, ⟨.ge, 1, 26⟩, ⟨.le, 1, 27⟩, ⟨.ge, 2, 4⟩, ⟨.le, 2, 3⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
