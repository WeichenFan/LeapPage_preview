import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 3, [
    .bin .mul 1 3,
    .bin .add 2 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 5 6,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 5 8,
    .ite .gt 7 8 6 9,
    .bin .mul 1 10,
    .bin .add 0 11,
    .bin .sub 10 2,
    .bin .mul 13 13,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 14 15,
    .una .rcp 3,
    .bin .mul 16 17,
    .bin .sub 12 18,
    .lit 0x4024000000000000 (10) 1,
    .lit 0x4000000000000000 (2) 1],
  [19], [⟨.ge, 0, 8⟩, ⟨.le, 0, 20⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 21⟩, ⟨.ge, 2, 8⟩, ⟨.le, 2, 6⟩, ⟨.ge, 3, 6⟩, ⟨.le, 3, 21⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 70, 27, [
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
    .ldF 69 7 0,
    .cvta 10 2,
    .madw 12 1 24 10,
    .ldF 8 12 0,
    .ldF 9 12 8,
    .ldF 10 12 16,
    .bin .mul 11 8 10,
    .bin .add 14 9 11,
    .immF 54 4607182418800017408,
    .bin .sub 17 14 54,
    .immF 50 0,
    .bin .max 20 14 50,
    .sel .gt 23 17 50 54 20,
    .bin .mul 28 8 23,
    .bin .sub 31 23 9,
    .bin .mul 34 31 31,
    .immF 39 4602678819172646912,
    .bin .mul 37 34 39,
    .una .rcp 40 10,
    .bin .mul 42 37 40,
    .bit .ge 15 8 50,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 56 4611686018427387904,
    .bit .le 19 8 56,
    .and32 20 16 19,
    .bit .ge 23 9 50,
    .and32 24 20 23,
    .bit .le 27 9 54,
    .and32 28 24 27,
    .bit .ge 31 10 54,
    .and32 32 28 31,
    .bit .le 35 10 56,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0,
    .movF 68 69], .next⟩,
  ⟨some 3, true, [
    .and32 42 58 36,
    .bin .add 57 68 28,
    .bin .sub 69 57 42,
    .immF 64 0,
    .bit .ge 45 68 64,
    .and32 46 42 45,
    .immF 66 4621819117588971520,
    .bit .le 49 68 66,
    .and32 58 46 49,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 68 69], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 17 3,
    .madw 19 1 8 17,
    .cvta 21 4,
    .madw 23 1 4 21,
    .stF 19 0 69,
    .st32 23 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 0, 7, 0, 9, 10, 11, 13, 14, 0, 16, 17, 18, 2, 0, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0],
  [0, 0, 0],
  [0, 12, 19, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(68, (.val 0)), (28, (.val 11)), (42, (.val 18))], [(58, (.flg true 0)), (36, (.flg false 252)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(69, (.val 0))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 : ℝ)
    (ex4 : x4 = (u0 * u2))
    (ex5 : x5 = (u1 + x4))
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (x5 - x6))
    (ex8 : x8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (max x5 x8))
    (ex10a : x8 < x7 → x10 = x6)
    (ex10b : x7 ≤ x8 → x10 = x9)
    (ex11 : x11 = (u0 * x10))
    (ex12 : x12 = (s0 + x11))
    (ex13 : x13 = (x10 - u1))
    (ex14 : x14 = (x13 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = u2⁻¹)
    (ex18 : x18 = (x16 * x17))
    (ex19 : x19 = (x12 - x18))
    (g2 : x8 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x8 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x6 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x19 - s0))
    (ey1 : y1 = (u0 * u2))
    (ey2 : y2 = (u1 + y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y2 - y3))
    (ey5 : y5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (max y2 y5))
    (ey7a : y5 < y4 → y7 = y3)
    (ey7b : y4 ≤ y5 → y7 = y6)
    (ey8 : y8 = (u0 * y7))
    (ey9 : y9 = (y7 - u1))
    (ey10 : y10 = (y9 * y9))
    (ey11 : y11 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey12 : y12 = (y10 * y11))
    (ey13 : y13 = u2⁻¹)
    (ey14 : y14 = (y12 * y13))
    (ey15 : y15 = (y8 - y14))
    : y0 = y15 := by
  rcases lt_or_ge y5 y4 with c0 | c0
  · rcases lt_or_ge x8 x7 with c1 | c1
    · have h16 : x10 = 1 := by linear_combination (ex10a c1) + ex6
      have h17 : x11 = u0 := by linear_combination ex11 + (u0)*h16
      have h18 : x12 = s0 + u0 := by linear_combination ex12 + h17
      have h19 : x13 = 1 - u1 := by linear_combination ex13 + h16
      have h20 : x14 = 1 - 2*u1 + u1^(2:ℕ) := by linear_combination ex14 + (x13)*h19 + (1 - u1)*h19
      have h21 : x16 = 1/2 - u1 + 1/2*u1^(2:ℕ) := by linear_combination ex16 + (x15)*h20 + (1 - 2*u1 + u1^(2:ℕ))*ex15
      have h22 : x18 = -u1*x17 + 1/2*u1^(2:ℕ)*x17 + 1/2*x17 := by linear_combination ex18 + (x17)*h21
      have h23 : x19 = s0 + u0 + u1*x17 - 1/2*u1^(2:ℕ)*x17 - 1/2*x17 := by linear_combination ex19 + h18 - h22
      have h24 : y0 = u0 + u1*x17 - 1/2*u1^(2:ℕ)*x17 - 1/2*x17 := by linear_combination ey0 + h23
      have h25 : y7 = 1 := by linear_combination (ey7a c0) + ey3
      have h26 : y8 = u0 := by linear_combination ey8 + (u0)*h25
      have h27 : y9 = 1 - u1 := by linear_combination ey9 + h25
      have h28 : y10 = 1 - 2*u1 + u1^(2:ℕ) := by linear_combination ey10 + (y9)*h27 + (1 - u1)*h27
      have h29 : y12 = 1/2 - u1 + 1/2*u1^(2:ℕ) := by linear_combination ey12 + (y11)*h28 + (1 - 2*u1 + u1^(2:ℕ))*ey11
      have h30 : y13 = x17 := ey13.trans ((congrArg Inv.inv (rfl : u2 = u2)).trans ex17.symm)
      have h31 : y14 = -u1*x17 + 1/2*u1^(2:ℕ)*x17 + 1/2*x17 := by linear_combination ey14 + (y13)*h29 + (1/2 - u1 + 1/2*u1^(2:ℕ))*h30
      have h32 : y15 = u0 + u1*x17 - 1/2*u1^(2:ℕ)*x17 - 1/2*x17 := by linear_combination ey15 + h26 - h31
      have h33 : y0 = y15 := by linear_combination h24 - h32
      exact h33
    · have h8 : x5 = u0*u2 + u1 := by linear_combination ex5 + ex4
      have h9 : x7 = -1 + u0*u2 + u1 := by linear_combination ex7 + h8 - ex6
      have h10 : (0:ℝ) ≤ 1 - u0*u2 - u1 := by linear_combination c1 - h9 + ex8
      have h14 : y2 = u0*u2 + u1 := by linear_combination ey2 + ey1
      have h15 : y4 = -1 + u0*u2 + u1 := by linear_combination ey4 + h14 - ey3
      have h16 : (0:ℝ) < -1 + u0*u2 + u1 := by linear_combination c0 - ey5 + h15
      exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h16)).elim
  · rcases lt_or_ge x8 x7 with c1 | c1
    · have h8 : x5 = u0*u2 + u1 := by linear_combination ex5 + ex4
      have h9 : x7 = -1 + u0*u2 + u1 := by linear_combination ex7 + h8 - ex6
      have h10 : (0:ℝ) < -1 + u0*u2 + u1 := by linear_combination c1 - ex8 + h9
      have h14 : y2 = u0*u2 + u1 := by linear_combination ey2 + ey1
      have h15 : y4 = -1 + u0*u2 + u1 := by linear_combination ey4 + h14 - ey3
      have h16 : (0:ℝ) ≤ 1 - u0*u2 - u1 := by linear_combination c0 - h15 + ey5
      exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h16)).elim
    · have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex8
      have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex8
      have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex6
      have h8 : x5 = u0*u2 + u1 := by linear_combination ex5 + ex4
      have h11 : (0:ℝ) < u2 := by linear_combination h6
      have h12 : (0:ℝ) ≤ u0*u2 + u1 := by linear_combination h4 + (mul_nonneg h2 h11.le)
      have h13 : x8 ≤ x5 := by linear_combination h12 + ex8 - h8
      have h14 : y2 = u0*u2 + u1 := by linear_combination ey2 + ey1
      have h16 : y5 ≤ y2 := by linear_combination h12 + ey5 - h14
      have h17 : x9 = u0*u2 + u1 := by linear_combination (max_yes ex9 h13) + h8
      have h18 : x10 = u0*u2 + u1 := by linear_combination (ex10b c1) + h17
      have h19 : x11 = u0*u1 + u0^(2:ℕ)*u2 := by linear_combination ex11 + (u0)*h18
      have h20 : x12 = s0 + u0*u1 + u0^(2:ℕ)*u2 := by linear_combination ex12 + h19
      have h21 : x13 = u0*u2 := by linear_combination ex13 + h18
      have h22 : x14 = u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex14 + (x13)*h21 + (u0*u2)*h21
      have h23 : x16 = 1/2*u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex16 + (x15)*h22 + (u0^(2:ℕ)*u2^(2:ℕ))*ex15
      have h24 : x18 = 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination ex18 + (x17)*h23
      have h25 : x19 = s0 + u0*u1 + u0^(2:ℕ)*u2 - 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination ex19 + h20 - h24
      have h26 : y0 = u0*u1 + u0^(2:ℕ)*u2 - 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination ey0 + h25
      have h27 : y6 = u0*u2 + u1 := by linear_combination (max_yes ey6 h16) + h14
      have h28 : y7 = u0*u2 + u1 := by linear_combination (ey7b c0) + h27
      have h29 : y8 = u0*u1 + u0^(2:ℕ)*u2 := by linear_combination ey8 + (u0)*h28
      have h30 : y9 = u0*u2 := by linear_combination ey9 + h28
      have h31 : y10 = u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey10 + (y9)*h30 + (u0*u2)*h30
      have h32 : y12 = 1/2*u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ey12 + (y11)*h31 + (u0^(2:ℕ)*u2^(2:ℕ))*ey11
      have h33 : y13 = x17 := ey13.trans ((congrArg Inv.inv (rfl : u2 = u2)).trans ex17.symm)
      have h34 : y14 = 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination ey14 + (y13)*h32 + (1/2*u0^(2:ℕ)*u2^(2:ℕ))*h33
      have h35 : y15 = u0*u1 + u0^(2:ℕ)*u2 - 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination ey15 + h29 - h34
      have h36 : y0 = y15 := by linear_combination h26 - h35
      exact h36

/-- objective residual -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) = (((u 0) * (if (0:ℝ) < (((u 1) + ((u 0) * (u 2))) - (1:ℝ)) then (1:ℝ) else (max ((u 1) + ((u 0) * (u 2))) (0:ℝ)))) - (((((if (0:ℝ) < (((u 1) + ((u 0) * (u 2))) - (1:ℝ)) then (1:ℝ) else (max ((u 1) + ((u 0) * (u 2))) (0:ℝ))) - (u 1)) * ((if (0:ℝ) < (((u 1) + ((u 0) * (u 2))) - (1:ℝ)) then (1:ℝ) else (max ((u 1) + ((u 0) * (u 2))) (0:ℝ))) - (u 1))) * (1/2:ℝ)) * (u 2)⁻¹))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) _ _ _ (1:ℝ) _ (0:ℝ) _ (if (0:ℝ) < (((g.valR s u 2) + ((g.valR s u 1) * (g.valR s u 3))) - (1:ℝ)) then (1:ℝ) else (max ((g.valR s u 2) + ((g.valR s u 1) * (g.valR s u 3))) (0:ℝ))) _ _ _ (1/2:ℝ) _ _ _ _ (Graph.row wf s u 0 4 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 2 4) rfl rfl) (Graph.row wf s u 2 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 7 (.bin .sub 5 6) rfl rfl) (Graph.row wf s u 4 8 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 9 (.bin .max 5 8) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 10 (.ite .gt 7 8 6 9) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 10 (.ite .gt 7 8 6 9) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 11 (.bin .mul 1 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 9 13 (.bin .sub 10 2) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 13 13) rfl rfl) (Graph.row wf s u 11 15 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 13 17 (.una .rcp 3) rfl rfl) (Graph.row wf s u 14 18 (.bin .mul 16 17) rfl rfl) (Graph.row wf s u 15 19 (.bin .sub 12 18) rfl rfl) (h.get 2 ⟨.ge, 1, 8⟩ rfl) (h.get 4 ⟨.ge, 2, 8⟩ rfl) (h.get 6 ⟨.ge, 3, 6⟩ rfl) rfl rfl rfl (by norm_num) rfl (by norm_num) rfl (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core1 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 : ℝ)
    (ex4 : x4 = (u0 * u2))
    (ex5 : x5 = (u1 + x4))
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (x5 - x6))
    (ex8 : x8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (max x5 x8))
    (ex10a : x8 < x7 → x10 = x6)
    (ex10b : x7 ≤ x8 → x10 = x9)
    (ex11 : x11 = (u0 * x10))
    (ex12 : x12 = (s0 + x11))
    (ex13 : x13 = (x10 - u1))
    (ex14 : x14 = (x13 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = u2⁻¹)
    (ex18 : x18 = (x16 * x17))
    (ex19 : x19 = (x12 - x18))
    (g2 : x8 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x8 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x6 + ((0:ℕ):ℝ)/2^0)
    (g6 : x6 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    : s0 ≤ x19 := by
  rcases lt_or_ge x8 x7 with c0 | c0
  · have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex8
    have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex8
    have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex6
    have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex6
    have h8 : x5 = u0*u2 + u1 := by linear_combination ex5 + ex4
    have h9 : x7 = -1 + u0*u2 + u1 := by linear_combination ex7 + h8 - ex6
    have h10 : (0:ℝ) < -1 + u0*u2 + u1 := by linear_combination c0 - ex8 + h9
    have h13 : x10 = 1 := by linear_combination (ex10a c0) + ex6
    have h14 : x11 = u0 := by linear_combination ex11 + (u0)*h13
    have h15 : x12 = s0 + u0 := by linear_combination ex12 + h14
    have h16 : x13 = 1 - u1 := by linear_combination ex13 + h13
    have h17 : x14 = 1 - 2*u1 + u1^(2:ℕ) := by linear_combination ex14 + (x13)*h16 + (1 - u1)*h16
    have h18 : x16 = 1/2 - u1 + 1/2*u1^(2:ℕ) := by linear_combination ex16 + (x15)*h17 + (1 - 2*u1 + u1^(2:ℕ))*ex15
    have h19 : x18 = -u1*x17 + 1/2*u1^(2:ℕ)*x17 + 1/2*x17 := by linear_combination ex18 + (x17)*h18
    have h20 : x19 = s0 + u0 + u1*x17 - 1/2*u1^(2:ℕ)*x17 - 1/2*x17 := by linear_combination ex19 + h15 - h19
    have h21 : (0:ℝ) < u2 := by linear_combination h6
    have h23 : (u2)*x17 = 1 := by linear_combination (rcp_rel ex17 h21.ne')
    have h24 : (0:ℝ) ≤ -1/2 + u0*u2 + u1 - 1/2*u1^(2:ℕ) := by linear_combination 1/2*h10 + 1/2*(mul_nonneg h2 h21.le) + 1/2*(mul_nonneg h4 h5)
    have h25 : (0:ℝ) ≤ u0 + u1*x17 - 1/2*u1^(2:ℕ)*x17 - 1/2*x17 := nonneg_of_mul (pow_pos h21 1) (by linear_combination h24 + (-((-1/2 + u1 - 1/2*u1^(2:ℕ))*(u2)^(0:ℕ)*(((u2)*x17)^(0:ℕ))))*h23)
    have h26 : s0 ≤ x19 := by linear_combination h25 - h20
    exact h26
  · have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex8
    have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex8
    have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex6
    have h8 : x5 = u0*u2 + u1 := by linear_combination ex5 + ex4
    have h11 : (0:ℝ) < u2 := by linear_combination h6
    have h12 : (0:ℝ) ≤ u0*u2 + u1 := by linear_combination h4 + (mul_nonneg h2 h11.le)
    have h13 : x8 ≤ x5 := by linear_combination h12 + ex8 - h8
    have h14 : x9 = u0*u2 + u1 := by linear_combination (max_yes ex9 h13) + h8
    have h15 : x10 = u0*u2 + u1 := by linear_combination (ex10b c0) + h14
    have h16 : x11 = u0*u1 + u0^(2:ℕ)*u2 := by linear_combination ex11 + (u0)*h15
    have h17 : x12 = s0 + u0*u1 + u0^(2:ℕ)*u2 := by linear_combination ex12 + h16
    have h18 : x13 = u0*u2 := by linear_combination ex13 + h15
    have h19 : x14 = u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex14 + (x13)*h18 + (u0*u2)*h18
    have h20 : x16 = 1/2*u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex16 + (x15)*h19 + (u0^(2:ℕ)*u2^(2:ℕ))*ex15
    have h21 : x18 = 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination ex18 + (x17)*h20
    have h22 : x19 = s0 + u0*u1 + u0^(2:ℕ)*u2 - 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination ex19 + h17 - h21
    have h24 : (u2)*x17 = 1 := by linear_combination (rcp_rel ex17 h11.ne')
    have h25 : (0:ℝ) ≤ u0*u1*u2 + 1/2*u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination (mul_nonneg (mul_nonneg h2 h4) h11.le) + 1/2*(mul_nonneg (sq_nonneg (u0^(1:ℕ))) (pow_pos h11 2).le)
    have h26 : (0:ℝ) ≤ u0*u1 + u0^(2:ℕ)*u2 - 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := nonneg_of_mul (pow_pos h11 1) (by linear_combination h25 + (-((-1/2*u0^(2:ℕ)*u2^(2:ℕ))*(u2)^(0:ℕ)*(((u2)*x17)^(0:ℕ))))*h24)
    have h27 : s0 ≤ x19 := by linear_combination h26 - h22
    exact h27

/-- objective does not decrease -/
def Fact1 (s u n : Nat → ℝ) : Prop := (s 0) ≤ (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (Graph.row wf s u 0 4 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 2 4) rfl rfl) (Graph.row wf s u 2 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 7 (.bin .sub 5 6) rfl rfl) (Graph.row wf s u 4 8 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 9 (.bin .max 5 8) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 10 (.ite .gt 7 8 6 9) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 10 (.ite .gt 7 8 6 9) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 11 (.bin .mul 1 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 9 13 (.bin .sub 10 2) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 13 13) rfl rfl) (Graph.row wf s u 11 15 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 13 17 (.una .rcp 3) rfl rfl) (Graph.row wf s u 14 18 (.bin .mul 16 17) rfl rfl) (Graph.row wf s u 15 19 (.bin .sub 12 18) rfl rfl) (h.get 2 ⟨.ge, 1, 8⟩ rfl) (h.get 4 ⟨.ge, 2, 8⟩ rfl) (h.get 5 ⟨.le, 2, 6⟩ rfl) (h.get 6 ⟨.ge, 3, 6⟩ rfl)

theorem core2 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 y0 : ℝ)
    (ex4 : x4 = (u0 * u2))
    (ex5 : x5 = (u1 + x4))
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (x5 - x6))
    (ex8 : x8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (max x5 x8))
    (ex10a : x8 < x7 → x10 = x6)
    (ex10b : x7 ≤ x8 → x10 = x9)
    (ex11 : x11 = (u0 * x10))
    (ex12 : x12 = (s0 + x11))
    (ex13 : x13 = (x10 - u1))
    (ex14 : x14 = (x13 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = u2⁻¹)
    (ex18 : x18 = (x16 * x17))
    (ex19 : x19 = (x12 - x18))
    (g2 : x8 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x8 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x6 + ((0:ℕ):ℝ)/2^0)
    (g6 : x6 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 + u0))
    : x19 ≤ y0 := by
  rcases lt_or_ge x8 x7 with c0 | c0
  · have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex6
    have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex6
    have h13 : x10 = 1 := by linear_combination (ex10a c0) + ex6
    have h14 : x11 = u0 := by linear_combination ex11 + (u0)*h13
    have h15 : x12 = s0 + u0 := by linear_combination ex12 + h14
    have h16 : x13 = 1 - u1 := by linear_combination ex13 + h13
    have h17 : x14 = 1 - 2*u1 + u1^(2:ℕ) := by linear_combination ex14 + (x13)*h16 + (1 - u1)*h16
    have h18 : x16 = 1/2 - u1 + 1/2*u1^(2:ℕ) := by linear_combination ex16 + (x15)*h17 + (1 - 2*u1 + u1^(2:ℕ))*ex15
    have h19 : x18 = -u1*x17 + 1/2*u1^(2:ℕ)*x17 + 1/2*x17 := by linear_combination ex18 + (x17)*h18
    have h20 : x19 = s0 + u0 + u1*x17 - 1/2*u1^(2:ℕ)*x17 - 1/2*x17 := by linear_combination ex19 + h15 - h19
    have h21 : (0:ℝ) < u2 := by linear_combination h6
    have h23 : (u2)*x17 = 1 := by linear_combination (rcp_rel ex17 h21.ne')
    have h24 : (0:ℝ) ≤ 1/2 - 1/2*u1 := by linear_combination 1/2*h5
    have h25 : (0:ℝ) ≤ 1/2 - u1 + 1/2*u1^(2:ℕ) := by linear_combination (mul_nonneg h5 h24)
    have h26 : (0:ℝ) ≤ -u1*x17 + 1/2*u1^(2:ℕ)*x17 + 1/2*x17 := nonneg_of_mul (pow_pos h21 1) (by linear_combination h25 + (-((1/2 - u1 + 1/2*u1^(2:ℕ))*(u2)^(0:ℕ)*(((u2)*x17)^(0:ℕ))))*h23)
    have h27 : x19 ≤ y0 := by linear_combination h26 + h20 - ey0
    exact h27
  · have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex8
    have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex8
    have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex6
    have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex6
    have h8 : x5 = u0*u2 + u1 := by linear_combination ex5 + ex4
    have h9 : x7 = -1 + u0*u2 + u1 := by linear_combination ex7 + h8 - ex6
    have h10 : (0:ℝ) ≤ 1 - u0*u2 - u1 := by linear_combination c0 - h9 + ex8
    have h11 : (0:ℝ) < u2 := by linear_combination h6
    have h12 : (0:ℝ) ≤ u0*u2 + u1 := by linear_combination h4 + (mul_nonneg h2 h11.le)
    have h13 : x8 ≤ x5 := by linear_combination h12 + ex8 - h8
    have h14 : x9 = u0*u2 + u1 := by linear_combination (max_yes ex9 h13) + h8
    have h15 : x10 = u0*u2 + u1 := by linear_combination (ex10b c0) + h14
    have h16 : x11 = u0*u1 + u0^(2:ℕ)*u2 := by linear_combination ex11 + (u0)*h15
    have h17 : x12 = s0 + u0*u1 + u0^(2:ℕ)*u2 := by linear_combination ex12 + h16
    have h18 : x13 = u0*u2 := by linear_combination ex13 + h15
    have h19 : x14 = u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex14 + (x13)*h18 + (u0*u2)*h18
    have h20 : x16 = 1/2*u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex16 + (x15)*h19 + (u0^(2:ℕ)*u2^(2:ℕ))*ex15
    have h21 : x18 = 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination ex18 + (x17)*h20
    have h22 : x19 = s0 + u0*u1 + u0^(2:ℕ)*u2 - 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination ex19 + h17 - h21
    have h23 : (u2)*x17 = 1 := by linear_combination (rcp_rel ex17 h11.ne')
    have h24 : (0:ℝ) ≤ 1 - 1/2*u0*u2 - u1 := by linear_combination 1/2*h5 + 1/2*h10
    have h25 : (0:ℝ) ≤ -u0*u1*u2 + u0*u2 - 1/2*u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination (mul_nonneg (mul_nonneg h2 h11.le) h24)
    have h26 : (0:ℝ) ≤ u0 - u0*u1 - u0^(2:ℕ)*u2 + 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := nonneg_of_mul (pow_pos h11 1) (by linear_combination h25 + (-((1/2*u0^(2:ℕ)*u2^(2:ℕ))*(u2)^(0:ℕ)*(((u2)*x17)^(0:ℕ))))*h23)
    have h27 : x19 ≤ y0 := by linear_combination h26 + h22 - ey0
    exact h27

/-- gain is pressure limited -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 0) ≤ ((s 0) + (u 0))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) _ (Graph.row wf s u 0 4 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 2 4) rfl rfl) (Graph.row wf s u 2 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 7 (.bin .sub 5 6) rfl rfl) (Graph.row wf s u 4 8 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 9 (.bin .max 5 8) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 10 (.ite .gt 7 8 6 9) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 10 (.ite .gt 7 8 6 9) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 11 (.bin .mul 1 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 9 13 (.bin .sub 10 2) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 13 13) rfl rfl) (Graph.row wf s u 11 15 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 13 17 (.una .rcp 3) rfl rfl) (Graph.row wf s u 14 18 (.bin .mul 16 17) rfl rfl) (Graph.row wf s u 15 19 (.bin .sub 12 18) rfl rfl) (h.get 2 ⟨.ge, 1, 8⟩ rfl) (h.get 4 ⟨.ge, 2, 8⟩ rfl) (h.get 5 ⟨.le, 2, 6⟩ rfl) (h.get 6 ⟨.ge, 3, 6⟩ rfl) rfl

theorem core3 (s0 u0 u1 u2 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 S0 U0 U1 U2 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 : ℝ)
    (ex4 : x4 = (u0 * u2))
    (ex5 : x5 = (u1 + x4))
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (x5 - x6))
    (ex8 : x8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (max x5 x8))
    (ex10a : x8 < x7 → x10 = x6)
    (ex10b : x7 ≤ x8 → x10 = x9)
    (ex11 : x11 = (u0 * x10))
    (ex12 : x12 = (s0 + x11))
    (ex13 : x13 = (x10 - u1))
    (ex14 : x14 = (x13 * x13))
    (ex15 : x15 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = u2⁻¹)
    (ex18 : x18 = (x16 * x17))
    (ex19 : x19 = (x12 - x18))
    (g2 : x8 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x8 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x6 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eX4 : X4 = (U0 * U2))
    (eX5 : X5 = (U1 + X4))
    (eX6 : X6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX7 : X7 = (X5 - X6))
    (eX8 : X8 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX9 : X9 = (max X5 X8))
    (eX10a : X8 < X7 → X10 = X6)
    (eX10b : X7 ≤ X8 → X10 = X9)
    (eX11 : X11 = (U0 * X10))
    (eX12 : X12 = (S0 + X11))
    (eX13 : X13 = (X10 - U1))
    (eX14 : X14 = (X13 * X13))
    (eX15 : X15 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (eX16 : X16 = (X14 * X15))
    (eX17 : X17 = U2⁻¹)
    (eX18 : X18 = (X16 * X17))
    (eX19 : X19 = (X12 - X18))
    (hl : s0 ≤ S0)
    : x19 ≤ X19 := by
  rcases lt_or_ge X8 X7 with c0 | c0
  · rcases lt_or_ge x8 x7 with c1 | c1
    · have h15 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
      have h20 : x10 = 1 := by linear_combination (ex10a c1) + ex6
      have h21 : x11 = u0 := by linear_combination ex11 + (u0)*h20
      have h22 : x12 = s0 + u0 := by linear_combination ex12 + h21
      have h23 : x13 = 1 - u1 := by linear_combination ex13 + h20
      have h24 : x14 = 1 - 2*u1 + u1^(2:ℕ) := by linear_combination ex14 + (x13)*h23 + (1 - u1)*h23
      have h25 : x16 = 1/2 - u1 + 1/2*u1^(2:ℕ) := by linear_combination ex16 + (x15)*h24 + (1 - 2*u1 + u1^(2:ℕ))*ex15
      have h26 : x18 = -u1*x17 + 1/2*u1^(2:ℕ)*x17 + 1/2*x17 := by linear_combination ex18 + (x17)*h25
      have h27 : x19 = s0 + u0 + u1*x17 - 1/2*u1^(2:ℕ)*x17 - 1/2*x17 := by linear_combination ex19 + h22 - h26
      have h28 : X10 = 1 := by linear_combination (eX10a c0) + eX6
      have h29 : X11 = u0 := by linear_combination eX11 + (X10)*eU0 + (u0)*h28
      have h30 : X12 = S0 + u0 := by linear_combination eX12 + h29
      have h31 : X13 = 1 - u1 := by linear_combination eX13 + h28 - eU1
      have h32 : X14 = 1 - 2*u1 + u1^(2:ℕ) := by linear_combination eX14 + (X13)*h31 + (1 - u1)*h31
      have h33 : X16 = 1/2 - u1 + 1/2*u1^(2:ℕ) := by linear_combination eX16 + (X15)*h32 + (1 - 2*u1 + u1^(2:ℕ))*eX15
      have h34 : U2 = u2 := by linear_combination eU2
      have h35 : X17 = x17 := eX17.trans ((congrArg Inv.inv h34).trans ex17.symm)
      have h36 : X18 = -u1*x17 + 1/2*u1^(2:ℕ)*x17 + 1/2*x17 := by linear_combination eX18 + (X17)*h33 + (1/2 - u1 + 1/2*u1^(2:ℕ))*h35
      have h37 : X19 = S0 + u0 + u1*x17 - 1/2*u1^(2:ℕ)*x17 - 1/2*x17 := by linear_combination eX19 + h30 - h36
      have h38 : x19 ≤ X19 := by linear_combination h15 + h27 - h37
      exact h38
    · have h8 : x5 = u0*u2 + u1 := by linear_combination ex5 + ex4
      have h9 : x7 = -1 + u0*u2 + u1 := by linear_combination ex7 + h8 - ex6
      have h10 : (0:ℝ) ≤ 1 - u0*u2 - u1 := by linear_combination c1 - h9 + ex8
      have h17 : X4 = u0*u2 := by linear_combination eX4 + (U2)*eU0 + (u0)*eU2
      have h18 : X5 = u0*u2 + u1 := by linear_combination eX5 + eU1 + h17
      have h19 : X7 = -1 + u0*u2 + u1 := by linear_combination eX7 + h18 - eX6
      have h20 : (0:ℝ) < -1 + u0*u2 + u1 := by linear_combination c0 - eX8 + h19
      exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h20)).elim
  · rcases lt_or_ge x8 x7 with c1 | c1
    · have h8 : x5 = u0*u2 + u1 := by linear_combination ex5 + ex4
      have h9 : x7 = -1 + u0*u2 + u1 := by linear_combination ex7 + h8 - ex6
      have h10 : (0:ℝ) < -1 + u0*u2 + u1 := by linear_combination c1 - ex8 + h9
      have h17 : X4 = u0*u2 := by linear_combination eX4 + (U2)*eU0 + (u0)*eU2
      have h18 : X5 = u0*u2 + u1 := by linear_combination eX5 + eU1 + h17
      have h19 : X7 = -1 + u0*u2 + u1 := by linear_combination eX7 + h18 - eX6
      have h20 : (0:ℝ) ≤ 1 - u0*u2 - u1 := by linear_combination c0 - h19 + eX8
      exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h20)).elim
    · have h2 : (0:ℝ) ≤ u0 := by linear_combination g2 - ex8
      have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex8
      have h6 : (0:ℝ) ≤ -1 + u2 := by linear_combination g6 - ex6
      have h8 : x5 = u0*u2 + u1 := by linear_combination ex5 + ex4
      have h11 : (0:ℝ) < u2 := by linear_combination h6
      have h12 : (0:ℝ) ≤ u0*u2 + u1 := by linear_combination h4 + (mul_nonneg h2 h11.le)
      have h13 : x8 ≤ x5 := by linear_combination h12 + ex8 - h8
      have h16 : (0:ℝ) ≤ S0 - s0 := by linear_combination hl
      have h17 : X4 = u0*u2 := by linear_combination eX4 + (U2)*eU0 + (u0)*eU2
      have h18 : X5 = u0*u2 + u1 := by linear_combination eX5 + eU1 + h17
      have h20 : X8 ≤ X5 := by linear_combination h12 + eX8 - h18
      have h21 : x9 = u0*u2 + u1 := by linear_combination (max_yes ex9 h13) + h8
      have h22 : x10 = u0*u2 + u1 := by linear_combination (ex10b c1) + h21
      have h23 : x11 = u0*u1 + u0^(2:ℕ)*u2 := by linear_combination ex11 + (u0)*h22
      have h24 : x12 = s0 + u0*u1 + u0^(2:ℕ)*u2 := by linear_combination ex12 + h23
      have h25 : x13 = u0*u2 := by linear_combination ex13 + h22
      have h26 : x14 = u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex14 + (x13)*h25 + (u0*u2)*h25
      have h27 : x16 = 1/2*u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination ex16 + (x15)*h26 + (u0^(2:ℕ)*u2^(2:ℕ))*ex15
      have h28 : x18 = 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination ex18 + (x17)*h27
      have h29 : x19 = s0 + u0*u1 + u0^(2:ℕ)*u2 - 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination ex19 + h24 - h28
      have h30 : X9 = u0*u2 + u1 := by linear_combination (max_yes eX9 h20) + h18
      have h31 : X10 = u0*u2 + u1 := by linear_combination (eX10b c0) + h30
      have h32 : X11 = u0*u1 + u0^(2:ℕ)*u2 := by linear_combination eX11 + (X10)*eU0 + (u0)*h31
      have h33 : X12 = S0 + u0*u1 + u0^(2:ℕ)*u2 := by linear_combination eX12 + h32
      have h34 : X13 = u0*u2 := by linear_combination eX13 + h31 - eU1
      have h35 : X14 = u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination eX14 + (X13)*h34 + (u0*u2)*h34
      have h36 : X16 = 1/2*u0^(2:ℕ)*u2^(2:ℕ) := by linear_combination eX16 + (X15)*h35 + (u0^(2:ℕ)*u2^(2:ℕ))*eX15
      have h37 : U2 = u2 := by linear_combination eU2
      have h38 : X17 = x17 := eX17.trans ((congrArg Inv.inv h37).trans ex17.symm)
      have h39 : X18 = 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination eX18 + (X17)*h36 + (1/2*u0^(2:ℕ)*u2^(2:ℕ))*h38
      have h40 : X19 = S0 + u0*u1 + u0^(2:ℕ)*u2 - 1/2*u0^(2:ℕ)*u2^(2:ℕ)*x17 := by linear_combination eX19 + h33 - h39
      have h41 : x19 ≤ X19 := by linear_combination h16 + h29 - h40
      exact h41

/-- objective grows with the left state -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, i ≠ 0 → s' i = s i) → (∀ i, u' i = u i) → s 0 ≤ s' 0 → (n 0) ≤ (n' 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (Graph.row wf s u 0 4 (.bin .mul 1 3) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 2 4) rfl rfl) (Graph.row wf s u 2 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 7 (.bin .sub 5 6) rfl rfl) (Graph.row wf s u 4 8 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 9 (.bin .max 5 8) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 10 (.ite .gt 7 8 6 9) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 10 (.ite .gt 7 8 6 9) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 11 (.bin .mul 1 10) rfl rfl) (Graph.row wf s u 8 12 (.bin .add 0 11) rfl rfl) (Graph.row wf s u 9 13 (.bin .sub 10 2) rfl rfl) (Graph.row wf s u 10 14 (.bin .mul 13 13) rfl rfl) (Graph.row wf s u 11 15 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 13 17 (.una .rcp 3) rfl rfl) (Graph.row wf s u 14 18 (.bin .mul 16 17) rfl rfl) (Graph.row wf s u 15 19 (.bin .sub 12 18) rfl rfl) (h.get 2 ⟨.ge, 1, 8⟩ rfl) (h.get 4 ⟨.ge, 2, 8⟩ rfl) (h.get 6 ⟨.ge, 3, 6⟩ rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2).trans (Graph.input wf s u 2 3 rfl rfl).symm)) (Graph.row wf s' u' 0 4 (.bin .mul 1 3) rfl rfl) (Graph.row wf s' u' 1 5 (.bin .add 2 4) rfl rfl) (Graph.row wf s' u' 2 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s' u' 3 7 (.bin .sub 5 6) rfl rfl) (Graph.row wf s' u' 4 8 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s' u' 5 9 (.bin .max 5 8) rfl rfl) (fun h => ite_yes (Graph.row wf s' u' 6 10 (.ite .gt 7 8 6 9) rfl rfl) h) (fun h => ite_no (Graph.row wf s' u' 6 10 (.ite .gt 7 8 6 9) rfl rfl) (not_lt.2 h)) (Graph.row wf s' u' 7 11 (.bin .mul 1 10) rfl rfl) (Graph.row wf s' u' 8 12 (.bin .add 0 11) rfl rfl) (Graph.row wf s' u' 9 13 (.bin .sub 10 2) rfl rfl) (Graph.row wf s' u' 10 14 (.bin .mul 13 13) rfl rfl) (Graph.row wf s' u' 11 15 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s' u' 12 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s' u' 13 17 (.una .rcp 3) rfl rfl) (Graph.row wf s' u' 14 18 (.bin .mul 16 17) rfl rfl) (Graph.row wf s' u' 15 19 (.bin .sub 12 18) rfl rfl) ((Graph.state wf s u 0 rfl).trans_le (le.trans_eq (Graph.state wf s' u' 0 rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fun _ _ h' => fact3 h h'⟩

def gPlan : Near.Plan := (.branch [.fwd 4 18] (10) (.leaf [.back 7, .fwd 9 6, .fwd 16 1, .fwd 18 2]) (.leaf [.back 7, .back 5, .back 4, .fwd 7 1, .fwd 9 6, .fwd 16 1, .fwd 18 2]))
def gStep : StepCert := ⟨100, gPlan, [(0, 983041, 67)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [(6, 917505, 69)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(983041, 67)], [(6, 917505, 69)], 1, [(983041, 67)], [(6, 917505, 69)]⟩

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
def stepSource : Source := ⟨1, 3, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .bin .mul 1 3,
    .bin .add 2 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 5 6,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 5 8,
    .ite .gt 7 8 6 9,
    .bin .mul 1 10,
    .bin .add 0 11,
    .bin .sub 10 2,
    .bin .mul 13 13,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 14 15,
    .una .rcp 3,
    .bin .mul 16 17,
    .bin .sub 12 18,
    .lit 0x4024000000000000 (10) 1,
    .lit 0x4000000000000000 (2) 1],
  [19], [⟨.ge, 0, 8⟩, ⟨.le, 0, 20⟩, ⟨.ge, 1, 8⟩, ⟨.le, 1, 21⟩, ⟨.ge, 2, 8⟩, ⟨.le, 2, 6⟩, ⟨.ge, 3, 6⟩, ⟨.le, 3, 21⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
