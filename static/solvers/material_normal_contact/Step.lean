import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨7, 3, [
    .bin .sub 2 1,
    .bin .mul 9 10,
    .bin .sub 0 11,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 12 13,
    .bin .add 7 8,
    .una .rcp 15,
    .bin .mul 7 16,
    .bin .mul 8 16,
    .ite .gt 12 13 13 10,
    .bin .sub 7 8,
    .bin .mul 10 18,
    .bin .add 1 21,
    .bin .mul 10 17,
    .bin .sub 2 23,
    .ite .gt 20 13 22 24,
    .ite .gt 19 13 25 1,
    .ite .gt 19 13 25 2,
    .una .neg 12,
    .bin .max 28 13,
    .bin .mul 1 9,
    .bin .mul 18 29,
    .bin .add 30 31,
    .bin .mul 2 9,
    .bin .mul 17 29,
    .bin .sub 33 34,
    .bin .mul 7 18,
    .bin .mul 10 36,
    .ite .gt 19 13 37 13,
    .una .neg 38,
    .lit 0x4024000000000000 (10) 1,
    .lit 0xc059000000000000 (-100) 1,
    .lit 0x4059000000000000 (100) 1,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x412e848000000000 (1000000) 1,
    .lit 0x3e112e0be826d695 (4835703278458517) 4835703278458516698824704,
    .lit 0x3ff0000000000000 (1) 1],
  [14, 26, 27, 32, 35, 38, 39], [⟨.ge, 0, 13⟩, ⟨.le, 0, 40⟩, ⟨.ge, 1, 41⟩, ⟨.le, 1, 42⟩, ⟨.ge, 2, 41⟩, ⟨.le, 2, 42⟩, ⟨.ge, 7, 43⟩, ⟨.le, 7, 44⟩, ⟨.ge, 8, 43⟩, ⟨.le, 8, 44⟩, ⟨.ge, 9, 45⟩, ⟨.le, 9, 46⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 78, 175, 39, [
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
    .madw 7 1 56 5,
    .ldF 168 7 0,
    .ldF 169 7 8,
    .ldF 170 7 16,
    .ldF 171 7 24,
    .ldF 172 7 32,
    .ldF 173 7 40,
    .ldF 174 7 48,
    .cvta 16 2,
    .madw 18 1 24 16,
    .ldF 37 18 0,
    .ldF 38 18 8,
    .ldF 39 18 16,
    .bin .add 40 37 38,
    .una .rcp 43 40,
    .bin .mul 45 37 43,
    .bin .mul 48 38 43,
    .bin .sub 51 37 38,
    .bin .mul 54 37 48,
    .immF 62 4517329193108106637,
    .bit .ge 15 37 62,
    .imm32 77 1,
    .and32 16 77 15,
    .immF 64 4696837146684686336,
    .bit .le 19 37 64,
    .and32 20 16 19,
    .bit .ge 23 38 62,
    .and32 24 20 23,
    .bit .le 27 38 64,
    .and32 28 24 27,
    .immF 66 4472406533629990549,
    .bit .ge 31 39 66,
    .and32 32 28 31,
    .immF 68 4607182418800017408,
    .bit .le 35 39 68,
    .and32 36 32 35,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 77 1,
    .imm32 75 0,
    .movF 165 170,
    .movF 166 169,
    .movF 167 168], .next⟩,
  ⟨some 3, true, [
    .and32 42 77 36,
    .bin .sub 69 165 166,
    .bin .mul 72 39 69,
    .bin .sub 75 167 72,
    .immF 147 0,
    .bin .max 168 75 147,
    .sel .gt 81 75 147 147 69,
    .bin .mul 86 69 48,
    .bin .add 89 166 86,
    .bin .mul 92 69 45,
    .bin .sub 95 165 92,
    .sel .gt 98 51 147 89 95,
    .sel .gt 169 81 147 98 166,
    .sel .gt 170 81 147 98 165,
    .una .neg 113 75,
    .bin .max 115 113 147,
    .bin .mul 118 166 39,
    .bin .mul 121 48 115,
    .bin .add 171 118 121,
    .bin .mul 127 165 39,
    .bin .mul 130 45 115,
    .bin .sub 172 127 130,
    .bin .mul 136 69 54,
    .sel .gt 173 81 147 136 147,
    .una .neg 174 173,
    .bit .ge 45 167 147,
    .and32 46 42 45,
    .immF 149 4621819117588971520,
    .bit .le 49 167 149,
    .and32 50 46 49,
    .immF 155 13860109328209412096,
    .bit .ge 53 166 155,
    .and32 54 50 53,
    .immF 157 4636737291354636288,
    .bit .le 57 166 157,
    .and32 58 54 57,
    .bit .ge 61 165 155,
    .and32 62 58 61,
    .bit .le 65 165 157,
    .and32 77 62 65,
    .add32 75 75 1,
    .setpR .lt 3 75 8,
    .movF 165 170,
    .movF 166 169,
    .movF 167 168], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 23 3,
    .madw 25 1 56 23,
    .cvta 27 4,
    .madw 29 1 4 27,
    .stF 25 0 168,
    .stF 25 8 169,
    .stF 25 16 170,
    .stF 25 24 171,
    .stF 25 32 172,
    .stF 25 40 173,
    .stF 25 48 174,
    .st32 29 0 77], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[7, 8, 9, 13, 15, 16, 17, 18, 20, 36, 40, 41, 42, 43, 44, 45, 46],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 7, 8, 9, 15, 16, 17, 18, 20, 36, 0, 6, 0, 0, 0, 7, 0, 8, 0, 9, 0, 0, 10, 0, 0, 11, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 10, 11, 12, 0, 14, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(165, (.val 2)), (166, (.val 1)), (39, (.val 9)), (167, (.val 0)), (48, (.val 18)), (45, (.val 17)), (51, (.val 20)), (54, (.val 36))], [(77, (.flg true 0)), (36, (.flg false 4032)), (75, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(168, (.val 0)), (169, (.val 1)), (170, (.val 2)), (171, (.val 3)), (172, (.val 4)), (173, (.val 5)), (174, (.val 6))], [(1, .env), (77, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (x12 x13 x14 y0 : ℝ)
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = (max x12 x13))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x14 := by
  have h11 : (0:ℝ) ≤ x14 := by linear_combination ((le_max_right _ _).trans_eq ex14.symm) - ex13
  have h12 : y0 ≤ x14 := by linear_combination h11 + ey0
  exact h12

/-- no penetration -/
def Fact0 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (0:ℝ) (Graph.row wf s u 3 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 14 (.bin .max 12 13) rfl rfl) (by norm_num)

theorem core1 (s0 s1 s2 u0 u1 u2 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 x32 x33 x34 x35 x43 y0 y1 : ℝ)
    (ex10 : x10 = (s2 - s1))
    (ex11 : x11 = (u2 * x10))
    (ex12 : x12 = (s0 - x11))
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = (max x12 x13))
    (ex15 : x15 = (u0 + u1))
    (ex16 : x16 = x15⁻¹)
    (ex17 : x17 = (u0 * x16))
    (ex18 : x18 = (u1 * x16))
    (ex28 : x28 = (-x12))
    (ex29 : x29 = (max x28 x13))
    (ex30 : x30 = (s1 * u2))
    (ex31 : x31 = (x18 * x29))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (s2 * u2))
    (ex34 : x34 = (x17 * x29))
    (ex35 : x35 = (x33 - x34))
    (ex43 : x43 = ((4722366482869645:ℤ):ℝ)/((4722366482869645213696:ℕ):ℝ))
    (g6 : x43 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x43 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 + x32))
    (ey1 : y1 = (y0 - x35))
    : x14 = y1 := by
  rcases lt_or_ge x28 x13 with c0 | c0
  · rcases lt_or_ge x12 x13 with c1 | c1
    · have h12 : x11 = -s1*u2 + s2*u2 := by linear_combination ex11 + (u2)*ex10
      have h13 : x12 = s0 + s1*u2 - s2*u2 := by linear_combination ex12 - h12
      have h14 : (0:ℝ) < -s0 - s1*u2 + s2*u2 := by linear_combination c1 - h13 + ex13
      have h15 : x28 = -s0 - s1*u2 + s2*u2 := by linear_combination ex28 - h13
      have h16 : (0:ℝ) < s0 + s1*u2 - s2*u2 := by linear_combination c0 - h15 + ex13
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h14 + 1/2*h16)).elim
    · have h12 : x11 = -s1*u2 + s2*u2 := by linear_combination ex11 + (u2)*ex10
      have h13 : x12 = s0 + s1*u2 - s2*u2 := by linear_combination ex12 - h12
      have h17 : x29 = 0 := by linear_combination (max_no ex29 c0.le) + ex13
      have h18 : x31 = 0 := by linear_combination ex31 + (x29)*ex18 + (u1*x16)*h17
      have h19 : x32 = s1*u2 := by linear_combination ex32 + ex30 + h18
      have h20 : y0 = s0 + s1*u2 := by linear_combination ey0 + h19
      have h21 : x14 = s0 + s1*u2 - s2*u2 := by linear_combination (max_yes ex14 c1) + h13
      have h22 : x34 = 0 := by linear_combination ex34 + (x29)*ex17 + (u0*x16)*h17
      have h23 : x35 = s2*u2 := by linear_combination ex35 + ex33 - h22
      have h24 : y1 = s0 + s1*u2 - s2*u2 := by linear_combination ey1 + h20 - h23
      have h25 : x14 = y1 := by linear_combination h21 - h24
      exact h25
  · rcases lt_or_ge x12 x13 with c1 | c1
    · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex43
      have h8 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u1 := by linear_combination g8 - ex43
      have h12 : x11 = -s1*u2 + s2*u2 := by linear_combination ex11 + (u2)*ex10
      have h13 : x12 = s0 + s1*u2 - s2*u2 := by linear_combination ex12 - h12
      have h15 : x28 = -s0 - s1*u2 + s2*u2 := by linear_combination ex28 - h13
      have h17 : x14 = 0 := by linear_combination (max_no ex14 c1.le) + ex13
      have h18 : x29 = -s0 - s1*u2 + s2*u2 := by linear_combination (max_yes ex29 c0) + h15
      have h19 : x31 = -s0*u1*x16 - s1*u1*u2*x16 + s2*u1*u2*x16 := by linear_combination ex31 + (x29)*ex18 + (u1*x16)*h18
      have h20 : x32 = -s0*u1*x16 - s1*u1*u2*x16 + s1*u2 + s2*u1*u2*x16 := by linear_combination ex32 + ex30 + h19
      have h21 : x34 = -s0*u0*x16 - s1*u0*u2*x16 + s2*u0*u2*x16 := by linear_combination ex34 + (x29)*ex17 + (u0*x16)*h18
      have h22 : x35 = s0*u0*x16 + s1*u0*u2*x16 - s2*u0*u2*x16 + s2*u2 := by linear_combination ex35 + ex33 - h21
      have h23 : y0 = s0 - s0*u1*x16 - s1*u1*u2*x16 + s1*u2 + s2*u1*u2*x16 := by linear_combination ey0 + h20
      have h24 : y1 = s0 - s0*u0*x16 - s0*u1*x16 - s1*u0*u2*x16 - s1*u1*u2*x16 + s1*u2 + s2*u0*u2*x16 + s2*u1*u2*x16 - s2*u2 := by linear_combination ey1 + h23 - h22
      have h25 : (0:ℝ) < u0 := by linear_combination h6
      have h26 : (0:ℝ) < u1 := by linear_combination h8
      have h27 : (0:ℝ) < x15 := by linear_combination h25 + h26 - ex15
      have h28 : (0:ℝ) < u0 + u1 := by linear_combination h27 + ex15
      have h29 : (u0 + u1)*x16 = 1 := by linear_combination (rcp_rel ex16 h27.ne') + (-x16)*ex15
      have h30 : 1 - u0*x16 - u1*x16 = 0 := zero_of_mul (pow_pos h28 1).ne' (by linear_combination ((-u0 - u1)*(u0 + u1)^(0:ℕ)*(((u0 + u1)*x16)^(0:ℕ)))*h29)
      have h31 : -s0 + s0*u0*x16 + s0*u1*x16 + s1*u0*u2*x16 + s1*u1*u2*x16 - s1*u2 - s2*u0*u2*x16 - s2*u1*u2*x16 + s2*u2 = 0 := by linear_combination (-s0 - s1*u2 + s2*u2)*h30
      have h32 : x14 = y1 := by linear_combination h17 - h24 + h31
      exact h32
    · have h12 : x11 = -s1*u2 + s2*u2 := by linear_combination ex11 + (u2)*ex10
      have h13 : x12 = s0 + s1*u2 - s2*u2 := by linear_combination ex12 - h12
      have h14 : (0:ℝ) ≤ s0 + s1*u2 - s2*u2 := by linear_combination c1 - ex13 + h13
      have h16 : x28 = -s0 - s1*u2 + s2*u2 := by linear_combination ex28 - h13
      have h18 : x28 ≤ x13 := by linear_combination h14 + h16 - ex13
      have h19 : x29 = 0 := by linear_combination (max_no ex29 h18) + ex13
      have h20 : x31 = 0 := by linear_combination ex31 + (x29)*ex18 + (u1*x16)*h19
      have h21 : x32 = s1*u2 := by linear_combination ex32 + ex30 + h20
      have h22 : y0 = s0 + s1*u2 := by linear_combination ey0 + h21
      have h23 : x14 = s0 + s1*u2 - s2*u2 := by linear_combination (max_yes ex14 c1) + h13
      have h24 : x34 = 0 := by linear_combination ex34 + (x29)*ex17 + (u0*x16)*h19
      have h25 : x35 = s2*u2 := by linear_combination ex35 + ex33 - h24
      have h26 : y1 = s0 + s1*u2 - s2*u2 := by linear_combination ey1 + h22 - h25
      have h27 : x14 = y1 := by linear_combination h23 - h26
      exact h27

/-- gap follows the displacements -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 0) = (((s 0) + (n 3)) - (n 4))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 43) _ _ (Graph.row wf s u 0 10 (.bin .sub 2 1) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 2 12 (.bin .sub 0 11) rfl rfl) (Graph.row wf s u 3 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 4 14 (.bin .max 12 13) rfl rfl) (Graph.row wf s u 5 15 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 6 16 (.una .rcp 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 8 16) rfl rfl) (Graph.row wf s u 18 28 (.una .neg 12) rfl rfl) (Graph.row wf s u 19 29 (.bin .max 28 13) rfl rfl) (Graph.row wf s u 20 30 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 21 31 (.bin .mul 18 29) rfl rfl) (Graph.row wf s u 22 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 23 33 (.bin .mul 2 9) rfl rfl) (Graph.row wf s u 24 34 (.bin .mul 17 29) rfl rfl) (Graph.row wf s u 25 35 (.bin .sub 33 34) rfl rfl) (Graph.row wf s u 33 43 (.lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696) rfl rfl) (h.get 6 ⟨.ge, 7, 43⟩ rfl) (h.get 8 ⟨.ge, 8, 43⟩ rfl) rfl rfl

theorem core2 (s1 s2 u0 u1 x10 x12 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x43 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex10 : x10 = (s2 - s1))
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (u0 + u1))
    (ex16 : x16 = x15⁻¹)
    (ex17 : x17 = (u0 * x16))
    (ex18 : x18 = (u1 * x16))
    (ex19a : x13 < x12 → x19 = x13)
    (ex21 : x21 = (x10 * x18))
    (ex22 : x22 = (s1 + x21))
    (ex23 : x23 = (x10 * x17))
    (ex24 : x24 = (s2 - x23))
    (ex25a : x13 < x20 → x25 = x22)
    (ex25b : x20 ≤ x13 → x25 = x24)
    (ex26a : x13 < x19 → x26 = x25)
    (ex26b : x19 ≤ x13 → x26 = s1)
    (ex27a : x13 < x19 → x27 = x25)
    (ex27b : x19 ≤ x13 → x27 = s2)
    (ex43 : x43 = ((4722366482869645:ℤ):ℝ)/((4722366482869645213696:ℕ):ℝ))
    (g6 : x43 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x43 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x26 * u0))
    (ey1 : y1 = (x27 * u1))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (s1 * u0))
    (ey4 : y4 = (s2 * u1))
    (ey5 : y5 = (y3 + y4))
    : y2 = y5 := by
  rcases lt_or_ge x13 x12 with c0 | c0
  · have h15 : x19 = 0 := by linear_combination (ex19a c0) + ex13
    have h16 : (0:ℝ) ≤ 0 := by norm_num
    have h17 : x19 ≤ x13 := by linear_combination h16 + h15 - ex13
    have h18 : y0 = s1*u0 := by linear_combination ey0 + (u0)*(ex26b h17)
    have h19 : y1 = s2*u1 := by linear_combination ey1 + (u1)*(ex27b h17)
    have h20 : y2 = s1*u0 + s2*u1 := by linear_combination ey2 + h18 + h19
    have h21 : y5 = s1*u0 + s2*u1 := by linear_combination ey5 + ey3 + ey4
    have h22 : y2 = y5 := by linear_combination h20 - h21
    exact h22
  · rcases lt_or_ge x13 x19 with c1 | c1
    · rcases lt_or_ge x13 x20 with c2 | c2
      · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex43
        have h8 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u1 := by linear_combination g8 - ex43
        have h18 : x21 = -s1*u1*x16 + s2*u1*x16 := by linear_combination ex21 + (x18)*ex10 + (-s1 + s2)*ex18
        have h19 : x22 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination ex22 + h18
        have h20 : x25 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination (ex25a c2) + h19
        have h21 : x26 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination (ex26a c1) + h20
        have h22 : y0 = s1*u0 - s1*u0*u1*x16 + s2*u0*u1*x16 := by linear_combination ey0 + (u0)*h21
        have h23 : x27 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination (ex27a c1) + h20
        have h24 : y1 = s1*u1 - s1*u1^(2:ℕ)*x16 + s2*u1^(2:ℕ)*x16 := by linear_combination ey1 + (u1)*h23
        have h25 : y2 = s1*u0 - s1*u0*u1*x16 + s1*u1 - s1*u1^(2:ℕ)*x16 + s2*u0*u1*x16 + s2*u1^(2:ℕ)*x16 := by linear_combination ey2 + h22 + h24
        have h26 : y5 = s1*u0 + s2*u1 := by linear_combination ey5 + ey3 + ey4
        have h27 : (0:ℝ) < u0 := by linear_combination h6
        have h28 : (0:ℝ) < u1 := by linear_combination h8
        have h29 : (0:ℝ) < x15 := by linear_combination h27 + h28 - ex15
        have h30 : (0:ℝ) < u0 + u1 := by linear_combination h29 + ex15
        have h31 : (u0 + u1)*x16 = 1 := by linear_combination (rcp_rel ex16 h29.ne') + (-x16)*ex15
        have h32 : u0*u1*x16 - u1 + u1^(2:ℕ)*x16 = 0 := zero_of_mul (pow_pos h30 1).ne' (by linear_combination ((u0*u1 + u1^(2:ℕ))*(u0 + u1)^(0:ℕ)*(((u0 + u1)*x16)^(0:ℕ)))*h31)
        have h33 : -s1*u0*u1*x16 + s1*u1 - s1*u1^(2:ℕ)*x16 + s2*u0*u1*x16 - s2*u1 + s2*u1^(2:ℕ)*x16 = 0 := by linear_combination (-s1 + s2)*h32
        have h34 : y2 = y5 := by linear_combination h25 - h26 + h33
        exact h34
      · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex43
        have h8 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u1 := by linear_combination g8 - ex43
        have h18 : x23 = -s1*u0*x16 + s2*u0*x16 := by linear_combination ex23 + (x17)*ex10 + (-s1 + s2)*ex17
        have h19 : x24 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination ex24 - h18
        have h20 : x25 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination (ex25b c2) + h19
        have h21 : x26 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination (ex26a c1) + h20
        have h22 : y0 = s1*u0^(2:ℕ)*x16 + s2*u0 - s2*u0^(2:ℕ)*x16 := by linear_combination ey0 + (u0)*h21
        have h23 : x27 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination (ex27a c1) + h20
        have h24 : y1 = s1*u0*u1*x16 - s2*u0*u1*x16 + s2*u1 := by linear_combination ey1 + (u1)*h23
        have h25 : y2 = s1*u0*u1*x16 + s1*u0^(2:ℕ)*x16 + s2*u0 - s2*u0*u1*x16 - s2*u0^(2:ℕ)*x16 + s2*u1 := by linear_combination ey2 + h22 + h24
        have h26 : y5 = s1*u0 + s2*u1 := by linear_combination ey5 + ey3 + ey4
        have h27 : (0:ℝ) < u0 := by linear_combination h6
        have h28 : (0:ℝ) < u1 := by linear_combination h8
        have h29 : (0:ℝ) < x15 := by linear_combination h27 + h28 - ex15
        have h30 : (0:ℝ) < u0 + u1 := by linear_combination h29 + ex15
        have h31 : (u0 + u1)*x16 = 1 := by linear_combination (rcp_rel ex16 h29.ne') + (-x16)*ex15
        have h32 : u0 - u0*u1*x16 - u0^(2:ℕ)*x16 = 0 := zero_of_mul (pow_pos h30 1).ne' (by linear_combination ((-u0*u1 - u0^(2:ℕ))*(u0 + u1)^(0:ℕ)*(((u0 + u1)*x16)^(0:ℕ)))*h31)
        have h33 : -s1*u0 + s1*u0*u1*x16 + s1*u0^(2:ℕ)*x16 + s2*u0 - s2*u0*u1*x16 - s2*u0^(2:ℕ)*x16 = 0 := by linear_combination (-s1 + s2)*h32
        have h34 : y2 = y5 := by linear_combination h25 - h26 + h33
        exact h34
    · have h17 : y0 = s1*u0 := by linear_combination ey0 + (u0)*(ex26b c1)
      have h18 : y1 = s2*u1 := by linear_combination ey1 + (u1)*(ex27b c1)
      have h19 : y2 = s1*u0 + s2*u1 := by linear_combination ey2 + h17 + h18
      have h20 : y5 = s1*u0 + s2*u1 := by linear_combination ey5 + ey3 + ey4
      have h21 : y2 = y5 := by linear_combination h19 - h20
      exact h21

/-- momentum -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 1) * (u 0)) + ((n 2) * (u 1))) = (((s 1) * (u 0)) + ((s 2) * (u 1)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 43) _ _ _ _ _ _ (Graph.row wf s u 0 10 (.bin .sub 2 1) rfl rfl) (Graph.row wf s u 3 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 15 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 6 16 (.una .rcp 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 8 16) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 19 (.ite .gt 12 13 13 10) rfl rfl) h) (Graph.row wf s u 11 21 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 12 22 (.bin .add 1 21) rfl rfl) (Graph.row wf s u 13 23 (.bin .mul 10 17) rfl rfl) (Graph.row wf s u 14 24 (.bin .sub 2 23) rfl rfl) (fun h => ite_yes (Graph.row wf s u 15 25 (.ite .gt 20 13 22 24) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 15 25 (.ite .gt 20 13 22 24) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 16 26 (.ite .gt 19 13 25 1) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 16 26 (.ite .gt 19 13 25 1) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 17 27 (.ite .gt 19 13 25 2) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 27 (.ite .gt 19 13 25 2) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 33 43 (.lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696) rfl rfl) (h.get 6 ⟨.ge, 7, 43⟩ rfl) (h.get 8 ⟨.ge, 8, 43⟩ rfl) rfl rfl rfl rfl rfl rfl

theorem core3 (s1 s2 u0 u1 x10 x12 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x36 x37 x38 x43 y0 y1 : ℝ)
    (ex10 : x10 = (s2 - s1))
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (u0 + u1))
    (ex16 : x16 = x15⁻¹)
    (ex17 : x17 = (u0 * x16))
    (ex18 : x18 = (u1 * x16))
    (ex19a : x13 < x12 → x19 = x13)
    (ex21 : x21 = (x10 * x18))
    (ex22 : x22 = (s1 + x21))
    (ex23 : x23 = (x10 * x17))
    (ex24 : x24 = (s2 - x23))
    (ex25a : x13 < x20 → x25 = x22)
    (ex25b : x20 ≤ x13 → x25 = x24)
    (ex26a : x13 < x19 → x26 = x25)
    (ex26b : x19 ≤ x13 → x26 = s1)
    (ex36 : x36 = (u0 * x18))
    (ex37 : x37 = (x10 * x36))
    (ex38a : x13 < x19 → x38 = x37)
    (ex38b : x19 ≤ x13 → x38 = x13)
    (ex43 : x43 = ((4722366482869645:ℤ):ℝ)/((4722366482869645213696:ℕ):ℝ))
    (g6 : x43 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x43 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x26 - s1))
    (ey1 : y1 = (u0 * y0))
    : x38 = y1 := by
  rcases lt_or_ge x13 x12 with c0 | c0
  · have h15 : x19 = 0 := by linear_combination (ex19a c0) + ex13
    have h16 : (0:ℝ) ≤ 0 := by norm_num
    have h17 : x19 ≤ x13 := by linear_combination h16 + h15 - ex13
    have h18 : x38 = 0 := by linear_combination (ex38b h17) + ex13
    have h19 : y0 = 0 := by linear_combination ey0 + (ex26b h17)
    have h20 : y1 = 0 := by linear_combination ey1 + (u0)*h19
    have h21 : x38 = y1 := by linear_combination h18 - h20
    exact h21
  · rcases lt_or_ge x13 x19 with c1 | c1
    · rcases lt_or_ge x13 x20 with c2 | c2
      · have h18 : x21 = -s1*u1*x16 + s2*u1*x16 := by linear_combination ex21 + (x18)*ex10 + (-s1 + s2)*ex18
        have h19 : x22 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination ex22 + h18
        have h20 : x36 = u0*u1*x16 := by linear_combination ex36 + (u0)*ex18
        have h21 : x25 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination (ex25a c2) + h19
        have h22 : x26 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination (ex26a c1) + h21
        have h23 : x37 = -s1*u0*u1*x16 + s2*u0*u1*x16 := by linear_combination ex37 + (x36)*ex10 + (-s1 + s2)*h20
        have h24 : x38 = -s1*u0*u1*x16 + s2*u0*u1*x16 := by linear_combination (ex38a c1) + h23
        have h25 : y0 = -s1*u1*x16 + s2*u1*x16 := by linear_combination ey0 + h22
        have h26 : y1 = -s1*u0*u1*x16 + s2*u0*u1*x16 := by linear_combination ey1 + (u0)*h25
        have h27 : x38 = y1 := by linear_combination h24 - h26
        exact h27
      · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex43
        have h8 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u1 := by linear_combination g8 - ex43
        have h18 : x23 = -s1*u0*x16 + s2*u0*x16 := by linear_combination ex23 + (x17)*ex10 + (-s1 + s2)*ex17
        have h19 : x24 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination ex24 - h18
        have h20 : x36 = u0*u1*x16 := by linear_combination ex36 + (u0)*ex18
        have h21 : x25 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination (ex25b c2) + h19
        have h22 : x26 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination (ex26a c1) + h21
        have h23 : y0 = -s1 + s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination ey0 + h22
        have h24 : x37 = -s1*u0*u1*x16 + s2*u0*u1*x16 := by linear_combination ex37 + (x36)*ex10 + (-s1 + s2)*h20
        have h25 : x38 = -s1*u0*u1*x16 + s2*u0*u1*x16 := by linear_combination (ex38a c1) + h24
        have h26 : y1 = -s1*u0 + s1*u0^(2:ℕ)*x16 + s2*u0 - s2*u0^(2:ℕ)*x16 := by linear_combination ey1 + (u0)*h23
        have h27 : (0:ℝ) < u0 := by linear_combination h6
        have h28 : (0:ℝ) < u1 := by linear_combination h8
        have h29 : (0:ℝ) < x15 := by linear_combination h27 + h28 - ex15
        have h30 : (0:ℝ) < u0 + u1 := by linear_combination h29 + ex15
        have h31 : (u0 + u1)*x16 = 1 := by linear_combination (rcp_rel ex16 h29.ne') + (-x16)*ex15
        have h32 : u0 - u0*u1*x16 - u0^(2:ℕ)*x16 = 0 := zero_of_mul (pow_pos h30 1).ne' (by linear_combination ((-u0*u1 - u0^(2:ℕ))*(u0 + u1)^(0:ℕ)*(((u0 + u1)*x16)^(0:ℕ)))*h31)
        have h33 : s1*u0 - s1*u0*u1*x16 - s1*u0^(2:ℕ)*x16 - s2*u0 + s2*u0*u1*x16 + s2*u0^(2:ℕ)*x16 = 0 := by linear_combination (s1 - s2)*h32
        have h34 : x38 = y1 := by linear_combination h25 - h26 + h33
        exact h34
    · have h17 : x38 = 0 := by linear_combination (ex38b c1) + ex13
      have h18 : y0 = 0 := by linear_combination ey0 + (ex26b c1)
      have h19 : y1 = 0 := by linear_combination ey1 + (u0)*h18
      have h20 : x38 = y1 := by linear_combination h17 - h19
      exact h20

/-- impulse on the node -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 5) = ((u 0) * ((n 1) - (s 1)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 43) _ _ (Graph.row wf s u 0 10 (.bin .sub 2 1) rfl rfl) (Graph.row wf s u 3 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 15 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 6 16 (.una .rcp 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 8 16) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 19 (.ite .gt 12 13 13 10) rfl rfl) h) (Graph.row wf s u 11 21 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 12 22 (.bin .add 1 21) rfl rfl) (Graph.row wf s u 13 23 (.bin .mul 10 17) rfl rfl) (Graph.row wf s u 14 24 (.bin .sub 2 23) rfl rfl) (fun h => ite_yes (Graph.row wf s u 15 25 (.ite .gt 20 13 22 24) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 15 25 (.ite .gt 20 13 22 24) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 16 26 (.ite .gt 19 13 25 1) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 16 26 (.ite .gt 19 13 25 1) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 26 36 (.bin .mul 7 18) rfl rfl) (Graph.row wf s u 27 37 (.bin .mul 10 36) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 38 (.ite .gt 19 13 37 13) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 38 (.ite .gt 19 13 37 13) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 33 43 (.lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696) rfl rfl) (h.get 6 ⟨.ge, 7, 43⟩ rfl) (h.get 8 ⟨.ge, 8, 43⟩ rfl) rfl rfl

theorem core4 (s1 s2 u0 u1 x10 x12 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x36 x37 x38 x39 x43 y0 y1 : ℝ)
    (ex10 : x10 = (s2 - s1))
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (u0 + u1))
    (ex16 : x16 = x15⁻¹)
    (ex17 : x17 = (u0 * x16))
    (ex18 : x18 = (u1 * x16))
    (ex19a : x13 < x12 → x19 = x13)
    (ex21 : x21 = (x10 * x18))
    (ex22 : x22 = (s1 + x21))
    (ex23 : x23 = (x10 * x17))
    (ex24 : x24 = (s2 - x23))
    (ex25a : x13 < x20 → x25 = x22)
    (ex25b : x20 ≤ x13 → x25 = x24)
    (ex27a : x13 < x19 → x27 = x25)
    (ex27b : x19 ≤ x13 → x27 = s2)
    (ex36 : x36 = (u0 * x18))
    (ex37 : x37 = (x10 * x36))
    (ex38a : x13 < x19 → x38 = x37)
    (ex38b : x19 ≤ x13 → x38 = x13)
    (ex39 : x39 = (-x38))
    (ex43 : x43 = ((4722366482869645:ℤ):ℝ)/((4722366482869645213696:ℕ):ℝ))
    (g6 : x43 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x43 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x27 - s2))
    (ey1 : y1 = (u1 * y0))
    : x39 = y1 := by
  rcases lt_or_ge x13 x12 with c0 | c0
  · have h15 : x19 = 0 := by linear_combination (ex19a c0) + ex13
    have h16 : (0:ℝ) ≤ 0 := by norm_num
    have h17 : x19 ≤ x13 := by linear_combination h16 + h15 - ex13
    have h18 : x38 = 0 := by linear_combination (ex38b h17) + ex13
    have h19 : x39 = 0 := by linear_combination ex39 - h18
    have h20 : y0 = 0 := by linear_combination ey0 + (ex27b h17)
    have h21 : y1 = 0 := by linear_combination ey1 + (u1)*h20
    have h22 : x39 = y1 := by linear_combination h19 - h21
    exact h22
  · rcases lt_or_ge x13 x19 with c1 | c1
    · rcases lt_or_ge x13 x20 with c2 | c2
      · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex43
        have h8 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u1 := by linear_combination g8 - ex43
        have h18 : x21 = -s1*u1*x16 + s2*u1*x16 := by linear_combination ex21 + (x18)*ex10 + (-s1 + s2)*ex18
        have h19 : x22 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination ex22 + h18
        have h20 : x36 = u0*u1*x16 := by linear_combination ex36 + (u0)*ex18
        have h21 : x37 = -s1*u0*u1*x16 + s2*u0*u1*x16 := by linear_combination ex37 + (x36)*ex10 + (-s1 + s2)*h20
        have h22 : x25 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination (ex25a c2) + h19
        have h23 : x27 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination (ex27a c1) + h22
        have h24 : y0 = s1 - s1*u1*x16 - s2 + s2*u1*x16 := by linear_combination ey0 + h23
        have h25 : x38 = -s1*u0*u1*x16 + s2*u0*u1*x16 := by linear_combination (ex38a c1) + h21
        have h26 : x39 = s1*u0*u1*x16 - s2*u0*u1*x16 := by linear_combination ex39 - h25
        have h27 : y1 = s1*u1 - s1*u1^(2:ℕ)*x16 - s2*u1 + s2*u1^(2:ℕ)*x16 := by linear_combination ey1 + (u1)*h24
        have h28 : (0:ℝ) < u0 := by linear_combination h6
        have h29 : (0:ℝ) < u1 := by linear_combination h8
        have h30 : (0:ℝ) < x15 := by linear_combination h28 + h29 - ex15
        have h31 : (0:ℝ) < u0 + u1 := by linear_combination h30 + ex15
        have h32 : (u0 + u1)*x16 = 1 := by linear_combination (rcp_rel ex16 h30.ne') + (-x16)*ex15
        have h33 : u0*u1*x16 - u1 + u1^(2:ℕ)*x16 = 0 := zero_of_mul (pow_pos h31 1).ne' (by linear_combination ((u0*u1 + u1^(2:ℕ))*(u0 + u1)^(0:ℕ)*(((u0 + u1)*x16)^(0:ℕ)))*h32)
        have h34 : s1*u0*u1*x16 - s1*u1 + s1*u1^(2:ℕ)*x16 - s2*u0*u1*x16 + s2*u1 - s2*u1^(2:ℕ)*x16 = 0 := by linear_combination (s1 - s2)*h33
        have h35 : x39 = y1 := by linear_combination h26 - h27 + h34
        exact h35
      · have h18 : x23 = -s1*u0*x16 + s2*u0*x16 := by linear_combination ex23 + (x17)*ex10 + (-s1 + s2)*ex17
        have h19 : x24 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination ex24 - h18
        have h20 : x36 = u0*u1*x16 := by linear_combination ex36 + (u0)*ex18
        have h21 : x37 = -s1*u0*u1*x16 + s2*u0*u1*x16 := by linear_combination ex37 + (x36)*ex10 + (-s1 + s2)*h20
        have h22 : x25 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination (ex25b c2) + h19
        have h23 : x27 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination (ex27a c1) + h22
        have h24 : y0 = s1*u0*x16 - s2*u0*x16 := by linear_combination ey0 + h23
        have h25 : x38 = -s1*u0*u1*x16 + s2*u0*u1*x16 := by linear_combination (ex38a c1) + h21
        have h26 : x39 = s1*u0*u1*x16 - s2*u0*u1*x16 := by linear_combination ex39 - h25
        have h27 : y1 = s1*u0*u1*x16 - s2*u0*u1*x16 := by linear_combination ey1 + (u1)*h24
        have h28 : x39 = y1 := by linear_combination h26 - h27
        exact h28
    · have h17 : x38 = 0 := by linear_combination (ex38b c1) + ex13
      have h18 : x39 = 0 := by linear_combination ex39 - h17
      have h19 : y0 = 0 := by linear_combination ey0 + (ex27b c1)
      have h20 : y1 = 0 := by linear_combination ey1 + (u1)*h19
      have h21 : x39 = y1 := by linear_combination h18 - h20
      exact h21

/-- impulse on the plane -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 6) = ((u 1) * ((n 2) - (s 2)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.state wf s u 2 rfl)]
  exact core4 (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 27) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 43) _ _ (Graph.row wf s u 0 10 (.bin .sub 2 1) rfl rfl) (Graph.row wf s u 3 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 15 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 6 16 (.una .rcp 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 8 16) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 19 (.ite .gt 12 13 13 10) rfl rfl) h) (Graph.row wf s u 11 21 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 12 22 (.bin .add 1 21) rfl rfl) (Graph.row wf s u 13 23 (.bin .mul 10 17) rfl rfl) (Graph.row wf s u 14 24 (.bin .sub 2 23) rfl rfl) (fun h => ite_yes (Graph.row wf s u 15 25 (.ite .gt 20 13 22 24) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 15 25 (.ite .gt 20 13 22 24) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 17 27 (.ite .gt 19 13 25 2) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 27 (.ite .gt 19 13 25 2) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 26 36 (.bin .mul 7 18) rfl rfl) (Graph.row wf s u 27 37 (.bin .mul 10 36) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 38 (.ite .gt 19 13 37 13) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 38 (.ite .gt 19 13 37 13) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 39 (.una .neg 38) rfl rfl) (Graph.row wf s u 33 43 (.lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696) rfl rfl) (h.get 6 ⟨.ge, 7, 43⟩ rfl) (h.get 8 ⟨.ge, 8, 43⟩ rfl) rfl rfl

theorem core5 (x38 x39 y0 y1 : ℝ)
    (ex39 : x39 = (-x38))
    (ey0 : y0 = (x38 + x39))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 = y1 := by
  have h16 : y0 = 0 := by linear_combination ey0 + ex39
  have h17 : y0 = y1 := by linear_combination h16 - ey1
  exact h17

/-- action and reaction -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((n 5) + (n 6)) = (0:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 38) (g.valR s u 39) _ (0:ℝ) (Graph.row wf s u 29 39 (.una .neg 38) rfl rfl) rfl (by norm_num)

theorem core6 (s1 s2 u0 u1 x10 x12 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x43 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex10 : x10 = (s2 - s1))
    (ex13 : x13 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (u0 + u1))
    (ex16 : x16 = x15⁻¹)
    (ex17 : x17 = (u0 * x16))
    (ex18 : x18 = (u1 * x16))
    (ex19a : x13 < x12 → x19 = x13)
    (ex19b : x12 ≤ x13 → x19 = x10)
    (ex21 : x21 = (x10 * x18))
    (ex22 : x22 = (s1 + x21))
    (ex23 : x23 = (x10 * x17))
    (ex24 : x24 = (s2 - x23))
    (ex25a : x13 < x20 → x25 = x22)
    (ex25b : x20 ≤ x13 → x25 = x24)
    (ex26a : x13 < x19 → x26 = x25)
    (ex26b : x19 ≤ x13 → x26 = s1)
    (ex27a : x13 < x19 → x27 = x25)
    (ex27b : x19 ≤ x13 → x27 = s2)
    (ex43 : x43 = ((4722366482869645:ℤ):ℝ)/((4722366482869645213696:ℕ):ℝ))
    (g6 : x43 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x43 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x26 * u0))
    (ey1 : y1 = (x27 * u1))
    (ey2 : y2 = (x26 * y0))
    (ey3 : y3 = (x27 * y1))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s1 * u0))
    (ey6 : y6 = (s2 * u1))
    (ey7 : y7 = (s1 * y5))
    (ey8 : y8 = (s2 * y6))
    (ey9 : y9 = (y7 + y8))
    : y4 ≤ y9 := by
  rcases lt_or_ge x13 x12 with c0 | c0
  · have h15 : x19 = 0 := by linear_combination (ex19a c0) + ex13
    have h16 : (0:ℝ) ≤ 0 := by norm_num
    have h17 : x19 ≤ x13 := by linear_combination h16 + h15 - ex13
    have h18 : y0 = s1*u0 := by linear_combination ey0 + (u0)*(ex26b h17)
    have h19 : y2 = s1^(2:ℕ)*u0 := by linear_combination ey2 + (y0)*(ex26b h17) + (s1)*h18
    have h20 : y1 = s2*u1 := by linear_combination ey1 + (u1)*(ex27b h17)
    have h21 : y3 = s2^(2:ℕ)*u1 := by linear_combination ey3 + (y1)*(ex27b h17) + (s2)*h20
    have h22 : y4 = s1^(2:ℕ)*u0 + s2^(2:ℕ)*u1 := by linear_combination ey4 + h19 + h21
    have h23 : y7 = s1^(2:ℕ)*u0 := by linear_combination ey7 + (s1)*ey5
    have h24 : y8 = s2^(2:ℕ)*u1 := by linear_combination ey8 + (s2)*ey6
    have h25 : y9 = s1^(2:ℕ)*u0 + s2^(2:ℕ)*u1 := by linear_combination ey9 + h23 + h24
    have h26 : y4 ≤ y9 := by linear_combination h16 + h22 - h25
    exact h26
  · rcases lt_or_ge x13 x19 with c1 | c1
    · rcases lt_or_ge x13 x20 with c2 | c2
      · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex43
        have h8 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u1 := by linear_combination g8 - ex43
        have h15 : x19 = -s1 + s2 := by linear_combination (ex19b c0) + ex10
        have h16 : (0:ℝ) < -s1 + s2 := by linear_combination c1 - ex13 + h15
        have h18 : x21 = -s1*u1*x16 + s2*u1*x16 := by linear_combination ex21 + (x18)*ex10 + (-s1 + s2)*ex18
        have h19 : x22 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination ex22 + h18
        have h20 : x25 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination (ex25a c2) + h19
        have h21 : x26 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination (ex26a c1) + h20
        have h22 : y0 = s1*u0 - s1*u0*u1*x16 + s2*u0*u1*x16 := by linear_combination ey0 + (u0)*h21
        have h23 : y2 = 2*s1*s2*u0*u1*x16 - 2*s1*s2*u0*u1^(2:ℕ)*x16^(2:ℕ) + s1^(2:ℕ)*u0 - 2*s1^(2:ℕ)*u0*u1*x16 + s1^(2:ℕ)*u0*u1^(2:ℕ)*x16^(2:ℕ) + s2^(2:ℕ)*u0*u1^(2:ℕ)*x16^(2:ℕ) := by linear_combination ey2 + (y0)*h21 + (s1 - s1*u1*x16 + s2*u1*x16)*h22
        have h24 : x27 = s1 - s1*u1*x16 + s2*u1*x16 := by linear_combination (ex27a c1) + h20
        have h25 : y1 = s1*u1 - s1*u1^(2:ℕ)*x16 + s2*u1^(2:ℕ)*x16 := by linear_combination ey1 + (u1)*h24
        have h26 : y3 = 2*s1*s2*u1^(2:ℕ)*x16 - 2*s1*s2*u1^(3:ℕ)*x16^(2:ℕ) + s1^(2:ℕ)*u1 - 2*s1^(2:ℕ)*u1^(2:ℕ)*x16 + s1^(2:ℕ)*u1^(3:ℕ)*x16^(2:ℕ) + s2^(2:ℕ)*u1^(3:ℕ)*x16^(2:ℕ) := by linear_combination ey3 + (y1)*h24 + (s1 - s1*u1*x16 + s2*u1*x16)*h25
        have h27 : y4 = 2*s1*s2*u0*u1*x16 - 2*s1*s2*u0*u1^(2:ℕ)*x16^(2:ℕ) + 2*s1*s2*u1^(2:ℕ)*x16 - 2*s1*s2*u1^(3:ℕ)*x16^(2:ℕ) + s1^(2:ℕ)*u0 - 2*s1^(2:ℕ)*u0*u1*x16 + s1^(2:ℕ)*u0*u1^(2:ℕ)*x16^(2:ℕ) + s1^(2:ℕ)*u1 - 2*s1^(2:ℕ)*u1^(2:ℕ)*x16 + s1^(2:ℕ)*u1^(3:ℕ)*x16^(2:ℕ) + s2^(2:ℕ)*u0*u1^(2:ℕ)*x16^(2:ℕ) + s2^(2:ℕ)*u1^(3:ℕ)*x16^(2:ℕ) := by linear_combination ey4 + h23 + h26
        have h28 : y7 = s1^(2:ℕ)*u0 := by linear_combination ey7 + (s1)*ey5
        have h29 : y8 = s2^(2:ℕ)*u1 := by linear_combination ey8 + (s2)*ey6
        have h30 : y9 = s1^(2:ℕ)*u0 + s2^(2:ℕ)*u1 := by linear_combination ey9 + h28 + h29
        have h31 : (0:ℝ) < u1 := by linear_combination h8
        have h32 : (0:ℝ) < u0 := by linear_combination h6
        have h33 : (0:ℝ) < x15 := by linear_combination h32 + h31 - ex15
        have h34 : (0:ℝ) < u0 + u1 := by linear_combination h33 + ex15
        have h35 : (u0 + u1)*x16 = 1 := by linear_combination (rcp_rel ex16 h33.ne') + (-x16)*ex15
        have h36 : (0:ℝ) ≤ -s1*u0 - s1*u1 + s2*u0 + s2*u1 := by linear_combination (mul_nonneg h16.le h34.le)
        have h37 : (0:ℝ) ≤ -2*s1*s2*u0 - 2*s1*s2*u1 + s1^(2:ℕ)*u0 + s1^(2:ℕ)*u1 + s2^(2:ℕ)*u0 + s2^(2:ℕ)*u1 := by linear_combination (mul_nonneg h16.le h36)
        have h38 : (0:ℝ) ≤ -2*s1*s2*u0*u1^(2:ℕ) - 2*s1*s2*u0^(2:ℕ)*u1 + s1^(2:ℕ)*u0*u1^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*u1 + s2^(2:ℕ)*u0*u1^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ)*u1 := by linear_combination (mul_nonneg (mul_pos h32 h31).le h37)
        have h39 : (0:ℝ) ≤ -2*s1*s2*u0*u1*x16 + 2*s1*s2*u0*u1^(2:ℕ)*x16^(2:ℕ) - 2*s1*s2*u1^(2:ℕ)*x16 + 2*s1*s2*u1^(3:ℕ)*x16^(2:ℕ) + 2*s1^(2:ℕ)*u0*u1*x16 - s1^(2:ℕ)*u0*u1^(2:ℕ)*x16^(2:ℕ) - s1^(2:ℕ)*u1 + 2*s1^(2:ℕ)*u1^(2:ℕ)*x16 - s1^(2:ℕ)*u1^(3:ℕ)*x16^(2:ℕ) - s2^(2:ℕ)*u0*u1^(2:ℕ)*x16^(2:ℕ) + s2^(2:ℕ)*u1 - s2^(2:ℕ)*u1^(3:ℕ)*x16^(2:ℕ) := nonneg_of_mul (pow_pos h34 2) (by linear_combination h38 + (-((-2*s1*s2*u0*u1 - 2*s1*s2*u1^(2:ℕ) + 2*s1^(2:ℕ)*u0*u1 + 2*s1^(2:ℕ)*u1^(2:ℕ))*(u0 + u1)^(1:ℕ)*(((u0 + u1)*x16)^(0:ℕ)) + (2*s1*s2*u0*u1^(2:ℕ) + 2*s1*s2*u1^(3:ℕ) - s1^(2:ℕ)*u0*u1^(2:ℕ) - s1^(2:ℕ)*u1^(3:ℕ) - s2^(2:ℕ)*u0*u1^(2:ℕ) - s2^(2:ℕ)*u1^(3:ℕ))*(u0 + u1)^(0:ℕ)*(((u0 + u1)*x16)^(0:ℕ) + ((u0 + u1)*x16)^(1:ℕ))))*h35)
        have h40 : y4 ≤ y9 := by linear_combination h39 + h27 - h30
        exact h40
      · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex43
        have h8 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u1 := by linear_combination g8 - ex43
        have h15 : x19 = -s1 + s2 := by linear_combination (ex19b c0) + ex10
        have h16 : (0:ℝ) < -s1 + s2 := by linear_combination c1 - ex13 + h15
        have h18 : x23 = -s1*u0*x16 + s2*u0*x16 := by linear_combination ex23 + (x17)*ex10 + (-s1 + s2)*ex17
        have h19 : x24 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination ex24 - h18
        have h20 : x25 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination (ex25b c2) + h19
        have h21 : x26 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination (ex26a c1) + h20
        have h22 : y0 = s1*u0^(2:ℕ)*x16 + s2*u0 - s2*u0^(2:ℕ)*x16 := by linear_combination ey0 + (u0)*h21
        have h23 : y2 = 2*s1*s2*u0^(2:ℕ)*x16 - 2*s1*s2*u0^(3:ℕ)*x16^(2:ℕ) + s1^(2:ℕ)*u0^(3:ℕ)*x16^(2:ℕ) + s2^(2:ℕ)*u0 - 2*s2^(2:ℕ)*u0^(2:ℕ)*x16 + s2^(2:ℕ)*u0^(3:ℕ)*x16^(2:ℕ) := by linear_combination ey2 + (y0)*h21 + (s1*u0*x16 + s2 - s2*u0*x16)*h22
        have h24 : x27 = s1*u0*x16 + s2 - s2*u0*x16 := by linear_combination (ex27a c1) + h20
        have h25 : y1 = s1*u0*u1*x16 - s2*u0*u1*x16 + s2*u1 := by linear_combination ey1 + (u1)*h24
        have h26 : y3 = 2*s1*s2*u0*u1*x16 - 2*s1*s2*u0^(2:ℕ)*u1*x16^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*u1*x16^(2:ℕ) - 2*s2^(2:ℕ)*u0*u1*x16 + s2^(2:ℕ)*u0^(2:ℕ)*u1*x16^(2:ℕ) + s2^(2:ℕ)*u1 := by linear_combination ey3 + (y1)*h24 + (s1*u0*x16 + s2 - s2*u0*x16)*h25
        have h27 : y4 = 2*s1*s2*u0*u1*x16 - 2*s1*s2*u0^(2:ℕ)*u1*x16^(2:ℕ) + 2*s1*s2*u0^(2:ℕ)*x16 - 2*s1*s2*u0^(3:ℕ)*x16^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*u1*x16^(2:ℕ) + s1^(2:ℕ)*u0^(3:ℕ)*x16^(2:ℕ) + s2^(2:ℕ)*u0 - 2*s2^(2:ℕ)*u0*u1*x16 + s2^(2:ℕ)*u0^(2:ℕ)*u1*x16^(2:ℕ) - 2*s2^(2:ℕ)*u0^(2:ℕ)*x16 + s2^(2:ℕ)*u0^(3:ℕ)*x16^(2:ℕ) + s2^(2:ℕ)*u1 := by linear_combination ey4 + h23 + h26
        have h28 : y7 = s1^(2:ℕ)*u0 := by linear_combination ey7 + (s1)*ey5
        have h29 : y8 = s2^(2:ℕ)*u1 := by linear_combination ey8 + (s2)*ey6
        have h30 : y9 = s1^(2:ℕ)*u0 + s2^(2:ℕ)*u1 := by linear_combination ey9 + h28 + h29
        have h31 : (0:ℝ) < u0 := by linear_combination h6
        have h32 : (0:ℝ) < u1 := by linear_combination h8
        have h33 : (0:ℝ) < x15 := by linear_combination h31 + h32 - ex15
        have h34 : (0:ℝ) < u0 + u1 := by linear_combination h33 + ex15
        have h35 : (u0 + u1)*x16 = 1 := by linear_combination (rcp_rel ex16 h33.ne') + (-x16)*ex15
        have h36 : (0:ℝ) ≤ -s1*u0 - s1*u1 + s2*u0 + s2*u1 := by linear_combination (mul_nonneg h16.le h34.le)
        have h37 : (0:ℝ) ≤ -2*s1*s2*u0 - 2*s1*s2*u1 + s1^(2:ℕ)*u0 + s1^(2:ℕ)*u1 + s2^(2:ℕ)*u0 + s2^(2:ℕ)*u1 := by linear_combination (mul_nonneg h16.le h36)
        have h38 : (0:ℝ) ≤ -2*s1*s2*u0*u1^(2:ℕ) - 2*s1*s2*u0^(2:ℕ)*u1 + s1^(2:ℕ)*u0*u1^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ)*u1 + s2^(2:ℕ)*u0*u1^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ)*u1 := by linear_combination (mul_nonneg (mul_pos h31 h32).le h37)
        have h39 : (0:ℝ) ≤ -2*s1*s2*u0*u1*x16 + 2*s1*s2*u0^(2:ℕ)*u1*x16^(2:ℕ) - 2*s1*s2*u0^(2:ℕ)*x16 + 2*s1*s2*u0^(3:ℕ)*x16^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0^(2:ℕ)*u1*x16^(2:ℕ) - s1^(2:ℕ)*u0^(3:ℕ)*x16^(2:ℕ) - s2^(2:ℕ)*u0 + 2*s2^(2:ℕ)*u0*u1*x16 - s2^(2:ℕ)*u0^(2:ℕ)*u1*x16^(2:ℕ) + 2*s2^(2:ℕ)*u0^(2:ℕ)*x16 - s2^(2:ℕ)*u0^(3:ℕ)*x16^(2:ℕ) := nonneg_of_mul (pow_pos h34 2) (by linear_combination h38 + (-((-2*s1*s2*u0*u1 - 2*s1*s2*u0^(2:ℕ) + 2*s2^(2:ℕ)*u0*u1 + 2*s2^(2:ℕ)*u0^(2:ℕ))*(u0 + u1)^(1:ℕ)*(((u0 + u1)*x16)^(0:ℕ)) + (2*s1*s2*u0^(2:ℕ)*u1 + 2*s1*s2*u0^(3:ℕ) - s1^(2:ℕ)*u0^(2:ℕ)*u1 - s1^(2:ℕ)*u0^(3:ℕ) - s2^(2:ℕ)*u0^(2:ℕ)*u1 - s2^(2:ℕ)*u0^(3:ℕ))*(u0 + u1)^(0:ℕ)*(((u0 + u1)*x16)^(0:ℕ) + ((u0 + u1)*x16)^(1:ℕ))))*h35)
        have h40 : y4 ≤ y9 := by linear_combination h39 + h27 - h30
        exact h40
    · have h17 : y0 = s1*u0 := by linear_combination ey0 + (u0)*(ex26b c1)
      have h18 : y2 = s1^(2:ℕ)*u0 := by linear_combination ey2 + (y0)*(ex26b c1) + (s1)*h17
      have h19 : y1 = s2*u1 := by linear_combination ey1 + (u1)*(ex27b c1)
      have h20 : y3 = s2^(2:ℕ)*u1 := by linear_combination ey3 + (y1)*(ex27b c1) + (s2)*h19
      have h21 : y4 = s1^(2:ℕ)*u0 + s2^(2:ℕ)*u1 := by linear_combination ey4 + h18 + h20
      have h22 : y7 = s1^(2:ℕ)*u0 := by linear_combination ey7 + (s1)*ey5
      have h23 : y8 = s2^(2:ℕ)*u1 := by linear_combination ey8 + (s2)*ey6
      have h24 : y9 = s1^(2:ℕ)*u0 + s2^(2:ℕ)*u1 := by linear_combination ey9 + h22 + h23
      have h25 : (0:ℝ) ≤ 0 := by norm_num
      have h26 : y4 ≤ y9 := by linear_combination h25 + h21 - h24
      exact h26

/-- energy is only lost -/
def Fact6 (s u n : Nat → ℝ) : Prop := (((n 1) * ((n 1) * (u 0))) + ((n 2) * ((n 2) * (u 1)))) ≤ (((s 1) * ((s 1) * (u 0))) + ((s 2) * ((s 2) * (u 1))))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core6 (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 8) (g.valR s u 10) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 43) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 10 (.bin .sub 2 1) rfl rfl) (Graph.row wf s u 3 13 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 15 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 6 16 (.una .rcp 15) rfl rfl) (Graph.row wf s u 7 17 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 8 16) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 19 (.ite .gt 12 13 13 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 9 19 (.ite .gt 12 13 13 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 11 21 (.bin .mul 10 18) rfl rfl) (Graph.row wf s u 12 22 (.bin .add 1 21) rfl rfl) (Graph.row wf s u 13 23 (.bin .mul 10 17) rfl rfl) (Graph.row wf s u 14 24 (.bin .sub 2 23) rfl rfl) (fun h => ite_yes (Graph.row wf s u 15 25 (.ite .gt 20 13 22 24) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 15 25 (.ite .gt 20 13 22 24) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 16 26 (.ite .gt 19 13 25 1) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 16 26 (.ite .gt 19 13 25 1) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 17 27 (.ite .gt 19 13 25 2) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 27 (.ite .gt 19 13 25 2) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 33 43 (.lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696) rfl rfl) (h.get 6 ⟨.ge, 7, 43⟩ rfl) (h.get 8 ⟨.ge, 8, 43⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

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

def gPlan : Near.Plan := (.leaf [.fwd 10 37])
def gStep : StepCert := ⟨100, gPlan, [(0, 624641, 63), (1, 665601, 62), (2, 665601, 62), (3, 921601, 62), (4, 921601, 62), (5, 292969, 41), (6, 292969, 41)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0)], [(9, 624641, 63), (15, 15625, 47), (16, 819201, 65), (17, 819201, 65), (28, 819201, 65)], false⟩
def gPlan0 : Near.Plan := (.branch [.fwd 10 37] (26) (.leaf [.fwd 26 2, .fwd 38 1]) (.leaf [.fwd 26 2, .fwd 38 2]))
def gPlan1 : Near.Plan := (.leaf [.fwd 10 37])
def gRun : RunCert := ⟨100, 1000, [0, 1, 1, 2, 3, 4, 5], false, [⟨[], [], gPlan0, [85849867896750705999, 0, 86017345508493548765, 86017345508493548765, 0, 0], [(1, [85849867896750705, 182958735461928924, 253327479639593471, 253327479639593471, 168884986626396002018914, 168884986626396002018914], [[1267650600228229401496703205376], [], [1267650600228229401496703205378], [1267650600228229401496703205378], [], []]), (0, [85849867896750705, 0, 253327479639593471, 253327479639593471, 0, 0], [[1267650600228229401496703205376], [], [1267650600228229401496703205378], [1267650600228229401496703205378], [], []])]⟩, ⟨[0, 1, 1, 3, 4, 5, 6], [], gPlan1, [85849867896750705999, 182958735461929923, 86017345508493548765, 86017345508493548765, 168884986626396002018914, 168884986626396002018914], [(1, [1407374883553293, 0, 28147497671065807, 28147497671065807, 0, 0], [[1267650600228229401496703205376], [0, 1267650600228229401496703205376], [1267650600228229401496703205378, 1267650600228229401565422682113], [1267650600228229401496703205378, 1267650600228229401565422682113], [], []])]⟩], [(0, 610001, 53), (1, 665601, 62), (2, 665601, 62), (3, 611191, 53), (4, 611191, 53), (5, 292969, 41), (6, 292969, 41)], [(0, 610001, 53), (1, 610001, 53), (2, 665601, 62), (3, 665601, 62), (4, 665601, 62), (5, 665601, 62), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0)], [(9, 610611, 53), (15, 15625, 47), (16, 819201, 65), (17, 819201, 65), (28, 819201, 65)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(624641, 63), (665601, 62), (665601, 62), (921601, 62), (921601, 62), (292969, 41), (292969, 41)], [(9, 624641, 63), (15, 15625, 47), (16, 819201, 65), (17, 819201, 65), (28, 819201, 65)], 1000, [(610001, 53), (665601, 62), (665601, 62), (611191, 53), (611191, 53), (292969, 41), (292969, 41)], [(9, 610611, 53), (15, 15625, 47), (16, 819201, 65), (17, 819201, 65), (28, 819201, 65)]⟩

theorem accepted : check g K c = true := by decide +kernel

theorem ranged : g.ranged = true := by decide +kernel

theorem oneStep : stepOk g gStep = true := by decide +kernel

theorem oneStepFits : bounds.fitsStep g gStep = true := by decide +kernel

theorem allSteps : runOk g gRun = true := by decide +kernel

theorem allStepsFits : bounds.fitsRun g gRun = true := by decide +kernel

theorem law : Verified K g Facts bounds :=
  verified (P := Facts) (n := bounds) accepted wf ranged facts oneStep oneStepFits allSteps allStepsFits

#print axioms law
#eval IO.println K.text

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open LeapLib.Law.KernelIR
def stepSource : Source := ⟨7, 3, 0, [
    .state 0,
    .state 1,
    .state 2,
    .inp 0,
    .inp 1,
    .inp 2,
    .bin .sub 2 1,
    .bin .mul 5 6,
    .bin .sub 0 7,
    .bin .add 3 4,
    .una .rcp 9,
    .bin .mul 3 10,
    .bin .mul 4 10,
    .una .neg 8,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 13 14,
    .bin .mul 1 5,
    .bin .mul 12 15,
    .bin .add 16 17,
    .bin .mul 2 5,
    .bin .mul 11 15,
    .bin .sub 19 20,
    .ite .gt 8 14 14 6,
    .bin .sub 3 4,
    .bin .mul 6 12,
    .bin .add 1 24,
    .bin .mul 6 11,
    .bin .sub 2 26,
    .ite .gt 23 14 25 27,
    .bin .mul 3 12,
    .bin .mul 6 29,
    .ite .gt 22 14 30 14,
    .bin .max 8 14,
    .ite .gt 22 14 28 1,
    .ite .gt 22 14 28 2,
    .una .neg 31,
    .lit 0x4024000000000000 (10) 1,
    .lit 0xc059000000000000 (-100) 1,
    .lit 0x4059000000000000 (100) 1,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x412e848000000000 (1000000) 1,
    .lit 0x3e112e0be826d695 (4835703278458517) 4835703278458516698824704,
    .lit 0x3ff0000000000000 (1) 1],
  [32, 33, 34, 18, 21, 31, 35], [⟨.ge, 0, 14⟩, ⟨.le, 0, 36⟩, ⟨.ge, 1, 37⟩, ⟨.le, 1, 38⟩, ⟨.ge, 2, 37⟩, ⟨.le, 2, 38⟩, ⟨.ge, 3, 39⟩, ⟨.le, 3, 40⟩, ⟨.ge, 4, 39⟩, ⟨.le, 4, 40⟩, ⟨.ge, 5, 41⟩, ⟨.le, 5, 42⟩]⟩
def stepIds : List Nat := [0, 1, 2, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 28, 13, 29, 30, 31, 32, 33, 34, 35, 19, 20, 21, 22, 23, 24, 25, 36, 37, 38, 14, 26, 27, 39, 40, 41, 42, 43, 44, 45, 46]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
