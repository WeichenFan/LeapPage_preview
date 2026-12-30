import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 2, [
    .lit 0x0000000000000000 (0) 1,
    .bin .mul 1 4,
    .bin .mul 2 5,
    .bin .add 7 8,
    .lit 0x3ff6666666666666 (7) 5,
    .bin .mul 3 10,
    .una .rcp 0,
    .bin .mul 11 12,
    .una .sqrt 13,
    .lit 0x3fe3333333333333 (3) 5,
    .bin .mul 9 15,
    .bin .mul 14 14,
    .bin .mul 16 16,
    .bin .add 17 18,
    .una .sqrt 19,
    .bin .add 16 20,
    .bin .mul 0 9,
    .bin .mul 21 22,
    .bin .add 3 23,
    .lit 0x3fc999999999999a (1) 5,
    .bin .mul 9 25,
    .una .rcp 14,
    .bin .mul 26 27,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 28 29,
    .bin .max 30 6,
    .bin .mul 3 31,
    .bin .mul 31 31,
    .bin .mul 32 33,
    .bin .mul 33 33,
    .bin .mul 34 35,
    .ite .gt 9 6 24 36,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0xbff0000000000000 (-1) 1],
  [6, 37, 6, 6], [⟨.ge, 0, 29⟩, ⟨.le, 0, 38⟩, ⟨.ge, 1, 39⟩, ⟨.le, 1, 38⟩, ⟨.ge, 2, 39⟩, ⟨.le, 2, 38⟩, ⟨.ge, 3, 29⟩, ⟨.le, 3, 38⟩, ⟨.ge, 4, 40⟩, ⟨.le, 4, 29⟩, ⟨.ge, 5, 40⟩, ⟨.le, 5, 29⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 75, 143, 32, [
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
    .madw 7 1 32 5,
    .ldF 139 7 0,
    .ldF 140 7 8,
    .ldF 136 7 16,
    .ldF 135 7 24,
    .cvta 13 2,
    .madw 15 1 16 13,
    .ldF 20 15 0,
    .ldF 21 15 8,
    .immF 27 13830554455654793216,
    .bit .ge 15 20 27,
    .imm32 74 1,
    .and32 16 74 15,
    .immF 29 4607182418800017408,
    .bit .le 19 20 29,
    .and32 20 16 19,
    .bit .ge 23 21 27,
    .and32 24 20 23,
    .bit .le 27 21 29,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 74 1,
    .imm32 72 0,
    .movF 137 140,
    .movF 138 139], .next⟩,
  ⟨some 3, true, [
    .and32 34 74 28,
    .bin .mul 30 137 20,
    .bin .mul 33 136 21,
    .bin .add 36 30 33,
    .immF 41 4608983858650965606,
    .bin .mul 39 135 41,
    .una .rcp 42 138,
    .bin .mul 44 39 42,
    .una .sqrt 47 44,
    .immF 51 4603579539098121011,
    .bin .mul 49 36 51,
    .bin .mul 52 47 47,
    .bin .mul 55 49 49,
    .bin .add 58 52 55,
    .una .sqrt 61 58,
    .bin .add 63 49 61,
    .bin .mul 66 138 36,
    .bin .mul 69 63 66,
    .bin .add 72 135 69,
    .immF 77 4596373779694328218,
    .bin .mul 75 36 77,
    .una .rcp 78 47,
    .bin .mul 80 75 78,
    .immF 122 4607182418800017408,
    .bin .add 83 80 122,
    .immF 139 0,
    .bin .max 86 83 139,
    .bin .mul 89 135 86,
    .bin .mul 92 86 86,
    .bin .mul 95 89 92,
    .bin .mul 98 92 92,
    .bin .mul 101 95 98,
    .sel .gt 140 36 139 72 101,
    .bit .ge 37 138 122,
    .and32 38 34 37,
    .immF 124 4620693217682128896,
    .bit .le 41 138 124,
    .and32 42 38 41,
    .immF 118 13844065254536904704,
    .bit .ge 45 137 118,
    .and32 46 42 45,
    .bit .le 49 137 124,
    .and32 50 46 49,
    .bit .ge 53 136 118,
    .and32 54 50 53,
    .bit .le 57 136 124,
    .and32 58 54 57,
    .bit .ge 61 135 122,
    .and32 62 58 61,
    .bit .le 65 135 124,
    .and32 74 62 65,
    .add32 72 72 1,
    .setpR .lt 3 72 8,
    .movF 135 139,
    .movF 136 139,
    .movF 137 140,
    .movF 138 139], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 19 3,
    .madw 21 1 32 19,
    .cvta 23 4,
    .madw 25 1 4 23,
    .stF 21 0 139,
    .stF 21 8 140,
    .stF 21 16 136,
    .stF 21 24 135,
    .st32 25 0 74], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 10, 15, 25, 29, 38, 39, 40],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 0, 8, 0, 0, 0, 9, 0, 10, 0, 11, 0, 0],
  [0, 0, 0, 0],
  [0, 7, 8, 9, 0, 11, 12, 13, 14, 0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 0, 26, 27, 28, 0, 30, 0, 31, 32, 33, 34, 35, 36, 37, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(137, (.val 1)), (20, (.val 4)), (136, (.val 2)), (21, (.val 5)), (135, (.val 3)), (138, (.val 0))], [(74, (.flg true 0)), (28, (.flg false 3840)), (72, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(139, (.val 0)), (140, (.val 1)), (136, (.val 2)), (135, (.val 3))], [(1, .env), (74, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (x6 y0 : ℝ)
    (ex6 : x6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : x6 = y0 := by
  have h0 : x6 = y0 := by linear_combination ex6 - ey0
  exact h0

/-- zero mass flux -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = (0:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 6) (0:ℝ) (Graph.row wf s u 0 6 (.lit 0x0000000000000000 (0) 1) rfl rfl) (by norm_num)

theorem core1 (x6 y0 : ℝ)
    (ex6 : x6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : x6 = y0 := by
  have h0 : x6 = y0 := by linear_combination ex6 - ey0
  exact h0

/-- zero tangential momentum flux -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 2) = (0:ℝ)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 6) (0:ℝ) (Graph.row wf s u 0 6 (.lit 0x0000000000000000 (0) 1) rfl rfl) (by norm_num)

theorem core2 (x6 y0 : ℝ)
    (ex6 : x6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : x6 = y0 := by
  have h0 : x6 = y0 := by linear_combination ex6 - ey0
  exact h0

/-- zero energy flux -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 3) = (0:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 6) (0:ℝ) (Graph.row wf s u 0 6 (.lit 0x0000000000000000 (0) 1) rfl rfl) (by norm_num)

theorem core3 (s0 s1 s2 s3 u0 u1 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x29 x30 x31 x32 x33 x34 x35 x36 x37 y0 : ℝ)
    (ex6 : x6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (s1 * u0))
    (ex8 : x8 = (s2 * u1))
    (ex9 : x9 = (x7 + x8))
    (ex10 : x10 = ((7:ℤ):ℝ)/((5:ℕ):ℝ))
    (ex11 : x11 = (s3 * x10))
    (ex12 : x12 = s0⁻¹)
    (ex13 : x13 = (x11 * x12))
    (ex14 : x14 = √x13)
    (ex15 : x15 = ((3:ℤ):ℝ)/((5:ℕ):ℝ))
    (ex16 : x16 = (x9 * x15))
    (ex17 : x17 = (x14 * x14))
    (ex18 : x18 = (x16 * x16))
    (ex19 : x19 = (x17 + x18))
    (ex20 : x20 = √x19)
    (ex21 : x21 = (x16 + x20))
    (ex22 : x22 = (s0 * x9))
    (ex23 : x23 = (x21 * x22))
    (ex24 : x24 = (s3 + x23))
    (ex29 : x29 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31 : x31 = (max x30 x6))
    (ex32 : x32 = (s3 * x31))
    (ex33 : x33 = (x31 * x31))
    (ex34 : x34 = (x32 * x33))
    (ex35 : x35 = (x33 * x33))
    (ex36 : x36 = (x34 * x35))
    (ex37a : x6 < x9 → x37 = x24)
    (ex37b : x9 ≤ x6 → x37 = x36)
    (g0 : x29 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g6 : x29 ≤ s3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x37 := by
  rcases lt_or_ge x6 x9 with c0 | c0
  · have h0 : (0:ℝ) ≤ -1 + s0 := by linear_combination g0 - ex29
    have h6 : (0:ℝ) ≤ -1 + s3 := by linear_combination g6 - ex29
    have h12 : x9 = s1*u0 + s2*u1 := by linear_combination ex9 + ex7 + ex8
    have h13 : (0:ℝ) < s1*u0 + s2*u1 := by linear_combination c0 - ex6 + h12
    have h15 : x11 = 7/5*s3 := by linear_combination ex11 + (s3)*ex10
    have h16 : x13 = 7/5*s3*x12 := by linear_combination ex13 + (x12)*h15
    have h19 : (0:ℝ) < s3 := by linear_combination h6
    have h20 : (0:ℝ) < x10 := by linear_combination -ex10
    have h21 : (0:ℝ) < x11 := by linear_combination (mul_pos h19 h20) - ex11
    have h22 : (0:ℝ) < s0 := by linear_combination h0
    have h23 : (0:ℝ) < x12 := rcp_pos ex12 h22
    have h24 : (0:ℝ) < x13 := by linear_combination (mul_pos h21 h23) - ex13
    have h25 : (0:ℝ) < x14 := sqrt_pos' ex14 h24
    have h27 : (0:ℝ) < 7/5*s3*x12 := by linear_combination h24 + h16
    have h29 : (s0)*x12 = 1 := by linear_combination (rcp_rel ex12 h22.ne')
    have h30 : (0:ℝ) < 7/5*s3 := by linear_combination (mul_pos (pow_pos h22 1) h27) + ((7/5*s3)*(s0)^(0:ℕ)*(((s0)*x12)^(0:ℕ)))*h29
    have h34 : x16 = 3/5*s1*u0 + 3/5*s2*u1 := by linear_combination ex16 + (x15)*h12 + (s1*u0 + s2*u1)*ex15
    have h43 : x21 = 3/5*s1*u0 + 3/5*s2*u1 + x20 := by linear_combination ex21 + h34
    have h44 : x22 = s0*s1*u0 + s0*s2*u1 := by linear_combination ex22 + (s0)*h12
    have h45 : x23 = 6/5*s0*s1*s2*u0*u1 + s0*s1*u0*x20 + 3/5*s0*s1^(2:ℕ)*u0^(2:ℕ) + s0*s2*u1*x20 + 3/5*s0*s2^(2:ℕ)*u1^(2:ℕ) := by linear_combination ex23 + (x22)*h43 + (3/5*s1*u0 + 3/5*s2*u1 + x20)*h44
    have h46 : x24 = 6/5*s0*s1*s2*u0*u1 + s0*s1*u0*x20 + 3/5*s0*s1^(2:ℕ)*u0^(2:ℕ) + s0*s2*u1*x20 + 3/5*s0*s2^(2:ℕ)*u1^(2:ℕ) + s3 := by linear_combination ex24 + h45
    have h47 : x37 = 6/5*s0*s1*s2*u0*u1 + s0*s1*u0*x20 + 3/5*s0*s1^(2:ℕ)*u0^(2:ℕ) + s0*s2*u1*x20 + 3/5*s0*s2^(2:ℕ)*u1^(2:ℕ) + s3 := by linear_combination (ex37a c0) + h46
    have h48 : (0:ℝ) < x17 := by linear_combination (mul_pos h25 h25) - ex17
    have h49 : (0:ℝ) < x9 := by linear_combination h13 - h12
    have h50 : (0:ℝ) < x15 := by linear_combination -ex15
    have h51 : (0:ℝ) < x16 := by linear_combination (mul_pos h49 h50) - ex16
    have h52 : (0:ℝ) < x18 := by linear_combination (mul_pos h51 h51) - ex18
    have h53 : (0:ℝ) < x19 := by linear_combination h48 + h52 - ex19
    have h58 : (0:ℝ) < x20 := sqrt_pos' ex20 h53
    have h59 : (0:ℝ) ≤ 6/5*s0*s1*s2*u0*u1 + s0*s1*u0*x20 + 3/5*s0*s1^(2:ℕ)*u0^(2:ℕ) + s0*s2*u1*x20 + 3/5*s0*s2^(2:ℕ)*u1^(2:ℕ) + s3 := by linear_combination 5/7*h30 + (mul_pos (mul_pos h22 h58) h13) + 3/5*(mul_pos h22 (mul_pos h13 h13))
    have h60 : y0 ≤ x37 := by linear_combination h59 + ey0 - h47
    exact h60
  · have h6 : (0:ℝ) ≤ -1 + s3 := by linear_combination g6 - ex29
    have h20 : (0:ℝ) ≤ x31 := by linear_combination ((le_max_right _ _).trans_eq ex31.symm) - ex6
    have h21 : x34 = s3*x31^(3:ℕ) := by linear_combination ex34 + (x33)*ex32 + (s3*x31)*ex33
    have h22 : x35 = x31^(4:ℕ) := by linear_combination ex35 + (x33)*ex33 + (x31^(2:ℕ))*ex33
    have h23 : x36 = s3*x31^(7:ℕ) := by linear_combination ex36 + (x35)*h21 + (s3*x31^(3:ℕ))*h22
    have h24 : x37 = s3*x31^(7:ℕ) := by linear_combination (ex37b c0) + h23
    have h25 : (0:ℝ) < s3 := by linear_combination h6
    have h28 : (0:ℝ) ≤ s3*x31^(7:ℕ) := by linear_combination (mul_nonneg h25.le (pow_nonneg h20 7))
    have h29 : y0 ≤ x37 := by linear_combination h28 + ey0 - h24
    exact h29

/-- nonnegative wall pressure -/
def Fact3 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 1)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (0:ℝ) (Graph.row wf s u 0 6 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 7 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 2 8 (.bin .mul 2 5) rfl rfl) (Graph.row wf s u 3 9 (.bin .add 7 8) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x3ff6666666666666 (7) 5) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 6 12 (.una .rcp 0) rfl rfl) (Graph.row wf s u 7 13 (.bin .mul 11 12) rfl rfl) (Graph.row wf s u 8 14 (.una .sqrt 13) rfl rfl) (Graph.row wf s u 9 15 (.lit 0x3fe3333333333333 (3) 5) rfl rfl) (Graph.row wf s u 10 16 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 11 17 (.bin .mul 14 14) rfl rfl) (Graph.row wf s u 12 18 (.bin .mul 16 16) rfl rfl) (Graph.row wf s u 13 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 14 20 (.una .sqrt 19) rfl rfl) (Graph.row wf s u 15 21 (.bin .add 16 20) rfl rfl) (Graph.row wf s u 16 22 (.bin .mul 0 9) rfl rfl) (Graph.row wf s u 17 23 (.bin .mul 21 22) rfl rfl) (Graph.row wf s u 18 24 (.bin .add 3 23) rfl rfl) (Graph.row wf s u 23 29 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 25 31 (.bin .max 30 6) rfl rfl) (Graph.row wf s u 26 32 (.bin .mul 3 31) rfl rfl) (Graph.row wf s u 27 33 (.bin .mul 31 31) rfl rfl) (Graph.row wf s u 28 34 (.bin .mul 32 33) rfl rfl) (Graph.row wf s u 29 35 (.bin .mul 33 33) rfl rfl) (Graph.row wf s u 30 36 (.bin .mul 34 35) rfl rfl) (fun h => ite_yes (Graph.row wf s u 31 37 (.ite .gt 9 6 24 36) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 31 37 (.ite .gt 9 6 24 36) rfl rfl) (not_lt.2 h)) (h.get 0 ⟨.ge, 0, 29⟩ rfl) (h.get 6 ⟨.ge, 3, 29⟩ rfl) (by norm_num)

theorem core4 (s0 s3 y2 y8 y9 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 : ℝ)
    (ey8 : y8 = ((3:ℤ):ℝ)/((5:ℕ):ℝ))
    (ey9 : y9 = (y2 * y8))
    (ey14 : y14 = (y9 + y13))
    (ey15 : y15 = (s0 * y2))
    (ey16 : y16 = (y14 * y15))
    (ey17 : y17 = (s3 + y16))
    (ey18 : y18 = (y2 * y2))
    (ey19 : y19 = (s0 * y18))
    (ey20 : y20 = (y17 - s3))
    (ey21 : y21 = (y8 * y19))
    (ey22 : y22 = (y20 - y21))
    (ey23 : y23 = (y2 * y22))
    (ey24 : y24 = (y13 * y19))
    : y23 = y24 := by
  norm_num at ey8
  linear_combination (-1) * ey24 + ey23 + (y2) * ey22 + (-y2) * ey21 + (s0*y2^(3:ℕ) - y19*y2) * ey8 + (y2) * ey20 + (-y13 - 3/5*y2) * ey19 + (-s0*y13 - 3/5*s0*y2) * ey18 + (y2) * ey17 + (y2) * ey16 + (y14*y2) * ey15 + (s0*y2^(2:ℕ)) * ey14 + (s0*y2^(2:ℕ)) * ey9

/-- signed shock work -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((((s 1) * (u 0)) + ((s 2) * (u 1))) * ((((s 3) + ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)) + √((√(((s 3) * (7/5:ℝ)) * (s 0)⁻¹) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)) + (((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)) * ((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ))))) * ((s 0) * (((s 1) * (u 0)) + ((s 2) * (u 1)))))) - (s 3)) - ((3/5:ℝ) * ((s 0) * ((((s 1) * (u 0)) + ((s 2) * (u 1))) * (((s 1) * (u 0)) + ((s 2) * (u 1)))))))) = (√((√(((s 3) * (7/5:ℝ)) * (s 0)⁻¹) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)) + (((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)) * ((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)))) * ((s 0) * ((((s 1) * (u 0)) + ((s 2) * (u 1))) * (((s 1) * (u 0)) + ((s 2) * (u 1))))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 0 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 3) (((g.valR s u 1) * (g.valR s u 4)) + ((g.valR s u 2) * (g.valR s u 5))) (3/5:ℝ) _ √((√(((g.valR s u 3) * (7/5:ℝ)) * (g.valR s u 0)⁻¹) * √(((g.valR s u 3) * (7/5:ℝ)) * (g.valR s u 0)⁻¹)) + (((((g.valR s u 1) * (g.valR s u 4)) + ((g.valR s u 2) * (g.valR s u 5))) * (3/5:ℝ)) * ((((g.valR s u 1) * (g.valR s u 4)) + ((g.valR s u 2) * (g.valR s u 5))) * (3/5:ℝ)))) _ _ _ _ _ _ _ _ _ _ _ (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (s0 s3 y2 y8 y9 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 : ℝ)
    (ey8 : y8 = ((3:ℤ):ℝ)/((5:ℕ):ℝ))
    (ey9 : y9 = (y2 * y8))
    (ey11 : y11 = (y9 * y9))
    (ey14 : y14 = (y9 + y13))
    (ey15 : y15 = (s0 * y2))
    (ey16 : y16 = (y14 * y15))
    (ey17 : y17 = (s3 + y16))
    (ey18 : y18 = (y2 * y2))
    (ey19 : y19 = (s0 * y18))
    (ey20 : y20 = (y17 - s3))
    (ey21 : y21 = ((6:ℤ):ℝ)/((5:ℕ):ℝ))
    (ey22 : y22 = (y19 * y21))
    (ey23 : y23 = (y20 - y22))
    (ey24 : y24 = (y20 * y23))
    (ey25 : y25 = (y15 * y15))
    (ey26 : y26 = (y13 * y13))
    (ey27 : y27 = (y26 - y11))
    (ey28 : y28 = (y25 * y27))
    : y24 = y28 := by
  norm_num at ey21 ey8
  linear_combination (-1) * ey28 + (-y25) * ey27 + (-y25) * ey26 + (y11 - y13^(2:ℕ)) * ey25 + ey24 + (y20) * ey23 + (-y20) * ey22 + (-y19*y20) * ey21 + (-s3 + y17 - 6/5*y19 + y20) * ey20 + (6/5*s3 - 6/5*y17) * ey19 + (6/5*s0*s3 - 6/5*s0*y17) * ey18 + (-6/5*s0*y2^(2:ℕ) - s3 + y16 + y17) * ey17 + (-6/5*s0*y2^(2:ℕ) + y14*y15 + y16) * ey16 + (s0*y11*y2 - s0*y13^(2:ℕ)*y2 - 6/5*s0*y14*y2^(2:ℕ) + s0*y14^(2:ℕ)*y2 + y11*y15 - y13^(2:ℕ)*y15 + y14^(2:ℕ)*y15) * ey15 + (s0^(2:ℕ)*y13*y2^(2:ℕ) + s0^(2:ℕ)*y14*y2^(2:ℕ) + s0^(2:ℕ)*y2^(2:ℕ)*y9 - 6/5*s0^(2:ℕ)*y2^(3:ℕ)) * ey14 + (s0^(2:ℕ)*y2^(2:ℕ)) * ey11 + (2*s0^(2:ℕ)*y13*y2^(2:ℕ) + 2*s0^(2:ℕ)*y2^(2:ℕ)*y9 - 6/5*s0^(2:ℕ)*y2^(3:ℕ) + 2*s0^(2:ℕ)*y2^(3:ℕ)*y8) * ey9 + (2*s0^(2:ℕ)*y13*y2^(3:ℕ) + 2*s0^(2:ℕ)*y2^(4:ℕ)*y8) * ey8

/-- shock pressure product -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((((s 3) + ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)) + √((√(((s 3) * (7/5:ℝ)) * (s 0)⁻¹) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)) + (((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)) * ((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ))))) * ((s 0) * (((s 1) * (u 0)) + ((s 2) * (u 1)))))) - (s 3)) * ((((s 3) + ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)) + √((√(((s 3) * (7/5:ℝ)) * (s 0)⁻¹) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)) + (((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)) * ((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ))))) * ((s 0) * (((s 1) * (u 0)) + ((s 2) * (u 1)))))) - (s 3)) - (((s 0) * ((((s 1) * (u 0)) + ((s 2) * (u 1))) * (((s 1) * (u 0)) + ((s 2) * (u 1))))) * (6/5:ℝ)))) = ((((s 0) * (((s 1) * (u 0)) + ((s 2) * (u 1)))) * ((s 0) * (((s 1) * (u 0)) + ((s 2) * (u 1))))) * ((√((√(((s 3) * (7/5:ℝ)) * (s 0)⁻¹) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)) + (((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)) * ((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)))) * √((√(((s 3) * (7/5:ℝ)) * (s 0)⁻¹) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)) + (((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)) * ((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ))))) - (((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)) * ((((s 1) * (u 0)) + ((s 2) * (u 1))) * (3/5:ℝ)))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 3) (((g.valR s u 1) * (g.valR s u 4)) + ((g.valR s u 2) * (g.valR s u 5))) (3/5:ℝ) _ _ √((√(((g.valR s u 3) * (7/5:ℝ)) * (g.valR s u 0)⁻¹) * √(((g.valR s u 3) * (7/5:ℝ)) * (g.valR s u 0)⁻¹)) + (((((g.valR s u 1) * (g.valR s u 4)) + ((g.valR s u 2) * (g.valR s u 5))) * (3/5:ℝ)) * ((((g.valR s u 1) * (g.valR s u 4)) + ((g.valR s u 2) * (g.valR s u 5))) * (3/5:ℝ)))) _ _ _ _ _ _ _ (6/5:ℝ) _ _ _ _ _ _ _ (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core6 (s3 y12 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 : ℝ)
    (ey12 : y12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey16 : y16 = (s3 * y15))
    (ey17 : y17 = (y15 * y15))
    (ey18 : y18 = (y16 * y17))
    (ey19 : y19 = (y17 * y17))
    (ey20 : y20 = (y18 * y19))
    (ey21 : y21 = (s3 - y20))
    (ey22 : y22 = (y12 + y15))
    (ey23 : y23 = (y15 * y22))
    (ey24 : y24 = (y12 + y23))
    (ey25 : y25 = (y15 * y24))
    (ey26 : y26 = (y12 + y25))
    (ey27 : y27 = (y15 * y26))
    (ey28 : y28 = (y12 + y27))
    (ey29 : y29 = (y15 * y28))
    (ey30 : y30 = (y12 + y29))
    (ey31 : y31 = (y15 * y30))
    (ey32 : y32 = (y12 + y31))
    (ey33 : y33 = (y12 - y15))
    (ey34 : y34 = (s3 * y33))
    (ey35 : y35 = (y32 * y34))
    : y21 = y35 := by
  norm_num at ey12
  linear_combination (-1) * ey35 + (-y32) * ey34 + (-s3*y32) * ey33 + (-s3 + s3*y15^(6:ℕ) - s3*y32) * ey12 + (-s3 + s3*y15) * ey32 + (-s3 + s3*y15) * ey31 + (-s3*y15 + s3*y15^(2:ℕ)) * ey30 + (-s3*y15 + s3*y15^(2:ℕ)) * ey29 + (-s3*y15^(2:ℕ) + s3*y15^(3:ℕ)) * ey28 + (-s3*y15^(2:ℕ) + s3*y15^(3:ℕ)) * ey27 + (-s3*y15^(3:ℕ) + s3*y15^(4:ℕ)) * ey26 + (-s3*y15^(3:ℕ) + s3*y15^(4:ℕ)) * ey25 + (-s3*y15^(4:ℕ) + s3*y15^(5:ℕ)) * ey24 + (-s3*y15^(4:ℕ) + s3*y15^(5:ℕ)) * ey23 + (-s3*y15^(5:ℕ) + s3*y15^(6:ℕ)) * ey22 + ey21 + (-1) * ey20 + (-y18) * ey19 + (-y17^(2:ℕ)) * ey18 + (-y15^(2:ℕ)*y16*y17 - y15^(4:ℕ)*y16 - y16*y17^(2:ℕ)) * ey17 + (-y15^(6:ℕ)) * ey16

/-- fan pressure drop -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((s 3) - ((((s 3) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ))) * ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)))) * (((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ))) * ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)))))) = (((1:ℝ) + ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * ((1:ℝ) + ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * ((1:ℝ) + ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * ((1:ℝ) + ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * ((1:ℝ) + ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * ((1:ℝ) + (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ))))))))))))) * ((s 3) * ((1:ℝ) - (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)))))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core6 (g.valR s u 3) (1:ℝ) (max ((((((g.valR s u 1) * (g.valR s u 4)) + ((g.valR s u 2) * (g.valR s u 5))) * (1/5:ℝ)) * √(((g.valR s u 3) * (7/5:ℝ)) * (g.valR s u 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core7 (s3 y15 y16 y17 y18 y19 y20 y21 y22 y23 : ℝ)
    (ey16 : y16 = (s3 * y15))
    (ey17 : y17 = (y15 * y15))
    (ey18 : y18 = (y16 * y17))
    (ey19 : y19 = (y17 * y17))
    (ey20 : y20 = (y18 * y19))
    (ey21 : y21 = (y15 * y20))
    (ey22 : y22 = (y19 * y19))
    (ey23 : y23 = (s3 * y22))
    : y21 = y23 := by
  linear_combination (-1) * ey23 + (-s3) * ey22 + ey21 + (y15) * ey20 + (-s3*y17^(2:ℕ) - s3*y19 + y15*y18) * ey19 + (y15*y17^(2:ℕ)) * ey18 + (-s3*y15^(2:ℕ)*y17^(2:ℕ) - s3*y15^(4:ℕ)*y17 - s3*y15^(6:ℕ) - s3*y17^(3:ℕ) + y15*y16*y17^(2:ℕ) + y15^(3:ℕ)*y16*y17 + y15^(5:ℕ)*y16) * ey17 + (y15^(7:ℕ)) * ey16

/-- fan contact product -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * ((((s 3) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ))) * ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)))) * (((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ))) * ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)))))) = ((s 3) * ((((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ))) * ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)))) * (((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ))) * ((max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) * (max ((((((s 1) * (u 0)) + ((s 2) * (u 1))) * (1/5:ℝ)) * √(((s 3) * (7/5:ℝ)) * (s 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ))))))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 0 rfl)]
  exact core7 (g.valR s u 3) (max ((((((g.valR s u 1) * (g.valR s u 4)) + ((g.valR s u 2) * (g.valR s u 5))) * (1/5:ℝ)) * √(((g.valR s u 3) * (7/5:ℝ)) * (g.valR s u 0)⁻¹)⁻¹) + (1:ℝ)) (0:ℝ)) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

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

def gPlan : Near.Plan := (.branch [.fwd 6 35] (37) (.cut [.fwd 16 1, .fwd 21 4, .fwd 26 1, .fwd 28 1, .fwd 30 8] (16) (5070602400912917605986812821504) (.cut [.back 16, .fwd 16 1, .fwd 18 7, .fwd 26 1, .fwd 28 1, .fwd 30 8] (16) (2535301200456458802993406410752) (.leaf [.back 16, .fwd 16 1, .fwd 18 7, .fwd 26 1, .fwd 28 1, .fwd 30 8]) (.leaf [.back 16, .back 9, .fwd 18 7, .fwd 26 1, .fwd 28 1, .fwd 30 8])) (.leaf [.back 16, .back 9, .fwd 18 7, .fwd 26 1, .fwd 28 1, .fwd 30 8])) (.cut [.fwd 16 1, .fwd 21 4, .fwd 26 1, .fwd 28 1, .fwd 30 8] (14) (1267650600228229401496703205376) (.leaf [.back 14, .back 13, .back 11, .fwd 11 1, .fwd 13 2, .fwd 17 1, .fwd 19 3, .fwd 23 2, .fwd 27 2, .fwd 30 8]) (.leaf [.back 14, .fwd 14 1, .fwd 17 1, .fwd 19 3, .fwd 23 2, .fwd 27 2, .fwd 30 8])))
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 653003, 57), (2, 0, 0), (3, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0)], [(31, 524289, 67)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (653003, 57), (0, 0), (0, 0)], [(31, 524289, 67)], 1, [(0, 0), (653003, 57), (0, 0), (0, 0)], [(31, 524289, 67)]⟩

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
def stepSource : Source := ⟨4, 2, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .inp 0,
    .bin .mul 1 4,
    .inp 1,
    .bin .mul 2 6,
    .bin .add 5 7,
    .lit 0x3ff6666666666666 (7) 5,
    .bin .mul 3 9,
    .una .rcp 0,
    .bin .mul 10 11,
    .una .sqrt 12,
    .lit 0x3fe3333333333333 (3) 5,
    .bin .mul 8 14,
    .bin .mul 13 13,
    .bin .mul 15 15,
    .bin .add 16 17,
    .una .sqrt 18,
    .bin .add 15 19,
    .bin .mul 0 8,
    .bin .mul 20 21,
    .bin .add 3 22,
    .lit 0x3fc999999999999a (1) 5,
    .bin .mul 8 24,
    .una .rcp 13,
    .bin .mul 25 26,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 27 28,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 29 30,
    .bin .mul 3 31,
    .bin .mul 31 31,
    .bin .mul 32 33,
    .bin .mul 33 33,
    .bin .mul 34 35,
    .ite .gt 8 30 23 36,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0xbff0000000000000 (-1) 1],
  [30, 37, 30, 30], [⟨.ge, 0, 28⟩, ⟨.le, 0, 38⟩, ⟨.ge, 1, 39⟩, ⟨.le, 1, 38⟩, ⟨.ge, 2, 39⟩, ⟨.le, 2, 38⟩, ⟨.ge, 3, 28⟩, ⟨.le, 3, 38⟩, ⟨.ge, 4, 40⟩, ⟨.le, 4, 28⟩, ⟨.ge, 6, 40⟩, ⟨.le, 6, 28⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 6, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
