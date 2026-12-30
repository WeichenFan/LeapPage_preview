import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨7, 2, [
    .una .neg 2,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 9 10,
    .bin .mul 0 0,
    .bin .mul 1 1,
    .bin .add 12 13,
    .una .sqrt 14,
    .bin .mul 8 11,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 15 10 15 17,
    .bin .sub 15 16,
    .bin .max 19 10,
    .una .rcp 18,
    .bin .mul 20 21,
    .ite .gt 11 10 22 17,
    .bin .mul 0 23,
    .bin .mul 1 23,
    .bin .add 2 11,
    .bin .sub 0 24,
    .bin .mul 7 27,
    .bin .sub 1 25,
    .bin .mul 7 29,
    .bin .sub 2 26,
    .bin .mul 7 31,
    .bin .add 0 24,
    .bin .mul 28 33,
    .bin .add 1 25,
    .bin .mul 30 35,
    .bin .add 34 36,
    .bin .add 2 26,
    .bin .mul 32 38,
    .bin .add 37 39,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 40 41,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4000000000000000 (2) 1],
  [24, 25, 26, 28, 30, 32, 42], [⟨.ge, 0, 43⟩, ⟨.le, 0, 44⟩, ⟨.ge, 1, 45⟩, ⟨.le, 1, 44⟩, ⟨.ge, 2, 45⟩, ⟨.le, 2, 44⟩, ⟨.ge, 7, 46⟩, ⟨.le, 7, 47⟩, ⟨.ge, 8, 10⟩, ⟨.le, 8, 48⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 67, 167, 38, [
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
    .ldF 160 7 0,
    .ldF 161 7 8,
    .ldF 162 7 16,
    .ldF 163 7 24,
    .ldF 164 7 32,
    .ldF 165 7 40,
    .ldF 166 7 48,
    .cvta 16 2,
    .madw 18 1 16 16,
    .ldF 34 18 0,
    .ldF 35 18 8,
    .immF 37 4589168020290535424,
    .bit .ge 15 34 37,
    .imm32 66 1,
    .and32 16 66 15,
    .immF 39 4625196817309499392,
    .bit .le 19 34 39,
    .and32 20 16 19,
    .immF 41 0,
    .bit .ge 23 35 41,
    .and32 24 20 23,
    .immF 43 4611686018427387904,
    .bit .le 27 35 43,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 66 1,
    .imm32 64 0,
    .movF 157 162,
    .movF 158 161,
    .movF 159 160], .next⟩,
  ⟨some 3, true, [
    .and32 34 66 28,
    .una .neg 44 157,
    .immF 81 0,
    .bin .max 46 44 81,
    .bin .mul 49 159 159,
    .bin .mul 52 158 158,
    .bin .add 55 49 52,
    .una .sqrt 58 55,
    .bin .mul 60 35 46,
    .immF 83 4607182418800017408,
    .sel .gt 63 58 81 58 83,
    .bin .sub 68 58 60,
    .bin .max 71 68 81,
    .una .rcp 74 63,
    .bin .mul 76 71 74,
    .sel .gt 79 46 81 76 83,
    .bin .mul 160 159 79,
    .bin .mul 161 158 79,
    .bin .add 162 157 46,
    .bin .sub 93 159 160,
    .bin .mul 163 34 93,
    .bin .sub 99 158 161,
    .bin .mul 164 34 99,
    .bin .sub 105 157 162,
    .bin .mul 165 34 105,
    .bin .add 111 159 160,
    .bin .mul 114 163 111,
    .bin .add 117 158 161,
    .bin .mul 120 164 117,
    .bin .add 123 114 120,
    .bin .add 126 157 162,
    .bin .mul 129 165 126,
    .bin .add 132 123 129,
    .immF 137 4602678819172646912,
    .bin .mul 166 132 137,
    .immF 139 4598175219545276416,
    .bit .ge 37 159 139,
    .and32 38 34 37,
    .immF 149 4620693217682128896,
    .bit .le 41 159 149,
    .and32 42 38 41,
    .immF 147 13844065254536904704,
    .bit .ge 45 158 147,
    .and32 46 42 45,
    .bit .le 49 158 149,
    .and32 50 46 49,
    .bit .ge 53 157 147,
    .and32 54 50 53,
    .bit .le 57 157 149,
    .and32 66 54 57,
    .add32 64 64 1,
    .setpR .lt 3 64 8,
    .movF 157 162,
    .movF 158 161,
    .movF 159 160], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 22 3,
    .madw 24 1 56 22,
    .cvta 26 4,
    .madw 28 1 4 26,
    .stF 24 0 160,
    .stF 24 8 161,
    .stF 24 16 162,
    .stF 24 24 163,
    .stF 24 32 164,
    .stF 24 40 165,
    .stF 24 48 166,
    .st32 28 0 66], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[7, 8, 10, 17, 41, 43, 44, 45, 46, 47, 48],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 7, 8, 0, 6, 0, 0, 0, 7, 0, 0, 8, 0, 0, 9, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 9, 0, 11, 12, 13, 14, 15, 16, 0, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 0, 42, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(157, (.val 2)), (159, (.val 0)), (158, (.val 1)), (35, (.val 8)), (34, (.val 7))], [(66, (.flg true 0)), (28, (.flg false 960)), (64, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(160, (.val 0)), (161, (.val 1)), (162, (.val 2)), (163, (.val 3)), (164, (.val 4)), (165, (.val 5)), (166, (.val 6))], [(1, .env), (66, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 x23 x24 x27 x28 y0 y1 y2 : ℝ)
    (ex24 : x24 = (s0 * x23))
    (ex27 : x27 = (s0 - x24))
    (ex28 : x28 = (u0 * x27))
    (ey0 : y0 = (x24 * u0))
    (ey1 : y1 = (x28 + y0))
    (ey2 : y2 = (s0 * u0))
    : y1 = y2 := by
  have h18 : x27 = s0 - s0*x23 := by linear_combination ex27 - ex24
  have h19 : x28 = s0*u0 - s0*u0*x23 := by linear_combination ex28 + (u0)*h18
  have h20 : y0 = s0*u0*x23 := by linear_combination ey0 + (u0)*ex24
  have h26 : y1 = s0*u0 := by linear_combination ey1 + h19 + h20
  have h27 : y1 = y2 := by linear_combination h26 - ey2
  exact h27

/-- x momentum balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 3) + ((n 0) * (u 0))) = ((s 0) * (u 0))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 7) (g.valR s u 23) (g.valR s u 24) (g.valR s u 27) (g.valR s u 28) _ _ _ (Graph.row wf s u 15 24 (.bin .mul 0 23) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 0 24) rfl rfl) (Graph.row wf s u 19 28 (.bin .mul 7 27) rfl rfl) rfl rfl rfl

theorem core1 (s1 u0 x23 x25 x29 x30 y0 y1 y2 : ℝ)
    (ex25 : x25 = (s1 * x23))
    (ex29 : x29 = (s1 - x25))
    (ex30 : x30 = (u0 * x29))
    (ey0 : y0 = (x25 * u0))
    (ey1 : y1 = (x30 + y0))
    (ey2 : y2 = (s1 * u0))
    : y1 = y2 := by
  have h18 : x29 = s1 - s1*x23 := by linear_combination ex29 - ex25
  have h19 : x30 = s1*u0 - s1*u0*x23 := by linear_combination ex30 + (u0)*h18
  have h20 : y0 = s1*u0*x23 := by linear_combination ey0 + (u0)*ex25
  have h26 : y1 = s1*u0 := by linear_combination ey1 + h19 + h20
  have h27 : y1 = y2 := by linear_combination h26 - ey2
  exact h27

/-- y momentum balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 4) + ((n 1) * (u 0))) = ((s 1) * (u 0))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 7) (g.valR s u 23) (g.valR s u 25) (g.valR s u 29) (g.valR s u 30) _ _ _ (Graph.row wf s u 16 25 (.bin .mul 1 23) rfl rfl) (Graph.row wf s u 20 29 (.bin .sub 1 25) rfl rfl) (Graph.row wf s u 21 30 (.bin .mul 7 29) rfl rfl) rfl rfl rfl

theorem core2 (s2 u0 x11 x26 x31 x32 y0 y1 y2 : ℝ)
    (ex26 : x26 = (s2 + x11))
    (ex31 : x31 = (s2 - x26))
    (ex32 : x32 = (u0 * x31))
    (ey0 : y0 = (x26 * u0))
    (ey1 : y1 = (x32 + y0))
    (ey2 : y2 = (s2 * u0))
    : y1 = y2 := by
  have h6 : x31 = -x11 := by linear_combination ex31 - ex26
  have h7 : x32 = -u0*x11 := by linear_combination ex32 + (u0)*h6
  have h8 : y0 = s2*u0 + u0*x11 := by linear_combination ey0 + (u0)*ex26
  have h9 : y1 = s2*u0 := by linear_combination ey1 + h7 + h8
  have h10 : y1 = y2 := by linear_combination h9 - ey2
  exact h10

/-- z momentum balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 5) + ((n 2) * (u 0))) = ((s 2) * (u 0))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.state wf s u 2 rfl)]
  exact core2 (g.valR s u 2) (g.valR s u 7) (g.valR s u 11) (g.valR s u 26) (g.valR s u 31) (g.valR s u 32) _ _ _ (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (Graph.row wf s u 22 31 (.bin .sub 2 26) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 7 31) rfl rfl) rfl rfl rfl

theorem core3 (s2 x9 x10 x11 x26 y0 y1 : ℝ)
    (ex9 : x9 = (-s2))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (max x9 x10))
    (ex26 : x26 = (s2 + x11))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (max s2 y0))
    : x26 = y1 := by
  rcases lt_or_ge s2 y0 with c0 | c0
  · have h0 : (0:ℝ) < -s2 := by linear_combination c0 + ey0
    have h3 : x10 ≤ x9 := by linear_combination h0.le + ex10 - ex9
    have h4 : x11 = -s2 := by linear_combination (max_yes ex11 h3) + ex9
    have h5 : x26 = 0 := by linear_combination ex26 + h4
    have h6 : y1 = 0 := by linear_combination (max_no ey1 c0.le) + ey0
    have h7 : x26 = y1 := by linear_combination h5 - h6
    exact h7
  · have h0 : (0:ℝ) ≤ s2 := by linear_combination c0 - ey0
    have h3 : x9 ≤ x10 := by linear_combination h0 + ex9 - ex10
    have h4 : x11 = 0 := by linear_combination (max_no ex11 h3) + ex10
    have h5 : x26 = s2 := by linear_combination ex26 + h4
    have h6 : x26 = y1 := by linear_combination h5 - (max_yes ey1 c0)
    exact h6

/-- normal projection -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 2) = (max (s 2) (0:ℝ))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 2 rfl)]
  exact core3 (g.valR s u 2) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 26) (0:ℝ) _ (Graph.row wf s u 0 9 (.una .neg 2) rfl rfl) (Graph.row wf s u 1 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .max 9 10) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (by norm_num) rfl

theorem core4 (s0 s1 s2 u0 x11 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 : ℝ)
    (ex24 : x24 = (s0 * x23))
    (ex25 : x25 = (s1 * x23))
    (ex26 : x26 = (s2 + x11))
    (ex27 : x27 = (s0 - x24))
    (ex28 : x28 = (u0 * x27))
    (ex29 : x29 = (s1 - x25))
    (ex30 : x30 = (u0 * x29))
    (ex31 : x31 = (s2 - x26))
    (ex32 : x32 = (u0 * x31))
    (ex33 : x33 = (s0 + x24))
    (ex34 : x34 = (x28 * x33))
    (ex35 : x35 = (s1 + x25))
    (ex36 : x36 = (x30 * x35))
    (ex37 : x37 = (x34 + x36))
    (ex38 : x38 = (s2 + x26))
    (ex39 : x39 = (x32 * x38))
    (ex40 : x40 = (x37 + x39))
    (ex41 : x41 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex42 : x42 = (x40 * x41))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x42 * y0))
    (ey2 : y2 = (x24 * x24))
    (ey3 : y3 = (x25 * x25))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (x26 * x26))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (u0 * y6))
    (ey8 : y8 = (y1 + y7))
    (ey9 : y9 = (s0 * s0))
    (ey10 : y10 = (s1 * s1))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (s2 * s2))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (u0 * y13))
    : y8 = y14 := by
  have h18 : x27 = s0 - s0*x23 := by linear_combination ex27 - ex24
  have h19 : x28 = s0*u0 - s0*u0*x23 := by linear_combination ex28 + (u0)*h18
  have h20 : x29 = s1 - s1*x23 := by linear_combination ex29 - ex25
  have h21 : x30 = s1*u0 - s1*u0*x23 := by linear_combination ex30 + (u0)*h20
  have h24 : x31 = -x11 := by linear_combination ex31 - ex26
  have h25 : x32 = -u0*x11 := by linear_combination ex32 + (u0)*h24
  have h26 : x33 = s0 + s0*x23 := by linear_combination ex33 + ex24
  have h27 : x34 = s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x23^(2:ℕ) := by linear_combination ex34 + (x33)*h19 + (s0*u0 - s0*u0*x23)*h26
  have h28 : x35 = s1 + s1*x23 := by linear_combination ex35 + ex25
  have h29 : x36 = s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x23^(2:ℕ) := by linear_combination ex36 + (x35)*h21 + (s1*u0 - s1*u0*x23)*h28
  have h30 : x37 = s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x23^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x23^(2:ℕ) := by linear_combination ex37 + h27 + h29
  have h31 : x38 = 2*s2 + x11 := by linear_combination ex38 + ex26
  have h32 : x39 = -2*s2*u0*x11 - u0*x11^(2:ℕ) := by linear_combination ex39 + (x38)*h25 + (-u0*x11)*h31
  have h33 : x40 = s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x23^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x23^(2:ℕ) - 2*s2*u0*x11 - u0*x11^(2:ℕ) := by linear_combination ex40 + h30 + h32
  have h34 : x42 = 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0*x23^(2:ℕ) + 1/2*s1^(2:ℕ)*u0 - 1/2*s1^(2:ℕ)*u0*x23^(2:ℕ) - s2*u0*x11 - 1/2*u0*x11^(2:ℕ) := by linear_combination ex42 + (x41)*h33 + (s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x23^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x23^(2:ℕ) - 2*s2*u0*x11 - u0*x11^(2:ℕ))*ex41
  have h35 : y2 = s0^(2:ℕ)*x23^(2:ℕ) := by linear_combination ey2 + (x24)*ex24 + (s0*x23)*ex24
  have h36 : y3 = s1^(2:ℕ)*x23^(2:ℕ) := by linear_combination ey3 + (x25)*ex25 + (s1*x23)*ex25
  have h37 : y4 = s0^(2:ℕ)*x23^(2:ℕ) + s1^(2:ℕ)*x23^(2:ℕ) := by linear_combination ey4 + h35 + h36
  have h38 : y5 = 2*s2*x11 + s2^(2:ℕ) + x11^(2:ℕ) := by linear_combination ey5 + (x26)*ex26 + (s2 + x11)*ex26
  have h39 : y6 = s0^(2:ℕ)*x23^(2:ℕ) + s1^(2:ℕ)*x23^(2:ℕ) + 2*s2*x11 + s2^(2:ℕ) + x11^(2:ℕ) := by linear_combination ey6 + h37 + h38
  have h40 : y7 = s0^(2:ℕ)*u0*x23^(2:ℕ) + s1^(2:ℕ)*u0*x23^(2:ℕ) + 2*s2*u0*x11 + s2^(2:ℕ)*u0 + u0*x11^(2:ℕ) := by linear_combination ey7 + (u0)*h39
  have h41 : y11 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ey11 + ey9 + ey10
  have h42 : y13 = s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey13 + h41 + ey12
  have h46 : y1 = s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x23^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x23^(2:ℕ) - 2*s2*u0*x11 - u0*x11^(2:ℕ) := by linear_combination ey1 + (y0)*h34 + (1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0*x23^(2:ℕ) + 1/2*s1^(2:ℕ)*u0 - 1/2*s1^(2:ℕ)*u0*x23^(2:ℕ) - s2*u0*x11 - 1/2*u0*x11^(2:ℕ))*ey0
  have h47 : y8 = s0^(2:ℕ)*u0 + s1^(2:ℕ)*u0 + s2^(2:ℕ)*u0 := by linear_combination ey8 + h46 + h40
  have h48 : y14 = s0^(2:ℕ)*u0 + s1^(2:ℕ)*u0 + s2^(2:ℕ)*u0 := by linear_combination ey14 + (u0)*h42
  have h49 : y8 = y14 := by linear_combination h47 - h48
  exact h49

/-- kinetic energy balance -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((n 6) * (2:ℝ)) + ((u 0) * ((((n 0) * (n 0)) + ((n 1) * (n 1))) + ((n 2) * (n 2))))) = ((u 0) * ((((s 0) * (s 0)) + ((s 1) * (s 1))) + ((s 2) * (s 2))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 11) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (2:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 15 24 (.bin .mul 0 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .mul 1 23) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 0 24) rfl rfl) (Graph.row wf s u 19 28 (.bin .mul 7 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .sub 1 25) rfl rfl) (Graph.row wf s u 21 30 (.bin .mul 7 29) rfl rfl) (Graph.row wf s u 22 31 (.bin .sub 2 26) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 7 31) rfl rfl) (Graph.row wf s u 24 33 (.bin .add 0 24) rfl rfl) (Graph.row wf s u 25 34 (.bin .mul 28 33) rfl rfl) (Graph.row wf s u 26 35 (.bin .add 1 25) rfl rfl) (Graph.row wf s u 27 36 (.bin .mul 30 35) rfl rfl) (Graph.row wf s u 28 37 (.bin .add 34 36) rfl rfl) (Graph.row wf s u 29 38 (.bin .add 2 26) rfl rfl) (Graph.row wf s u 30 39 (.bin .mul 32 38) rfl rfl) (Graph.row wf s u 31 40 (.bin .add 37 39) rfl rfl) (Graph.row wf s u 32 41 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 33 42 (.bin .mul 40 41) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (s0 s1 s2 u0 u1 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x46 y0 : ℝ)
    (ex9 : x9 = (-s2))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (max x9 x10))
    (ex12 : x12 = (s0 * s0))
    (ex13 : x13 = (s1 * s1))
    (ex14 : x14 = (x12 + x13))
    (ex15 : x15 = √x14)
    (ex16 : x16 = (u1 * x11))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18a : x10 < x15 → x18 = x15)
    (ex19 : x19 = (x15 - x16))
    (ex20 : x20 = (max x19 x10))
    (ex21 : x21 = x18⁻¹)
    (ex22 : x22 = (x20 * x21))
    (ex23a : x10 < x11 → x23 = x22)
    (ex23b : x11 ≤ x10 → x23 = x17)
    (ex24 : x24 = (s0 * x23))
    (ex25 : x25 = (s1 * x23))
    (ex26 : x26 = (s2 + x11))
    (ex27 : x27 = (s0 - x24))
    (ex28 : x28 = (u0 * x27))
    (ex29 : x29 = (s1 - x25))
    (ex30 : x30 = (u0 * x29))
    (ex31 : x31 = (s2 - x26))
    (ex32 : x32 = (u0 * x31))
    (ex33 : x33 = (s0 + x24))
    (ex34 : x34 = (x28 * x33))
    (ex35 : x35 = (s1 + x25))
    (ex36 : x36 = (x30 * x35))
    (ex37 : x37 = (x34 + x36))
    (ex38 : x38 = (s2 + x26))
    (ex39 : x39 = (x32 * x38))
    (ex40 : x40 = (x37 + x39))
    (ex41 : x41 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex42 : x42 = (x40 * x41))
    (ex43 : x43 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex46 : x46 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g0 : x43 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g6 : x46 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x10 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x42 := by
  rcases lt_or_ge x9 x10 with c0 | c0
  · have h19 : x11 = 0 := by linear_combination (max_no ex11 c0.le) + ex10
    have h23 : (0:ℝ) ≤ 0 := by norm_num
    have h24 : x11 ≤ x10 := by linear_combination h23 + h19 - ex10
    have h25 : x23 = 1 := by linear_combination (ex23b h24) + ex17
    have h26 : x24 = s0 := by linear_combination ex24 + (s0)*h25
    have h27 : x27 = 0 := by linear_combination ex27 - h26
    have h28 : x28 = 0 := by linear_combination ex28 + (u0)*h27
    have h29 : x33 = 2*s0 := by linear_combination ex33 + h26
    have h30 : x34 = 0 := by linear_combination ex34 + (x33)*h28 + (0)*h29
    have h31 : x25 = s1 := by linear_combination ex25 + (s1)*h25
    have h32 : x29 = 0 := by linear_combination ex29 - h31
    have h33 : x30 = 0 := by linear_combination ex30 + (u0)*h32
    have h34 : x35 = 2*s1 := by linear_combination ex35 + h31
    have h35 : x36 = 0 := by linear_combination ex36 + (x35)*h33 + (0)*h34
    have h36 : x37 = 0 := by linear_combination ex37 + h30 + h35
    have h37 : x26 = s2 := by linear_combination ex26 + h19
    have h38 : x31 = 0 := by linear_combination ex31 - h37
    have h39 : x32 = 0 := by linear_combination ex32 + (u0)*h38
    have h40 : x38 = 2*s2 := by linear_combination ex38 + h37
    have h41 : x39 = 0 := by linear_combination ex39 + (x38)*h39 + (0)*h40
    have h42 : x40 = 0 := by linear_combination ex40 + h36 + h41
    have h43 : x42 = 0 := by linear_combination ex42 + (x41)*h42 + (0)*ex41
    have h44 : y0 ≤ x42 := by linear_combination h23 + ey0 - h43
    exact h44
  · rcases lt_or_ge x10 x11 with c1 | c1
    · rcases lt_or_ge x19 x10 with c2 | c2
      · have h0 : (0:ℝ) ≤ -1/4 + s0 := by linear_combination g0 - ex43
        have h6 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g6 - ex46
        have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
        have h12 : (0:ℝ) < -s2 := by linear_combination c1 - ex10 + h11
        have h14 : (0:ℝ) < s0 := by linear_combination h0
        have h24 : x20 = 0 := by linear_combination (max_no ex20 c2.le) + ex10
        have h25 : x22 = 0 := by linear_combination ex22 + (x21)*h24
        have h26 : x23 = 0 := by linear_combination (ex23a c1) + h25
        have h27 : x24 = 0 := by linear_combination ex24 + (s0)*h26
        have h28 : x27 = s0 := by linear_combination ex27 - h27
        have h29 : x28 = s0*u0 := by linear_combination ex28 + (u0)*h28
        have h30 : x33 = s0 := by linear_combination ex33 + h27
        have h31 : x34 = s0^(2:ℕ)*u0 := by linear_combination ex34 + (x33)*h29 + (s0*u0)*h30
        have h32 : x25 = 0 := by linear_combination ex25 + (s1)*h26
        have h33 : x29 = s1 := by linear_combination ex29 - h32
        have h34 : x30 = s1*u0 := by linear_combination ex30 + (u0)*h33
        have h35 : x35 = s1 := by linear_combination ex35 + h32
        have h36 : x36 = s1^(2:ℕ)*u0 := by linear_combination ex36 + (x35)*h34 + (s1*u0)*h35
        have h37 : x37 = s0^(2:ℕ)*u0 + s1^(2:ℕ)*u0 := by linear_combination ex37 + h31 + h36
        have h38 : x26 = 0 := by linear_combination ex26 + h11
        have h39 : x31 = s2 := by linear_combination ex31 - h38
        have h40 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h39
        have h41 : x38 = s2 := by linear_combination ex38 + h38
        have h42 : x39 = s2^(2:ℕ)*u0 := by linear_combination ex39 + (x38)*h40 + (s2*u0)*h41
        have h43 : x40 = s0^(2:ℕ)*u0 + s1^(2:ℕ)*u0 + s2^(2:ℕ)*u0 := by linear_combination ex40 + h37 + h42
        have h44 : x42 = 1/2*s0^(2:ℕ)*u0 + 1/2*s1^(2:ℕ)*u0 + 1/2*s2^(2:ℕ)*u0 := by linear_combination ex42 + (x41)*h43 + (s0^(2:ℕ)*u0 + s1^(2:ℕ)*u0 + s2^(2:ℕ)*u0)*ex41
        have h45 : (0:ℝ) < u0 := by linear_combination h6
        have h46 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0 + 1/2*s1^(2:ℕ)*u0 + 1/2*s2^(2:ℕ)*u0 := by linear_combination 1/2*(mul_pos (pow_pos h14 2) h45) + 1/2*(mul_nonneg (sq_nonneg (s1^(1:ℕ))) h45.le) + 1/2*(mul_pos (pow_pos h12 2) h45)
        have h47 : y0 ≤ x42 := by linear_combination h46 + ey0 - h44
        exact h47
      · have h0 : (0:ℝ) ≤ -1/4 + s0 := by linear_combination g0 - ex43
        have h6 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g6 - ex46
        have h8 : (0:ℝ) ≤ u1 := by linear_combination g8 - ex10
        have h10 : (0:ℝ) ≤ -s2 := by linear_combination c0 - ex10 + ex9
        have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
        have h12 : (0:ℝ) < -s2 := by linear_combination c1 - ex10 + h11
        have h13 : x14 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ex14 + ex12 + ex13
        have h14 : (0:ℝ) < s0 := by linear_combination h0
        have h15 : (0:ℝ) < x12 := by linear_combination (mul_pos h14 h14) - ex12
        have h16 : (0:ℝ) ≤ x13 := by linear_combination (mul_self_nonneg s1) - ex13
        have h18 : (0:ℝ) < x14 := by linear_combination h15 + h16 - ex14
        have h19 : (0:ℝ) < x15 := sqrt_pos' ex15 h18
        have h20 : x10 < x15 := by linear_combination h19 + ex10
        have h21 : x16 = -s2*u1 := by linear_combination ex16 + (u1)*h11
        have h22 : x19 = s2*u1 + x15 := by linear_combination ex19 - h21
        have h23 : (0:ℝ) ≤ s2*u1 + x15 := by linear_combination c2 - ex10 + h22
        have h24 : x20 = s2*u1 + x15 := by linear_combination (max_yes ex20 c2) + h22
        have h25 : x22 = s2*u1*x21 + x15*x21 := by linear_combination ex22 + (x21)*h24
        have h26 : x23 = s2*u1*x21 + x15*x21 := by linear_combination (ex23a c1) + h25
        have h27 : x24 = s0*s2*u1*x21 + s0*x15*x21 := by linear_combination ex24 + (s0)*h26
        have h28 : x27 = s0 - s0*s2*u1*x21 - s0*x15*x21 := by linear_combination ex27 - h27
        have h29 : x28 = -s0*s2*u0*u1*x21 + s0*u0 - s0*u0*x15*x21 := by linear_combination ex28 + (u0)*h28
        have h30 : x33 = s0 + s0*s2*u1*x21 + s0*x15*x21 := by linear_combination ex33 + h27
        have h31 : x34 = -2*s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ex34 + (x33)*h29 + (-s0*s2*u0*u1*x21 + s0*u0 - s0*u0*x15*x21)*h30
        have h32 : x25 = s1*s2*u1*x21 + s1*x15*x21 := by linear_combination ex25 + (s1)*h26
        have h33 : x29 = s1 - s1*s2*u1*x21 - s1*x15*x21 := by linear_combination ex29 - h32
        have h34 : x30 = -s1*s2*u0*u1*x21 + s1*u0 - s1*u0*x15*x21 := by linear_combination ex30 + (u0)*h33
        have h35 : x35 = s1 + s1*s2*u1*x21 + s1*x15*x21 := by linear_combination ex35 + h32
        have h36 : x36 = -2*s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ex36 + (x35)*h34 + (-s1*s2*u0*u1*x21 + s1*u0 - s1*u0*x15*x21)*h35
        have h37 : x37 = -2*s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ex37 + h31 + h36
        have h38 : x26 = 0 := by linear_combination ex26 + h11
        have h39 : x31 = s2 := by linear_combination ex31 - h38
        have h40 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h39
        have h41 : x38 = s2 := by linear_combination ex38 + h38
        have h42 : x39 = s2^(2:ℕ)*u0 := by linear_combination ex39 + (x38)*h40 + (s2*u0)*h41
        have h43 : x40 = -2*s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) + s2^(2:ℕ)*u0 := by linear_combination ex40 + h37 + h42
        have h44 : x42 = -s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) - s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + 1/2*s1^(2:ℕ)*u0 - 1/2*s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) + 1/2*s2^(2:ℕ)*u0 := by linear_combination ex42 + (x41)*h43 + (-2*s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) + s2^(2:ℕ)*u0)*ex41
        have h45 : (0:ℝ) < u0 := by linear_combination h6
        have h46 : (0:ℝ) < x18 := by linear_combination h19 - (ex18a h20)
        have h48 : (x15)*x21 = 1 := by linear_combination (rcp_rel ex21 h46.ne') + (-x21)*(ex18a h20)
        have h49 : (0:ℝ) < s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination h18 + h13
        have h50 : x15^(2:ℕ) = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination (sqrt_rel ex15 h18.le) + h13
        have h51 : (0:ℝ) ≤ -1/2*s2 + 1/2*s2*u1^(2:ℕ) + u1*x15 := by linear_combination 1/2*h10 + 1/2*(mul_nonneg h8 h19.le) + 1/2*(mul_nonneg h8 h23)
        have h52 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*s2 + 1/2*s0^(2:ℕ)*s2*u1^(2:ℕ) + s0^(2:ℕ)*u1*x15 - 1/2*s1^(2:ℕ)*s2 + 1/2*s1^(2:ℕ)*s2*u1^(2:ℕ) + s1^(2:ℕ)*u1*x15 := by linear_combination (mul_nonneg h49.le h51)
        have h53 : (0:ℝ) ≤ -s0^(2:ℕ)*s2*u0*u1*x15 + 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) - s1^(2:ℕ)*s2*u0*u1*x15 + 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0 - 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) := by linear_combination (mul_nonneg (mul_pos h12 h45).le h52)
        have h54 : (0:ℝ) ≤ -s0^(2:ℕ)*s2*u0*u1*x15 - 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) - s1^(2:ℕ)*s2*u0*u1*x15 - 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) + 1/2*s2^(2:ℕ)*u0*x15^(2:ℕ) := by linear_combination h53 + (-((1/2*s2^(2:ℕ)*u0)*(x15^(0:ℕ)*(s0^(2:ℕ) + s1^(2:ℕ))^(0:ℕ))))*h50
        have h55 : (0:ℝ) ≤ -s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) - s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + 1/2*s1^(2:ℕ)*u0 - 1/2*s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) + 1/2*s2^(2:ℕ)*u0 := nonneg_of_mul (pow_pos h19 2) (by linear_combination h54 + (-((-s0^(2:ℕ)*s2*u0*u1*x15 - 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) - 1/2*s0^(2:ℕ)*u0*x15^(2:ℕ) - s1^(2:ℕ)*s2*u0*u1*x15 - 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) - 1/2*s1^(2:ℕ)*u0*x15^(2:ℕ))*(x15)^(0:ℕ)*(((x15)*x21)^(0:ℕ) + ((x15)*x21)^(1:ℕ))))*h48)
        have h56 : y0 ≤ x42 := by linear_combination h55 + ey0 - h44
        exact h56
    · have h6 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g6 - ex46
      have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
      have h25 : x23 = 1 := by linear_combination (ex23b c1) + ex17
      have h26 : x24 = s0 := by linear_combination ex24 + (s0)*h25
      have h27 : x27 = 0 := by linear_combination ex27 - h26
      have h28 : x28 = 0 := by linear_combination ex28 + (u0)*h27
      have h29 : x33 = 2*s0 := by linear_combination ex33 + h26
      have h30 : x34 = 0 := by linear_combination ex34 + (x33)*h28 + (0)*h29
      have h31 : x25 = s1 := by linear_combination ex25 + (s1)*h25
      have h32 : x29 = 0 := by linear_combination ex29 - h31
      have h33 : x30 = 0 := by linear_combination ex30 + (u0)*h32
      have h34 : x35 = 2*s1 := by linear_combination ex35 + h31
      have h35 : x36 = 0 := by linear_combination ex36 + (x35)*h33 + (0)*h34
      have h36 : x37 = 0 := by linear_combination ex37 + h30 + h35
      have h37 : x26 = 0 := by linear_combination ex26 + h11
      have h38 : x31 = s2 := by linear_combination ex31 - h37
      have h39 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h38
      have h40 : x38 = s2 := by linear_combination ex38 + h37
      have h41 : x39 = s2^(2:ℕ)*u0 := by linear_combination ex39 + (x38)*h39 + (s2*u0)*h40
      have h42 : x40 = s2^(2:ℕ)*u0 := by linear_combination ex40 + h36 + h41
      have h43 : x42 = 1/2*s2^(2:ℕ)*u0 := by linear_combination ex42 + (x41)*h42 + (s2^(2:ℕ)*u0)*ex41
      have h44 : (0:ℝ) < u0 := by linear_combination h6
      have h45 : (0:ℝ) ≤ 1/2*s2^(2:ℕ)*u0 := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s2^(1:ℕ))) h44.le)
      have h46 : y0 ≤ x42 := by linear_combination h45 + ey0 - h43
      exact h46

/-- nonnegative energy loss -/
def Fact5 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 6)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 46) (0:ℝ) (Graph.row wf s u 0 9 (.una .neg 2) rfl rfl) (Graph.row wf s u 1 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .max 9 10) rfl rfl) (Graph.row wf s u 3 12 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 4 13 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 5 14 (.bin .add 12 13) rfl rfl) (Graph.row wf s u 6 15 (.una .sqrt 14) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 8 11) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 18 (.ite .gt 15 10 15 17) rfl rfl) h) (Graph.row wf s u 10 19 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 11 20 (.bin .max 19 10) rfl rfl) (Graph.row wf s u 12 21 (.una .rcp 18) rfl rfl) (Graph.row wf s u 13 22 (.bin .mul 20 21) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 24 (.bin .mul 0 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .mul 1 23) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 0 24) rfl rfl) (Graph.row wf s u 19 28 (.bin .mul 7 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .sub 1 25) rfl rfl) (Graph.row wf s u 21 30 (.bin .mul 7 29) rfl rfl) (Graph.row wf s u 22 31 (.bin .sub 2 26) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 7 31) rfl rfl) (Graph.row wf s u 24 33 (.bin .add 0 24) rfl rfl) (Graph.row wf s u 25 34 (.bin .mul 28 33) rfl rfl) (Graph.row wf s u 26 35 (.bin .add 1 25) rfl rfl) (Graph.row wf s u 27 36 (.bin .mul 30 35) rfl rfl) (Graph.row wf s u 28 37 (.bin .add 34 36) rfl rfl) (Graph.row wf s u 29 38 (.bin .add 2 26) rfl rfl) (Graph.row wf s u 30 39 (.bin .mul 32 38) rfl rfl) (Graph.row wf s u 31 40 (.bin .add 37 39) rfl rfl) (Graph.row wf s u 32 41 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 33 42 (.bin .mul 40 41) rfl rfl) (Graph.row wf s u 34 43 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 37 46 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 0 ⟨.ge, 0, 43⟩ rfl) (h.get 6 ⟨.ge, 7, 46⟩ rfl) (h.get 8 ⟨.ge, 8, 10⟩ rfl) (by norm_num)

theorem core6 (s2 u0 x9 x10 x11 x26 x31 x32 x46 y0 : ℝ)
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (max x9 x10))
    (ex26 : x26 = (s2 + x11))
    (ex31 : x31 = (s2 - x26))
    (ex32 : x32 = (u0 * x31))
    (ex46 : x46 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g6 : x46 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : x32 ≤ y0 := by
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g6 - ex46
  have h5 : (0:ℝ) ≤ x11 := by linear_combination ((le_max_right _ _).trans_eq ex11.symm) - ex10
  have h6 : x31 = -x11 := by linear_combination ex31 - ex26
  have h7 : x32 = -u0*x11 := by linear_combination ex32 + (u0)*h6
  have h8 : (0:ℝ) < u0 := by linear_combination h2
  have h11 : (0:ℝ) ≤ u0*x11 := by linear_combination (mul_nonneg h8.le h5)
  have h12 : x32 ≤ y0 := by linear_combination h11 + h7 - ey0
  exact h12

/-- downward floor impulse -/
def Fact6 (s u n : Nat → ℝ) : Prop := (n 5) ≤ (0:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 2) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 26) (g.valR s u 31) (g.valR s u 32) (g.valR s u 46) (0:ℝ) (Graph.row wf s u 1 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .max 9 10) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (Graph.row wf s u 22 31 (.bin .sub 2 26) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 7 31) rfl rfl) (Graph.row wf s u 37 46 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 6 ⟨.ge, 7, 46⟩ rfl) (by norm_num)

theorem core7 (s0 s1 s2 u0 u1 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x43 x46 y0 y1 y2 y3 y4 : ℝ)
    (ex9 : x9 = (-s2))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (max x9 x10))
    (ex12 : x12 = (s0 * s0))
    (ex13 : x13 = (s1 * s1))
    (ex14 : x14 = (x12 + x13))
    (ex15 : x15 = √x14)
    (ex16 : x16 = (u1 * x11))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18a : x10 < x15 → x18 = x15)
    (ex19 : x19 = (x15 - x16))
    (ex20 : x20 = (max x19 x10))
    (ex21 : x21 = x18⁻¹)
    (ex22 : x22 = (x20 * x21))
    (ex23a : x10 < x11 → x23 = x22)
    (ex23b : x11 ≤ x10 → x23 = x17)
    (ex24 : x24 = (s0 * x23))
    (ex25 : x25 = (s1 * x23))
    (ex26 : x26 = (s2 + x11))
    (ex27 : x27 = (s0 - x24))
    (ex28 : x28 = (u0 * x27))
    (ex29 : x29 = (s1 - x25))
    (ex30 : x30 = (u0 * x29))
    (ex31 : x31 = (s2 - x26))
    (ex32 : x32 = (u0 * x31))
    (ex43 : x43 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex46 : x46 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g0 : x43 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g6 : x46 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x10 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x28 * x28))
    (ey1 : y1 = (x30 * x30))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x32 * u1))
    (ey4 : y4 = (y3 * y3))
    : y2 ≤ y4 := by
  rcases lt_or_ge x9 x10 with c0 | c0
  · have h19 : x11 = 0 := by linear_combination (max_no ex11 c0.le) + ex10
    have h23 : (0:ℝ) ≤ 0 := by norm_num
    have h24 : x11 ≤ x10 := by linear_combination h23 + h19 - ex10
    have h25 : x23 = 1 := by linear_combination (ex23b h24) + ex17
    have h26 : x24 = s0 := by linear_combination ex24 + (s0)*h25
    have h27 : x27 = 0 := by linear_combination ex27 - h26
    have h28 : x28 = 0 := by linear_combination ex28 + (u0)*h27
    have h29 : y0 = 0 := by linear_combination ey0 + (x28)*h28 + (0)*h28
    have h30 : x25 = s1 := by linear_combination ex25 + (s1)*h25
    have h31 : x29 = 0 := by linear_combination ex29 - h30
    have h32 : x30 = 0 := by linear_combination ex30 + (u0)*h31
    have h33 : y1 = 0 := by linear_combination ey1 + (x30)*h32 + (0)*h32
    have h34 : y2 = 0 := by linear_combination ey2 + h29 + h33
    have h35 : x26 = s2 := by linear_combination ex26 + h19
    have h36 : x31 = 0 := by linear_combination ex31 - h35
    have h37 : x32 = 0 := by linear_combination ex32 + (u0)*h36
    have h38 : y3 = 0 := by linear_combination ey3 + (u1)*h37
    have h39 : y4 = 0 := by linear_combination ey4 + (y3)*h38 + (0)*h38
    have h40 : y2 ≤ y4 := by linear_combination h23 + h34 - h39
    exact h40
  · rcases lt_or_ge x10 x11 with c1 | c1
    · rcases lt_or_ge x19 x10 with c2 | c2
      · have h0 : (0:ℝ) ≤ -1/4 + s0 := by linear_combination g0 - ex43
        have h6 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g6 - ex46
        have h8 : (0:ℝ) ≤ u1 := by linear_combination g8 - ex10
        have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
        have h12 : (0:ℝ) < -s2 := by linear_combination c1 - ex10 + h11
        have h13 : x14 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ex14 + ex12 + ex13
        have h14 : (0:ℝ) < s0 := by linear_combination h0
        have h15 : (0:ℝ) < x12 := by linear_combination (mul_pos h14 h14) - ex12
        have h16 : (0:ℝ) ≤ x13 := by linear_combination (mul_self_nonneg s1) - ex13
        have h18 : (0:ℝ) < x14 := by linear_combination h15 + h16 - ex14
        have h19 : (0:ℝ) < x15 := sqrt_pos' ex15 h18
        have h21 : x16 = -s2*u1 := by linear_combination ex16 + (u1)*h11
        have h22 : x19 = s2*u1 + x15 := by linear_combination ex19 - h21
        have h23 : (0:ℝ) < -s2*u1 - x15 := by linear_combination c2 - h22 + ex10
        have h24 : x20 = 0 := by linear_combination (max_no ex20 c2.le) + ex10
        have h25 : x22 = 0 := by linear_combination ex22 + (x21)*h24
        have h26 : x23 = 0 := by linear_combination (ex23a c1) + h25
        have h27 : x24 = 0 := by linear_combination ex24 + (s0)*h26
        have h28 : x27 = s0 := by linear_combination ex27 - h27
        have h29 : x28 = s0*u0 := by linear_combination ex28 + (u0)*h28
        have h30 : y0 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey0 + (x28)*h29 + (s0*u0)*h29
        have h31 : x25 = 0 := by linear_combination ex25 + (s1)*h26
        have h32 : x29 = s1 := by linear_combination ex29 - h31
        have h33 : x30 = s1*u0 := by linear_combination ex30 + (u0)*h32
        have h34 : y1 = s1^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey1 + (x30)*h33 + (s1*u0)*h33
        have h35 : y2 = s0^(2:ℕ)*u0^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey2 + h30 + h34
        have h36 : x26 = 0 := by linear_combination ex26 + h11
        have h37 : x31 = s2 := by linear_combination ex31 - h36
        have h38 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h37
        have h39 : y3 = s2*u0*u1 := by linear_combination ey3 + (u1)*h38
        have h40 : y4 = s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey4 + (y3)*h39 + (s2*u0*u1)*h39
        have h41 : (0:ℝ) < u0 := by linear_combination h6
        have h43 : x15^(2:ℕ) = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination (sqrt_rel ex15 h18.le) + h13
        have h44 : (0:ℝ) ≤ -s0^(2:ℕ) - s1^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) := by linear_combination (mul_nonneg (mul_nonneg h12.le h8) h23.le) + (mul_pos h23 h19) + (1*((-1)*(x15^(0:ℕ)*(s0^(2:ℕ) + s1^(2:ℕ))^(0:ℕ))))*h43
        have h45 : (0:ℝ) ≤ -s0^(2:ℕ)*u0^(2:ℕ) - s1^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination (mul_nonneg (pow_pos h41 2).le h44)
        have h46 : y2 ≤ y4 := by linear_combination h45 + h35 - h40
        exact h46
      · have h0 : (0:ℝ) ≤ -1/4 + s0 := by linear_combination g0 - ex43
        have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
        have h13 : x14 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ex14 + ex12 + ex13
        have h14 : (0:ℝ) < s0 := by linear_combination h0
        have h15 : (0:ℝ) < x12 := by linear_combination (mul_pos h14 h14) - ex12
        have h16 : (0:ℝ) ≤ x13 := by linear_combination (mul_self_nonneg s1) - ex13
        have h18 : (0:ℝ) < x14 := by linear_combination h15 + h16 - ex14
        have h19 : (0:ℝ) < x15 := sqrt_pos' ex15 h18
        have h20 : x10 < x15 := by linear_combination h19 + ex10
        have h21 : x16 = -s2*u1 := by linear_combination ex16 + (u1)*h11
        have h22 : x19 = s2*u1 + x15 := by linear_combination ex19 - h21
        have h24 : x20 = s2*u1 + x15 := by linear_combination (max_yes ex20 c2) + h22
        have h25 : x22 = s2*u1*x21 + x15*x21 := by linear_combination ex22 + (x21)*h24
        have h26 : x23 = s2*u1*x21 + x15*x21 := by linear_combination (ex23a c1) + h25
        have h27 : x24 = s0*s2*u1*x21 + s0*x15*x21 := by linear_combination ex24 + (s0)*h26
        have h28 : x27 = s0 - s0*s2*u1*x21 - s0*x15*x21 := by linear_combination ex27 - h27
        have h29 : x28 = -s0*s2*u0*u1*x21 + s0*u0 - s0*u0*x15*x21 := by linear_combination ex28 + (u0)*h28
        have h30 : y0 = 2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) - 2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 + s0^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0^(2:ℕ) - 2*s0^(2:ℕ)*u0^(2:ℕ)*x15*x21 + s0^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ey0 + (x28)*h29 + (-s0*s2*u0*u1*x21 + s0*u0 - s0*u0*x15*x21)*h29
        have h31 : x25 = s1*s2*u1*x21 + s1*x15*x21 := by linear_combination ex25 + (s1)*h26
        have h32 : x29 = s1 - s1*s2*u1*x21 - s1*x15*x21 := by linear_combination ex29 - h31
        have h33 : x30 = -s1*s2*u0*u1*x21 + s1*u0 - s1*u0*x15*x21 := by linear_combination ex30 + (u0)*h32
        have h34 : y1 = 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 + s1^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ) - 2*s1^(2:ℕ)*u0^(2:ℕ)*x15*x21 + s1^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ey1 + (x30)*h33 + (-s1*s2*u0*u1*x21 + s1*u0 - s1*u0*x15*x21)*h33
        have h35 : y2 = 2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) - 2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 + s0^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0^(2:ℕ) - 2*s0^(2:ℕ)*u0^(2:ℕ)*x15*x21 + s0^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) + 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 + s1^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ) - 2*s1^(2:ℕ)*u0^(2:ℕ)*x15*x21 + s1^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ey2 + h30 + h34
        have h36 : x26 = 0 := by linear_combination ex26 + h11
        have h37 : x31 = s2 := by linear_combination ex31 - h36
        have h38 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h37
        have h39 : y3 = s2*u0*u1 := by linear_combination ey3 + (u1)*h38
        have h40 : y4 = s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey4 + (y3)*h39 + (s2*u0*u1)*h39
        have h42 : (0:ℝ) < x18 := by linear_combination h19 - (ex18a h20)
        have h43 : (x15)*x21 = 1 := by linear_combination (rcp_rel ex21 h42.ne') + (-x21)*(ex18a h20)
        have h45 : x15^(2:ℕ) = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination (sqrt_rel ex15 h18.le) + h13
        have h46 : (0:ℝ) ≤ 0 := by norm_num
        have h47 : (0:ℝ) ≤ -s0^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) - s1^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x15^(2:ℕ) := by linear_combination h46 + (-((s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ))*(x15^(0:ℕ)*(s0^(2:ℕ) + s1^(2:ℕ))^(0:ℕ))))*h45
        have h48 : (0:ℝ) ≤ -2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) + 2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 - s0^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) - s0^(2:ℕ)*u0^(2:ℕ) + 2*s0^(2:ℕ)*u0^(2:ℕ)*x15*x21 - s0^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) + 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 - s1^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) - s1^(2:ℕ)*u0^(2:ℕ) + 2*s1^(2:ℕ)*u0^(2:ℕ)*x15*x21 - s1^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := nonneg_of_mul (pow_pos h19 2) (by linear_combination h47 + (-((2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1 + 2*s0^(2:ℕ)*u0^(2:ℕ)*x15 + 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1 + 2*s1^(2:ℕ)*u0^(2:ℕ)*x15)*(x15)^(1:ℕ)*(((x15)*x21)^(0:ℕ)) + (-2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15 - s0^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) - s0^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15 - s1^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) - s1^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ))*(x15)^(0:ℕ)*(((x15)*x21)^(0:ℕ) + ((x15)*x21)^(1:ℕ))))*h43)
        have h49 : y2 ≤ y4 := by linear_combination h48 + h35 - h40
        exact h49
    · have h6 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g6 - ex46
      have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
      have h25 : x23 = 1 := by linear_combination (ex23b c1) + ex17
      have h26 : x24 = s0 := by linear_combination ex24 + (s0)*h25
      have h27 : x27 = 0 := by linear_combination ex27 - h26
      have h28 : x28 = 0 := by linear_combination ex28 + (u0)*h27
      have h29 : y0 = 0 := by linear_combination ey0 + (x28)*h28 + (0)*h28
      have h30 : x25 = s1 := by linear_combination ex25 + (s1)*h25
      have h31 : x29 = 0 := by linear_combination ex29 - h30
      have h32 : x30 = 0 := by linear_combination ex30 + (u0)*h31
      have h33 : y1 = 0 := by linear_combination ey1 + (x30)*h32 + (0)*h32
      have h34 : y2 = 0 := by linear_combination ey2 + h29 + h33
      have h35 : x26 = 0 := by linear_combination ex26 + h11
      have h36 : x31 = s2 := by linear_combination ex31 - h35
      have h37 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h36
      have h38 : y3 = s2*u0*u1 := by linear_combination ey3 + (u1)*h37
      have h39 : y4 = s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey4 + (y3)*h38 + (s2*u0*u1)*h38
      have h40 : (0:ℝ) < u0 := by linear_combination h6
      have h41 : (0:ℝ) ≤ s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination (mul_nonneg (mul_nonneg (sq_nonneg (s2^(1:ℕ))) (pow_pos h40 2).le) (sq_nonneg (u1^(1:ℕ))))
      have h42 : y2 ≤ y4 := by linear_combination h41 + h34 - h39
      exact h42

/-- Coulomb friction bound -/
def Fact7 (s u n : Nat → ℝ) : Prop := (((n 3) * (n 3)) + ((n 4) * (n 4))) ≤ (((n 5) * (u 1)) * ((n 5) * (u 1)))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 1 8 rfl rfl)]
  exact core7 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 43) (g.valR s u 46) _ _ _ _ _ (Graph.row wf s u 0 9 (.una .neg 2) rfl rfl) (Graph.row wf s u 1 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .max 9 10) rfl rfl) (Graph.row wf s u 3 12 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 4 13 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 5 14 (.bin .add 12 13) rfl rfl) (Graph.row wf s u 6 15 (.una .sqrt 14) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 8 11) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 18 (.ite .gt 15 10 15 17) rfl rfl) h) (Graph.row wf s u 10 19 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 11 20 (.bin .max 19 10) rfl rfl) (Graph.row wf s u 12 21 (.una .rcp 18) rfl rfl) (Graph.row wf s u 13 22 (.bin .mul 20 21) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 24 (.bin .mul 0 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .mul 1 23) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 0 24) rfl rfl) (Graph.row wf s u 19 28 (.bin .mul 7 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .sub 1 25) rfl rfl) (Graph.row wf s u 21 30 (.bin .mul 7 29) rfl rfl) (Graph.row wf s u 22 31 (.bin .sub 2 26) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 7 31) rfl rfl) (Graph.row wf s u 34 43 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 37 46 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 0 ⟨.ge, 0, 43⟩ rfl) (h.get 6 ⟨.ge, 7, 46⟩ rfl) (h.get 8 ⟨.ge, 8, 10⟩ rfl) rfl rfl rfl rfl rfl

theorem core8 (s0 s1 x23 x24 x25 y0 y1 : ℝ)
    (ex24 : x24 = (s0 * x23))
    (ex25 : x25 = (s1 * x23))
    (ey0 : y0 = (s0 * x25))
    (ey1 : y1 = (s1 * x24))
    : y0 = y1 := by
  have h21 : y0 = s0*s1*x23 := by linear_combination ey0 + (s0)*ex25
  have h22 : y1 = s0*s1*x23 := by linear_combination ey1 + (s1)*ex24
  have h23 : y0 = y1 := by linear_combination h21 - h22
  exact h23

/-- tangential alignment -/
def Fact8 (s u n : Nat → ℝ) : Prop := ((s 0) * (n 1)) = ((s 1) * (n 0))

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core8 (g.valR s u 0) (g.valR s u 1) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) _ _ (Graph.row wf s u 15 24 (.bin .mul 0 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .mul 1 23) rfl rfl) rfl rfl

theorem core9 (s0 s1 x9 x10 x11 x12 x13 x14 x15 x17 x18 x19 x20 x21 x22 x23 x24 x25 x43 y0 y1 y2 y3 : ℝ)
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (max x9 x10))
    (ex12 : x12 = (s0 * s0))
    (ex13 : x13 = (s1 * s1))
    (ex14 : x14 = (x12 + x13))
    (ex15 : x15 = √x14)
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18a : x10 < x15 → x18 = x15)
    (ex20 : x20 = (max x19 x10))
    (ex21 : x21 = x18⁻¹)
    (ex22 : x22 = (x20 * x21))
    (ex23a : x10 < x11 → x23 = x22)
    (ex23b : x11 ≤ x10 → x23 = x17)
    (ex24 : x24 = (s0 * x23))
    (ex25 : x25 = (s1 * x23))
    (ex43 : x43 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x43 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (s0 * x24))
    (ey2 : y2 = (s1 * x25))
    (ey3 : y3 = (y1 + y2))
    : y0 ≤ y3 := by
  rcases lt_or_ge x9 x10 with c0 | c0
  · have h0 : (0:ℝ) ≤ -1/4 + s0 := by linear_combination g0 - ex43
    have h10 : (0:ℝ) < s0 := by linear_combination h0
    have h17 : x11 = 0 := by linear_combination (max_no ex11 c0.le) + ex10
    have h21 : (0:ℝ) ≤ 0 := by norm_num
    have h22 : x11 ≤ x10 := by linear_combination h21 + h17 - ex10
    have h23 : x23 = 1 := by linear_combination (ex23b h22) + ex17
    have h24 : x24 = s0 := by linear_combination ex24 + (s0)*h23
    have h25 : y1 = s0^(2:ℕ) := by linear_combination ey1 + (s0)*h24
    have h26 : x25 = s1 := by linear_combination ex25 + (s1)*h23
    have h27 : y2 = s1^(2:ℕ) := by linear_combination ey2 + (s1)*h26
    have h28 : y3 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ey3 + h25 + h27
    have h29 : (0:ℝ) ≤ s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination (pow_pos h10 2) + (sq_nonneg (s1^(1:ℕ)))
    have h30 : y0 ≤ y3 := by linear_combination h29 + ey0 - h28
    exact h30
  · rcases lt_or_ge x10 x11 with c1 | c1
    · have h0 : (0:ℝ) ≤ -1/4 + s0 := by linear_combination g0 - ex43
      have h12 : (0:ℝ) < s0 := by linear_combination h0
      have h13 : (0:ℝ) < x12 := by linear_combination (mul_pos h12 h12) - ex12
      have h14 : (0:ℝ) ≤ x13 := by linear_combination (mul_self_nonneg s1) - ex13
      have h16 : (0:ℝ) < x14 := by linear_combination h13 + h14 - ex14
      have h17 : (0:ℝ) < x15 := sqrt_pos' ex15 h16
      have h18 : x10 < x15 := by linear_combination h17 + ex10
      have h22 : (0:ℝ) ≤ x20 := by linear_combination ((le_max_right _ _).trans_eq ex20.symm) - ex10
      have h23 : x23 = x20*x21 := by linear_combination (ex23a c1) + ex22
      have h24 : x24 = s0*x20*x21 := by linear_combination ex24 + (s0)*h23
      have h25 : y1 = s0^(2:ℕ)*x20*x21 := by linear_combination ey1 + (s0)*h24
      have h26 : x25 = s1*x20*x21 := by linear_combination ex25 + (s1)*h23
      have h27 : y2 = s1^(2:ℕ)*x20*x21 := by linear_combination ey2 + (s1)*h26
      have h28 : y3 = s0^(2:ℕ)*x20*x21 + s1^(2:ℕ)*x20*x21 := by linear_combination ey3 + h25 + h27
      have h31 : (0:ℝ) < x18 := by linear_combination h17 - (ex18a h18)
      have h32 : (0:ℝ) < x21 := rcp_pos ex21 h31
      have h33 : (0:ℝ) ≤ s0^(2:ℕ)*x20*x21 + s1^(2:ℕ)*x20*x21 := by linear_combination (mul_nonneg (mul_nonneg (pow_pos h12 2).le h22) h32.le) + (mul_nonneg (mul_nonneg (sq_nonneg (s1^(1:ℕ))) h22) h32.le)
      have h34 : y0 ≤ y3 := by linear_combination h33 + ey0 - h28
      exact h34
    · have h0 : (0:ℝ) ≤ -1/4 + s0 := by linear_combination g0 - ex43
      have h12 : (0:ℝ) < s0 := by linear_combination h0
      have h23 : x23 = 1 := by linear_combination (ex23b c1) + ex17
      have h24 : x24 = s0 := by linear_combination ex24 + (s0)*h23
      have h25 : y1 = s0^(2:ℕ) := by linear_combination ey1 + (s0)*h24
      have h26 : x25 = s1 := by linear_combination ex25 + (s1)*h23
      have h27 : y2 = s1^(2:ℕ) := by linear_combination ey2 + (s1)*h26
      have h28 : y3 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ey3 + h25 + h27
      have h29 : (0:ℝ) ≤ s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination (pow_pos h12 2) + (sq_nonneg (s1^(1:ℕ)))
      have h30 : y0 ≤ y3 := by linear_combination h29 + ey0 - h28
      exact h30

/-- no tangential reversal -/
def Fact9 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (((s 0) * (n 0)) + ((s 1) * (n 1)))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core9 (g.valR s u 0) (g.valR s u 1) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 43) (0:ℝ) _ _ _ (Graph.row wf s u 1 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .max 9 10) rfl rfl) (Graph.row wf s u 3 12 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 4 13 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 5 14 (.bin .add 12 13) rfl rfl) (Graph.row wf s u 6 15 (.una .sqrt 14) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 18 (.ite .gt 15 10 15 17) rfl rfl) h) (Graph.row wf s u 11 20 (.bin .max 19 10) rfl rfl) (Graph.row wf s u 12 21 (.una .rcp 18) rfl rfl) (Graph.row wf s u 13 22 (.bin .mul 20 21) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 24 (.bin .mul 0 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .mul 1 23) rfl rfl) (Graph.row wf s u 34 43 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 43⟩ rfl) (by norm_num) rfl rfl rfl

theorem core10 (s0 s1 s2 u1 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x43 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex9 : x9 = (-s2))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (max x9 x10))
    (ex12 : x12 = (s0 * s0))
    (ex13 : x13 = (s1 * s1))
    (ex14 : x14 = (x12 + x13))
    (ex15 : x15 = √x14)
    (ex16 : x16 = (u1 * x11))
    (ex17 : x17 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18a : x10 < x15 → x18 = x15)
    (ex18b : x15 ≤ x10 → x18 = x17)
    (ex19 : x19 = (x15 - x16))
    (ex20 : x20 = (max x19 x10))
    (ex21 : x21 = x18⁻¹)
    (ex22 : x22 = (x20 * x21))
    (ex23a : x10 < x11 → x23 = x22)
    (ex23b : x11 ≤ x10 → x23 = x17)
    (ex24 : x24 = (s0 * x23))
    (ex25 : x25 = (s1 * x23))
    (ex26 : x26 = (s2 + x11))
    (ex43 : x43 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (g0 : x43 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x24 * x24))
    (ey1 : y1 = (x25 * x25))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (s0 * s0))
    (ey4 : y4 = (s1 * s1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = √y5)
    (ey7 : y7 = (x26 - s2))
    (ey8 : y8 = (u1 * y7))
    (ey9 : y9 = (y6 - y8))
    (ey10 : y10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey11 : y11 = (max y9 y10))
    (ey12 : y12 = (y11 * y11))
    : y2 = y12 := by
  have pickx18 : x18 = (if x10 < x15 then x15 else x17) := by
    by_cases hsign : x10 < x15
    · rw [if_pos hsign]; exact ex18a hsign
    · rw [if_neg hsign]; exact ex18b (le_of_not_gt hsign)
  have pickx23 : x23 = (if x10 < x11 then x22 else x17) := by
    by_cases hsign : x10 < x11
    · rw [if_pos hsign]; exact ex23a hsign
    · rw [if_neg hsign]; exact ex23b (le_of_not_gt hsign)
  norm_num at ex10 ex17 ey10
  rw [ey12, ey11, ey10, ey9, ey8, ey7, ey6, ey5, ey4, ey3, ey2, ey1, ey0, ex26, ex25, ex24, pickx23, ex22, ex21, ex20, ex19, pickx18, ex17, ex16, ex15, ex14, ex13, ex12, ex11, ex10, ex9]
  have hx : 0 < s0 := by norm_num [ex43] at g0; linarith only [g0]
  have hs : 0 < (√(s0 * s0 + s1 * s1)) := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
    (mul_pos hx hx) (mul_self_nonneg s1))
  have hsq : (√(s0 * s0 + s1 * s1)) ^ 2 = s0*s0 + s1*s1 :=
    Real.sq_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  rw [add_sub_cancel_left, if_pos hs]
  by_cases h : 0 < (max (-s2) 0)
  · rw [if_pos h]
    calc
      _ = ((√(s0 * s0 + s1 * s1)) * ((max ((√(s0 * s0 + s1 * s1)) - u1 * (max (-s2) 0)) 0) * ((√(s0 * s0 + s1 * s1)))⁻¹))^2 := by
        linear_combination - ((max ((√(s0 * s0 + s1 * s1)) - u1 * (max (-s2) 0)) 0) * ((√(s0 * s0 + s1 * s1)))⁻¹)^2 * hsq
      _ = _ := by rw [mul_left_comm ((√(s0 * s0 + s1 * s1))) (max ((√(s0 * s0 + s1 * s1)) - u1 * (max (-s2) 0)) 0), mul_inv_cancel₀ hs.ne', mul_one, pow_two]
  · have hd : (max (-s2) 0) = 0 := le_antisymm (le_of_not_gt h) (le_max_right _ _)
    rw [if_neg h, hd, mul_zero, sub_zero, max_eq_left hs.le]
    simpa only [mul_one, pow_two] using hsq.symm

/-- remaining tangential speed squared -/
def Fact10 (s u n : Nat → ℝ) : Prop := (((n 0) * (n 0)) + ((n 1) * (n 1))) = ((max (√(((s 0) * (s 0)) + ((s 1) * (s 1))) - ((u 1) * ((n 2) - (s 2)))) (0:ℝ)) * (max (√(((s 0) * (s 0)) + ((s 1) * (s 1))) - ((u 1) * ((n 2) - (s 2)))) (0:ℝ)))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 8 rfl rfl), ← (Graph.state wf s u 2 rfl)]
  exact core10 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 43) _ _ _ _ _ _ _ _ _ _ (0:ℝ) _ _ (Graph.row wf s u 0 9 (.una .neg 2) rfl rfl) (Graph.row wf s u 1 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .max 9 10) rfl rfl) (Graph.row wf s u 3 12 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 4 13 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 5 14 (.bin .add 12 13) rfl rfl) (Graph.row wf s u 6 15 (.una .sqrt 14) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 8 11) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 18 (.ite .gt 15 10 15 17) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 9 18 (.ite .gt 15 10 15 17) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 10 19 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 11 20 (.bin .max 19 10) rfl rfl) (Graph.row wf s u 12 21 (.una .rcp 18) rfl rfl) (Graph.row wf s u 13 22 (.bin .mul 20 21) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 24 (.bin .mul 0 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .mul 1 23) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (Graph.row wf s u 34 43 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (h.get 0 ⟨.ge, 0, 43⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl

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
    Fact10 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h⟩

def gPlan : Near.Plan := (.cut [.fwd 9 40] (2) (0) (.leaf [.fwd 9 1, .fwd 11 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1]) (.leaf [.fwd 9 1, .fwd 11 1, .fwd 16 1, .fwd 19 2, .fwd 22 19, .fwd 42 1]))
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 66), (1, 524289, 66), (2, 524289, 69), (3, 655361, 62), (4, 786433, 62), (5, 786433, 64), (6, 860161, 57)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0)], [(9, 46341, 64), (14, 0, 0)], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(524289, 66), (524289, 66), (524289, 69), (655361, 62), (786433, 62), (786433, 64), (860161, 57)], [], 1, [(524289, 66), (524289, 66), (524289, 69), (655361, 62), (786433, 62), (786433, 64), (860161, 57)], []⟩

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
def stepSource : Source := ⟨7, 2, 0, [
    .state 0,
    .state 1,
    .state 2,
    .inp 0,
    .inp 1,
    .una .neg 2,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 5 6,
    .bin .mul 0 0,
    .bin .mul 1 1,
    .bin .add 8 9,
    .una .sqrt 10,
    .bin .mul 4 7,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 11 6 11 13,
    .bin .sub 11 12,
    .bin .max 15 6,
    .una .rcp 14,
    .bin .mul 16 17,
    .ite .gt 7 6 18 13,
    .bin .mul 0 19,
    .bin .mul 1 19,
    .bin .add 2 7,
    .bin .sub 0 20,
    .bin .mul 3 23,
    .bin .sub 1 21,
    .bin .mul 3 25,
    .bin .sub 2 22,
    .bin .mul 3 27,
    .bin .add 0 20,
    .bin .mul 24 29,
    .bin .add 1 21,
    .bin .mul 26 31,
    .bin .add 30 32,
    .bin .add 2 22,
    .bin .mul 28 34,
    .bin .add 33 35,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 36 37,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4000000000000000 (2) 1],
  [20, 21, 22, 24, 26, 28, 38], [⟨.ge, 0, 39⟩, ⟨.le, 0, 40⟩, ⟨.ge, 1, 41⟩, ⟨.le, 1, 40⟩, ⟨.ge, 2, 41⟩, ⟨.le, 2, 40⟩, ⟨.ge, 3, 42⟩, ⟨.le, 3, 43⟩, ⟨.ge, 4, 6⟩, ⟨.le, 4, 44⟩]⟩
def stepIds : List Nat := [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
