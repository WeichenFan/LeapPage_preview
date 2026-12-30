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
    .lit 0xc059000000000000 (-100) 1,
    .lit 0x4059000000000000 (100) 1,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x412e848000000000 (1000000) 1,
    .lit 0x4024000000000000 (10) 1],
  [24, 25, 26, 28, 30, 32, 42], [⟨.ge, 0, 43⟩, ⟨.le, 0, 44⟩, ⟨.ge, 1, 43⟩, ⟨.le, 1, 44⟩, ⟨.ge, 2, 43⟩, ⟨.le, 2, 44⟩, ⟨.ge, 7, 45⟩, ⟨.le, 7, 46⟩, ⟨.ge, 8, 10⟩, ⟨.le, 8, 47⟩]⟩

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
    .immF 37 4517329193108106637,
    .bit .ge 15 34 37,
    .imm32 66 1,
    .and32 16 66 15,
    .immF 39 4696837146684686336,
    .bit .le 19 34 39,
    .and32 20 16 19,
    .immF 41 0,
    .bit .ge 23 35 41,
    .and32 24 20 23,
    .immF 43 4621819117588971520,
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
    .immF 147 13860109328209412096,
    .bit .ge 37 159 147,
    .and32 38 34 37,
    .immF 149 4636737291354636288,
    .bit .le 41 159 149,
    .and32 42 38 41,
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

def c : Cert := ⟨[7, 8, 10, 17, 41, 43, 44, 45, 46, 47],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 7, 8, 0, 6, 0, 0, 0, 7, 0, 0, 8, 0, 0, 9, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 9, 0, 11, 12, 13, 14, 15, 16, 0, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 0, 42, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0],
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
  have h10 : x27 = s0 - s0*x23 := by linear_combination ex27 - ex24
  have h11 : x28 = s0*u0 - s0*u0*x23 := by linear_combination ex28 + (u0)*h10
  have h12 : y0 = s0*u0*x23 := by linear_combination ey0 + (u0)*ex24
  have h19 : y1 = s0*u0 := by linear_combination ey1 + h11 + h12
  have h20 : y1 = y2 := by linear_combination h19 - ey2
  exact h20

/-- momentum x -/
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
  have h10 : x29 = s1 - s1*x23 := by linear_combination ex29 - ex25
  have h11 : x30 = s1*u0 - s1*u0*x23 := by linear_combination ex30 + (u0)*h10
  have h12 : y0 = s1*u0*x23 := by linear_combination ey0 + (u0)*ex25
  have h19 : y1 = s1*u0 := by linear_combination ey1 + h11 + h12
  have h20 : y1 = y2 := by linear_combination h19 - ey2
  exact h20

/-- momentum y -/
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

/-- momentum z -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 5) + ((n 2) * (u 0))) = ((s 2) * (u 0))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.state wf s u 2 rfl)]
  exact core2 (g.valR s u 2) (g.valR s u 7) (g.valR s u 11) (g.valR s u 26) (g.valR s u 31) (g.valR s u 32) _ _ _ (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (Graph.row wf s u 22 31 (.bin .sub 2 26) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 7 31) rfl rfl) rfl rfl rfl

theorem core3 (s0 s1 s2 u0 x11 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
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
    (ey0 : y0 = (s0 * s0))
    (ey1 : y1 = (s1 * s1))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey4 : y4 = (s2 * s2))
    (ey5 : y5 = (y2 + y4))
    (ey6 : y6 = (x24 * x24))
    (ey7 : y7 = (x25 * x25))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (x26 * x26))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (y5 - y10))
    (ey12 : y12 = (u0 * y11))
    (ey13 : y13 = (y3 * y12))
    : x42 = y13 := by
  have h16 : x27 = s0 - s0*x23 := by linear_combination ex27 - ex24
  have h17 : x28 = s0*u0 - s0*u0*x23 := by linear_combination ex28 + (u0)*h16
  have h18 : x29 = s1 - s1*x23 := by linear_combination ex29 - ex25
  have h19 : x30 = s1*u0 - s1*u0*x23 := by linear_combination ex30 + (u0)*h18
  have h20 : x31 = -x11 := by linear_combination ex31 - ex26
  have h21 : x32 = -u0*x11 := by linear_combination ex32 + (u0)*h20
  have h22 : x33 = s0 + s0*x23 := by linear_combination ex33 + ex24
  have h23 : x34 = s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x23^(2:ℕ) := by linear_combination ex34 + (x33)*h17 + (s0*u0 - s0*u0*x23)*h22
  have h24 : x35 = s1 + s1*x23 := by linear_combination ex35 + ex25
  have h25 : x36 = s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x23^(2:ℕ) := by linear_combination ex36 + (x35)*h19 + (s1*u0 - s1*u0*x23)*h24
  have h26 : x37 = s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x23^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x23^(2:ℕ) := by linear_combination ex37 + h23 + h25
  have h27 : x38 = 2*s2 + x11 := by linear_combination ex38 + ex26
  have h28 : x39 = -2*s2*u0*x11 - u0*x11^(2:ℕ) := by linear_combination ex39 + (x38)*h21 + (-u0*x11)*h27
  have h29 : x40 = s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x23^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x23^(2:ℕ) - 2*s2*u0*x11 - u0*x11^(2:ℕ) := by linear_combination ex40 + h26 + h28
  have h30 : x42 = 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0*x23^(2:ℕ) + 1/2*s1^(2:ℕ)*u0 - 1/2*s1^(2:ℕ)*u0*x23^(2:ℕ) - s2*u0*x11 - 1/2*u0*x11^(2:ℕ) := by linear_combination ex42 + (x41)*h29 + (s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x23^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x23^(2:ℕ) - 2*s2*u0*x11 - u0*x11^(2:ℕ))*ex41
  have h31 : y2 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ey2 + ey0 + ey1
  have h32 : y5 = s0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey5 + h31 + ey4
  have h33 : y6 = s0^(2:ℕ)*x23^(2:ℕ) := by linear_combination ey6 + (x24)*ex24 + (s0*x23)*ex24
  have h34 : y7 = s1^(2:ℕ)*x23^(2:ℕ) := by linear_combination ey7 + (x25)*ex25 + (s1*x23)*ex25
  have h35 : y8 = s0^(2:ℕ)*x23^(2:ℕ) + s1^(2:ℕ)*x23^(2:ℕ) := by linear_combination ey8 + h33 + h34
  have h36 : y9 = 2*s2*x11 + s2^(2:ℕ) + x11^(2:ℕ) := by linear_combination ey9 + (x26)*ex26 + (s2 + x11)*ex26
  have h37 : y10 = s0^(2:ℕ)*x23^(2:ℕ) + s1^(2:ℕ)*x23^(2:ℕ) + 2*s2*x11 + s2^(2:ℕ) + x11^(2:ℕ) := by linear_combination ey10 + h35 + h36
  have h38 : y11 = s0^(2:ℕ) - s0^(2:ℕ)*x23^(2:ℕ) + s1^(2:ℕ) - s1^(2:ℕ)*x23^(2:ℕ) - 2*s2*x11 - x11^(2:ℕ) := by linear_combination ey11 + h32 - h37
  have h39 : y12 = s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x23^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x23^(2:ℕ) - 2*s2*u0*x11 - u0*x11^(2:ℕ) := by linear_combination ey12 + (u0)*h38
  have h40 : y13 = 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0*x23^(2:ℕ) + 1/2*s1^(2:ℕ)*u0 - 1/2*s1^(2:ℕ)*u0*x23^(2:ℕ) - s2*u0*x11 - 1/2*u0*x11^(2:ℕ) := by linear_combination ey13 + (y12)*ey3 + (1/2)*h39
  have h41 : x42 = y13 := by linear_combination h30 - h40
  exact h41

/-- energy balance -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 6) = ((1/2:ℝ) * ((u 0) * (((((s 0) * (s 0)) + ((s 1) * (s 1))) + ((s 2) * (s 2))) - ((((n 0) * (n 0)) + ((n 1) * (n 1))) + ((n 2) * (n 2))))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 7 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 11) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) _ _ _ (1/2:ℝ) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 15 24 (.bin .mul 0 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .mul 1 23) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 0 24) rfl rfl) (Graph.row wf s u 19 28 (.bin .mul 7 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .sub 1 25) rfl rfl) (Graph.row wf s u 21 30 (.bin .mul 7 29) rfl rfl) (Graph.row wf s u 22 31 (.bin .sub 2 26) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 7 31) rfl rfl) (Graph.row wf s u 24 33 (.bin .add 0 24) rfl rfl) (Graph.row wf s u 25 34 (.bin .mul 28 33) rfl rfl) (Graph.row wf s u 26 35 (.bin .add 1 25) rfl rfl) (Graph.row wf s u 27 36 (.bin .mul 30 35) rfl rfl) (Graph.row wf s u 28 37 (.bin .add 34 36) rfl rfl) (Graph.row wf s u 29 38 (.bin .add 2 26) rfl rfl) (Graph.row wf s u 30 39 (.bin .mul 32 38) rfl rfl) (Graph.row wf s u 31 40 (.bin .add 37 39) rfl rfl) (Graph.row wf s u 32 41 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 33 42 (.bin .mul 40 41) rfl rfl) rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s0 s1 s2 u0 u1 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x45 y0 : ℝ)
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
    (ex45 : x45 = ((4722366482869645:ℤ):ℝ)/((4722366482869645213696:ℕ):ℝ))
    (g6 : x45 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x10 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x42 := by
  rcases lt_or_ge x9 x10 with c0 | c0
  · have h12 : x11 = 0 := by linear_combination (max_no ex11 c0.le) + ex10
    have h23 : (0:ℝ) ≤ 0 := by norm_num
    have h24 : x11 ≤ x10 := by linear_combination h23 + h12 - ex10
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
    have h37 : x26 = s2 := by linear_combination ex26 + h12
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
      · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex45
        have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
        have h12 : (0:ℝ) < -s2 := by linear_combination c1 - ex10 + h11
        have h17 : x20 = 0 := by linear_combination (max_no ex20 c2.le) + ex10
        have h18 : x22 = 0 := by linear_combination ex22 + (x21)*h17
        have h19 : x23 = 0 := by linear_combination (ex23a c1) + h18
        have h20 : x24 = 0 := by linear_combination ex24 + (s0)*h19
        have h21 : x27 = s0 := by linear_combination ex27 - h20
        have h22 : x28 = s0*u0 := by linear_combination ex28 + (u0)*h21
        have h23 : x33 = s0 := by linear_combination ex33 + h20
        have h24 : x34 = s0^(2:ℕ)*u0 := by linear_combination ex34 + (x33)*h22 + (s0*u0)*h23
        have h25 : x25 = 0 := by linear_combination ex25 + (s1)*h19
        have h26 : x29 = s1 := by linear_combination ex29 - h25
        have h27 : x30 = s1*u0 := by linear_combination ex30 + (u0)*h26
        have h28 : x35 = s1 := by linear_combination ex35 + h25
        have h29 : x36 = s1^(2:ℕ)*u0 := by linear_combination ex36 + (x35)*h27 + (s1*u0)*h28
        have h30 : x37 = s0^(2:ℕ)*u0 + s1^(2:ℕ)*u0 := by linear_combination ex37 + h24 + h29
        have h31 : x26 = 0 := by linear_combination ex26 + h11
        have h32 : x31 = s2 := by linear_combination ex31 - h31
        have h33 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h32
        have h34 : x38 = s2 := by linear_combination ex38 + h31
        have h35 : x39 = s2^(2:ℕ)*u0 := by linear_combination ex39 + (x38)*h33 + (s2*u0)*h34
        have h36 : x40 = s0^(2:ℕ)*u0 + s1^(2:ℕ)*u0 + s2^(2:ℕ)*u0 := by linear_combination ex40 + h30 + h35
        have h37 : x42 = 1/2*s0^(2:ℕ)*u0 + 1/2*s1^(2:ℕ)*u0 + 1/2*s2^(2:ℕ)*u0 := by linear_combination ex42 + (x41)*h36 + (s0^(2:ℕ)*u0 + s1^(2:ℕ)*u0 + s2^(2:ℕ)*u0)*ex41
        have h38 : (0:ℝ) < u0 := by linear_combination h6
        have h39 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0 + 1/2*s1^(2:ℕ)*u0 + 1/2*s2^(2:ℕ)*u0 := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) h38.le) + 1/2*(mul_nonneg (sq_nonneg (s1^(1:ℕ))) h38.le) + 1/2*(mul_pos (pow_pos h12 2) h38)
        have h40 : y0 ≤ x42 := by linear_combination h39 + ey0 - h37
        exact h40
      · rcases lt_or_ge x10 x15 with c3 | c3
        · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex45
          have h8 : (0:ℝ) ≤ u1 := by linear_combination g8 - ex10
          have h10 : (0:ℝ) ≤ -s2 := by linear_combination c0 - ex10 + ex9
          have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
          have h12 : (0:ℝ) < -s2 := by linear_combination c1 - ex10 + h11
          have h13 : x14 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ex14 + ex12 + ex13
          have h14 : (0:ℝ) < x15 := by linear_combination c3 - ex10
          have h15 : x16 = -s2*u1 := by linear_combination ex16 + (u1)*h11
          have h16 : x19 = s2*u1 + x15 := by linear_combination ex19 - h15
          have h17 : (0:ℝ) ≤ s2*u1 + x15 := by linear_combination c2 - ex10 + h16
          have h18 : x20 = s2*u1 + x15 := by linear_combination (max_yes ex20 c2) + h16
          have h19 : x22 = s2*u1*x21 + x15*x21 := by linear_combination ex22 + (x21)*h18
          have h20 : x23 = s2*u1*x21 + x15*x21 := by linear_combination (ex23a c1) + h19
          have h21 : x24 = s0*s2*u1*x21 + s0*x15*x21 := by linear_combination ex24 + (s0)*h20
          have h22 : x27 = s0 - s0*s2*u1*x21 - s0*x15*x21 := by linear_combination ex27 - h21
          have h23 : x28 = -s0*s2*u0*u1*x21 + s0*u0 - s0*u0*x15*x21 := by linear_combination ex28 + (u0)*h22
          have h24 : x33 = s0 + s0*s2*u1*x21 + s0*x15*x21 := by linear_combination ex33 + h21
          have h25 : x34 = -2*s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ex34 + (x33)*h23 + (-s0*s2*u0*u1*x21 + s0*u0 - s0*u0*x15*x21)*h24
          have h26 : x25 = s1*s2*u1*x21 + s1*x15*x21 := by linear_combination ex25 + (s1)*h20
          have h27 : x29 = s1 - s1*s2*u1*x21 - s1*x15*x21 := by linear_combination ex29 - h26
          have h28 : x30 = -s1*s2*u0*u1*x21 + s1*u0 - s1*u0*x15*x21 := by linear_combination ex30 + (u0)*h27
          have h29 : x35 = s1 + s1*s2*u1*x21 + s1*x15*x21 := by linear_combination ex35 + h26
          have h30 : x36 = -2*s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ex36 + (x35)*h28 + (-s1*s2*u0*u1*x21 + s1*u0 - s1*u0*x15*x21)*h29
          have h31 : x37 = -2*s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ex37 + h25 + h30
          have h32 : x26 = 0 := by linear_combination ex26 + h11
          have h33 : x31 = s2 := by linear_combination ex31 - h32
          have h34 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h33
          have h35 : x38 = s2 := by linear_combination ex38 + h32
          have h36 : x39 = s2^(2:ℕ)*u0 := by linear_combination ex39 + (x38)*h34 + (s2*u0)*h35
          have h37 : x40 = -2*s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) + s2^(2:ℕ)*u0 := by linear_combination ex40 + h31 + h36
          have h38 : x42 = -s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) - s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + 1/2*s1^(2:ℕ)*u0 - 1/2*s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) + 1/2*s2^(2:ℕ)*u0 := by linear_combination ex42 + (x41)*h37 + (-2*s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0 - s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0 - s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) + s2^(2:ℕ)*u0)*ex41
          have h39 : (0:ℝ) < u0 := by linear_combination h6
          have h40 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg s0) - ex12
          have h42 : (0:ℝ) ≤ x13 := by linear_combination (mul_self_nonneg s1) - ex13
          have h44 : (0:ℝ) ≤ x14 := by linear_combination h40 + h42 - ex14
          have h45 : (0:ℝ) ≤ s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination (sq_nonneg (s0^(1:ℕ))) + (sq_nonneg (s1^(1:ℕ)))
          have h47 : (0:ℝ) < x18 := by linear_combination h14 - (ex18a c3)
          have h49 : (x15)*x21 = 1 := by linear_combination (rcp_rel ex21 h47.ne') + (-x21)*(ex18a c3)
          have h50 : x15^(2:ℕ) = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination (sqrt_rel ex15 h44) + h13
          have h51 : (0:ℝ) ≤ -1/2*s2 + 1/2*s2*u1^(2:ℕ) + u1*x15 := by linear_combination 1/2*h10 + 1/2*(mul_nonneg h8 h14.le) + 1/2*(mul_nonneg h8 h17)
          have h52 : (0:ℝ) ≤ -1/2*s0^(2:ℕ)*s2 + 1/2*s0^(2:ℕ)*s2*u1^(2:ℕ) + s0^(2:ℕ)*u1*x15 - 1/2*s1^(2:ℕ)*s2 + 1/2*s1^(2:ℕ)*s2*u1^(2:ℕ) + s1^(2:ℕ)*u1*x15 := by linear_combination (mul_nonneg h45 h51)
          have h53 : (0:ℝ) ≤ -s0^(2:ℕ)*s2*u0*u1*x15 + 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) - s1^(2:ℕ)*s2*u0*u1*x15 + 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0 - 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) := by linear_combination (mul_nonneg (mul_pos h12 h39).le h52)
          have h54 : (0:ℝ) ≤ -s0^(2:ℕ)*s2*u0*u1*x15 - 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) - s1^(2:ℕ)*s2*u0*u1*x15 - 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) + 1/2*s2^(2:ℕ)*u0*x15^(2:ℕ) := by linear_combination h53 + (-((1/2*s2^(2:ℕ)*u0)*(x15^(0:ℕ)*(s0^(2:ℕ) + s1^(2:ℕ))^(0:ℕ))))*h50
          have h55 : (0:ℝ) ≤ -s0^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + 1/2*s0^(2:ℕ)*u0 - 1/2*s0^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) - s1^(2:ℕ)*s2*u0*u1*x15*x21^(2:ℕ) - 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ)*x21^(2:ℕ) + 1/2*s1^(2:ℕ)*u0 - 1/2*s1^(2:ℕ)*u0*x15^(2:ℕ)*x21^(2:ℕ) + 1/2*s2^(2:ℕ)*u0 := nonneg_of_mul (pow_pos h14 2) (by linear_combination h54 + (-((-s0^(2:ℕ)*s2*u0*u1*x15 - 1/2*s0^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) - 1/2*s0^(2:ℕ)*u0*x15^(2:ℕ) - s1^(2:ℕ)*s2*u0*u1*x15 - 1/2*s1^(2:ℕ)*s2^(2:ℕ)*u0*u1^(2:ℕ) - 1/2*s1^(2:ℕ)*u0*x15^(2:ℕ))*(x15)^(0:ℕ)*(((x15)*x21)^(0:ℕ) + ((x15)*x21)^(1:ℕ))))*h49)
          have h56 : y0 ≤ x42 := by linear_combination h55 + ey0 - h38
          exact h56
        · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex45
          have h8 : (0:ℝ) ≤ u1 := by linear_combination g8 - ex10
          have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
          have h12 : (0:ℝ) < -s2 := by linear_combination c1 - ex10 + h11
          have h14 : (0:ℝ) ≤ -x15 := by linear_combination c3 + ex10
          have h15 : x16 = -s2*u1 := by linear_combination ex16 + (u1)*h11
          have h16 : x19 = s2*u1 + x15 := by linear_combination ex19 - h15
          have h26 : (0:ℝ) ≤ -s2*u1 - x15 := by linear_combination h14 + (mul_nonneg h12.le h8)
          have h27 : x19 ≤ x10 := by linear_combination h26 + h16 - ex10
          have h28 : x20 = 0 := by linear_combination (max_no ex20 h27) + ex10
          have h29 : x18 = 1 := by linear_combination (ex18b c3) + ex17
          have h30 : x21 = 1 := (ex21.trans (congrArg Inv.inv h29)).trans (by norm_num)
          have h31 : x22 = 0 := by linear_combination ex22 + (x21)*h28 + (0)*h30
          have h32 : x23 = 0 := by linear_combination (ex23a c1) + h31
          have h33 : x24 = 0 := by linear_combination ex24 + (s0)*h32
          have h34 : x27 = s0 := by linear_combination ex27 - h33
          have h35 : x28 = s0*u0 := by linear_combination ex28 + (u0)*h34
          have h36 : x33 = s0 := by linear_combination ex33 + h33
          have h37 : x34 = s0^(2:ℕ)*u0 := by linear_combination ex34 + (x33)*h35 + (s0*u0)*h36
          have h38 : x25 = 0 := by linear_combination ex25 + (s1)*h32
          have h39 : x29 = s1 := by linear_combination ex29 - h38
          have h40 : x30 = s1*u0 := by linear_combination ex30 + (u0)*h39
          have h41 : x35 = s1 := by linear_combination ex35 + h38
          have h42 : x36 = s1^(2:ℕ)*u0 := by linear_combination ex36 + (x35)*h40 + (s1*u0)*h41
          have h43 : x37 = s0^(2:ℕ)*u0 + s1^(2:ℕ)*u0 := by linear_combination ex37 + h37 + h42
          have h44 : x26 = 0 := by linear_combination ex26 + h11
          have h45 : x31 = s2 := by linear_combination ex31 - h44
          have h46 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h45
          have h47 : x38 = s2 := by linear_combination ex38 + h44
          have h48 : x39 = s2^(2:ℕ)*u0 := by linear_combination ex39 + (x38)*h46 + (s2*u0)*h47
          have h49 : x40 = s0^(2:ℕ)*u0 + s1^(2:ℕ)*u0 + s2^(2:ℕ)*u0 := by linear_combination ex40 + h43 + h48
          have h50 : x42 = 1/2*s0^(2:ℕ)*u0 + 1/2*s1^(2:ℕ)*u0 + 1/2*s2^(2:ℕ)*u0 := by linear_combination ex42 + (x41)*h49 + (s0^(2:ℕ)*u0 + s1^(2:ℕ)*u0 + s2^(2:ℕ)*u0)*ex41
          have h51 : (0:ℝ) < u0 := by linear_combination h6
          have h52 : (0:ℝ) ≤ 1/2*s0^(2:ℕ)*u0 + 1/2*s1^(2:ℕ)*u0 + 1/2*s2^(2:ℕ)*u0 := by linear_combination 1/2*(mul_nonneg (sq_nonneg (s0^(1:ℕ))) h51.le) + 1/2*(mul_nonneg (sq_nonneg (s1^(1:ℕ))) h51.le) + 1/2*(mul_pos (pow_pos h12 2) h51)
          have h53 : y0 ≤ x42 := by linear_combination h52 + ey0 - h50
          exact h53
    · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex45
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

/-- energy is only lost -/
def Fact4 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 6)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 45) (0:ℝ) (Graph.row wf s u 0 9 (.una .neg 2) rfl rfl) (Graph.row wf s u 1 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .max 9 10) rfl rfl) (Graph.row wf s u 3 12 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 4 13 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 5 14 (.bin .add 12 13) rfl rfl) (Graph.row wf s u 6 15 (.una .sqrt 14) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 8 11) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 18 (.ite .gt 15 10 15 17) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 9 18 (.ite .gt 15 10 15 17) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 10 19 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 11 20 (.bin .max 19 10) rfl rfl) (Graph.row wf s u 12 21 (.una .rcp 18) rfl rfl) (Graph.row wf s u 13 22 (.bin .mul 20 21) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 24 (.bin .mul 0 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .mul 1 23) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 0 24) rfl rfl) (Graph.row wf s u 19 28 (.bin .mul 7 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .sub 1 25) rfl rfl) (Graph.row wf s u 21 30 (.bin .mul 7 29) rfl rfl) (Graph.row wf s u 22 31 (.bin .sub 2 26) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 7 31) rfl rfl) (Graph.row wf s u 24 33 (.bin .add 0 24) rfl rfl) (Graph.row wf s u 25 34 (.bin .mul 28 33) rfl rfl) (Graph.row wf s u 26 35 (.bin .add 1 25) rfl rfl) (Graph.row wf s u 27 36 (.bin .mul 30 35) rfl rfl) (Graph.row wf s u 28 37 (.bin .add 34 36) rfl rfl) (Graph.row wf s u 29 38 (.bin .add 2 26) rfl rfl) (Graph.row wf s u 30 39 (.bin .mul 32 38) rfl rfl) (Graph.row wf s u 31 40 (.bin .add 37 39) rfl rfl) (Graph.row wf s u 32 41 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 33 42 (.bin .mul 40 41) rfl rfl) (Graph.row wf s u 36 45 (.lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696) rfl rfl) (h.get 6 ⟨.ge, 7, 45⟩ rfl) (h.get 8 ⟨.ge, 8, 10⟩ rfl) (by norm_num)

theorem core5 (s0 s1 s2 u0 u1 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x45 y0 y1 y2 y3 y4 y5 : ℝ)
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
    (ex27 : x27 = (s0 - x24))
    (ex28 : x28 = (u0 * x27))
    (ex29 : x29 = (s1 - x25))
    (ex30 : x30 = (u0 * x29))
    (ex31 : x31 = (s2 - x26))
    (ex32 : x32 = (u0 * x31))
    (ex45 : x45 = ((4722366482869645:ℤ):ℝ)/((4722366482869645213696:ℕ):ℝ))
    (g6 : x45 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g8 : x10 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x28 * x28))
    (ey1 : y1 = (x30 * x30))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u1 * u1))
    (ey4 : y4 = (x32 * y3))
    (ey5 : y5 = (x32 * y4))
    : y2 ≤ y5 := by
  rcases lt_or_ge x9 x10 with c0 | c0
  · have h12 : x11 = 0 := by linear_combination (max_no ex11 c0.le) + ex10
    have h23 : (0:ℝ) ≤ 0 := by norm_num
    have h24 : x11 ≤ x10 := by linear_combination h23 + h12 - ex10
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
    have h35 : x26 = s2 := by linear_combination ex26 + h12
    have h36 : x31 = 0 := by linear_combination ex31 - h35
    have h37 : x32 = 0 := by linear_combination ex32 + (u0)*h36
    have h38 : y4 = 0 := by linear_combination ey4 + (y3)*h37 + (0)*ey3
    have h39 : y5 = 0 := by linear_combination ey5 + (y4)*h37 + (0)*h38
    have h40 : y2 ≤ y5 := by linear_combination h23 + h34 - h39
    exact h40
  · rcases lt_or_ge x10 x11 with c1 | c1
    · rcases lt_or_ge x19 x10 with c2 | c2
      · rcases lt_or_ge x10 x15 with c3 | c3
        · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex45
          have h8 : (0:ℝ) ≤ u1 := by linear_combination g8 - ex10
          have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
          have h12 : (0:ℝ) < -s2 := by linear_combination c1 - ex10 + h11
          have h13 : x14 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ex14 + ex12 + ex13
          have h14 : (0:ℝ) < x15 := by linear_combination c3 - ex10
          have h15 : x16 = -s2*u1 := by linear_combination ex16 + (u1)*h11
          have h16 : x19 = s2*u1 + x15 := by linear_combination ex19 - h15
          have h17 : (0:ℝ) < -s2*u1 - x15 := by linear_combination c2 - h16 + ex10
          have h18 : x20 = 0 := by linear_combination (max_no ex20 c2.le) + ex10
          have h19 : x22 = 0 := by linear_combination ex22 + (x21)*h18
          have h20 : x23 = 0 := by linear_combination (ex23a c1) + h19
          have h21 : x24 = 0 := by linear_combination ex24 + (s0)*h20
          have h22 : x27 = s0 := by linear_combination ex27 - h21
          have h23 : x28 = s0*u0 := by linear_combination ex28 + (u0)*h22
          have h24 : y0 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey0 + (x28)*h23 + (s0*u0)*h23
          have h25 : x25 = 0 := by linear_combination ex25 + (s1)*h20
          have h26 : x29 = s1 := by linear_combination ex29 - h25
          have h27 : x30 = s1*u0 := by linear_combination ex30 + (u0)*h26
          have h28 : y1 = s1^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey1 + (x30)*h27 + (s1*u0)*h27
          have h29 : y2 = s0^(2:ℕ)*u0^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey2 + h24 + h28
          have h30 : x26 = 0 := by linear_combination ex26 + h11
          have h31 : x31 = s2 := by linear_combination ex31 - h30
          have h32 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h31
          have h33 : y4 = s2*u0*u1^(2:ℕ) := by linear_combination ey4 + (y3)*h32 + (s2*u0)*ey3
          have h34 : y5 = s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey5 + (y4)*h32 + (s2*u0)*h33
          have h35 : (0:ℝ) < u0 := by linear_combination h6
          have h36 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg s0) - ex12
          have h38 : (0:ℝ) ≤ x13 := by linear_combination (mul_self_nonneg s1) - ex13
          have h40 : (0:ℝ) ≤ x14 := by linear_combination h36 + h38 - ex14
          have h42 : x15^(2:ℕ) = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination (sqrt_rel ex15 h40) + h13
          have h44 : (0:ℝ) ≤ -s0^(2:ℕ) - s1^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) := by linear_combination (mul_nonneg (mul_nonneg h12.le h8) h17.le) + (mul_pos h14 h17) + (1*((-1)*(x15^(0:ℕ)*(s0^(2:ℕ) + s1^(2:ℕ))^(0:ℕ))))*h42
          have h45 : (0:ℝ) ≤ -s0^(2:ℕ)*u0^(2:ℕ) - s1^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination (mul_nonneg (pow_pos h35 2).le h44)
          have h46 : y2 ≤ y5 := by linear_combination h45 + h29 - h34
          exact h46
        · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex45
          have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
          have h12 : (0:ℝ) < -s2 := by linear_combination c1 - ex10 + h11
          have h13 : x14 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ex14 + ex12 + ex13
          have h14 : (0:ℝ) ≤ -x15 := by linear_combination c3 + ex10
          have h18 : x20 = 0 := by linear_combination (max_no ex20 c2.le) + ex10
          have h19 : x18 = 1 := by linear_combination (ex18b c3) + ex17
          have h20 : x21 = 1 := (ex21.trans (congrArg Inv.inv h19)).trans (by norm_num)
          have h21 : x22 = 0 := by linear_combination ex22 + (x21)*h18 + (0)*h20
          have h22 : x23 = 0 := by linear_combination (ex23a c1) + h21
          have h23 : x24 = 0 := by linear_combination ex24 + (s0)*h22
          have h24 : x27 = s0 := by linear_combination ex27 - h23
          have h25 : x28 = s0*u0 := by linear_combination ex28 + (u0)*h24
          have h26 : y0 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey0 + (x28)*h25 + (s0*u0)*h25
          have h27 : x25 = 0 := by linear_combination ex25 + (s1)*h22
          have h28 : x29 = s1 := by linear_combination ex29 - h27
          have h29 : x30 = s1*u0 := by linear_combination ex30 + (u0)*h28
          have h30 : y1 = s1^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey1 + (x30)*h29 + (s1*u0)*h29
          have h31 : y2 = s0^(2:ℕ)*u0^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey2 + h26 + h30
          have h32 : x26 = 0 := by linear_combination ex26 + h11
          have h33 : x31 = s2 := by linear_combination ex31 - h32
          have h34 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h33
          have h35 : y4 = s2*u0*u1^(2:ℕ) := by linear_combination ey4 + (y3)*h34 + (s2*u0)*ey3
          have h36 : y5 = s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey5 + (y4)*h34 + (s2*u0)*h35
          have h37 : (0:ℝ) < u0 := by linear_combination h6
          have h38 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg s0) - ex12
          have h40 : (0:ℝ) ≤ x13 := by linear_combination (mul_self_nonneg s1) - ex13
          have h42 : (0:ℝ) ≤ x14 := by linear_combination h38 + h40 - ex14
          have h44 : x15^(2:ℕ) = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination (sqrt_rel ex15 h42) + h13
          have h45 : (0:ℝ) ≤ x15 := sqrt_nonneg' ex15
          have h46 : (0:ℝ) ≤ -s0^(2:ℕ) - s1^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) := by linear_combination (mul_nonneg (pow_pos h12 2).le (sq_nonneg (u1^(1:ℕ)))) + (mul_nonneg h14 h45) + (1*((-1)*(x15^(0:ℕ)*(s0^(2:ℕ) + s1^(2:ℕ))^(0:ℕ))))*h44
          have h47 : (0:ℝ) ≤ -s0^(2:ℕ)*u0^(2:ℕ) - s1^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination (mul_nonneg (pow_pos h37 2).le h46)
          have h48 : y2 ≤ y5 := by linear_combination h47 + h31 - h36
          exact h48
      · rcases lt_or_ge x10 x15 with c3 | c3
        · have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
          have h13 : x14 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ex14 + ex12 + ex13
          have h14 : (0:ℝ) < x15 := by linear_combination c3 - ex10
          have h15 : x16 = -s2*u1 := by linear_combination ex16 + (u1)*h11
          have h16 : x19 = s2*u1 + x15 := by linear_combination ex19 - h15
          have h18 : x20 = s2*u1 + x15 := by linear_combination (max_yes ex20 c2) + h16
          have h19 : x22 = s2*u1*x21 + x15*x21 := by linear_combination ex22 + (x21)*h18
          have h20 : x23 = s2*u1*x21 + x15*x21 := by linear_combination (ex23a c1) + h19
          have h21 : x24 = s0*s2*u1*x21 + s0*x15*x21 := by linear_combination ex24 + (s0)*h20
          have h22 : x27 = s0 - s0*s2*u1*x21 - s0*x15*x21 := by linear_combination ex27 - h21
          have h23 : x28 = -s0*s2*u0*u1*x21 + s0*u0 - s0*u0*x15*x21 := by linear_combination ex28 + (u0)*h22
          have h24 : y0 = 2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) - 2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 + s0^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0^(2:ℕ) - 2*s0^(2:ℕ)*u0^(2:ℕ)*x15*x21 + s0^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ey0 + (x28)*h23 + (-s0*s2*u0*u1*x21 + s0*u0 - s0*u0*x15*x21)*h23
          have h25 : x25 = s1*s2*u1*x21 + s1*x15*x21 := by linear_combination ex25 + (s1)*h20
          have h26 : x29 = s1 - s1*s2*u1*x21 - s1*x15*x21 := by linear_combination ex29 - h25
          have h27 : x30 = -s1*s2*u0*u1*x21 + s1*u0 - s1*u0*x15*x21 := by linear_combination ex30 + (u0)*h26
          have h28 : y1 = 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 + s1^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ) - 2*s1^(2:ℕ)*u0^(2:ℕ)*x15*x21 + s1^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ey1 + (x30)*h27 + (-s1*s2*u0*u1*x21 + s1*u0 - s1*u0*x15*x21)*h27
          have h29 : y2 = 2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) - 2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 + s0^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) + s0^(2:ℕ)*u0^(2:ℕ) - 2*s0^(2:ℕ)*u0^(2:ℕ)*x15*x21 + s0^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) + 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 + s1^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ) - 2*s1^(2:ℕ)*u0^(2:ℕ)*x15*x21 + s1^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) := by linear_combination ey2 + h24 + h28
          have h30 : x26 = 0 := by linear_combination ex26 + h11
          have h31 : x31 = s2 := by linear_combination ex31 - h30
          have h32 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h31
          have h33 : y4 = s2*u0*u1^(2:ℕ) := by linear_combination ey4 + (y3)*h32 + (s2*u0)*ey3
          have h34 : y5 = s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey5 + (y4)*h32 + (s2*u0)*h33
          have h36 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg s0) - ex12
          have h38 : (0:ℝ) ≤ x13 := by linear_combination (mul_self_nonneg s1) - ex13
          have h40 : (0:ℝ) ≤ x14 := by linear_combination h36 + h38 - ex14
          have h43 : (0:ℝ) < x18 := by linear_combination h14 - (ex18a c3)
          have h44 : (x15)*x21 = 1 := by linear_combination (rcp_rel ex21 h43.ne') + (-x21)*(ex18a c3)
          have h45 : x15^(2:ℕ) = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination (sqrt_rel ex15 h40) + h13
          have h46 : (0:ℝ) ≤ 0 := by norm_num
          have h47 : (0:ℝ) ≤ -s0^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) - s1^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x15^(2:ℕ) := by linear_combination h46 + (-((s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ))*(x15^(0:ℕ)*(s0^(2:ℕ) + s1^(2:ℕ))^(0:ℕ))))*h45
          have h48 : (0:ℝ) ≤ -2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) + 2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 - s0^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) - s0^(2:ℕ)*u0^(2:ℕ) + 2*s0^(2:ℕ)*u0^(2:ℕ)*x15*x21 - s0^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15*x21^(2:ℕ) + 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x21 - s1^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ)*x21^(2:ℕ) - s1^(2:ℕ)*u0^(2:ℕ) + 2*s1^(2:ℕ)*u0^(2:ℕ)*x15*x21 - s1^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ)*x21^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := nonneg_of_mul (pow_pos h14 2) (by linear_combination h47 + (-((2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1 + 2*s0^(2:ℕ)*u0^(2:ℕ)*x15 + 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1 + 2*s1^(2:ℕ)*u0^(2:ℕ)*x15)*(x15)^(1:ℕ)*(((x15)*x21)^(0:ℕ)) + (-2*s0^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15 - s0^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) - s0^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ) - 2*s1^(2:ℕ)*s2*u0^(2:ℕ)*u1*x15 - s1^(2:ℕ)*s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) - s1^(2:ℕ)*u0^(2:ℕ)*x15^(2:ℕ))*(x15)^(0:ℕ)*(((x15)*x21)^(0:ℕ) + ((x15)*x21)^(1:ℕ))))*h44)
          have h49 : y2 ≤ y5 := by linear_combination h48 + h29 - h34
          exact h49
        · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex45
          have h8 : (0:ℝ) ≤ u1 := by linear_combination g8 - ex10
          have h11 : x11 = -s2 := by linear_combination (max_yes ex11 c0) + ex9
          have h12 : (0:ℝ) < -s2 := by linear_combination c1 - ex10 + h11
          have h13 : x14 = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination ex14 + ex12 + ex13
          have h14 : (0:ℝ) ≤ -x15 := by linear_combination c3 + ex10
          have h15 : x16 = -s2*u1 := by linear_combination ex16 + (u1)*h11
          have h16 : x19 = s2*u1 + x15 := by linear_combination ex19 - h15
          have h18 : (0:ℝ) ≤ x12 := by linear_combination (mul_self_nonneg s0) - ex12
          have h20 : (0:ℝ) ≤ x13 := by linear_combination (mul_self_nonneg s1) - ex13
          have h22 : (0:ℝ) ≤ x14 := by linear_combination h18 + h20 - ex14
          have h24 : (0:ℝ) ≤ x15 := sqrt_nonneg' ex15
          have h25 : x15^(2:ℕ) = s0^(2:ℕ) + s1^(2:ℕ) := by linear_combination (sqrt_rel ex15 h22) + h13
          have h26 : (0:ℝ) ≤ -s2*u1 - x15 := by linear_combination h14 + (mul_nonneg h12.le h8)
          have h27 : x19 ≤ x10 := by linear_combination h26 + h16 - ex10
          have h28 : x20 = 0 := by linear_combination (max_no ex20 h27) + ex10
          have h29 : x18 = 1 := by linear_combination (ex18b c3) + ex17
          have h30 : x21 = 1 := (ex21.trans (congrArg Inv.inv h29)).trans (by norm_num)
          have h31 : x22 = 0 := by linear_combination ex22 + (x21)*h28 + (0)*h30
          have h32 : x23 = 0 := by linear_combination (ex23a c1) + h31
          have h33 : x24 = 0 := by linear_combination ex24 + (s0)*h32
          have h34 : x27 = s0 := by linear_combination ex27 - h33
          have h35 : x28 = s0*u0 := by linear_combination ex28 + (u0)*h34
          have h36 : y0 = s0^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey0 + (x28)*h35 + (s0*u0)*h35
          have h37 : x25 = 0 := by linear_combination ex25 + (s1)*h32
          have h38 : x29 = s1 := by linear_combination ex29 - h37
          have h39 : x30 = s1*u0 := by linear_combination ex30 + (u0)*h38
          have h40 : y1 = s1^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey1 + (x30)*h39 + (s1*u0)*h39
          have h41 : y2 = s0^(2:ℕ)*u0^(2:ℕ) + s1^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey2 + h36 + h40
          have h42 : x26 = 0 := by linear_combination ex26 + h11
          have h43 : x31 = s2 := by linear_combination ex31 - h42
          have h44 : x32 = s2*u0 := by linear_combination ex32 + (u0)*h43
          have h45 : y4 = s2*u0*u1^(2:ℕ) := by linear_combination ey4 + (y3)*h44 + (s2*u0)*ey3
          have h46 : y5 = s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey5 + (y4)*h44 + (s2*u0)*h45
          have h47 : (0:ℝ) < u0 := by linear_combination h6
          have h48 : (0:ℝ) ≤ -s0^(2:ℕ) - s1^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) := by linear_combination (mul_nonneg (pow_pos h12 2).le (sq_nonneg (u1^(1:ℕ)))) + (mul_nonneg h14 h24) + (1*((-1)*(x15^(0:ℕ)*(s0^(2:ℕ) + s1^(2:ℕ))^(0:ℕ))))*h25
          have h49 : (0:ℝ) ≤ -s0^(2:ℕ)*u0^(2:ℕ) - s1^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination (mul_nonneg (pow_pos h47 2).le h48)
          have h50 : y2 ≤ y5 := by linear_combination h49 + h41 - h46
          exact h50
    · have h6 : (0:ℝ) ≤ -4722366482869645/4722366482869645213696 + u0 := by linear_combination g6 - ex45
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
      have h38 : y4 = s2*u0*u1^(2:ℕ) := by linear_combination ey4 + (y3)*h37 + (s2*u0)*ey3
      have h39 : y5 = s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey5 + (y4)*h37 + (s2*u0)*h38
      have h40 : (0:ℝ) < u0 := by linear_combination h6
      have h41 : (0:ℝ) ≤ s2^(2:ℕ)*u0^(2:ℕ)*u1^(2:ℕ) := by linear_combination (mul_nonneg (mul_nonneg (sq_nonneg (s2^(1:ℕ))) (pow_pos h40 2).le) (sq_nonneg (u1^(1:ℕ))))
      have h42 : y2 ≤ y5 := by linear_combination h41 + h34 - h39
      exact h42

/-- friction cone -/
def Fact5 (s u n : Nat → ℝ) : Prop := (((n 3) * (n 3)) + ((n 4) * (n 4))) ≤ ((n 5) * ((n 5) * ((u 1) * (u 1))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 1 8 rfl rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 45) _ _ _ _ _ _ (Graph.row wf s u 0 9 (.una .neg 2) rfl rfl) (Graph.row wf s u 1 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .max 9 10) rfl rfl) (Graph.row wf s u 3 12 (.bin .mul 0 0) rfl rfl) (Graph.row wf s u 4 13 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 5 14 (.bin .add 12 13) rfl rfl) (Graph.row wf s u 6 15 (.una .sqrt 14) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 8 11) rfl rfl) (Graph.row wf s u 8 17 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 9 18 (.ite .gt 15 10 15 17) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 9 18 (.ite .gt 15 10 15 17) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 10 19 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 11 20 (.bin .max 19 10) rfl rfl) (Graph.row wf s u 12 21 (.una .rcp 18) rfl rfl) (Graph.row wf s u 13 22 (.bin .mul 20 21) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 23 (.ite .gt 11 10 22 17) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 24 (.bin .mul 0 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .mul 1 23) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (Graph.row wf s u 18 27 (.bin .sub 0 24) rfl rfl) (Graph.row wf s u 19 28 (.bin .mul 7 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .sub 1 25) rfl rfl) (Graph.row wf s u 21 30 (.bin .mul 7 29) rfl rfl) (Graph.row wf s u 22 31 (.bin .sub 2 26) rfl rfl) (Graph.row wf s u 23 32 (.bin .mul 7 31) rfl rfl) (Graph.row wf s u 36 45 (.lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696) rfl rfl) (h.get 6 ⟨.ge, 7, 45⟩ rfl) (h.get 8 ⟨.ge, 8, 10⟩ rfl) rfl rfl rfl rfl rfl rfl

theorem core6 (s2 x9 x10 x11 x26 y0 : ℝ)
    (ex9 : x9 = (-s2))
    (ex11 : x11 = (max x9 x10))
    (ex26 : x26 = (s2 + x11))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x26 := by
  have h2 : (0:ℝ) ≤ s2 + x11 := by linear_combination ((le_max_left _ _).trans_eq ex11.symm) - ex9
  have h4 : y0 ≤ x26 := by linear_combination h2 + ey0 - ex26
  exact h4

/-- leaves the floor -/
def Fact6 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 2)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 2) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 26) (0:ℝ) (Graph.row wf s u 0 9 (.una .neg 2) rfl rfl) (Graph.row wf s u 2 11 (.bin .max 9 10) rfl rfl) (Graph.row wf s u 17 26 (.bin .add 2 11) rfl rfl) (by norm_num)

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

def gPlan : Near.Plan := (.branch [.fwd 9 39] (18) (.cut [.fwd 18 1, .fwd 22 4, .fwd 27 4, .fwd 33 5, .fwd 40 1, .fwd 42 1] (15) (11629419588729710248789180926208072549658261770997088964503843186890228609814366773219056811420217048972200345700258846936553626057834496) (.cut [.back 15, .back 14, .back 13, .back 12, .fwd 18 3, .fwd 24 2, .fwd 27 4, .fwd 33 5, .fwd 40 1, .fwd 42 1] (2) (0) (.leaf [.fwd 9 1, .fwd 11 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1]) (.cut [.fwd 9 1, .fwd 11 1, .fwd 16 1, .fwd 19 2, .fwd 23 18, .fwd 42 1] (2) (253266331108459042877954581524118722595974501479640924072000569439126758509088631982403994686712878069348015540240526683495797795130113239006767262824338603946605334680267915264) (.leaf [.fwd 9 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1]) (.leaf [.fwd 9 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1]))) (.cut [.fwd 18 1, .fwd 21 5, .fwd 27 4, .fwd 33 5, .fwd 40 1, .fwd 42 1] (2) (0) (.leaf [.fwd 9 1, .fwd 11 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1]) (.cut [.fwd 9 1, .fwd 11 1, .fwd 16 1, .fwd 19 2, .fwd 22 19, .fwd 42 1] (2) (253266331108459042877954581524118722595974501479640924072000569439126758509088631982403994686712878069348015540240526683495797795130113239006767262824338603946605334680267915264) (.leaf [.fwd 9 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1]) (.leaf [.fwd 9 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1])))) (.cut [.back 15, .back 14, .back 13, .back 12, .fwd 18 8, .fwd 27 4, .fwd 33 5, .fwd 40 1, .fwd 42 1] (2) (0) (.leaf [.fwd 9 1, .fwd 11 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1]) (.cut [.fwd 9 1, .fwd 11 1, .fwd 16 1, .fwd 19 2, .fwd 23 4, .fwd 31 2, .fwd 38 3, .fwd 42 1] (2) (253266331108459042877954581524118722595974501479640924072000569439126758509088631982403994686712878069348015540240526683495797795130113239006767262824338603946605334680267915264) (.leaf [.fwd 9 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1]) (.leaf [.fwd 9 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1]))))
def gStep : StepCert := ⟨580, gPlan, [(0, 819201, 63), (1, 819201, 63), (2, 819201, 66), (3, 292969, 41), (4, 292969, 41), (5, 781251, 45), (6, 600815, 33)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0)], [(9, 289631, 63), (14, 0, 0)], false⟩
def gPlan0 : Near.Plan := (.cut [.fwd 9 39] (2) (0) (.branch [.fwd 9 1, .fwd 11 1, .fwd 26 1, .fwd 31 2, .fwd 38 2] (18) (.cut [.fwd 18 1, .fwd 22 4, .fwd 27 4, .fwd 33 5, .fwd 40 1, .fwd 42 1] (15) (11629419588729710248789180926208072549658261770997088964503843186890228609814366773219056811420217048972200345700258846936553626057834496) (.leaf [.back 15, .back 14, .back 13, .back 12, .fwd 18 3, .fwd 24 2, .fwd 27 4, .fwd 33 5, .fwd 40 1, .fwd 42 1]) (.leaf [.fwd 18 1, .fwd 21 5, .fwd 27 4, .fwd 33 5, .fwd 40 1, .fwd 42 1])) (.leaf [.back 15, .back 14, .back 13, .back 12, .fwd 18 8, .fwd 27 4, .fwd 33 5, .fwd 40 1, .fwd 42 1])) (.cut [.fwd 9 1, .fwd 11 1, .fwd 16 1, .fwd 19 2, .fwd 23 18, .fwd 42 1] (2) (253266331108459042877954581524118722595974501479640924072000569439126758509088631982403994686712878069348015540240526683495797795130113239006767262824338603946605334680267915264) (.leaf [.fwd 9 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1]) (.leaf [.fwd 9 1, .fwd 26 1, .fwd 31 2, .fwd 38 3, .fwd 42 1])))
def gPlan1 : Near.Plan := (.leaf [.fwd 9 39])
def gRun : RunCert := ⟨580, 1000, [0, 0, 1, 2, 3, 4, 5], true, [⟨[], [], gPlan0, [0, 0, 0, 0, 0, 0], [(1, [351477640198687293011921023878424118410745651521949004282412917537699744947490912364551030819811895900213715524279232294637975801875844026875298450321004751453438, 43934705024835902175884165114120916590524385920917154620124566138787476373744998733584381700233309151854696392905477491437580723198186520400473781063136365773012, 527216460298030989514635661972210412325200969038215842447748382113047132385276039465615434258087119546366444122277907298807011024544195301606579305754818074494296209071, 527216460298030989514635661972210412325200969038215842447748382113047132385276039465615434258087119546366444122277907298807011024544195301606579305754818074494296209071, 87869410049671809229500440096979694714794443393656661972433730191592375964922746881812105306350399741687678822517159920104741323594221314938409561014218522624420888314, 276788641656466399059942890923852042032660448466949958160499579948111696780146974529526356024167965609528459533477901707442140401174646908357938559444883648789104047185829], [[], [], [], [], [], []])]⟩, ⟨[], [(2, ⟨0, 791457284713934596863018116934675359880750545365711068773773621331580360590034252519965230885975211135475949029869949595317153920736586747057594092699098938282675215056570977181⟩)], gPlan1, [44242247960009753566720201972885219792344607186518186469786854490186388642318744647215348349352887738603055412036851246240781118276864177906948605732394239865661133, 43934705024835902175884165114120916590524385920917154620124566138787476373744998733584381700233309151854696392905477491437580723198186520400473781063136365773017994, 527216460298030989514635661972210412325200969038215842447748382113047132385276039465615434258087119546366444122277907298807011024544195301606579305754818074494296209071, 527216460298030989514635661972210412325200969038215842447748382113047132385276039465615434258087119546366444122277907298807011024544195301606579305754818074494296209071, 44022574434885573994869129773955372549843721340386108248970389405253139423573903263634655327335720203265564824587661561227145816490937785410408005521061598724314417365950, 26633218186059758467184921374339963440592560242827613122933813252090550863110613303456773869262512463365439565941344627879873941510279509292560359816400883840219059932118231], [(1, [43934705024835902175884165114120916590524385920917154620124566138787476373744998733584381700233309151854696392905477491437580723198186520400473781063136365784257, 43934705024835902175884165114120916590524385920917154620124566138787476373744998733584381700233309151854696392905477491437580723198186520400473781063136365773012, 219673525124179530390349265045556570624654248783527445438381562796042902167572275665670114108994760304410806897606707201107415339543672845273107800002587839727587656457, 219673525124179530390349265045556570624654248783527445438381562796042902167572275665670114108994760304410806897606707201107415339543672845273107800002587839727587656457, 131804115074507721160848824948576875909859805389870783465947832604450526202649528783858008802644360562723128075089547281002674015949451530334698238988369317069432896791, 175738820099343677479559409605703056101235978853014246246600142000805357016490362154720769861237044728893594288188485416695318825832038713019457782923544557130304051236896], [[3957286423569672544968040336314355040562101585619389438625008897486355601704509874725062416979888719833562742816258229429621840548908019359480738481630290687678607152927153946], [1, 3957286423569672544968040336314355040562101585619389438625008897486355601704509874725062416979888719833562742816258229429621840548908019359480738481630290686665708354379186177, 1, 1, 1, 1], [1012898798547967769000002, 1, 1, 1, 1, 1], [1012898798547967769000002, 1, 1, 1, 1, 1], [1, 3957286423569672544968040336314355040562101585619389438625008897486355601704509874725062416979888719833562742816258229429621840548908019359480738481630290686665709117976313222787234, 1, 1, 1, 1], [1582914569428045986979056173540008897032732175126925153878749631740421388099764695444594241770544349326822508677457703993496883624548170868265402849363744070567223460356863648136315051, 791457284714132215166219828822662486855433861248535247461645906693061680888526518588694335890278873684363598454434992019692442758493072985150539535667860269783061415780314556587645284, 1, 1, 1, 1]])]⟩], [(0, 805601, 56), (1, 805601, 56), (2, 800001, 56), (3, 292969, 41), (4, 292969, 41), (5, 382233, 35), (6, 903309, 27)], [(0, 805601, 56), (1, 805601, 56), (2, 805601, 56), (3, 805601, 56), (4, 800001, 56), (5, 800001, 56), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0)], [(9, 201683, 53), (14, 800001, 56)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(819201, 63), (819201, 63), (819201, 66), (292969, 41), (292969, 41), (781251, 45), (600815, 33)], [(9, 289631, 63), (14, 0, 0)], 1000, [(805601, 56), (805601, 56), (800001, 56), (292969, 41), (292969, 41), (382233, 35), (903309, 27)], [(9, 201683, 53), (14, 800001, 56)]⟩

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
    .lit 0xc059000000000000 (-100) 1,
    .lit 0x4059000000000000 (100) 1,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x412e848000000000 (1000000) 1,
    .lit 0x4024000000000000 (10) 1],
  [20, 21, 22, 24, 26, 28, 38], [⟨.ge, 0, 39⟩, ⟨.le, 0, 40⟩, ⟨.ge, 1, 39⟩, ⟨.le, 1, 40⟩, ⟨.ge, 2, 39⟩, ⟨.le, 2, 40⟩, ⟨.ge, 3, 41⟩, ⟨.le, 3, 42⟩, ⟨.ge, 4, 6⟩, ⟨.le, 4, 43⟩]⟩
def stepIds : List Nat := [0, 1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
