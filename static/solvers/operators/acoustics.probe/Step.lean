import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 4, [
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 5 3,
    .bin .sub 1 4,
    .bin .sub 2 4,
    .bin .mul 6 7,
    .bin .mul 3 8,
    .bin .add 9 10,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [11], [⟨.ge, 1, 12⟩, ⟨.le, 1, 13⟩, ⟨.ge, 2, 12⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 12⟩, ⟨.le, 3, 5⟩, ⟨.ge, 4, 12⟩, ⟨.le, 4, 13⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 45, 28, [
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
    .ldF 44 7 0,
    .cvta 10 2,
    .madw 12 1 32 10,
    .ldF 5 12 0,
    .ldF 6 12 8,
    .ldF 7 12 16,
    .ldF 8 12 24,
    .immF 38 4607182418800017408,
    .bin .sub 9 38 7,
    .bin .sub 12 5 8,
    .bin .sub 15 6 8,
    .bin .mul 18 9 12,
    .bin .mul 21 7 15,
    .bin .add 24 18 21,
    .immF 40 0,
    .bit .ge 15 5 40,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 42 4697254411347427328,
    .bit .le 19 5 42,
    .and32 20 16 19,
    .bit .ge 23 6 40,
    .and32 24 20 23,
    .bit .le 27 6 42,
    .and32 28 24 27,
    .bit .ge 31 7 40,
    .and32 32 28 31,
    .bit .le 35 7 38,
    .and32 36 32 35,
    .bit .ge 39 8 40,
    .and32 40 36 39,
    .bit .le 43 8 42,
    .and32 44 40 43,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0], .next⟩,
  ⟨some 3, true, [
    .and32 58 58 44,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 44 24], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 18 3,
    .madw 20 1 8 18,
    .cvta 22 4,
    .madw 24 1 4 22,
    .stF 20 0 44,
    .st32 24 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0],
  [0, 0],
  [0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(24, (.val 11))], [(58, (.flg true 0)), (44, (.flg false 255)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(44, (.val 0))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (x5 - u2))
    (ex7 : x7 = (u0 - u3))
    (ex8 : x8 = (u1 - u3))
    (ex9 : x9 = (x6 * x7))
    (ex10 : x10 = (u2 * x8))
    (ex11 : x11 = (x9 + x10))
    (ey0 : y0 = (x11 + u3))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y1 - u2))
    (ey3 : y3 = (u0 * y2))
    (ey4 : y4 = (u1 * u2))
    (ey5 : y5 = (y3 + y4))
    : y0 = y5 := by
  have h8 : x6 = 1 - u2 := by linear_combination ex6 + ex5
  have h9 : x9 = u0 - u0*u2 + u2*u3 - u3 := by linear_combination ex9 + (x7)*h8 + (1 - u2)*ex7
  have h10 : x10 = u1*u2 - u2*u3 := by linear_combination ex10 + (u2)*ex8
  have h11 : x11 = u0 - u0*u2 + u1*u2 - u3 := by linear_combination ex11 + h9 + h10
  have h12 : y2 = 1 - u2 := by linear_combination ey2 + ey1
  have h13 : y3 = u0 - u0*u2 := by linear_combination ey3 + (u0)*h12
  have h14 : y0 = u0 - u0*u2 + u1*u2 := by linear_combination ey0 + h11
  have h15 : y5 = u0 - u0*u2 + u1*u2 := by linear_combination ey5 + h13 + ey4
  have h16 : y0 = y5 := by linear_combination h14 - h15
  exact h16

/-- ambient reconstruction -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) + (u 3)) = (((u 0) * ((1:ℝ) - (u 2))) + ((u 1) * (u 2)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core0 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) _ (1:ℝ) _ _ _ _ (Graph.row wf s u 0 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 6 (.bin .sub 5 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 3 8 (.bin .sub 2 4) rfl rfl) (Graph.row wf s u 4 9 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 5 10 (.bin .mul 3 8) rfl rfl) (Graph.row wf s u 6 11 (.bin .add 9 10) rfl rfl) rfl (by norm_num) rfl rfl rfl rfl

theorem core1 (u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (x5 - u2))
    (ex7 : x7 = (u0 - u3))
    (ex8 : x8 = (u1 - u3))
    (ex9 : x9 = (x6 * x7))
    (ex10 : x10 = (u2 * x8))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x12 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u3))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (max y2 y3))
    (ey5 : y5 = (y0 - y4))
    : y5 ≤ x11 := by
  have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex12
  have h5 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex5
  have h8 : y2 = u0 - u1 := by linear_combination ey2 + ey0 - ey1
  have h9 : (0:ℝ) ≤ -u0 + u1 + y4 := by linear_combination ((le_max_left _ _).trans_eq ey4.symm) - h8
  have h10 : (0:ℝ) ≤ y4 := by linear_combination ((le_max_right _ _).trans_eq ey4.symm) - ey3
  have h11 : y5 = u0 - u3 - y4 := by linear_combination ey5 + ey0
  have h12 : x6 = 1 - u2 := by linear_combination ex6 + ex5
  have h13 : x9 = u0 - u0*u2 + u2*u3 - u3 := by linear_combination ex9 + (x7)*h12 + (1 - u2)*ex7
  have h14 : x10 = u1*u2 - u2*u3 := by linear_combination ex10 + (u2)*ex8
  have h15 : x11 = u0 - u0*u2 + u1*u2 - u3 := by linear_combination ex11 + h13 + h14
  have h18 : (0:ℝ) ≤ -u0*u2 + u1*u2 + y4 := by linear_combination (mul_nonneg h4 h9) + (mul_nonneg h10 h5)
  have h19 : y5 ≤ x11 := by linear_combination h18 + h11 - h15
  exact h19

/-- probe above lower endpoint -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((u 0) - (u 3)) - (max (((u 0) - (u 3)) - ((u 1) - (u 3))) (0:ℝ))) ≤ (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) _ _ _ (0:ℝ) _ _ (Graph.row wf s u 0 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 6 (.bin .sub 5 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 3 8 (.bin .sub 2 4) rfl rfl) (Graph.row wf s u 4 9 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 5 10 (.bin .mul 3 8) rfl rfl) (Graph.row wf s u 6 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 7 12 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 4 ⟨.ge, 3, 12⟩ rfl) (h.get 5 ⟨.le, 3, 5⟩ rfl) rfl rfl rfl (by norm_num) rfl rfl

theorem core2 (u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (x5 - u2))
    (ex7 : x7 = (u0 - u3))
    (ex8 : x8 = (u1 - u3))
    (ex9 : x9 = (x6 * x7))
    (ex10 : x10 = (u2 * x8))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x12 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 - u3))
    (ey1 : y1 = (u1 - u3))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (max y2 y3))
    (ey5 : y5 = (y1 + y4))
    : x11 ≤ y5 := by
  rcases lt_or_ge y2 y3 with c0 | c0
  · have h5 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex5
    have h8 : y2 = u0 - u1 := by linear_combination ey2 + ey0 - ey1
    have h9 : (0:ℝ) < -u0 + u1 := by linear_combination c0 - h8 + ey3
    have h10 : x6 = 1 - u2 := by linear_combination ex6 + ex5
    have h11 : x9 = u0 - u0*u2 + u2*u3 - u3 := by linear_combination ex9 + (x7)*h10 + (1 - u2)*ex7
    have h12 : x10 = u1*u2 - u2*u3 := by linear_combination ex10 + (u2)*ex8
    have h13 : x11 = u0 - u0*u2 + u1*u2 - u3 := by linear_combination ex11 + h11 + h12
    have h14 : y4 = 0 := by linear_combination (max_no ey4 c0.le) + ey3
    have h15 : y5 = u1 - u3 := by linear_combination ey5 + ey1 + h14
    have h16 : (0:ℝ) ≤ -u0 + u0*u2 + u1 - u1*u2 := by linear_combination (mul_nonneg h5 h9.le)
    have h17 : x11 ≤ y5 := by linear_combination h16 + h13 - h15
    exact h17
  · have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex12
    have h8 : y2 = u0 - u1 := by linear_combination ey2 + ey0 - ey1
    have h9 : (0:ℝ) ≤ u0 - u1 := by linear_combination c0 - ey3 + h8
    have h10 : x6 = 1 - u2 := by linear_combination ex6 + ex5
    have h11 : x9 = u0 - u0*u2 + u2*u3 - u3 := by linear_combination ex9 + (x7)*h10 + (1 - u2)*ex7
    have h12 : x10 = u1*u2 - u2*u3 := by linear_combination ex10 + (u2)*ex8
    have h13 : x11 = u0 - u0*u2 + u1*u2 - u3 := by linear_combination ex11 + h11 + h12
    have h14 : y4 = u0 - u1 := by linear_combination (max_yes ey4 c0) + h8
    have h15 : y5 = u0 - u3 := by linear_combination ey5 + ey1 + h14
    have h16 : (0:ℝ) ≤ u0*u2 - u1*u2 := by linear_combination (mul_nonneg h4 h9)
    have h17 : x11 ≤ y5 := by linear_combination h16 + h13 - h15
    exact h17

/-- probe below upper endpoint -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (((u 1) - (u 3)) + (max (((u 0) - (u 3)) - ((u 1) - (u 3))) (0:ℝ)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) _ _ _ (0:ℝ) _ _ (Graph.row wf s u 0 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 6 (.bin .sub 5 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 3 8 (.bin .sub 2 4) rfl rfl) (Graph.row wf s u 4 9 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 5 10 (.bin .mul 3 8) rfl rfl) (Graph.row wf s u 6 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 7 12 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 4 ⟨.ge, 3, 12⟩ rfl) (h.get 5 ⟨.le, 3, 5⟩ rfl) rfl rfl rfl (by norm_num) rfl rfl

theorem core3 (u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 U0 U1 U2 U3 X5 X6 X7 X8 X9 X10 X11 : ℝ)
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (x5 - u2))
    (ex7 : x7 = (u0 - u3))
    (ex8 : x8 = (u1 - u3))
    (ex9 : x9 = (x6 * x7))
    (ex10 : x10 = (u2 * x8))
    (ex11 : x11 = (x9 + x10))
    (g5 : u2 ≤ x5 + ((0:ℕ):ℝ)/2^0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU3 : U3 = u3)
    (eX5 : X5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX6 : X6 = (X5 - U2))
    (eX7 : X7 = (U0 - U3))
    (eX8 : X8 = (U1 - U3))
    (eX9 : X9 = (X6 * X7))
    (eX10 : X10 = (U2 * X8))
    (eX11 : X11 = (X9 + X10))
    (hl : u0 ≤ U0)
    : x11 ≤ X11 := by
  have h5 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex5
  have h10 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
  have h11 : x6 = 1 - u2 := by linear_combination ex6 + ex5
  have h12 : x9 = u0 - u0*u2 + u2*u3 - u3 := by linear_combination ex9 + (x7)*h11 + (1 - u2)*ex7
  have h13 : x10 = u1*u2 - u2*u3 := by linear_combination ex10 + (u2)*ex8
  have h14 : x11 = u0 - u0*u2 + u1*u2 - u3 := by linear_combination ex11 + h12 + h13
  have h15 : X6 = 1 - u2 := by linear_combination eX6 + eX5 - eU2
  have h16 : X7 = U0 - u3 := by linear_combination eX7 - eU3
  have h17 : X9 = U0 - U0*u2 + u2*u3 - u3 := by linear_combination eX9 + (X7)*h15 + (1 - u2)*h16
  have h18 : X8 = u1 - u3 := by linear_combination eX8 + eU1 - eU3
  have h19 : X10 = u1*u2 - u2*u3 := by linear_combination eX10 + (X8)*eU2 + (u2)*h18
  have h20 : X11 = U0 - U0*u2 + u1*u2 - u3 := by linear_combination eX11 + h17 + h19
  have h21 : (0:ℝ) ≤ U0 - U0*u2 - u0 + u0*u2 := by linear_combination (mul_nonneg h5 h10)
  have h22 : x11 ≤ X11 := by linear_combination h21 + h14 - h20
  exact h22

/-- probe with left sample -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n 0) ≤ (n' 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (Graph.row wf s u 0 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 6 (.bin .sub 5 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 3 8 (.bin .sub 2 4) rfl rfl) (Graph.row wf s u 4 9 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 5 10 (.bin .mul 3 8) rfl rfl) (Graph.row wf s u 6 11 (.bin .add 9 10) rfl rfl) (h.get 5 ⟨.le, 3, 5⟩ rfl) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) ((Graph.input wf s' u' 3 4 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 4 rfl rfl).symm)) (Graph.row wf s' u' 0 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s' u' 1 6 (.bin .sub 5 3) rfl rfl) (Graph.row wf s' u' 2 7 (.bin .sub 1 4) rfl rfl) (Graph.row wf s' u' 3 8 (.bin .sub 2 4) rfl rfl) (Graph.row wf s' u' 4 9 (.bin .mul 6 7) rfl rfl) (Graph.row wf s' u' 5 10 (.bin .mul 3 8) rfl rfl) (Graph.row wf s' u' 6 11 (.bin .add 9 10) rfl rfl) ((Graph.input wf s u 0 1 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 1 rfl rfl).symm))

theorem core4 (u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 x12 U0 U1 U2 U3 X5 X6 X7 X8 X9 X10 X11 : ℝ)
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (x5 - u2))
    (ex7 : x7 = (u0 - u3))
    (ex8 : x8 = (u1 - u3))
    (ex9 : x9 = (x6 * x7))
    (ex10 : x10 = (u2 * x8))
    (ex11 : x11 = (x9 + x10))
    (ex12 : x12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x12 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU2 : U2 = u2)
    (eU3 : U3 = u3)
    (eX5 : X5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX6 : X6 = (X5 - U2))
    (eX7 : X7 = (U0 - U3))
    (eX8 : X8 = (U1 - U3))
    (eX9 : X9 = (X6 * X7))
    (eX10 : X10 = (U2 * X8))
    (eX11 : X11 = (X9 + X10))
    (hl : u1 ≤ U1)
    : x11 ≤ X11 := by
  have h4 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex12
  have h10 : (0:ℝ) ≤ U1 - u1 := by linear_combination hl
  have h11 : x6 = 1 - u2 := by linear_combination ex6 + ex5
  have h12 : x9 = u0 - u0*u2 + u2*u3 - u3 := by linear_combination ex9 + (x7)*h11 + (1 - u2)*ex7
  have h13 : x10 = u1*u2 - u2*u3 := by linear_combination ex10 + (u2)*ex8
  have h14 : x11 = u0 - u0*u2 + u1*u2 - u3 := by linear_combination ex11 + h12 + h13
  have h15 : X6 = 1 - u2 := by linear_combination eX6 + eX5 - eU2
  have h16 : X7 = u0 - u3 := by linear_combination eX7 + eU0 - eU3
  have h17 : X9 = u0 - u0*u2 + u2*u3 - u3 := by linear_combination eX9 + (X7)*h15 + (1 - u2)*h16
  have h18 : X8 = U1 - u3 := by linear_combination eX8 - eU3
  have h19 : X10 = U1*u2 - u2*u3 := by linear_combination eX10 + (X8)*eU2 + (u2)*h18
  have h20 : X11 = U1*u2 + u0 - u0*u2 - u3 := by linear_combination eX11 + h17 + h19
  have h21 : (0:ℝ) ≤ U1*u2 - u1*u2 := by linear_combination (mul_nonneg h4 h10)
  have h22 : x11 ≤ X11 := by linear_combination h21 + h14 - h20
  exact h22

/-- probe with right sample -/
def Fact4 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 1 → u' i = u i) → u 1 ≤ u' 1 → (n 0) ≤ (n' 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact4 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact4
  intro hs hu le
  exact core4 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (Graph.row wf s u 0 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 6 (.bin .sub 5 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 3 8 (.bin .sub 2 4) rfl rfl) (Graph.row wf s u 4 9 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 5 10 (.bin .mul 3 8) rfl rfl) (Graph.row wf s u 6 11 (.bin .add 9 10) rfl rfl) (Graph.row wf s u 7 12 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 4 ⟨.ge, 3, 12⟩ rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) ((Graph.input wf s' u' 3 4 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 4 rfl rfl).symm)) (Graph.row wf s' u' 0 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s' u' 1 6 (.bin .sub 5 3) rfl rfl) (Graph.row wf s' u' 2 7 (.bin .sub 1 4) rfl rfl) (Graph.row wf s' u' 3 8 (.bin .sub 2 4) rfl rfl) (Graph.row wf s' u' 4 9 (.bin .mul 6 7) rfl rfl) (Graph.row wf s' u' 5 10 (.bin .mul 3 8) rfl rfl) (Graph.row wf s' u' 6 11 (.bin .add 9 10) rfl rfl) ((Graph.input wf s u 1 2 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 1 2 rfl rfl).symm))

theorem core5 (u0 u1 u2 u3 x5 x6 x7 x8 x9 x10 x11 U0 U1 U2 U3 X5 X6 X7 X8 X9 X10 X11 : ℝ)
    (ex5 : x5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex6 : x6 = (x5 - u2))
    (ex7 : x7 = (u0 - u3))
    (ex8 : x8 = (u1 - u3))
    (ex9 : x9 = (x6 * x7))
    (ex10 : x10 = (u2 * x8))
    (ex11 : x11 = (x9 + x10))
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eX5 : X5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX6 : X6 = (X5 - U2))
    (eX7 : X7 = (U0 - U3))
    (eX8 : X8 = (U1 - U3))
    (eX9 : X9 = (X6 * X7))
    (eX10 : X10 = (U2 * X8))
    (eX11 : X11 = (X9 + X10))
    (hl : u3 ≤ U3)
    : X11 ≤ x11 := by
  have h10 : (0:ℝ) ≤ U3 - u3 := by linear_combination hl
  have h11 : X6 = 1 - u2 := by linear_combination eX6 + eX5 - eU2
  have h12 : X7 = -U3 + u0 := by linear_combination eX7 + eU0
  have h13 : X9 = -U3 + U3*u2 + u0 - u0*u2 := by linear_combination eX9 + (X7)*h11 + (1 - u2)*h12
  have h14 : X8 = -U3 + u1 := by linear_combination eX8 + eU1
  have h15 : X10 = -U3*u2 + u1*u2 := by linear_combination eX10 + (X8)*eU2 + (u2)*h14
  have h16 : X11 = -U3 + u0 - u0*u2 + u1*u2 := by linear_combination eX11 + h13 + h15
  have h17 : x6 = 1 - u2 := by linear_combination ex6 + ex5
  have h18 : x9 = u0 - u0*u2 + u2*u3 - u3 := by linear_combination ex9 + (x7)*h17 + (1 - u2)*ex7
  have h19 : x10 = u1*u2 - u2*u3 := by linear_combination ex10 + (u2)*ex8
  have h20 : x11 = u0 - u0*u2 + u1*u2 - u3 := by linear_combination ex11 + h18 + h19
  have h21 : X11 ≤ x11 := by linear_combination h10 + h16 - h20
  exact h21

/-- probe with ambient pressure -/
def Fact5 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 3 → u' i = u i) → u 3 ≤ u' 3 → (n' 0) ≤ (n 0)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact5 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact5
  intro hs hu le
  exact core5 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (Graph.row wf s u 0 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 6 (.bin .sub 5 3) rfl rfl) (Graph.row wf s u 2 7 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 3 8 (.bin .sub 2 4) rfl rfl) (Graph.row wf s u 4 9 (.bin .mul 6 7) rfl rfl) (Graph.row wf s u 5 10 (.bin .mul 3 8) rfl rfl) (Graph.row wf s u 6 11 (.bin .add 9 10) rfl rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) (Graph.row wf s' u' 0 5 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s' u' 1 6 (.bin .sub 5 3) rfl rfl) (Graph.row wf s' u' 2 7 (.bin .sub 1 4) rfl rfl) (Graph.row wf s' u' 3 8 (.bin .sub 2 4) rfl rfl) (Graph.row wf s' u' 4 9 (.bin .mul 6 7) rfl rfl) (Graph.row wf s' u' 5 10 (.bin .mul 3 8) rfl rfl) (Graph.row wf s' u' 6 11 (.bin .add 9 10) rfl rfl) ((Graph.input wf s u 3 4 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 3 4 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact4 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact5 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fun _ _ h' => fact3 h h', fun _ _ h' => fact4 h h', fun _ _ h' => fact5 h h'⟩

def gPlan : Near.Plan := (.cut [.fwd 5 9] (3) (633825300114114700748351602688) (.leaf [.fwd 6 1, .fwd 10 2]) (.leaf [.fwd 6 1, .fwd 9 1, .fwd 11 1]))
def gStep : StepCert := ⟨100, gPlan, [(0, 720897, 50)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(720897, 50)], [], 1, [(720897, 50)], []⟩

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
def stepSource : Source := ⟨1, 4, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 4 2,
    .bin .sub 0 3,
    .bin .sub 1 3,
    .bin .mul 5 6,
    .bin .mul 2 7,
    .bin .add 8 9,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [10], [⟨.ge, 0, 11⟩, ⟨.le, 0, 12⟩, ⟨.ge, 1, 11⟩, ⟨.le, 1, 12⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 4⟩, ⟨.ge, 3, 11⟩, ⟨.le, 3, 12⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
