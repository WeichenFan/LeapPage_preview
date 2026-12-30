import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 2, [
    .bin .sub 0 2,
    .una .rcp 3,
    .bin .mul 1 4,
    .bin .add 0 5,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [6], [⟨.ge, 0, 7⟩, ⟨.le, 0, 8⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 51, 36, 26, [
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
    .ldF 35 7 0,
    .cvta 10 2,
    .madw 12 1 16 10,
    .ldF 8 12 0,
    .ldF 9 12 8,
    .immF 11 4589168020290535424,
    .bit .ge 15 8 11,
    .imm32 50 1,
    .and32 16 50 15,
    .immF 13 4593671619917905920,
    .bit .le 19 8 13,
    .and32 20 16 19,
    .immF 15 0,
    .bit .ge 23 9 15,
    .and32 24 20 23,
    .immF 17 4607182418800017408,
    .bit .le 27 9 17,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 50 1,
    .imm32 48 0,
    .movF 34 35], .next⟩,
  ⟨some 3, true, [
    .and32 34 50 28,
    .bin .sub 18 34 9,
    .una .rcp 21 18,
    .bin .mul 23 8 21,
    .bin .add 35 34 23,
    .immF 30 4611686018427387904,
    .bit .ge 37 34 30,
    .and32 38 34 37,
    .immF 32 4616189618054758400,
    .bit .le 41 34 32,
    .and32 50 38 41,
    .add32 48 48 1,
    .setpR .lt 3 48 8,
    .movF 34 35], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 16 3,
    .madw 18 1 8 16,
    .cvta 20 4,
    .madw 22 1 4 20,
    .stF 18 0 35,
    .st32 22 0 50], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 7, 8, 9, 10, 11, 12],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0],
  [0, 0, 0],
  [0, 3, 4, 5, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(34, (.val 0)), (9, (.val 2)), (8, (.val 1))], [(50, (.flg true 0)), (28, (.flg false 60)), (48, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(35, (.val 0))], [(1, .env), (50, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u1 x3 x4 x5 x6 x7 x11 x12 y0 y1 y2 : ℝ)
    (ex3 : x3 = (s0 - u1))
    (ex4 : x4 = x3⁻¹)
    (ex5 : x5 = (u0 * x4))
    (ex6 : x6 = (s0 + x5))
    (ex7 : x7 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x7 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x11 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - u1))
    (ey1 : y1 = (x6 - s0))
    (ey2 : y2 = (y0 * y1))
    : y2 = u0 := by
  have h0 : (0:ℝ) ≤ -2 + s0 := by linear_combination g0 - ex7
  have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex11
  have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex12
  have h6 : x6 = s0 + u0*x4 := by linear_combination ex6 + ex5
  have h7 : y1 = u0*x4 := by linear_combination ey1 + h6
  have h8 : y2 = s0*u0*x4 - u0*u1*x4 := by linear_combination ey2 + (y1)*ey0 + (s0 - u1)*h7
  have h9 : (0:ℝ) < s0 := by linear_combination h0
  have h10 : (0:ℝ) < s0 - u1 := by linear_combination 1/2*h9 + 1/2*(mul_nonneg h9.le h5) + 1/2*(mul_nonneg h4 h0)
  have h11 : (0:ℝ) < x3 := by linear_combination h10 - ex3
  have h12 : (s0 - u1)*x4 = 1 := by linear_combination (rcp_rel ex4 h11.ne') + (-x4)*ex3
  have h13 : 1 - s0*x4 + u1*x4 = 0 := zero_of_mul (pow_pos h10 1).ne' (by linear_combination ((-s0 + u1)*(s0 - u1)^(0:ℕ)*(((s0 - u1)*x4)^(0:ℕ)))*h12)
  have h14 : s0*u0*x4 - u0 - u0*u1*x4 = 0 := by linear_combination (-u0)*h13
  have h15 : y2 = u0 := by linear_combination h8 + h14
  exact h15

/-- Temple residual identity -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((s 0) - (u 1)) * ((n 0) - (s 0))) = (u 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 11) (g.valR s u 12) _ _ _ (Graph.row wf s u 0 3 (.bin .sub 0 2) rfl rfl) (Graph.row wf s u 1 4 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 3 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s u 4 7 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 8 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 7⟩ rfl) (h.get 4 ⟨.ge, 2, 11⟩ rfl) (h.get 5 ⟨.le, 2, 12⟩ rfl) rfl rfl rfl

theorem core1 (s0 u0 u1 x3 x4 x5 x6 x7 x9 x11 x12 : ℝ)
    (ex3 : x3 = (s0 - u1))
    (ex4 : x4 = x3⁻¹)
    (ex5 : x5 = (u0 * x4))
    (ex6 : x6 = (s0 + x5))
    (ex7 : x7 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x7 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x9 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x11 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    : s0 < x6 := by
  have h0 : (0:ℝ) ≤ -2 + s0 := by linear_combination g0 - ex7
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex9
  have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex11
  have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex12
  have h6 : x6 = s0 + u0*x4 := by linear_combination ex6 + ex5
  have h7 : (0:ℝ) < u0 := by linear_combination h2
  have h8 : (0:ℝ) < s0 := by linear_combination h0
  have h9 : (0:ℝ) < s0 - u1 := by linear_combination 1/2*h8 + 1/2*(mul_nonneg h8.le h5) + 1/2*(mul_nonneg h4 h0)
  have h10 : (0:ℝ) < x3 := by linear_combination h9 - ex3
  have h11 : (0:ℝ) < x4 := rcp_pos ex4 h10
  have h12 : (0:ℝ) < u0*x4 := by linear_combination (mul_pos h7 h11)
  have h13 : s0 < x6 := by linear_combination h12 - h6
  exact h13

/-- Temple bound is strictly above the Ritz quotient -/
def Fact1 (s u n : Nat → ℝ) : Prop := (s 0) < (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 11) (g.valR s u 12) (Graph.row wf s u 0 3 (.bin .sub 0 2) rfl rfl) (Graph.row wf s u 1 4 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 3 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s u 4 7 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 6 9 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 8 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 7⟩ rfl) (h.get 2 ⟨.ge, 1, 9⟩ rfl) (h.get 4 ⟨.ge, 2, 11⟩ rfl) (h.get 5 ⟨.le, 2, 12⟩ rfl)

theorem core2 (s0 u0 u1 x3 x4 x5 x6 x7 x11 x12 S0 U0 U1 X3 X4 X5 X6 : ℝ)
    (ex3 : x3 = (s0 - u1))
    (ex4 : x4 = x3⁻¹)
    (ex5 : x5 = (u0 * x4))
    (ex6 : x6 = (s0 + x5))
    (ex7 : x7 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x7 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x11 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU1 : U1 = u1)
    (eX3 : X3 = (S0 - U1))
    (eX4 : X4 = X3⁻¹)
    (eX5 : X5 = (U0 * X4))
    (eX6 : X6 = (S0 + X5))
    (hl : u0 ≤ U0)
    : x6 ≤ X6 := by
  have h0 : (0:ℝ) ≤ -2 + s0 := by linear_combination g0 - ex7
  have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex11
  have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex12
  have h8 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
  have h9 : x6 = s0 + u0*x4 := by linear_combination ex6 + ex5
  have h10 : X3 = s0 - u1 := by linear_combination eX3 + eS0 - eU1
  have h11 : X3 = x3 := by linear_combination h10 - ex3
  have h12 : X4 = x4 := eX4.trans ((congrArg Inv.inv h11).trans ex4.symm)
  have h13 : X5 = U0*x4 := by linear_combination eX5 + (U0)*h12
  have h14 : X6 = U0*x4 + s0 := by linear_combination eX6 + eS0 + h13
  have h16 : (0:ℝ) < s0 := by linear_combination h0
  have h17 : (0:ℝ) < s0 - u1 := by linear_combination 1/2*h16 + 1/2*(mul_nonneg h16.le h5) + 1/2*(mul_nonneg h4 h0)
  have h18 : (0:ℝ) < x3 := by linear_combination h17 - ex3
  have h21 : (s0 - u1)*x4 = 1 := by linear_combination (rcp_rel ex4 h18.ne') + (-x4)*ex3
  have h22 : (0:ℝ) ≤ U0*x4 - u0*x4 := nonneg_of_mul (pow_pos h17 1) (by linear_combination h8 + (-((U0 - u0)*(s0 - u1)^(0:ℕ)*(((s0 - u1)*x4)^(0:ℕ))))*h21)
  have h23 : x6 ≤ X6 := by linear_combination h22 + h9 - h14
  exact h23

/-- Temple bound grows with residual variance -/
def Fact2 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n 0) ≤ (n' 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact2 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact2
  intro hs hu le
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 11) (g.valR s u 12) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (Graph.row wf s u 0 3 (.bin .sub 0 2) rfl rfl) (Graph.row wf s u 1 4 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 3 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s u 4 7 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 8 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 7⟩ rfl) (h.get 4 ⟨.ge, 2, 11⟩ rfl) (h.get 5 ⟨.le, 2, 12⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) (Graph.row wf s' u' 0 3 (.bin .sub 0 2) rfl rfl) (Graph.row wf s' u' 1 4 (.una .rcp 3) rfl rfl) (Graph.row wf s' u' 2 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s' u' 3 6 (.bin .add 0 5) rfl rfl) ((Graph.input wf s u 0 1 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 1 rfl rfl).symm))

theorem core3 (s0 u0 u1 x3 x4 x5 x6 x7 x9 x11 x12 S0 U0 U1 X3 X4 X5 X6 X11 X12 : ℝ)
    (ex3 : x3 = (s0 - u1))
    (ex4 : x4 = x3⁻¹)
    (ex5 : x5 = (u0 * x4))
    (ex6 : x6 = (s0 + x5))
    (ex7 : x7 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x7 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x9 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x11 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g5 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eX3 : X3 = (S0 - U1))
    (eX4 : X4 = X3⁻¹)
    (eX5 : X5 = (U0 * X4))
    (eX6 : X6 = (S0 + X5))
    (eX11 : X11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX12 : X12 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (G4 : X11 ≤ U1 + ((0:ℕ):ℝ)/2^0)
    (G5 : U1 ≤ X12 + ((0:ℕ):ℝ)/2^0)
    (hl : u1 ≤ U1)
    : x6 ≤ X6 := by
  have h0 : (0:ℝ) ≤ -2 + s0 := by linear_combination g0 - ex7
  have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g2 - ex9
  have h4 : (0:ℝ) ≤ u1 := by linear_combination g4 - ex11
  have h5 : (0:ℝ) ≤ 1 - u1 := by linear_combination g5 + ex12
  have h6 : (0:ℝ) ≤ U1 := by linear_combination G4 - eX11
  have h7 : (0:ℝ) ≤ 1 - U1 := by linear_combination G5 + eX12
  have h8 : (0:ℝ) ≤ U1 - u1 := by linear_combination hl
  have h9 : x6 = s0 + u0*x4 := by linear_combination ex6 + ex5
  have h10 : X3 = -U1 + s0 := by linear_combination eX3 + eS0
  have h11 : X5 = X4*u0 := by linear_combination eX5 + (X4)*eU0
  have h12 : X6 = X4*u0 + s0 := by linear_combination eX6 + eS0 + h11
  have h13 : (0:ℝ) < s0 := by linear_combination h0
  have h15 : (0:ℝ) < -U1 + s0 := by linear_combination 1/2*h13 + 1/2*(mul_nonneg h13.le h7) + 1/2*(mul_nonneg h6 h0)
  have h16 : (0:ℝ) < X3 := by linear_combination h15 - h10
  have h18 : (0:ℝ) < u0 := by linear_combination h2
  have h19 : (0:ℝ) < s0 - u1 := by linear_combination 1/2*h13 + 1/2*(mul_nonneg h13.le h5) + 1/2*(mul_nonneg h4 h0)
  have h20 : (0:ℝ) < x3 := by linear_combination h19 - ex3
  have h22 : (-U1 + s0)*X4 = 1 := by linear_combination (rcp_rel eX4 h16.ne') + (-X4)*h10
  have h23 : (s0 - u1)*x4 = 1 := by linear_combination (rcp_rel ex4 h20.ne') + (-x4)*ex3
  have h24 : (0:ℝ) ≤ U1*u0 - u0*u1 := by linear_combination (mul_nonneg h18.le h8)
  have h25 : (0:ℝ) ≤ U1*u0*x4 - s0*u0*x4 + u0 := nonneg_of_mul (pow_pos h19 1) (by linear_combination h24 + (-((U1*u0 - s0*u0)*(s0 - u1)^(0:ℕ)*(((s0 - u1)*x4)^(0:ℕ))))*h23)
  have h26 : (0:ℝ) ≤ X4*u0 - u0*x4 := nonneg_of_mul (pow_pos h15 1) (by linear_combination h25 + (-((u0)*(-U1 + s0)^(0:ℕ)*(((-U1 + s0)*X4)^(0:ℕ))))*h22)
  have h27 : x6 ≤ X6 := by linear_combination h26 + h9 - h12
  exact h27

/-- Temple bound grows with the separator -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 1 → u' i = u i) → u 1 ≤ u' 1 → (n 0) ≤ (n' 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 11) (g.valR s u 12) (g.valR s' u' 0) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 11) (g.valR s' u' 12) (Graph.row wf s u 0 3 (.bin .sub 0 2) rfl rfl) (Graph.row wf s u 1 4 (.una .rcp 3) rfl rfl) (Graph.row wf s u 2 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 3 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s u 4 7 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 6 9 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 8 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 0 ⟨.ge, 0, 7⟩ rfl) (h.get 2 ⟨.ge, 1, 9⟩ rfl) (h.get 4 ⟨.ge, 2, 11⟩ rfl) (h.get 5 ⟨.le, 2, 12⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) (Graph.row wf s' u' 0 3 (.bin .sub 0 2) rfl rfl) (Graph.row wf s' u' 1 4 (.una .rcp 3) rfl rfl) (Graph.row wf s' u' 2 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s' u' 3 6 (.bin .add 0 5) rfl rfl) (Graph.row wf s' u' 8 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s' u' 9 12 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h'.get 4 ⟨.ge, 2, 11⟩ rfl) (h'.get 5 ⟨.le, 2, 12⟩ rfl) ((Graph.input wf s u 1 2 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 1 2 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact2 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fun _ _ h' => fact2 h h', fun _ _ h' => fact3 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 3 10])
def gStep : StepCert := ⟨100, gPlan, [(0, 540673, 68)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(540673, 68)], [], 1, [(540673, 68)], []⟩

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
def stepSource : Source := ⟨1, 2, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .bin .sub 0 2,
    .una .rcp 3,
    .bin .mul 1 4,
    .bin .add 0 5,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [6], [⟨.ge, 0, 7⟩, ⟨.le, 0, 8⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 10⟩, ⟨.ge, 2, 11⟩, ⟨.le, 2, 12⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
