import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 2, [
    .bin .mul 2 3,
    .bin .add 0 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 1 6,
    .lit 0xc270000000000000 (-1099511627776) 1,
    .lit 0x4270000000000000 (1099511627776) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x41e0000000000000 (2147483648) 1,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0xc130000000000000 (-1048576) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [5, 7], [⟨.ge, 0, 8⟩, ⟨.le, 0, 9⟩, ⟨.ge, 1, 10⟩, ⟨.le, 1, 11⟩, ⟨.ge, 2, 12⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 15⟩]⟩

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
    .madw 7 1 16 5,
    .ldF 43 7 0,
    .ldF 44 7 8,
    .cvta 11 2,
    .madw 13 1 16 11,
    .ldF 12 13 0,
    .ldF 13 13 8,
    .bin .mul 14 12 13,
    .immF 18 4562146422526312448,
    .bit .ge 15 12 18,
    .imm32 58 1,
    .and32 16 58 15,
    .immF 20 4652218415073722368,
    .bit .le 19 12 20,
    .and32 20 16 19,
    .immF 22 13920626448202203136,
    .bit .ge 23 13 22,
    .and32 24 20 23,
    .immF 24 4697254411347427328,
    .bit .le 27 13 24,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0,
    .movF 41 44,
    .movF 42 43], .next⟩,
  ⟨some 3, true, [
    .and32 34 58 28,
    .bin .add 43 42 14,
    .immF 30 4607182418800017408,
    .bin .add 44 41 30,
    .immF 32 14010698440749613056,
    .bit .ge 37 42 32,
    .and32 38 34 37,
    .immF 34 4787326403894837248,
    .bit .le 41 42 34,
    .and32 42 38 41,
    .immF 36 0,
    .bit .ge 45 41 36,
    .and32 46 42 45,
    .immF 38 4746794007248502784,
    .bit .le 49 41 38,
    .and32 58 46 49,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 41 44,
    .movF 42 43], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 17 3,
    .madw 19 1 16 17,
    .cvta 21 4,
    .madw 23 1 4 21,
    .stF 19 0 43,
    .stF 19 8 44,
    .st32 23 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 4, 0, 4, 0, 0, 0, 5, 0, 0, 6, 0, 0, 7, 0, 0],
  [0, 0, 0, 0],
  [0, 5, 0, 7, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(42, (.val 0)), (14, (.val 4)), (41, (.val 1))], [(58, (.flg true 0)), (28, (.flg false 240)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(43, (.val 0)), (44, (.val 1))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u1 x4 x5 y0 y1 : ℝ)
    (ex4 : x4 = (u0 * u1))
    (ex5 : x5 = (s0 + x4))
    (ey0 : y0 = (u0 * u1))
    (ey1 : y1 = (s0 + y0))
    : x5 = y1 := by
  have h6 : x5 = s0 + u0*u1 := by linear_combination ex5 + ex4
  have h7 : y1 = s0 + u0*u1 := by linear_combination ey1 + ey0
  have h8 : x5 = y1 := by linear_combination h6 - h7
  exact h8

/-- absorbed energy balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = ((s 0) + ((u 0) * (u 1)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) _ _ (Graph.row wf s u 0 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 0 4) rfl rfl) rfl rfl

theorem core1 (s1 x6 x7 y0 y1 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (s1 + x6))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (s1 + y0))
    : x7 = y1 := by
  have h2 : x7 = 1 + s1 := by linear_combination ex7 + ex6
  have h3 : y1 = 1 + s1 := by linear_combination ey1 + ey0
  have h4 : x7 = y1 := by linear_combination h2 - h3
  exact h4

/-- tick increment -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 1) = ((s 1) + (1:ℝ))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 6) (g.valR s u 7) (1:ℝ) _ (Graph.row wf s u 2 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 3 7 (.bin .add 1 6) rfl rfl) (by norm_num) rfl

theorem core2 (s0 u0 u1 x4 x5 x12 S0 U0 U1 X4 X5 : ℝ)
    (ex4 : x4 = (u0 * u1))
    (ex5 : x5 = (s0 + x4))
    (ex12 : x12 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (g4 : x12 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (eS0 : S0 = s0)
    (eU0 : U0 = u0)
    (eX4 : X4 = (U0 * U1))
    (eX5 : X5 = (S0 + X4))
    (hl : u1 ≤ U1)
    : x5 ≤ X5 := by
  have h2 : (0:ℝ) ≤ -1/1024 + u0 := by linear_combination g4 - ex12
  have h8 : (0:ℝ) ≤ U1 - u1 := by linear_combination hl
  have h9 : x5 = s0 + u0*u1 := by linear_combination ex5 + ex4
  have h10 : X4 = U1*u0 := by linear_combination eX4 + (U1)*eU0
  have h11 : X5 = U1*u0 + s0 := by linear_combination eX5 + eS0 + h10
  have h12 : (0:ℝ) < u0 := by linear_combination h2
  have h13 : (0:ℝ) ≤ U1*u0 - u0*u1 := by linear_combination (mul_nonneg h12.le h8)
  have h14 : x5 ≤ X5 := by linear_combination h13 + h9 - h11
  exact h14

/-- absorbed energy with row power -/
def Fact2 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 1 → u' i = u i) → u 1 ≤ u' 1 → (n 0) ≤ (n' 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact2 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact2
  intro hs hu le
  exact core2 (g.valR s u 0) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 12) (g.valR s' u' 0) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (Graph.row wf s u 0 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 0 4) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (h.get 4 ⟨.ge, 2, 12⟩ rfl) ((Graph.state wf s' u' 0 rfl).trans ((hs 0).trans (Graph.state wf s u 0 rfl).symm)) ((Graph.input wf s' u' 0 2 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 2 rfl rfl).symm)) (Graph.row wf s' u' 0 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s' u' 1 5 (.bin .add 0 4) rfl rfl) ((Graph.input wf s u 1 3 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 1 3 rfl rfl).symm))

theorem core3 (s0 u0 u1 x4 x5 x12 x13 x15 y0 y1 : ℝ)
    (ex4 : x4 = (u0 * u1))
    (ex5 : x5 = (s0 + x4))
    (ex12 : x12 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex13 : x13 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = ((1048576:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x12 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u0 ≤ x13 + ((0:ℕ):ℝ)/2^0)
    (g7 : u1 ≤ x15 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x5 - s0))
    (ey1 : y1 = ((1073741824:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ y1 := by
  have h2 : (0:ℝ) ≤ -1/1024 + u0 := by linear_combination g4 - ex12
  have h3 : (0:ℝ) ≤ 1024 - u0 := by linear_combination g5 + ex13
  have h5 : (0:ℝ) ≤ 1048576 - u1 := by linear_combination g7 + ex15
  have h6 : x5 = s0 + u0*u1 := by linear_combination ex5 + ex4
  have h7 : y0 = u0*u1 := by linear_combination ey0 + h6
  have h8 : (0:ℝ) < u0 := by linear_combination h2
  have h9 : (0:ℝ) ≤ 1073741824 - u0*u1 := by linear_combination 1048576*h3 + (mul_nonneg h8.le h5)
  have h10 : y0 ≤ y1 := by linear_combination h9 + h7 - ey1
  exact h10

/-- upper source increment bound -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) ≤ (1073741824:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 0 rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) _ (1073741824:ℝ) (Graph.row wf s u 0 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 0 4) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 9 13 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (Graph.row wf s u 11 15 (.lit 0x4130000000000000 (1048576) 1) rfl rfl) (h.get 4 ⟨.ge, 2, 12⟩ rfl) (h.get 5 ⟨.le, 2, 13⟩ rfl) (h.get 7 ⟨.le, 3, 15⟩ rfl) rfl (by norm_num)

theorem core4 (s0 u0 u1 x4 x5 x12 x13 x14 y0 y1 y2 : ℝ)
    (ex4 : x4 = (u0 * u1))
    (ex5 : x5 = (s0 + x4))
    (ex12 : x12 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex13 : x13 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex14 : x14 = ((-1048576:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x12 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u0 ≤ x13 + ((0:ℕ):ℝ)/2^0)
    (g6 : x14 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x5 - s0))
    (ey1 : y1 = (-y0))
    (ey2 : y2 = ((1073741824:ℤ):ℝ)/((1:ℕ):ℝ))
    : y1 ≤ y2 := by
  have h2 : (0:ℝ) ≤ -1/1024 + u0 := by linear_combination g4 - ex12
  have h3 : (0:ℝ) ≤ 1024 - u0 := by linear_combination g5 + ex13
  have h4 : (0:ℝ) ≤ 1048576 + u1 := by linear_combination g6 - ex14
  have h6 : x5 = s0 + u0*u1 := by linear_combination ex5 + ex4
  have h7 : y0 = u0*u1 := by linear_combination ey0 + h6
  have h8 : y1 = -u0*u1 := by linear_combination ey1 - h7
  have h9 : (0:ℝ) < u0 := by linear_combination h2
  have h10 : (0:ℝ) ≤ 1073741824 + u0*u1 := by linear_combination 1048576*h3 + (mul_nonneg h9.le h4)
  have h11 : y1 ≤ y2 := by linear_combination h10 + h8 - ey2
  exact h11

/-- lower source increment bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := (-((n 0) - (s 0))) ≤ (1073741824:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 0 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) _ _ (1073741824:ℝ) (Graph.row wf s u 0 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 1 5 (.bin .add 0 4) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 9 13 (.lit 0x4090000000000000 (1024) 1) rfl rfl) (Graph.row wf s u 10 14 (.lit 0xc130000000000000 (-1048576) 1) rfl rfl) (h.get 4 ⟨.ge, 2, 12⟩ rfl) (h.get 5 ⟨.le, 2, 13⟩ rfl) (h.get 6 ⟨.ge, 3, 14⟩ rfl) rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact2 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fun _ _ h' => fact2 h h', fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 4 12])
def gStep : StepCert := ⟨100, gPlan, [(0, 525313, 32), (1, 524289, 41)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(525313, 32), (524289, 41)], [], 1, [(525313, 32), (524289, 41)], []⟩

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
def stepSource : Source := ⟨2, 1, 1, [
    .state 0,
    .state 1,
    .inp 0,
    .act 0,
    .bin .mul 2 3,
    .bin .add 0 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 1 6,
    .lit 0xc270000000000000 (-1099511627776) 1,
    .lit 0x4270000000000000 (1099511627776) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x41e0000000000000 (2147483648) 1,
    .lit 0x3f50000000000000 (1) 1024,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0xc130000000000000 (-1048576) 1,
    .lit 0x4130000000000000 (1048576) 1],
  [5, 7], [⟨.ge, 0, 8⟩, ⟨.le, 0, 9⟩, ⟨.ge, 1, 10⟩, ⟨.le, 1, 11⟩, ⟨.ge, 2, 12⟩, ⟨.le, 2, 13⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 15⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
