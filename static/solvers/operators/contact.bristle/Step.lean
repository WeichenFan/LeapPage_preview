import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 5, [
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 2 6 7 6,
    .una .neg 3,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 3 10,
    .bin .mul 8 11,
    .bin .add 9 12,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3f70000000000000 (1) 256],
  [13], [⟨.ge, 0, 14⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 15⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 10⟩, ⟨.ge, 4, 6⟩, ⟨.le, 4, 18⟩, ⟨.ge, 5, 19⟩, ⟨.le, 5, 15⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 75, 54, 29, [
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
    .ldF 52 7 0,
    .cvta 10 2,
    .madw 12 1 40 10,
    .ldF 6 12 0,
    .ldF 7 12 8,
    .ldF 8 12 16,
    .ldF 9 12 24,
    .ldF 10 12 32,
    .immF 14 4607182418800017408,
    .immF 40 0,
    .sel .gt 11 7 40 14 40,
    .una .neg 16 8,
    .immF 38 4611686018427387904,
    .bin .mul 18 8 38,
    .bin .mul 21 11 18,
    .bin .add 24 16 21,
    .immF 46 4598175219545276416,
    .bit .ge 15 6 46,
    .imm32 74 1,
    .and32 16 74 15,
    .immF 34 4616189618054758400,
    .bit .le 19 6 34,
    .and32 20 16 19,
    .immF 32 13839561654909534208,
    .bit .ge 23 7 32,
    .and32 24 20 23,
    .bit .le 27 7 34,
    .and32 28 24 27,
    .immF 42 4602678819172646912,
    .bit .ge 31 8 42,
    .and32 32 28 31,
    .bit .le 35 8 38,
    .and32 36 32 35,
    .bit .ge 39 9 40,
    .and32 40 36 39,
    .bit .le 43 9 42,
    .and32 44 40 43,
    .immF 44 4571153621781053440,
    .bit .ge 47 10 44,
    .and32 48 44 47,
    .bit .le 51 10 46,
    .and32 52 48 51,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 74 1,
    .imm32 72 0], .next⟩,
  ⟨some 3, true, [
    .and32 58 74 52,
    .immF 48 13835058055282163712,
    .bit .ge 61 52 48,
    .and32 62 58 61,
    .immF 50 4611686018427387904,
    .bit .le 65 52 50,
    .and32 74 62 65,
    .add32 72 72 1,
    .setpR .lt 3 72 8,
    .movF 52 24], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 19 3,
    .madw 21 1 8 19,
    .cvta 23 4,
    .madw 25 1 4 23,
    .stF 21 0 52,
    .st32 25 0 74], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 0, 0, 8, 9, 0, 11, 12, 13, 0, 2, 0, 0, 0, 3, 0, 0, 4, 0, 5, 0, 0, 6, 0, 7, 0, 8, 0, 9, 0, 0, 10, 0, 11, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(52, (.val 0)), (24, (.val 13))], [(74, (.flg true 0)), (52, (.flg false 4092)), (72, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(52, (.val 0))], [(1, .env), (74, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u1 u2 x6 x7 x8 x9 x10 x11 x12 x13 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex6 : x6 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex8a : x6 < u1 → x8 = x7)
    (ex8b : u1 ≤ x6 → x8 = x6)
    (ex9 : x9 = (-u2))
    (ex10 : x10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u2 * x10))
    (ex12 : x12 = (x8 * x11))
    (ex13 : x13 = (x9 + x12))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2a : y0 < u1 → y2 = y1)
    (ey2b : u1 ≤ y0 → y2 = y0)
    (ey3 : y3 = (-u2))
    (ey4 : y4 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (u2 * y4))
    (ey6 : y6 = (y2 * y5))
    (ey7 : y7 = (y3 + y6))
    : x13 = y7 := by
  rcases lt_or_ge y0 u1 with c0 | c0
  · have h0 : (0:ℝ) < u1 := by linear_combination c0 - ey0
    have h5 : x6 < u1 := by linear_combination h0 + ex6
    have h6 : x8 = 1 := by linear_combination (ex8a h5) + ex7
    have h7 : x11 = 2*u2 := by linear_combination ex11 + (u2)*ex10
    have h8 : x12 = 2*u2 := by linear_combination ex12 + (x11)*h6 + (1)*h7
    have h9 : x13 = u2 := by linear_combination ex13 + ex9 + h8
    have h10 : y2 = 1 := by linear_combination (ey2a c0) + ey1
    have h11 : y5 = 2*u2 := by linear_combination ey5 + (u2)*ey4
    have h12 : y6 = 2*u2 := by linear_combination ey6 + (y5)*h10 + (1)*h11
    have h13 : y7 = u2 := by linear_combination ey7 + ey3 + h12
    have h14 : x13 = y7 := by linear_combination h9 - h13
    exact h14
  · have h0 : (0:ℝ) ≤ -u1 := by linear_combination c0 + ey0
    have h5 : u1 ≤ x6 := by linear_combination h0 - ex6
    have h6 : x8 = 0 := by linear_combination (ex8b h5) + ex6
    have h7 : x11 = 2*u2 := by linear_combination ex11 + (u2)*ex10
    have h8 : x12 = 0 := by linear_combination ex12 + (x11)*h6 + (0)*h7
    have h9 : x13 = -u2 := by linear_combination ex13 + ex9 + h8
    have h10 : y2 = 0 := by linear_combination (ey2b c0) + ey0
    have h11 : y5 = 2*u2 := by linear_combination ey5 + (u2)*ey4
    have h12 : y6 = 0 := by linear_combination ey6 + (y5)*h10 + (0)*h11
    have h13 : y7 = -u2 := by linear_combination ey7 + ey3 + h12
    have h14 : x13 = y7 := by linear_combination h9 - h13
    exact h14

/-- equilibrium branch residual -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = ((-(u 2)) + ((if (0:ℝ) < (u 1) then (1:ℝ) else (0:ℝ)) * ((u 2) * (2:ℝ))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl)]
  exact core0 (g.valR s u 2) (g.valR s u 3) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (0:ℝ) (1:ℝ) (if (0:ℝ) < (g.valR s u 2) then (1:ℝ) else (0:ℝ)) _ (2:ℝ) _ _ _ (Graph.row wf s u 0 6 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 7 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 2 8 (.ite .gt 2 6 7 6) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 2 8 (.ite .gt 2 6 7 6) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 3 9 (.una .neg 3) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 5 11 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 6 12 (.bin .mul 8 11) rfl rfl) (Graph.row wf s u 7 13 (.bin .add 9 12) rfl rfl) (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl (by norm_num) rfl rfl rfl

theorem core1 (u1 y0 y1 y2 : ℝ)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2a : y0 < u1 → y2 = y1)
    (ey2b : u1 ≤ y0 → y2 = y0)
    : y0 ≤ y2 := by
  rcases lt_or_ge y0 u1 with c0 | c0
  · have h3 : y2 = 1 := by linear_combination (ey2a c0) + ey1
    have h4 : (0:ℝ) ≤ 1 := by norm_num
    have h5 : y0 ≤ y2 := by linear_combination h4 + ey0 - h3
    exact h5
  · have h3 : y2 = 0 := by linear_combination (ey2b c0) + ey0
    have h4 : (0:ℝ) ≤ 0 := by norm_num
    have h5 : y0 ≤ y2 := by linear_combination h4 + ey0 - h3
    exact h5

/-- direction lower bound -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (if (0:ℝ) < (u 1) then (1:ℝ) else (0:ℝ))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 2 rfl rfl)]
  exact core1 (g.valR s u 2) (0:ℝ) (1:ℝ) (if (0:ℝ) < (g.valR s u 2) then (1:ℝ) else (0:ℝ)) (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h))

theorem core2 (u1 y0 y1 y2 : ℝ)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2a : y0 < u1 → y2 = y1)
    (ey2b : u1 ≤ y0 → y2 = y0)
    : y2 ≤ y1 := by
  rcases lt_or_ge y0 u1 with c0 | c0
  · have h3 : y2 = 1 := by linear_combination (ey2a c0) + ey1
    have h4 : (0:ℝ) ≤ 0 := by norm_num
    have h5 : y2 ≤ y1 := by linear_combination h4 + h3 - ey1
    exact h5
  · have h3 : y2 = 0 := by linear_combination (ey2b c0) + ey0
    have h4 : (0:ℝ) ≤ 1 := by norm_num
    have h5 : y2 ≤ y1 := by linear_combination h4 + h3 - ey1
    exact h5

/-- direction upper bound -/
def Fact2 (s u n : Nat → ℝ) : Prop := (if (0:ℝ) < (u 1) then (1:ℝ) else (0:ℝ)) ≤ (1:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 1 2 rfl rfl)]
  exact core2 (g.valR s u 2) (0:ℝ) (1:ℝ) (if (0:ℝ) < (g.valR s u 2) then (1:ℝ) else (0:ℝ)) (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 6 14])
def gStep : StepCert := ⟨100, gPlan, [(0, 753665, 69)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0)], [(2, 0, 0)], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(753665, 69)], [], 1, [(753665, 69)], []⟩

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
def stepSource : Source := ⟨1, 5, 0, [
    .state 0,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 2 6 7 6,
    .una .neg 3,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 3 10,
    .bin .mul 8 11,
    .bin .add 9 12,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x3f70000000000000 (1) 256],
  [13], [⟨.ge, 0, 14⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 15⟩, ⟨.le, 1, 16⟩, ⟨.ge, 2, 17⟩, ⟨.le, 2, 16⟩, ⟨.ge, 3, 18⟩, ⟨.le, 3, 10⟩, ⟨.ge, 4, 6⟩, ⟨.le, 4, 18⟩, ⟨.ge, 5, 19⟩, ⟨.le, 5, 15⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
