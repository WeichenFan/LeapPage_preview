import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 2, [
    .bin .mul 2 3,
    .bin .mul 1 4,
    .bin .sub 0 5,
    .bin .mul 2 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 8 7,
    .bin .mul 1 9,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0xbff0000000000000 (-1) 1],
  [6, 10], [⟨.ge, 0, 11⟩, ⟨.le, 0, 12⟩, ⟨.ge, 1, 13⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 15⟩, ⟨.le, 2, 8⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 12⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 59, 55, 28, [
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
    .ldF 53 7 0,
    .ldF 54 7 8,
    .cvta 11 2,
    .madw 13 1 16 11,
    .ldF 13 13 0,
    .ldF 14 13 8,
    .bin .mul 15 13 14,
    .bin .mul 18 13 15,
    .immF 27 4607182418800017408,
    .bin .sub 21 27 18,
    .immF 25 13830554455654793216,
    .bit .ge 15 13 25,
    .imm32 58 1,
    .and32 16 58 15,
    .bit .le 19 13 27,
    .and32 20 16 19,
    .immF 29 4598175219545276416,
    .bit .ge 23 14 29,
    .and32 24 20 23,
    .immF 31 4602678819172646912,
    .bit .le 27 14 31,
    .and32 28 24 27,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 58 1,
    .imm32 56 0,
    .movF 51 54,
    .movF 52 53], .next⟩,
  ⟨some 3, true, [
    .and32 34 58 28,
    .bin .mul 32 51 15,
    .bin .sub 53 52 32,
    .bin .mul 54 51 21,
    .immF 42 13826050856027422720,
    .bit .ge 37 52 42,
    .and32 38 34 37,
    .immF 44 4602678819172646912,
    .bit .le 41 52 44,
    .and32 42 38 41,
    .immF 46 13821547256400052224,
    .bit .ge 45 51 46,
    .and32 46 42 45,
    .immF 48 4598175219545276416,
    .bit .le 49 51 48,
    .and32 58 46 49,
    .add32 56 56 1,
    .setpR .lt 3 56 8,
    .movF 51 54,
    .movF 52 53], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 17 3,
    .madw 19 1 16 17,
    .cvta 21 4,
    .madw 23 1 4 21,
    .stF 19 0 53,
    .stF 19 8 54,
    .st32 23 0 58], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 15],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 4, 7, 0, 9, 0, 4, 0, 0, 5, 0, 0, 6, 0, 0, 7, 0, 0],
  [0, 0, 0, 0],
  [0, 5, 6, 10, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(51, (.val 1)), (15, (.val 4)), (52, (.val 0)), (21, (.val 9))], [(58, (.flg true 0)), (28, (.flg false 240)), (56, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(53, (.val 0)), (54, (.val 1))], [(1, .env), (58, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 u0 u1 x4 x5 x6 y0 y1 y2 : ℝ)
    (ex4 : x4 = (u0 * u1))
    (ex5 : x5 = (s1 * x4))
    (ex6 : x6 = (s0 - x5))
    (ey0 : y0 = (u0 * u1))
    (ey1 : y1 = (s1 * y0))
    (ey2 : y2 = (s0 - y1))
    : x6 = y2 := by
  have h8 : x5 = s1*u0*u1 := by linear_combination ex5 + (s1)*ex4
  have h9 : x6 = s0 - s1*u0*u1 := by linear_combination ex6 - h8
  have h10 : y1 = s1*u0*u1 := by linear_combination ey1 + (s1)*ey0
  have h11 : y2 = s0 - s1*u0*u1 := by linear_combination ey2 - h10
  have h12 : x6 = y2 := by linear_combination h9 - h11
  exact h12

/-- gradient proposal -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = ((s 0) - ((s 1) * ((u 0) * (u 1))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) _ _ _ (Graph.row wf s u 0 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 1 5 (.bin .mul 1 4) rfl rfl) (Graph.row wf s u 2 6 (.bin .sub 0 5) rfl rfl) rfl rfl rfl

theorem core1 (s1 u0 u1 x4 x7 x8 x9 x10 y0 y1 y2 y3 y4 : ℝ)
    (ex4 : x4 = (u0 * u1))
    (ex7 : x7 = (u0 * x4))
    (ex8 : x8 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x8 - x7))
    (ex10 : x10 = (s1 * x9))
    (ey0 : y0 = (u0 * u1))
    (ey1 : y1 = (u0 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y2 - y1))
    (ey4 : y4 = (s1 * y3))
    : x10 = y4 := by
  have h6 : x7 = u0^(2:ℕ)*u1 := by linear_combination ex7 + (u0)*ex4
  have h7 : x9 = 1 - u0^(2:ℕ)*u1 := by linear_combination ex9 + ex8 - h6
  have h8 : x10 = s1 - s1*u0^(2:ℕ)*u1 := by linear_combination ex10 + (s1)*h7
  have h9 : y1 = u0^(2:ℕ)*u1 := by linear_combination ey1 + (u0)*ey0
  have h10 : y3 = 1 - u0^(2:ℕ)*u1 := by linear_combination ey3 + ey2 - h9
  have h11 : y4 = s1 - s1*u0^(2:ℕ)*u1 := by linear_combination ey4 + (s1)*h10
  have h12 : x10 = y4 := by linear_combination h8 - h11
  exact h12

/-- residual contraction -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 1) = ((s 1) * ((1:ℝ) - ((u 0) * ((u 0) * (u 1)))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) _ _ (1:ℝ) _ _ (Graph.row wf s u 0 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 3 7 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 4 8 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 5 9 (.bin .sub 8 7) rfl rfl) (Graph.row wf s u 6 10 (.bin .mul 1 9) rfl rfl) rfl rfl (by norm_num) rfl rfl

theorem core2 (s1 u0 u1 x4 x7 x8 x9 x10 x12 x14 x15 y0 y1 : ℝ)
    (ex4 : x4 = (u0 * u1))
    (ex7 : x7 = (u0 * x4))
    (ex8 : x8 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex9 : x9 = (x8 - x7))
    (ex10 : x10 = (s1 * x9))
    (ex12 : x12 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex14 : x14 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex15 : x15 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x15 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u0 ≤ x8 + ((0:ℕ):ℝ)/2^0)
    (g6 : x14 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g7 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x10 * x10))
    (ey1 : y1 = (s1 * s1))
    : y0 ≤ y1 := by
  have h2 : (0:ℝ) ≤ 1 + u0 := by linear_combination g4 - ex15
  have h3 : (0:ℝ) ≤ 1 - u0 := by linear_combination g5 + ex8
  have h4 : (0:ℝ) ≤ -1/4 + u1 := by linear_combination g6 - ex14
  have h5 : (0:ℝ) ≤ 1/2 - u1 := by linear_combination g7 + ex12
  have h6 : x7 = u0^(2:ℕ)*u1 := by linear_combination ex7 + (u0)*ex4
  have h7 : x9 = 1 - u0^(2:ℕ)*u1 := by linear_combination ex9 + ex8 - h6
  have h8 : x10 = s1 - s1*u0^(2:ℕ)*u1 := by linear_combination ex10 + (s1)*h7
  have h9 : y0 = s1^(2:ℕ) - 2*s1^(2:ℕ)*u0^(2:ℕ)*u1 + s1^(2:ℕ)*u0^(4:ℕ)*u1^(2:ℕ) := by linear_combination ey0 + (x10)*h8 + (s1 - s1*u0^(2:ℕ)*u1)*h8
  have h10 : (0:ℝ) < u1 := by linear_combination h4
  have h11 : (0:ℝ) ≤ 2 - u0^(2:ℕ)*u1 := by linear_combination (mul_nonneg (sq_nonneg (u0^(1:ℕ))) h5) + 1/2*(mul_nonneg h2 h3)
  have h12 : (0:ℝ) ≤ 2*s1^(2:ℕ)*u0^(2:ℕ)*u1 - s1^(2:ℕ)*u0^(4:ℕ)*u1^(2:ℕ) := by linear_combination (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (s1^(1:ℕ))) (sq_nonneg (u0^(1:ℕ)))) h10.le) h11)
  have h13 : y0 ≤ y1 := by linear_combination h12 + h9 - ey1
  exact h13

/-- residual cost does not grow -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 1) * (n 1)) ≤ ((s 1) * (s 1))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 1 rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 12) (g.valR s u 14) (g.valR s u 15) _ _ (Graph.row wf s u 0 4 (.bin .mul 2 3) rfl rfl) (Graph.row wf s u 3 7 (.bin .mul 2 4) rfl rfl) (Graph.row wf s u 4 8 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 5 9 (.bin .sub 8 7) rfl rfl) (Graph.row wf s u 6 10 (.bin .mul 1 9) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 10 14 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 11 15 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 4 ⟨.ge, 2, 15⟩ rfl) (h.get 5 ⟨.le, 2, 8⟩ rfl) (h.get 6 ⟨.ge, 3, 14⟩ rfl) (h.get 7 ⟨.le, 3, 12⟩ rfl) rfl rfl

theorem core3 (s1 u0 u1 x8 x12 x13 x14 x15 y0 y1 y2 y3 : ℝ)
    (ex8 : x8 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex13 : x13 = ((-1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex14 : x14 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex15 : x15 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x13 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g3 : s1 ≤ x14 + ((0:ℕ):ℝ)/2^0)
    (g4 : x15 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u0 ≤ x8 + ((0:ℕ):ℝ)/2^0)
    (g6 : x14 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g7 : u1 ≤ x12 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u1))
    (ey1 : y1 = (s1 * y0))
    (ey2 : y2 = (y1 * y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((64:ℕ):ℝ))
    : y2 ≤ y3 := by
  have bd0 : (-1/4:ℝ) ≤ s1 := by linear_combination g2 - ex13
  have bd1 : s1 ≤ (1/4:ℝ) := by linear_combination g3 + ex14
  have bd2 : -(1/4:ℝ) ≤ (-1/4:ℝ) := by norm_num
  have bd3 : (1/4:ℝ) ≤ (1/4:ℝ) := by norm_num
  have bd4 : |s1| ≤ (1/4:ℝ) := abs_le.mpr ⟨bd2.trans bd0, bd1.trans bd3⟩
  have bd5 : (-1:ℝ) ≤ u0 := by linear_combination g4 - ex15
  have bd6 : u0 ≤ (1:ℝ) := by linear_combination g5 + ex8
  have bd7 : -(1:ℝ) ≤ (-1:ℝ) := by norm_num
  have bd8 : (1:ℝ) ≤ (1:ℝ) := by norm_num
  have bd9 : |u0| ≤ (1:ℝ) := abs_le.mpr ⟨bd7.trans bd5, bd6.trans bd8⟩
  have bd10 : (1/4:ℝ) ≤ u1 := by linear_combination g6 - ex14
  have bd11 : u1 ≤ (1/2:ℝ) := by linear_combination g7 + ex12
  have bd12 : -(1/2:ℝ) ≤ (1/4:ℝ) := by norm_num
  have bd13 : (1/2:ℝ) ≤ (1/2:ℝ) := by norm_num
  have bd14 : |u1| ≤ (1/2:ℝ) := abs_le.mpr ⟨bd12.trans bd10, bd11.trans bd13⟩
  have bd15 : (1:ℝ) * (1/2:ℝ) = (1/2:ℝ) := by norm_num
  have bd16 : |y0| ≤ (1/2:ℝ) := by rw [ey0, abs_mul]; exact (mul_le_mul bd9 bd14 (abs_nonneg _) ((abs_nonneg _).trans bd9)).trans_eq bd15
  have bd17 : (1/4:ℝ) * (1/2:ℝ) = (1/8:ℝ) := by norm_num
  have bd18 : |y1| ≤ (1/8:ℝ) := by rw [ey1, abs_mul]; exact (mul_le_mul bd4 bd16 (abs_nonneg _) ((abs_nonneg _).trans bd4)).trans_eq bd17
  have bd19 : (1/8:ℝ) * (1/8:ℝ) = (1/64:ℝ) := by norm_num
  have bd20 : |y2| ≤ (1/64:ℝ) := by rw [ey2, abs_mul]; exact (mul_le_mul bd18 bd18 (abs_nonneg _) ((abs_nonneg _).trans bd18)).trans_eq bd19
  exact le_trans ((le_abs_self _).trans bd20) (by rw [ey3]; norm_num)

/-- control tangent is bounded -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((s 1) * ((u 0) * (u 1))) * ((s 1) * ((u 0) * (u 1)))) ≤ (1/64:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 2 rfl rfl), ← (Graph.input wf s u 1 3 rfl rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 8) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) _ _ _ (1/64:ℝ) (Graph.row wf s u 4 8 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 12 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 9 13 (.lit 0xbfd0000000000000 (-1) 4) rfl rfl) (Graph.row wf s u 10 14 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 11 15 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (h.get 2 ⟨.ge, 1, 13⟩ rfl) (h.get 3 ⟨.le, 1, 14⟩ rfl) (h.get 4 ⟨.ge, 2, 15⟩ rfl) (h.get 5 ⟨.le, 2, 8⟩ rfl) (h.get 6 ⟨.ge, 3, 14⟩ rfl) (h.get 7 ⟨.le, 3, 12⟩ rfl) rfl rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 4 12])
def gStep : StepCert := ⟨100, gPlan, [(0, 917505, 73), (1, 524289, 72)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(917505, 73), (524289, 72)], [], 1, [(917505, 73), (524289, 72)], []⟩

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
def stepSource : Source := ⟨2, 2, 0, [
    .state 0,
    .state 1,
    .inp 0,
    .inp 1,
    .bin .mul 2 3,
    .bin .mul 1 4,
    .bin .sub 0 5,
    .bin .mul 2 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 8 7,
    .bin .mul 1 9,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0xbfd0000000000000 (-1) 4,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0xbff0000000000000 (-1) 1],
  [6, 10], [⟨.ge, 0, 11⟩, ⟨.le, 0, 12⟩, ⟨.ge, 1, 13⟩, ⟨.le, 1, 14⟩, ⟨.ge, 2, 15⟩, ⟨.le, 2, 8⟩, ⟨.ge, 3, 14⟩, ⟨.le, 3, 12⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
