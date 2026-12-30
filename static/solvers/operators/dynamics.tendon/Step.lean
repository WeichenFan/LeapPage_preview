import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 10, [
    .bin .mul 5 8,
    .bin .mul 6 9,
    .bin .add 14 15,
    .bin .mul 7 10,
    .bin .add 16 17,
    .bin .sub 4 11,
    .bin .mul 12 19,
    .bin .mul 13 18,
    .bin .add 20 21,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 22 23,
    .una .neg 5,
    .bin .mul 24 25,
    .una .neg 6,
    .bin .mul 24 27,
    .una .neg 7,
    .bin .mul 24 29,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1],
  [26, 28, 30, 24], [⟨.ge, 4, 23⟩, ⟨.le, 4, 31⟩, ⟨.ge, 5, 32⟩, ⟨.le, 5, 33⟩, ⟨.ge, 6, 32⟩, ⟨.le, 6, 33⟩, ⟨.ge, 7, 32⟩, ⟨.le, 7, 33⟩, ⟨.ge, 8, 32⟩, ⟨.le, 8, 33⟩, ⟨.ge, 9, 32⟩, ⟨.le, 9, 33⟩, ⟨.ge, 10, 32⟩, ⟨.le, 10, 33⟩, ⟨.ge, 11, 23⟩, ⟨.le, 11, 31⟩, ⟨.ge, 12, 23⟩, ⟨.le, 12, 31⟩, ⟨.ge, 13, 23⟩, ⟨.le, 13, 33⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 107, 120, 40, [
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
    .ldF 116 7 0,
    .ldF 117 7 8,
    .ldF 118 7 16,
    .ldF 119 7 24,
    .cvta 13 2,
    .madw 15 1 80 13,
    .ldF 17 15 0,
    .ldF 18 15 8,
    .ldF 19 15 16,
    .ldF 20 15 24,
    .ldF 21 15 32,
    .ldF 22 15 40,
    .ldF 23 15 48,
    .ldF 24 15 56,
    .ldF 25 15 64,
    .ldF 26 15 72,
    .bin .mul 27 18 21,
    .bin .mul 30 19 22,
    .bin .add 33 27 30,
    .bin .mul 36 20 23,
    .bin .add 39 33 36,
    .bin .sub 42 17 24,
    .bin .mul 45 25 42,
    .bin .mul 48 26 39,
    .bin .add 51 45 48,
    .immF 109 0,
    .bin .max 54 51 109,
    .una .neg 57 18,
    .bin .mul 59 54 57,
    .una .neg 62 19,
    .bin .mul 64 54 62,
    .una .neg 67 20,
    .bin .mul 69 54 67,
    .bit .ge 15 17 109,
    .imm32 106 1,
    .and32 16 106 15,
    .immF 107 4616189618054758400,
    .bit .le 19 17 107,
    .and32 20 16 19,
    .immF 97 13835058055282163712,
    .bit .ge 23 18 97,
    .and32 24 20 23,
    .immF 111 4611686018427387904,
    .bit .le 27 18 111,
    .and32 28 24 27,
    .bit .ge 31 19 97,
    .and32 32 28 31,
    .bit .le 35 19 111,
    .and32 36 32 35,
    .bit .ge 39 20 97,
    .and32 40 36 39,
    .bit .le 43 20 111,
    .and32 44 40 43,
    .bit .ge 47 21 97,
    .and32 48 44 47,
    .bit .le 51 21 111,
    .and32 52 48 51,
    .bit .ge 55 22 97,
    .and32 56 52 55,
    .bit .le 59 22 111,
    .and32 60 56 59,
    .bit .ge 63 23 97,
    .and32 64 60 63,
    .bit .le 67 23 111,
    .and32 68 64 67,
    .bit .ge 71 24 109,
    .and32 72 68 71,
    .bit .le 75 24 107,
    .and32 76 72 75,
    .bit .ge 79 25 109,
    .and32 80 76 79,
    .bit .le 83 25 107,
    .and32 84 80 83,
    .bit .ge 87 26 109,
    .and32 88 84 87,
    .bit .le 91 26 111,
    .and32 92 88 91,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 106 1,
    .imm32 104 0], .next⟩,
  ⟨some 3, true, [
    .and32 106 106 92,
    .add32 104 104 1,
    .setpR .lt 3 104 8,
    .movF 116 59,
    .movF 117 64,
    .movF 118 69,
    .movF 119 54], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 27 3,
    .madw 29 1 32 27,
    .cvta 31 4,
    .madw 33 1 4 31,
    .stF 29 0 116,
    .stF 29 8 117,
    .stF 29 16 118,
    .stF 29 24 119,
    .st32 33 0 106], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 0, 24, 25, 26, 27, 28, 29, 30, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(59, (.val 26)), (64, (.val 28)), (69, (.val 30)), (54, (.val 24))], [(106, (.flg true 0)), (92, (.flg false 1048575)), (104, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(116, (.val 0)), (117, (.val 1)), (118, (.val 2)), (119, (.val 3))], [(1, .env), (106, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (x22 x23 x24 y0 : ℝ)
    (ex23 : x23 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (max x22 x23))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x24 := by
  have h26 : (0:ℝ) ≤ x24 := by linear_combination ((le_max_right _ _).trans_eq ex24.symm) - ex23
  have h27 : y0 ≤ x24 := by linear_combination h26 + ey0
  exact h27

/-- tension is nonnegative -/
def Fact0 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 3)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (0:ℝ) (Graph.row wf s u 9 23 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 10 24 (.bin .max 22 23) rfl rfl) (by norm_num)

theorem core1 (u1 x24 x25 x26 y0 y1 : ℝ)
    (ex25 : x25 = (-u1))
    (ex26 : x26 = (x24 * x25))
    (ey0 : y0 = (-u1))
    (ey1 : y1 = (x24 * y0))
    : x26 = y1 := by
  linear_combination (-1) * ey1 + (-x24) * ey0 + ex26 + (x24) * ex25

/-- force x relation -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 0) = ((n 3) * (-(u 1)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 5 rfl rfl)]
  exact core1 (g.valR s u 5) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) _ _ (Graph.row wf s u 11 25 (.una .neg 5) rfl rfl) (Graph.row wf s u 12 26 (.bin .mul 24 25) rfl rfl) rfl rfl

theorem core2 (u2 x24 x27 x28 y0 y1 : ℝ)
    (ex27 : x27 = (-u2))
    (ex28 : x28 = (x24 * x27))
    (ey0 : y0 = (-u2))
    (ey1 : y1 = (x24 * y0))
    : x28 = y1 := by
  linear_combination (-1) * ey1 + (-x24) * ey0 + ex28 + (x24) * ex27

/-- force y relation -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 1) = ((n 3) * (-(u 2)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 2 6 rfl rfl)]
  exact core2 (g.valR s u 6) (g.valR s u 24) (g.valR s u 27) (g.valR s u 28) _ _ (Graph.row wf s u 13 27 (.una .neg 6) rfl rfl) (Graph.row wf s u 14 28 (.bin .mul 24 27) rfl rfl) rfl rfl

theorem core3 (u3 x24 x29 x30 y0 y1 : ℝ)
    (ex29 : x29 = (-u3))
    (ex30 : x30 = (x24 * x29))
    (ey0 : y0 = (-u3))
    (ey1 : y1 = (x24 * y0))
    : x30 = y1 := by
  linear_combination (-1) * ey1 + (-x24) * ey0 + ex30 + (x24) * ex29

/-- force z relation -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 2) = ((n 3) * (-(u 3)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 3 7 rfl rfl)]
  exact core3 (g.valR s u 7) (g.valR s u 24) (g.valR s u 29) (g.valR s u 30) _ _ (Graph.row wf s u 15 29 (.una .neg 7) rfl rfl) (Graph.row wf s u 16 30 (.bin .mul 24 29) rfl rfl) rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 14 20])
def gStep : StepCert := ⟨100, gPlan, [(0, 819201, 64), (1, 819201, 64), (2, 819201, 64), (3, 655361, 65)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(819201, 64), (819201, 64), (819201, 64), (655361, 65)], [], 1, [(819201, 64), (819201, 64), (819201, 64), (655361, 65)], []⟩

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
def stepSource : Source := ⟨4, 10, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .inp 7,
    .inp 8,
    .inp 9,
    .bin .mul 1 4,
    .bin .mul 2 5,
    .bin .add 10 11,
    .bin .mul 3 6,
    .bin .add 12 13,
    .bin .sub 0 7,
    .bin .mul 8 15,
    .bin .mul 9 14,
    .bin .add 16 17,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 18 19,
    .una .neg 1,
    .bin .mul 20 21,
    .una .neg 2,
    .bin .mul 20 23,
    .una .neg 3,
    .bin .mul 20 25,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1],
  [22, 24, 26, 20], [⟨.ge, 0, 19⟩, ⟨.le, 0, 27⟩, ⟨.ge, 1, 28⟩, ⟨.le, 1, 29⟩, ⟨.ge, 2, 28⟩, ⟨.le, 2, 29⟩, ⟨.ge, 3, 28⟩, ⟨.le, 3, 29⟩, ⟨.ge, 4, 28⟩, ⟨.le, 4, 29⟩, ⟨.ge, 5, 28⟩, ⟨.le, 5, 29⟩, ⟨.ge, 6, 28⟩, ⟨.le, 6, 29⟩, ⟨.ge, 7, 19⟩, ⟨.le, 7, 27⟩, ⟨.ge, 8, 19⟩, ⟨.le, 8, 27⟩, ⟨.ge, 9, 19⟩, ⟨.le, 9, 29⟩]⟩
def stepIds : List Nat := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
