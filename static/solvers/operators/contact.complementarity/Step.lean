import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨2, 4, [
    .lit 0x3ff0000000000000 (1) 1,
    .una .neg 0,
    .una .neg 2,
    .bin .sub 7 8,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 9 10 6 10,
    .bin .mul 7 11,
    .bin .sub 6 11,
    .bin .mul 8 13,
    .bin .add 12 14,
    .una .neg 15,
    .una .neg 3,
    .una .neg 4,
    .bin .sub 17 18,
    .ite .gt 19 10 6 10,
    .bin .mul 17 20,
    .bin .sub 6 20,
    .bin .mul 18 22,
    .bin .add 21 23,
    .una .neg 5,
    .bin .sub 17 25,
    .ite .gt 26 10 6 10,
    .bin .mul 17 27,
    .bin .sub 6 27,
    .bin .mul 25 29,
    .bin .add 28 30,
    .una .neg 31,
    .bin .sub 24 32,
    .ite .gt 33 10 6 10,
    .bin .mul 24 34,
    .bin .sub 6 34,
    .bin .mul 32 36,
    .bin .add 35 37,
    .bin .sub 1 38,
    .ite .gt 39 10 6 10,
    .bin .mul 1 40,
    .bin .sub 6 40,
    .bin .mul 38 42,
    .bin .add 41 43,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc020000000000000 (-8) 1,
    .bin .sub 4 5],
  [16, 44], [⟨.ge, 0, 45⟩, ⟨.le, 0, 6⟩, ⟨.ge, 1, 10⟩, ⟨.le, 1, 46⟩, ⟨.ge, 2, 45⟩, ⟨.le, 2, 47⟩, ⟨.ge, 3, 48⟩, ⟨.le, 3, 46⟩, ⟨.ge, 4, 48⟩, ⟨.le, 4, 46⟩, ⟨.ge, 5, 48⟩, ⟨.le, 5, 46⟩, ⟨.le, 49, 10⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 82, 166, 30, [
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
    .ldF 164 7 0,
    .ldF 165 7 8,
    .cvta 11 2,
    .madw 13 1 32 11,
    .ldF 13 13 0,
    .ldF 14 13 8,
    .ldF 15 13 16,
    .ldF 16 13 24,
    .una .neg 17 13,
    .una .neg 19 14,
    .una .neg 21 15,
    .bin .sub 23 19 21,
    .immF 79 4607182418800017408,
    .immF 107 0,
    .sel .gt 26 23 107 79 107,
    .bin .mul 31 19 26,
    .bin .sub 34 79 26,
    .bin .mul 37 21 34,
    .bin .add 40 31 37,
    .una .neg 43 16,
    .bin .sub 45 19 43,
    .sel .gt 48 45 107 79 107,
    .bin .mul 53 19 48,
    .bin .sub 56 79 48,
    .bin .mul 59 43 56,
    .bin .add 62 53 59,
    .una .neg 65 62,
    .bin .sub 67 40 65,
    .sel .gt 70 67 107 79 107,
    .bin .mul 75 40 70,
    .bin .sub 78 79 70,
    .bin .mul 81 65 78,
    .bin .add 84 75 81,
    .bin .sub 87 15 16,
    .immF 91 4589168020290535424,
    .bit .ge 15 13 91,
    .imm32 81 1,
    .and32 16 81 15,
    .immF 93 4616189618054758400,
    .bit .le 19 13 93,
    .and32 20 16 19,
    .immF 103 13844065254536904704,
    .bit .ge 23 14 103,
    .and32 24 20 23,
    .immF 105 4620693217682128896,
    .bit .le 27 14 105,
    .and32 28 24 27,
    .bit .ge 31 15 103,
    .and32 32 28 31,
    .bit .le 35 15 105,
    .and32 36 32 35,
    .bit .ge 39 16 103,
    .and32 40 36 39,
    .bit .le 43 16 105,
    .and32 44 40 43,
    .bit .le 47 87 107,
    .and32 48 44 47,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 81 1,
    .imm32 79 0,
    .movF 162 165,
    .movF 163 164], .next⟩,
  ⟨some 3, true, [
    .and32 54 81 48,
    .una .neg 108 163,
    .bin .sub 110 108 17,
    .immF 155 4607182418800017408,
    .immF 157 0,
    .sel .gt 113 110 157 155 157,
    .bin .mul 118 108 113,
    .bin .sub 121 155 113,
    .bin .mul 124 17 121,
    .bin .add 127 118 124,
    .una .neg 164 127,
    .bin .sub 132 162 84,
    .sel .gt 135 132 157 155 157,
    .bin .mul 140 162 135,
    .bin .sub 143 155 135,
    .bin .mul 146 84 143,
    .bin .add 165 140 146,
    .immF 153 4589168020290535424,
    .bit .ge 57 163 153,
    .and32 58 54 57,
    .bit .le 61 163 155,
    .and32 62 58 61,
    .bit .ge 65 162 157,
    .and32 66 62 65,
    .immF 159 4620693217682128896,
    .bit .le 69 162 159,
    .and32 81 66 69,
    .add32 79 79 1,
    .setpR .lt 3 79 8,
    .movF 162 165,
    .movF 163 164], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 19 3,
    .madw 21 1 16 19,
    .cvta 23 4,
    .madw 25 1 4 23,
    .stF 21 0 164,
    .stF 21 8 165,
    .st32 25 0 81], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[2, 3, 4, 5, 6, 8, 10, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 45, 46, 47, 48, 49],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 2, 3, 4, 5, 8, 17, 18, 19, 0, 0, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 49, 0, 4, 0, 0, 0, 5, 0, 0, 6, 0, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 0],
  [0, 0, 0, 0],
  [0, 7, 9, 0, 0, 11, 12, 13, 14, 15, 16, 39, 40, 41, 42, 43, 44, 0, 0, 0, 1, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(163, (.val 0)), (17, (.val 8)), (162, (.val 1)), (84, (.val 38))], [(81, (.flg true 0)), (48, (.flg false 8176)), (79, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(164, (.val 0)), (165, (.val 1))], [(1, .env), (81, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 68)]

theorem core0 (s0 u0 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x45 y0 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (-s0))
    (ex8 : x8 = (-u0))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x10 < x9 → x11 = x6)
    (ex11b : x9 ≤ x10 → x11 = x10)
    (ex12 : x12 = (x7 * x11))
    (ex13 : x13 = (x6 - x11))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = (-x15))
    (ex45 : x45 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g0 : x45 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x45 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    : y0 ≤ x16 := by
  rcases lt_or_ge x10 x9 with c0 | c0
  · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
    have h6 : x11 = 1 := by linear_combination (ex11a c0) + ex6
    have h7 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h6
    have h8 : x13 = 0 := by linear_combination ex13 + ex6 - h6
    have h9 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h8
    have h10 : x15 = -s0 := by linear_combination ex15 + h7 + h9
    have h11 : x16 = s0 := by linear_combination ex16 - h10
    have h12 : y0 ≤ x16 := by linear_combination h0 + ey0 - h11
    exact h12
  · have h2 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g4 - ex45
    have h6 : x11 = 0 := by linear_combination (ex11b c0) + ex10
    have h7 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h6
    have h8 : x13 = 1 := by linear_combination ex13 + ex6 - h6
    have h9 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h8
    have h10 : x15 = -u0 := by linear_combination ex15 + h7 + h9
    have h11 : x16 = u0 := by linear_combination ex16 - h10
    have h12 : y0 ≤ x16 := by linear_combination h2 + ey0 - h11
    exact h12

/-- positive margin retained -/
def Fact0 (s u n : Nat → ℝ) : Prop := (1/16:ℝ) ≤ (n 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 0) (g.valR s u 2) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 45) (1/16:ℝ) (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 7 (.una .neg 0) rfl rfl) (Graph.row wf s u 2 8 (.una .neg 2) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 11 (.ite .gt 9 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 11 (.ite .gt 9 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 12 (.bin .mul 7 11) rfl rfl) (Graph.row wf s u 7 13 (.bin .sub 6 11) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 10 16 (.una .neg 15) rfl rfl) (Graph.row wf s u 39 45 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 0 ⟨.ge, 0, 45⟩ rfl) (h.get 4 ⟨.ge, 2, 45⟩ rfl) (by norm_num)

theorem core1 (s0 u0 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (-s0))
    (ex8 : x8 = (-u0))
    (ex9 : x9 = (x7 - x8))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x10 < x9 → x11 = x6)
    (ex11b : x9 ≤ x10 → x11 = x10)
    (ex12 : x12 = (x7 * x11))
    (ex13 : x13 = (x6 - x11))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = (-x15))
    : x16 ≤ s0 := by
  rcases lt_or_ge x10 x9 with c0 | c0
  · have h6 : x11 = 1 := by linear_combination (ex11a c0) + ex6
    have h7 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h6
    have h8 : x13 = 0 := by linear_combination ex13 + ex6 - h6
    have h9 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h8
    have h10 : x15 = -s0 := by linear_combination ex15 + h7 + h9
    have h11 : x16 = s0 := by linear_combination ex16 - h10
    have h12 : (0:ℝ) ≤ 0 := by norm_num
    have h13 : x16 ≤ s0 := by linear_combination h12 + h11
    exact h13
  · have h4 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
    have h5 : (0:ℝ) ≤ s0 - u0 := by linear_combination c0 - h4 + ex10
    have h6 : x11 = 0 := by linear_combination (ex11b c0) + ex10
    have h7 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h6
    have h8 : x13 = 1 := by linear_combination ex13 + ex6 - h6
    have h9 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h8
    have h10 : x15 = -u0 := by linear_combination ex15 + h7 + h9
    have h11 : x16 = u0 := by linear_combination ex16 - h10
    have h12 : x16 ≤ s0 := by linear_combination h5 + h11
    exact h12

/-- margin cannot increase -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (s 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 2) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 7 (.una .neg 0) rfl rfl) (Graph.row wf s u 2 8 (.una .neg 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .sub 7 8) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 11 (.ite .gt 9 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 11 (.ite .gt 9 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 12 (.bin .mul 7 11) rfl rfl) (Graph.row wf s u 7 13 (.bin .sub 6 11) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 10 16 (.una .neg 15) rfl rfl)

theorem core2 (s0 u0 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (-s0))
    (ex8 : x8 = (-u0))
    (ex9 : x9 = (x7 - x8))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x10 < x9 → x11 = x6)
    (ex11b : x9 ≤ x10 → x11 = x10)
    (ex12 : x12 = (x7 * x11))
    (ex13 : x13 = (x6 - x11))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = (-x15))
    : x16 ≤ u0 := by
  rcases lt_or_ge x10 x9 with c0 | c0
  · have h4 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
    have h5 : (0:ℝ) < -s0 + u0 := by linear_combination c0 - ex10 + h4
    have h6 : x11 = 1 := by linear_combination (ex11a c0) + ex6
    have h7 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h6
    have h8 : x13 = 0 := by linear_combination ex13 + ex6 - h6
    have h9 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h8
    have h10 : x15 = -s0 := by linear_combination ex15 + h7 + h9
    have h11 : x16 = s0 := by linear_combination ex16 - h10
    have h12 : x16 ≤ u0 := by linear_combination h5.le + h11
    exact h12
  · have h6 : x11 = 0 := by linear_combination (ex11b c0) + ex10
    have h7 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h6
    have h8 : x13 = 1 := by linear_combination ex13 + ex6 - h6
    have h9 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h8
    have h10 : x15 = -u0 := by linear_combination ex15 + h7 + h9
    have h11 : x16 = u0 := by linear_combination ex16 - h10
    have h12 : (0:ℝ) ≤ 0 := by norm_num
    have h13 : x16 ≤ u0 := by linear_combination h12 + h11
    exact h13

/-- current row bounds the margin -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (u 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 2 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 2) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 7 (.una .neg 0) rfl rfl) (Graph.row wf s u 2 8 (.una .neg 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .sub 7 8) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 11 (.ite .gt 9 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 11 (.ite .gt 9 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 12 (.bin .mul 7 11) rfl rfl) (Graph.row wf s u 7 13 (.bin .sub 6 11) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 10 16 (.una .neg 15) rfl rfl)

theorem core3 (s0 u0 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 y0 y1 y2 y3 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (-s0))
    (ex8 : x8 = (-u0))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x10 < x9 → x11 = x6)
    (ex11b : x9 ≤ x10 → x11 = x10)
    (ex12 : x12 = (x7 * x11))
    (ex13 : x13 = (x6 - x11))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = (-x15))
    (ey0 : y0 = (x16 - s0))
    (ey1 : y1 = (x16 - u0))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 = y3 := by
  rcases lt_or_ge x10 x9 with c0 | c0
  · have h6 : x11 = 1 := by linear_combination (ex11a c0) + ex6
    have h7 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h6
    have h8 : x13 = 0 := by linear_combination ex13 + ex6 - h6
    have h9 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h8
    have h10 : x15 = -s0 := by linear_combination ex15 + h7 + h9
    have h11 : x16 = s0 := by linear_combination ex16 - h10
    have h12 : y0 = 0 := by linear_combination ey0 + h11
    have h13 : y1 = s0 - u0 := by linear_combination ey1 + h11
    have h14 : y2 = 0 := by linear_combination ey2 + (y1)*h12 + (0)*h13
    have h15 : y2 = y3 := by linear_combination h14 - ey3
    exact h15
  · have h6 : x11 = 0 := by linear_combination (ex11b c0) + ex10
    have h7 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h6
    have h8 : x13 = 1 := by linear_combination ex13 + ex6 - h6
    have h9 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h8
    have h10 : x15 = -u0 := by linear_combination ex15 + h7 + h9
    have h11 : x16 = u0 := by linear_combination ex16 - h10
    have h12 : y0 = -s0 + u0 := by linear_combination ey0 + h11
    have h13 : y1 = 0 := by linear_combination ey1 + h11
    have h14 : y2 = 0 := by linear_combination ey2 + (y1)*h12 + (-s0 + u0)*h13
    have h15 : y2 = y3 := by linear_combination h14 - ey3
    exact h15

/-- a margin constraint is tight -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 0) - (s 0)) * ((n 0) - (u 0))) = (0:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 2 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 2) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) _ _ _ (0:ℝ) (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 7 (.una .neg 0) rfl rfl) (Graph.row wf s u 2 8 (.una .neg 2) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 11 (.ite .gt 9 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 11 (.ite .gt 9 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 12 (.bin .mul 7 11) rfl rfl) (Graph.row wf s u 7 13 (.bin .sub 6 11) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 10 16 (.una .neg 15) rfl rfl) rfl rfl rfl (by norm_num)

theorem core4 (s1 u1 u2 u3 x6 x10 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (-u1))
    (ex18 : x18 = (-u2))
    (ex20a : x10 < x19 → x20 = x6)
    (ex20b : x19 ≤ x10 → x20 = x10)
    (ex21 : x21 = (x17 * x20))
    (ex22 : x22 = (x6 - x20))
    (ex23 : x23 = (x18 * x22))
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = (-u3))
    (ex27a : x10 < x26 → x27 = x6)
    (ex27b : x26 ≤ x10 → x27 = x10)
    (ex28 : x28 = (x17 * x27))
    (ex29 : x29 = (x6 - x27))
    (ex30 : x30 = (x25 * x29))
    (ex31 : x31 = (x28 + x30))
    (ex32 : x32 = (-x31))
    (ex34a : x10 < x33 → x34 = x6)
    (ex34b : x33 ≤ x10 → x34 = x10)
    (ex35 : x35 = (x24 * x34))
    (ex36 : x36 = (x6 - x34))
    (ex37 : x37 = (x32 * x36))
    (ex38 : x38 = (x35 + x37))
    (ex39 : x39 = (s1 - x38))
    (ex40a : x10 < x39 → x40 = x6)
    (ex40b : x39 ≤ x10 → x40 = x10)
    (ex41 : x41 = (s1 * x40))
    (ex42 : x42 = (x6 - x40))
    (ex43 : x43 = (x38 * x42))
    (ex44 : x44 = (x41 + x43))
    : s1 ≤ x44 := by
  rcases lt_or_ge x10 x26 with c0 | c0
  · rcases lt_or_ge x10 x19 with c1 | c1
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u1)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : (0:ℝ) ≤ 0 := by norm_num
          have h38 : s1 ≤ x44 := by linear_combination h37 - h36
          exact h38
        · have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
          have h30 : x39 = s1 + u1 := by linear_combination ex39 - h29
          have h31 : (0:ℝ) ≤ -s1 - u1 := by linear_combination c3 - h30 + ex10
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = -u1 := by linear_combination ex43 + (x42)*h29 + (-u1)*h34
          have h36 : x44 = -u1 := by linear_combination ex44 + h33 + h35
          have h37 : s1 ≤ x44 := by linear_combination h31 - h36
          exact h37
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u1)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : (0:ℝ) ≤ 0 := by norm_num
          have h38 : s1 ≤ x44 := by linear_combination h37 - h36
          exact h38
        · have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
          have h30 : x39 = s1 - u1 := by linear_combination ex39 - h29
          have h31 : (0:ℝ) ≤ -s1 + u1 := by linear_combination c3 - h30 + ex10
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = u1 := by linear_combination ex43 + (x42)*h29 + (u1)*h34
          have h36 : x44 = u1 := by linear_combination ex44 + h33 + h35
          have h37 : s1 ≤ x44 := by linear_combination h31 - h36
          exact h37
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u2)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : (0:ℝ) ≤ 0 := by norm_num
          have h38 : s1 ≤ x44 := by linear_combination h37 - h36
          exact h38
        · have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
          have h30 : x39 = s1 + u2 := by linear_combination ex39 - h29
          have h31 : (0:ℝ) ≤ -s1 - u2 := by linear_combination c3 - h30 + ex10
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = -u2 := by linear_combination ex43 + (x42)*h29 + (-u2)*h34
          have h36 : x44 = -u2 := by linear_combination ex44 + h33 + h35
          have h37 : s1 ≤ x44 := by linear_combination h31 - h36
          exact h37
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u1)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : (0:ℝ) ≤ 0 := by norm_num
          have h38 : s1 ≤ x44 := by linear_combination h37 - h36
          exact h38
        · have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
          have h30 : x39 = s1 - u1 := by linear_combination ex39 - h29
          have h31 : (0:ℝ) ≤ -s1 + u1 := by linear_combination c3 - h30 + ex10
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = u1 := by linear_combination ex43 + (x42)*h29 + (u1)*h34
          have h36 : x44 = u1 := by linear_combination ex44 + h33 + h35
          have h37 : s1 ≤ x44 := by linear_combination h31 - h36
          exact h37
  · rcases lt_or_ge x10 x19 with c1 | c1
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u1)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : (0:ℝ) ≤ 0 := by norm_num
          have h38 : s1 ≤ x44 := by linear_combination h37 - h36
          exact h38
        · have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
          have h30 : x39 = s1 + u1 := by linear_combination ex39 - h29
          have h31 : (0:ℝ) ≤ -s1 - u1 := by linear_combination c3 - h30 + ex10
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = -u1 := by linear_combination ex43 + (x42)*h29 + (-u1)*h34
          have h36 : x44 = -u1 := by linear_combination ex44 + h33 + h35
          have h37 : s1 ≤ x44 := by linear_combination h31 - h36
          exact h37
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u3)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : (0:ℝ) ≤ 0 := by norm_num
          have h38 : s1 ≤ x44 := by linear_combination h37 - h36
          exact h38
        · have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
          have h30 : x39 = s1 - u3 := by linear_combination ex39 - h29
          have h31 : (0:ℝ) ≤ -s1 + u3 := by linear_combination c3 - h30 + ex10
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = u3 := by linear_combination ex43 + (x42)*h29 + (u3)*h34
          have h36 : x44 = u3 := by linear_combination ex44 + h33 + h35
          have h37 : s1 ≤ x44 := by linear_combination h31 - h36
          exact h37
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u2)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : (0:ℝ) ≤ 0 := by norm_num
          have h38 : s1 ≤ x44 := by linear_combination h37 - h36
          exact h38
        · have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
          have h30 : x39 = s1 + u2 := by linear_combination ex39 - h29
          have h31 : (0:ℝ) ≤ -s1 - u2 := by linear_combination c3 - h30 + ex10
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = -u2 := by linear_combination ex43 + (x42)*h29 + (-u2)*h34
          have h36 : x44 = -u2 := by linear_combination ex44 + h33 + h35
          have h37 : s1 ≤ x44 := by linear_combination h31 - h36
          exact h37
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u3)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : (0:ℝ) ≤ 0 := by norm_num
          have h38 : s1 ≤ x44 := by linear_combination h37 - h36
          exact h38
        · have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
          have h30 : x39 = s1 - u3 := by linear_combination ex39 - h29
          have h31 : (0:ℝ) ≤ -s1 + u3 := by linear_combination c3 - h30 + ex10
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = u3 := by linear_combination ex43 + (x42)*h29 + (u3)*h34
          have h36 : x44 = u3 := by linear_combination ex44 + h33 + h35
          have h37 : s1 ≤ x44 := by linear_combination h31 - h36
          exact h37

/-- earlier residuals remain covered -/
def Fact4 (s u n : Nat → ℝ) : Prop := (s 1) ≤ (n 1)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 1 rfl)]
  exact core4 (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 10) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 11 17 (.una .neg 3) rfl rfl) (Graph.row wf s u 12 18 (.una .neg 4) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 21 (.bin .mul 17 20) rfl rfl) (Graph.row wf s u 16 22 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 17 23 (.bin .mul 18 22) rfl rfl) (Graph.row wf s u 18 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 19 25 (.una .neg 5) rfl rfl) (fun h => ite_yes (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 22 28 (.bin .mul 17 27) rfl rfl) (Graph.row wf s u 23 29 (.bin .sub 6 27) rfl rfl) (Graph.row wf s u 24 30 (.bin .mul 25 29) rfl rfl) (Graph.row wf s u 25 31 (.bin .add 28 30) rfl rfl) (Graph.row wf s u 26 32 (.una .neg 31) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 35 (.bin .mul 24 34) rfl rfl) (Graph.row wf s u 30 36 (.bin .sub 6 34) rfl rfl) (Graph.row wf s u 31 37 (.bin .mul 32 36) rfl rfl) (Graph.row wf s u 32 38 (.bin .add 35 37) rfl rfl) (Graph.row wf s u 33 39 (.bin .sub 1 38) rfl rfl) (fun h => ite_yes (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 35 41 (.bin .mul 1 40) rfl rfl) (Graph.row wf s u 36 42 (.bin .sub 6 40) rfl rfl) (Graph.row wf s u 37 43 (.bin .mul 38 42) rfl rfl) (Graph.row wf s u 38 44 (.bin .add 41 43) rfl rfl)

theorem core5 (s1 u1 u2 u3 x6 x10 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x46 x48 y0 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (-u1))
    (ex18 : x18 = (-u2))
    (ex20a : x10 < x19 → x20 = x6)
    (ex20b : x19 ≤ x10 → x20 = x10)
    (ex21 : x21 = (x17 * x20))
    (ex22 : x22 = (x6 - x20))
    (ex23 : x23 = (x18 * x22))
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = (-u3))
    (ex27a : x10 < x26 → x27 = x6)
    (ex27b : x26 ≤ x10 → x27 = x10)
    (ex28 : x28 = (x17 * x27))
    (ex29 : x29 = (x6 - x27))
    (ex30 : x30 = (x25 * x29))
    (ex31 : x31 = (x28 + x30))
    (ex32 : x32 = (-x31))
    (ex34a : x10 < x33 → x34 = x6)
    (ex34b : x33 ≤ x10 → x34 = x10)
    (ex35 : x35 = (x24 * x34))
    (ex36 : x36 = (x6 - x34))
    (ex37 : x37 = (x32 * x36))
    (ex38 : x38 = (x35 + x37))
    (ex40a : x10 < x39 → x40 = x6)
    (ex40b : x39 ≤ x10 → x40 = x10)
    (ex41 : x41 = (s1 * x40))
    (ex42 : x42 = (x6 - x40))
    (ex43 : x43 = (x38 * x42))
    (ex44 : x44 = (x41 + x43))
    (ex46 : x46 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex48 : x48 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g3 : s1 ≤ x46 + ((0:ℕ):ℝ)/2^0)
    (g6 : x48 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g7 : u1 ≤ x46 + ((0:ℕ):ℝ)/2^0)
    (g8 : x48 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g11 : u3 ≤ x46 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    : x44 ≤ y0 := by
  rcases lt_or_ge x10 x26 with c0 | c0
  · rcases lt_or_ge x10 x19 with c1 | c1
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h1 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex46
          have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u1)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h1 + h36 - ey0
          exact h37
        · have h2 : (0:ℝ) ≤ 8 + u1 := by linear_combination g6 - ex48
          have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = -u1 := by linear_combination ex43 + (x42)*h29 + (-u1)*h34
          have h36 : x44 = -u1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h2 + h36 - ey0
          exact h37
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h1 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex46
          have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u1)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h1 + h36 - ey0
          exact h37
        · have h3 : (0:ℝ) ≤ 8 - u1 := by linear_combination g7 + ex46
          have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = u1 := by linear_combination ex43 + (x42)*h29 + (u1)*h34
          have h36 : x44 = u1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h3 + h36 - ey0
          exact h37
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h1 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex46
          have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u2)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h1 + h36 - ey0
          exact h37
        · have h4 : (0:ℝ) ≤ 8 + u2 := by linear_combination g8 - ex48
          have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = -u2 := by linear_combination ex43 + (x42)*h29 + (-u2)*h34
          have h36 : x44 = -u2 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h4 + h36 - ey0
          exact h37
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h1 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex46
          have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u1)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h1 + h36 - ey0
          exact h37
        · have h3 : (0:ℝ) ≤ 8 - u1 := by linear_combination g7 + ex46
          have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 1 := by linear_combination (ex27a c0) + ex6
          have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u1 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
          have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = u1 := by linear_combination ex43 + (x42)*h29 + (u1)*h34
          have h36 : x44 = u1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h3 + h36 - ey0
          exact h37
  · rcases lt_or_ge x10 x19 with c1 | c1
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h1 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex46
          have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u1)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h1 + h36 - ey0
          exact h37
        · have h2 : (0:ℝ) ≤ 8 + u1 := by linear_combination g6 - ex48
          have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = -u1 := by linear_combination ex43 + (x42)*h29 + (-u1)*h34
          have h36 : x44 = -u1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h2 + h36 - ey0
          exact h37
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h1 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex46
          have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u3)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h1 + h36 - ey0
          exact h37
        · have h7 : (0:ℝ) ≤ 8 - u3 := by linear_combination g11 + ex46
          have h12 : x20 = 1 := by linear_combination (ex20a c1) + ex6
          have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = u3 := by linear_combination ex43 + (x42)*h29 + (u3)*h34
          have h36 : x44 = u3 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h7 + h36 - ey0
          exact h37
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h1 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex46
          have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u2)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h1 + h36 - ey0
          exact h37
        · have h4 : (0:ℝ) ≤ 8 + u2 := by linear_combination g8 - ex48
          have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 1 := by linear_combination (ex34a c2) + ex6
          have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = -u2 := by linear_combination ex43 + (x42)*h29 + (-u2)*h34
          have h36 : x44 = -u2 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h4 + h36 - ey0
          exact h37
      · rcases lt_or_ge x10 x39 with c3 | c3
        · have h1 : (0:ℝ) ≤ 8 - s1 := by linear_combination g3 + ex46
          have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 1 := by linear_combination (ex40a c3) + ex6
          have h33 : x41 = s1 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 0 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u3)*h34
          have h36 : x44 = s1 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h1 + h36 - ey0
          exact h37
        · have h7 : (0:ℝ) ≤ 8 - u3 := by linear_combination g11 + ex46
          have h12 : x20 = 0 := by linear_combination (ex20b c1) + ex10
          have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
          have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
          have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
          have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
          have h17 : x27 = 0 := by linear_combination (ex27b c0) + ex10
          have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
          have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
          have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
          have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
          have h22 : x32 = u3 := by linear_combination ex32 - h21
          have h25 : x34 = 0 := by linear_combination (ex34b c2) + ex10
          have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
          have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
          have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
          have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
          have h32 : x40 = 0 := by linear_combination (ex40b c3) + ex10
          have h33 : x41 = 0 := by linear_combination ex41 + (s1)*h32
          have h34 : x42 = 1 := by linear_combination ex42 + ex6 - h32
          have h35 : x43 = u3 := by linear_combination ex43 + (x42)*h29 + (u3)*h34
          have h36 : x44 = u3 := by linear_combination ex44 + h33 + h35
          have h37 : x44 ≤ y0 := by linear_combination h7 + h36 - ey0
          exact h37

/-- residual stays in range -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (8:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 10) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 46) (g.valR s u 48) (8:ℝ) (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 11 17 (.una .neg 3) rfl rfl) (Graph.row wf s u 12 18 (.una .neg 4) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 21 (.bin .mul 17 20) rfl rfl) (Graph.row wf s u 16 22 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 17 23 (.bin .mul 18 22) rfl rfl) (Graph.row wf s u 18 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 19 25 (.una .neg 5) rfl rfl) (fun h => ite_yes (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 22 28 (.bin .mul 17 27) rfl rfl) (Graph.row wf s u 23 29 (.bin .sub 6 27) rfl rfl) (Graph.row wf s u 24 30 (.bin .mul 25 29) rfl rfl) (Graph.row wf s u 25 31 (.bin .add 28 30) rfl rfl) (Graph.row wf s u 26 32 (.una .neg 31) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 35 (.bin .mul 24 34) rfl rfl) (Graph.row wf s u 30 36 (.bin .sub 6 34) rfl rfl) (Graph.row wf s u 31 37 (.bin .mul 32 36) rfl rfl) (Graph.row wf s u 32 38 (.bin .add 35 37) rfl rfl) (fun h => ite_yes (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 35 41 (.bin .mul 1 40) rfl rfl) (Graph.row wf s u 36 42 (.bin .sub 6 40) rfl rfl) (Graph.row wf s u 37 43 (.bin .mul 38 42) rfl rfl) (Graph.row wf s u 38 44 (.bin .add 41 43) rfl rfl) (Graph.row wf s u 40 46 (.lit 0x4020000000000000 (8) 1) rfl rfl) (Graph.row wf s u 42 48 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 3 ⟨.le, 1, 46⟩ rfl) (h.get 6 ⟨.ge, 3, 48⟩ rfl) (h.get 7 ⟨.le, 3, 46⟩ rfl) (h.get 8 ⟨.ge, 4, 48⟩ rfl) (h.get 11 ⟨.le, 5, 46⟩ rfl) (by norm_num)

theorem core6 (s1 u1 x6 x10 x17 x18 x19 x20 x21 x22 x23 x24 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 y0 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (-u1))
    (ex19 : x19 = (x17 - x18))
    (ex20a : x10 < x19 → x20 = x6)
    (ex20b : x19 ≤ x10 → x20 = x10)
    (ex21 : x21 = (x17 * x20))
    (ex22 : x22 = (x6 - x20))
    (ex23 : x23 = (x18 * x22))
    (ex24 : x24 = (x21 + x23))
    (ex33 : x33 = (x24 - x32))
    (ex34a : x10 < x33 → x34 = x6)
    (ex34b : x33 ≤ x10 → x34 = x10)
    (ex35 : x35 = (x24 * x34))
    (ex36 : x36 = (x6 - x34))
    (ex37 : x37 = (x32 * x36))
    (ex38 : x38 = (x35 + x37))
    (ex39 : x39 = (s1 - x38))
    (ex40a : x10 < x39 → x40 = x6)
    (ex40b : x39 ≤ x10 → x40 = x10)
    (ex41 : x41 = (s1 * x40))
    (ex42 : x42 = (x6 - x40))
    (ex43 : x43 = (x38 * x42))
    (ex44 : x44 = (x41 + x43))
    (ey0 : y0 = (-u1))
    : y0 ≤ x44 := by
  have base : y0 = x17 := by rw [ey0, ex17]
  have side0 : x17 ≤ x24 := by
    rw [ex24, ex21, ex23, ex22]
    by_cases h : x10 < x19
    · rw [ex20a h]
      norm_num [ex10, ex6] at h ⊢ <;> linarith only [h, ex19]
    · have hn := le_of_not_gt h
      rw [ex20b hn]
      norm_num [ex10, ex6] at hn ⊢ <;> linarith only [hn, ex19]
  have side1 : x24 ≤ x38 := by
    rw [ex38, ex35, ex37, ex36]
    by_cases h : x10 < x33
    · rw [ex34a h]
      norm_num [ex10, ex6] at h ⊢ <;> linarith only [h, ex33]
    · have hn := le_of_not_gt h
      rw [ex34b hn]
      norm_num [ex10, ex6] at hn ⊢ <;> linarith only [hn, ex33]
  have side2 : x38 ≤ x44 := by
    rw [ex44, ex41, ex43, ex42]
    by_cases h : x10 < x39
    · rw [ex40a h]
      norm_num [ex10, ex6] at h ⊢ <;> linarith only [h, ex39]
    · have hn := le_of_not_gt h
      rw [ex40b hn]
      norm_num [ex10, ex6] at hn ⊢ <;> linarith only [hn, ex39]
  exact le_trans (le_trans (le_trans (le_of_eq base) side0) side1) side2

/-- impulse deficit is covered -/
def Fact6 (s u n : Nat → ℝ) : Prop := (-(u 1)) ≤ (n 1)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 1 3 rfl rfl)]
  exact core6 (g.valR s u 1) (g.valR s u 3) (g.valR s u 6) (g.valR s u 10) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) _ (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 11 17 (.una .neg 3) rfl rfl) (Graph.row wf s u 13 19 (.bin .sub 17 18) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 21 (.bin .mul 17 20) rfl rfl) (Graph.row wf s u 16 22 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 17 23 (.bin .mul 18 22) rfl rfl) (Graph.row wf s u 18 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 27 33 (.bin .sub 24 32) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 35 (.bin .mul 24 34) rfl rfl) (Graph.row wf s u 30 36 (.bin .sub 6 34) rfl rfl) (Graph.row wf s u 31 37 (.bin .mul 32 36) rfl rfl) (Graph.row wf s u 32 38 (.bin .add 35 37) rfl rfl) (Graph.row wf s u 33 39 (.bin .sub 1 38) rfl rfl) (fun h => ite_yes (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 35 41 (.bin .mul 1 40) rfl rfl) (Graph.row wf s u 36 42 (.bin .sub 6 40) rfl rfl) (Graph.row wf s u 37 43 (.bin .mul 38 42) rfl rfl) (Graph.row wf s u 38 44 (.bin .add 41 43) rfl rfl) rfl

theorem core7 (s1 u2 x6 x10 x17 x18 x19 x20 x21 x22 x23 x24 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 y0 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (-u2))
    (ex19 : x19 = (x17 - x18))
    (ex20a : x10 < x19 → x20 = x6)
    (ex20b : x19 ≤ x10 → x20 = x10)
    (ex21 : x21 = (x17 * x20))
    (ex22 : x22 = (x6 - x20))
    (ex23 : x23 = (x18 * x22))
    (ex24 : x24 = (x21 + x23))
    (ex33 : x33 = (x24 - x32))
    (ex34a : x10 < x33 → x34 = x6)
    (ex34b : x33 ≤ x10 → x34 = x10)
    (ex35 : x35 = (x24 * x34))
    (ex36 : x36 = (x6 - x34))
    (ex37 : x37 = (x32 * x36))
    (ex38 : x38 = (x35 + x37))
    (ex39 : x39 = (s1 - x38))
    (ex40a : x10 < x39 → x40 = x6)
    (ex40b : x39 ≤ x10 → x40 = x10)
    (ex41 : x41 = (s1 * x40))
    (ex42 : x42 = (x6 - x40))
    (ex43 : x43 = (x38 * x42))
    (ex44 : x44 = (x41 + x43))
    (ey0 : y0 = (-u2))
    : y0 ≤ x44 := by
  have base : y0 = x18 := by rw [ey0, ex18]
  have side0 : x18 ≤ x24 := by
    rw [ex24, ex21, ex23, ex22]
    by_cases h : x10 < x19
    · rw [ex20a h]
      norm_num [ex10, ex6] at h ⊢ <;> linarith only [h, ex19]
    · have hn := le_of_not_gt h
      rw [ex20b hn]
      norm_num [ex10, ex6] at hn ⊢ <;> linarith only [hn, ex19]
  have side1 : x24 ≤ x38 := by
    rw [ex38, ex35, ex37, ex36]
    by_cases h : x10 < x33
    · rw [ex34a h]
      norm_num [ex10, ex6] at h ⊢ <;> linarith only [h, ex33]
    · have hn := le_of_not_gt h
      rw [ex34b hn]
      norm_num [ex10, ex6] at hn ⊢ <;> linarith only [hn, ex33]
  have side2 : x38 ≤ x44 := by
    rw [ex44, ex41, ex43, ex42]
    by_cases h : x10 < x39
    · rw [ex40a h]
      norm_num [ex10, ex6] at h ⊢ <;> linarith only [h, ex39]
    · have hn := le_of_not_gt h
      rw [ex40b hn]
      norm_num [ex10, ex6] at hn ⊢ <;> linarith only [hn, ex39]
  exact le_trans (le_trans (le_trans (le_of_eq base) side0) side1) side2

/-- lower slack deficit is covered -/
def Fact7 (s u n : Nat → ℝ) : Prop := (-(u 2)) ≤ (n 1)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 2 4 rfl rfl)]
  exact core7 (g.valR s u 1) (g.valR s u 4) (g.valR s u 6) (g.valR s u 10) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) _ (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 12 18 (.una .neg 4) rfl rfl) (Graph.row wf s u 13 19 (.bin .sub 17 18) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 21 (.bin .mul 17 20) rfl rfl) (Graph.row wf s u 16 22 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 17 23 (.bin .mul 18 22) rfl rfl) (Graph.row wf s u 18 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 27 33 (.bin .sub 24 32) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 35 (.bin .mul 24 34) rfl rfl) (Graph.row wf s u 30 36 (.bin .sub 6 34) rfl rfl) (Graph.row wf s u 31 37 (.bin .mul 32 36) rfl rfl) (Graph.row wf s u 32 38 (.bin .add 35 37) rfl rfl) (Graph.row wf s u 33 39 (.bin .sub 1 38) rfl rfl) (fun h => ite_yes (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 35 41 (.bin .mul 1 40) rfl rfl) (Graph.row wf s u 36 42 (.bin .sub 6 40) rfl rfl) (Graph.row wf s u 37 43 (.bin .mul 38 42) rfl rfl) (Graph.row wf s u 38 44 (.bin .add 41 43) rfl rfl) rfl

theorem core8 (s1 u1 u2 u3 x6 x10 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (-u1))
    (ex18 : x18 = (-u2))
    (ex20a : x10 < x19 → x20 = x6)
    (ex20b : x19 ≤ x10 → x20 = x10)
    (ex21 : x21 = (x17 * x20))
    (ex22 : x22 = (x6 - x20))
    (ex23 : x23 = (x18 * x22))
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = (-u3))
    (ex26 : x26 = (x17 - x25))
    (ex27a : x10 < x26 → x27 = x6)
    (ex27b : x26 ≤ x10 → x27 = x10)
    (ex28 : x28 = (x17 * x27))
    (ex29 : x29 = (x6 - x27))
    (ex30 : x30 = (x25 * x29))
    (ex31 : x31 = (x28 + x30))
    (ex32 : x32 = (-x31))
    (ex33 : x33 = (x24 - x32))
    (ex34a : x10 < x33 → x34 = x6)
    (ex34b : x33 ≤ x10 → x34 = x10)
    (ex35 : x35 = (x24 * x34))
    (ex36 : x36 = (x6 - x34))
    (ex37 : x37 = (x32 * x36))
    (ex38 : x38 = (x35 + x37))
    (ex39 : x39 = (s1 - x38))
    (ex40a : x10 < x39 → x40 = x6)
    (ex40b : x39 ≤ x10 → x40 = x10)
    (ex41 : x41 = (s1 * x40))
    (ex42 : x42 = (x6 - x40))
    (ex43 : x43 = (x38 * x42))
    (ex44 : x44 = (x41 + x43))
    (g2 : x10 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u1))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (-u3))
    (ey3 : y3 = (y0 - y2))
    (ey4 : y4 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5a : y4 < y3 → y5 = y1)
    (ey5b : y3 ≤ y4 → y5 = y4)
    (ey6 : y6 = (y0 * y5))
    (ey7 : y7 = (y1 - y5))
    (ey8 : y8 = (y2 * y7))
    (ey9 : y9 = (y6 + y8))
    (ey10 : y10 = (-y9))
    : y10 ≤ x44 := by
  rcases lt_or_ge y4 y3 with c0 | c0
  · rcases lt_or_ge x10 x26 with c1 | c1
    · rcases lt_or_ge x10 x19 with c2 | c2
      · rcases lt_or_ge x10 x33 with c3 | c3
        · rcases lt_or_ge x10 x39 with c4 | c4
          · have h0 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x20 = 1 := by linear_combination (ex20a c2) + ex6
            have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 1 := by linear_combination (ex27a c1) + ex6
            have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u1 := by linear_combination ex32 - h21
            have h23 : x33 = -2*u1 := by linear_combination ex33 + h16 - h22
            have h24 : (0:ℝ) < -2*u1 := by linear_combination c3 - ex10 + h23
            have h25 : x34 = 1 := by linear_combination (ex34a c3) + ex6
            have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
            have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
            have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
            have h33 : y5 = 1 := by linear_combination (ey5a c0) + ey1
            have h34 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 0 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = 0 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u1 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u1 := by linear_combination ey10 - h37
            have h39 : x40 = 1 := by linear_combination (ex40a c4) + ex6
            have h40 : x41 = s1 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 0 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u1)*h41
            have h43 : x44 = s1 := by linear_combination ex44 + h40 + h42
            have h44 : (0:ℝ) < -u1 := by linear_combination 1/2*h24
            have h45 : (0:ℝ) ≤ s1 - u1 := by linear_combination h0 + h44
            have h46 : y10 ≤ x44 := by linear_combination h45 + h38 - h43
            exact h46
          · have h12 : x20 = 1 := by linear_combination (ex20a c2) + ex6
            have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 1 := by linear_combination (ex27a c1) + ex6
            have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u1 := by linear_combination ex32 - h21
            have h23 : x33 = -2*u1 := by linear_combination ex33 + h16 - h22
            have h24 : (0:ℝ) < -2*u1 := by linear_combination c3 - ex10 + h23
            have h25 : x34 = 1 := by linear_combination (ex34a c3) + ex6
            have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
            have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
            have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
            have h33 : y5 = 1 := by linear_combination (ey5a c0) + ey1
            have h34 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 0 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = 0 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u1 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u1 := by linear_combination ey10 - h37
            have h39 : x40 = 0 := by linear_combination (ex40b c4) + ex10
            have h40 : x41 = 0 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 1 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = -u1 := by linear_combination ex43 + (x42)*h29 + (-u1)*h41
            have h43 : x44 = -u1 := by linear_combination ex44 + h40 + h42
            have h44 : y10 ≤ x44 := by linear_combination h24.le + h38 - h43
            exact h44
        · rcases lt_or_ge x10 x39 with c4 | c4
          · have h12 : x20 = 1 := by linear_combination (ex20a c2) + ex6
            have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 1 := by linear_combination (ex27a c1) + ex6
            have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u1 := by linear_combination ex32 - h21
            have h25 : x34 = 0 := by linear_combination (ex34b c3) + ex10
            have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
            have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
            have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
            have h30 : x39 = s1 - u1 := by linear_combination ex39 - h29
            have h31 : (0:ℝ) < s1 - u1 := by linear_combination c4 - ex10 + h30
            have h33 : y5 = 1 := by linear_combination (ey5a c0) + ey1
            have h34 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 0 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = 0 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u1 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u1 := by linear_combination ey10 - h37
            have h39 : x40 = 1 := by linear_combination (ex40a c4) + ex6
            have h40 : x41 = s1 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 0 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u1)*h41
            have h43 : x44 = s1 := by linear_combination ex44 + h40 + h42
            have h44 : y10 ≤ x44 := by linear_combination h31.le + h38 - h43
            exact h44
          · have h12 : x20 = 1 := by linear_combination (ex20a c2) + ex6
            have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 1 := by linear_combination (ex27a c1) + ex6
            have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u1 := by linear_combination ex32 - h21
            have h25 : x34 = 0 := by linear_combination (ex34b c3) + ex10
            have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
            have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
            have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
            have h33 : y5 = 1 := by linear_combination (ey5a c0) + ey1
            have h34 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 0 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = 0 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u1 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u1 := by linear_combination ey10 - h37
            have h39 : x40 = 0 := by linear_combination (ex40b c4) + ex10
            have h40 : x41 = 0 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 1 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = u1 := by linear_combination ex43 + (x42)*h29 + (u1)*h41
            have h43 : x44 = u1 := by linear_combination ex44 + h40 + h42
            have h44 : (0:ℝ) ≤ 0 := by norm_num
            have h45 : y10 ≤ x44 := by linear_combination h44 + h38 - h43
            exact h45
      · rcases lt_or_ge x10 x33 with c3 | c3
        · rcases lt_or_ge x10 x39 with c4 | c4
          · have h12 : x20 = 0 := by linear_combination (ex20b c2) + ex10
            have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 1 := by linear_combination (ex27a c1) + ex6
            have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u1 := by linear_combination ex32 - h21
            have h23 : x33 = -u1 - u2 := by linear_combination ex33 + h16 - h22
            have h24 : (0:ℝ) < -u1 - u2 := by linear_combination c3 - ex10 + h23
            have h25 : x34 = 1 := by linear_combination (ex34a c3) + ex6
            have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
            have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
            have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
            have h30 : x39 = s1 + u2 := by linear_combination ex39 - h29
            have h31 : (0:ℝ) < s1 + u2 := by linear_combination c4 - ex10 + h30
            have h33 : y5 = 1 := by linear_combination (ey5a c0) + ey1
            have h34 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 0 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = 0 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u1 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u1 := by linear_combination ey10 - h37
            have h39 : x40 = 1 := by linear_combination (ex40a c4) + ex6
            have h40 : x41 = s1 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 0 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u2)*h41
            have h43 : x44 = s1 := by linear_combination ex44 + h40 + h42
            have h44 : (0:ℝ) ≤ s1 - u1 := by linear_combination h24 + h31
            have h45 : y10 ≤ x44 := by linear_combination h44 + h38 - h43
            exact h45
          · have h12 : x20 = 0 := by linear_combination (ex20b c2) + ex10
            have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 1 := by linear_combination (ex27a c1) + ex6
            have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u1 := by linear_combination ex32 - h21
            have h23 : x33 = -u1 - u2 := by linear_combination ex33 + h16 - h22
            have h24 : (0:ℝ) < -u1 - u2 := by linear_combination c3 - ex10 + h23
            have h25 : x34 = 1 := by linear_combination (ex34a c3) + ex6
            have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
            have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
            have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
            have h33 : y5 = 1 := by linear_combination (ey5a c0) + ey1
            have h34 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 0 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = 0 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u1 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u1 := by linear_combination ey10 - h37
            have h39 : x40 = 0 := by linear_combination (ex40b c4) + ex10
            have h40 : x41 = 0 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 1 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = -u2 := by linear_combination ex43 + (x42)*h29 + (-u2)*h41
            have h43 : x44 = -u2 := by linear_combination ex44 + h40 + h42
            have h44 : y10 ≤ x44 := by linear_combination h24.le + h38 - h43
            exact h44
        · rcases lt_or_ge x10 x39 with c4 | c4
          · have h12 : x20 = 0 := by linear_combination (ex20b c2) + ex10
            have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 1 := by linear_combination (ex27a c1) + ex6
            have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u1 := by linear_combination ex32 - h21
            have h25 : x34 = 0 := by linear_combination (ex34b c3) + ex10
            have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
            have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
            have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
            have h30 : x39 = s1 - u1 := by linear_combination ex39 - h29
            have h31 : (0:ℝ) < s1 - u1 := by linear_combination c4 - ex10 + h30
            have h33 : y5 = 1 := by linear_combination (ey5a c0) + ey1
            have h34 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 0 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = 0 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u1 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u1 := by linear_combination ey10 - h37
            have h39 : x40 = 1 := by linear_combination (ex40a c4) + ex6
            have h40 : x41 = s1 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 0 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u1)*h41
            have h43 : x44 = s1 := by linear_combination ex44 + h40 + h42
            have h44 : y10 ≤ x44 := by linear_combination h31.le + h38 - h43
            exact h44
          · have h12 : x20 = 0 := by linear_combination (ex20b c2) + ex10
            have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 1 := by linear_combination (ex27a c1) + ex6
            have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u1 := by linear_combination ex32 - h21
            have h25 : x34 = 0 := by linear_combination (ex34b c3) + ex10
            have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
            have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
            have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
            have h33 : y5 = 1 := by linear_combination (ey5a c0) + ey1
            have h34 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 0 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = 0 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u1 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u1 := by linear_combination ey10 - h37
            have h39 : x40 = 0 := by linear_combination (ex40b c4) + ex10
            have h40 : x41 = 0 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 1 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = u1 := by linear_combination ex43 + (x42)*h29 + (u1)*h41
            have h43 : x44 = u1 := by linear_combination ex44 + h40 + h42
            have h44 : (0:ℝ) ≤ 0 := by norm_num
            have h45 : y10 ≤ x44 := by linear_combination h44 + h38 - h43
            exact h45
    · have h9 : x26 = -u1 + u3 := by linear_combination ex26 + ex17 - ex25
      have h10 : (0:ℝ) ≤ u1 - u3 := by linear_combination c1 - h9 + ex10
      have h27 : y3 = -u1 + u3 := by linear_combination ey3 + ey0 - ey2
      have h28 : (0:ℝ) < -u1 + u3 := by linear_combination c0 - ey4 + h27
      exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h28)).elim
  · rcases lt_or_ge x10 x26 with c1 | c1
    · have h9 : x26 = -u1 + u3 := by linear_combination ex26 + ex17 - ex25
      have h10 : (0:ℝ) < -u1 + u3 := by linear_combination c1 - ex10 + h9
      have h27 : y3 = -u1 + u3 := by linear_combination ey3 + ey0 - ey2
      have h28 : (0:ℝ) ≤ u1 - u3 := by linear_combination c0 - h27 + ey4
      exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h28)).elim
    · rcases lt_or_ge x10 x19 with c2 | c2
      · rcases lt_or_ge x10 x33 with c3 | c3
        · rcases lt_or_ge x10 x39 with c4 | c4
          · have h0 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h10 : x26 = -u1 + u3 := by linear_combination ex26 + ex17 - ex25
            have h11 : (0:ℝ) ≤ u1 - u3 := by linear_combination c1 - h10 + ex10
            have h12 : x20 = 1 := by linear_combination (ex20a c2) + ex6
            have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 0 := by linear_combination (ex27b c1) + ex10
            have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u3 := by linear_combination ex32 - h21
            have h23 : x33 = -u1 - u3 := by linear_combination ex33 + h16 - h22
            have h24 : (0:ℝ) < -u1 - u3 := by linear_combination c3 - ex10 + h23
            have h25 : x34 = 1 := by linear_combination (ex34a c3) + ex6
            have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
            have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
            have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
            have h33 : y5 = 0 := by linear_combination (ey5b c0) + ey4
            have h34 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 1 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = -u3 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u3 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u3 := by linear_combination ey10 - h37
            have h39 : x40 = 1 := by linear_combination (ex40a c4) + ex6
            have h40 : x41 = s1 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 0 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u1)*h41
            have h43 : x44 = s1 := by linear_combination ex44 + h40 + h42
            have h44 : (0:ℝ) ≤ s1 - u3 := by linear_combination h0 + 1/2*h11 + 1/2*h24
            have h45 : y10 ≤ x44 := by linear_combination h44 + h38 - h43
            exact h45
          · have h12 : x20 = 1 := by linear_combination (ex20a c2) + ex6
            have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 0 := by linear_combination (ex27b c1) + ex10
            have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u3 := by linear_combination ex32 - h21
            have h23 : x33 = -u1 - u3 := by linear_combination ex33 + h16 - h22
            have h24 : (0:ℝ) < -u1 - u3 := by linear_combination c3 - ex10 + h23
            have h25 : x34 = 1 := by linear_combination (ex34a c3) + ex6
            have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
            have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
            have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
            have h33 : y5 = 0 := by linear_combination (ey5b c0) + ey4
            have h34 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 1 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = -u3 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u3 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u3 := by linear_combination ey10 - h37
            have h39 : x40 = 0 := by linear_combination (ex40b c4) + ex10
            have h40 : x41 = 0 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 1 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = -u1 := by linear_combination ex43 + (x42)*h29 + (-u1)*h41
            have h43 : x44 = -u1 := by linear_combination ex44 + h40 + h42
            have h44 : y10 ≤ x44 := by linear_combination h24.le + h38 - h43
            exact h44
        · rcases lt_or_ge x10 x39 with c4 | c4
          · have h12 : x20 = 1 := by linear_combination (ex20a c2) + ex6
            have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 0 := by linear_combination (ex27b c1) + ex10
            have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u3 := by linear_combination ex32 - h21
            have h25 : x34 = 0 := by linear_combination (ex34b c3) + ex10
            have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
            have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
            have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
            have h30 : x39 = s1 - u3 := by linear_combination ex39 - h29
            have h31 : (0:ℝ) < s1 - u3 := by linear_combination c4 - ex10 + h30
            have h33 : y5 = 0 := by linear_combination (ey5b c0) + ey4
            have h34 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 1 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = -u3 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u3 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u3 := by linear_combination ey10 - h37
            have h39 : x40 = 1 := by linear_combination (ex40a c4) + ex6
            have h40 : x41 = s1 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 0 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u3)*h41
            have h43 : x44 = s1 := by linear_combination ex44 + h40 + h42
            have h44 : y10 ≤ x44 := by linear_combination h31.le + h38 - h43
            exact h44
          · have h12 : x20 = 1 := by linear_combination (ex20a c2) + ex6
            have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 0 := by linear_combination (ex27b c1) + ex10
            have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u3 := by linear_combination ex32 - h21
            have h25 : x34 = 0 := by linear_combination (ex34b c3) + ex10
            have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
            have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
            have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
            have h33 : y5 = 0 := by linear_combination (ey5b c0) + ey4
            have h34 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 1 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = -u3 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u3 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u3 := by linear_combination ey10 - h37
            have h39 : x40 = 0 := by linear_combination (ex40b c4) + ex10
            have h40 : x41 = 0 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 1 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = u3 := by linear_combination ex43 + (x42)*h29 + (u3)*h41
            have h43 : x44 = u3 := by linear_combination ex44 + h40 + h42
            have h44 : (0:ℝ) ≤ 0 := by norm_num
            have h45 : y10 ≤ x44 := by linear_combination h44 + h38 - h43
            exact h45
      · rcases lt_or_ge x10 x33 with c3 | c3
        · rcases lt_or_ge x10 x39 with c4 | c4
          · have h12 : x20 = 0 := by linear_combination (ex20b c2) + ex10
            have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 0 := by linear_combination (ex27b c1) + ex10
            have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u3 := by linear_combination ex32 - h21
            have h23 : x33 = -u2 - u3 := by linear_combination ex33 + h16 - h22
            have h24 : (0:ℝ) < -u2 - u3 := by linear_combination c3 - ex10 + h23
            have h25 : x34 = 1 := by linear_combination (ex34a c3) + ex6
            have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
            have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
            have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
            have h30 : x39 = s1 + u2 := by linear_combination ex39 - h29
            have h31 : (0:ℝ) < s1 + u2 := by linear_combination c4 - ex10 + h30
            have h33 : y5 = 0 := by linear_combination (ey5b c0) + ey4
            have h34 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 1 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = -u3 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u3 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u3 := by linear_combination ey10 - h37
            have h39 : x40 = 1 := by linear_combination (ex40a c4) + ex6
            have h40 : x41 = s1 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 0 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u2)*h41
            have h43 : x44 = s1 := by linear_combination ex44 + h40 + h42
            have h44 : (0:ℝ) ≤ s1 - u3 := by linear_combination h24 + h31
            have h45 : y10 ≤ x44 := by linear_combination h44 + h38 - h43
            exact h45
          · have h12 : x20 = 0 := by linear_combination (ex20b c2) + ex10
            have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 0 := by linear_combination (ex27b c1) + ex10
            have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u3 := by linear_combination ex32 - h21
            have h23 : x33 = -u2 - u3 := by linear_combination ex33 + h16 - h22
            have h24 : (0:ℝ) < -u2 - u3 := by linear_combination c3 - ex10 + h23
            have h25 : x34 = 1 := by linear_combination (ex34a c3) + ex6
            have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
            have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
            have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
            have h33 : y5 = 0 := by linear_combination (ey5b c0) + ey4
            have h34 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 1 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = -u3 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u3 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u3 := by linear_combination ey10 - h37
            have h39 : x40 = 0 := by linear_combination (ex40b c4) + ex10
            have h40 : x41 = 0 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 1 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = -u2 := by linear_combination ex43 + (x42)*h29 + (-u2)*h41
            have h43 : x44 = -u2 := by linear_combination ex44 + h40 + h42
            have h44 : y10 ≤ x44 := by linear_combination h24.le + h38 - h43
            exact h44
        · rcases lt_or_ge x10 x39 with c4 | c4
          · have h12 : x20 = 0 := by linear_combination (ex20b c2) + ex10
            have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 0 := by linear_combination (ex27b c1) + ex10
            have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u3 := by linear_combination ex32 - h21
            have h25 : x34 = 0 := by linear_combination (ex34b c3) + ex10
            have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
            have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
            have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
            have h30 : x39 = s1 - u3 := by linear_combination ex39 - h29
            have h31 : (0:ℝ) < s1 - u3 := by linear_combination c4 - ex10 + h30
            have h33 : y5 = 0 := by linear_combination (ey5b c0) + ey4
            have h34 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 1 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = -u3 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u3 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u3 := by linear_combination ey10 - h37
            have h39 : x40 = 1 := by linear_combination (ex40a c4) + ex6
            have h40 : x41 = s1 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 0 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u3)*h41
            have h43 : x44 = s1 := by linear_combination ex44 + h40 + h42
            have h44 : y10 ≤ x44 := by linear_combination h31.le + h38 - h43
            exact h44
          · have h12 : x20 = 0 := by linear_combination (ex20b c2) + ex10
            have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
            have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
            have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
            have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
            have h17 : x27 = 0 := by linear_combination (ex27b c1) + ex10
            have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
            have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
            have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
            have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
            have h22 : x32 = u3 := by linear_combination ex32 - h21
            have h25 : x34 = 0 := by linear_combination (ex34b c3) + ex10
            have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
            have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
            have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
            have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
            have h33 : y5 = 0 := by linear_combination (ey5b c0) + ey4
            have h34 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h33
            have h35 : y7 = 1 := by linear_combination ey7 + ey1 - h33
            have h36 : y8 = -u3 := by linear_combination ey8 + (y7)*ey2 + (-u3)*h35
            have h37 : y9 = -u3 := by linear_combination ey9 + h34 + h36
            have h38 : y10 = u3 := by linear_combination ey10 - h37
            have h39 : x40 = 0 := by linear_combination (ex40b c4) + ex10
            have h40 : x41 = 0 := by linear_combination ex41 + (s1)*h39
            have h41 : x42 = 1 := by linear_combination ex42 + ex6 - h39
            have h42 : x43 = u3 := by linear_combination ex43 + (x42)*h29 + (u3)*h41
            have h43 : x44 = u3 := by linear_combination ex44 + h40 + h42
            have h44 : (0:ℝ) ≤ 0 := by norm_num
            have h45 : y10 ≤ x44 := by linear_combination h44 + h38 - h43
            exact h45

/-- impulse and upper slack cannot both exceed the ceiling -/
def Fact8 (s u n : Nat → ℝ) : Prop := (-(((-(u 1)) * (if (0:ℝ) < ((-(u 1)) - (-(u 3))) then (1:ℝ) else (0:ℝ))) + ((-(u 3)) * ((1:ℝ) - (if (0:ℝ) < ((-(u 1)) - (-(u 3))) then (1:ℝ) else (0:ℝ)))))) ≤ (n 1)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 3 5 rfl rfl)]
  exact core8 (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 10) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) _ (1:ℝ) _ _ (0:ℝ) (if (0:ℝ) < ((-(g.valR s u 3)) - (-(g.valR s u 5))) then (1:ℝ) else (0:ℝ)) _ _ _ _ _ (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 11 17 (.una .neg 3) rfl rfl) (Graph.row wf s u 12 18 (.una .neg 4) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 21 (.bin .mul 17 20) rfl rfl) (Graph.row wf s u 16 22 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 17 23 (.bin .mul 18 22) rfl rfl) (Graph.row wf s u 18 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 19 25 (.una .neg 5) rfl rfl) (Graph.row wf s u 20 26 (.bin .sub 17 25) rfl rfl) (fun h => ite_yes (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 22 28 (.bin .mul 17 27) rfl rfl) (Graph.row wf s u 23 29 (.bin .sub 6 27) rfl rfl) (Graph.row wf s u 24 30 (.bin .mul 25 29) rfl rfl) (Graph.row wf s u 25 31 (.bin .add 28 30) rfl rfl) (Graph.row wf s u 26 32 (.una .neg 31) rfl rfl) (Graph.row wf s u 27 33 (.bin .sub 24 32) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 35 (.bin .mul 24 34) rfl rfl) (Graph.row wf s u 30 36 (.bin .sub 6 34) rfl rfl) (Graph.row wf s u 31 37 (.bin .mul 32 36) rfl rfl) (Graph.row wf s u 32 38 (.bin .add 35 37) rfl rfl) (Graph.row wf s u 33 39 (.bin .sub 1 38) rfl rfl) (fun h => ite_yes (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 35 41 (.bin .mul 1 40) rfl rfl) (Graph.row wf s u 36 42 (.bin .sub 6 40) rfl rfl) (Graph.row wf s u 37 43 (.bin .mul 38 42) rfl rfl) (Graph.row wf s u 38 44 (.bin .add 41 43) rfl rfl) (h.get 2 ⟨.ge, 1, 10⟩ rfl) rfl (by norm_num) rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl rfl

theorem core9 (u1 u2 u3 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 : ℝ)
    (ey0 : y0 = (-u1))
    (ey1 : y1 = (-u2))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5a : y3 < y2 → y5 = y4)
    (ey5b : y2 ≤ y3 → y5 = y3)
    (ey6 : y6 = (y0 * y5))
    (ey7 : y7 = (y4 - y5))
    (ey8 : y8 = (y1 * y7))
    (ey9 : y9 = (y6 + y8))
    (ey10 : y10 = (-y9))
    (ey11 : y11 = (-u3))
    (ey12 : y12 = (y0 - y11))
    (ey13a : y3 < y12 → y13 = y4)
    (ey13b : y12 ≤ y3 → y13 = y3)
    (ey14 : y14 = (y0 * y13))
    (ey15 : y15 = (y4 - y13))
    (ey16 : y16 = (y11 * y15))
    (ey17 : y17 = (y14 + y16))
    (ey18 : y18 = (-y17))
    (ey19 : y19 = (u2 - u3))
    (ey20 : y20 = (max y19 y3))
    (ey21 : y21 = (y18 + y20))
    : y10 ≤ y21 := by
  rcases lt_or_ge y19 y3 with c0 | c0
  · rcases lt_or_ge y3 y12 with c1 | c1
    · rcases lt_or_ge y3 y2 with c2 | c2
      · have h11 : y5 = 1 := by linear_combination (ey5a c2) + ey4
        have h12 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h11
        have h13 : y7 = 0 := by linear_combination ey7 + ey4 - h11
        have h14 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h13
        have h15 : y9 = -u1 := by linear_combination ey9 + h12 + h14
        have h16 : y10 = u1 := by linear_combination ey10 - h15
        have h17 : y13 = 1 := by linear_combination (ey13a c1) + ey4
        have h18 : y14 = -u1 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h17
        have h19 : y15 = 0 := by linear_combination ey15 + ey4 - h17
        have h20 : y16 = 0 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h19
        have h21 : y17 = -u1 := by linear_combination ey17 + h18 + h20
        have h22 : y18 = u1 := by linear_combination ey18 - h21
        have h23 : y20 = 0 := by linear_combination (max_no ey20 c0.le) + ey3
        have h24 : y21 = u1 := by linear_combination ey21 + h22 + h23
        have h25 : (0:ℝ) ≤ 0 := by norm_num
        have h26 : y10 ≤ y21 := by linear_combination h25 + h16 - h24
        exact h26
      · have h6 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
        have h7 : (0:ℝ) ≤ u1 - u2 := by linear_combination c2 - h6 + ey3
        have h11 : y5 = 0 := by linear_combination (ey5b c2) + ey3
        have h12 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h11
        have h13 : y7 = 1 := by linear_combination ey7 + ey4 - h11
        have h14 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h13
        have h15 : y9 = -u2 := by linear_combination ey9 + h12 + h14
        have h16 : y10 = u2 := by linear_combination ey10 - h15
        have h17 : y13 = 1 := by linear_combination (ey13a c1) + ey4
        have h18 : y14 = -u1 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h17
        have h19 : y15 = 0 := by linear_combination ey15 + ey4 - h17
        have h20 : y16 = 0 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h19
        have h21 : y17 = -u1 := by linear_combination ey17 + h18 + h20
        have h22 : y18 = u1 := by linear_combination ey18 - h21
        have h23 : y20 = 0 := by linear_combination (max_no ey20 c0.le) + ey3
        have h24 : y21 = u1 := by linear_combination ey21 + h22 + h23
        have h25 : y10 ≤ y21 := by linear_combination h7 + h16 - h24
        exact h25
    · rcases lt_or_ge y3 y2 with c2 | c2
      · have h6 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
        have h7 : (0:ℝ) < -u1 + u2 := by linear_combination c2 - ey3 + h6
        have h8 : y12 = -u1 + u3 := by linear_combination ey12 + ey0 - ey11
        have h9 : (0:ℝ) ≤ u1 - u3 := by linear_combination c1 - h8 + ey3
        have h10 : (0:ℝ) < -u2 + u3 := by linear_combination c0 - ey19 + ey3
        exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h7 + 1/2*h9 + 1/2*h10)).elim
      · have h10 : (0:ℝ) < -u2 + u3 := by linear_combination c0 - ey19 + ey3
        have h11 : y5 = 0 := by linear_combination (ey5b c2) + ey3
        have h12 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h11
        have h13 : y7 = 1 := by linear_combination ey7 + ey4 - h11
        have h14 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h13
        have h15 : y9 = -u2 := by linear_combination ey9 + h12 + h14
        have h16 : y10 = u2 := by linear_combination ey10 - h15
        have h17 : y13 = 0 := by linear_combination (ey13b c1) + ey3
        have h18 : y14 = 0 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h17
        have h19 : y15 = 1 := by linear_combination ey15 + ey4 - h17
        have h20 : y16 = -u3 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h19
        have h21 : y17 = -u3 := by linear_combination ey17 + h18 + h20
        have h22 : y18 = u3 := by linear_combination ey18 - h21
        have h23 : y20 = 0 := by linear_combination (max_no ey20 c0.le) + ey3
        have h24 : y21 = u3 := by linear_combination ey21 + h22 + h23
        have h25 : y10 ≤ y21 := by linear_combination h10.le + h16 - h24
        exact h25
  · rcases lt_or_ge y3 y12 with c1 | c1
    · rcases lt_or_ge y3 y2 with c2 | c2
      · have h10 : (0:ℝ) ≤ u2 - u3 := by linear_combination c0 - ey3 + ey19
        have h11 : y5 = 1 := by linear_combination (ey5a c2) + ey4
        have h12 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h11
        have h13 : y7 = 0 := by linear_combination ey7 + ey4 - h11
        have h14 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h13
        have h15 : y9 = -u1 := by linear_combination ey9 + h12 + h14
        have h16 : y10 = u1 := by linear_combination ey10 - h15
        have h17 : y13 = 1 := by linear_combination (ey13a c1) + ey4
        have h18 : y14 = -u1 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h17
        have h19 : y15 = 0 := by linear_combination ey15 + ey4 - h17
        have h20 : y16 = 0 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h19
        have h21 : y17 = -u1 := by linear_combination ey17 + h18 + h20
        have h22 : y18 = u1 := by linear_combination ey18 - h21
        have h23 : y20 = u2 - u3 := by linear_combination (max_yes ey20 c0) + ey19
        have h24 : y21 = u1 + u2 - u3 := by linear_combination ey21 + h22 + h23
        have h25 : y10 ≤ y21 := by linear_combination h10 + h16 - h24
        exact h25
      · have h6 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
        have h7 : (0:ℝ) ≤ u1 - u2 := by linear_combination c2 - h6 + ey3
        have h8 : y12 = -u1 + u3 := by linear_combination ey12 + ey0 - ey11
        have h9 : (0:ℝ) < -u1 + u3 := by linear_combination c1 - ey3 + h8
        have h10 : (0:ℝ) ≤ u2 - u3 := by linear_combination c0 - ey3 + ey19
        exact (lt_irrefl (0:ℝ) (by linear_combination h7 + h9 + h10)).elim
    · rcases lt_or_ge y3 y2 with c2 | c2
      · have h6 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
        have h7 : (0:ℝ) < -u1 + u2 := by linear_combination c2 - ey3 + h6
        have h11 : y5 = 1 := by linear_combination (ey5a c2) + ey4
        have h12 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h11
        have h13 : y7 = 0 := by linear_combination ey7 + ey4 - h11
        have h14 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h13
        have h15 : y9 = -u1 := by linear_combination ey9 + h12 + h14
        have h16 : y10 = u1 := by linear_combination ey10 - h15
        have h17 : y13 = 0 := by linear_combination (ey13b c1) + ey3
        have h18 : y14 = 0 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h17
        have h19 : y15 = 1 := by linear_combination ey15 + ey4 - h17
        have h20 : y16 = -u3 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h19
        have h21 : y17 = -u3 := by linear_combination ey17 + h18 + h20
        have h22 : y18 = u3 := by linear_combination ey18 - h21
        have h23 : y20 = u2 - u3 := by linear_combination (max_yes ey20 c0) + ey19
        have h24 : y21 = u2 := by linear_combination ey21 + h22 + h23
        have h25 : y10 ≤ y21 := by linear_combination h7.le + h16 - h24
        exact h25
      · have h11 : y5 = 0 := by linear_combination (ey5b c2) + ey3
        have h12 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h11
        have h13 : y7 = 1 := by linear_combination ey7 + ey4 - h11
        have h14 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h13
        have h15 : y9 = -u2 := by linear_combination ey9 + h12 + h14
        have h16 : y10 = u2 := by linear_combination ey10 - h15
        have h17 : y13 = 0 := by linear_combination (ey13b c1) + ey3
        have h18 : y14 = 0 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h17
        have h19 : y15 = 1 := by linear_combination ey15 + ey4 - h17
        have h20 : y16 = -u3 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h19
        have h21 : y17 = -u3 := by linear_combination ey17 + h18 + h20
        have h22 : y18 = u3 := by linear_combination ey18 - h21
        have h23 : y20 = u2 - u3 := by linear_combination (max_yes ey20 c0) + ey19
        have h24 : y21 = u2 := by linear_combination ey21 + h22 + h23
        have h25 : (0:ℝ) ≤ 0 := by norm_num
        have h26 : y10 ≤ y21 := by linear_combination h25 + h16 - h24
        exact h26

/-- clipping cannot increase endpoint reversal -/
def Fact9 (s u n : Nat → ℝ) : Prop := (-(((-(u 1)) * (if (0:ℝ) < ((-(u 1)) - (-(u 2))) then (1:ℝ) else (0:ℝ))) + ((-(u 2)) * ((1:ℝ) - (if (0:ℝ) < ((-(u 1)) - (-(u 2))) then (1:ℝ) else (0:ℝ)))))) ≤ ((-(((-(u 1)) * (if (0:ℝ) < ((-(u 1)) - (-(u 3))) then (1:ℝ) else (0:ℝ))) + ((-(u 3)) * ((1:ℝ) - (if (0:ℝ) < ((-(u 1)) - (-(u 3))) then (1:ℝ) else (0:ℝ)))))) + (max ((u 2) - (u 3)) (0:ℝ)))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.input wf s u 3 5 rfl rfl)]
  exact core9 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) _ _ _ (0:ℝ) (1:ℝ) (if (0:ℝ) < ((-(g.valR s u 3)) - (-(g.valR s u 4))) then (1:ℝ) else (0:ℝ)) _ _ _ _ _ _ _ (if (0:ℝ) < ((-(g.valR s u 3)) - (-(g.valR s u 5))) then (1:ℝ) else (0:ℝ)) _ _ _ _ _ _ _ _ rfl rfl rfl (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl rfl rfl rfl (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core10 (s1 u1 u2 u3 x6 x10 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (-u1))
    (ex18 : x18 = (-u2))
    (ex19 : x19 = (x17 - x18))
    (ex20a : x10 < x19 → x20 = x6)
    (ex20b : x19 ≤ x10 → x20 = x10)
    (ex21 : x21 = (x17 * x20))
    (ex22 : x22 = (x6 - x20))
    (ex23 : x23 = (x18 * x22))
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = (-u3))
    (ex26 : x26 = (x17 - x25))
    (ex27a : x10 < x26 → x27 = x6)
    (ex27b : x26 ≤ x10 → x27 = x10)
    (ex28 : x28 = (x17 * x27))
    (ex29 : x29 = (x6 - x27))
    (ex30 : x30 = (x25 * x29))
    (ex31 : x31 = (x28 + x30))
    (ex32 : x32 = (-x31))
    (ex33 : x33 = (x24 - x32))
    (ex34a : x10 < x33 → x34 = x6)
    (ex34b : x33 ≤ x10 → x34 = x10)
    (ex35 : x35 = (x24 * x34))
    (ex36 : x36 = (x6 - x34))
    (ex37 : x37 = (x32 * x36))
    (ex38 : x38 = (x35 + x37))
    (ex39 : x39 = (s1 - x38))
    (ex40a : x10 < x39 → x40 = x6)
    (ex40b : x39 ≤ x10 → x40 = x10)
    (ex41 : x41 = (s1 * x40))
    (ex42 : x42 = (x6 - x40))
    (ex43 : x43 = (x38 * x42))
    (ex44 : x44 = (x41 + x43))
    (g2 : x10 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (-u1))
    (ey1 : y1 = (-u2))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5a : y3 < y2 → y5 = y4)
    (ey5b : y2 ≤ y3 → y5 = y3)
    (ey6 : y6 = (y0 * y5))
    (ey7 : y7 = (y4 - y5))
    (ey8 : y8 = (y1 * y7))
    (ey9 : y9 = (y6 + y8))
    (ey10 : y10 = (-y9))
    (ey11 : y11 = (u2 - u3))
    (ey12 : y12 = (max y11 y3))
    (ey13 : y13 = (x44 + y12))
    : y10 ≤ y13 := by
  rcases lt_or_ge y11 y3 with c0 | c0
  · rcases lt_or_ge y3 y2 with c1 | c1
    · rcases lt_or_ge x10 x26 with c2 | c2
      · rcases lt_or_ge x10 x19 with c3 | c3
        · rcases lt_or_ge x10 x33 with c4 | c4
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h0 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
              have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h23 : x33 = -2*u1 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -2*u1 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u1)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = s1 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) < -u1 := by linear_combination 1/2*h24
              have h48 : (0:ℝ) ≤ s1 - u1 := by linear_combination h0 + h47
              have h49 : y10 ≤ y13 := by linear_combination h48 + h39 - h46
              exact h49
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h23 : x33 = -2*u1 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -2*u1 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = -u1 := by linear_combination ex43 + (x42)*h29 + (-u1)*h42
              have h44 : x44 = -u1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = -u1 := by linear_combination ey13 + h44 + h45
              have h47 : y10 ≤ y13 := by linear_combination h24.le + h39 - h46
              exact h47
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
              have h30 : x39 = s1 - u1 := by linear_combination ex39 - h29
              have h31 : (0:ℝ) < s1 - u1 := by linear_combination c5 - ex10 + h30
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u1)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = s1 := by linear_combination ey13 + h44 + h45
              have h47 : y10 ≤ y13 := by linear_combination h31.le + h39 - h46
              exact h47
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = u1 := by linear_combination ex43 + (x42)*h29 + (u1)*h42
              have h44 : x44 = u1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = u1 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ 0 := by norm_num
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48
        · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
          have h9 : (0:ℝ) ≤ u1 - u2 := by linear_combination c3 - h8 + ex10
          have h29 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
          have h30 : (0:ℝ) < -u1 + u2 := by linear_combination c1 - ey3 + h29
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h30)).elim
      · have h9 : x26 = -u1 + u3 := by linear_combination ex26 + ex17 - ex25
        have h10 : (0:ℝ) ≤ u1 - u3 := by linear_combination c2 - h9 + ex10
        have h27 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
        have h28 : (0:ℝ) < -u1 + u2 := by linear_combination c1 - ey3 + h27
        have h29 : (0:ℝ) < -u2 + u3 := by linear_combination c0 - ey11 + ey3
        exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h10 + 1/2*h28 + 1/2*h29)).elim
    · rcases lt_or_ge x10 x26 with c2 | c2
      · rcases lt_or_ge x10 x19 with c3 | c3
        · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
          have h9 : (0:ℝ) < -u1 + u2 := by linear_combination c3 - ex10 + h8
          have h29 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
          have h30 : (0:ℝ) ≤ u1 - u2 := by linear_combination c1 - h29 + ey3
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h30)).elim
        · rcases lt_or_ge x10 x33 with c4 | c4
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h0 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
              have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
              have h9 : (0:ℝ) ≤ u1 - u2 := by linear_combination c3 - h8 + ex10
              have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h23 : x33 = -u1 - u2 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -u1 - u2 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u2)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = s1 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ s1 - u2 := by linear_combination h0 + 1/2*h9 + 1/2*h24
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48
            · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
              have h9 : (0:ℝ) ≤ u1 - u2 := by linear_combination c3 - h8 + ex10
              have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h23 : x33 = -u1 - u2 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -u1 - u2 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = -u2 := by linear_combination ex43 + (x42)*h29 + (-u2)*h42
              have h44 : x44 = -u2 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = -u2 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ -2*u2 := by linear_combination h9 + h24
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
              have h9 : (0:ℝ) ≤ u1 - u2 := by linear_combination c3 - h8 + ex10
              have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
              have h30 : x39 = s1 - u1 := by linear_combination ex39 - h29
              have h31 : (0:ℝ) < s1 - u1 := by linear_combination c5 - ex10 + h30
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u1)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = s1 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ s1 - u2 := by linear_combination h9 + h31
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48
            · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
              have h9 : (0:ℝ) ≤ u1 - u2 := by linear_combination c3 - h8 + ex10
              have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = u1 := by linear_combination ex43 + (x42)*h29 + (u1)*h42
              have h44 : x44 = u1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = u1 := by linear_combination ey13 + h44 + h45
              have h47 : y10 ≤ y13 := by linear_combination h9 + h39 - h46
              exact h47
      · rcases lt_or_ge x10 x19 with c3 | c3
        · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
          have h9 : (0:ℝ) < -u1 + u2 := by linear_combination c3 - ex10 + h8
          have h10 : x26 = -u1 + u3 := by linear_combination ex26 + ex17 - ex25
          have h11 : (0:ℝ) ≤ u1 - u3 := by linear_combination c2 - h10 + ex10
          have h32 : (0:ℝ) < -u2 + u3 := by linear_combination c0 - ey11 + ey3
          exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h9 + 1/2*h11 + 1/2*h32)).elim
        · rcases lt_or_ge x10 x33 with c4 | c4
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h0 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
              have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h23 : x33 = -u2 - u3 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -u2 - u3 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
              have h33 : (0:ℝ) < -u2 + u3 := by linear_combination c0 - ey11 + ey3
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u2)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = s1 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ s1 - u2 := by linear_combination h0 + 1/2*h24 + 1/2*h33
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h23 : x33 = -u2 - u3 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -u2 - u3 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
              have h33 : (0:ℝ) < -u2 + u3 := by linear_combination c0 - ey11 + ey3
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = -u2 := by linear_combination ex43 + (x42)*h29 + (-u2)*h42
              have h44 : x44 = -u2 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = -u2 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ -2*u2 := by linear_combination h24 + h33
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
              have h30 : x39 = s1 - u3 := by linear_combination ex39 - h29
              have h31 : (0:ℝ) < s1 - u3 := by linear_combination c5 - ex10 + h30
              have h33 : (0:ℝ) < -u2 + u3 := by linear_combination c0 - ey11 + ey3
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u3)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = s1 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ s1 - u2 := by linear_combination h31 + h33
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
              have h33 : (0:ℝ) < -u2 + u3 := by linear_combination c0 - ey11 + ey3
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = u3 := by linear_combination ex43 + (x42)*h29 + (u3)*h42
              have h44 : x44 = u3 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = 0 := by linear_combination (max_no ey12 c0.le) + ey3
              have h46 : y13 = u3 := by linear_combination ey13 + h44 + h45
              have h47 : y10 ≤ y13 := by linear_combination h33.le + h39 - h46
              exact h47
  · rcases lt_or_ge y3 y2 with c1 | c1
    · rcases lt_or_ge x10 x26 with c2 | c2
      · rcases lt_or_ge x10 x19 with c3 | c3
        · rcases lt_or_ge x10 x33 with c4 | c4
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h0 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
              have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h23 : x33 = -2*u1 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -2*u1 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
              have h33 : (0:ℝ) ≤ u2 - u3 := by linear_combination c0 - ey3 + ey11
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u1)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = s1 + u2 - u3 := by linear_combination ey13 + h44 + h45
              have h48 : (0:ℝ) ≤ s1 - u1 + u2 - u3 := by linear_combination h0 + 1/2*h24 + h33
              have h49 : y10 ≤ y13 := by linear_combination h48 + h39 - h46
              exact h49
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h23 : x33 = -2*u1 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -2*u1 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
              have h33 : (0:ℝ) ≤ u2 - u3 := by linear_combination c0 - ey3 + ey11
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = -u1 := by linear_combination ex43 + (x42)*h29 + (-u1)*h42
              have h44 : x44 = -u1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = -u1 + u2 - u3 := by linear_combination ey13 + h44 + h45
              have h48 : (0:ℝ) ≤ -2*u1 + u2 - u3 := by linear_combination h24 + h33
              have h49 : y10 ≤ y13 := by linear_combination h48 + h39 - h46
              exact h49
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
              have h30 : x39 = s1 - u1 := by linear_combination ex39 - h29
              have h31 : (0:ℝ) < s1 - u1 := by linear_combination c5 - ex10 + h30
              have h33 : (0:ℝ) ≤ u2 - u3 := by linear_combination c0 - ey3 + ey11
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u1)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = s1 + u2 - u3 := by linear_combination ey13 + h44 + h45
              have h48 : (0:ℝ) ≤ s1 - u1 + u2 - u3 := by linear_combination h31 + h33
              have h49 : y10 ≤ y13 := by linear_combination h48 + h39 - h46
              exact h49
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
              have h33 : (0:ℝ) ≤ u2 - u3 := by linear_combination c0 - ey3 + ey11
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = u1 := by linear_combination ex43 + (x42)*h29 + (u1)*h42
              have h44 : x44 = u1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = u1 + u2 - u3 := by linear_combination ey13 + h44 + h45
              have h47 : y10 ≤ y13 := by linear_combination h33 + h39 - h46
              exact h47
        · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
          have h9 : (0:ℝ) ≤ u1 - u2 := by linear_combination c3 - h8 + ex10
          have h29 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
          have h30 : (0:ℝ) < -u1 + u2 := by linear_combination c1 - ey3 + h29
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h30)).elim
      · rcases lt_or_ge x10 x19 with c3 | c3
        · rcases lt_or_ge x10 x33 with c4 | c4
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h0 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
              have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
              have h9 : (0:ℝ) < -u1 + u2 := by linear_combination c3 - ex10 + h8
              have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h23 : x33 = -u1 - u3 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -u1 - u3 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
              have h33 : (0:ℝ) ≤ u2 - u3 := by linear_combination c0 - ey3 + ey11
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u1)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = s1 + u2 - u3 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ s1 - u1 + u2 - u3 := by linear_combination h0 + 1/2*h9 + 1/2*h24 + 1/2*h33
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48
            · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
              have h9 : (0:ℝ) < -u1 + u2 := by linear_combination c3 - ex10 + h8
              have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h23 : x33 = -u1 - u3 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -u1 - u3 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = -u1 := by linear_combination ex43 + (x42)*h29 + (-u1)*h42
              have h44 : x44 = -u1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = -u1 + u2 - u3 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ -2*u1 + u2 - u3 := by linear_combination h9 + h24
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
              have h9 : (0:ℝ) < -u1 + u2 := by linear_combination c3 - ex10 + h8
              have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
              have h30 : x39 = s1 - u3 := by linear_combination ex39 - h29
              have h31 : (0:ℝ) < s1 - u3 := by linear_combination c5 - ex10 + h30
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u3)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = s1 + u2 - u3 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ s1 - u1 + u2 - u3 := by linear_combination h9 + h31
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48
            · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
              have h9 : (0:ℝ) < -u1 + u2 := by linear_combination c3 - ex10 + h8
              have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
              have h34 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h35 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 0 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u1 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u1 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = u3 := by linear_combination ex43 + (x42)*h29 + (u3)*h42
              have h44 : x44 = u3 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = u2 := by linear_combination ey13 + h44 + h45
              have h47 : y10 ≤ y13 := by linear_combination h9.le + h39 - h46
              exact h47
        · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
          have h9 : (0:ℝ) ≤ u1 - u2 := by linear_combination c3 - h8 + ex10
          have h29 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
          have h30 : (0:ℝ) < -u1 + u2 := by linear_combination c1 - ey3 + h29
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h30)).elim
    · rcases lt_or_ge x10 x26 with c2 | c2
      · have h9 : x26 = -u1 + u3 := by linear_combination ex26 + ex17 - ex25
        have h10 : (0:ℝ) < -u1 + u3 := by linear_combination c2 - ex10 + h9
        have h27 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
        have h28 : (0:ℝ) ≤ u1 - u2 := by linear_combination c1 - h27 + ey3
        have h29 : (0:ℝ) ≤ u2 - u3 := by linear_combination c0 - ey3 + ey11
        exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h28 + h29)).elim
      · rcases lt_or_ge x10 x19 with c3 | c3
        · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
          have h9 : (0:ℝ) < -u1 + u2 := by linear_combination c3 - ex10 + h8
          have h29 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
          have h30 : (0:ℝ) ≤ u1 - u2 := by linear_combination c1 - h29 + ey3
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h30)).elim
        · rcases lt_or_ge x10 x33 with c4 | c4
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h0 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
              have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h23 : x33 = -u2 - u3 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -u2 - u3 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
              have h33 : (0:ℝ) ≤ u2 - u3 := by linear_combination c0 - ey3 + ey11
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u2)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = s1 + u2 - u3 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ s1 - u3 := by linear_combination h0 + 1/2*h24 + 1/2*h33
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h23 : x33 = -u2 - u3 := by linear_combination ex33 + h16 - h22
              have h24 : (0:ℝ) < -u2 - u3 := by linear_combination c4 - ex10 + h23
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = -u2 := by linear_combination ex43 + (x42)*h29 + (-u2)*h42
              have h44 : x44 = -u2 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = -u3 := by linear_combination ey13 + h44 + h45
              have h47 : y10 ≤ y13 := by linear_combination h24.le + h39 - h46
              exact h47
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
              have h30 : x39 = s1 - u3 := by linear_combination ex39 - h29
              have h31 : (0:ℝ) < s1 - u3 := by linear_combination c5 - ex10 + h30
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u3)*h42
              have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = s1 + u2 - u3 := by linear_combination ey13 + h44 + h45
              have h47 : y10 ≤ y13 := by linear_combination h31.le + h39 - h46
              exact h47
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
              have h34 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h35 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h34
              have h36 : y7 = 1 := by linear_combination ey7 + ey4 - h34
              have h37 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h36
              have h38 : y9 = -u2 := by linear_combination ey9 + h35 + h37
              have h39 : y10 = u2 := by linear_combination ey10 - h38
              have h40 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
              have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
              have h43 : x43 = u3 := by linear_combination ex43 + (x42)*h29 + (u3)*h42
              have h44 : x44 = u3 := by linear_combination ex44 + h41 + h43
              have h45 : y12 = u2 - u3 := by linear_combination (max_yes ey12 c0) + ey11
              have h46 : y13 = u2 := by linear_combination ey13 + h44 + h45
              have h47 : (0:ℝ) ≤ 0 := by norm_num
              have h48 : y10 ≤ y13 := by linear_combination h47 + h39 - h46
              exact h48

/-- the lower residual endpoint is covered above -/
def Fact10 (s u n : Nat → ℝ) : Prop := (-(((-(u 1)) * (if (0:ℝ) < ((-(u 1)) - (-(u 2))) then (1:ℝ) else (0:ℝ))) + ((-(u 2)) * ((1:ℝ) - (if (0:ℝ) < ((-(u 1)) - (-(u 2))) then (1:ℝ) else (0:ℝ)))))) ≤ ((n 1) + (max ((u 2) - (u 3)) (0:ℝ)))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.input wf s u 3 5 rfl rfl)]
  exact core10 (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 10) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) _ _ _ (0:ℝ) (1:ℝ) (if (0:ℝ) < ((-(g.valR s u 3)) - (-(g.valR s u 4))) then (1:ℝ) else (0:ℝ)) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 11 17 (.una .neg 3) rfl rfl) (Graph.row wf s u 12 18 (.una .neg 4) rfl rfl) (Graph.row wf s u 13 19 (.bin .sub 17 18) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 21 (.bin .mul 17 20) rfl rfl) (Graph.row wf s u 16 22 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 17 23 (.bin .mul 18 22) rfl rfl) (Graph.row wf s u 18 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 19 25 (.una .neg 5) rfl rfl) (Graph.row wf s u 20 26 (.bin .sub 17 25) rfl rfl) (fun h => ite_yes (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 22 28 (.bin .mul 17 27) rfl rfl) (Graph.row wf s u 23 29 (.bin .sub 6 27) rfl rfl) (Graph.row wf s u 24 30 (.bin .mul 25 29) rfl rfl) (Graph.row wf s u 25 31 (.bin .add 28 30) rfl rfl) (Graph.row wf s u 26 32 (.una .neg 31) rfl rfl) (Graph.row wf s u 27 33 (.bin .sub 24 32) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 35 (.bin .mul 24 34) rfl rfl) (Graph.row wf s u 30 36 (.bin .sub 6 34) rfl rfl) (Graph.row wf s u 31 37 (.bin .mul 32 36) rfl rfl) (Graph.row wf s u 32 38 (.bin .add 35 37) rfl rfl) (Graph.row wf s u 33 39 (.bin .sub 1 38) rfl rfl) (fun h => ite_yes (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 35 41 (.bin .mul 1 40) rfl rfl) (Graph.row wf s u 36 42 (.bin .sub 6 40) rfl rfl) (Graph.row wf s u 37 43 (.bin .mul 38 42) rfl rfl) (Graph.row wf s u 38 44 (.bin .add 41 43) rfl rfl) (h.get 2 ⟨.ge, 1, 10⟩ rfl) rfl rfl rfl (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core11 (s1 u1 u2 u3 x6 x10 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex17 : x17 = (-u1))
    (ex18 : x18 = (-u2))
    (ex19 : x19 = (x17 - x18))
    (ex20a : x10 < x19 → x20 = x6)
    (ex20b : x19 ≤ x10 → x20 = x10)
    (ex21 : x21 = (x17 * x20))
    (ex22 : x22 = (x6 - x20))
    (ex23 : x23 = (x18 * x22))
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = (-u3))
    (ex26 : x26 = (x17 - x25))
    (ex27a : x10 < x26 → x27 = x6)
    (ex27b : x26 ≤ x10 → x27 = x10)
    (ex28 : x28 = (x17 * x27))
    (ex29 : x29 = (x6 - x27))
    (ex30 : x30 = (x25 * x29))
    (ex31 : x31 = (x28 + x30))
    (ex32 : x32 = (-x31))
    (ex34a : x10 < x33 → x34 = x6)
    (ex34b : x33 ≤ x10 → x34 = x10)
    (ex35 : x35 = (x24 * x34))
    (ex36 : x36 = (x6 - x34))
    (ex37 : x37 = (x32 * x36))
    (ex38 : x38 = (x35 + x37))
    (ex40a : x10 < x39 → x40 = x6)
    (ex40b : x39 ≤ x10 → x40 = x10)
    (ex41 : x41 = (s1 * x40))
    (ex42 : x42 = (x6 - x40))
    (ex43 : x43 = (x38 * x42))
    (ex44 : x44 = (x41 + x43))
    (ey0 : y0 = (-u1))
    (ey1 : y1 = (-u2))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5a : y3 < y2 → y5 = y4)
    (ey5b : y2 ≤ y3 → y5 = y3)
    (ey6 : y6 = (y0 * y5))
    (ey7 : y7 = (y4 - y5))
    (ey8 : y8 = (y1 * y7))
    (ey9 : y9 = (y6 + y8))
    (ey10 : y10 = (-y9))
    (ey11 : y11 = (-u3))
    (ey12 : y12 = (y0 - y11))
    (ey13a : y3 < y12 → y13 = y4)
    (ey13b : y12 ≤ y3 → y13 = y3)
    (ey14 : y14 = (y0 * y13))
    (ey15 : y15 = (y4 - y13))
    (ey16 : y16 = (y11 * y15))
    (ey17 : y17 = (y14 + y16))
    (ey18 : y18 = (-y17))
    (ey19 : y19 = (x44 - s1))
    (ey20 : y20 = (x44 + y10))
    (ey21 : y21 = (y19 * y20))
    (ey22 : y22 = (x44 - y18))
    (ey23 : y23 = (y21 * y22))
    : y23 = y3 := by
  rcases lt_or_ge y3 y12 with c0 | c0
  · rcases lt_or_ge y3 y2 with c1 | c1
    · rcases lt_or_ge x10 x26 with c2 | c2
      · rcases lt_or_ge x10 x19 with c3 | c3
        · rcases lt_or_ge x10 x33 with c4 | c4
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h35 : x41 = s1 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 0 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u1)*h36
              have h38 : x44 = s1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h40 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 0 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u1 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u1 := by linear_combination ey10 - h43
              have h45 : y13 = 1 := by linear_combination (ey13a c0) + ey4
              have h46 : y14 = -u1 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 0 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = 0 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u1 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u1 := by linear_combination ey18 - h49
              have h51 : y19 = 0 := by linear_combination ey19 + h38
              have h52 : y20 = s1 + u1 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (0)*h52
              have h54 : y22 = s1 - u1 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h35 : x41 = 0 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 1 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = -u1 := by linear_combination ex43 + (x42)*h29 + (-u1)*h36
              have h38 : x44 = -u1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h40 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 0 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u1 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u1 := by linear_combination ey10 - h43
              have h45 : y13 = 1 := by linear_combination (ey13a c0) + ey4
              have h46 : y14 = -u1 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 0 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = 0 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u1 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u1 := by linear_combination ey18 - h49
              have h51 : y19 = -s1 - u1 := by linear_combination ey19 + h38
              have h52 : y20 = 0 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (-s1 - u1)*h52
              have h54 : y22 = -2*u1 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h35 : x41 = s1 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 0 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u1)*h36
              have h38 : x44 = s1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h40 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 0 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u1 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u1 := by linear_combination ey10 - h43
              have h45 : y13 = 1 := by linear_combination (ey13a c0) + ey4
              have h46 : y14 = -u1 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 0 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = 0 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u1 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u1 := by linear_combination ey18 - h49
              have h51 : y19 = 0 := by linear_combination ey19 + h38
              have h52 : y20 = s1 + u1 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (0)*h52
              have h54 : y22 = s1 - u1 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h35 : x41 = 0 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 1 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = u1 := by linear_combination ex43 + (x42)*h29 + (u1)*h36
              have h38 : x44 = u1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h40 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 0 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u1 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u1 := by linear_combination ey10 - h43
              have h45 : y13 = 1 := by linear_combination (ey13a c0) + ey4
              have h46 : y14 = -u1 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 0 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = 0 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u1 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u1 := by linear_combination ey18 - h49
              have h51 : y19 = -s1 + u1 := by linear_combination ey19 + h38
              have h52 : y20 = 2*u1 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = -2*s1*u1 + 2*u1^(2:ℕ) := by linear_combination ey21 + (y20)*h51 + (-s1 + u1)*h52
              have h54 : y22 = 0 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (-2*s1*u1 + 2*u1^(2:ℕ))*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
        · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
          have h9 : (0:ℝ) ≤ u1 - u2 := by linear_combination c3 - h8 + ex10
          have h29 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
          have h30 : (0:ℝ) < -u1 + u2 := by linear_combination c1 - ey3 + h29
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h30)).elim
      · have h9 : x26 = -u1 + u3 := by linear_combination ex26 + ex17 - ex25
        have h10 : (0:ℝ) ≤ u1 - u3 := by linear_combination c2 - h9 + ex10
        have h29 : y12 = -u1 + u3 := by linear_combination ey12 + ey0 - ey11
        have h30 : (0:ℝ) < -u1 + u3 := by linear_combination c0 - ey3 + h29
        exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h30)).elim
    · rcases lt_or_ge x10 x26 with c2 | c2
      · rcases lt_or_ge x10 x19 with c3 | c3
        · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
          have h9 : (0:ℝ) < -u1 + u2 := by linear_combination c3 - ex10 + h8
          have h29 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
          have h30 : (0:ℝ) ≤ u1 - u2 := by linear_combination c1 - h29 + ey3
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h30)).elim
        · rcases lt_or_ge x10 x33 with c4 | c4
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h35 : x41 = s1 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 0 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u2)*h36
              have h38 : x44 = s1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h40 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 1 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u2 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u2 := by linear_combination ey10 - h43
              have h45 : y13 = 1 := by linear_combination (ey13a c0) + ey4
              have h46 : y14 = -u1 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 0 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = 0 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u1 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u1 := by linear_combination ey18 - h49
              have h51 : y19 = 0 := by linear_combination ey19 + h38
              have h52 : y20 = s1 + u2 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (0)*h52
              have h54 : y22 = s1 - u1 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h35 : x41 = 0 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 1 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = -u2 := by linear_combination ex43 + (x42)*h29 + (-u2)*h36
              have h38 : x44 = -u2 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h40 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 1 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u2 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u2 := by linear_combination ey10 - h43
              have h45 : y13 = 1 := by linear_combination (ey13a c0) + ey4
              have h46 : y14 = -u1 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 0 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = 0 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u1 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u1 := by linear_combination ey18 - h49
              have h51 : y19 = -s1 - u2 := by linear_combination ey19 + h38
              have h52 : y20 = 0 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (-s1 - u2)*h52
              have h54 : y22 = -u1 - u2 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h35 : x41 = s1 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 0 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u1)*h36
              have h38 : x44 = s1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h40 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 1 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u2 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u2 := by linear_combination ey10 - h43
              have h45 : y13 = 1 := by linear_combination (ey13a c0) + ey4
              have h46 : y14 = -u1 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 0 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = 0 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u1 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u1 := by linear_combination ey18 - h49
              have h51 : y19 = 0 := by linear_combination ey19 + h38
              have h52 : y20 = s1 + u2 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (0)*h52
              have h54 : y22 = s1 - u1 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 1 := by linear_combination (ex27a c2) + ex6
              have h18 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 0 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u1 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u1 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u1 := by linear_combination ex37 + (x36)*h22 + (u1)*h27
              have h29 : x38 = u1 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h35 : x41 = 0 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 1 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = u1 := by linear_combination ex43 + (x42)*h29 + (u1)*h36
              have h38 : x44 = u1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h40 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 1 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u2 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u2 := by linear_combination ey10 - h43
              have h45 : y13 = 1 := by linear_combination (ey13a c0) + ey4
              have h46 : y14 = -u1 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 0 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = 0 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u1 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u1 := by linear_combination ey18 - h49
              have h51 : y19 = -s1 + u1 := by linear_combination ey19 + h38
              have h52 : y20 = u1 + u2 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = -s1*u1 - s1*u2 + u1*u2 + u1^(2:ℕ) := by linear_combination ey21 + (y20)*h51 + (-s1 + u1)*h52
              have h54 : y22 = 0 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (-s1*u1 - s1*u2 + u1*u2 + u1^(2:ℕ))*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
      · have h9 : x26 = -u1 + u3 := by linear_combination ex26 + ex17 - ex25
        have h10 : (0:ℝ) ≤ u1 - u3 := by linear_combination c2 - h9 + ex10
        have h29 : y12 = -u1 + u3 := by linear_combination ey12 + ey0 - ey11
        have h30 : (0:ℝ) < -u1 + u3 := by linear_combination c0 - ey3 + h29
        exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h30)).elim
  · rcases lt_or_ge y3 y2 with c1 | c1
    · rcases lt_or_ge x10 x26 with c2 | c2
      · have h9 : x26 = -u1 + u3 := by linear_combination ex26 + ex17 - ex25
        have h10 : (0:ℝ) < -u1 + u3 := by linear_combination c2 - ex10 + h9
        have h29 : y12 = -u1 + u3 := by linear_combination ey12 + ey0 - ey11
        have h30 : (0:ℝ) ≤ u1 - u3 := by linear_combination c0 - h29 + ey3
        exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h30)).elim
      · rcases lt_or_ge x10 x19 with c3 | c3
        · rcases lt_or_ge x10 x33 with c4 | c4
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h35 : x41 = s1 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 0 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u1)*h36
              have h38 : x44 = s1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h40 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 0 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u1 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u1 := by linear_combination ey10 - h43
              have h45 : y13 = 0 := by linear_combination (ey13b c0) + ey3
              have h46 : y14 = 0 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 1 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = -u3 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u3 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u3 := by linear_combination ey18 - h49
              have h51 : y19 = 0 := by linear_combination ey19 + h38
              have h52 : y20 = s1 + u1 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (0)*h52
              have h54 : y22 = s1 - u3 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u1 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = -u1 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h35 : x41 = 0 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 1 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = -u1 := by linear_combination ex43 + (x42)*h29 + (-u1)*h36
              have h38 : x44 = -u1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h40 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 0 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u1 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u1 := by linear_combination ey10 - h43
              have h45 : y13 = 0 := by linear_combination (ey13b c0) + ey3
              have h46 : y14 = 0 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 1 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = -u3 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u3 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u3 := by linear_combination ey18 - h49
              have h51 : y19 = -s1 - u1 := by linear_combination ey19 + h38
              have h52 : y20 = 0 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (-s1 - u1)*h52
              have h54 : y22 = -u1 - u3 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h35 : x41 = s1 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 0 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u3)*h36
              have h38 : x44 = s1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h40 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 0 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u1 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u1 := by linear_combination ey10 - h43
              have h45 : y13 = 0 := by linear_combination (ey13b c0) + ey3
              have h46 : y14 = 0 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 1 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = -u3 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u3 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u3 := by linear_combination ey18 - h49
              have h51 : y19 = 0 := by linear_combination ey19 + h38
              have h52 : y20 = s1 + u1 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (0)*h52
              have h54 : y22 = s1 - u3 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
            · have h12 : x20 = 1 := by linear_combination (ex20a c3) + ex6
              have h13 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 0 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u1 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u1)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h35 : x41 = 0 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 1 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = u3 := by linear_combination ex43 + (x42)*h29 + (u3)*h36
              have h38 : x44 = u3 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 1 := by linear_combination (ey5a c1) + ey4
              have h40 : y6 = -u1 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 0 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = 0 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u1 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u1 := by linear_combination ey10 - h43
              have h45 : y13 = 0 := by linear_combination (ey13b c0) + ey3
              have h46 : y14 = 0 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 1 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = -u3 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u3 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u3 := by linear_combination ey18 - h49
              have h51 : y19 = -s1 + u3 := by linear_combination ey19 + h38
              have h52 : y20 = u1 + u3 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = -s1*u1 - s1*u3 + u1*u3 + u3^(2:ℕ) := by linear_combination ey21 + (y20)*h51 + (-s1 + u3)*h52
              have h54 : y22 = 0 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (-s1*u1 - s1*u3 + u1*u3 + u3^(2:ℕ))*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
        · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
          have h9 : (0:ℝ) ≤ u1 - u2 := by linear_combination c3 - h8 + ex10
          have h29 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
          have h30 : (0:ℝ) < -u1 + u2 := by linear_combination c1 - ey3 + h29
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h30)).elim
    · rcases lt_or_ge x10 x26 with c2 | c2
      · have h9 : x26 = -u1 + u3 := by linear_combination ex26 + ex17 - ex25
        have h10 : (0:ℝ) < -u1 + u3 := by linear_combination c2 - ex10 + h9
        have h29 : y12 = -u1 + u3 := by linear_combination ey12 + ey0 - ey11
        have h30 : (0:ℝ) ≤ u1 - u3 := by linear_combination c0 - h29 + ey3
        exact (lt_irrefl (0:ℝ) (by linear_combination h10 + h30)).elim
      · rcases lt_or_ge x10 x19 with c3 | c3
        · have h8 : x19 = -u1 + u2 := by linear_combination ex19 + ex17 - ex18
          have h9 : (0:ℝ) < -u1 + u2 := by linear_combination c3 - ex10 + h8
          have h29 : y2 = -u1 + u2 := by linear_combination ey2 + ey0 - ey1
          have h30 : (0:ℝ) ≤ u1 - u2 := by linear_combination c1 - h29 + ey3
          exact (lt_irrefl (0:ℝ) (by linear_combination h9 + h30)).elim
        · rcases lt_or_ge x10 x33 with c4 | c4
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h35 : x41 = s1 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 0 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (-u2)*h36
              have h38 : x44 = s1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h40 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 1 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u2 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u2 := by linear_combination ey10 - h43
              have h45 : y13 = 0 := by linear_combination (ey13b c0) + ey3
              have h46 : y14 = 0 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 1 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = -u3 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u3 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u3 := by linear_combination ey18 - h49
              have h51 : y19 = 0 := by linear_combination ey19 + h38
              have h52 : y20 = s1 + u2 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (0)*h52
              have h54 : y22 = s1 - u3 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 1 := by linear_combination (ex34a c4) + ex6
              have h26 : x35 = -u2 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 0 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = 0 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = -u2 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h35 : x41 = 0 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 1 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = -u2 := by linear_combination ex43 + (x42)*h29 + (-u2)*h36
              have h38 : x44 = -u2 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h40 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 1 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u2 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u2 := by linear_combination ey10 - h43
              have h45 : y13 = 0 := by linear_combination (ey13b c0) + ey3
              have h46 : y14 = 0 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 1 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = -u3 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u3 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u3 := by linear_combination ey18 - h49
              have h51 : y19 = -s1 - u2 := by linear_combination ey19 + h38
              have h52 : y20 = 0 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (-s1 - u2)*h52
              have h54 : y22 = -u2 - u3 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
          · rcases lt_or_ge x10 x39 with c5 | c5
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 1 := by linear_combination (ex40a c5) + ex6
              have h35 : x41 = s1 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 0 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = 0 := by linear_combination ex43 + (x42)*h29 + (u3)*h36
              have h38 : x44 = s1 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h40 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 1 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u2 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u2 := by linear_combination ey10 - h43
              have h45 : y13 = 0 := by linear_combination (ey13b c0) + ey3
              have h46 : y14 = 0 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 1 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = -u3 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u3 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u3 := by linear_combination ey18 - h49
              have h51 : y19 = 0 := by linear_combination ey19 + h38
              have h52 : y20 = s1 + u2 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = 0 := by linear_combination ey21 + (y20)*h51 + (0)*h52
              have h54 : y22 = s1 - u3 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (0)*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56
            · have h12 : x20 = 0 := by linear_combination (ex20b c3) + ex10
              have h13 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h12
              have h14 : x22 = 1 := by linear_combination ex22 + ex6 - h12
              have h15 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h14
              have h16 : x24 = -u2 := by linear_combination ex24 + h13 + h15
              have h17 : x27 = 0 := by linear_combination (ex27b c2) + ex10
              have h18 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h17
              have h19 : x29 = 1 := by linear_combination ex29 + ex6 - h17
              have h20 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h19
              have h21 : x31 = -u3 := by linear_combination ex31 + h18 + h20
              have h22 : x32 = u3 := by linear_combination ex32 - h21
              have h25 : x34 = 0 := by linear_combination (ex34b c4) + ex10
              have h26 : x35 = 0 := by linear_combination ex35 + (x34)*h16 + (-u2)*h25
              have h27 : x36 = 1 := by linear_combination ex36 + ex6 - h25
              have h28 : x37 = u3 := by linear_combination ex37 + (x36)*h22 + (u3)*h27
              have h29 : x38 = u3 := by linear_combination ex38 + h26 + h28
              have h34 : x40 = 0 := by linear_combination (ex40b c5) + ex10
              have h35 : x41 = 0 := by linear_combination ex41 + (s1)*h34
              have h36 : x42 = 1 := by linear_combination ex42 + ex6 - h34
              have h37 : x43 = u3 := by linear_combination ex43 + (x42)*h29 + (u3)*h36
              have h38 : x44 = u3 := by linear_combination ex44 + h35 + h37
              have h39 : y5 = 0 := by linear_combination (ey5b c1) + ey3
              have h40 : y6 = 0 := by linear_combination ey6 + (y5)*ey0 + (-u1)*h39
              have h41 : y7 = 1 := by linear_combination ey7 + ey4 - h39
              have h42 : y8 = -u2 := by linear_combination ey8 + (y7)*ey1 + (-u2)*h41
              have h43 : y9 = -u2 := by linear_combination ey9 + h40 + h42
              have h44 : y10 = u2 := by linear_combination ey10 - h43
              have h45 : y13 = 0 := by linear_combination (ey13b c0) + ey3
              have h46 : y14 = 0 := by linear_combination ey14 + (y13)*ey0 + (-u1)*h45
              have h47 : y15 = 1 := by linear_combination ey15 + ey4 - h45
              have h48 : y16 = -u3 := by linear_combination ey16 + (y15)*ey11 + (-u3)*h47
              have h49 : y17 = -u3 := by linear_combination ey17 + h46 + h48
              have h50 : y18 = u3 := by linear_combination ey18 - h49
              have h51 : y19 = -s1 + u3 := by linear_combination ey19 + h38
              have h52 : y20 = u2 + u3 := by linear_combination ey20 + h38 + h44
              have h53 : y21 = -s1*u2 - s1*u3 + u2*u3 + u3^(2:ℕ) := by linear_combination ey21 + (y20)*h51 + (-s1 + u3)*h52
              have h54 : y22 = 0 := by linear_combination ey22 + h38 - h50
              have h55 : y23 = 0 := by linear_combination ey23 + (y22)*h53 + (-s1*u2 - s1*u3 + u2*u3 + u3^(2:ℕ))*h54
              have h56 : y23 = y3 := by linear_combination h55 - ey3
              exact h56

/-- a residual constraint is tight -/
def Fact11 (s u n : Nat → ℝ) : Prop := ((((n 1) - (s 1)) * ((n 1) + (-(((-(u 1)) * (if (0:ℝ) < ((-(u 1)) - (-(u 2))) then (1:ℝ) else (0:ℝ))) + ((-(u 2)) * ((1:ℝ) - (if (0:ℝ) < ((-(u 1)) - (-(u 2))) then (1:ℝ) else (0:ℝ)))))))) * ((n 1) - (-(((-(u 1)) * (if (0:ℝ) < ((-(u 1)) - (-(u 3))) then (1:ℝ) else (0:ℝ))) + ((-(u 3)) * ((1:ℝ) - (if (0:ℝ) < ((-(u 1)) - (-(u 3))) then (1:ℝ) else (0:ℝ)))))))) = (0:ℝ)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 3 rfl rfl), ← (Graph.input wf s u 2 4 rfl rfl), ← (Graph.input wf s u 3 5 rfl rfl)]
  exact core11 (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 10) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) _ _ _ (0:ℝ) (1:ℝ) (if (0:ℝ) < ((-(g.valR s u 3)) - (-(g.valR s u 4))) then (1:ℝ) else (0:ℝ)) _ _ _ _ _ _ _ (if (0:ℝ) < ((-(g.valR s u 3)) - (-(g.valR s u 5))) then (1:ℝ) else (0:ℝ)) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 11 17 (.una .neg 3) rfl rfl) (Graph.row wf s u 12 18 (.una .neg 4) rfl rfl) (Graph.row wf s u 13 19 (.bin .sub 17 18) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 21 (.bin .mul 17 20) rfl rfl) (Graph.row wf s u 16 22 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 17 23 (.bin .mul 18 22) rfl rfl) (Graph.row wf s u 18 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 19 25 (.una .neg 5) rfl rfl) (Graph.row wf s u 20 26 (.bin .sub 17 25) rfl rfl) (fun h => ite_yes (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 22 28 (.bin .mul 17 27) rfl rfl) (Graph.row wf s u 23 29 (.bin .sub 6 27) rfl rfl) (Graph.row wf s u 24 30 (.bin .mul 25 29) rfl rfl) (Graph.row wf s u 25 31 (.bin .add 28 30) rfl rfl) (Graph.row wf s u 26 32 (.una .neg 31) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 35 (.bin .mul 24 34) rfl rfl) (Graph.row wf s u 30 36 (.bin .sub 6 34) rfl rfl) (Graph.row wf s u 31 37 (.bin .mul 32 36) rfl rfl) (Graph.row wf s u 32 38 (.bin .add 35 37) rfl rfl) (fun h => ite_yes (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 35 41 (.bin .mul 1 40) rfl rfl) (Graph.row wf s u 36 42 (.bin .sub 6 40) rfl rfl) (Graph.row wf s u 37 43 (.bin .mul 38 42) rfl rfl) (Graph.row wf s u 38 44 (.bin .add 41 43) rfl rfl) rfl rfl rfl (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl rfl rfl rfl (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core12 (s0 s1 u0 u1 u2 u3 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex6 : x6 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex7 : x7 = (-s0))
    (ex8 : x8 = (-u0))
    (ex9 : x9 = (x7 - x8))
    (ex10 : x10 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11a : x10 < x9 → x11 = x6)
    (ex11b : x9 ≤ x10 → x11 = x10)
    (ex12 : x12 = (x7 * x11))
    (ex13 : x13 = (x6 - x11))
    (ex14 : x14 = (x8 * x13))
    (ex15 : x15 = (x12 + x14))
    (ex16 : x16 = (-x15))
    (ex17 : x17 = (-u1))
    (ex18 : x18 = (-u2))
    (ex20a : x10 < x19 → x20 = x6)
    (ex20b : x19 ≤ x10 → x20 = x10)
    (ex21 : x21 = (x17 * x20))
    (ex22 : x22 = (x6 - x20))
    (ex23 : x23 = (x18 * x22))
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = (-u3))
    (ex27a : x10 < x26 → x27 = x6)
    (ex27b : x26 ≤ x10 → x27 = x10)
    (ex28 : x28 = (x17 * x27))
    (ex29 : x29 = (x6 - x27))
    (ex30 : x30 = (x25 * x29))
    (ex31 : x31 = (x28 + x30))
    (ex32 : x32 = (-x31))
    (ex33 : x33 = (x24 - x32))
    (ex34a : x10 < x33 → x34 = x6)
    (ex34b : x33 ≤ x10 → x34 = x10)
    (ex35 : x35 = (x24 * x34))
    (ex36 : x36 = (x6 - x34))
    (ex37 : x37 = (x32 * x36))
    (ex38 : x38 = (x35 + x37))
    (ex39 : x39 = (s1 - x38))
    (ex40a : x10 < x39 → x40 = x6)
    (ex40b : x39 ≤ x10 → x40 = x10)
    (ex41 : x41 = (s1 * x40))
    (ex42 : x42 = (x6 - x40))
    (ex43 : x43 = (x38 * x42))
    (ex44 : x44 = (x41 + x43))
    (ex45 : x45 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g0 : x45 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x10 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x45 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x44 - s1))
    (ey2 : y2 = (s0 * y1))
    (ey3 : y3 = (s0 - x16))
    (ey4 : y4 = (s1 * y3))
    (ey5 : y5 = (y2 + y4))
    : y0 ≤ y5 := by
  rcases lt_or_ge x10 x26 with c0 | c0
  · rcases lt_or_ge x10 x19 with c1 | c1
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u1 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = -u1 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (-u1)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = 0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) ≤ 0 := by norm_num
            have h55 : y0 ≤ y5 := by linear_combination h54 + ey0 - h53
            exact h55
          · have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u1 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = -u1 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (-u1)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = s0*s1 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h56 : (0:ℝ) ≤ s0*s1 - s1*u0 := by linear_combination (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u1 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = -u1 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 + u1 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 - u1 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = -u1 := by linear_combination ex43 + (x42)*h35 + (-u1)*h40
            have h42 : x44 = -u1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 - u1 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 - s0*u1 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = -s0*s1 - s0*u1 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h56 : (0:ℝ) ≤ -s0*s1 - s0*u1 := by linear_combination (mul_nonneg h54.le h37)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57
          · have h4 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g4 - ex45
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h29 : x33 = -2*u1 := by linear_combination ex33 + h22 - h28
            have h30 : (0:ℝ) < -2*u1 := by linear_combination c2 - ex10 + h29
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u1 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = -u1 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 + u1 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 - u1 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = -u1 := by linear_combination ex43 + (x42)*h35 + (-u1)*h40
            have h42 : x44 = -u1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 - u1 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 - s0*u1 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = -s0*u1 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h55 : (0:ℝ) < -u1 := by linear_combination 1/2*h30
            have h56 : (0:ℝ) < u0 := by linear_combination h4
            have h57 : (0:ℝ) ≤ -s0*u1 - s1*u0 := by linear_combination (mul_nonneg h55.le h13) + (mul_nonneg h56.le h37)
            have h58 : y0 ≤ y5 := by linear_combination h57 + ey0 - h53
            exact h58
      · rcases lt_or_ge x10 x39 with c3 | c3
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u1 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = u1 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (u1)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = 0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) ≤ 0 := by norm_num
            have h55 : y0 ≤ y5 := by linear_combination h54 + ey0 - h53
            exact h55
          · have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u1 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = u1 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (u1)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = s0*s1 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h56 : (0:ℝ) ≤ s0*s1 - s1*u0 := by linear_combination (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u1 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = u1 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 - u1 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 + u1 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = u1 := by linear_combination ex43 + (x42)*h35 + (u1)*h40
            have h42 : x44 = u1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 + u1 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 + s0*u1 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = -s0*s1 + s0*u1 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h56 : (0:ℝ) ≤ -s0*s1 + s0*u1 := by linear_combination (mul_nonneg h54.le h37)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57
          · have h4 : (0:ℝ) ≤ -1/16 + u0 := by linear_combination g4 - ex45
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h29 : x33 = -2*u1 := by linear_combination ex33 + h22 - h28
            have h30 : (0:ℝ) ≤ 2*u1 := by linear_combination c2 - h29 + ex10
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u1 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = u1 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 - u1 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 + u1 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = u1 := by linear_combination ex43 + (x42)*h35 + (u1)*h40
            have h42 : x44 = u1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 + u1 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 + s0*u1 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = s0*u1 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h55 : (0:ℝ) ≤ u1 := by linear_combination 1/2*h30
            have h56 : (0:ℝ) < u0 := by linear_combination h4
            have h57 : (0:ℝ) ≤ s0*u1 - s1*u0 := by linear_combination (mul_nonneg h55 h13) + (mul_nonneg h56.le h37)
            have h58 : y0 ≤ y5 := by linear_combination h57 + ey0 - h53
            exact h58
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u2 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = -u2 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (-u2)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = 0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) ≤ 0 := by norm_num
            have h55 : y0 ≤ y5 := by linear_combination h54 + ey0 - h53
            exact h55
          · have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u2 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = -u2 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (-u2)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = s0*s1 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h56 : (0:ℝ) ≤ s0*s1 - s1*u0 := by linear_combination (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u2 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = -u2 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 + u2 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 - u2 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = -u2 := by linear_combination ex43 + (x42)*h35 + (-u2)*h40
            have h42 : x44 = -u2 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 - u2 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 - s0*u2 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = -s0*s1 - s0*u2 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h55 : (0:ℝ) ≤ -s0*s1 - s0*u2 := by linear_combination (mul_nonneg h54.le h37)
            have h56 : y0 ≤ y5 := by linear_combination h55 + ey0 - h53
            exact h56
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u2 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = -u2 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 + u2 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 - u2 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = -u2 := by linear_combination ex43 + (x42)*h35 + (-u2)*h40
            have h42 : x44 = -u2 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 - u2 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 - s0*u2 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = -s0*u2 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h56 : (0:ℝ) ≤ -s0*u2 - s1*u0 := by linear_combination (mul_nonneg h54.le h37) + (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57
      · rcases lt_or_ge x10 x39 with c3 | c3
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u1 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = u1 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (u1)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = 0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) ≤ 0 := by norm_num
            have h55 : y0 ≤ y5 := by linear_combination h54 + ey0 - h53
            exact h55
          · have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u1 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = u1 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (u1)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = s0*s1 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h56 : (0:ℝ) ≤ s0*s1 - s1*u0 := by linear_combination (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u1 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = u1 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 - u1 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 + u1 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = u1 := by linear_combination ex43 + (x42)*h35 + (u1)*h40
            have h42 : x44 = u1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 + u1 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 + s0*u1 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = -s0*s1 + s0*u1 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h55 : (0:ℝ) ≤ -s0*s1 + s0*u1 := by linear_combination (mul_nonneg h54.le h37)
            have h56 : y0 ≤ y5 := by linear_combination h55 + ey0 - h53
            exact h56
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 1 := by linear_combination (ex27a c0) + ex6
            have h24 : x28 = -u1 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 0 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = 0 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u1 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u1 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u1 := by linear_combination ex37 + (x36)*h28 + (u1)*h33
            have h35 : x38 = u1 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 - u1 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 + u1 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = u1 := by linear_combination ex43 + (x42)*h35 + (u1)*h40
            have h42 : x44 = u1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 + u1 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 + s0*u1 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = s0*u1 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h56 : (0:ℝ) ≤ s0*u1 - s1*u0 := by linear_combination (mul_nonneg h54.le h37) + (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57
  · rcases lt_or_ge x10 x19 with c1 | c1
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u1 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = -u1 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (-u1)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = 0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) ≤ 0 := by norm_num
            have h55 : y0 ≤ y5 := by linear_combination h54 + ey0 - h53
            exact h55
          · have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h20 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h21 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h20
            have h22 : x22 = 0 := by linear_combination ex22 + ex6 - h20
            have h23 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h22
            have h24 : x24 = -u1 := by linear_combination ex24 + h21 + h23
            have h25 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h26 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h25
            have h27 : x29 = 1 := by linear_combination ex29 + ex6 - h25
            have h28 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h27
            have h29 : x31 = -u3 := by linear_combination ex31 + h26 + h28
            have h30 : x32 = u3 := by linear_combination ex32 - h29
            have h33 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h34 : x35 = -u1 := by linear_combination ex35 + (x34)*h24 + (-u1)*h33
            have h35 : x36 = 0 := by linear_combination ex36 + ex6 - h33
            have h36 : x37 = 0 := by linear_combination ex37 + (x36)*h30 + (u3)*h35
            have h37 : x38 = -u1 := by linear_combination ex38 + h34 + h36
            have h40 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
            have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
            have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h37 + (-u1)*h42
            have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
            have h45 : y1 = 0 := by linear_combination ey1 + h44
            have h46 : y2 = 0 := by linear_combination ey2 + (s0)*h45
            have h47 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h48 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h47
            have h49 : x13 = 1 := by linear_combination ex13 + ex6 - h47
            have h50 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h49
            have h51 : x15 = -u0 := by linear_combination ex15 + h48 + h50
            have h52 : x16 = u0 := by linear_combination ex16 - h51
            have h53 : y3 = s0 - u0 := by linear_combination ey3 - h52
            have h54 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h53
            have h55 : y5 = s0*s1 - s1*u0 := by linear_combination ey5 + h46 + h54
            have h56 : (0:ℝ) ≤ s0*s1 - s1*u0 := by linear_combination (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h55
            exact h57
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u1 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = -u1 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 + u1 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 - u1 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = -u1 := by linear_combination ex43 + (x42)*h35 + (-u1)*h40
            have h42 : x44 = -u1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 - u1 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 - s0*u1 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = -s0*s1 - s0*u1 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h55 : (0:ℝ) ≤ -s0*s1 - s0*u1 := by linear_combination (mul_nonneg h54.le h37)
            have h56 : y0 ≤ y5 := by linear_combination h55 + ey0 - h53
            exact h56
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h14 : (0:ℝ) < s0 := by linear_combination h0
            have h20 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h21 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h20
            have h22 : x22 = 0 := by linear_combination ex22 + ex6 - h20
            have h23 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h22
            have h24 : x24 = -u1 := by linear_combination ex24 + h21 + h23
            have h25 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h26 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h25
            have h27 : x29 = 1 := by linear_combination ex29 + ex6 - h25
            have h28 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h27
            have h29 : x31 = -u3 := by linear_combination ex31 + h26 + h28
            have h30 : x32 = u3 := by linear_combination ex32 - h29
            have h33 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h34 : x35 = -u1 := by linear_combination ex35 + (x34)*h24 + (-u1)*h33
            have h35 : x36 = 0 := by linear_combination ex36 + ex6 - h33
            have h36 : x37 = 0 := by linear_combination ex37 + (x36)*h30 + (u3)*h35
            have h37 : x38 = -u1 := by linear_combination ex38 + h34 + h36
            have h38 : x39 = s1 + u1 := by linear_combination ex39 - h37
            have h39 : (0:ℝ) ≤ -s1 - u1 := by linear_combination c3 - h38 + ex10
            have h40 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
            have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
            have h43 : x43 = -u1 := by linear_combination ex43 + (x42)*h37 + (-u1)*h42
            have h44 : x44 = -u1 := by linear_combination ex44 + h41 + h43
            have h45 : y1 = -s1 - u1 := by linear_combination ey1 + h44
            have h46 : y2 = -s0*s1 - s0*u1 := by linear_combination ey2 + (s0)*h45
            have h47 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h48 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h47
            have h49 : x13 = 1 := by linear_combination ex13 + ex6 - h47
            have h50 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h49
            have h51 : x15 = -u0 := by linear_combination ex15 + h48 + h50
            have h52 : x16 = u0 := by linear_combination ex16 - h51
            have h53 : y3 = s0 - u0 := by linear_combination ey3 - h52
            have h54 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h53
            have h55 : y5 = -s0*u1 - s1*u0 := by linear_combination ey5 + h46 + h54
            have h56 : (0:ℝ) ≤ -s0*u1 - s1*u0 := by linear_combination (mul_nonneg h14.le h39) + (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h55
            exact h57
      · rcases lt_or_ge x10 x39 with c3 | c3
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u3 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = u3 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (u3)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = 0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) ≤ 0 := by norm_num
            have h55 : y0 ≤ y5 := by linear_combination h54 + ey0 - h53
            exact h55
          · have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h20 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h21 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h20
            have h22 : x22 = 0 := by linear_combination ex22 + ex6 - h20
            have h23 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h22
            have h24 : x24 = -u1 := by linear_combination ex24 + h21 + h23
            have h25 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h26 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h25
            have h27 : x29 = 1 := by linear_combination ex29 + ex6 - h25
            have h28 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h27
            have h29 : x31 = -u3 := by linear_combination ex31 + h26 + h28
            have h30 : x32 = u3 := by linear_combination ex32 - h29
            have h33 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h34 : x35 = 0 := by linear_combination ex35 + (x34)*h24 + (-u1)*h33
            have h35 : x36 = 1 := by linear_combination ex36 + ex6 - h33
            have h36 : x37 = u3 := by linear_combination ex37 + (x36)*h30 + (u3)*h35
            have h37 : x38 = u3 := by linear_combination ex38 + h34 + h36
            have h40 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h41 : x41 = s1 := by linear_combination ex41 + (s1)*h40
            have h42 : x42 = 0 := by linear_combination ex42 + ex6 - h40
            have h43 : x43 = 0 := by linear_combination ex43 + (x42)*h37 + (u3)*h42
            have h44 : x44 = s1 := by linear_combination ex44 + h41 + h43
            have h45 : y1 = 0 := by linear_combination ey1 + h44
            have h46 : y2 = 0 := by linear_combination ey2 + (s0)*h45
            have h47 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h48 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h47
            have h49 : x13 = 1 := by linear_combination ex13 + ex6 - h47
            have h50 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h49
            have h51 : x15 = -u0 := by linear_combination ex15 + h48 + h50
            have h52 : x16 = u0 := by linear_combination ex16 - h51
            have h53 : y3 = s0 - u0 := by linear_combination ey3 - h52
            have h54 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h53
            have h55 : y5 = s0*s1 - s1*u0 := by linear_combination ey5 + h46 + h54
            have h56 : (0:ℝ) ≤ s0*s1 - s1*u0 := by linear_combination (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h55
            exact h57
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h18 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h19 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 0 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u1 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u1)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u3 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = u3 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 - u3 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 + u3 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = u3 := by linear_combination ex43 + (x42)*h35 + (u3)*h40
            have h42 : x44 = u3 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 + u3 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 + s0*u3 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = -s0*s1 + s0*u3 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h55 : (0:ℝ) ≤ -s0*s1 + s0*u3 := by linear_combination (mul_nonneg h54.le h37)
            have h56 : y0 ≤ y5 := by linear_combination h55 + ey0 - h53
            exact h56
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h14 : (0:ℝ) < s0 := by linear_combination h0
            have h20 : x20 = 1 := by linear_combination (ex20a c1) + ex6
            have h21 : x21 = -u1 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h20
            have h22 : x22 = 0 := by linear_combination ex22 + ex6 - h20
            have h23 : x23 = 0 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h22
            have h24 : x24 = -u1 := by linear_combination ex24 + h21 + h23
            have h25 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h26 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h25
            have h27 : x29 = 1 := by linear_combination ex29 + ex6 - h25
            have h28 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h27
            have h29 : x31 = -u3 := by linear_combination ex31 + h26 + h28
            have h30 : x32 = u3 := by linear_combination ex32 - h29
            have h33 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h34 : x35 = 0 := by linear_combination ex35 + (x34)*h24 + (-u1)*h33
            have h35 : x36 = 1 := by linear_combination ex36 + ex6 - h33
            have h36 : x37 = u3 := by linear_combination ex37 + (x36)*h30 + (u3)*h35
            have h37 : x38 = u3 := by linear_combination ex38 + h34 + h36
            have h38 : x39 = s1 - u3 := by linear_combination ex39 - h37
            have h39 : (0:ℝ) ≤ -s1 + u3 := by linear_combination c3 - h38 + ex10
            have h40 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h41 : x41 = 0 := by linear_combination ex41 + (s1)*h40
            have h42 : x42 = 1 := by linear_combination ex42 + ex6 - h40
            have h43 : x43 = u3 := by linear_combination ex43 + (x42)*h37 + (u3)*h42
            have h44 : x44 = u3 := by linear_combination ex44 + h41 + h43
            have h45 : y1 = -s1 + u3 := by linear_combination ey1 + h44
            have h46 : y2 = -s0*s1 + s0*u3 := by linear_combination ey2 + (s0)*h45
            have h47 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h48 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h47
            have h49 : x13 = 1 := by linear_combination ex13 + ex6 - h47
            have h50 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h49
            have h51 : x15 = -u0 := by linear_combination ex15 + h48 + h50
            have h52 : x16 = u0 := by linear_combination ex16 - h51
            have h53 : y3 = s0 - u0 := by linear_combination ey3 - h52
            have h54 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h53
            have h55 : y5 = s0*u3 - s1*u0 := by linear_combination ey5 + h46 + h54
            have h56 : (0:ℝ) ≤ s0*u3 - s1*u0 := by linear_combination (mul_nonneg h14.le h39) + (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h55
            exact h57
    · rcases lt_or_ge x10 x33 with c2 | c2
      · rcases lt_or_ge x10 x39 with c3 | c3
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u2 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = -u2 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (-u2)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = 0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) ≤ 0 := by norm_num
            have h55 : y0 ≤ y5 := by linear_combination h54 + ey0 - h53
            exact h55
          · have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u2 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = -u2 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (-u2)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = s0*s1 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h56 : (0:ℝ) ≤ s0*s1 - s1*u0 := by linear_combination (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u2 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = -u2 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 + u2 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 - u2 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = -u2 := by linear_combination ex43 + (x42)*h35 + (-u2)*h40
            have h42 : x44 = -u2 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 - u2 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 - s0*u2 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = -s0*s1 - s0*u2 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h55 : (0:ℝ) ≤ -s0*s1 - s0*u2 := by linear_combination (mul_nonneg h54.le h37)
            have h56 : y0 ≤ y5 := by linear_combination h55 + ey0 - h53
            exact h56
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 1 := by linear_combination (ex34a c2) + ex6
            have h32 : x35 = -u2 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 0 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = 0 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = -u2 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 + u2 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 - u2 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = -u2 := by linear_combination ex43 + (x42)*h35 + (-u2)*h40
            have h42 : x44 = -u2 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 - u2 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 - s0*u2 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = -s0*u2 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h56 : (0:ℝ) ≤ -s0*u2 - s1*u0 := by linear_combination (mul_nonneg h54.le h37) + (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57
      · rcases lt_or_ge x10 x39 with c3 | c3
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u3 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = u3 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (u3)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = 0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) ≤ 0 := by norm_num
            have h55 : y0 ≤ y5 := by linear_combination h54 + ey0 - h53
            exact h55
          · have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u3 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = u3 := by linear_combination ex38 + h32 + h34
            have h38 : x40 = 1 := by linear_combination (ex40a c3) + ex6
            have h39 : x41 = s1 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 0 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = 0 := by linear_combination ex43 + (x42)*h35 + (u3)*h40
            have h42 : x44 = s1 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = 0 := by linear_combination ey1 + h42
            have h44 : y2 = 0 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = s0*s1 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h56 : (0:ℝ) ≤ s0*s1 - s1*u0 := by linear_combination (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57
        · rcases lt_or_ge x10 x9 with c4 | c4
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u3 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = u3 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 - u3 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 + u3 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = u3 := by linear_combination ex43 + (x42)*h35 + (u3)*h40
            have h42 : x44 = u3 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 + u3 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 + s0*u3 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 1 := by linear_combination (ex11a c4) + ex6
            have h46 : x12 = -s0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 0 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = 0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -s0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = s0 := by linear_combination ex16 - h49
            have h51 : y3 = 0 := by linear_combination ey3 - h50
            have h52 : y4 = 0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = -s0*s1 + s0*u3 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h55 : (0:ℝ) ≤ -s0*s1 + s0*u3 := by linear_combination (mul_nonneg h54.le h37)
            have h56 : y0 ≤ y5 := by linear_combination h55 + ey0 - h53
            exact h56
          · have h0 : (0:ℝ) ≤ -1/16 + s0 := by linear_combination g0 - ex45
            have h2 : (0:ℝ) ≤ s1 := by linear_combination g2 - ex10
            have h12 : x9 = -s0 + u0 := by linear_combination ex9 + ex7 - ex8
            have h13 : (0:ℝ) ≤ s0 - u0 := by linear_combination c4 - h12 + ex10
            have h18 : x20 = 0 := by linear_combination (ex20b c1) + ex10
            have h19 : x21 = 0 := by linear_combination ex21 + (x20)*ex17 + (-u1)*h18
            have h20 : x22 = 1 := by linear_combination ex22 + ex6 - h18
            have h21 : x23 = -u2 := by linear_combination ex23 + (x22)*ex18 + (-u2)*h20
            have h22 : x24 = -u2 := by linear_combination ex24 + h19 + h21
            have h23 : x27 = 0 := by linear_combination (ex27b c0) + ex10
            have h24 : x28 = 0 := by linear_combination ex28 + (x27)*ex17 + (-u1)*h23
            have h25 : x29 = 1 := by linear_combination ex29 + ex6 - h23
            have h26 : x30 = -u3 := by linear_combination ex30 + (x29)*ex25 + (-u3)*h25
            have h27 : x31 = -u3 := by linear_combination ex31 + h24 + h26
            have h28 : x32 = u3 := by linear_combination ex32 - h27
            have h31 : x34 = 0 := by linear_combination (ex34b c2) + ex10
            have h32 : x35 = 0 := by linear_combination ex35 + (x34)*h22 + (-u2)*h31
            have h33 : x36 = 1 := by linear_combination ex36 + ex6 - h31
            have h34 : x37 = u3 := by linear_combination ex37 + (x36)*h28 + (u3)*h33
            have h35 : x38 = u3 := by linear_combination ex38 + h32 + h34
            have h36 : x39 = s1 - u3 := by linear_combination ex39 - h35
            have h37 : (0:ℝ) ≤ -s1 + u3 := by linear_combination c3 - h36 + ex10
            have h38 : x40 = 0 := by linear_combination (ex40b c3) + ex10
            have h39 : x41 = 0 := by linear_combination ex41 + (s1)*h38
            have h40 : x42 = 1 := by linear_combination ex42 + ex6 - h38
            have h41 : x43 = u3 := by linear_combination ex43 + (x42)*h35 + (u3)*h40
            have h42 : x44 = u3 := by linear_combination ex44 + h39 + h41
            have h43 : y1 = -s1 + u3 := by linear_combination ey1 + h42
            have h44 : y2 = -s0*s1 + s0*u3 := by linear_combination ey2 + (s0)*h43
            have h45 : x11 = 0 := by linear_combination (ex11b c4) + ex10
            have h46 : x12 = 0 := by linear_combination ex12 + (x11)*ex7 + (-s0)*h45
            have h47 : x13 = 1 := by linear_combination ex13 + ex6 - h45
            have h48 : x14 = -u0 := by linear_combination ex14 + (x13)*ex8 + (-u0)*h47
            have h49 : x15 = -u0 := by linear_combination ex15 + h46 + h48
            have h50 : x16 = u0 := by linear_combination ex16 - h49
            have h51 : y3 = s0 - u0 := by linear_combination ey3 - h50
            have h52 : y4 = s0*s1 - s1*u0 := by linear_combination ey4 + (s1)*h51
            have h53 : y5 = s0*u3 - s1*u0 := by linear_combination ey5 + h44 + h52
            have h54 : (0:ℝ) < s0 := by linear_combination h0
            have h56 : (0:ℝ) ≤ s0*u3 - s1*u0 := by linear_combination (mul_nonneg h54.le h37) + (mul_nonneg h2 h13)
            have h57 : y0 ≤ y5 := by linear_combination h56 + ey0 - h53
            exact h57

/-- exact residual to margin ratio cannot decrease -/
def Fact12 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (((s 0) * ((n 1) - (s 1))) + ((s 1) * ((s 0) - (n 0))))

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core12 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (0:ℝ) _ _ _ _ _ (Graph.row wf s u 0 6 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 7 (.una .neg 0) rfl rfl) (Graph.row wf s u 2 8 (.una .neg 2) rfl rfl) (Graph.row wf s u 3 9 (.bin .sub 7 8) rfl rfl) (Graph.row wf s u 4 10 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 11 (.ite .gt 9 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 5 11 (.ite .gt 9 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 12 (.bin .mul 7 11) rfl rfl) (Graph.row wf s u 7 13 (.bin .sub 6 11) rfl rfl) (Graph.row wf s u 8 14 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 9 15 (.bin .add 12 14) rfl rfl) (Graph.row wf s u 10 16 (.una .neg 15) rfl rfl) (Graph.row wf s u 11 17 (.una .neg 3) rfl rfl) (Graph.row wf s u 12 18 (.una .neg 4) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 20 (.ite .gt 19 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 21 (.bin .mul 17 20) rfl rfl) (Graph.row wf s u 16 22 (.bin .sub 6 20) rfl rfl) (Graph.row wf s u 17 23 (.bin .mul 18 22) rfl rfl) (Graph.row wf s u 18 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 19 25 (.una .neg 5) rfl rfl) (fun h => ite_yes (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 21 27 (.ite .gt 26 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 22 28 (.bin .mul 17 27) rfl rfl) (Graph.row wf s u 23 29 (.bin .sub 6 27) rfl rfl) (Graph.row wf s u 24 30 (.bin .mul 25 29) rfl rfl) (Graph.row wf s u 25 31 (.bin .add 28 30) rfl rfl) (Graph.row wf s u 26 32 (.una .neg 31) rfl rfl) (Graph.row wf s u 27 33 (.bin .sub 24 32) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 34 (.ite .gt 33 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 35 (.bin .mul 24 34) rfl rfl) (Graph.row wf s u 30 36 (.bin .sub 6 34) rfl rfl) (Graph.row wf s u 31 37 (.bin .mul 32 36) rfl rfl) (Graph.row wf s u 32 38 (.bin .add 35 37) rfl rfl) (Graph.row wf s u 33 39 (.bin .sub 1 38) rfl rfl) (fun h => ite_yes (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 34 40 (.ite .gt 39 10 6 10) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 35 41 (.bin .mul 1 40) rfl rfl) (Graph.row wf s u 36 42 (.bin .sub 6 40) rfl rfl) (Graph.row wf s u 37 43 (.bin .mul 38 42) rfl rfl) (Graph.row wf s u 38 44 (.bin .add 41 43) rfl rfl) (Graph.row wf s u 39 45 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 0 ⟨.ge, 0, 45⟩ rfl) (h.get 2 ⟨.ge, 1, 10⟩ rfl) (h.get 4 ⟨.ge, 2, 45⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl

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
    Fact10 s u (g.stepR u s) ∧
    Fact11 s u (g.stepR u s) ∧
    Fact12 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h⟩

def gPlan : Near.Plan := (.branch [.fwd 6 44, .test 12] (11) (.branch [.fwd 11 6] (34) (.branch [.fwd 34 1, .fwd 36 4, .fwd 43 2] (20) (.leaf [.fwd 20 1, .fwd 22 3, .fwd 33 1, .fwd 35 1, .fwd 38 2, .fwd 43 2]) (.leaf [.fwd 20 3, .fwd 24 1, .fwd 33 1, .fwd 35 1, .fwd 38 2, .fwd 43 2])) (.branch [.fwd 34 3, .fwd 38 2, .fwd 43 2] (27) (.leaf [.fwd 27 1, .fwd 29 5, .fwd 37 3, .fwd 43 2]) (.leaf [.fwd 27 3, .fwd 31 3, .fwd 37 3, .fwd 43 2]))) (.branch [.back 9, .back 8, .fwd 11 6] (34) (.branch [.fwd 34 1, .fwd 36 4, .fwd 43 2] (20) (.leaf [.fwd 20 1, .fwd 22 3, .fwd 33 1, .fwd 35 1, .fwd 38 2, .fwd 43 2]) (.leaf [.fwd 20 3, .fwd 24 1, .fwd 33 1, .fwd 35 1, .fwd 38 2, .fwd 43 2])) (.branch [.fwd 34 3, .fwd 38 2, .fwd 43 2] (27) (.leaf [.fwd 27 1, .fwd 29 5, .fwd 37 3, .fwd 43 2]) (.leaf [.fwd 27 3, .fwd 31 3, .fwd 37 3, .fwd 43 2]))))
def gStep : StepCert := ⟨100, gPlan, [(0, 786433, 71), (1, 720897, 66)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 524289, 68)], [(5, 1032193, 71), (14, 524289, 68), (21, 524289, 68), (28, 720897, 66), (34, 524289, 66)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524289, 68)], [(786433, 71), (720897, 66)], [(5, 1032193, 71), (14, 524289, 68), (21, 524289, 68), (28, 720897, 66), (34, 524289, 66)], 1, [(786433, 71), (720897, 66)], [(5, 1032193, 71), (14, 524289, 68), (21, 524289, 68), (28, 720897, 66), (34, 524289, 66)]⟩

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
def stepSource : Source := ⟨2, 4, 0, [
    .state 0,
    .state 1,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .una .neg 3,
    .una .neg 4,
    .bin .sub 6 7,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 8 9 10 9,
    .bin .mul 6 11,
    .bin .sub 10 11,
    .bin .mul 7 13,
    .bin .add 12 14,
    .una .neg 5,
    .bin .sub 6 16,
    .ite .gt 17 9 10 9,
    .bin .mul 6 18,
    .bin .sub 10 18,
    .bin .mul 16 20,
    .bin .add 19 21,
    .una .neg 22,
    .una .neg 0,
    .una .neg 2,
    .bin .sub 24 25,
    .ite .gt 26 9 10 9,
    .bin .mul 24 27,
    .bin .sub 10 27,
    .bin .mul 25 29,
    .bin .add 28 30,
    .una .neg 31,
    .bin .sub 15 23,
    .ite .gt 33 9 10 9,
    .bin .mul 15 34,
    .bin .sub 10 34,
    .bin .mul 23 36,
    .bin .add 35 37,
    .bin .sub 1 38,
    .ite .gt 39 9 10 9,
    .bin .mul 1 40,
    .bin .sub 10 40,
    .bin .mul 38 42,
    .bin .add 41 43,
    .bin .sub 4 5,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc020000000000000 (-8) 1],
  [32, 44], [⟨.ge, 0, 46⟩, ⟨.le, 0, 10⟩, ⟨.ge, 1, 9⟩, ⟨.le, 1, 47⟩, ⟨.ge, 2, 46⟩, ⟨.le, 2, 48⟩, ⟨.ge, 3, 49⟩, ⟨.le, 3, 47⟩, ⟨.ge, 4, 49⟩, ⟨.le, 4, 47⟩, ⟨.ge, 5, 49⟩, ⟨.le, 5, 47⟩, ⟨.le, 45, 9⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 17, 18, 19, 10, 6, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 7, 8, 9, 11, 12, 13, 14, 15, 16, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 49, 45, 46, 47, 48]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
