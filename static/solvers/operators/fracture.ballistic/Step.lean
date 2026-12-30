import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨5, 6, [
    .lit 0x40239d013a92a305 (196133) 20000,
    .lit 0x3fba1acfea981812 (20000) 196133,
    .bin .mul 7 12,
    .bin .sub 10 13,
    .una .neg 14,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 7 7,
    .bin .mul 12 17,
    .bin .mul 10 11,
    .bin .mul 10 19,
    .bin .sub 18 20,
    .bin .mul 16 21,
    .lit 0x40139d013a92a305 (196133) 40000,
    .bin .mul 14 23,
    .bin .sub 7 24,
    .bin .mul 14 25,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 15 27 22 26,
    .lit 0xc0239d013a92a305 (-196133) 20000,
    .bin .mul 10 29,
    .bin .mul 11 14,
    .bin .sub 7 31,
    .ite .gt 15 27 30 32,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 15 27 27 34,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4040000000000000 (32) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x4000000000000000 (2) 1],
  [5, 6, 28, 33, 35], [⟨.ge, 5, 36⟩, ⟨.le, 5, 37⟩, ⟨.ge, 6, 36⟩, ⟨.le, 6, 37⟩, ⟨.ge, 7, 38⟩, ⟨.le, 7, 39⟩, ⟨.ge, 8, 34⟩, ⟨.le, 8, 37⟩, ⟨.ge, 9, 40⟩, ⟨.le, 9, 41⟩, ⟨.ge, 10, 27⟩, ⟨.le, 10, 42⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 75, 120, 38, [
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
    .madw 7 1 40 5,
    .ldF 115 7 0,
    .ldF 116 7 8,
    .ldF 117 7 16,
    .ldF 118 7 24,
    .ldF 119 7 32,
    .cvta 14 2,
    .madw 16 1 48 14,
    .ldF 21 16 0,
    .ldF 22 16 8,
    .ldF 23 16 16,
    .ldF 24 16 24,
    .ldF 25 16 32,
    .ldF 26 16 40,
    .immF 39 4592012250354030610,
    .bin .mul 27 23 39,
    .bin .sub 30 26 27,
    .una .neg 33 30,
    .bin .mul 35 23 23,
    .bin .mul 38 39 35,
    .immF 71 4621710271215477509,
    .bin .mul 41 26 71,
    .bin .mul 44 26 41,
    .bin .sub 47 38 44,
    .immF 51 4602678819172646912,
    .bin .mul 50 51 47,
    .immF 55 4617206671588107013,
    .bin .mul 53 30 55,
    .bin .sub 56 23 53,
    .bin .mul 59 30 56,
    .immF 107 0,
    .sel .gt 62 33 107 50 59,
    .immF 69 13845082308070253317,
    .bin .mul 67 26 69,
    .bin .mul 70 71 30,
    .bin .sub 73 23 70,
    .sel .gt 76 33 107 67 73,
    .immF 99 4607182418800017408,
    .sel .gt 81 33 107 107 99,
    .immF 91 13844065254536904704,
    .bit .ge 15 21 91,
    .imm32 74 1,
    .and32 16 74 15,
    .immF 101 4620693217682128896,
    .bit .le 19 21 101,
    .and32 20 16 19,
    .bit .ge 23 22 91,
    .and32 24 20 23,
    .bit .le 27 22 101,
    .and32 28 24 27,
    .immF 95 4625196817309499392,
    .bit .ge 31 23 95,
    .and32 32 28 31,
    .immF 97 4629700416936869888,
    .bit .le 35 23 97,
    .and32 36 32 35,
    .bit .ge 39 24 99,
    .and32 40 36 39,
    .bit .le 43 24 101,
    .and32 44 40 43,
    .immF 103 4598175219545276416,
    .bit .ge 47 25 103,
    .and32 48 44 47,
    .immF 105 4616189618054758400,
    .bit .le 51 25 105,
    .and32 52 48 51,
    .bit .ge 55 26 107,
    .and32 56 52 55,
    .immF 109 4611686018427387904,
    .bit .le 59 26 109,
    .and32 60 56 59,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 74 1,
    .imm32 72 0], .next⟩,
  ⟨some 3, true, [
    .and32 74 74 60,
    .add32 72 72 1,
    .setpR .lt 3 72 8,
    .movF 115 21,
    .movF 116 22,
    .movF 117 62,
    .movF 118 76,
    .movF 119 81], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 24 3,
    .madw 26 1 40 24,
    .cvta 28 4,
    .madw 30 1 4 28,
    .stF 26 0 115,
    .stF 26 8 116,
    .stF 26 16 117,
    .stF 26 24 118,
    .stF 26 32 119,
    .st32 30 0 74], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 0, 0, 5, 6, 7, 8, 9, 10, 0, 13, 14, 15, 17, 18, 0, 19, 20, 21, 0, 22, 0, 24, 25, 26, 0, 28, 0, 30, 31, 32, 33, 0, 35, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 4, 0, 0, 5, 0, 6, 0, 7, 0, 0, 8, 0, 0, 9, 0, 10, 0, 0, 11, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(21, (.val 5)), (22, (.val 6)), (62, (.val 28)), (76, (.val 33)), (81, (.val 35))], [(74, (.flg true 0)), (60, (.flg false 4095)), (72, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(115, (.val 0)), (116, (.val 1)), (117, (.val 2)), (118, (.val 3)), (119, (.val 4))], [(1, .env), (74, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 n0 : ℝ)
    (en0 : n0 = u0)
    : n0 = u0 := by
  have h2 : n0 = u0 := by linear_combination en0
  exact h2

/-- x is carried -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = (u 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 5 rfl rfl)]
  exact core0 (g.valR s u 5) _ rfl

theorem core1 (u1 n1 : ℝ)
    (en1 : n1 = u1)
    : n1 = u1 := by
  have h2 : n1 = u1 := by linear_combination en1
  exact h2

/-- y is carried -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 1) = (u 1)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 6 rfl rfl)]
  exact core1 (g.valR s u 6) _ rfl

theorem core2 (u2 u5 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 y0 y1 y2 y3 y4 : ℝ)
    (ex11 : x11 = ((196133:ℤ):ℝ)/((20000:ℕ):ℝ))
    (ex12 : x12 = ((20000:ℤ):ℝ)/((196133:ℕ):ℝ))
    (ex13 : x13 = (u2 * x12))
    (ex14 : x14 = (u5 - x13))
    (ex16 : x16 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex17 : x17 = (u2 * u2))
    (ex18 : x18 = (x12 * x17))
    (ex19 : x19 = (u5 * x11))
    (ex20 : x20 = (u5 * x19))
    (ex21 : x21 = (x18 - x20))
    (ex22 : x22 = (x16 * x21))
    (ex23 : x23 = ((196133:ℤ):ℝ)/((40000:ℕ):ℝ))
    (ex24 : x24 = (x14 * x23))
    (ex25 : x25 = (u2 - x24))
    (ex26 : x26 = (x14 * x25))
    (ex28a : x27 < x15 → x28 = x22)
    (ex28b : x15 ≤ x27 → x28 = x26)
    (ex29 : x29 = ((-196133:ℤ):ℝ)/((20000:ℕ):ℝ))
    (ex30 : x30 = (u5 * x29))
    (ex31 : x31 = (x11 * x14))
    (ex32 : x32 = (u2 - x31))
    (ex33a : x27 < x15 → x33 = x30)
    (ex33b : x15 ≤ x27 → x33 = x32)
    (ey0 : y0 = (x33 * x33))
    (ey1 : y1 = ((196133:ℤ):ℝ)/((10000:ℕ):ℝ))
    (ey2 : y2 = (x28 * y1))
    (ey3 : y3 = (y0 + y2))
    (ey4 : y4 = (u2 * u2))
    : y3 = y4 := by
  rcases lt_or_ge x27 x15 with c0 | c0
  · have h8 : x18 = 20000/196133*u2^(2:ℕ) := by linear_combination ex18 + (x17)*ex12 + (20000/196133)*ex17
    have h9 : x19 = 196133/20000*u5 := by linear_combination ex19 + (u5)*ex11
    have h10 : x20 = 196133/20000*u5^(2:ℕ) := by linear_combination ex20 + (u5)*h9
    have h11 : x21 = 20000/196133*u2^(2:ℕ) - 196133/20000*u5^(2:ℕ) := by linear_combination ex21 + h8 - h10
    have h12 : x22 = 10000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination ex22 + (x21)*ex16 + (1/2)*h11
    have h13 : x30 = -196133/20000*u5 := by linear_combination ex30 + (u5)*ex29
    have h14 : x33 = -196133/20000*u5 := by linear_combination (ex33a c0) + h13
    have h15 : y0 = 38468153689/400000000*u5^(2:ℕ) := by linear_combination ey0 + (x33)*h14 + (-196133/20000*u5)*h14
    have h16 : x28 = 10000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination (ex28a c0) + h12
    have h17 : y2 = u2^(2:ℕ) - 38468153689/400000000*u5^(2:ℕ) := by linear_combination ey2 + (y1)*h16 + (10000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ))*ey1
    have h18 : y3 = u2^(2:ℕ) := by linear_combination ey3 + h15 + h17
    have h19 : y3 = y4 := by linear_combination h18 - ey4
    exact h19
  · have h4 : x13 = 20000/196133*u2 := by linear_combination ex13 + (u2)*ex12
    have h5 : x14 = -20000/196133*u2 + u5 := by linear_combination ex14 - h4
    have h8 : x24 = -1/2*u2 + 196133/40000*u5 := by linear_combination ex24 + (x23)*h5 + (-20000/196133*u2 + u5)*ex23
    have h9 : x25 = 3/2*u2 - 196133/40000*u5 := by linear_combination ex25 - h8
    have h10 : x26 = 2*u2*u5 - 30000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination ex26 + (x25)*h5 + (-20000/196133*u2 + u5)*h9
    have h11 : x31 = -u2 + 196133/20000*u5 := by linear_combination ex31 + (x14)*ex11 + (196133/20000)*h5
    have h12 : x32 = 2*u2 - 196133/20000*u5 := by linear_combination ex32 - h11
    have h13 : x33 = 2*u2 - 196133/20000*u5 := by linear_combination (ex33b c0) + h12
    have h14 : y0 = -196133/5000*u2*u5 + 4*u2^(2:ℕ) + 38468153689/400000000*u5^(2:ℕ) := by linear_combination ey0 + (x33)*h13 + (2*u2 - 196133/20000*u5)*h13
    have h15 : x28 = 2*u2*u5 - 30000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination (ex28b c0) + h10
    have h16 : y2 = 196133/5000*u2*u5 - 3*u2^(2:ℕ) - 38468153689/400000000*u5^(2:ℕ) := by linear_combination ey2 + (y1)*h15 + (2*u2*u5 - 30000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ))*ey1
    have h17 : y3 = u2^(2:ℕ) := by linear_combination ey3 + h14 + h16
    have h18 : y3 = y4 := by linear_combination h17 - ey4
    exact h18

/-- vertical energy is conserved -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 3) * (n 3)) + ((n 2) * (196133/10000:ℝ))) = ((u 2) * (u 2))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 2 7 rfl rfl)]
  exact core2 (g.valR s u 7) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) _ (196133/10000:ℝ) _ _ _ (Graph.row wf s u 0 11 (.lit 0x40239d013a92a305 (196133) 20000) rfl rfl) (Graph.row wf s u 1 12 (.lit 0x3fba1acfea981812 (20000) 196133) rfl rfl) (Graph.row wf s u 2 13 (.bin .mul 7 12) rfl rfl) (Graph.row wf s u 3 14 (.bin .sub 10 13) rfl rfl) (Graph.row wf s u 5 16 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 7 7) rfl rfl) (Graph.row wf s u 7 18 (.bin .mul 12 17) rfl rfl) (Graph.row wf s u 8 19 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 10 19) rfl rfl) (Graph.row wf s u 10 21 (.bin .sub 18 20) rfl rfl) (Graph.row wf s u 11 22 (.bin .mul 16 21) rfl rfl) (Graph.row wf s u 12 23 (.lit 0x40139d013a92a305 (196133) 40000) rfl rfl) (Graph.row wf s u 13 24 (.bin .mul 14 23) rfl rfl) (Graph.row wf s u 14 25 (.bin .sub 7 24) rfl rfl) (Graph.row wf s u 15 26 (.bin .mul 14 25) rfl rfl) (fun h => ite_yes (Graph.row wf s u 17 28 (.ite .gt 15 27 22 26) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 28 (.ite .gt 15 27 22 26) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 18 29 (.lit 0xc0239d013a92a305 (-196133) 20000) rfl rfl) (Graph.row wf s u 19 30 (.bin .mul 10 29) rfl rfl) (Graph.row wf s u 20 31 (.bin .mul 11 14) rfl rfl) (Graph.row wf s u 21 32 (.bin .sub 7 31) rfl rfl) (fun h => ite_yes (Graph.row wf s u 22 33 (.ite .gt 15 27 30 32) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 22 33 (.ite .gt 15 27 30 32) rfl rfl) (not_lt.2 h)) rfl (by norm_num) rfl rfl rfl

theorem core3 (x15 x27 x34 x35 y0 : ℝ)
    (ex27 : x27 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35a : x27 < x15 → x35 = x27)
    (ex35b : x15 ≤ x27 → x35 = x34)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x35 := by
  rcases lt_or_ge x27 x15 with c0 | c0
  · have h8 : x35 = 0 := by linear_combination (ex35a c0) + ex27
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : y0 ≤ x35 := by linear_combination h9 + ey0 - h8
    exact h10
  · have h8 : x35 = 1 := by linear_combination (ex35b c0) + ex34
    have h9 : (0:ℝ) ≤ 1 := by norm_num
    have h10 : y0 ≤ x35 := by linear_combination h9 + ey0 - h8
    exact h10

/-- contact flag is nonnegative -/
def Fact3 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 4)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 15) (g.valR s u 27) (g.valR s u 34) (g.valR s u 35) (0:ℝ) (Graph.row wf s u 16 27 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 23 34 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 24 35 (.ite .gt 15 27 27 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 24 35 (.ite .gt 15 27 27 34) rfl rfl) (not_lt.2 h)) (by norm_num)

theorem core4 (x15 x27 x34 x35 y0 : ℝ)
    (ex27 : x27 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex34 : x34 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex35a : x27 < x15 → x35 = x27)
    (ex35b : x15 ≤ x27 → x35 = x34)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x35 ≤ y0 := by
  rcases lt_or_ge x27 x15 with c0 | c0
  · have h8 : x35 = 0 := by linear_combination (ex35a c0) + ex27
    have h9 : (0:ℝ) ≤ 1 := by norm_num
    have h10 : x35 ≤ y0 := by linear_combination h9 + h8 - ey0
    exact h10
  · have h8 : x35 = 1 := by linear_combination (ex35b c0) + ex34
    have h9 : (0:ℝ) ≤ 0 := by norm_num
    have h10 : x35 ≤ y0 := by linear_combination h9 + h8 - ey0
    exact h10

/-- contact flag is at most one -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 4) ≤ (1:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 15) (g.valR s u 27) (g.valR s u 34) (g.valR s u 35) (1:ℝ) (Graph.row wf s u 16 27 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 23 34 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 24 35 (.ite .gt 15 27 27 34) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 24 35 (.ite .gt 15 27 27 34) rfl rfl) (not_lt.2 h)) (by norm_num)

theorem core5 (u2 u5 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x38 x42 y0 : ℝ)
    (ex11 : x11 = ((196133:ℤ):ℝ)/((20000:ℕ):ℝ))
    (ex12 : x12 = ((20000:ℤ):ℝ)/((196133:ℕ):ℝ))
    (ex13 : x13 = (u2 * x12))
    (ex14 : x14 = (u5 - x13))
    (ex15 : x15 = (-x14))
    (ex16 : x16 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex17 : x17 = (u2 * u2))
    (ex18 : x18 = (x12 * x17))
    (ex19 : x19 = (u5 * x11))
    (ex20 : x20 = (u5 * x19))
    (ex21 : x21 = (x18 - x20))
    (ex22 : x22 = (x16 * x21))
    (ex23 : x23 = ((196133:ℤ):ℝ)/((40000:ℕ):ℝ))
    (ex24 : x24 = (x14 * x23))
    (ex25 : x25 = (u2 - x24))
    (ex26 : x26 = (x14 * x25))
    (ex27 : x27 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28a : x27 < x15 → x28 = x22)
    (ex28b : x15 ≤ x27 → x28 = x26)
    (ex38 : x38 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex42 : x42 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x38 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g10 : x27 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x42 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x28 := by
  rcases lt_or_ge x27 x15 with c0 | c0
  · have h0 : (0:ℝ) ≤ -16 + u2 := by linear_combination g4 - ex38
    have h2 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex27
    have h4 : x13 = 20000/196133*u2 := by linear_combination ex13 + (u2)*ex12
    have h5 : x14 = -20000/196133*u2 + u5 := by linear_combination ex14 - h4
    have h6 : x15 = 20000/196133*u2 - u5 := by linear_combination ex15 - h5
    have h7 : (0:ℝ) < 20000/196133*u2 - u5 := by linear_combination c0 - ex27 + h6
    have h8 : x18 = 20000/196133*u2^(2:ℕ) := by linear_combination ex18 + (x17)*ex12 + (20000/196133)*ex17
    have h9 : x19 = 196133/20000*u5 := by linear_combination ex19 + (u5)*ex11
    have h10 : x20 = 196133/20000*u5^(2:ℕ) := by linear_combination ex20 + (u5)*h9
    have h11 : x21 = 20000/196133*u2^(2:ℕ) - 196133/20000*u5^(2:ℕ) := by linear_combination ex21 + h8 - h10
    have h12 : x22 = 10000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination ex22 + (x21)*ex16 + (1/2)*h11
    have h13 : x28 = 10000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination (ex28a c0) + h12
    have h14 : (0:ℝ) < u2 := by linear_combination h0
    have h15 : (0:ℝ) ≤ 1/2*u2 + 196133/40000*u5 := by linear_combination 1/2*h14 + 196133/40000*h2
    have h16 : (0:ℝ) ≤ 10000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination (mul_nonneg h7.le h15)
    have h17 : y0 ≤ x28 := by linear_combination h16 + ey0 - h13
    exact h17
  · have h0 : (0:ℝ) ≤ -16 + u2 := by linear_combination g4 - ex38
    have h2 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex27
    have h3 : (0:ℝ) ≤ 2 - u5 := by linear_combination g11 + ex42
    have h4 : x13 = 20000/196133*u2 := by linear_combination ex13 + (u2)*ex12
    have h5 : x14 = -20000/196133*u2 + u5 := by linear_combination ex14 - h4
    have h6 : x15 = 20000/196133*u2 - u5 := by linear_combination ex15 - h5
    have h7 : (0:ℝ) ≤ -20000/196133*u2 + u5 := by linear_combination c0 - h6 + ex27
    have h8 : x24 = -1/2*u2 + 196133/40000*u5 := by linear_combination ex24 + (x23)*h5 + (-20000/196133*u2 + u5)*ex23
    have h9 : x25 = 3/2*u2 - 196133/40000*u5 := by linear_combination ex25 - h8
    have h10 : x26 = 2*u2*u5 - 30000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination ex26 + (x25)*h5 + (-20000/196133*u2 + u5)*h9
    have h11 : x28 = 2*u2*u5 - 30000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination (ex28b c0) + h10
    have h12 : (0:ℝ) < u2 := by linear_combination h0
    have h13 : (0:ℝ) ≤ 3/2*u2 - 196133/40000*u5 := by linear_combination 283867/320000*h12 + 196133/640000*(mul_nonneg h12.le h3) + 196133/640000*(mul_nonneg h2 h0)
    have h14 : (0:ℝ) ≤ 2*u2*u5 - 30000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination (mul_nonneg h7 h13)
    have h15 : y0 ≤ x28 := by linear_combination h14 + ey0 - h11
    exact h15

/-- height is nonnegative -/
def Fact5 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 2)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 7) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 38) (g.valR s u 42) (0:ℝ) (Graph.row wf s u 0 11 (.lit 0x40239d013a92a305 (196133) 20000) rfl rfl) (Graph.row wf s u 1 12 (.lit 0x3fba1acfea981812 (20000) 196133) rfl rfl) (Graph.row wf s u 2 13 (.bin .mul 7 12) rfl rfl) (Graph.row wf s u 3 14 (.bin .sub 10 13) rfl rfl) (Graph.row wf s u 4 15 (.una .neg 14) rfl rfl) (Graph.row wf s u 5 16 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 7 7) rfl rfl) (Graph.row wf s u 7 18 (.bin .mul 12 17) rfl rfl) (Graph.row wf s u 8 19 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 10 19) rfl rfl) (Graph.row wf s u 10 21 (.bin .sub 18 20) rfl rfl) (Graph.row wf s u 11 22 (.bin .mul 16 21) rfl rfl) (Graph.row wf s u 12 23 (.lit 0x40139d013a92a305 (196133) 40000) rfl rfl) (Graph.row wf s u 13 24 (.bin .mul 14 23) rfl rfl) (Graph.row wf s u 14 25 (.bin .sub 7 24) rfl rfl) (Graph.row wf s u 15 26 (.bin .mul 14 25) rfl rfl) (Graph.row wf s u 16 27 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 17 28 (.ite .gt 15 27 22 26) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 28 (.ite .gt 15 27 22 26) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 38 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 31 42 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 4 ⟨.ge, 7, 38⟩ rfl) (h.get 10 ⟨.ge, 10, 27⟩ rfl) (h.get 11 ⟨.le, 10, 42⟩ rfl) (by norm_num)

theorem core6 (u2 u5 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x38 x42 y0 y1 y2 : ℝ)
    (ex11 : x11 = ((196133:ℤ):ℝ)/((20000:ℕ):ℝ))
    (ex12 : x12 = ((20000:ℤ):ℝ)/((196133:ℕ):ℝ))
    (ex13 : x13 = (u2 * x12))
    (ex14 : x14 = (u5 - x13))
    (ex15 : x15 = (-x14))
    (ex16 : x16 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex17 : x17 = (u2 * u2))
    (ex18 : x18 = (x12 * x17))
    (ex19 : x19 = (u5 * x11))
    (ex20 : x20 = (u5 * x19))
    (ex21 : x21 = (x18 - x20))
    (ex22 : x22 = (x16 * x21))
    (ex23 : x23 = ((196133:ℤ):ℝ)/((40000:ℕ):ℝ))
    (ex24 : x24 = (x14 * x23))
    (ex25 : x25 = (u2 - x24))
    (ex26 : x26 = (x14 * x25))
    (ex27 : x27 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28a : x27 < x15 → x28 = x22)
    (ex28b : x15 ≤ x27 → x28 = x26)
    (ex38 : x38 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex42 : x42 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x38 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g10 : x27 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x42 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u2 * u2))
    (ey1 : y1 = ((10000:ℤ):ℝ)/((196133:ℕ):ℝ))
    (ey2 : y2 = (y0 * y1))
    : x28 ≤ y2 := by
  rcases lt_or_ge x27 x15 with c0 | c0
  · have h8 : x18 = 20000/196133*u2^(2:ℕ) := by linear_combination ex18 + (x17)*ex12 + (20000/196133)*ex17
    have h9 : x19 = 196133/20000*u5 := by linear_combination ex19 + (u5)*ex11
    have h10 : x20 = 196133/20000*u5^(2:ℕ) := by linear_combination ex20 + (u5)*h9
    have h11 : x21 = 20000/196133*u2^(2:ℕ) - 196133/20000*u5^(2:ℕ) := by linear_combination ex21 + h8 - h10
    have h12 : x22 = 10000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination ex22 + (x21)*ex16 + (1/2)*h11
    have h13 : x28 = 10000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination (ex28a c0) + h12
    have h14 : y2 = 10000/196133*u2^(2:ℕ) := by linear_combination ey2 + (y1)*ey0 + (u2^(2:ℕ))*ey1
    have h15 : (0:ℝ) ≤ 196133/40000*u5^(2:ℕ) := by linear_combination 196133/40000*(sq_nonneg (u5^(1:ℕ)))
    have h16 : x28 ≤ y2 := by linear_combination h15 + h13 - h14
    exact h16
  · have h0 : (0:ℝ) ≤ -16 + u2 := by linear_combination g4 - ex38
    have h2 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex27
    have h3 : (0:ℝ) ≤ 2 - u5 := by linear_combination g11 + ex42
    have h4 : x13 = 20000/196133*u2 := by linear_combination ex13 + (u2)*ex12
    have h5 : x14 = -20000/196133*u2 + u5 := by linear_combination ex14 - h4
    have h6 : x15 = 20000/196133*u2 - u5 := by linear_combination ex15 - h5
    have h7 : (0:ℝ) ≤ -20000/196133*u2 + u5 := by linear_combination c0 - h6 + ex27
    have h8 : x24 = -1/2*u2 + 196133/40000*u5 := by linear_combination ex24 + (x23)*h5 + (-20000/196133*u2 + u5)*ex23
    have h9 : x25 = 3/2*u2 - 196133/40000*u5 := by linear_combination ex25 - h8
    have h10 : x26 = 2*u2*u5 - 30000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination ex26 + (x25)*h5 + (-20000/196133*u2 + u5)*h9
    have h11 : x28 = 2*u2*u5 - 30000/196133*u2^(2:ℕ) - 196133/40000*u5^(2:ℕ) := by linear_combination (ex28b c0) + h10
    have h12 : y2 = 10000/196133*u2^(2:ℕ) := by linear_combination ey2 + (y1)*ey0 + (u2^(2:ℕ))*ey1
    have h13 : (0:ℝ) < u2 := by linear_combination h0
    have h14 : (0:ℝ) ≤ -2*u2*u5 + 40000/196133*u2^(2:ℕ) + 196133/40000*u5^(2:ℕ) := by linear_combination 51601/3138128*(pow_pos h13 2) + 3/32*(mul_nonneg (pow_pos h13 2).le h3) + 3/32*(mul_nonneg (mul_nonneg h13.le h2) h0) + 196133/40000*(mul_nonneg h2 h7)
    have h15 : x28 ≤ y2 := by linear_combination h14 + h11 - h12
    exact h15

/-- height is bounded by release height -/
def Fact6 (s u n : Nat → ℝ) : Prop := (n 2) ≤ (((u 2) * (u 2)) * (10000/196133:ℝ))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 2 7 rfl rfl)]
  exact core6 (g.valR s u 7) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 38) (g.valR s u 42) _ (10000/196133:ℝ) _ (Graph.row wf s u 0 11 (.lit 0x40239d013a92a305 (196133) 20000) rfl rfl) (Graph.row wf s u 1 12 (.lit 0x3fba1acfea981812 (20000) 196133) rfl rfl) (Graph.row wf s u 2 13 (.bin .mul 7 12) rfl rfl) (Graph.row wf s u 3 14 (.bin .sub 10 13) rfl rfl) (Graph.row wf s u 4 15 (.una .neg 14) rfl rfl) (Graph.row wf s u 5 16 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 17 (.bin .mul 7 7) rfl rfl) (Graph.row wf s u 7 18 (.bin .mul 12 17) rfl rfl) (Graph.row wf s u 8 19 (.bin .mul 10 11) rfl rfl) (Graph.row wf s u 9 20 (.bin .mul 10 19) rfl rfl) (Graph.row wf s u 10 21 (.bin .sub 18 20) rfl rfl) (Graph.row wf s u 11 22 (.bin .mul 16 21) rfl rfl) (Graph.row wf s u 12 23 (.lit 0x40139d013a92a305 (196133) 40000) rfl rfl) (Graph.row wf s u 13 24 (.bin .mul 14 23) rfl rfl) (Graph.row wf s u 14 25 (.bin .sub 7 24) rfl rfl) (Graph.row wf s u 15 26 (.bin .mul 14 25) rfl rfl) (Graph.row wf s u 16 27 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 17 28 (.ite .gt 15 27 22 26) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 28 (.ite .gt 15 27 22 26) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 38 (.lit 0x4030000000000000 (16) 1) rfl rfl) (Graph.row wf s u 31 42 (.lit 0x4000000000000000 (2) 1) rfl rfl) (h.get 4 ⟨.ge, 7, 38⟩ rfl) (h.get 10 ⟨.ge, 10, 27⟩ rfl) (h.get 11 ⟨.le, 10, 42⟩ rfl) rfl (by norm_num) rfl

theorem core7 (u2 u5 x11 x12 x13 x14 x15 x27 x29 x30 x31 x32 x33 x38 : ℝ)
    (ex11 : x11 = ((196133:ℤ):ℝ)/((20000:ℕ):ℝ))
    (ex12 : x12 = ((20000:ℤ):ℝ)/((196133:ℕ):ℝ))
    (ex13 : x13 = (u2 * x12))
    (ex14 : x14 = (u5 - x13))
    (ex15 : x15 = (-x14))
    (ex27 : x27 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = ((-196133:ℤ):ℝ)/((20000:ℕ):ℝ))
    (ex30 : x30 = (u5 * x29))
    (ex31 : x31 = (x11 * x14))
    (ex32 : x32 = (u2 - x31))
    (ex33a : x27 < x15 → x33 = x30)
    (ex33b : x15 ≤ x27 → x33 = x32)
    (ex38 : x38 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x38 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g10 : x27 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    : x33 ≤ u2 := by
  rcases lt_or_ge x27 x15 with c0 | c0
  · have h0 : (0:ℝ) ≤ -16 + u2 := by linear_combination g4 - ex38
    have h2 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex27
    have h8 : x30 = -196133/20000*u5 := by linear_combination ex30 + (u5)*ex29
    have h9 : x33 = -196133/20000*u5 := by linear_combination (ex33a c0) + h8
    have h10 : (0:ℝ) < u2 := by linear_combination h0
    have h11 : (0:ℝ) ≤ u2 + 196133/20000*u5 := by linear_combination h10 + 196133/20000*h2
    have h12 : x33 ≤ u2 := by linear_combination h11 + h9
    exact h12
  · have h4 : x13 = 20000/196133*u2 := by linear_combination ex13 + (u2)*ex12
    have h5 : x14 = -20000/196133*u2 + u5 := by linear_combination ex14 - h4
    have h6 : x15 = 20000/196133*u2 - u5 := by linear_combination ex15 - h5
    have h7 : (0:ℝ) ≤ -20000/196133*u2 + u5 := by linear_combination c0 - h6 + ex27
    have h8 : x31 = -u2 + 196133/20000*u5 := by linear_combination ex31 + (x14)*ex11 + (196133/20000)*h5
    have h9 : x32 = 2*u2 - 196133/20000*u5 := by linear_combination ex32 - h8
    have h10 : x33 = 2*u2 - 196133/20000*u5 := by linear_combination (ex33b c0) + h9
    have h11 : (0:ℝ) ≤ -u2 + 196133/20000*u5 := by linear_combination 196133/20000*h7
    have h12 : x33 ≤ u2 := by linear_combination h11 + h10
    exact h12

/-- vertical speed is no greater than v -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 3) ≤ (u 2)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 2 7 rfl rfl)]
  exact core7 (g.valR s u 7) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 27) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 38) (Graph.row wf s u 0 11 (.lit 0x40239d013a92a305 (196133) 20000) rfl rfl) (Graph.row wf s u 1 12 (.lit 0x3fba1acfea981812 (20000) 196133) rfl rfl) (Graph.row wf s u 2 13 (.bin .mul 7 12) rfl rfl) (Graph.row wf s u 3 14 (.bin .sub 10 13) rfl rfl) (Graph.row wf s u 4 15 (.una .neg 14) rfl rfl) (Graph.row wf s u 16 27 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 18 29 (.lit 0xc0239d013a92a305 (-196133) 20000) rfl rfl) (Graph.row wf s u 19 30 (.bin .mul 10 29) rfl rfl) (Graph.row wf s u 20 31 (.bin .mul 11 14) rfl rfl) (Graph.row wf s u 21 32 (.bin .sub 7 31) rfl rfl) (fun h => ite_yes (Graph.row wf s u 22 33 (.ite .gt 15 27 30 32) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 22 33 (.ite .gt 15 27 30 32) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 38 (.lit 0x4030000000000000 (16) 1) rfl rfl) (h.get 4 ⟨.ge, 7, 38⟩ rfl) (h.get 10 ⟨.ge, 10, 27⟩ rfl)

theorem core8 (u2 u5 x11 x12 x13 x14 x15 x27 x29 x30 x31 x32 x33 x38 y0 y1 : ℝ)
    (ex11 : x11 = ((196133:ℤ):ℝ)/((20000:ℕ):ℝ))
    (ex12 : x12 = ((20000:ℤ):ℝ)/((196133:ℕ):ℝ))
    (ex13 : x13 = (u2 * x12))
    (ex14 : x14 = (u5 - x13))
    (ex29 : x29 = ((-196133:ℤ):ℝ)/((20000:ℕ):ℝ))
    (ex30 : x30 = (u5 * x29))
    (ex31 : x31 = (x11 * x14))
    (ex32 : x32 = (u2 - x31))
    (ex33a : x27 < x15 → x33 = x30)
    (ex33b : x15 ≤ x27 → x33 = x32)
    (ex38 : x38 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x38 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-196133:ℤ):ℝ)/((20000:ℕ):ℝ))
    (ey1 : y1 = (u5 * y0))
    : y1 ≤ x33 := by
  rcases lt_or_ge x27 x15 with c0 | c0
  · have h8 : y1 = -196133/20000*u5 := by linear_combination ey1 + (u5)*ey0
    have h9 : x30 = -196133/20000*u5 := by linear_combination ex30 + (u5)*ex29
    have h10 : x33 = -196133/20000*u5 := by linear_combination (ex33a c0) + h9
    have h11 : (0:ℝ) ≤ 0 := by norm_num
    have h12 : y1 ≤ x33 := by linear_combination h11 + h8 - h10
    exact h12
  · have h0 : (0:ℝ) ≤ -16 + u2 := by linear_combination g4 - ex38
    have h4 : x13 = 20000/196133*u2 := by linear_combination ex13 + (u2)*ex12
    have h5 : x14 = -20000/196133*u2 + u5 := by linear_combination ex14 - h4
    have h8 : y1 = -196133/20000*u5 := by linear_combination ey1 + (u5)*ey0
    have h9 : x31 = -u2 + 196133/20000*u5 := by linear_combination ex31 + (x14)*ex11 + (196133/20000)*h5
    have h10 : x32 = 2*u2 - 196133/20000*u5 := by linear_combination ex32 - h9
    have h11 : x33 = 2*u2 - 196133/20000*u5 := by linear_combination (ex33b c0) + h10
    have h12 : (0:ℝ) ≤ 2*u2 := by linear_combination 2*h0
    have h13 : y1 ≤ x33 := by linear_combination h12 + h8 - h11
    exact h13

/-- vertical speed is no lower than free fall -/
def Fact8 (s u n : Nat → ℝ) : Prop := ((u 5) * (-196133/20000:ℝ)) ≤ (n 3)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.input wf s u 5 10 rfl rfl)]
  exact core8 (g.valR s u 7) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 27) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 38) (-196133/20000:ℝ) _ (Graph.row wf s u 0 11 (.lit 0x40239d013a92a305 (196133) 20000) rfl rfl) (Graph.row wf s u 1 12 (.lit 0x3fba1acfea981812 (20000) 196133) rfl rfl) (Graph.row wf s u 2 13 (.bin .mul 7 12) rfl rfl) (Graph.row wf s u 3 14 (.bin .sub 10 13) rfl rfl) (Graph.row wf s u 18 29 (.lit 0xc0239d013a92a305 (-196133) 20000) rfl rfl) (Graph.row wf s u 19 30 (.bin .mul 10 29) rfl rfl) (Graph.row wf s u 20 31 (.bin .mul 11 14) rfl rfl) (Graph.row wf s u 21 32 (.bin .sub 7 31) rfl rfl) (fun h => ite_yes (Graph.row wf s u 22 33 (.ite .gt 15 27 30 32) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 22 33 (.ite .gt 15 27 30 32) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 27 38 (.lit 0x4030000000000000 (16) 1) rfl rfl) (h.get 4 ⟨.ge, 7, 38⟩ rfl) (by norm_num) rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s) ∧
    Fact8 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h⟩

def gPlan : Near.Plan := (.cut [.fwd 11 32] (14) (-1) (.leaf [.fwd 15 1, .fwd 24 3, .fwd 28 1, .fwd 31 3, .fwd 35 1]) (.leaf [.back 14, .back 13, .fwd 13 3, .fwd 17 6, .fwd 24 3, .fwd 28 1, .fwd 30 4]))
def gStep : StepCert := ⟨640, gPlan, [(0, 0, 0), (1, 0, 0), (2, 587935, 64), (3, 484305, 66), (4, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0)], [(17, 544925, 69), (22, 544925, 69), (24, 544925, 69)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (587935, 64), (484305, 66), (0, 0)], [(17, 544925, 69), (22, 544925, 69), (24, 544925, 69)], 1, [(0, 0), (0, 0), (587935, 64), (484305, 66), (0, 0)], [(17, 544925, 69), (22, 544925, 69), (24, 544925, 69)]⟩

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
def stepSource : Source := ⟨5, 5, 1, [
    .lit 0x40239d013a92a305 (196133) 20000,
    .inp 2,
    .act 0,
    .lit 0x3fba1acfea981812 (20000) 196133,
    .bin .mul 1 3,
    .bin .sub 2 4,
    .una .neg 5,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 6 7 7 8,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 1 1,
    .bin .mul 3 11,
    .bin .mul 0 2,
    .bin .mul 2 13,
    .bin .sub 12 14,
    .bin .mul 10 15,
    .lit 0x40139d013a92a305 (196133) 40000,
    .bin .mul 5 17,
    .bin .sub 1 18,
    .bin .mul 5 19,
    .ite .gt 6 7 16 20,
    .lit 0xc0239d013a92a305 (-196133) 20000,
    .bin .mul 2 22,
    .bin .mul 0 5,
    .bin .sub 1 24,
    .ite .gt 6 7 23 25,
    .inp 0,
    .inp 1,
    .inp 3,
    .inp 4,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4040000000000000 (32) 1,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x4010000000000000 (4) 1,
    .lit 0x4000000000000000 (2) 1],
  [27, 28, 21, 26, 9], [⟨.ge, 27, 31⟩, ⟨.le, 27, 32⟩, ⟨.ge, 28, 31⟩, ⟨.le, 28, 32⟩, ⟨.ge, 1, 33⟩, ⟨.le, 1, 34⟩, ⟨.ge, 29, 8⟩, ⟨.le, 29, 32⟩, ⟨.ge, 30, 35⟩, ⟨.le, 30, 36⟩, ⟨.ge, 2, 7⟩, ⟨.le, 2, 37⟩]⟩
def stepIds : List Nat := [11, 7, 10, 12, 13, 14, 15, 27, 34, 35, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 5, 6, 8, 9, 36, 37, 38, 39, 40, 41, 42]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
