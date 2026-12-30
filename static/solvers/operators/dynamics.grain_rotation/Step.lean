import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨6, 2, [
    .bin .mul 0 6,
    .bin .mul 2 7,
    .bin .sub 8 9,
    .bin .mul 0 7,
    .bin .mul 2 6,
    .bin .add 11 12,
    .bin .mul 3 6,
    .bin .mul 5 7,
    .bin .sub 14 15,
    .bin .mul 3 7,
    .bin .mul 5 6,
    .bin .add 17 18,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [10, 1, 13, 16, 4, 19], [⟨.ge, 0, 20⟩, ⟨.le, 0, 21⟩, ⟨.ge, 1, 20⟩, ⟨.le, 1, 21⟩, ⟨.ge, 2, 20⟩, ⟨.le, 2, 21⟩, ⟨.ge, 3, 22⟩, ⟨.le, 3, 23⟩, ⟨.ge, 4, 22⟩, ⟨.le, 4, 23⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 23⟩, ⟨.ge, 6, 24⟩, ⟨.le, 6, 25⟩, ⟨.ge, 7, 24⟩, ⟨.le, 7, 25⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 94, 111, 36, [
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
    .madw 7 1 48 5,
    .ldF 107 7 0,
    .ldF 22 7 8,
    .ldF 108 7 16,
    .ldF 109 7 24,
    .ldF 25 7 32,
    .ldF 110 7 40,
    .cvta 15 2,
    .madw 17 1 16 15,
    .ldF 27 17 0,
    .ldF 28 17 8,
    .immF 30 13839561654909534208,
    .bit .ge 15 22 30,
    .imm32 93 1,
    .and32 16 93 15,
    .immF 32 4616189618054758400,
    .bit .le 19 22 32,
    .and32 20 16 19,
    .immF 34 13844065254536904704,
    .bit .ge 23 25 34,
    .and32 24 20 23,
    .immF 36 4620693217682128896,
    .bit .le 27 25 36,
    .and32 28 24 27,
    .immF 42 13830554455654793216,
    .bit .ge 31 27 42,
    .and32 32 28 31,
    .immF 44 4607182418800017408,
    .bit .le 35 27 44,
    .and32 36 32 35,
    .bit .ge 39 28 42,
    .and32 40 36 39,
    .bit .le 43 28 44,
    .and32 44 40 43,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 93 1,
    .imm32 91 0,
    .movF 103 110,
    .movF 104 109,
    .movF 105 108,
    .movF 106 107], .next⟩,
  ⟨some 3, true, [
    .and32 50 93 44,
    .bin .mul 45 106 27,
    .bin .mul 48 105 28,
    .bin .sub 107 45 48,
    .bin .mul 54 106 28,
    .bin .mul 57 105 27,
    .bin .add 108 54 57,
    .bin .mul 63 104 27,
    .bin .mul 66 103 28,
    .bin .sub 109 63 66,
    .bin .mul 72 104 28,
    .bin .mul 75 103 27,
    .bin .add 110 72 75,
    .immF 86 13839561654909534208,
    .bit .ge 53 106 86,
    .and32 54 50 53,
    .immF 88 4616189618054758400,
    .bit .le 57 106 88,
    .and32 58 54 57,
    .bit .ge 61 105 86,
    .and32 62 58 61,
    .bit .le 65 105 88,
    .and32 66 62 65,
    .immF 94 13844065254536904704,
    .bit .ge 69 104 94,
    .and32 70 66 69,
    .immF 96 4620693217682128896,
    .bit .le 73 104 96,
    .and32 74 70 73,
    .bit .ge 77 103 94,
    .and32 78 74 77,
    .bit .le 81 103 96,
    .and32 93 78 81,
    .add32 91 91 1,
    .setpR .lt 3 91 8,
    .movF 103 110,
    .movF 104 109,
    .movF 105 108,
    .movF 106 107], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 21 3,
    .madw 23 1 48 21,
    .cvta 25 4,
    .madw 27 1 4 25,
    .stF 23 0 107,
    .stF 23 8 22,
    .stF 23 16 108,
    .stF 23 24 109,
    .stF 23 32 25,
    .stF 23 40 110,
    .st32 27 0 93], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 4, 6, 7, 20, 21, 22, 23, 24, 25],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 0, 0, 6, 7, 0, 2, 0, 0, 0, 3, 0, 0, 8, 0, 0, 9, 0, 0, 12, 0, 0, 13, 0, 14, 0, 15, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0, 0, 0, 0, 1, 0, 4, 0, 5, 0, 0, 6, 0, 0, 7, 0, 10, 0, 11, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(106, (.val 0)), (27, (.val 6)), (105, (.val 2)), (28, (.val 7)), (104, (.val 3)), (103, (.val 5)), (22, (.val 1)), (25, (.val 4))], [(93, (.flg true 0)), (44, (.flg false 62220)), (91, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(107, (.val 0)), (22, (.val 1)), (108, (.val 2)), (109, (.val 3)), (25, (.val 4)), (110, (.val 5))], [(1, .env), (93, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s1 s2 u0 u1 x8 x9 x10 x11 x12 x13 n1 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex8 : x8 = (s0 * u0))
    (ex9 : x9 = (s2 * u1))
    (ex10 : x10 = (x8 - x9))
    (ex11 : x11 = (s0 * u1))
    (ex12 : x12 = (s2 * u0))
    (ex13 : x13 = (x11 + x12))
    (en1 : n1 = s1)
    (ey0 : y0 = (x10 * x10))
    (ey1 : y1 = (n1 * n1))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x13 * x13))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u0 * u0))
    (ey6 : y6 = (u1 * u1))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s0 * s0))
    (ey9 : y9 = (s2 * s2))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (s1 * s1))
    (ey12 : y12 = (y7 * y10))
    (ey13 : y13 = (y11 + y12))
    : y4 = y13 := by
  have h10 : x10 = s0*u0 - s2*u1 := by linear_combination ex10 + ex8 - ex9
  have h11 : x13 = s0*u1 + s2*u0 := by linear_combination ex13 + ex11 + ex12
  have h12 : y0 = -2*s0*s2*u0*u1 + s0^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey0 + (x10)*h10 + (s0*u0 - s2*u1)*h10
  have h13 : y1 = s1^(2:ℕ) := by linear_combination ey1 + (n1)*en1 + (s1)*en1
  have h14 : y2 = -2*s0*s2*u0*u1 + s0^(2:ℕ)*u0^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey2 + h12 + h13
  have h15 : y3 = 2*s0*s2*u0*u1 + s0^(2:ℕ)*u1^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey3 + (x13)*h11 + (s0*u1 + s2*u0)*h11
  have h16 : y7 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
  have h17 : y10 = s0^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey10 + ey8 + ey9
  have h18 : y12 = s0^(2:ℕ)*u0^(2:ℕ) + s0^(2:ℕ)*u1^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey12 + (y10)*h16 + (u0^(2:ℕ) + u1^(2:ℕ))*h17
  have h19 : y4 = s0^(2:ℕ)*u0^(2:ℕ) + s0^(2:ℕ)*u1^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey4 + h14 + h15
  have h20 : y13 = s0^(2:ℕ)*u0^(2:ℕ) + s0^(2:ℕ)*u1^(2:ℕ) + s1^(2:ℕ) + s2^(2:ℕ)*u0^(2:ℕ) + s2^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey13 + ey11 + h18
  have h21 : y4 = y13 := by linear_combination h19 - h20
  exact h21

/-- position squared norm -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((((n 0) * (n 0)) + ((n 1) * (n 1))) + ((n 2) * (n 2))) = (((s 1) * (s 1)) + ((((u 0) * (u 0)) + ((u 1) * (u 1))) * (((s 0) * (s 0)) + ((s 2) * (s 2)))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 6 rfl rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 0 6) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 2 7) rfl rfl) (Graph.row wf s u 2 10 (.bin .sub 8 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 0 7) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 2 6) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 s1 s2 u0 u1 x8 x9 x10 x11 x12 x13 n1 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ)
    (ex8 : x8 = (s0 * u0))
    (ex9 : x9 = (s2 * u1))
    (ex10 : x10 = (x8 - x9))
    (ex11 : x11 = (s0 * u1))
    (ex12 : x12 = (s2 * u0))
    (ex13 : x13 = (x11 + x12))
    (en1 : n1 = s1)
    (ey0 : y0 = (s0 * x10))
    (ey1 : y1 = (s1 * n1))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (s2 * x13))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s0 * s0))
    (ey6 : y6 = (s2 * s2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s1 * s1))
    (ey9 : y9 = (u0 * y7))
    (ey10 : y10 = (y8 + y9))
    : y4 = y10 := by
  have h10 : x10 = s0*u0 - s2*u1 := by linear_combination ex10 + ex8 - ex9
  have h11 : x13 = s0*u1 + s2*u0 := by linear_combination ex13 + ex11 + ex12
  have h12 : y0 = -s0*s2*u1 + s0^(2:ℕ)*u0 := by linear_combination ey0 + (s0)*h10
  have h13 : y1 = s1^(2:ℕ) := by linear_combination ey1 + (s1)*en1
  have h14 : y2 = -s0*s2*u1 + s0^(2:ℕ)*u0 + s1^(2:ℕ) := by linear_combination ey2 + h12 + h13
  have h15 : y3 = s0*s2*u1 + s2^(2:ℕ)*u0 := by linear_combination ey3 + (s2)*h11
  have h16 : y7 = s0^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
  have h17 : y9 = s0^(2:ℕ)*u0 + s2^(2:ℕ)*u0 := by linear_combination ey9 + (u0)*h16
  have h18 : y4 = s0^(2:ℕ)*u0 + s1^(2:ℕ) + s2^(2:ℕ)*u0 := by linear_combination ey4 + h14 + h15
  have h19 : y10 = s0^(2:ℕ)*u0 + s1^(2:ℕ) + s2^(2:ℕ)*u0 := by linear_combination ey10 + ey8 + h17
  have h20 : y4 = y10 := by linear_combination h18 - h19
  exact h20

/-- position projection -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((((s 0) * (n 0)) + ((s 1) * (n 1))) + ((s 2) * (n 2))) = (((s 1) * (s 1)) + ((u 0) * (((s 0) * (s 0)) + ((s 2) * (s 2)))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 0 6 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 0 6) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 2 7) rfl rfl) (Graph.row wf s u 2 10 (.bin .sub 8 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 0 7) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 2 6) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s0 s2 u0 u1 x8 x9 x10 x11 x12 x13 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex8 : x8 = (s0 * u0))
    (ex9 : x9 = (s2 * u1))
    (ex10 : x10 = (x8 - x9))
    (ex11 : x11 = (s0 * u1))
    (ex12 : x12 = (s2 * u0))
    (ex13 : x13 = (x11 + x12))
    (ey0 : y0 = (s0 * x13))
    (ey1 : y1 = (s2 * x10))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s0 * s0))
    (ey4 : y4 = (s2 * s2))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (u1 * y5))
    : y2 = y6 := by
  have h8 : x10 = s0*u0 - s2*u1 := by linear_combination ex10 + ex8 - ex9
  have h9 : x13 = s0*u1 + s2*u0 := by linear_combination ex13 + ex11 + ex12
  have h10 : y0 = s0*s2*u0 + s0^(2:ℕ)*u1 := by linear_combination ey0 + (s0)*h9
  have h11 : y1 = s0*s2*u0 - s2^(2:ℕ)*u1 := by linear_combination ey1 + (s2)*h8
  have h12 : y5 = s0^(2:ℕ) + s2^(2:ℕ) := by linear_combination ey5 + ey3 + ey4
  have h13 : y2 = s0^(2:ℕ)*u1 + s2^(2:ℕ)*u1 := by linear_combination ey2 + h10 - h11
  have h14 : y6 = s0^(2:ℕ)*u1 + s2^(2:ℕ)*u1 := by linear_combination ey6 + (u1)*h12
  have h15 : y2 = y6 := by linear_combination h13 - h14
  exact h15

/-- position signed turn -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((s 0) * (n 2)) - ((s 2) * (n 0))) = ((u 1) * (((s 0) * (s 0)) + ((s 2) * (s 2))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 1 7 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 2) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 0 6) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 2 7) rfl rfl) (Graph.row wf s u 2 10 (.bin .sub 8 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 0 7) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 2 6) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s3 s4 s5 u0 u1 x14 x15 x16 x17 x18 x19 n4 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex14 : x14 = (s3 * u0))
    (ex15 : x15 = (s5 * u1))
    (ex16 : x16 = (x14 - x15))
    (ex17 : x17 = (s3 * u1))
    (ex18 : x18 = (s5 * u0))
    (ex19 : x19 = (x17 + x18))
    (en4 : n4 = s4)
    (ey0 : y0 = (x16 * x16))
    (ey1 : y1 = (n4 * n4))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x19 * x19))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u0 * u0))
    (ey6 : y6 = (u1 * u1))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s3 * s3))
    (ey9 : y9 = (s5 * s5))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (s4 * s4))
    (ey12 : y12 = (y7 * y10))
    (ey13 : y13 = (y11 + y12))
    : y4 = y13 := by
  have h10 : x16 = s3*u0 - s5*u1 := by linear_combination ex16 + ex14 - ex15
  have h11 : x19 = s3*u1 + s5*u0 := by linear_combination ex19 + ex17 + ex18
  have h12 : y0 = -2*s3*s5*u0*u1 + s3^(2:ℕ)*u0^(2:ℕ) + s5^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey0 + (x16)*h10 + (s3*u0 - s5*u1)*h10
  have h13 : y1 = s4^(2:ℕ) := by linear_combination ey1 + (n4)*en4 + (s4)*en4
  have h14 : y2 = -2*s3*s5*u0*u1 + s3^(2:ℕ)*u0^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey2 + h12 + h13
  have h15 : y3 = 2*s3*s5*u0*u1 + s3^(2:ℕ)*u1^(2:ℕ) + s5^(2:ℕ)*u0^(2:ℕ) := by linear_combination ey3 + (x19)*h11 + (s3*u1 + s5*u0)*h11
  have h16 : y7 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
  have h17 : y10 = s3^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey10 + ey8 + ey9
  have h18 : y12 = s3^(2:ℕ)*u0^(2:ℕ) + s3^(2:ℕ)*u1^(2:ℕ) + s5^(2:ℕ)*u0^(2:ℕ) + s5^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey12 + (y10)*h16 + (u0^(2:ℕ) + u1^(2:ℕ))*h17
  have h19 : y4 = s3^(2:ℕ)*u0^(2:ℕ) + s3^(2:ℕ)*u1^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ)*u0^(2:ℕ) + s5^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey4 + h14 + h15
  have h20 : y13 = s3^(2:ℕ)*u0^(2:ℕ) + s3^(2:ℕ)*u1^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ)*u0^(2:ℕ) + s5^(2:ℕ)*u1^(2:ℕ) := by linear_combination ey13 + ey11 + h18
  have h21 : y4 = y13 := by linear_combination h19 - h20
  exact h21

/-- velocity squared norm -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((((n 3) * (n 3)) + ((n 4) * (n 4))) + ((n 5) * (n 5))) = (((s 4) * (s 4)) + ((((u 0) * (u 0)) + ((u 1) * (u 1))) * (((s 3) * (s 3)) + ((s 5) * (s 5)))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 0 6 rfl rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 5 rfl)]
  exact core3 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 6 14 (.bin .mul 3 6) rfl rfl) (Graph.row wf s u 7 15 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 8 16 (.bin .sub 14 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .mul 3 7) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 5 6) rfl rfl) (Graph.row wf s u 11 19 (.bin .add 17 18) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s3 s4 s5 u0 u1 x14 x15 x16 x17 x18 x19 n4 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ)
    (ex14 : x14 = (s3 * u0))
    (ex15 : x15 = (s5 * u1))
    (ex16 : x16 = (x14 - x15))
    (ex17 : x17 = (s3 * u1))
    (ex18 : x18 = (s5 * u0))
    (ex19 : x19 = (x17 + x18))
    (en4 : n4 = s4)
    (ey0 : y0 = (s3 * x16))
    (ey1 : y1 = (s4 * n4))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (s5 * x19))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s3 * s3))
    (ey6 : y6 = (s5 * s5))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s4 * s4))
    (ey9 : y9 = (u0 * y7))
    (ey10 : y10 = (y8 + y9))
    : y4 = y10 := by
  have h10 : x16 = s3*u0 - s5*u1 := by linear_combination ex16 + ex14 - ex15
  have h11 : x19 = s3*u1 + s5*u0 := by linear_combination ex19 + ex17 + ex18
  have h12 : y0 = -s3*s5*u1 + s3^(2:ℕ)*u0 := by linear_combination ey0 + (s3)*h10
  have h13 : y1 = s4^(2:ℕ) := by linear_combination ey1 + (s4)*en4
  have h14 : y2 = -s3*s5*u1 + s3^(2:ℕ)*u0 + s4^(2:ℕ) := by linear_combination ey2 + h12 + h13
  have h15 : y3 = s3*s5*u1 + s5^(2:ℕ)*u0 := by linear_combination ey3 + (s5)*h11
  have h16 : y7 = s3^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
  have h17 : y9 = s3^(2:ℕ)*u0 + s5^(2:ℕ)*u0 := by linear_combination ey9 + (u0)*h16
  have h18 : y4 = s3^(2:ℕ)*u0 + s4^(2:ℕ) + s5^(2:ℕ)*u0 := by linear_combination ey4 + h14 + h15
  have h19 : y10 = s3^(2:ℕ)*u0 + s4^(2:ℕ) + s5^(2:ℕ)*u0 := by linear_combination ey10 + ey8 + h17
  have h20 : y4 = y10 := by linear_combination h18 - h19
  exact h20

/-- velocity projection -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((((s 3) * (n 3)) + ((s 4) * (n 4))) + ((s 5) * (n 5))) = (((s 4) * (s 4)) + ((u 0) * (((s 3) * (s 3)) + ((s 5) * (s 5)))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 0 6 rfl rfl)]
  exact core4 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 6 14 (.bin .mul 3 6) rfl rfl) (Graph.row wf s u 7 15 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 8 16 (.bin .sub 14 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .mul 3 7) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 5 6) rfl rfl) (Graph.row wf s u 11 19 (.bin .add 17 18) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (s3 s5 u0 u1 x14 x15 x16 x17 x18 x19 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex14 : x14 = (s3 * u0))
    (ex15 : x15 = (s5 * u1))
    (ex16 : x16 = (x14 - x15))
    (ex17 : x17 = (s3 * u1))
    (ex18 : x18 = (s5 * u0))
    (ex19 : x19 = (x17 + x18))
    (ey0 : y0 = (s3 * x19))
    (ey1 : y1 = (s5 * x16))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (s3 * s3))
    (ey4 : y4 = (s5 * s5))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (u1 * y5))
    : y2 = y6 := by
  have h8 : x16 = s3*u0 - s5*u1 := by linear_combination ex16 + ex14 - ex15
  have h9 : x19 = s3*u1 + s5*u0 := by linear_combination ex19 + ex17 + ex18
  have h10 : y0 = s3*s5*u0 + s3^(2:ℕ)*u1 := by linear_combination ey0 + (s3)*h9
  have h11 : y1 = s3*s5*u0 - s5^(2:ℕ)*u1 := by linear_combination ey1 + (s5)*h8
  have h12 : y5 = s3^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey5 + ey3 + ey4
  have h13 : y2 = s3^(2:ℕ)*u1 + s5^(2:ℕ)*u1 := by linear_combination ey2 + h10 - h11
  have h14 : y6 = s3^(2:ℕ)*u1 + s5^(2:ℕ)*u1 := by linear_combination ey6 + (u1)*h12
  have h15 : y2 = y6 := by linear_combination h13 - h14
  exact h15

/-- velocity signed turn -/
def Fact5 (s u n : Nat → ℝ) : Prop := (((s 3) * (n 5)) - ((s 5) * (n 3))) = ((u 1) * (((s 3) * (s 3)) + ((s 5) * (s 5))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 1 7 rfl rfl)]
  exact core5 (g.valR s u 3) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) _ _ _ _ _ _ _ (Graph.row wf s u 6 14 (.bin .mul 3 6) rfl rfl) (Graph.row wf s u 7 15 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 8 16 (.bin .sub 14 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .mul 3 7) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 5 6) rfl rfl) (Graph.row wf s u 11 19 (.bin .add 17 18) rfl rfl) rfl rfl rfl rfl rfl rfl rfl

theorem core6 (s0 s1 s2 s3 s4 s5 u0 u1 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 n1 n4 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex8 : x8 = (s0 * u0))
    (ex9 : x9 = (s2 * u1))
    (ex10 : x10 = (x8 - x9))
    (ex11 : x11 = (s0 * u1))
    (ex12 : x12 = (s2 * u0))
    (ex13 : x13 = (x11 + x12))
    (ex14 : x14 = (s3 * u0))
    (ex15 : x15 = (s5 * u1))
    (ex16 : x16 = (x14 - x15))
    (ex17 : x17 = (s3 * u1))
    (ex18 : x18 = (s5 * u0))
    (ex19 : x19 = (x17 + x18))
    (en1 : n1 = s1)
    (en4 : n4 = s4)
    (ey0 : y0 = (x10 * x16))
    (ey1 : y1 = (n1 * n4))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x13 * x19))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u0 * u0))
    (ey6 : y6 = (u1 * u1))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s1 * s4))
    (ey9 : y9 = (s0 * s3))
    (ey10 : y10 = (s2 * s5))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (y7 * y11))
    (ey13 : y13 = (y8 + y12))
    : y4 = y13 := by
  have h16 : x10 = s0*u0 - s2*u1 := by linear_combination ex10 + ex8 - ex9
  have h17 : x13 = s0*u1 + s2*u0 := by linear_combination ex13 + ex11 + ex12
  have h18 : x16 = s3*u0 - s5*u1 := by linear_combination ex16 + ex14 - ex15
  have h19 : x19 = s3*u1 + s5*u0 := by linear_combination ex19 + ex17 + ex18
  have h20 : y0 = s0*s3*u0^(2:ℕ) - s0*s5*u0*u1 - s2*s3*u0*u1 + s2*s5*u1^(2:ℕ) := by linear_combination ey0 + (x16)*h16 + (s0*u0 - s2*u1)*h18
  have h21 : y1 = s1*s4 := by linear_combination ey1 + (n4)*en1 + (s1)*en4
  have h22 : y2 = s0*s3*u0^(2:ℕ) - s0*s5*u0*u1 + s1*s4 - s2*s3*u0*u1 + s2*s5*u1^(2:ℕ) := by linear_combination ey2 + h20 + h21
  have h23 : y3 = s0*s3*u1^(2:ℕ) + s0*s5*u0*u1 + s2*s3*u0*u1 + s2*s5*u0^(2:ℕ) := by linear_combination ey3 + (x19)*h17 + (s0*u1 + s2*u0)*h19
  have h24 : y7 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
  have h25 : y11 = s0*s3 + s2*s5 := by linear_combination ey11 + ey9 + ey10
  have h26 : y12 = s0*s3*u0^(2:ℕ) + s0*s3*u1^(2:ℕ) + s2*s5*u0^(2:ℕ) + s2*s5*u1^(2:ℕ) := by linear_combination ey12 + (y11)*h24 + (u0^(2:ℕ) + u1^(2:ℕ))*h25
  have h27 : y4 = s0*s3*u0^(2:ℕ) + s0*s3*u1^(2:ℕ) + s1*s4 + s2*s5*u0^(2:ℕ) + s2*s5*u1^(2:ℕ) := by linear_combination ey4 + h22 + h23
  have h28 : y13 = s0*s3*u0^(2:ℕ) + s0*s3*u1^(2:ℕ) + s1*s4 + s2*s5*u0^(2:ℕ) + s2*s5*u1^(2:ℕ) := by linear_combination ey13 + ey8 + h26
  have h29 : y4 = y13 := by linear_combination h27 - h28
  exact h29

/-- dot product of position and velocity -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((((n 0) * (n 3)) + ((n 1) * (n 4))) + ((n 2) * (n 5))) = (((s 1) * (s 4)) + ((((u 0) * (u 0)) + ((u 1) * (u 1))) * (((s 0) * (s 3)) + ((s 2) * (s 5)))))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 0 6 rfl rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 5 rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 8 (.bin .mul 0 6) rfl rfl) (Graph.row wf s u 1 9 (.bin .mul 2 7) rfl rfl) (Graph.row wf s u 2 10 (.bin .sub 8 9) rfl rfl) (Graph.row wf s u 3 11 (.bin .mul 0 7) rfl rfl) (Graph.row wf s u 4 12 (.bin .mul 2 6) rfl rfl) (Graph.row wf s u 5 13 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 6 14 (.bin .mul 3 6) rfl rfl) (Graph.row wf s u 7 15 (.bin .mul 5 7) rfl rfl) (Graph.row wf s u 8 16 (.bin .sub 14 15) rfl rfl) (Graph.row wf s u 9 17 (.bin .mul 3 7) rfl rfl) (Graph.row wf s u 10 18 (.bin .mul 5 6) rfl rfl) (Graph.row wf s u 11 19 (.bin .add 17 18) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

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

def gPlan : Near.Plan := (.leaf [.fwd 8 18])
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 68), (1, 0, 0), (2, 524289, 68), (3, 524289, 67), (4, 0, 0), (5, 524289, 67)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(524289, 68), (0, 0), (524289, 68), (524289, 67), (0, 0), (524289, 67)], [], 1, [(524289, 68), (0, 0), (524289, 68), (524289, 67), (0, 0), (524289, 67)], []⟩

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
def stepSource : Source := ⟨6, 2, 0, [
    .inp 0,
    .inp 1,
    .state 0,
    .state 1,
    .state 2,
    .bin .mul 0 2,
    .bin .mul 1 4,
    .bin .sub 5 6,
    .bin .mul 1 2,
    .bin .mul 0 4,
    .bin .add 8 9,
    .state 3,
    .state 4,
    .state 5,
    .bin .mul 0 11,
    .bin .mul 1 13,
    .bin .sub 14 15,
    .bin .mul 1 11,
    .bin .mul 0 13,
    .bin .add 17 18,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1],
  [7, 3, 10, 16, 12, 19], [⟨.ge, 2, 20⟩, ⟨.le, 2, 21⟩, ⟨.ge, 3, 20⟩, ⟨.le, 3, 21⟩, ⟨.ge, 4, 20⟩, ⟨.le, 4, 21⟩, ⟨.ge, 11, 22⟩, ⟨.le, 11, 23⟩, ⟨.ge, 12, 22⟩, ⟨.le, 12, 23⟩, ⟨.ge, 13, 22⟩, ⟨.le, 13, 23⟩, ⟨.ge, 0, 24⟩, ⟨.le, 0, 25⟩, ⟨.ge, 1, 24⟩, ⟨.le, 1, 25⟩]⟩
def stepIds : List Nat := [6, 7, 0, 1, 2, 8, 9, 10, 11, 12, 13, 3, 4, 5, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
