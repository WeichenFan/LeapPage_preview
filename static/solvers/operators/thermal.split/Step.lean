import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨16, 8, [
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 24 19,
    .bin .mul 16 25,
    .bin .mul 17 25,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 25 28 24 28,
    .bin .mul 20 29,
    .bin .mul 21 29,
    .bin .mul 22 29,
    .bin .mul 18 19,
    .bin .mul 16 33,
    .bin .mul 17 33,
    .ite .gt 33 28 24 28,
    .bin .mul 20 36,
    .bin .mul 21 36,
    .bin .mul 22 36,
    .bin .sub 24 18,
    .bin .mul 19 40,
    .bin .mul 16 41,
    .bin .mul 17 41,
    .ite .gt 41 28 24 28,
    .bin .mul 20 44,
    .bin .mul 21 44,
    .bin .mul 22 44,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc130000000000000 (-1048576) 1,
    .lit 0x4130000000000000 (1048576) 1,
    .lit 0x40b0000000000000 (4096) 1,
    .bin .mul 19 25],
  [26, 27, 30, 31, 32, 34, 35, 37, 38, 39, 42, 43, 45, 46, 47, 23], [⟨.ge, 16, 48⟩, ⟨.le, 16, 49⟩, ⟨.ge, 17, 50⟩, ⟨.le, 17, 51⟩, ⟨.ge, 18, 28⟩, ⟨.le, 18, 24⟩, ⟨.ge, 19, 28⟩, ⟨.le, 19, 24⟩, ⟨.ge, 20, 28⟩, ⟨.le, 20, 52⟩, ⟨.ge, 21, 28⟩, ⟨.le, 21, 24⟩, ⟨.ge, 22, 28⟩, ⟨.le, 22, 24⟩, ⟨.ge, 23, 28⟩, ⟨.le, 23, 24⟩, ⟨.ge, 53, 28⟩, ⟨.le, 53, 28⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 99, 216, 62, [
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
    .madw 7 1 128 5,
    .ldF 205 7 0,
    .ldF 204 7 8,
    .ldF 203 7 16,
    .ldF 202 7 24,
    .ldF 201 7 32,
    .ldF 200 7 40,
    .ldF 206 7 48,
    .ldF 207 7 56,
    .ldF 208 7 64,
    .ldF 209 7 72,
    .ldF 210 7 80,
    .ldF 211 7 88,
    .ldF 212 7 96,
    .ldF 213 7 104,
    .ldF 214 7 112,
    .ldF 215 7 120,
    .cvta 25 2,
    .madw 27 1 64 25,
    .ldF 65 27 0,
    .ldF 66 27 8,
    .ldF 67 27 16,
    .ldF 68 27 24,
    .ldF 69 27 32,
    .ldF 70 27 40,
    .ldF 71 27 48,
    .ldF 72 27 56,
    .immF 179 4607182418800017408,
    .bin .sub 73 179 68,
    .bin .mul 76 65 73,
    .bin .mul 79 66 73,
    .immF 183 0,
    .sel .gt 82 73 183 179 183,
    .bin .mul 87 69 82,
    .bin .mul 90 70 82,
    .bin .mul 93 71 82,
    .bin .mul 96 67 68,
    .bin .mul 99 65 96,
    .bin .mul 102 66 96,
    .sel .gt 105 96 183 179 183,
    .bin .mul 110 69 105,
    .bin .mul 113 70 105,
    .bin .mul 116 71 105,
    .bin .sub 119 179 67,
    .bin .mul 122 68 119,
    .bin .mul 125 65 122,
    .bin .mul 128 66 122,
    .sel .gt 131 122 183 179 183,
    .bin .mul 136 69 131,
    .bin .mul 139 70 131,
    .bin .mul 142 71 131,
    .bin .mul 145 68 73,
    .immF 149 4593671619917905920,
    .bit .ge 15 65 149,
    .imm32 98 1,
    .and32 16 98 15,
    .immF 151 4620693217682128896,
    .bit .le 19 65 151,
    .and32 20 16 19,
    .immF 153 13920626448202203136,
    .bit .ge 23 66 153,
    .and32 24 20 23,
    .immF 155 4697254411347427328,
    .bit .le 27 66 155,
    .and32 28 24 27,
    .bit .ge 31 67 183,
    .and32 32 28 31,
    .bit .le 35 67 179,
    .and32 36 32 35,
    .bit .ge 39 68 183,
    .and32 40 36 39,
    .bit .le 43 68 179,
    .and32 44 40 43,
    .bit .ge 47 69 183,
    .and32 48 44 47,
    .immF 167 4661225614328463360,
    .bit .le 51 69 167,
    .and32 52 48 51,
    .bit .ge 55 70 183,
    .and32 56 52 55,
    .bit .le 59 70 179,
    .and32 60 56 59,
    .bit .ge 63 71 183,
    .and32 64 60 63,
    .bit .le 67 71 179,
    .and32 68 64 67,
    .bit .ge 71 72 183,
    .and32 72 68 71,
    .bit .le 75 72 179,
    .and32 76 72 75,
    .bit .ge 79 145 183,
    .and32 80 76 79,
    .bit .le 83 145 183,
    .and32 84 80 83,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 98 1,
    .imm32 96 0], .next⟩,
  ⟨some 3, true, [
    .and32 98 98 84,
    .add32 96 96 1,
    .setpR .lt 3 96 8,
    .movF 200 99,
    .movF 201 93,
    .movF 202 90,
    .movF 203 87,
    .movF 204 79,
    .movF 205 76,
    .movF 206 102,
    .movF 207 110,
    .movF 208 113,
    .movF 209 116,
    .movF 210 125,
    .movF 211 128,
    .movF 212 136,
    .movF 213 139,
    .movF 214 142,
    .movF 215 72], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 37 3,
    .madw 39 1 128 37,
    .cvta 41 4,
    .madw 43 1 4 41,
    .stF 39 0 205,
    .stF 39 8 204,
    .stF 39 16 203,
    .stF 39 24 202,
    .stF 39 32 201,
    .stF 39 40 200,
    .stF 39 48 206,
    .stF 39 56 207,
    .stF 39 64 208,
    .stF 39 72 209,
    .stF 39 80 210,
    .stF 39 88 211,
    .stF 39 96 212,
    .stF 39 104 213,
    .stF 39 112 214,
    .stF 39 120 215,
    .st32 43 0 98], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 0, 16, 17, 18, 19, 20, 21, 22, 23, 0, 25, 26, 27, 0, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 53, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(99, (.val 34)), (93, (.val 32)), (90, (.val 31)), (87, (.val 30)), (79, (.val 27)), (76, (.val 26)), (102, (.val 35)), (110, (.val 37)), (113, (.val 38)), (116, (.val 39)), (125, (.val 42)), (128, (.val 43)), (136, (.val 45)), (139, (.val 46)), (142, (.val 47)), (72, (.val 23))], [(98, (.flg true 0)), (84, (.flg false 262143)), (96, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(205, (.val 0)), (204, (.val 1)), (203, (.val 2)), (202, (.val 3)), (201, (.val 4)), (200, (.val 5)), (206, (.val 6)), (207, (.val 7)), (208, (.val 8)), (209, (.val 9)), (210, (.val 10)), (211, (.val 11)), (212, (.val 12)), (213, (.val 13)), (214, (.val 14)), (215, (.val 15))], [(1, .env), (98, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 639), (3, 639)]

theorem core0 (u0 u2 u3 x24 x25 x26 x33 x34 x40 x41 x42 y0 y1 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (x24 - u3))
    (ex26 : x26 = (u0 * x25))
    (ex33 : x33 = (u2 * u3))
    (ex34 : x34 = (u0 * x33))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex42 : x42 = (u0 * x41))
    (ey0 : y0 = (x34 + x42))
    (ey1 : y1 = (x26 + y0))
    : y1 = u0 := by
  have h6 : x25 = 1 - u3 := by linear_combination ex25 + ex24
  have h7 : x26 = u0 - u0*u3 := by linear_combination ex26 + (u0)*h6
  have h8 : x34 = u0*u2*u3 := by linear_combination ex34 + (u0)*ex33
  have h9 : x40 = 1 - u2 := by linear_combination ex40 + ex24
  have h10 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h9
  have h11 : x42 = -u0*u2*u3 + u0*u3 := by linear_combination ex42 + (u0)*h10
  have h12 : y0 = u0*u3 := by linear_combination ey0 + h8 + h11
  have h13 : y1 = u0 := by linear_combination ey1 + h7 + h12
  exact h13

/-- mass balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) + ((n 5) + (n 10))) = (u 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 16 rfl rfl)]
  exact core0 (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 33) (g.valR s u 34) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 25 (.bin .sub 24 19) rfl rfl) (Graph.row wf s u 2 26 (.bin .mul 16 25) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 34 (.bin .mul 16 33) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (Graph.row wf s u 18 42 (.bin .mul 16 41) rfl rfl) rfl rfl

theorem core1 (u1 u2 u3 x24 x25 x27 x33 x35 x40 x41 x43 y0 y1 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (x24 - u3))
    (ex27 : x27 = (u1 * x25))
    (ex33 : x33 = (u2 * u3))
    (ex35 : x35 = (u1 * x33))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex43 : x43 = (u1 * x41))
    (ey0 : y0 = (x27 + x35))
    (ey1 : y1 = (x43 + y0))
    : y1 = u1 := by
  have h6 : x25 = 1 - u3 := by linear_combination ex25 + ex24
  have h7 : x27 = u1 - u1*u3 := by linear_combination ex27 + (u1)*h6
  have h8 : x35 = u1*u2*u3 := by linear_combination ex35 + (u1)*ex33
  have h9 : x40 = 1 - u2 := by linear_combination ex40 + ex24
  have h10 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h9
  have h11 : x43 = -u1*u2*u3 + u1*u3 := by linear_combination ex43 + (u1)*h10
  have h12 : y0 = u1 + u1*u2*u3 - u1*u3 := by linear_combination ey0 + h7 + h8
  have h13 : y1 = u1 := by linear_combination ey1 + h11 + h12
  exact h13

/-- energy balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 11) + ((n 1) + (n 6))) = (u 1)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 17 rfl rfl)]
  exact core1 (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 24) (g.valR s u 25) (g.valR s u 27) (g.valR s u 33) (g.valR s u 35) (g.valR s u 40) (g.valR s u 41) (g.valR s u 43) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 25 (.bin .sub 24 19) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 17 25) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 11 35 (.bin .mul 17 33) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (Graph.row wf s u 19 43 (.bin .mul 17 41) rfl rfl) rfl rfl

theorem core2 (u0 u2 u3 x24 x33 x34 x40 x41 x42 y0 y1 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = (u2 * u3))
    (ex34 : x34 = (u0 * x33))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex42 : x42 = (u0 * x41))
    (ey0 : y0 = (x34 + x42))
    (ey1 : y1 = (u0 * u3))
    : y0 = y1 := by
  have h6 : x34 = u0*u2*u3 := by linear_combination ex34 + (u0)*ex33
  have h7 : x40 = 1 - u2 := by linear_combination ex40 + ex24
  have h8 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h7
  have h9 : x42 = -u0*u2*u3 + u0*u3 := by linear_combination ex42 + (u0)*h8
  have h10 : y0 = u0*u3 := by linear_combination ey0 + h6 + h9
  have h11 : y0 = y1 := by linear_combination h10 - ey1
  exact h11

/-- mass transferred to children -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 5) + (n 10)) = ((u 0) * (u 3))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 16 rfl rfl), ← (Graph.input wf s u 3 19 rfl rfl)]
  exact core2 (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 24) (g.valR s u 33) (g.valR s u 34) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 34 (.bin .mul 16 33) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (Graph.row wf s u 18 42 (.bin .mul 16 41) rfl rfl) rfl rfl

theorem core3 (u0 u3 x24 x25 x26 y0 y1 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (x24 - u3))
    (ex26 : x26 = (u0 * x25))
    (ey0 : y0 = (u0 - x26))
    (ey1 : y1 = (u0 * u3))
    : y0 = y1 := by
  have h4 : x25 = 1 - u3 := by linear_combination ex25 + ex24
  have h5 : x26 = u0 - u0*u3 := by linear_combination ex26 + (u0)*h4
  have h6 : y0 = u0*u3 := by linear_combination ey0 - h5
  have h7 : y0 = y1 := by linear_combination h6 - ey1
  exact h7

/-- mass removed from root -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((u 0) - (n 0)) = ((u 0) * (u 3))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 16 rfl rfl), ← (Graph.input wf s u 3 19 rfl rfl)]
  exact core3 (g.valR s u 16) (g.valR s u 19) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 25 (.bin .sub 24 19) rfl rfl) (Graph.row wf s u 2 26 (.bin .mul 16 25) rfl rfl) rfl rfl

theorem core4 (u0 u2 u3 x24 x33 x34 x40 x41 x42 y0 y1 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = (u2 * u3))
    (ex34 : x34 = (u0 * x33))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex42 : x42 = (u0 * x41))
    (ey0 : y0 = (x34 + x42))
    (ey1 : y1 = (u2 * y0))
    : x34 = y1 := by
  have h6 : x40 = 1 - u2 := by linear_combination ex40 + ex24
  have h7 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h6
  have h8 : x42 = -u0*u2*u3 + u0*u3 := by linear_combination ex42 + (u0)*h7
  have h9 : x34 = u0*u2*u3 := by linear_combination ex34 + (u0)*ex33
  have h10 : y0 = u0*u3 := by linear_combination ey0 + h9 + h8
  have h11 : y1 = u0*u2*u3 := by linear_combination ey1 + (u2)*h10
  have h12 : x34 = y1 := by linear_combination h9 - h11
  exact h12

/-- left overlap allocation -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 5) = ((u 2) * ((n 5) + (n 10)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 2 18 rfl rfl)]
  exact core4 (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 24) (g.valR s u 33) (g.valR s u 34) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 34 (.bin .mul 16 33) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (Graph.row wf s u 18 42 (.bin .mul 16 41) rfl rfl) rfl rfl

theorem core5 (u0 u2 u3 x24 x25 x26 x33 x34 x40 x41 x42 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (x24 - u3))
    (ex26 : x26 = (u0 * x25))
    (ex33 : x33 = (u2 * u3))
    (ex34 : x34 = (u0 * x33))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex42 : x42 = (u0 * x41))
    (ey0 : y0 = (x34 + x42))
    (ey1 : y1 = (x26 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y2 - u3))
    (ey4 : y4 = (u3 * y3))
    (ey5 : y5 = (u0 * u0))
    (ey6 : y6 = (y4 * y5))
    : y1 = y6 := by
  have h6 : x25 = 1 - u3 := by linear_combination ex25 + ex24
  have h7 : x26 = u0 - u0*u3 := by linear_combination ex26 + (u0)*h6
  have h8 : x34 = u0*u2*u3 := by linear_combination ex34 + (u0)*ex33
  have h9 : x40 = 1 - u2 := by linear_combination ex40 + ex24
  have h10 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h9
  have h11 : x42 = -u0*u2*u3 + u0*u3 := by linear_combination ex42 + (u0)*h10
  have h12 : y0 = u0*u3 := by linear_combination ey0 + h8 + h11
  have h13 : y3 = 1 - u3 := by linear_combination ey3 + ey2
  have h14 : y4 = u3 - u3^(2:ℕ) := by linear_combination ey4 + (u3)*h13
  have h15 : y1 = u0^(2:ℕ)*u3 - u0^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey1 + (y0)*h7 + (u0 - u0*u3)*h12
  have h16 : y6 = u0^(2:ℕ)*u3 - u0^(2:ℕ)*u3^(2:ℕ) := by linear_combination ey6 + (y5)*h14 + (u3 - u3^(2:ℕ))*ey5
  have h17 : y1 = y6 := by linear_combination h15 - h16
  exact h17

/-- exclusive root and child occupancy -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((n 0) * ((n 5) + (n 10))) = (((u 3) * ((1:ℝ) - (u 3))) * ((u 0) * (u 0)))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 0 16 rfl rfl)]
  exact core5 (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 33) (g.valR s u 34) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) _ _ (1:ℝ) _ _ _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 25 (.bin .sub 24 19) rfl rfl) (Graph.row wf s u 2 26 (.bin .mul 16 25) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 34 (.bin .mul 16 33) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (Graph.row wf s u 18 42 (.bin .mul 16 41) rfl rfl) rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core6 (u0 u3 x24 x25 x26 x48 y0 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (x24 - u3))
    (ex26 : x26 = (u0 * x25))
    (ex48 : x48 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x48 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x24 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x26 := by
  have h0 : (0:ℝ) ≤ -1/8 + u0 := by linear_combination g0 - ex48
  have h3 : (0:ℝ) ≤ 1 - u3 := by linear_combination g7 + ex24
  have h4 : x25 = 1 - u3 := by linear_combination ex25 + ex24
  have h5 : x26 = u0 - u0*u3 := by linear_combination ex26 + (u0)*h4
  have h6 : (0:ℝ) < u0 := by linear_combination h0
  have h7 : (0:ℝ) ≤ u0 - u0*u3 := by linear_combination (mul_nonneg h6.le h3)
  have h8 : y0 ≤ x26 := by linear_combination h7 + ey0 - h5
  exact h8

/-- root nonnegative mass -/
def Fact6 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 16) (g.valR s u 19) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 48) (0:ℝ) (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 25 (.bin .sub 24 19) rfl rfl) (Graph.row wf s u 2 26 (.bin .mul 16 25) rfl rfl) (Graph.row wf s u 24 48 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 0 ⟨.ge, 16, 48⟩ rfl) (h.get 7 ⟨.le, 19, 24⟩ rfl) (by norm_num)

theorem core7 (u0 u1 x25 x26 x27 y0 y1 : ℝ)
    (ex26 : x26 = (u0 * x25))
    (ex27 : x27 = (u1 * x25))
    (ey0 : y0 = (x27 * u0))
    (ey1 : y1 = (x26 * u1))
    : y0 = y1 := by
  linear_combination (-1) * ey1 + ey0 + (u0) * ex27 + (-u1) * ex26

/-- root specific enthalpy -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((n 1) * (u 0)) = ((n 0) * (u 1))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 0 16 rfl rfl), ← (Graph.input wf s u 1 17 rfl rfl)]
  exact core7 (g.valR s u 16) (g.valR s u 17) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) _ _ (Graph.row wf s u 2 26 (.bin .mul 16 25) rfl rfl) (Graph.row wf s u 3 27 (.bin .mul 17 25) rfl rfl) rfl rfl

theorem core8 (u3 u4 x24 x25 x28 x29 x30 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (x24 - u3))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29a : x28 < x25 → x29 = x24)
    (ex30 : x30 = (u4 * x29))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u3))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y2 < y1 → y3 = y0)
    (ey3b : y1 ≤ y2 → y3 = y2)
    (ey4 : y4 = (x30 - u4))
    (ey5 : y5 = (y3 * y4))
    : y5 = y2 := by
  rcases lt_or_ge y2 y1 with c0 | c0
  · rcases lt_or_ge x28 x25 with c1 | c1
    · have h7 : x29 = 1 := by linear_combination (ex29a c1) + ex24
      have h8 : x30 = u4 := by linear_combination ex30 + (u4)*h7
      have h9 : y3 = 1 := by linear_combination (ey3a c0) + ey0
      have h10 : y4 = 0 := by linear_combination ey4 + h8
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h9 + (1)*h10
      have h12 : y5 = y2 := by linear_combination h11 - ey2
      exact h12
    · have h4 : x25 = 1 - u3 := by linear_combination ex25 + ex24
      have h5 : (0:ℝ) ≤ -1 + u3 := by linear_combination c1 - h4 + ex28
      have h7 : y1 = 1 - u3 := by linear_combination ey1 + ey0
      have h8 : (0:ℝ) < 1 - u3 := by linear_combination c0 - ey2 + h7
      exact (lt_irrefl (0:ℝ) (by linear_combination h5 + h8)).elim
  · have h7 : y3 = 0 := by linear_combination (ey3b c0) + ey2
    have h8 : y4 = -u4 + u4*x29 := by linear_combination ey4 + ex30
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*h7 + (0)*h8
    have h10 : y5 = y2 := by linear_combination h9 - ey2
    exact h10

/-- root K when occupied -/
def Fact8 (s u n : Nat → ℝ) : Prop := ((if (0:ℝ) < ((1:ℝ) - (u 3)) then (1:ℝ) else (0:ℝ)) * ((n 2) - (u 4))) = (0:ℝ)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 4 20 rfl rfl)]
  exact core8 (g.valR s u 19) (g.valR s u 20) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (1:ℝ) _ (0:ℝ) (if (0:ℝ) < ((1:ℝ) - (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 25 (.bin .sub 24 19) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 29 (.ite .gt 25 28 24 28) rfl rfl) h) (Graph.row wf s u 6 30 (.bin .mul 20 29) rfl rfl) (by norm_num) rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core9 (u3 u4 x24 x25 x28 x29 x30 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (x24 - u3))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29b : x25 ≤ x28 → x29 = x28)
    (ex30 : x30 = (u4 * x29))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u3))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y2 < y1 → y3 = y0)
    (ey3b : y1 ≤ y2 → y3 = y2)
    (ey4 : y4 = (y0 - y3))
    (ey5 : y5 = (x30 * y4))
    : y5 = y2 := by
  rcases lt_or_ge y2 y1 with c0 | c0
  · have h7 : y3 = 1 := by linear_combination (ey3a c0) + ey0
    have h8 : y4 = 0 := by linear_combination ey4 + ey0 - h7
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*ex30 + (u4*x29)*h8
    have h10 : y5 = y2 := by linear_combination h9 - ey2
    exact h10
  · rcases lt_or_ge x28 x25 with c1 | c1
    · have h4 : x25 = 1 - u3 := by linear_combination ex25 + ex24
      have h5 : (0:ℝ) < 1 - u3 := by linear_combination c1 - ex28 + h4
      have h6 : y1 = 1 - u3 := by linear_combination ey1 + ey0
      have h7 : (0:ℝ) ≤ -1 + u3 := by linear_combination c0 - h6 + ey2
      exact (lt_irrefl (0:ℝ) (by linear_combination h5 + h7)).elim
    · have h7 : x29 = 0 := by linear_combination (ex29b c1) + ex28
      have h8 : x30 = 0 := by linear_combination ex30 + (u4)*h7
      have h9 : y3 = 0 := by linear_combination (ey3b c0) + ey2
      have h10 : y4 = 1 := by linear_combination ey4 + ey0 - h9
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h8 + (0)*h10
      have h12 : y5 = y2 := by linear_combination h11 - ey2
      exact h12

/-- root K when empty -/
def Fact9 (s u n : Nat → ℝ) : Prop := ((n 2) * ((1:ℝ) - (if (0:ℝ) < ((1:ℝ) - (u 3)) then (1:ℝ) else (0:ℝ)))) = (0:ℝ)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 3 19 rfl rfl)]
  exact core9 (g.valR s u 19) (g.valR s u 20) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (1:ℝ) _ (0:ℝ) (if (0:ℝ) < ((1:ℝ) - (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 25 (.bin .sub 24 19) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_no (Graph.row wf s u 5 29 (.ite .gt 25 28 24 28) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 6 30 (.bin .mul 20 29) rfl rfl) (by norm_num) rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core10 (u3 u5 x24 x25 x28 x29 x31 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (x24 - u3))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29a : x28 < x25 → x29 = x24)
    (ex31 : x31 = (u5 * x29))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u3))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y2 < y1 → y3 = y0)
    (ey3b : y1 ≤ y2 → y3 = y2)
    (ey4 : y4 = (x31 - u5))
    (ey5 : y5 = (y3 * y4))
    : y5 = y2 := by
  rcases lt_or_ge y2 y1 with c0 | c0
  · rcases lt_or_ge x28 x25 with c1 | c1
    · have h7 : x29 = 1 := by linear_combination (ex29a c1) + ex24
      have h8 : x31 = u5 := by linear_combination ex31 + (u5)*h7
      have h9 : y3 = 1 := by linear_combination (ey3a c0) + ey0
      have h10 : y4 = 0 := by linear_combination ey4 + h8
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h9 + (1)*h10
      have h12 : y5 = y2 := by linear_combination h11 - ey2
      exact h12
    · have h4 : x25 = 1 - u3 := by linear_combination ex25 + ex24
      have h5 : (0:ℝ) ≤ -1 + u3 := by linear_combination c1 - h4 + ex28
      have h7 : y1 = 1 - u3 := by linear_combination ey1 + ey0
      have h8 : (0:ℝ) < 1 - u3 := by linear_combination c0 - ey2 + h7
      exact (lt_irrefl (0:ℝ) (by linear_combination h5 + h8)).elim
  · have h7 : y3 = 0 := by linear_combination (ey3b c0) + ey2
    have h8 : y4 = -u5 + u5*x29 := by linear_combination ey4 + ex31
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*h7 + (0)*h8
    have h10 : y5 = y2 := by linear_combination h9 - ey2
    exact h10

/-- root liquid when occupied -/
def Fact10 (s u n : Nat → ℝ) : Prop := ((if (0:ℝ) < ((1:ℝ) - (u 3)) then (1:ℝ) else (0:ℝ)) * ((n 3) - (u 5))) = (0:ℝ)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 5 21 rfl rfl)]
  exact core10 (g.valR s u 19) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (g.valR s u 29) (g.valR s u 31) (1:ℝ) _ (0:ℝ) (if (0:ℝ) < ((1:ℝ) - (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 25 (.bin .sub 24 19) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 29 (.ite .gt 25 28 24 28) rfl rfl) h) (Graph.row wf s u 7 31 (.bin .mul 21 29) rfl rfl) (by norm_num) rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core11 (u3 u5 x24 x25 x28 x29 x31 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (x24 - u3))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29b : x25 ≤ x28 → x29 = x28)
    (ex31 : x31 = (u5 * x29))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u3))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y2 < y1 → y3 = y0)
    (ey3b : y1 ≤ y2 → y3 = y2)
    (ey4 : y4 = (y0 - y3))
    (ey5 : y5 = (x31 * y4))
    : y5 = y2 := by
  rcases lt_or_ge y2 y1 with c0 | c0
  · have h7 : y3 = 1 := by linear_combination (ey3a c0) + ey0
    have h8 : y4 = 0 := by linear_combination ey4 + ey0 - h7
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*ex31 + (u5*x29)*h8
    have h10 : y5 = y2 := by linear_combination h9 - ey2
    exact h10
  · rcases lt_or_ge x28 x25 with c1 | c1
    · have h4 : x25 = 1 - u3 := by linear_combination ex25 + ex24
      have h5 : (0:ℝ) < 1 - u3 := by linear_combination c1 - ex28 + h4
      have h6 : y1 = 1 - u3 := by linear_combination ey1 + ey0
      have h7 : (0:ℝ) ≤ -1 + u3 := by linear_combination c0 - h6 + ey2
      exact (lt_irrefl (0:ℝ) (by linear_combination h5 + h7)).elim
    · have h7 : x29 = 0 := by linear_combination (ex29b c1) + ex28
      have h8 : x31 = 0 := by linear_combination ex31 + (u5)*h7
      have h9 : y3 = 0 := by linear_combination (ey3b c0) + ey2
      have h10 : y4 = 1 := by linear_combination ey4 + ey0 - h9
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h8 + (0)*h10
      have h12 : y5 = y2 := by linear_combination h11 - ey2
      exact h12

/-- root liquid when empty -/
def Fact11 (s u n : Nat → ℝ) : Prop := ((n 3) * ((1:ℝ) - (if (0:ℝ) < ((1:ℝ) - (u 3)) then (1:ℝ) else (0:ℝ)))) = (0:ℝ)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.input wf s u 3 19 rfl rfl)]
  exact core11 (g.valR s u 19) (g.valR s u 21) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (g.valR s u 29) (g.valR s u 31) (1:ℝ) _ (0:ℝ) (if (0:ℝ) < ((1:ℝ) - (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 25 (.bin .sub 24 19) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_no (Graph.row wf s u 5 29 (.ite .gt 25 28 24 28) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 31 (.bin .mul 21 29) rfl rfl) (by norm_num) rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core12 (u3 u6 x24 x25 x28 x29 x32 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (x24 - u3))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29a : x28 < x25 → x29 = x24)
    (ex32 : x32 = (u6 * x29))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u3))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y2 < y1 → y3 = y0)
    (ey3b : y1 ≤ y2 → y3 = y2)
    (ey4 : y4 = (x32 - u6))
    (ey5 : y5 = (y3 * y4))
    : y5 = y2 := by
  rcases lt_or_ge y2 y1 with c0 | c0
  · rcases lt_or_ge x28 x25 with c1 | c1
    · have h7 : x29 = 1 := by linear_combination (ex29a c1) + ex24
      have h8 : x32 = u6 := by linear_combination ex32 + (u6)*h7
      have h9 : y3 = 1 := by linear_combination (ey3a c0) + ey0
      have h10 : y4 = 0 := by linear_combination ey4 + h8
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h9 + (1)*h10
      have h12 : y5 = y2 := by linear_combination h11 - ey2
      exact h12
    · have h4 : x25 = 1 - u3 := by linear_combination ex25 + ex24
      have h5 : (0:ℝ) ≤ -1 + u3 := by linear_combination c1 - h4 + ex28
      have h7 : y1 = 1 - u3 := by linear_combination ey1 + ey0
      have h8 : (0:ℝ) < 1 - u3 := by linear_combination c0 - ey2 + h7
      exact (lt_irrefl (0:ℝ) (by linear_combination h5 + h8)).elim
  · have h7 : y3 = 0 := by linear_combination (ey3b c0) + ey2
    have h8 : y4 = -u6 + u6*x29 := by linear_combination ey4 + ex32
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*h7 + (0)*h8
    have h10 : y5 = y2 := by linear_combination h9 - ey2
    exact h10

/-- root vapour when occupied -/
def Fact12 (s u n : Nat → ℝ) : Prop := ((if (0:ℝ) < ((1:ℝ) - (u 3)) then (1:ℝ) else (0:ℝ)) * ((n 4) - (u 6))) = (0:ℝ)

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 6 22 rfl rfl)]
  exact core12 (g.valR s u 19) (g.valR s u 22) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (g.valR s u 29) (g.valR s u 32) (1:ℝ) _ (0:ℝ) (if (0:ℝ) < ((1:ℝ) - (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 25 (.bin .sub 24 19) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 5 29 (.ite .gt 25 28 24 28) rfl rfl) h) (Graph.row wf s u 8 32 (.bin .mul 22 29) rfl rfl) (by norm_num) rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core13 (u3 u6 x24 x25 x28 x29 x32 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (x24 - u3))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29b : x25 ≤ x28 → x29 = x28)
    (ex32 : x32 = (u6 * x29))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u3))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y2 < y1 → y3 = y0)
    (ey3b : y1 ≤ y2 → y3 = y2)
    (ey4 : y4 = (y0 - y3))
    (ey5 : y5 = (x32 * y4))
    : y5 = y2 := by
  rcases lt_or_ge y2 y1 with c0 | c0
  · have h7 : y3 = 1 := by linear_combination (ey3a c0) + ey0
    have h8 : y4 = 0 := by linear_combination ey4 + ey0 - h7
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*ex32 + (u6*x29)*h8
    have h10 : y5 = y2 := by linear_combination h9 - ey2
    exact h10
  · rcases lt_or_ge x28 x25 with c1 | c1
    · have h4 : x25 = 1 - u3 := by linear_combination ex25 + ex24
      have h5 : (0:ℝ) < 1 - u3 := by linear_combination c1 - ex28 + h4
      have h6 : y1 = 1 - u3 := by linear_combination ey1 + ey0
      have h7 : (0:ℝ) ≤ -1 + u3 := by linear_combination c0 - h6 + ey2
      exact (lt_irrefl (0:ℝ) (by linear_combination h5 + h7)).elim
    · have h7 : x29 = 0 := by linear_combination (ex29b c1) + ex28
      have h8 : x32 = 0 := by linear_combination ex32 + (u6)*h7
      have h9 : y3 = 0 := by linear_combination (ey3b c0) + ey2
      have h10 : y4 = 1 := by linear_combination ey4 + ey0 - h9
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h8 + (0)*h10
      have h12 : y5 = y2 := by linear_combination h11 - ey2
      exact h12

/-- root vapour when empty -/
def Fact13 (s u n : Nat → ℝ) : Prop := ((n 4) * ((1:ℝ) - (if (0:ℝ) < ((1:ℝ) - (u 3)) then (1:ℝ) else (0:ℝ)))) = (0:ℝ)

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  rw [← (Graph.input wf s u 3 19 rfl rfl)]
  exact core13 (g.valR s u 19) (g.valR s u 22) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (g.valR s u 29) (g.valR s u 32) (1:ℝ) _ (0:ℝ) (if (0:ℝ) < ((1:ℝ) - (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 25 (.bin .sub 24 19) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_no (Graph.row wf s u 5 29 (.ite .gt 25 28 24 28) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 8 32 (.bin .mul 22 29) rfl rfl) (by norm_num) rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core14 (u0 u2 u3 x28 x33 x34 x48 y0 : ℝ)
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = (u2 * u3))
    (ex34 : x34 = (u0 * x33))
    (ex48 : x48 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x48 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g4 : x28 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x28 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x34 := by
  have h0 : (0:ℝ) ≤ -1/8 + u0 := by linear_combination g0 - ex48
  have h2 : (0:ℝ) ≤ u2 := by linear_combination g4 - ex28
  have h4 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex28
  have h6 : x34 = u0*u2*u3 := by linear_combination ex34 + (u0)*ex33
  have h7 : (0:ℝ) < u0 := by linear_combination h0
  have h8 : (0:ℝ) ≤ u0*u2*u3 := by linear_combination (mul_nonneg (mul_nonneg h7.le h2) h4)
  have h9 : y0 ≤ x34 := by linear_combination h8 + ey0 - h6
  exact h9

/-- left nonnegative mass -/
def Fact14 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 5)

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  exact core14 (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 28) (g.valR s u 33) (g.valR s u 34) (g.valR s u 48) (0:ℝ) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 34 (.bin .mul 16 33) rfl rfl) (Graph.row wf s u 24 48 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 0 ⟨.ge, 16, 48⟩ rfl) (h.get 4 ⟨.ge, 18, 28⟩ rfl) (h.get 6 ⟨.ge, 19, 28⟩ rfl) (by norm_num)

theorem core15 (u0 u1 x33 x34 x35 y0 y1 : ℝ)
    (ex34 : x34 = (u0 * x33))
    (ex35 : x35 = (u1 * x33))
    (ey0 : y0 = (x35 * u0))
    (ey1 : y1 = (x34 * u1))
    : y0 = y1 := by
  linear_combination (-1) * ey1 + ey0 + (u0) * ex35 + (-u1) * ex34

/-- left specific enthalpy -/
def Fact15 (s u n : Nat → ℝ) : Prop := ((n 6) * (u 0)) = ((n 5) * (u 1))

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  rw [← (Graph.input wf s u 0 16 rfl rfl), ← (Graph.input wf s u 1 17 rfl rfl)]
  exact core15 (g.valR s u 16) (g.valR s u 17) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) _ _ (Graph.row wf s u 10 34 (.bin .mul 16 33) rfl rfl) (Graph.row wf s u 11 35 (.bin .mul 17 33) rfl rfl) rfl rfl

theorem core16 (u2 u3 u4 x24 x28 x33 x36 x37 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = (u2 * u3))
    (ex36a : x28 < x33 → x36 = x24)
    (ex37 : x37 = (u4 * x36))
    (ey0 : y0 = (u2 * u3))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y1 < y0 → y3 = y2)
    (ey3b : y0 ≤ y1 → y3 = y1)
    (ey4 : y4 = (x37 - u4))
    (ey5 : y5 = (y3 * y4))
    : y5 = y1 := by
  rcases lt_or_ge y1 y0 with c0 | c0
  · rcases lt_or_ge x28 x33 with c1 | c1
    · have h7 : x36 = 1 := by linear_combination (ex36a c1) + ex24
      have h8 : x37 = u4 := by linear_combination ex37 + (u4)*h7
      have h9 : y3 = 1 := by linear_combination (ey3a c0) + ey2
      have h10 : y4 = 0 := by linear_combination ey4 + h8
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h9 + (1)*h10
      have h12 : y5 = y1 := by linear_combination h11 - ey1
      exact h12
    · have h6 : (0:ℝ) ≤ -u2*u3 := by linear_combination c1 - ex33 + ex28
      have h7 : (0:ℝ) < u2*u3 := by linear_combination c0 - ey1 + ey0
      exact (lt_irrefl (0:ℝ) (by linear_combination h6 + h7)).elim
  · have h7 : y3 = 0 := by linear_combination (ey3b c0) + ey1
    have h8 : y4 = -u4 + u4*x36 := by linear_combination ey4 + ex37
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*h7 + (0)*h8
    have h10 : y5 = y1 := by linear_combination h9 - ey1
    exact h10

/-- left K when occupied -/
def Fact16 (s u n : Nat → ℝ) : Prop := ((if (0:ℝ) < ((u 2) * (u 3)) then (1:ℝ) else (0:ℝ)) * ((n 7) - (u 4))) = (0:ℝ)

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  rw [← (Graph.input wf s u 2 18 rfl rfl), ← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 4 20 rfl rfl)]
  exact core16 (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 24) (g.valR s u 28) (g.valR s u 33) (g.valR s u 36) (g.valR s u 37) _ (0:ℝ) (1:ℝ) (if (0:ℝ) < ((g.valR s u 18) * (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (fun h => ite_yes (Graph.row wf s u 12 36 (.ite .gt 33 28 24 28) rfl rfl) h) (Graph.row wf s u 13 37 (.bin .mul 20 36) rfl rfl) rfl (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core17 (u2 u3 u4 x28 x33 x36 x37 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = (u2 * u3))
    (ex36b : x33 ≤ x28 → x36 = x28)
    (ex37 : x37 = (u4 * x36))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u2 * u3))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y2 < y1 → y3 = y0)
    (ey3b : y1 ≤ y2 → y3 = y2)
    (ey4 : y4 = (y0 - y3))
    (ey5 : y5 = (x37 * y4))
    : y5 = y2 := by
  rcases lt_or_ge y2 y1 with c0 | c0
  · have h7 : y3 = 1 := by linear_combination (ey3a c0) + ey0
    have h8 : y4 = 0 := by linear_combination ey4 + ey0 - h7
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*ex37 + (u4*x36)*h8
    have h10 : y5 = y2 := by linear_combination h9 - ey2
    exact h10
  · rcases lt_or_ge x28 x33 with c1 | c1
    · have h6 : (0:ℝ) < u2*u3 := by linear_combination c1 - ex28 + ex33
      have h7 : (0:ℝ) ≤ -u2*u3 := by linear_combination c0 - ey1 + ey2
      exact (lt_irrefl (0:ℝ) (by linear_combination h6 + h7)).elim
    · have h7 : x36 = 0 := by linear_combination (ex36b c1) + ex28
      have h8 : x37 = 0 := by linear_combination ex37 + (u4)*h7
      have h9 : y3 = 0 := by linear_combination (ey3b c0) + ey2
      have h10 : y4 = 1 := by linear_combination ey4 + ey0 - h9
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h8 + (0)*h10
      have h12 : y5 = y2 := by linear_combination h11 - ey2
      exact h12

/-- left K when empty -/
def Fact17 (s u n : Nat → ℝ) : Prop := ((n 7) * ((1:ℝ) - (if (0:ℝ) < ((u 2) * (u 3)) then (1:ℝ) else (0:ℝ)))) = (0:ℝ)

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  rw [← (Graph.input wf s u 2 18 rfl rfl), ← (Graph.input wf s u 3 19 rfl rfl)]
  exact core17 (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 28) (g.valR s u 33) (g.valR s u 36) (g.valR s u 37) (1:ℝ) _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 18) * (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (fun h => ite_no (Graph.row wf s u 12 36 (.ite .gt 33 28 24 28) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 13 37 (.bin .mul 20 36) rfl rfl) (by norm_num) rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core18 (u2 u3 u5 x24 x28 x33 x36 x38 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = (u2 * u3))
    (ex36a : x28 < x33 → x36 = x24)
    (ex38 : x38 = (u5 * x36))
    (ey0 : y0 = (u2 * u3))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y1 < y0 → y3 = y2)
    (ey3b : y0 ≤ y1 → y3 = y1)
    (ey4 : y4 = (x38 - u5))
    (ey5 : y5 = (y3 * y4))
    : y5 = y1 := by
  rcases lt_or_ge y1 y0 with c0 | c0
  · rcases lt_or_ge x28 x33 with c1 | c1
    · have h7 : x36 = 1 := by linear_combination (ex36a c1) + ex24
      have h8 : x38 = u5 := by linear_combination ex38 + (u5)*h7
      have h9 : y3 = 1 := by linear_combination (ey3a c0) + ey2
      have h10 : y4 = 0 := by linear_combination ey4 + h8
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h9 + (1)*h10
      have h12 : y5 = y1 := by linear_combination h11 - ey1
      exact h12
    · have h6 : (0:ℝ) ≤ -u2*u3 := by linear_combination c1 - ex33 + ex28
      have h7 : (0:ℝ) < u2*u3 := by linear_combination c0 - ey1 + ey0
      exact (lt_irrefl (0:ℝ) (by linear_combination h6 + h7)).elim
  · have h7 : y3 = 0 := by linear_combination (ey3b c0) + ey1
    have h8 : y4 = -u5 + u5*x36 := by linear_combination ey4 + ex38
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*h7 + (0)*h8
    have h10 : y5 = y1 := by linear_combination h9 - ey1
    exact h10

/-- left liquid when occupied -/
def Fact18 (s u n : Nat → ℝ) : Prop := ((if (0:ℝ) < ((u 2) * (u 3)) then (1:ℝ) else (0:ℝ)) * ((n 8) - (u 5))) = (0:ℝ)

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.input wf s u 2 18 rfl rfl), ← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 5 21 rfl rfl)]
  exact core18 (g.valR s u 18) (g.valR s u 19) (g.valR s u 21) (g.valR s u 24) (g.valR s u 28) (g.valR s u 33) (g.valR s u 36) (g.valR s u 38) _ (0:ℝ) (1:ℝ) (if (0:ℝ) < ((g.valR s u 18) * (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (fun h => ite_yes (Graph.row wf s u 12 36 (.ite .gt 33 28 24 28) rfl rfl) h) (Graph.row wf s u 14 38 (.bin .mul 21 36) rfl rfl) rfl (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core19 (u2 u3 u5 x28 x33 x36 x38 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = (u2 * u3))
    (ex36b : x33 ≤ x28 → x36 = x28)
    (ex38 : x38 = (u5 * x36))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u2 * u3))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y2 < y1 → y3 = y0)
    (ey3b : y1 ≤ y2 → y3 = y2)
    (ey4 : y4 = (y0 - y3))
    (ey5 : y5 = (x38 * y4))
    : y5 = y2 := by
  rcases lt_or_ge y2 y1 with c0 | c0
  · have h7 : y3 = 1 := by linear_combination (ey3a c0) + ey0
    have h8 : y4 = 0 := by linear_combination ey4 + ey0 - h7
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*ex38 + (u5*x36)*h8
    have h10 : y5 = y2 := by linear_combination h9 - ey2
    exact h10
  · rcases lt_or_ge x28 x33 with c1 | c1
    · have h6 : (0:ℝ) < u2*u3 := by linear_combination c1 - ex28 + ex33
      have h7 : (0:ℝ) ≤ -u2*u3 := by linear_combination c0 - ey1 + ey2
      exact (lt_irrefl (0:ℝ) (by linear_combination h6 + h7)).elim
    · have h7 : x36 = 0 := by linear_combination (ex36b c1) + ex28
      have h8 : x38 = 0 := by linear_combination ex38 + (u5)*h7
      have h9 : y3 = 0 := by linear_combination (ey3b c0) + ey2
      have h10 : y4 = 1 := by linear_combination ey4 + ey0 - h9
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h8 + (0)*h10
      have h12 : y5 = y2 := by linear_combination h11 - ey2
      exact h12

/-- left liquid when empty -/
def Fact19 (s u n : Nat → ℝ) : Prop := ((n 8) * ((1:ℝ) - (if (0:ℝ) < ((u 2) * (u 3)) then (1:ℝ) else (0:ℝ)))) = (0:ℝ)

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  rw [← (Graph.input wf s u 2 18 rfl rfl), ← (Graph.input wf s u 3 19 rfl rfl)]
  exact core19 (g.valR s u 18) (g.valR s u 19) (g.valR s u 21) (g.valR s u 28) (g.valR s u 33) (g.valR s u 36) (g.valR s u 38) (1:ℝ) _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 18) * (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (fun h => ite_no (Graph.row wf s u 12 36 (.ite .gt 33 28 24 28) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 14 38 (.bin .mul 21 36) rfl rfl) (by norm_num) rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core20 (u2 u3 u6 x24 x28 x33 x36 x39 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = (u2 * u3))
    (ex36a : x28 < x33 → x36 = x24)
    (ex39 : x39 = (u6 * x36))
    (ey0 : y0 = (u2 * u3))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y1 < y0 → y3 = y2)
    (ey3b : y0 ≤ y1 → y3 = y1)
    (ey4 : y4 = (x39 - u6))
    (ey5 : y5 = (y3 * y4))
    : y5 = y1 := by
  rcases lt_or_ge y1 y0 with c0 | c0
  · rcases lt_or_ge x28 x33 with c1 | c1
    · have h7 : x36 = 1 := by linear_combination (ex36a c1) + ex24
      have h8 : x39 = u6 := by linear_combination ex39 + (u6)*h7
      have h9 : y3 = 1 := by linear_combination (ey3a c0) + ey2
      have h10 : y4 = 0 := by linear_combination ey4 + h8
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h9 + (1)*h10
      have h12 : y5 = y1 := by linear_combination h11 - ey1
      exact h12
    · have h6 : (0:ℝ) ≤ -u2*u3 := by linear_combination c1 - ex33 + ex28
      have h7 : (0:ℝ) < u2*u3 := by linear_combination c0 - ey1 + ey0
      exact (lt_irrefl (0:ℝ) (by linear_combination h6 + h7)).elim
  · have h7 : y3 = 0 := by linear_combination (ey3b c0) + ey1
    have h8 : y4 = -u6 + u6*x36 := by linear_combination ey4 + ex39
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*h7 + (0)*h8
    have h10 : y5 = y1 := by linear_combination h9 - ey1
    exact h10

/-- left vapour when occupied -/
def Fact20 (s u n : Nat → ℝ) : Prop := ((if (0:ℝ) < ((u 2) * (u 3)) then (1:ℝ) else (0:ℝ)) * ((n 9) - (u 6))) = (0:ℝ)

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  rw [← (Graph.input wf s u 2 18 rfl rfl), ← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 6 22 rfl rfl)]
  exact core20 (g.valR s u 18) (g.valR s u 19) (g.valR s u 22) (g.valR s u 24) (g.valR s u 28) (g.valR s u 33) (g.valR s u 36) (g.valR s u 39) _ (0:ℝ) (1:ℝ) (if (0:ℝ) < ((g.valR s u 18) * (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (fun h => ite_yes (Graph.row wf s u 12 36 (.ite .gt 33 28 24 28) rfl rfl) h) (Graph.row wf s u 15 39 (.bin .mul 22 36) rfl rfl) rfl (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core21 (u2 u3 u6 x28 x33 x36 x39 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex33 : x33 = (u2 * u3))
    (ex36b : x33 ≤ x28 → x36 = x28)
    (ex39 : x39 = (u6 * x36))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u2 * u3))
    (ey2 : y2 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3a : y2 < y1 → y3 = y0)
    (ey3b : y1 ≤ y2 → y3 = y2)
    (ey4 : y4 = (y0 - y3))
    (ey5 : y5 = (x39 * y4))
    : y5 = y2 := by
  rcases lt_or_ge y2 y1 with c0 | c0
  · have h7 : y3 = 1 := by linear_combination (ey3a c0) + ey0
    have h8 : y4 = 0 := by linear_combination ey4 + ey0 - h7
    have h9 : y5 = 0 := by linear_combination ey5 + (y4)*ex39 + (u6*x36)*h8
    have h10 : y5 = y2 := by linear_combination h9 - ey2
    exact h10
  · rcases lt_or_ge x28 x33 with c1 | c1
    · have h6 : (0:ℝ) < u2*u3 := by linear_combination c1 - ex28 + ex33
      have h7 : (0:ℝ) ≤ -u2*u3 := by linear_combination c0 - ey1 + ey2
      exact (lt_irrefl (0:ℝ) (by linear_combination h6 + h7)).elim
    · have h7 : x36 = 0 := by linear_combination (ex36b c1) + ex28
      have h8 : x39 = 0 := by linear_combination ex39 + (u6)*h7
      have h9 : y3 = 0 := by linear_combination (ey3b c0) + ey2
      have h10 : y4 = 1 := by linear_combination ey4 + ey0 - h9
      have h11 : y5 = 0 := by linear_combination ey5 + (y4)*h8 + (0)*h10
      have h12 : y5 = y2 := by linear_combination h11 - ey2
      exact h12

/-- left vapour when empty -/
def Fact21 (s u n : Nat → ℝ) : Prop := ((n 9) * ((1:ℝ) - (if (0:ℝ) < ((u 2) * (u 3)) then (1:ℝ) else (0:ℝ)))) = (0:ℝ)

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  rw [← (Graph.input wf s u 2 18 rfl rfl), ← (Graph.input wf s u 3 19 rfl rfl)]
  exact core21 (g.valR s u 18) (g.valR s u 19) (g.valR s u 22) (g.valR s u 28) (g.valR s u 33) (g.valR s u 36) (g.valR s u 39) (1:ℝ) _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 18) * (g.valR s u 19)) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 9 33 (.bin .mul 18 19) rfl rfl) (fun h => ite_no (Graph.row wf s u 12 36 (.ite .gt 33 28 24 28) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 39 (.bin .mul 22 36) rfl rfl) (by norm_num) rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core22 (u0 u2 u3 x24 x28 x40 x41 x42 x48 y0 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex42 : x42 = (u0 * x41))
    (ex48 : x48 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (g0 : x48 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x24 + ((0:ℕ):ℝ)/2^0)
    (g6 : x28 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x42 := by
  have h0 : (0:ℝ) ≤ -1/8 + u0 := by linear_combination g0 - ex48
  have h3 : (0:ℝ) ≤ 1 - u2 := by linear_combination g5 + ex24
  have h4 : (0:ℝ) ≤ u3 := by linear_combination g6 - ex28
  have h6 : x40 = 1 - u2 := by linear_combination ex40 + ex24
  have h7 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h6
  have h8 : x42 = -u0*u2*u3 + u0*u3 := by linear_combination ex42 + (u0)*h7
  have h9 : (0:ℝ) < u0 := by linear_combination h0
  have h10 : (0:ℝ) ≤ -u0*u2*u3 + u0*u3 := by linear_combination (mul_nonneg (mul_nonneg h9.le h4) h3)
  have h11 : y0 ≤ x42 := by linear_combination h10 + ey0 - h8
  exact h11

/-- right nonnegative mass -/
def Fact22 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 10)

theorem fact22 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact22 s u (g.stepR u s) := by
  unfold Fact22
  exact core22 (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 24) (g.valR s u 28) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 48) (0:ℝ) (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (Graph.row wf s u 18 42 (.bin .mul 16 41) rfl rfl) (Graph.row wf s u 24 48 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (h.get 0 ⟨.ge, 16, 48⟩ rfl) (h.get 5 ⟨.le, 18, 24⟩ rfl) (h.get 6 ⟨.ge, 19, 28⟩ rfl) (by norm_num)

theorem core23 (u0 u1 x41 x42 x43 y0 y1 : ℝ)
    (ex42 : x42 = (u0 * x41))
    (ex43 : x43 = (u1 * x41))
    (ey0 : y0 = (x43 * u0))
    (ey1 : y1 = (x42 * u1))
    : y0 = y1 := by
  linear_combination (-1) * ey1 + ey0 + (u0) * ex43 + (-u1) * ex42

/-- right specific enthalpy -/
def Fact23 (s u n : Nat → ℝ) : Prop := ((n 11) * (u 0)) = ((n 10) * (u 1))

theorem fact23 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact23 s u (g.stepR u s) := by
  unfold Fact23
  rw [← (Graph.input wf s u 0 16 rfl rfl), ← (Graph.input wf s u 1 17 rfl rfl)]
  exact core23 (g.valR s u 16) (g.valR s u 17) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) _ _ (Graph.row wf s u 18 42 (.bin .mul 16 41) rfl rfl) (Graph.row wf s u 19 43 (.bin .mul 17 41) rfl rfl) rfl rfl

theorem core24 (u2 u3 u4 x24 x28 x40 x41 x44 x45 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex44a : x28 < x41 → x44 = x24)
    (ex45 : x45 = (u4 * x44))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u2))
    (ey2 : y2 = (u3 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4a : y3 < y2 → y4 = y0)
    (ey4b : y2 ≤ y3 → y4 = y3)
    (ey5 : y5 = (x45 - u4))
    (ey6 : y6 = (y4 * y5))
    : y6 = y3 := by
  rcases lt_or_ge y3 y2 with c0 | c0
  · rcases lt_or_ge x28 x41 with c1 | c1
    · have h11 : x44 = 1 := by linear_combination (ex44a c1) + ex24
      have h12 : x45 = u4 := by linear_combination ex45 + (u4)*h11
      have h13 : y4 = 1 := by linear_combination (ey4a c0) + ey0
      have h14 : y5 = 0 := by linear_combination ey5 + h12
      have h15 : y6 = 0 := by linear_combination ey6 + (y5)*h13 + (1)*h14
      have h16 : y6 = y3 := by linear_combination h15 - ey3
      exact h16
    · have h6 : x40 = 1 - u2 := by linear_combination ex40 + ex24
      have h7 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h6
      have h8 : (0:ℝ) ≤ u2*u3 - u3 := by linear_combination c1 - h7 + ex28
      have h9 : y1 = 1 - u2 := by linear_combination ey1 + ey0
      have h10 : y2 = -u2*u3 + u3 := by linear_combination ey2 + (u3)*h9
      have h11 : (0:ℝ) < -u2*u3 + u3 := by linear_combination c0 - ey3 + h10
      exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h11)).elim
  · have h11 : y4 = 0 := by linear_combination (ey4b c0) + ey3
    have h12 : y5 = -u4 + u4*x44 := by linear_combination ey5 + ex45
    have h13 : y6 = 0 := by linear_combination ey6 + (y5)*h11 + (0)*h12
    have h14 : y6 = y3 := by linear_combination h13 - ey3
    exact h14

/-- right K when occupied -/
def Fact24 (s u n : Nat → ℝ) : Prop := ((if (0:ℝ) < ((u 3) * ((1:ℝ) - (u 2))) then (1:ℝ) else (0:ℝ)) * ((n 12) - (u 4))) = (0:ℝ)

theorem fact24 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact24 s u (g.stepR u s) := by
  unfold Fact24
  rw [← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 2 18 rfl rfl), ← (Graph.input wf s u 4 20 rfl rfl)]
  exact core24 (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 24) (g.valR s u 28) (g.valR s u 40) (g.valR s u 41) (g.valR s u 44) (g.valR s u 45) (1:ℝ) _ _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 19) * ((1:ℝ) - (g.valR s u 18))) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (fun h => ite_yes (Graph.row wf s u 20 44 (.ite .gt 41 28 24 28) rfl rfl) h) (Graph.row wf s u 21 45 (.bin .mul 20 44) rfl rfl) (by norm_num) rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core25 (u2 u3 u4 x24 x28 x40 x41 x44 x45 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex44b : x41 ≤ x28 → x44 = x28)
    (ex45 : x45 = (u4 * x44))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u2))
    (ey2 : y2 = (u3 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4a : y3 < y2 → y4 = y0)
    (ey4b : y2 ≤ y3 → y4 = y3)
    (ey5 : y5 = (y0 - y4))
    (ey6 : y6 = (x45 * y5))
    : y6 = y3 := by
  rcases lt_or_ge y3 y2 with c0 | c0
  · have h11 : y4 = 1 := by linear_combination (ey4a c0) + ey0
    have h12 : y5 = 0 := by linear_combination ey5 + ey0 - h11
    have h13 : y6 = 0 := by linear_combination ey6 + (y5)*ex45 + (u4*x44)*h12
    have h14 : y6 = y3 := by linear_combination h13 - ey3
    exact h14
  · rcases lt_or_ge x28 x41 with c1 | c1
    · have h6 : x40 = 1 - u2 := by linear_combination ex40 + ex24
      have h7 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h6
      have h8 : (0:ℝ) < -u2*u3 + u3 := by linear_combination c1 - ex28 + h7
      have h9 : y1 = 1 - u2 := by linear_combination ey1 + ey0
      have h10 : y2 = -u2*u3 + u3 := by linear_combination ey2 + (u3)*h9
      have h11 : (0:ℝ) ≤ u2*u3 - u3 := by linear_combination c0 - h10 + ey3
      exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h11)).elim
    · have h11 : x44 = 0 := by linear_combination (ex44b c1) + ex28
      have h12 : x45 = 0 := by linear_combination ex45 + (u4)*h11
      have h13 : y4 = 0 := by linear_combination (ey4b c0) + ey3
      have h14 : y5 = 1 := by linear_combination ey5 + ey0 - h13
      have h15 : y6 = 0 := by linear_combination ey6 + (y5)*h12 + (0)*h14
      have h16 : y6 = y3 := by linear_combination h15 - ey3
      exact h16

/-- right K when empty -/
def Fact25 (s u n : Nat → ℝ) : Prop := ((n 12) * ((1:ℝ) - (if (0:ℝ) < ((u 3) * ((1:ℝ) - (u 2))) then (1:ℝ) else (0:ℝ)))) = (0:ℝ)

theorem fact25 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact25 s u (g.stepR u s) := by
  unfold Fact25
  rw [← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 2 18 rfl rfl)]
  exact core25 (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 24) (g.valR s u 28) (g.valR s u 40) (g.valR s u 41) (g.valR s u 44) (g.valR s u 45) (1:ℝ) _ _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 19) * ((1:ℝ) - (g.valR s u 18))) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (fun h => ite_no (Graph.row wf s u 20 44 (.ite .gt 41 28 24 28) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 21 45 (.bin .mul 20 44) rfl rfl) (by norm_num) rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core26 (u2 u3 u5 x24 x28 x40 x41 x44 x46 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex44a : x28 < x41 → x44 = x24)
    (ex46 : x46 = (u5 * x44))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u2))
    (ey2 : y2 = (u3 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4a : y3 < y2 → y4 = y0)
    (ey4b : y2 ≤ y3 → y4 = y3)
    (ey5 : y5 = (x46 - u5))
    (ey6 : y6 = (y4 * y5))
    : y6 = y3 := by
  rcases lt_or_ge y3 y2 with c0 | c0
  · rcases lt_or_ge x28 x41 with c1 | c1
    · have h11 : x44 = 1 := by linear_combination (ex44a c1) + ex24
      have h12 : x46 = u5 := by linear_combination ex46 + (u5)*h11
      have h13 : y4 = 1 := by linear_combination (ey4a c0) + ey0
      have h14 : y5 = 0 := by linear_combination ey5 + h12
      have h15 : y6 = 0 := by linear_combination ey6 + (y5)*h13 + (1)*h14
      have h16 : y6 = y3 := by linear_combination h15 - ey3
      exact h16
    · have h6 : x40 = 1 - u2 := by linear_combination ex40 + ex24
      have h7 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h6
      have h8 : (0:ℝ) ≤ u2*u3 - u3 := by linear_combination c1 - h7 + ex28
      have h9 : y1 = 1 - u2 := by linear_combination ey1 + ey0
      have h10 : y2 = -u2*u3 + u3 := by linear_combination ey2 + (u3)*h9
      have h11 : (0:ℝ) < -u2*u3 + u3 := by linear_combination c0 - ey3 + h10
      exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h11)).elim
  · have h11 : y4 = 0 := by linear_combination (ey4b c0) + ey3
    have h12 : y5 = -u5 + u5*x44 := by linear_combination ey5 + ex46
    have h13 : y6 = 0 := by linear_combination ey6 + (y5)*h11 + (0)*h12
    have h14 : y6 = y3 := by linear_combination h13 - ey3
    exact h14

/-- right liquid when occupied -/
def Fact26 (s u n : Nat → ℝ) : Prop := ((if (0:ℝ) < ((u 3) * ((1:ℝ) - (u 2))) then (1:ℝ) else (0:ℝ)) * ((n 13) - (u 5))) = (0:ℝ)

theorem fact26 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact26 s u (g.stepR u s) := by
  unfold Fact26
  rw [← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 2 18 rfl rfl), ← (Graph.input wf s u 5 21 rfl rfl)]
  exact core26 (g.valR s u 18) (g.valR s u 19) (g.valR s u 21) (g.valR s u 24) (g.valR s u 28) (g.valR s u 40) (g.valR s u 41) (g.valR s u 44) (g.valR s u 46) (1:ℝ) _ _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 19) * ((1:ℝ) - (g.valR s u 18))) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (fun h => ite_yes (Graph.row wf s u 20 44 (.ite .gt 41 28 24 28) rfl rfl) h) (Graph.row wf s u 22 46 (.bin .mul 21 44) rfl rfl) (by norm_num) rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core27 (u2 u3 u5 x24 x28 x40 x41 x44 x46 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex44b : x41 ≤ x28 → x44 = x28)
    (ex46 : x46 = (u5 * x44))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u2))
    (ey2 : y2 = (u3 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4a : y3 < y2 → y4 = y0)
    (ey4b : y2 ≤ y3 → y4 = y3)
    (ey5 : y5 = (y0 - y4))
    (ey6 : y6 = (x46 * y5))
    : y6 = y3 := by
  rcases lt_or_ge y3 y2 with c0 | c0
  · have h11 : y4 = 1 := by linear_combination (ey4a c0) + ey0
    have h12 : y5 = 0 := by linear_combination ey5 + ey0 - h11
    have h13 : y6 = 0 := by linear_combination ey6 + (y5)*ex46 + (u5*x44)*h12
    have h14 : y6 = y3 := by linear_combination h13 - ey3
    exact h14
  · rcases lt_or_ge x28 x41 with c1 | c1
    · have h6 : x40 = 1 - u2 := by linear_combination ex40 + ex24
      have h7 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h6
      have h8 : (0:ℝ) < -u2*u3 + u3 := by linear_combination c1 - ex28 + h7
      have h9 : y1 = 1 - u2 := by linear_combination ey1 + ey0
      have h10 : y2 = -u2*u3 + u3 := by linear_combination ey2 + (u3)*h9
      have h11 : (0:ℝ) ≤ u2*u3 - u3 := by linear_combination c0 - h10 + ey3
      exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h11)).elim
    · have h11 : x44 = 0 := by linear_combination (ex44b c1) + ex28
      have h12 : x46 = 0 := by linear_combination ex46 + (u5)*h11
      have h13 : y4 = 0 := by linear_combination (ey4b c0) + ey3
      have h14 : y5 = 1 := by linear_combination ey5 + ey0 - h13
      have h15 : y6 = 0 := by linear_combination ey6 + (y5)*h12 + (0)*h14
      have h16 : y6 = y3 := by linear_combination h15 - ey3
      exact h16

/-- right liquid when empty -/
def Fact27 (s u n : Nat → ℝ) : Prop := ((n 13) * ((1:ℝ) - (if (0:ℝ) < ((u 3) * ((1:ℝ) - (u 2))) then (1:ℝ) else (0:ℝ)))) = (0:ℝ)

theorem fact27 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact27 s u (g.stepR u s) := by
  unfold Fact27
  rw [← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 2 18 rfl rfl)]
  exact core27 (g.valR s u 18) (g.valR s u 19) (g.valR s u 21) (g.valR s u 24) (g.valR s u 28) (g.valR s u 40) (g.valR s u 41) (g.valR s u 44) (g.valR s u 46) (1:ℝ) _ _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 19) * ((1:ℝ) - (g.valR s u 18))) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (fun h => ite_no (Graph.row wf s u 20 44 (.ite .gt 41 28 24 28) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 22 46 (.bin .mul 21 44) rfl rfl) (by norm_num) rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core28 (u2 u3 u6 x24 x28 x40 x41 x44 x47 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex44a : x28 < x41 → x44 = x24)
    (ex47 : x47 = (u6 * x44))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u2))
    (ey2 : y2 = (u3 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4a : y3 < y2 → y4 = y0)
    (ey4b : y2 ≤ y3 → y4 = y3)
    (ey5 : y5 = (x47 - u6))
    (ey6 : y6 = (y4 * y5))
    : y6 = y3 := by
  rcases lt_or_ge y3 y2 with c0 | c0
  · rcases lt_or_ge x28 x41 with c1 | c1
    · have h11 : x44 = 1 := by linear_combination (ex44a c1) + ex24
      have h12 : x47 = u6 := by linear_combination ex47 + (u6)*h11
      have h13 : y4 = 1 := by linear_combination (ey4a c0) + ey0
      have h14 : y5 = 0 := by linear_combination ey5 + h12
      have h15 : y6 = 0 := by linear_combination ey6 + (y5)*h13 + (1)*h14
      have h16 : y6 = y3 := by linear_combination h15 - ey3
      exact h16
    · have h6 : x40 = 1 - u2 := by linear_combination ex40 + ex24
      have h7 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h6
      have h8 : (0:ℝ) ≤ u2*u3 - u3 := by linear_combination c1 - h7 + ex28
      have h9 : y1 = 1 - u2 := by linear_combination ey1 + ey0
      have h10 : y2 = -u2*u3 + u3 := by linear_combination ey2 + (u3)*h9
      have h11 : (0:ℝ) < -u2*u3 + u3 := by linear_combination c0 - ey3 + h10
      exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h11)).elim
  · have h11 : y4 = 0 := by linear_combination (ey4b c0) + ey3
    have h12 : y5 = -u6 + u6*x44 := by linear_combination ey5 + ex47
    have h13 : y6 = 0 := by linear_combination ey6 + (y5)*h11 + (0)*h12
    have h14 : y6 = y3 := by linear_combination h13 - ey3
    exact h14

/-- right vapour when occupied -/
def Fact28 (s u n : Nat → ℝ) : Prop := ((if (0:ℝ) < ((u 3) * ((1:ℝ) - (u 2))) then (1:ℝ) else (0:ℝ)) * ((n 14) - (u 6))) = (0:ℝ)

theorem fact28 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact28 s u (g.stepR u s) := by
  unfold Fact28
  rw [← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 2 18 rfl rfl), ← (Graph.input wf s u 6 22 rfl rfl)]
  exact core28 (g.valR s u 18) (g.valR s u 19) (g.valR s u 22) (g.valR s u 24) (g.valR s u 28) (g.valR s u 40) (g.valR s u 41) (g.valR s u 44) (g.valR s u 47) (1:ℝ) _ _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 19) * ((1:ℝ) - (g.valR s u 18))) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (fun h => ite_yes (Graph.row wf s u 20 44 (.ite .gt 41 28 24 28) rfl rfl) h) (Graph.row wf s u 23 47 (.bin .mul 22 44) rfl rfl) (by norm_num) rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core29 (u2 u3 u6 x24 x28 x40 x41 x44 x47 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex24 : x24 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex28 : x28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex40 : x40 = (x24 - u2))
    (ex41 : x41 = (u3 * x40))
    (ex44b : x41 ≤ x28 → x44 = x28)
    (ex47 : x47 = (u6 * x44))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u2))
    (ey2 : y2 = (u3 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4a : y3 < y2 → y4 = y0)
    (ey4b : y2 ≤ y3 → y4 = y3)
    (ey5 : y5 = (y0 - y4))
    (ey6 : y6 = (x47 * y5))
    : y6 = y3 := by
  rcases lt_or_ge y3 y2 with c0 | c0
  · have h11 : y4 = 1 := by linear_combination (ey4a c0) + ey0
    have h12 : y5 = 0 := by linear_combination ey5 + ey0 - h11
    have h13 : y6 = 0 := by linear_combination ey6 + (y5)*ex47 + (u6*x44)*h12
    have h14 : y6 = y3 := by linear_combination h13 - ey3
    exact h14
  · rcases lt_or_ge x28 x41 with c1 | c1
    · have h6 : x40 = 1 - u2 := by linear_combination ex40 + ex24
      have h7 : x41 = -u2*u3 + u3 := by linear_combination ex41 + (u3)*h6
      have h8 : (0:ℝ) < -u2*u3 + u3 := by linear_combination c1 - ex28 + h7
      have h9 : y1 = 1 - u2 := by linear_combination ey1 + ey0
      have h10 : y2 = -u2*u3 + u3 := by linear_combination ey2 + (u3)*h9
      have h11 : (0:ℝ) ≤ u2*u3 - u3 := by linear_combination c0 - h10 + ey3
      exact (lt_irrefl (0:ℝ) (by linear_combination h8 + h11)).elim
    · have h11 : x44 = 0 := by linear_combination (ex44b c1) + ex28
      have h12 : x47 = 0 := by linear_combination ex47 + (u6)*h11
      have h13 : y4 = 0 := by linear_combination (ey4b c0) + ey3
      have h14 : y5 = 1 := by linear_combination ey5 + ey0 - h13
      have h15 : y6 = 0 := by linear_combination ey6 + (y5)*h12 + (0)*h14
      have h16 : y6 = y3 := by linear_combination h15 - ey3
      exact h16

/-- right vapour when empty -/
def Fact29 (s u n : Nat → ℝ) : Prop := ((n 14) * ((1:ℝ) - (if (0:ℝ) < ((u 3) * ((1:ℝ) - (u 2))) then (1:ℝ) else (0:ℝ)))) = (0:ℝ)

theorem fact29 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact29 s u (g.stepR u s) := by
  unfold Fact29
  rw [← (Graph.input wf s u 3 19 rfl rfl), ← (Graph.input wf s u 2 18 rfl rfl)]
  exact core29 (g.valR s u 18) (g.valR s u 19) (g.valR s u 22) (g.valR s u 24) (g.valR s u 28) (g.valR s u 40) (g.valR s u 41) (g.valR s u 44) (g.valR s u 47) (1:ℝ) _ _ (0:ℝ) (if (0:ℝ) < ((g.valR s u 19) * ((1:ℝ) - (g.valR s u 18))) then (1:ℝ) else (0:ℝ)) _ _ (Graph.row wf s u 0 24 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 4 28 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 40 (.bin .sub 24 18) rfl rfl) (Graph.row wf s u 17 41 (.bin .mul 19 40) rfl rfl) (fun h => ite_no (Graph.row wf s u 20 44 (.ite .gt 41 28 24 28) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 23 47 (.bin .mul 22 44) rfl rfl) (by norm_num) rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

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
    Fact12 s u (g.stepR u s) ∧
    Fact13 s u (g.stepR u s) ∧
    Fact14 s u (g.stepR u s) ∧
    Fact15 s u (g.stepR u s) ∧
    Fact16 s u (g.stepR u s) ∧
    Fact17 s u (g.stepR u s) ∧
    Fact18 s u (g.stepR u s) ∧
    Fact19 s u (g.stepR u s) ∧
    Fact20 s u (g.stepR u s) ∧
    Fact21 s u (g.stepR u s) ∧
    Fact22 s u (g.stepR u s) ∧
    Fact23 s u (g.stepR u s) ∧
    Fact24 s u (g.stepR u s) ∧
    Fact25 s u (g.stepR u s) ∧
    Fact26 s u (g.stepR u s) ∧
    Fact27 s u (g.stepR u s) ∧
    Fact28 s u (g.stepR u s) ∧
    Fact29 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h, fact14 h, fact15 h, fact16 h, fact17 h, fact18 h, fact19 h, fact20 h, fact21 h, fact22 h, fact23 h, fact24 h, fact25 h, fact26 h, fact27 h, fact28 h, fact29 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 24 30, .test 16, .test 17])
def gStep : StepCert := ⟨640, gPlan, [(0, 524289, 68), (1, 524289, 51), (2, 524289, 60), (3, 524289, 72), (4, 524289, 72), (5, 524289, 68), (6, 524289, 51), (7, 524289, 60), (8, 524289, 72), (9, 524289, 72), (10, 786433, 68), (11, 786433, 51), (12, 524289, 60), (13, 524289, 72), (14, 524289, 72), (15, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 3, 639), (17, 3, 639)], [(5, 524289, 72), (12, 524289, 72), (20, 524289, 71)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 639), (3, 639)], [(524289, 68), (524289, 51), (524289, 60), (524289, 72), (524289, 72), (524289, 68), (524289, 51), (524289, 60), (524289, 72), (524289, 72), (786433, 68), (786433, 51), (524289, 60), (524289, 72), (524289, 72), (0, 0)], [(5, 524289, 72), (12, 524289, 72), (20, 524289, 71)], 1, [(524289, 68), (524289, 51), (524289, 60), (524289, 72), (524289, 72), (524289, 68), (524289, 51), (524289, 60), (524289, 72), (524289, 72), (786433, 68), (786433, 51), (524289, 60), (524289, 72), (524289, 72), (0, 0)], [(5, 524289, 72), (12, 524289, 72), (20, 524289, 71)]⟩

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
def stepSource : Source := ⟨16, 8, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .inp 6,
    .inp 7,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 8 3,
    .bin .mul 2 3,
    .bin .sub 8 2,
    .bin .mul 3 11,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 9 13 8 13,
    .bin .mul 0 9,
    .bin .mul 1 9,
    .bin .mul 4 14,
    .bin .mul 5 14,
    .bin .mul 6 14,
    .ite .gt 10 13 8 13,
    .bin .mul 0 10,
    .bin .mul 1 10,
    .bin .mul 4 20,
    .bin .mul 5 20,
    .bin .mul 6 20,
    .ite .gt 12 13 8 13,
    .bin .mul 0 12,
    .bin .mul 1 12,
    .bin .mul 4 26,
    .bin .mul 5 26,
    .bin .mul 6 26,
    .bin .mul 3 9,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc130000000000000 (-1048576) 1,
    .lit 0x4130000000000000 (1048576) 1,
    .lit 0x40b0000000000000 (4096) 1],
  [15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 7], [⟨.ge, 0, 33⟩, ⟨.le, 0, 34⟩, ⟨.ge, 1, 35⟩, ⟨.le, 1, 36⟩, ⟨.ge, 2, 13⟩, ⟨.le, 2, 8⟩, ⟨.ge, 3, 13⟩, ⟨.le, 3, 8⟩, ⟨.ge, 4, 13⟩, ⟨.le, 4, 37⟩, ⟨.ge, 5, 13⟩, ⟨.le, 5, 8⟩, ⟨.ge, 6, 13⟩, ⟨.le, 6, 8⟩, ⟨.ge, 7, 13⟩, ⟨.le, 7, 8⟩, ⟨.ge, 32, 13⟩, ⟨.le, 32, 13⟩]⟩
def stepIds : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 33, 40, 41, 28, 29, 26, 27, 30, 31, 32, 36, 34, 35, 37, 38, 39, 44, 42, 43, 45, 46, 47, 53, 48, 49, 50, 51, 52]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
