import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 18, [
    .bin .sub 4 8,
    .bin .mul 20 22,
    .bin .add 0 23,
    .bin .sub 12 16,
    .bin .mul 21 25,
    .bin .add 24 26,
    .bin .sub 5 9,
    .bin .mul 20 28,
    .bin .add 1 29,
    .bin .sub 13 17,
    .bin .mul 21 31,
    .bin .add 30 32,
    .bin .sub 6 10,
    .bin .mul 20 34,
    .bin .add 2 35,
    .bin .sub 14 18,
    .bin .mul 21 37,
    .bin .add 36 38,
    .bin .sub 7 11,
    .bin .mul 20 40,
    .bin .add 3 41,
    .bin .sub 15 19,
    .bin .mul 21 43,
    .bin .add 42 44,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fd0000000000000 (1) 4],
  [27, 33, 39, 45], [⟨.ge, 0, 46⟩, ⟨.le, 0, 47⟩, ⟨.ge, 1, 46⟩, ⟨.le, 1, 47⟩, ⟨.ge, 2, 46⟩, ⟨.le, 2, 47⟩, ⟨.ge, 3, 46⟩, ⟨.le, 3, 47⟩, ⟨.ge, 4, 48⟩, ⟨.le, 4, 49⟩, ⟨.ge, 5, 48⟩, ⟨.le, 5, 49⟩, ⟨.ge, 6, 48⟩, ⟨.le, 6, 49⟩, ⟨.ge, 7, 48⟩, ⟨.le, 7, 49⟩, ⟨.ge, 8, 48⟩, ⟨.le, 8, 49⟩, ⟨.ge, 9, 48⟩, ⟨.le, 9, 49⟩, ⟨.ge, 10, 48⟩, ⟨.le, 10, 49⟩, ⟨.ge, 11, 48⟩, ⟨.le, 11, 49⟩, ⟨.ge, 12, 48⟩, ⟨.le, 12, 49⟩, ⟨.ge, 13, 48⟩, ⟨.le, 13, 49⟩, ⟨.ge, 14, 48⟩, ⟨.le, 14, 49⟩, ⟨.ge, 15, 48⟩, ⟨.le, 15, 49⟩, ⟨.ge, 16, 48⟩, ⟨.le, 16, 49⟩, ⟨.ge, 17, 48⟩, ⟨.le, 17, 49⟩, ⟨.ge, 18, 48⟩, ⟨.le, 18, 49⟩, ⟨.ge, 19, 48⟩, ⟨.le, 19, 49⟩, ⟨.ge, 20, 50⟩, ⟨.le, 20, 51⟩, ⟨.ge, 21, 50⟩, ⟨.le, 21, 51⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 206, 219, 48, [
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
    .ldF 215 7 0,
    .ldF 216 7 8,
    .ldF 217 7 16,
    .ldF 218 7 24,
    .cvta 13 2,
    .madw 15 1 144 13,
    .ldF 29 15 0,
    .ldF 30 15 8,
    .ldF 31 15 16,
    .ldF 32 15 24,
    .ldF 33 15 32,
    .ldF 34 15 40,
    .ldF 35 15 48,
    .ldF 36 15 56,
    .ldF 37 15 64,
    .ldF 38 15 72,
    .ldF 39 15 80,
    .ldF 40 15 88,
    .ldF 41 15 96,
    .ldF 42 15 104,
    .ldF 43 15 112,
    .ldF 44 15 120,
    .ldF 45 15 128,
    .ldF 46 15 136,
    .bin .sub 47 29 33,
    .bin .mul 50 45 47,
    .bin .sub 53 37 41,
    .bin .mul 56 46 53,
    .bin .sub 59 30 34,
    .bin .mul 62 45 59,
    .bin .sub 65 38 42,
    .bin .mul 68 46 65,
    .bin .sub 71 31 35,
    .bin .mul 74 45 71,
    .bin .sub 77 39 43,
    .bin .mul 80 46 77,
    .bin .sub 83 32 36,
    .bin .mul 86 45 83,
    .bin .sub 89 40 44,
    .bin .mul 92 46 89,
    .immF 156 13835058055282163712,
    .bit .ge 15 29 156,
    .imm32 205 1,
    .and32 16 205 15,
    .immF 158 4611686018427387904,
    .bit .le 19 29 158,
    .and32 20 16 19,
    .bit .ge 23 30 156,
    .and32 24 20 23,
    .bit .le 27 30 158,
    .and32 28 24 27,
    .bit .ge 31 31 156,
    .and32 32 28 31,
    .bit .le 35 31 158,
    .and32 36 32 35,
    .bit .ge 39 32 156,
    .and32 40 36 39,
    .bit .le 43 32 158,
    .and32 44 40 43,
    .bit .ge 47 33 156,
    .and32 48 44 47,
    .bit .le 51 33 158,
    .and32 52 48 51,
    .bit .ge 55 34 156,
    .and32 56 52 55,
    .bit .le 59 34 158,
    .and32 60 56 59,
    .bit .ge 63 35 156,
    .and32 64 60 63,
    .bit .le 67 35 158,
    .and32 68 64 67,
    .bit .ge 71 36 156,
    .and32 72 68 71,
    .bit .le 75 36 158,
    .and32 76 72 75,
    .bit .ge 79 37 156,
    .and32 80 76 79,
    .bit .le 83 37 158,
    .and32 84 80 83,
    .bit .ge 87 38 156,
    .and32 88 84 87,
    .bit .le 91 38 158,
    .and32 92 88 91,
    .bit .ge 95 39 156,
    .and32 96 92 95,
    .bit .le 99 39 158,
    .and32 100 96 99,
    .bit .ge 103 40 156,
    .and32 104 100 103,
    .bit .le 107 40 158,
    .and32 108 104 107,
    .bit .ge 111 41 156,
    .and32 112 108 111,
    .bit .le 115 41 158,
    .and32 116 112 115,
    .bit .ge 119 42 156,
    .and32 120 116 119,
    .bit .le 123 42 158,
    .and32 124 120 123,
    .bit .ge 127 43 156,
    .and32 128 124 127,
    .bit .le 131 43 158,
    .and32 132 128 131,
    .bit .ge 135 44 156,
    .and32 136 132 135,
    .bit .le 139 44 158,
    .and32 140 136 139,
    .immF 164 0,
    .bit .ge 143 45 164,
    .and32 144 140 143,
    .immF 166 4598175219545276416,
    .bit .le 147 45 166,
    .and32 148 144 147,
    .bit .ge 151 46 164,
    .and32 152 148 151,
    .bit .le 155 46 166,
    .and32 156 152 155,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 205 1,
    .imm32 203 0,
    .movF 211 218,
    .movF 212 217,
    .movF 213 216,
    .movF 214 215], .next⟩,
  ⟨some 3, true, [
    .and32 162 205 156,
    .bin .add 167 214 50,
    .bin .add 215 167 56,
    .bin .add 173 213 62,
    .bin .add 216 173 68,
    .bin .add 179 212 74,
    .bin .add 217 179 80,
    .bin .add 185 211 86,
    .bin .add 218 185 92,
    .immF 204 13844065254536904704,
    .bit .ge 165 214 204,
    .and32 166 162 165,
    .immF 206 4620693217682128896,
    .bit .le 169 214 206,
    .and32 170 166 169,
    .bit .ge 173 213 204,
    .and32 174 170 173,
    .bit .le 177 213 206,
    .and32 178 174 177,
    .bit .ge 181 212 204,
    .and32 182 178 181,
    .bit .le 185 212 206,
    .and32 186 182 185,
    .bit .ge 189 211 204,
    .and32 190 186 189,
    .bit .le 193 211 206,
    .and32 205 190 193,
    .add32 203 203 1,
    .setpR .lt 3 203 8,
    .movF 211 218,
    .movF 212 217,
    .movF 213 216,
    .movF 214 215], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 35 3,
    .madw 37 1 32 35,
    .cvta 39 4,
    .madw 41 1 4 39,
    .stF 37 0 215,
    .stF 37 8 216,
    .stF 37 16 217,
    .stF 37 24 218,
    .st32 41 0 205], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35, 37, 38, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35, 37, 38, 40, 41, 43, 44, 0, 8, 0, 0, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 0, 40, 0, 0, 41, 0, 42, 0, 43, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 24, 27, 30, 33, 36, 39, 42, 45, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(214, (.val 0)), (50, (.val 23)), (56, (.val 26)), (213, (.val 1)), (62, (.val 29)), (68, (.val 32)), (212, (.val 2)), (74, (.val 35)), (80, (.val 38)), (211, (.val 3)), (86, (.val 41)), (92, (.val 44))], [(205, (.flg true 0)), (156, (.flg false 17592186044160)), (203, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(215, (.val 0)), (216, (.val 1)), (217, (.val 2)), (218, (.val 3))], [(1, .env), (205, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 u4 u8 u12 u16 u17 x22 x23 x24 x25 x26 x27 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex22 : x22 = (u0 - u4))
    (ex23 : x23 = (u16 * x22))
    (ex24 : x24 = (s0 + x23))
    (ex25 : x25 = (u8 - u12))
    (ex26 : x26 = (u17 * x25))
    (ex27 : x27 = (x24 + x26))
    (ey0 : y0 = (u4 * u16))
    (ey1 : y1 = (x27 + y0))
    (ey2 : y2 = (u12 * u17))
    (ey3 : y3 = (y1 + y2))
    (ey4 : y4 = (u0 * u16))
    (ey5 : y5 = (s0 + y4))
    (ey6 : y6 = (u8 * u17))
    (ey7 : y7 = (y5 + y6))
    : y3 = y7 := by
  have h14 : x23 = u0*u16 - u16*u4 := by linear_combination ex23 + (u16)*ex22
  have h15 : x24 = s0 + u0*u16 - u16*u4 := by linear_combination ex24 + h14
  have h16 : x26 = -u12*u17 + u17*u8 := by linear_combination ex26 + (u17)*ex25
  have h17 : x27 = s0 + u0*u16 - u12*u17 - u16*u4 + u17*u8 := by linear_combination ex27 + h15 + h16
  have h18 : y1 = s0 + u0*u16 - u12*u17 + u17*u8 := by linear_combination ey1 + h17 + ey0
  have h19 : y5 = s0 + u0*u16 := by linear_combination ey5 + ey4
  have h20 : y3 = s0 + u0*u16 + u17*u8 := by linear_combination ey3 + h18 + ey2
  have h21 : y7 = s0 + u0*u16 + u17*u8 := by linear_combination ey7 + h19 + ey6
  have h22 : y3 = y7 := by linear_combination h20 - h21
  exact h22

/-- channel 0 flux balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 0) + ((u 4) * (u 16))) + ((u 12) * (u 17))) = (((s 0) + ((u 0) * (u 16))) + ((u 8) * (u 17)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 12 16 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 22 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 23 (.bin .mul 20 22) rfl rfl) (Graph.row wf s u 2 24 (.bin .add 0 23) rfl rfl) (Graph.row wf s u 3 25 (.bin .sub 12 16) rfl rfl) (Graph.row wf s u 4 26 (.bin .mul 21 25) rfl rfl) (Graph.row wf s u 5 27 (.bin .add 24 26) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s0 u0 u4 u8 u12 u16 u17 x22 x23 x24 x25 x26 x27 x48 x49 x50 y0 y1 y2 y3 : ℝ)
    (ex22 : x22 = (u0 - u4))
    (ex23 : x23 = (u16 * x22))
    (ex24 : x24 = (s0 + x23))
    (ex25 : x25 = (u8 - u12))
    (ex26 : x26 = (u17 * x25))
    (ex27 : x27 = (x24 + x26))
    (ex48 : x48 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g9 : u0 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g16 : x48 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g32 : x48 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g40 : x50 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g42 : x50 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x27 - s0))
    (ey1 : y1 = (u16 + u17))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 * y2))
    : y0 ≤ y3 := by
  have h3 : (0:ℝ) ≤ 2 - u0 := by linear_combination g9 + ex49
  have h4 : (0:ℝ) ≤ 2 + u4 := by linear_combination g16 - ex48
  have h7 : (0:ℝ) ≤ 2 - u8 := by linear_combination g25 + ex49
  have h8 : (0:ℝ) ≤ 2 + u12 := by linear_combination g32 - ex48
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex50
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex50
  have h14 : x23 = u0*u16 - u16*u4 := by linear_combination ex23 + (u16)*ex22
  have h15 : x24 = s0 + u0*u16 - u16*u4 := by linear_combination ex24 + h14
  have h16 : x26 = -u12*u17 + u17*u8 := by linear_combination ex26 + (u17)*ex25
  have h17 : x27 = s0 + u0*u16 - u12*u17 - u16*u4 + u17*u8 := by linear_combination ex27 + h15 + h16
  have h18 : y0 = u0*u16 - u12*u17 - u16*u4 + u17*u8 := by linear_combination ey0 + h17
  have h19 : y3 = 4*u16 + 4*u17 := by linear_combination ey3 + (y2)*ey1 + (u16 + u17)*ey2
  have h20 : (0:ℝ) ≤ -u0*u16 + u12*u17 + 4*u16 + u16*u4 + 4*u17 - u17*u8 := by linear_combination (mul_nonneg h10 h3) + (mul_nonneg h10 h4) + (mul_nonneg h12 h7) + (mul_nonneg h12 h8)
  have h21 : y0 ≤ y3 := by linear_combination h20 + h18 - h19
  exact h21

/-- channel 0 increase -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 0) - (s 0)) ≤ (((u 16) + (u 17)) * (4:ℝ))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) _ _ (4:ℝ) _ (Graph.row wf s u 0 22 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 23 (.bin .mul 20 22) rfl rfl) (Graph.row wf s u 2 24 (.bin .add 0 23) rfl rfl) (Graph.row wf s u 3 25 (.bin .sub 12 16) rfl rfl) (Graph.row wf s u 4 26 (.bin .mul 21 25) rfl rfl) (Graph.row wf s u 5 27 (.bin .add 24 26) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 9 ⟨.le, 4, 49⟩ rfl) (h.get 16 ⟨.ge, 8, 48⟩ rfl) (h.get 25 ⟨.le, 12, 49⟩ rfl) (h.get 32 ⟨.ge, 16, 48⟩ rfl) (h.get 40 ⟨.ge, 20, 50⟩ rfl) (h.get 42 ⟨.ge, 21, 50⟩ rfl) rfl rfl (by norm_num) rfl

theorem core2 (s0 u0 u4 u8 u12 u16 u17 x22 x23 x24 x25 x26 x27 x48 x49 x50 y0 y1 y2 y3 : ℝ)
    (ex22 : x22 = (u0 - u4))
    (ex23 : x23 = (u16 * x22))
    (ex24 : x24 = (s0 + x23))
    (ex25 : x25 = (u8 - u12))
    (ex26 : x26 = (u17 * x25))
    (ex27 : x27 = (x24 + x26))
    (ex48 : x48 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g8 : x48 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g17 : u4 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g24 : x48 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g33 : u12 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g40 : x50 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g42 : x50 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - x27))
    (ey1 : y1 = (u16 + u17))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 * y2))
    : y0 ≤ y3 := by
  have h2 : (0:ℝ) ≤ 2 + u0 := by linear_combination g8 - ex48
  have h5 : (0:ℝ) ≤ 2 - u4 := by linear_combination g17 + ex49
  have h6 : (0:ℝ) ≤ 2 + u8 := by linear_combination g24 - ex48
  have h9 : (0:ℝ) ≤ 2 - u12 := by linear_combination g33 + ex49
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex50
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex50
  have h14 : x23 = u0*u16 - u16*u4 := by linear_combination ex23 + (u16)*ex22
  have h15 : x24 = s0 + u0*u16 - u16*u4 := by linear_combination ex24 + h14
  have h16 : x26 = -u12*u17 + u17*u8 := by linear_combination ex26 + (u17)*ex25
  have h17 : x27 = s0 + u0*u16 - u12*u17 - u16*u4 + u17*u8 := by linear_combination ex27 + h15 + h16
  have h18 : y0 = -u0*u16 + u12*u17 + u16*u4 - u17*u8 := by linear_combination ey0 - h17
  have h19 : y3 = 4*u16 + 4*u17 := by linear_combination ey3 + (y2)*ey1 + (u16 + u17)*ey2
  have h20 : (0:ℝ) ≤ u0*u16 - u12*u17 + 4*u16 - u16*u4 + 4*u17 + u17*u8 := by linear_combination (mul_nonneg h10 h2) + (mul_nonneg h10 h5) + (mul_nonneg h12 h6) + (mul_nonneg h12 h9)
  have h21 : y0 ≤ y3 := by linear_combination h20 + h18 - h19
  exact h21

/-- channel 0 decrease -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((s 0) - (n 0)) ≤ (((u 16) + (u 17)) * (4:ℝ))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) _ _ (4:ℝ) _ (Graph.row wf s u 0 22 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 23 (.bin .mul 20 22) rfl rfl) (Graph.row wf s u 2 24 (.bin .add 0 23) rfl rfl) (Graph.row wf s u 3 25 (.bin .sub 12 16) rfl rfl) (Graph.row wf s u 4 26 (.bin .mul 21 25) rfl rfl) (Graph.row wf s u 5 27 (.bin .add 24 26) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 8 ⟨.ge, 4, 48⟩ rfl) (h.get 17 ⟨.le, 8, 49⟩ rfl) (h.get 24 ⟨.ge, 12, 48⟩ rfl) (h.get 33 ⟨.le, 16, 49⟩ rfl) (h.get 40 ⟨.ge, 20, 50⟩ rfl) (h.get 42 ⟨.ge, 21, 50⟩ rfl) rfl rfl (by norm_num) rfl

theorem core3 (s1 u1 u5 u9 u13 u16 u17 x28 x29 x30 x31 x32 x33 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex28 : x28 = (u1 - u5))
    (ex29 : x29 = (u16 * x28))
    (ex30 : x30 = (s1 + x29))
    (ex31 : x31 = (u9 - u13))
    (ex32 : x32 = (u17 * x31))
    (ex33 : x33 = (x30 + x32))
    (ey0 : y0 = (u5 * u16))
    (ey1 : y1 = (x33 + y0))
    (ey2 : y2 = (u13 * u17))
    (ey3 : y3 = (y1 + y2))
    (ey4 : y4 = (u1 * u16))
    (ey5 : y5 = (s1 + y4))
    (ey6 : y6 = (u9 * u17))
    (ey7 : y7 = (y5 + y6))
    : y3 = y7 := by
  have h14 : x29 = u1*u16 - u16*u5 := by linear_combination ex29 + (u16)*ex28
  have h15 : x30 = s1 + u1*u16 - u16*u5 := by linear_combination ex30 + h14
  have h16 : x32 = -u13*u17 + u17*u9 := by linear_combination ex32 + (u17)*ex31
  have h17 : x33 = s1 + u1*u16 - u13*u17 - u16*u5 + u17*u9 := by linear_combination ex33 + h15 + h16
  have h18 : y1 = s1 + u1*u16 - u13*u17 + u17*u9 := by linear_combination ey1 + h17 + ey0
  have h19 : y5 = s1 + u1*u16 := by linear_combination ey5 + ey4
  have h20 : y3 = s1 + u1*u16 + u17*u9 := by linear_combination ey3 + h18 + ey2
  have h21 : y7 = s1 + u1*u16 + u17*u9 := by linear_combination ey7 + h19 + ey6
  have h22 : y3 = y7 := by linear_combination h20 - h21
  exact h22

/-- channel 1 flux balance -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 1) + ((u 5) * (u 16))) + ((u 13) * (u 17))) = (((s 1) + ((u 1) * (u 16))) + ((u 9) * (u 17)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 5 9 rfl rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 13 17 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 9 13 rfl rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) _ _ _ _ _ _ _ _ (Graph.row wf s u 6 28 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 7 29 (.bin .mul 20 28) rfl rfl) (Graph.row wf s u 8 30 (.bin .add 1 29) rfl rfl) (Graph.row wf s u 9 31 (.bin .sub 13 17) rfl rfl) (Graph.row wf s u 10 32 (.bin .mul 21 31) rfl rfl) (Graph.row wf s u 11 33 (.bin .add 30 32) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s1 u1 u5 u9 u13 u16 u17 x28 x29 x30 x31 x32 x33 x48 x49 x50 y0 y1 y2 y3 : ℝ)
    (ex28 : x28 = (u1 - u5))
    (ex29 : x29 = (u16 * x28))
    (ex30 : x30 = (s1 + x29))
    (ex31 : x31 = (u9 - u13))
    (ex32 : x32 = (u17 * x31))
    (ex33 : x33 = (x30 + x32))
    (ex48 : x48 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g11 : u1 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g18 : x48 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g27 : u9 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g34 : x48 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g40 : x50 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g42 : x50 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x33 - s1))
    (ey1 : y1 = (u16 + u17))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 * y2))
    : y0 ≤ y3 := by
  have h3 : (0:ℝ) ≤ 2 - u1 := by linear_combination g11 + ex49
  have h4 : (0:ℝ) ≤ 2 + u5 := by linear_combination g18 - ex48
  have h7 : (0:ℝ) ≤ 2 - u9 := by linear_combination g27 + ex49
  have h8 : (0:ℝ) ≤ 2 + u13 := by linear_combination g34 - ex48
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex50
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex50
  have h14 : x29 = u1*u16 - u16*u5 := by linear_combination ex29 + (u16)*ex28
  have h15 : x30 = s1 + u1*u16 - u16*u5 := by linear_combination ex30 + h14
  have h16 : x32 = -u13*u17 + u17*u9 := by linear_combination ex32 + (u17)*ex31
  have h17 : x33 = s1 + u1*u16 - u13*u17 - u16*u5 + u17*u9 := by linear_combination ex33 + h15 + h16
  have h18 : y0 = u1*u16 - u13*u17 - u16*u5 + u17*u9 := by linear_combination ey0 + h17
  have h19 : y3 = 4*u16 + 4*u17 := by linear_combination ey3 + (y2)*ey1 + (u16 + u17)*ey2
  have h20 : (0:ℝ) ≤ -u1*u16 + u13*u17 + 4*u16 + u16*u5 + 4*u17 - u17*u9 := by linear_combination (mul_nonneg h10 h3) + (mul_nonneg h10 h4) + (mul_nonneg h12 h7) + (mul_nonneg h12 h8)
  have h21 : y0 ≤ y3 := by linear_combination h20 + h18 - h19
  exact h21

/-- channel 1 increase -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 1) - (s 1)) ≤ (((u 16) + (u 17)) * (4:ℝ))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl)]
  exact core4 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) _ _ (4:ℝ) _ (Graph.row wf s u 6 28 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 7 29 (.bin .mul 20 28) rfl rfl) (Graph.row wf s u 8 30 (.bin .add 1 29) rfl rfl) (Graph.row wf s u 9 31 (.bin .sub 13 17) rfl rfl) (Graph.row wf s u 10 32 (.bin .mul 21 31) rfl rfl) (Graph.row wf s u 11 33 (.bin .add 30 32) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 11 ⟨.le, 5, 49⟩ rfl) (h.get 18 ⟨.ge, 9, 48⟩ rfl) (h.get 27 ⟨.le, 13, 49⟩ rfl) (h.get 34 ⟨.ge, 17, 48⟩ rfl) (h.get 40 ⟨.ge, 20, 50⟩ rfl) (h.get 42 ⟨.ge, 21, 50⟩ rfl) rfl rfl (by norm_num) rfl

theorem core5 (s1 u1 u5 u9 u13 u16 u17 x28 x29 x30 x31 x32 x33 x48 x49 x50 y0 y1 y2 y3 : ℝ)
    (ex28 : x28 = (u1 - u5))
    (ex29 : x29 = (u16 * x28))
    (ex30 : x30 = (s1 + x29))
    (ex31 : x31 = (u9 - u13))
    (ex32 : x32 = (u17 * x31))
    (ex33 : x33 = (x30 + x32))
    (ex48 : x48 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g10 : x48 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g19 : u5 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g26 : x48 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g35 : u13 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g40 : x50 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g42 : x50 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s1 - x33))
    (ey1 : y1 = (u16 + u17))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 * y2))
    : y0 ≤ y3 := by
  have h2 : (0:ℝ) ≤ 2 + u1 := by linear_combination g10 - ex48
  have h5 : (0:ℝ) ≤ 2 - u5 := by linear_combination g19 + ex49
  have h6 : (0:ℝ) ≤ 2 + u9 := by linear_combination g26 - ex48
  have h9 : (0:ℝ) ≤ 2 - u13 := by linear_combination g35 + ex49
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex50
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex50
  have h14 : x29 = u1*u16 - u16*u5 := by linear_combination ex29 + (u16)*ex28
  have h15 : x30 = s1 + u1*u16 - u16*u5 := by linear_combination ex30 + h14
  have h16 : x32 = -u13*u17 + u17*u9 := by linear_combination ex32 + (u17)*ex31
  have h17 : x33 = s1 + u1*u16 - u13*u17 - u16*u5 + u17*u9 := by linear_combination ex33 + h15 + h16
  have h18 : y0 = -u1*u16 + u13*u17 + u16*u5 - u17*u9 := by linear_combination ey0 - h17
  have h19 : y3 = 4*u16 + 4*u17 := by linear_combination ey3 + (y2)*ey1 + (u16 + u17)*ey2
  have h20 : (0:ℝ) ≤ u1*u16 - u13*u17 + 4*u16 - u16*u5 + 4*u17 + u17*u9 := by linear_combination (mul_nonneg h10 h2) + (mul_nonneg h10 h5) + (mul_nonneg h12 h6) + (mul_nonneg h12 h9)
  have h21 : y0 ≤ y3 := by linear_combination h20 + h18 - h19
  exact h21

/-- channel 1 decrease -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((s 1) - (n 1)) ≤ (((u 16) + (u 17)) * (4:ℝ))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl)]
  exact core5 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) _ _ (4:ℝ) _ (Graph.row wf s u 6 28 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 7 29 (.bin .mul 20 28) rfl rfl) (Graph.row wf s u 8 30 (.bin .add 1 29) rfl rfl) (Graph.row wf s u 9 31 (.bin .sub 13 17) rfl rfl) (Graph.row wf s u 10 32 (.bin .mul 21 31) rfl rfl) (Graph.row wf s u 11 33 (.bin .add 30 32) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 10 ⟨.ge, 5, 48⟩ rfl) (h.get 19 ⟨.le, 9, 49⟩ rfl) (h.get 26 ⟨.ge, 13, 48⟩ rfl) (h.get 35 ⟨.le, 17, 49⟩ rfl) (h.get 40 ⟨.ge, 20, 50⟩ rfl) (h.get 42 ⟨.ge, 21, 50⟩ rfl) rfl rfl (by norm_num) rfl

theorem core6 (s2 u2 u6 u10 u14 u16 u17 x34 x35 x36 x37 x38 x39 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex34 : x34 = (u2 - u6))
    (ex35 : x35 = (u16 * x34))
    (ex36 : x36 = (s2 + x35))
    (ex37 : x37 = (u10 - u14))
    (ex38 : x38 = (u17 * x37))
    (ex39 : x39 = (x36 + x38))
    (ey0 : y0 = (u6 * u16))
    (ey1 : y1 = (x39 + y0))
    (ey2 : y2 = (u14 * u17))
    (ey3 : y3 = (y1 + y2))
    (ey4 : y4 = (u2 * u16))
    (ey5 : y5 = (s2 + y4))
    (ey6 : y6 = (u10 * u17))
    (ey7 : y7 = (y5 + y6))
    : y3 = y7 := by
  have h14 : x35 = u16*u2 - u16*u6 := by linear_combination ex35 + (u16)*ex34
  have h15 : x36 = s2 + u16*u2 - u16*u6 := by linear_combination ex36 + h14
  have h16 : x38 = u10*u17 - u14*u17 := by linear_combination ex38 + (u17)*ex37
  have h17 : x39 = s2 + u10*u17 - u14*u17 + u16*u2 - u16*u6 := by linear_combination ex39 + h15 + h16
  have h18 : y1 = s2 + u10*u17 - u14*u17 + u16*u2 := by linear_combination ey1 + h17 + ey0
  have h19 : y5 = s2 + u16*u2 := by linear_combination ey5 + ey4
  have h20 : y3 = s2 + u10*u17 + u16*u2 := by linear_combination ey3 + h18 + ey2
  have h21 : y7 = s2 + u10*u17 + u16*u2 := by linear_combination ey7 + h19 + ey6
  have h22 : y3 = y7 := by linear_combination h20 - h21
  exact h22

/-- channel 2 flux balance -/
def Fact6 (s u n : Nat → ℝ) : Prop := (((n 2) + ((u 6) * (u 16))) + ((u 14) * (u 17))) = (((s 2) + ((u 2) * (u 16))) + ((u 10) * (u 17)))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 6 10 rfl rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 14 18 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 10 14 rfl rfl)]
  exact core6 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) _ _ _ _ _ _ _ _ (Graph.row wf s u 12 34 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 13 35 (.bin .mul 20 34) rfl rfl) (Graph.row wf s u 14 36 (.bin .add 2 35) rfl rfl) (Graph.row wf s u 15 37 (.bin .sub 14 18) rfl rfl) (Graph.row wf s u 16 38 (.bin .mul 21 37) rfl rfl) (Graph.row wf s u 17 39 (.bin .add 36 38) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core7 (s2 u2 u6 u10 u14 u16 u17 x34 x35 x36 x37 x38 x39 x48 x49 x50 y0 y1 y2 y3 : ℝ)
    (ex34 : x34 = (u2 - u6))
    (ex35 : x35 = (u16 * x34))
    (ex36 : x36 = (s2 + x35))
    (ex37 : x37 = (u10 - u14))
    (ex38 : x38 = (u17 * x37))
    (ex39 : x39 = (x36 + x38))
    (ex48 : x48 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g13 : u2 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g20 : x48 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g29 : u10 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g36 : x48 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g40 : x50 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g42 : x50 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x39 - s2))
    (ey1 : y1 = (u16 + u17))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 * y2))
    : y0 ≤ y3 := by
  have h3 : (0:ℝ) ≤ 2 - u2 := by linear_combination g13 + ex49
  have h4 : (0:ℝ) ≤ 2 + u6 := by linear_combination g20 - ex48
  have h7 : (0:ℝ) ≤ 2 - u10 := by linear_combination g29 + ex49
  have h8 : (0:ℝ) ≤ 2 + u14 := by linear_combination g36 - ex48
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex50
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex50
  have h14 : x35 = u16*u2 - u16*u6 := by linear_combination ex35 + (u16)*ex34
  have h15 : x36 = s2 + u16*u2 - u16*u6 := by linear_combination ex36 + h14
  have h16 : x38 = u10*u17 - u14*u17 := by linear_combination ex38 + (u17)*ex37
  have h17 : x39 = s2 + u10*u17 - u14*u17 + u16*u2 - u16*u6 := by linear_combination ex39 + h15 + h16
  have h18 : y0 = u10*u17 - u14*u17 + u16*u2 - u16*u6 := by linear_combination ey0 + h17
  have h19 : y3 = 4*u16 + 4*u17 := by linear_combination ey3 + (y2)*ey1 + (u16 + u17)*ey2
  have h20 : (0:ℝ) ≤ -u10*u17 + u14*u17 + 4*u16 - u16*u2 + u16*u6 + 4*u17 := by linear_combination (mul_nonneg h10 h3) + (mul_nonneg h10 h4) + (mul_nonneg h12 h7) + (mul_nonneg h12 h8)
  have h21 : y0 ≤ y3 := by linear_combination h20 + h18 - h19
  exact h21

/-- channel 2 increase -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((n 2) - (s 2)) ≤ (((u 16) + (u 17)) * (4:ℝ))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl)]
  exact core7 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) _ _ (4:ℝ) _ (Graph.row wf s u 12 34 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 13 35 (.bin .mul 20 34) rfl rfl) (Graph.row wf s u 14 36 (.bin .add 2 35) rfl rfl) (Graph.row wf s u 15 37 (.bin .sub 14 18) rfl rfl) (Graph.row wf s u 16 38 (.bin .mul 21 37) rfl rfl) (Graph.row wf s u 17 39 (.bin .add 36 38) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 13 ⟨.le, 6, 49⟩ rfl) (h.get 20 ⟨.ge, 10, 48⟩ rfl) (h.get 29 ⟨.le, 14, 49⟩ rfl) (h.get 36 ⟨.ge, 18, 48⟩ rfl) (h.get 40 ⟨.ge, 20, 50⟩ rfl) (h.get 42 ⟨.ge, 21, 50⟩ rfl) rfl rfl (by norm_num) rfl

theorem core8 (s2 u2 u6 u10 u14 u16 u17 x34 x35 x36 x37 x38 x39 x48 x49 x50 y0 y1 y2 y3 : ℝ)
    (ex34 : x34 = (u2 - u6))
    (ex35 : x35 = (u16 * x34))
    (ex36 : x36 = (s2 + x35))
    (ex37 : x37 = (u10 - u14))
    (ex38 : x38 = (u17 * x37))
    (ex39 : x39 = (x36 + x38))
    (ex48 : x48 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g12 : x48 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g21 : u6 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g28 : x48 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g37 : u14 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g40 : x50 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g42 : x50 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s2 - x39))
    (ey1 : y1 = (u16 + u17))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 * y2))
    : y0 ≤ y3 := by
  have h2 : (0:ℝ) ≤ 2 + u2 := by linear_combination g12 - ex48
  have h5 : (0:ℝ) ≤ 2 - u6 := by linear_combination g21 + ex49
  have h6 : (0:ℝ) ≤ 2 + u10 := by linear_combination g28 - ex48
  have h9 : (0:ℝ) ≤ 2 - u14 := by linear_combination g37 + ex49
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex50
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex50
  have h14 : x35 = u16*u2 - u16*u6 := by linear_combination ex35 + (u16)*ex34
  have h15 : x36 = s2 + u16*u2 - u16*u6 := by linear_combination ex36 + h14
  have h16 : x38 = u10*u17 - u14*u17 := by linear_combination ex38 + (u17)*ex37
  have h17 : x39 = s2 + u10*u17 - u14*u17 + u16*u2 - u16*u6 := by linear_combination ex39 + h15 + h16
  have h18 : y0 = -u10*u17 + u14*u17 - u16*u2 + u16*u6 := by linear_combination ey0 - h17
  have h19 : y3 = 4*u16 + 4*u17 := by linear_combination ey3 + (y2)*ey1 + (u16 + u17)*ey2
  have h20 : (0:ℝ) ≤ u10*u17 - u14*u17 + 4*u16 + u16*u2 - u16*u6 + 4*u17 := by linear_combination (mul_nonneg h10 h2) + (mul_nonneg h10 h5) + (mul_nonneg h12 h6) + (mul_nonneg h12 h9)
  have h21 : y0 ≤ y3 := by linear_combination h20 + h18 - h19
  exact h21

/-- channel 2 decrease -/
def Fact8 (s u n : Nat → ℝ) : Prop := ((s 2) - (n 2)) ≤ (((u 16) + (u 17)) * (4:ℝ))

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl)]
  exact core8 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) _ _ (4:ℝ) _ (Graph.row wf s u 12 34 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 13 35 (.bin .mul 20 34) rfl rfl) (Graph.row wf s u 14 36 (.bin .add 2 35) rfl rfl) (Graph.row wf s u 15 37 (.bin .sub 14 18) rfl rfl) (Graph.row wf s u 16 38 (.bin .mul 21 37) rfl rfl) (Graph.row wf s u 17 39 (.bin .add 36 38) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 12 ⟨.ge, 6, 48⟩ rfl) (h.get 21 ⟨.le, 10, 49⟩ rfl) (h.get 28 ⟨.ge, 14, 48⟩ rfl) (h.get 37 ⟨.le, 18, 49⟩ rfl) (h.get 40 ⟨.ge, 20, 50⟩ rfl) (h.get 42 ⟨.ge, 21, 50⟩ rfl) rfl rfl (by norm_num) rfl

theorem core9 (s3 u3 u7 u11 u15 u16 u17 x40 x41 x42 x43 x44 x45 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex40 : x40 = (u3 - u7))
    (ex41 : x41 = (u16 * x40))
    (ex42 : x42 = (s3 + x41))
    (ex43 : x43 = (u11 - u15))
    (ex44 : x44 = (u17 * x43))
    (ex45 : x45 = (x42 + x44))
    (ey0 : y0 = (u7 * u16))
    (ey1 : y1 = (x45 + y0))
    (ey2 : y2 = (u15 * u17))
    (ey3 : y3 = (y1 + y2))
    (ey4 : y4 = (u3 * u16))
    (ey5 : y5 = (s3 + y4))
    (ey6 : y6 = (u11 * u17))
    (ey7 : y7 = (y5 + y6))
    : y3 = y7 := by
  have h14 : x41 = u16*u3 - u16*u7 := by linear_combination ex41 + (u16)*ex40
  have h15 : x42 = s3 + u16*u3 - u16*u7 := by linear_combination ex42 + h14
  have h16 : x44 = u11*u17 - u15*u17 := by linear_combination ex44 + (u17)*ex43
  have h17 : x45 = s3 + u11*u17 - u15*u17 + u16*u3 - u16*u7 := by linear_combination ex45 + h15 + h16
  have h18 : y1 = s3 + u11*u17 - u15*u17 + u16*u3 := by linear_combination ey1 + h17 + ey0
  have h19 : y5 = s3 + u16*u3 := by linear_combination ey5 + ey4
  have h20 : y3 = s3 + u11*u17 + u16*u3 := by linear_combination ey3 + h18 + ey2
  have h21 : y7 = s3 + u11*u17 + u16*u3 := by linear_combination ey7 + h19 + ey6
  have h22 : y3 = y7 := by linear_combination h20 - h21
  exact h22

/-- channel 3 flux balance -/
def Fact9 (s u n : Nat → ℝ) : Prop := (((n 3) + ((u 7) * (u 16))) + ((u 15) * (u 17))) = (((s 3) + ((u 3) * (u 16))) + ((u 11) * (u 17)))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 7 11 rfl rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 15 19 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 11 15 rfl rfl)]
  exact core9 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) _ _ _ _ _ _ _ _ (Graph.row wf s u 18 40 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 19 41 (.bin .mul 20 40) rfl rfl) (Graph.row wf s u 20 42 (.bin .add 3 41) rfl rfl) (Graph.row wf s u 21 43 (.bin .sub 15 19) rfl rfl) (Graph.row wf s u 22 44 (.bin .mul 21 43) rfl rfl) (Graph.row wf s u 23 45 (.bin .add 42 44) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core10 (s3 u3 u7 u11 u15 u16 u17 x40 x41 x42 x43 x44 x45 x48 x49 x50 y0 y1 y2 y3 : ℝ)
    (ex40 : x40 = (u3 - u7))
    (ex41 : x41 = (u16 * x40))
    (ex42 : x42 = (s3 + x41))
    (ex43 : x43 = (u11 - u15))
    (ex44 : x44 = (u17 * x43))
    (ex45 : x45 = (x42 + x44))
    (ex48 : x48 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g15 : u3 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g22 : x48 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g31 : u11 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g38 : x48 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g40 : x50 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g42 : x50 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x45 - s3))
    (ey1 : y1 = (u16 + u17))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 * y2))
    : y0 ≤ y3 := by
  have h3 : (0:ℝ) ≤ 2 - u3 := by linear_combination g15 + ex49
  have h4 : (0:ℝ) ≤ 2 + u7 := by linear_combination g22 - ex48
  have h7 : (0:ℝ) ≤ 2 - u11 := by linear_combination g31 + ex49
  have h8 : (0:ℝ) ≤ 2 + u15 := by linear_combination g38 - ex48
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex50
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex50
  have h14 : x41 = u16*u3 - u16*u7 := by linear_combination ex41 + (u16)*ex40
  have h15 : x42 = s3 + u16*u3 - u16*u7 := by linear_combination ex42 + h14
  have h16 : x44 = u11*u17 - u15*u17 := by linear_combination ex44 + (u17)*ex43
  have h17 : x45 = s3 + u11*u17 - u15*u17 + u16*u3 - u16*u7 := by linear_combination ex45 + h15 + h16
  have h18 : y0 = u11*u17 - u15*u17 + u16*u3 - u16*u7 := by linear_combination ey0 + h17
  have h19 : y3 = 4*u16 + 4*u17 := by linear_combination ey3 + (y2)*ey1 + (u16 + u17)*ey2
  have h20 : (0:ℝ) ≤ -u11*u17 + u15*u17 + 4*u16 - u16*u3 + u16*u7 + 4*u17 := by linear_combination (mul_nonneg h10 h3) + (mul_nonneg h10 h4) + (mul_nonneg h12 h7) + (mul_nonneg h12 h8)
  have h21 : y0 ≤ y3 := by linear_combination h20 + h18 - h19
  exact h21

/-- channel 3 increase -/
def Fact10 (s u n : Nat → ℝ) : Prop := ((n 3) - (s 3)) ≤ (((u 16) + (u 17)) * (4:ℝ))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl)]
  exact core10 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) _ _ (4:ℝ) _ (Graph.row wf s u 18 40 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 19 41 (.bin .mul 20 40) rfl rfl) (Graph.row wf s u 20 42 (.bin .add 3 41) rfl rfl) (Graph.row wf s u 21 43 (.bin .sub 15 19) rfl rfl) (Graph.row wf s u 22 44 (.bin .mul 21 43) rfl rfl) (Graph.row wf s u 23 45 (.bin .add 42 44) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 15 ⟨.le, 7, 49⟩ rfl) (h.get 22 ⟨.ge, 11, 48⟩ rfl) (h.get 31 ⟨.le, 15, 49⟩ rfl) (h.get 38 ⟨.ge, 19, 48⟩ rfl) (h.get 40 ⟨.ge, 20, 50⟩ rfl) (h.get 42 ⟨.ge, 21, 50⟩ rfl) rfl rfl (by norm_num) rfl

theorem core11 (s3 u3 u7 u11 u15 u16 u17 x40 x41 x42 x43 x44 x45 x48 x49 x50 y0 y1 y2 y3 : ℝ)
    (ex40 : x40 = (u3 - u7))
    (ex41 : x41 = (u16 * x40))
    (ex42 : x42 = (s3 + x41))
    (ex43 : x43 = (u11 - u15))
    (ex44 : x44 = (u17 * x43))
    (ex45 : x45 = (x42 + x44))
    (ex48 : x48 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex50 : x50 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (g14 : x48 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g23 : u7 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g30 : x48 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g39 : u15 ≤ x49 + ((0:ℕ):ℝ)/2^0)
    (g40 : x50 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g42 : x50 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s3 - x45))
    (ey1 : y1 = (u16 + u17))
    (ey2 : y2 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (y1 * y2))
    : y0 ≤ y3 := by
  have h2 : (0:ℝ) ≤ 2 + u3 := by linear_combination g14 - ex48
  have h5 : (0:ℝ) ≤ 2 - u7 := by linear_combination g23 + ex49
  have h6 : (0:ℝ) ≤ 2 + u11 := by linear_combination g30 - ex48
  have h9 : (0:ℝ) ≤ 2 - u15 := by linear_combination g39 + ex49
  have h10 : (0:ℝ) ≤ u16 := by linear_combination g40 - ex50
  have h12 : (0:ℝ) ≤ u17 := by linear_combination g42 - ex50
  have h14 : x41 = u16*u3 - u16*u7 := by linear_combination ex41 + (u16)*ex40
  have h15 : x42 = s3 + u16*u3 - u16*u7 := by linear_combination ex42 + h14
  have h16 : x44 = u11*u17 - u15*u17 := by linear_combination ex44 + (u17)*ex43
  have h17 : x45 = s3 + u11*u17 - u15*u17 + u16*u3 - u16*u7 := by linear_combination ex45 + h15 + h16
  have h18 : y0 = -u11*u17 + u15*u17 - u16*u3 + u16*u7 := by linear_combination ey0 - h17
  have h19 : y3 = 4*u16 + 4*u17 := by linear_combination ey3 + (y2)*ey1 + (u16 + u17)*ey2
  have h20 : (0:ℝ) ≤ u11*u17 - u15*u17 + 4*u16 + u16*u3 - u16*u7 + 4*u17 := by linear_combination (mul_nonneg h10 h2) + (mul_nonneg h10 h5) + (mul_nonneg h12 h6) + (mul_nonneg h12 h9)
  have h21 : y0 ≤ y3 := by linear_combination h20 + h18 - h19
  exact h21

/-- channel 3 decrease -/
def Fact11 (s u n : Nat → ℝ) : Prop := ((s 3) - (n 3)) ≤ (((u 16) + (u 17)) * (4:ℝ))

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 17 21 rfl rfl)]
  exact core11 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) _ _ (4:ℝ) _ (Graph.row wf s u 18 40 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 19 41 (.bin .mul 20 40) rfl rfl) (Graph.row wf s u 20 42 (.bin .add 3 41) rfl rfl) (Graph.row wf s u 21 43 (.bin .sub 15 19) rfl rfl) (Graph.row wf s u 22 44 (.bin .mul 21 43) rfl rfl) (Graph.row wf s u 23 45 (.bin .add 42 44) rfl rfl) (Graph.row wf s u 26 48 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 27 49 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 28 50 (.lit 0x0000000000000000 (0) 1) rfl rfl) (h.get 14 ⟨.ge, 7, 48⟩ rfl) (h.get 23 ⟨.le, 11, 49⟩ rfl) (h.get 30 ⟨.ge, 15, 48⟩ rfl) (h.get 39 ⟨.le, 19, 49⟩ rfl) (h.get 40 ⟨.ge, 20, 50⟩ rfl) (h.get 42 ⟨.ge, 21, 50⟩ rfl) rfl rfl (by norm_num) rfl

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
    Fact11 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 22 30])
def gStep : StepCert := ⟨100, gPlan, [(0, 753665, 68), (1, 753665, 68), (2, 753665, 68), (3, 753665, 68)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(753665, 68), (753665, 68), (753665, 68), (753665, 68)], [], 1, [(753665, 68), (753665, 68), (753665, 68), (753665, 68)], []⟩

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
def stepSource : Source := ⟨4, 18, 0, [
    .inp 16,
    .inp 17,
    .state 0,
    .inp 0,
    .inp 4,
    .bin .sub 3 4,
    .bin .mul 0 5,
    .bin .add 2 6,
    .inp 8,
    .inp 12,
    .bin .sub 8 9,
    .bin .mul 1 10,
    .bin .add 7 11,
    .state 1,
    .inp 1,
    .inp 5,
    .bin .sub 14 15,
    .bin .mul 0 16,
    .bin .add 13 17,
    .inp 9,
    .inp 13,
    .bin .sub 19 20,
    .bin .mul 1 21,
    .bin .add 18 22,
    .state 2,
    .inp 2,
    .inp 6,
    .bin .sub 25 26,
    .bin .mul 0 27,
    .bin .add 24 28,
    .inp 10,
    .inp 14,
    .bin .sub 30 31,
    .bin .mul 1 32,
    .bin .add 29 33,
    .state 3,
    .inp 3,
    .inp 7,
    .bin .sub 36 37,
    .bin .mul 0 38,
    .bin .add 35 39,
    .inp 11,
    .inp 15,
    .bin .sub 41 42,
    .bin .mul 1 43,
    .bin .add 40 44,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fd0000000000000 (1) 4],
  [12, 23, 34, 45], [⟨.ge, 2, 46⟩, ⟨.le, 2, 47⟩, ⟨.ge, 13, 46⟩, ⟨.le, 13, 47⟩, ⟨.ge, 24, 46⟩, ⟨.le, 24, 47⟩, ⟨.ge, 35, 46⟩, ⟨.le, 35, 47⟩, ⟨.ge, 3, 48⟩, ⟨.le, 3, 49⟩, ⟨.ge, 14, 48⟩, ⟨.le, 14, 49⟩, ⟨.ge, 25, 48⟩, ⟨.le, 25, 49⟩, ⟨.ge, 36, 48⟩, ⟨.le, 36, 49⟩, ⟨.ge, 4, 48⟩, ⟨.le, 4, 49⟩, ⟨.ge, 15, 48⟩, ⟨.le, 15, 49⟩, ⟨.ge, 26, 48⟩, ⟨.le, 26, 49⟩, ⟨.ge, 37, 48⟩, ⟨.le, 37, 49⟩, ⟨.ge, 8, 48⟩, ⟨.le, 8, 49⟩, ⟨.ge, 19, 48⟩, ⟨.le, 19, 49⟩, ⟨.ge, 30, 48⟩, ⟨.le, 30, 49⟩, ⟨.ge, 41, 48⟩, ⟨.le, 41, 49⟩, ⟨.ge, 9, 48⟩, ⟨.le, 9, 49⟩, ⟨.ge, 20, 48⟩, ⟨.le, 20, 49⟩, ⟨.ge, 31, 48⟩, ⟨.le, 31, 49⟩, ⟨.ge, 42, 48⟩, ⟨.le, 42, 49⟩, ⟨.ge, 0, 50⟩, ⟨.le, 0, 51⟩, ⟨.ge, 1, 50⟩, ⟨.le, 1, 51⟩]⟩
def stepIds : List Nat := [20, 21, 0, 4, 8, 22, 23, 24, 12, 16, 25, 26, 27, 1, 5, 9, 28, 29, 30, 13, 17, 31, 32, 33, 2, 6, 10, 34, 35, 36, 14, 18, 37, 38, 39, 3, 7, 11, 40, 41, 42, 15, 19, 43, 44, 45, 46, 47, 48, 49, 50, 51]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
