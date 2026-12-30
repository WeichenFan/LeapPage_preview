import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨6, 14, [
    .bin .sub 6 0,
    .bin .mul 11 20,
    .bin .mul 3 12,
    .bin .sub 21 22,
    .una .rcp 8,
    .bin .mul 7 24,
    .bin .mul 23 25,
    .bin .add 3 26,
    .lit 0x40239eb851eb851f (981) 100,
    .bin .mul 18 19,
    .bin .add 17 29,
    .bin .sub 30 1,
    .bin .mul 13 31,
    .bin .sub 4 18,
    .bin .mul 14 33,
    .bin .sub 32 34,
    .bin .mul 8 28,
    .bin .sub 35 36,
    .bin .mul 25 37,
    .bin .add 4 38,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 9 40,
    .bin .mul 41 41,
    .bin .mul 10 40,
    .bin .mul 43 43,
    .bin .add 42 44,
    .bin .mul 8 45,
    .lit 0x3fb5555555555555 (1) 12,
    .bin .mul 46 47,
    .una .neg 15,
    .bin .mul 2 49,
    .bin .mul 5 16,
    .bin .sub 50 51,
    .una .rcp 48,
    .bin .mul 7 53,
    .bin .mul 52 54,
    .bin .add 5 55,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3f40000000000000 (1) 2048,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4070000000000000 (256) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x4050000000000000 (64) 1],
  [0, 1, 2, 27, 39, 56], [⟨.ge, 0, 57⟩, ⟨.le, 0, 40⟩, ⟨.ge, 1, 57⟩, ⟨.le, 1, 40⟩, ⟨.ge, 2, 58⟩, ⟨.le, 2, 59⟩, ⟨.ge, 3, 60⟩, ⟨.le, 3, 61⟩, ⟨.ge, 4, 60⟩, ⟨.le, 4, 61⟩, ⟨.ge, 5, 62⟩, ⟨.le, 5, 63⟩, ⟨.ge, 6, 57⟩, ⟨.le, 6, 40⟩, ⟨.ge, 7, 64⟩, ⟨.le, 7, 65⟩, ⟨.ge, 8, 66⟩, ⟨.le, 8, 63⟩, ⟨.ge, 9, 67⟩, ⟨.le, 9, 59⟩, ⟨.ge, 10, 67⟩, ⟨.le, 10, 59⟩, ⟨.ge, 11, 68⟩, ⟨.le, 11, 69⟩, ⟨.ge, 12, 68⟩, ⟨.le, 12, 70⟩, ⟨.ge, 13, 68⟩, ⟨.le, 13, 71⟩, ⟨.ge, 14, 68⟩, ⟨.le, 14, 70⟩, ⟨.ge, 15, 68⟩, ⟨.le, 15, 72⟩, ⟨.ge, 16, 68⟩, ⟨.le, 16, 70⟩, ⟨.ge, 17, 57⟩, ⟨.le, 17, 40⟩, ⟨.ge, 18, 57⟩, ⟨.le, 18, 40⟩, ⟨.ge, 19, 68⟩, ⟨.le, 19, 61⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 187, 237, 48, [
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
    .ldF 26 7 0,
    .ldF 27 7 8,
    .ldF 28 7 16,
    .ldF 234 7 24,
    .ldF 235 7 32,
    .ldF 236 7 40,
    .cvta 15 2,
    .madw 17 1 112 15,
    .ldF 32 17 0,
    .ldF 33 17 8,
    .ldF 34 17 16,
    .ldF 35 17 24,
    .ldF 36 17 32,
    .ldF 37 17 40,
    .ldF 38 17 48,
    .ldF 39 17 56,
    .ldF 40 17 64,
    .ldF 41 17 72,
    .ldF 42 17 80,
    .ldF 43 17 88,
    .ldF 44 17 96,
    .ldF 45 17 104,
    .bin .sub 46 32 26,
    .bin .mul 49 37 46,
    .una .rcp 52 34,
    .bin .mul 54 33 52,
    .bin .mul 57 44 45,
    .bin .add 60 43 57,
    .bin .sub 63 60 27,
    .bin .mul 66 39 63,
    .immF 71 4621712157097821471,
    .bin .mul 69 34 71,
    .immF 166 4611686018427387904,
    .bin .mul 72 35 166,
    .bin .mul 75 72 72,
    .bin .mul 78 36 166,
    .bin .mul 81 78 78,
    .bin .add 84 75 81,
    .bin .mul 87 34 84,
    .immF 92 4590669220166325589,
    .bin .mul 90 87 92,
    .una .neg 93 41,
    .bin .mul 95 28 93,
    .una .rcp 98 90,
    .bin .mul 100 33 98,
    .immF 164 13835058055282163712,
    .bit .ge 15 26 164,
    .imm32 186 1,
    .and32 16 186 15,
    .bit .le 19 26 166,
    .and32 20 16 19,
    .bit .ge 23 27 164,
    .and32 24 20 23,
    .bit .le 27 27 166,
    .and32 28 24 27,
    .immF 112 13830554455654793216,
    .bit .ge 31 28 112,
    .and32 32 28 31,
    .immF 134 4607182418800017408,
    .bit .le 35 28 134,
    .and32 36 32 35,
    .bit .ge 39 32 164,
    .and32 40 36 39,
    .bit .le 43 32 166,
    .and32 44 40 43,
    .immF 120 4557642822898941952,
    .bit .ge 47 33 120,
    .and32 48 44 47,
    .immF 122 4598175219545276416,
    .bit .le 51 33 122,
    .and32 52 48 51,
    .immF 124 4589168020290535424,
    .bit .ge 55 34 124,
    .and32 56 52 55,
    .immF 126 4620693217682128896,
    .bit .le 59 34 126,
    .and32 60 56 59,
    .immF 132 4575657221408423936,
    .bit .ge 63 35 132,
    .and32 64 60 63,
    .bit .le 67 35 134,
    .and32 68 64 67,
    .bit .ge 71 36 132,
    .and32 72 68 71,
    .bit .le 75 36 134,
    .and32 76 72 75,
    .immF 168 0,
    .bit .ge 79 37 168,
    .and32 80 76 79,
    .immF 138 4643211215818981376,
    .bit .le 83 37 138,
    .and32 84 80 83,
    .bit .ge 87 38 168,
    .and32 88 84 87,
    .immF 158 4625196817309499392,
    .bit .le 91 38 158,
    .and32 92 88 91,
    .bit .ge 95 39 168,
    .and32 96 92 95,
    .immF 146 4652218415073722368,
    .bit .le 99 39 146,
    .and32 100 96 99,
    .bit .ge 103 40 168,
    .and32 104 100 103,
    .bit .le 107 40 158,
    .and32 108 104 107,
    .bit .ge 111 41 168,
    .and32 112 108 111,
    .immF 154 4634204016564240384,
    .bit .le 115 41 154,
    .and32 116 112 115,
    .bit .ge 119 42 168,
    .and32 120 116 119,
    .bit .le 123 42 158,
    .and32 124 120 123,
    .bit .ge 127 43 164,
    .and32 128 124 127,
    .bit .le 131 43 166,
    .and32 132 128 131,
    .bit .ge 135 44 164,
    .and32 136 132 135,
    .bit .le 139 44 166,
    .and32 140 136 139,
    .bit .ge 143 45 168,
    .and32 144 140 143,
    .immF 170 4616189618054758400,
    .bit .le 147 45 170,
    .and32 148 144 147,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 186 1,
    .imm32 184 0,
    .movF 231 236,
    .movF 232 235,
    .movF 233 234], .next⟩,
  ⟨some 3, true, [
    .and32 154 186 148,
    .bin .mul 171 233 38,
    .bin .sub 174 49 171,
    .bin .mul 177 174 54,
    .bin .add 234 233 177,
    .bin .sub 183 232 44,
    .bin .mul 186 40 183,
    .bin .sub 189 66 186,
    .bin .sub 192 189 69,
    .bin .mul 195 54 192,
    .bin .add 235 232 195,
    .bin .mul 201 231 42,
    .bin .sub 204 95 201,
    .bin .mul 207 204 100,
    .bin .add 236 231 207,
    .immF 218 13839561654909534208,
    .bit .ge 157 233 218,
    .and32 158 154 157,
    .immF 220 4616189618054758400,
    .bit .le 161 233 220,
    .and32 162 158 161,
    .bit .ge 165 232 218,
    .and32 166 162 165,
    .bit .le 169 232 220,
    .and32 170 166 169,
    .immF 222 13844065254536904704,
    .bit .ge 173 231 222,
    .and32 174 170 173,
    .immF 224 4620693217682128896,
    .bit .le 177 231 224,
    .and32 186 174 177,
    .add32 184 184 1,
    .setpR .lt 3 184 8,
    .movF 231 236,
    .movF 232 235,
    .movF 233 234], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 33 3,
    .madw 35 1 48 33,
    .cvta 37 4,
    .madw 39 1 4 37,
    .stF 35 0 26,
    .stF 35 8 27,
    .stF 35 16 28,
    .stF 35 24 234,
    .stF 35 32 235,
    .stF 35 40 236,
    .st32 39 0 186], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 28, 29, 30, 31, 32, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 0, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 29, 30, 31, 32, 0, 36, 0, 41, 42, 43, 44, 45, 46, 0, 48, 49, 50, 53, 54, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 4, 0, 0, 5, 0, 12, 0, 13, 0, 0, 14, 0, 0, 15, 0, 0, 16, 0, 0, 17, 0, 0, 18, 0, 19, 0, 20, 0, 21, 0, 0, 22, 0, 0, 23, 0, 24, 0, 0, 25, 0, 26, 0, 0, 27, 0, 28, 0, 29, 0, 30, 0, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 0, 39, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 22, 23, 26, 27, 33, 34, 35, 37, 38, 39, 51, 52, 55, 56, 0, 6, 0, 0, 7, 0, 8, 0, 9, 0, 0, 10, 0, 0, 11, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(233, (.val 3)), (38, (.val 12)), (49, (.val 21)), (54, (.val 25)), (232, (.val 4)), (44, (.val 18)), (40, (.val 14)), (66, (.val 32)), (69, (.val 36)), (231, (.val 5)), (42, (.val 16)), (95, (.val 50)), (100, (.val 54)), (26, (.val 0)), (27, (.val 1)), (28, (.val 2))], [(186, (.flg true 0)), (148, (.flg false 1099511623743)), (184, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(26, (.val 0)), (27, (.val 1)), (28, (.val 2)), (234, (.val 3)), (235, (.val 4)), (236, (.val 5))], [(1, .env), (186, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 n0 : ℝ)
    (en0 : n0 = s0)
    : n0 = s0 := by
  have h2 : n0 = s0 := by linear_combination en0
  exact h2

/-- horizontal position retained -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = (s 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) _ rfl

theorem core1 (s1 n1 : ℝ)
    (en1 : n1 = s1)
    : n1 = s1 := by
  have h2 : n1 = s1 := by linear_combination en1
  exact h2

/-- vertical position retained -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 1) = (s 1)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 1) _ rfl

theorem core2 (s2 n2 : ℝ)
    (en2 : n2 = s2)
    : n2 = s2 := by
  have h2 : n2 = s2 := by linear_combination en2
  exact h2

/-- angle retained -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 2) = (s 2)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 2 rfl)]
  exact core2 (g.valR s u 2) _ rfl

theorem core3 (u2 u3 u4 x66 x67 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex66 : x66 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex67 : x67 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (g16 : x66 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g18 : x67 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g20 : x67 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((393216:ℕ):ℝ))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (u3 * y1))
    (ey3 : y3 = (y2 * y2))
    (ey4 : y4 = (u4 * y1))
    (ey5 : y5 = (y4 * y4))
    (ey6 : y6 = (y3 + y5))
    (ey7 : y7 = (u2 * y6))
    (ey8 : y8 = ((1:ℤ):ℝ)/((12:ℕ):ℝ))
    (ey9 : y9 = (y7 * y8))
    : y0 ≤ y9 := by
  have h0 : (0:ℝ) ≤ -1/16 + u2 := by linear_combination g16 - ex66
  have h2 : (0:ℝ) ≤ -1/128 + u3 := by linear_combination g18 - ex67
  have h4 : (0:ℝ) ≤ -1/128 + u4 := by linear_combination g20 - ex67
  have h6 : y2 = 2*u3 := by linear_combination ey2 + (u3)*ey1
  have h7 : y3 = 4*u3^(2:ℕ) := by linear_combination ey3 + (y2)*h6 + (2*u3)*h6
  have h8 : y4 = 2*u4 := by linear_combination ey4 + (u4)*ey1
  have h9 : y5 = 4*u4^(2:ℕ) := by linear_combination ey5 + (y4)*h8 + (2*u4)*h8
  have h10 : y6 = 4*u3^(2:ℕ) + 4*u4^(2:ℕ) := by linear_combination ey6 + h7 + h9
  have h11 : y7 = 4*u2*u3^(2:ℕ) + 4*u2*u4^(2:ℕ) := by linear_combination ey7 + (u2)*h10
  have h12 : y9 = 1/3*u2*u3^(2:ℕ) + 1/3*u2*u4^(2:ℕ) := by linear_combination ey9 + (y8)*h11 + (4*u2*u3^(2:ℕ) + 4*u2*u4^(2:ℕ))*ey8
  have h14 : (0:ℝ) < u3 := by linear_combination h2
  have h15 : (0:ℝ) < u4 := by linear_combination h4
  have h16 : (0:ℝ) ≤ -1/393216 + 1/3*u2*u3^(2:ℕ) + 1/3*u2*u4^(2:ℕ) := by linear_combination 1/6144*h2 + 1/6144*h4 + 1/3*(mul_nonneg (pow_pos h14 2).le h0) + 1/3*(mul_nonneg (pow_pos h15 2).le h0) + 1/48*(mul_nonneg h14.le h2) + 1/48*(mul_nonneg h15.le h4)
  have h17 : y0 ≤ y9 := by linear_combination h16 + ey0 - h12
  exact h17

/-- inertia lower bound -/
def Fact3 (s u n : Nat → ℝ) : Prop := (1/393216:ℝ) ≤ (((u 2) * ((((u 3) * (2:ℝ)) * ((u 3) * (2:ℝ))) + (((u 4) * (2:ℝ)) * ((u 4) * (2:ℝ))))) * (1/12:ℝ))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 2 8 rfl rfl), ← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.input wf s u 4 10 rfl rfl)]
  exact core3 (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 66) (g.valR s u 67) (1/393216:ℝ) (2:ℝ) _ _ _ _ _ _ (1/12:ℝ) _ (Graph.row wf s u 46 66 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 47 67 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (h.get 16 ⟨.ge, 8, 66⟩ rfl) (h.get 18 ⟨.ge, 9, 67⟩ rfl) (h.get 20 ⟨.ge, 10, 67⟩ rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl (by norm_num) rfl

theorem core4 (s0 s3 u0 u1 u2 u5 u6 x20 x21 x22 x23 x24 x25 x26 x27 x66 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex20 : x20 = (u0 - s0))
    (ex21 : x21 = (u5 * x20))
    (ex22 : x22 = (s3 * u6))
    (ex23 : x23 = (x21 - x22))
    (ex24 : x24 = u2⁻¹)
    (ex25 : x25 = (u1 * x24))
    (ex26 : x26 = (x23 * x25))
    (ex27 : x27 = (s3 + x26))
    (ex66 : x66 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g16 : x66 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x27 - s3))
    (ey1 : y1 = (u2 * y0))
    (ey2 : y2 = (u1 * u6))
    (ey3 : y3 = (s3 * y2))
    (ey4 : y4 = (y1 + y3))
    (ey5 : y5 = (u0 - s0))
    (ey6 : y6 = (u1 * u5))
    (ey7 : y7 = (y5 * y6))
    : y4 = y7 := by
  have bd0 : (1/16:ℝ) ≤ u2 := by linear_combination g16 - ex66
  have bd1 : 0 < (1/16:ℝ) := by norm_num
  have bd2 : 0 < u2 := lt_of_lt_of_le bd1 bd0
  have bd3 : u2 * x24 = 1 := by rw [ex24]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination (-1) * ey7 + (-y5) * ey6 + (-u1*u5) * ey5 + ey4 + ey3 + (s3) * ey2 + ey1 + (u2) * ey0 + (u2) * ex27 + (u2) * ex26 + (u2*x23) * ex25 + (u1*x23) * bd3 + (u1) * ex23 + (-u1) * ex22 + (u1) * ex21 + (u1*u5) * ex20

/-- horizontal impulse balance -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((u 2) * ((n 3) - (s 3))) + ((s 3) * ((u 1) * (u 6)))) = (((u 0) - (s 0)) * ((u 1) * (u 5)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 2 8 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.input wf s u 6 12 rfl rfl), ← (Graph.input wf s u 0 6 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 5 11 rfl rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 3) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 11) (g.valR s u 12) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 66) _ _ _ _ _ _ _ _ (Graph.row wf s u 0 20 (.bin .sub 6 0) rfl rfl) (Graph.row wf s u 1 21 (.bin .mul 11 20) rfl rfl) (Graph.row wf s u 2 22 (.bin .mul 3 12) rfl rfl) (Graph.row wf s u 3 23 (.bin .sub 21 22) rfl rfl) (Graph.row wf s u 4 24 (.una .rcp 8) rfl rfl) (Graph.row wf s u 5 25 (.bin .mul 7 24) rfl rfl) (Graph.row wf s u 6 26 (.bin .mul 23 25) rfl rfl) (Graph.row wf s u 7 27 (.bin .add 3 26) rfl rfl) (Graph.row wf s u 46 66 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 16 ⟨.ge, 8, 66⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (s1 s4 u1 u2 u7 u8 u11 u12 u13 x24 x25 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x66 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex24 : x24 = u2⁻¹)
    (ex25 : x25 = (u1 * x24))
    (ex28 : x28 = ((981:ℤ):ℝ)/((100:ℕ):ℝ))
    (ex29 : x29 = (u12 * u13))
    (ex30 : x30 = (u11 + x29))
    (ex31 : x31 = (x30 - s1))
    (ex32 : x32 = (u7 * x31))
    (ex33 : x33 = (s4 - u12))
    (ex34 : x34 = (u8 * x33))
    (ex35 : x35 = (x32 - x34))
    (ex36 : x36 = (u2 * x28))
    (ex37 : x37 = (x35 - x36))
    (ex38 : x38 = (x25 * x37))
    (ex39 : x39 = (s4 + x38))
    (ex66 : x66 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (g16 : x66 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((981:ℤ):ℝ)/((100:ℕ):ℝ))
    (ey1 : y1 = (s4 - u12))
    (ey2 : y2 = (x39 - s4))
    (ey3 : y3 = (u1 * y0))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u2 * y4))
    (ey6 : y6 = (u1 * u8))
    (ey7 : y7 = (y1 * y6))
    (ey8 : y8 = (y5 + y7))
    (ey9 : y9 = (u12 * u13))
    (ey10 : y10 = (u1 * u7))
    (ey11 : y11 = (u11 - s1))
    (ey12 : y12 = (y9 + y11))
    (ey13 : y13 = (y10 * y12))
    : y8 = y13 := by
  have bd0 : (1/16:ℝ) ≤ u2 := by linear_combination g16 - ex66
  have bd1 : 0 < (1/16:ℝ) := by norm_num
  have bd2 : 0 < u2 := lt_of_lt_of_le bd1 bd0
  have bd3 : u2 * x24 = 1 := by rw [ex24]; exact mul_inv_cancel₀ bd2.ne'
  norm_num at ex28 ey0
  linear_combination (-1) * ey13 + (-y10) * ey12 + (-y10) * ey11 + (s1 - u11 - y9) * ey10 + (-u1*u7) * ey9 + ey8 + ey7 + (y1) * ey6 + ey5 + (u2) * ey4 + (u2) * ey3 + (u1*u2) * ey0 + (u2) * ey2 + (u1*u8) * ey1 + (u2) * ex39 + (u2) * ex38 + (u2*x25) * ex37 + (-u2*x25) * ex36 + (-u2^(2:ℕ)*x25) * ex28 + (u2*x25) * ex35 + (-u2*x25) * ex34 + (-u2*u8*x25) * ex33 + (u2*x25) * ex32 + (u2*u7*x25) * ex31 + (u2*u7*x25) * ex30 + (u2*u7*x25) * ex29 + (-s1*u2*u7 - s4*u2*u8 + u11*u2*u7 + u12*u13*u2*u7 + u12*u2*u8 - 981/100*u2^(2:ℕ)) * ex25 + (-s1*u1*u7 - s4*u1*u8 + u1*u11*u7 + u1*u12*u13*u7 + u1*u12*u8 - 981/100*u1*u2) * bd3

/-- vertical impulse balance -/
def Fact5 (s u n : Nat → ℝ) : Prop := (((u 2) * (((n 4) - (s 4)) + ((u 1) * (981/100:ℝ)))) + (((s 4) - (u 12)) * ((u 1) * (u 8)))) = (((u 1) * (u 7)) * (((u 12) * (u 13)) + ((u 11) - (s 1))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 2 8 rfl rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.input wf s u 12 18 rfl rfl), ← (Graph.input wf s u 8 14 rfl rfl), ← (Graph.input wf s u 7 13 rfl rfl), ← (Graph.input wf s u 13 19 rfl rfl), ← (Graph.input wf s u 11 17 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core5 (g.valR s u 1) (g.valR s u 4) (g.valR s u 7) (g.valR s u 8) (g.valR s u 13) (g.valR s u 14) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 24) (g.valR s u 25) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 66) (981/100:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 4 24 (.una .rcp 8) rfl rfl) (Graph.row wf s u 5 25 (.bin .mul 7 24) rfl rfl) (Graph.row wf s u 8 28 (.lit 0x40239eb851eb851f (981) 100) rfl rfl) (Graph.row wf s u 9 29 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 10 30 (.bin .add 17 29) rfl rfl) (Graph.row wf s u 11 31 (.bin .sub 30 1) rfl rfl) (Graph.row wf s u 12 32 (.bin .mul 13 31) rfl rfl) (Graph.row wf s u 13 33 (.bin .sub 4 18) rfl rfl) (Graph.row wf s u 14 34 (.bin .mul 14 33) rfl rfl) (Graph.row wf s u 15 35 (.bin .sub 32 34) rfl rfl) (Graph.row wf s u 16 36 (.bin .mul 8 28) rfl rfl) (Graph.row wf s u 17 37 (.bin .sub 35 36) rfl rfl) (Graph.row wf s u 18 38 (.bin .mul 25 37) rfl rfl) (Graph.row wf s u 19 39 (.bin .add 4 38) rfl rfl) (Graph.row wf s u 46 66 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (h.get 16 ⟨.ge, 8, 66⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core6 (s2 s5 u1 u2 u3 u4 u9 u10 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x66 x67 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex40 : x40 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex41 : x41 = (u3 * x40))
    (ex42 : x42 = (x41 * x41))
    (ex43 : x43 = (u4 * x40))
    (ex44 : x44 = (x43 * x43))
    (ex45 : x45 = (x42 + x44))
    (ex46 : x46 = (u2 * x45))
    (ex47 : x47 = ((1:ℤ):ℝ)/((12:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (-u9))
    (ex50 : x50 = (s2 * x49))
    (ex51 : x51 = (s5 * u10))
    (ex52 : x52 = (x50 - x51))
    (ex53 : x53 = x48⁻¹)
    (ex54 : x54 = (u1 * x53))
    (ex55 : x55 = (x52 * x54))
    (ex56 : x56 = (s5 + x55))
    (ex66 : x66 = ((1:ℤ):ℝ)/((16:ℕ):ℝ))
    (ex67 : x67 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (g16 : x66 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g18 : x67 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g20 : x67 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u3 * u3))
    (ey1 : y1 = (u4 * u4))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (u2 * y2))
    (ey4 : y4 = (x56 - s5))
    (ey5 : y5 = (y3 * y4))
    (ey6 : y6 = (s5 * u10))
    (ey7 : y7 = ((-3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey8 : y8 = (u1 * y7))
    (ey9 : y9 = (s2 * u9))
    (ey10 : y10 = (y6 + y9))
    (ey11 : y11 = (y8 * y10))
    : y5 = y11 := by
  have bd0 : (1/16:ℝ) ≤ u2 := by linear_combination g16 - ex66
  have bd1 : (1/128:ℝ) ≤ u3 := by linear_combination g18 - ex67
  have bd2 : (2:ℝ) ≤ x40 := by rw [ex40]; norm_num
  have bd3 : 0 ≤ (2:ℝ) := by norm_num
  have bd4 : 0 ≤ (1/128:ℝ) := by norm_num
  have bd5 : 0 ≤ u3 := bd4.trans bd1
  have bd6 : (1/64:ℝ) = (1/128:ℝ) * (2:ℝ) := by norm_num
  have bd7 : (1/64:ℝ) ≤ x41 := bd6.trans_le ((mul_le_mul bd1 bd2 bd3 bd5).trans_eq ex41.symm)
  have bd8 : 0 ≤ (1/64:ℝ) := by norm_num
  have bd9 : 0 ≤ x41 := bd8.trans bd7
  have bd10 : (1/4096:ℝ) = (1/64:ℝ) * (1/64:ℝ) := by norm_num
  have bd11 : (1/4096:ℝ) ≤ x42 := bd10.trans_le ((mul_le_mul bd7 bd7 bd8 bd9).trans_eq ex42.symm)
  have bd12 : (1/128:ℝ) ≤ u4 := by linear_combination g20 - ex67
  have bd13 : 0 ≤ u4 := bd4.trans bd12
  have bd14 : (1/64:ℝ) ≤ x43 := bd6.trans_le ((mul_le_mul bd12 bd2 bd3 bd13).trans_eq ex43.symm)
  have bd15 : 0 ≤ x43 := bd8.trans bd14
  have bd16 : (1/4096:ℝ) ≤ x44 := bd10.trans_le ((mul_le_mul bd14 bd14 bd8 bd15).trans_eq ex44.symm)
  have bd17 : (1/2048:ℝ) = (1/4096:ℝ) + (1/4096:ℝ) := by norm_num
  have bd18 : (1/2048:ℝ) ≤ x45 := bd17.trans_le ((add_le_add bd11 bd16).trans_eq ex45.symm)
  have bd19 : 0 ≤ (1/2048:ℝ) := by norm_num
  have bd20 : 0 ≤ (1/16:ℝ) := by norm_num
  have bd21 : 0 ≤ u2 := bd20.trans bd0
  have bd22 : (1/32768:ℝ) = (1/16:ℝ) * (1/2048:ℝ) := by norm_num
  have bd23 : (1/32768:ℝ) ≤ x46 := bd22.trans_le ((mul_le_mul bd0 bd18 bd19 bd21).trans_eq ex46.symm)
  have bd24 : (1/12:ℝ) ≤ x47 := by rw [ex47]; norm_num
  have bd25 : 0 ≤ (1/12:ℝ) := by norm_num
  have bd26 : 0 ≤ (1/32768:ℝ) := by norm_num
  have bd27 : 0 ≤ x46 := bd26.trans bd23
  have bd28 : (1/393216:ℝ) = (1/32768:ℝ) * (1/12:ℝ) := by norm_num
  have bd29 : (1/393216:ℝ) ≤ x48 := bd28.trans_le ((mul_le_mul bd23 bd24 bd25 bd27).trans_eq ex48.symm)
  have bd30 : 0 < (1/393216:ℝ) := by norm_num
  have bd31 : 0 < x48 := lt_of_lt_of_le bd30 bd29
  have bd32 : x48 = 1/3*u2*u3^(2:ℕ) + 1/3*u2*u4^(2:ℕ) := by norm_num [ex48, ex47, ex46, ex45, ex44, ex43, ex42, ex41, ex40] <;> ring
  have bd33 : (1/3*u2*u3^(2:ℕ) + 1/3*u2*u4^(2:ℕ)) * x53 = 1 := by rw [← bd32, ex53]; exact mul_inv_cancel₀ bd31.ne'
  norm_num at ey7
  linear_combination (-1) * ey11 + (-y8) * ey10 + (-y8) * ey9 + (-s2*u9 - y6) * ey8 + (-s2*u1*u9 - u1*y6) * ey7 + (3*u1) * ey6 + ey5 + (y3) * ey4 + (-s5 + x56) * ey3 + (-s5*u2 + u2*x56) * ey2 + (-s5*u2 + u2*x56) * ey1 + (-s5*u2 + u2*x56) * ey0 + (u2*u3^(2:ℕ) + u2*u4^(2:ℕ)) * ex56 + (u2*u3^(2:ℕ) + u2*u4^(2:ℕ)) * ex55 + (u2*u3^(2:ℕ)*x52 + u2*u4^(2:ℕ)*x52) * ex54 + (u1*u2*u3^(2:ℕ)*x53 + u1*u2*u4^(2:ℕ)*x53) * ex52 + (-u1*u2*u3^(2:ℕ)*x53 - u1*u2*u4^(2:ℕ)*x53) * ex51 + (u1*u2*u3^(2:ℕ)*x53 + u1*u2*u4^(2:ℕ)*x53) * ex50 + (s2*u1*u2*u3^(2:ℕ)*x53 + s2*u1*u2*u4^(2:ℕ)*x53) * ex49 + (-3*s2*u1*u9 - 3*s5*u1*u10) * bd33

/-- angular impulse balance -/
def Fact6 (s u n : Nat → ℝ) : Prop := (((u 2) * (((u 3) * (u 3)) + ((u 4) * (u 4)))) * ((n 5) - (s 5))) = (((u 1) * (-3:ℝ)) * (((s 5) * (u 10)) + ((s 2) * (u 9))))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 2 8 rfl rfl), ← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.input wf s u 10 16 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 9 15 rfl rfl)]
  exact core6 (g.valR s u 2) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 15) (g.valR s u 16) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 66) (g.valR s u 67) _ _ _ _ _ _ _ (-3:ℝ) _ _ _ _ (Graph.row wf s u 20 40 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 21 41 (.bin .mul 9 40) rfl rfl) (Graph.row wf s u 22 42 (.bin .mul 41 41) rfl rfl) (Graph.row wf s u 23 43 (.bin .mul 10 40) rfl rfl) (Graph.row wf s u 24 44 (.bin .mul 43 43) rfl rfl) (Graph.row wf s u 25 45 (.bin .add 42 44) rfl rfl) (Graph.row wf s u 26 46 (.bin .mul 8 45) rfl rfl) (Graph.row wf s u 27 47 (.lit 0x3fb5555555555555 (1) 12) rfl rfl) (Graph.row wf s u 28 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 29 49 (.una .neg 15) rfl rfl) (Graph.row wf s u 30 50 (.bin .mul 2 49) rfl rfl) (Graph.row wf s u 31 51 (.bin .mul 5 16) rfl rfl) (Graph.row wf s u 32 52 (.bin .sub 50 51) rfl rfl) (Graph.row wf s u 33 53 (.una .rcp 48) rfl rfl) (Graph.row wf s u 34 54 (.bin .mul 7 53) rfl rfl) (Graph.row wf s u 35 55 (.bin .mul 52 54) rfl rfl) (Graph.row wf s u 36 56 (.bin .add 5 55) rfl rfl) (Graph.row wf s u 46 66 (.lit 0x3fb0000000000000 (1) 16) rfl rfl) (Graph.row wf s u 47 67 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (h.get 16 ⟨.ge, 8, 66⟩ rfl) (h.get 18 ⟨.ge, 9, 67⟩ rfl) (h.get 20 ⟨.ge, 10, 67⟩ rfl) rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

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

def gPlan : Near.Plan := (.cut [.fwd 20 53] (8) (316912650057057350374175801344) (.leaf [.fwd 24 2, .fwd 36 4, .fwd 46 1, .fwd 48 1, .fwd 53 4]) (.cut [.fwd 24 4, .fwd 36 1, .fwd 38 2, .fwd 46 1, .fwd 48 1, .fwd 53 4] (8) (1267650600228229401496703205376) (.leaf [.fwd 24 2, .fwd 36 4, .fwd 46 1, .fwd 48 1, .fwd 53 4]) (.leaf [.fwd 24 4, .fwd 36 1, .fwd 38 2, .fwd 46 1, .fwd 48 1, .fwd 53 4])))
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 966785, 58), (4, 940167, 54), (5, 591193, 33)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (966785, 58), (940167, 54), (591193, 33)], [], 1, [(0, 0), (0, 0), (0, 0), (966785, 58), (940167, 54), (591193, 33)], []⟩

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
def stepSource : Source := ⟨6, 14, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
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
    .inp 10,
    .inp 11,
    .inp 12,
    .inp 13,
    .lit 0x40239eb851eb851f (981) 100,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 9 21,
    .bin .mul 22 22,
    .bin .mul 10 21,
    .bin .mul 24 24,
    .bin .add 23 25,
    .bin .mul 8 26,
    .lit 0x3fb5555555555555 (1) 12,
    .bin .mul 27 28,
    .bin .mul 18 19,
    .bin .add 17 30,
    .bin .sub 6 0,
    .bin .mul 11 32,
    .bin .mul 3 12,
    .bin .sub 33 34,
    .bin .sub 31 1,
    .bin .mul 13 36,
    .bin .sub 4 18,
    .bin .mul 14 38,
    .bin .sub 37 39,
    .bin .mul 8 20,
    .bin .sub 40 41,
    .una .neg 15,
    .bin .mul 2 43,
    .bin .mul 5 16,
    .bin .sub 44 45,
    .una .rcp 8,
    .bin .mul 7 47,
    .bin .mul 35 48,
    .bin .add 3 49,
    .bin .mul 42 48,
    .bin .add 4 51,
    .una .rcp 29,
    .bin .mul 7 53,
    .bin .mul 46 54,
    .bin .add 5 55,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0x3f40000000000000 (1) 2048,
    .lit 0x3fd0000000000000 (1) 4,
    .lit 0x3fb0000000000000 (1) 16,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x4070000000000000 (256) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x4050000000000000 (64) 1],
  [0, 1, 2, 50, 52, 56], [⟨.ge, 0, 57⟩, ⟨.le, 0, 21⟩, ⟨.ge, 1, 57⟩, ⟨.le, 1, 21⟩, ⟨.ge, 2, 58⟩, ⟨.le, 2, 59⟩, ⟨.ge, 3, 60⟩, ⟨.le, 3, 61⟩, ⟨.ge, 4, 60⟩, ⟨.le, 4, 61⟩, ⟨.ge, 5, 62⟩, ⟨.le, 5, 63⟩, ⟨.ge, 6, 57⟩, ⟨.le, 6, 21⟩, ⟨.ge, 7, 64⟩, ⟨.le, 7, 65⟩, ⟨.ge, 8, 66⟩, ⟨.le, 8, 63⟩, ⟨.ge, 9, 67⟩, ⟨.le, 9, 59⟩, ⟨.ge, 10, 67⟩, ⟨.le, 10, 59⟩, ⟨.ge, 11, 68⟩, ⟨.le, 11, 69⟩, ⟨.ge, 12, 68⟩, ⟨.le, 12, 70⟩, ⟨.ge, 13, 68⟩, ⟨.le, 13, 71⟩, ⟨.ge, 14, 68⟩, ⟨.le, 14, 70⟩, ⟨.ge, 15, 68⟩, ⟨.le, 15, 72⟩, ⟨.ge, 16, 68⟩, ⟨.le, 16, 70⟩, ⟨.ge, 17, 57⟩, ⟨.le, 17, 21⟩, ⟨.ge, 18, 57⟩, ⟨.le, 18, 21⟩, ⟨.ge, 19, 68⟩, ⟨.le, 19, 61⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 28, 40, 41, 42, 43, 44, 45, 46, 47, 48, 29, 30, 20, 21, 22, 23, 31, 32, 33, 34, 35, 36, 37, 49, 50, 51, 52, 24, 25, 26, 27, 38, 39, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
