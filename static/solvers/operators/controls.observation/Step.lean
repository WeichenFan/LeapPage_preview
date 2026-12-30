import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨8, 12, [
    .bin .mul 4 12,
    .bin .mul 5 13,
    .bin .add 20 21,
    .bin .mul 14 22,
    .lit 0x3eb0000000000000 (1) 1048576,
    .bin .mul 23 24,
    .bin .sub 8 25,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .max 26 27,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .min 28 29,
    .bin .mul 11 17,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 31 32,
    .bin .add 16 33,
    .bin .mul 11 34,
    .bin .add 15 35,
    .bin .sub 9 36,
    .bin .add 18 37,
    .bin .add 16 31,
    .bin .sub 10 39,
    .bin .add 19 40,
    .lit 0xc0e0000000000000 (-32768) 1,
    .lit 0x40e0000000000000 (32768) 1,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0xc0c3880000000000 (-10000) 1,
    .lit 0x40c3880000000000 (10000) 1,
    .lit 0xc069000000000000 (-200) 1,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4059000000000000 (100) 1,
    .lit 0x403e000000000000 (30) 1,
    .lit 0x412e848000000000 (1000000) 1,
    .lit 0xc03e000000000000 (-30) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0xbfe0000000000000 (-1) 2],
  [4, 5, 23, 30, 6, 7, 38, 41], [⟨.ge, 4, 42⟩, ⟨.le, 4, 43⟩, ⟨.ge, 5, 44⟩, ⟨.le, 5, 45⟩, ⟨.ge, 6, 42⟩, ⟨.le, 6, 43⟩, ⟨.ge, 7, 44⟩, ⟨.le, 7, 45⟩, ⟨.ge, 8, 46⟩, ⟨.le, 8, 29⟩, ⟨.ge, 9, 47⟩, ⟨.le, 9, 48⟩, ⟨.ge, 10, 49⟩, ⟨.le, 10, 50⟩, ⟨.ge, 11, 46⟩, ⟨.le, 11, 51⟩, ⟨.ge, 12, 46⟩, ⟨.le, 12, 52⟩, ⟨.ge, 13, 46⟩, ⟨.le, 13, 53⟩, ⟨.ge, 14, 48⟩, ⟨.le, 14, 54⟩, ⟨.ge, 15, 47⟩, ⟨.le, 15, 48⟩, ⟨.ge, 16, 49⟩, ⟨.le, 16, 50⟩, ⟨.ge, 17, 55⟩, ⟨.le, 17, 53⟩, ⟨.ge, 18, 56⟩, ⟨.le, 18, 29⟩, ⟨.ge, 19, 57⟩, ⟨.le, 19, 32⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 155, 187, 50, [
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
    .madw 7 1 64 5,
    .ldF 179 7 0,
    .ldF 180 7 8,
    .ldF 181 7 16,
    .ldF 182 7 24,
    .ldF 183 7 32,
    .ldF 184 7 40,
    .ldF 176 7 48,
    .ldF 175 7 56,
    .cvta 17 2,
    .madw 19 1 96 17,
    .ldF 37 19 0,
    .ldF 38 19 8,
    .ldF 39 19 16,
    .ldF 40 19 24,
    .ldF 41 19 32,
    .ldF 42 19 40,
    .ldF 43 19 48,
    .ldF 44 19 56,
    .ldF 45 19 64,
    .ldF 46 19 72,
    .ldF 47 19 80,
    .ldF 48 19 88,
    .bin .mul 49 40 46,
    .immF 126 4602678819172646912,
    .bin .mul 52 49 126,
    .bin .add 55 45 52,
    .bin .mul 58 40 55,
    .bin .add 61 44 58,
    .bin .sub 64 38 61,
    .bin .add 67 47 64,
    .bin .add 70 45 49,
    .bin .sub 73 39 70,
    .bin .add 76 48 73,
    .immF 100 0,
    .bit .ge 15 37 100,
    .imm32 154 1,
    .and32 16 154 15,
    .immF 122 4607182418800017408,
    .bit .le 19 37 122,
    .and32 20 16 19,
    .immF 108 13890095209322119168,
    .bit .ge 23 38 108,
    .and32 24 20 23,
    .immF 110 4666723172467343360,
    .bit .le 27 38 110,
    .and32 28 24 27,
    .immF 112 13864612927836782592,
    .bit .ge 31 39 112,
    .and32 32 28 31,
    .immF 114 4641240890982006784,
    .bit .le 35 39 114,
    .and32 36 32 35,
    .bit .ge 39 40 100,
    .and32 40 36 39,
    .immF 94 4625196817309499392,
    .bit .le 43 40 94,
    .and32 44 40 43,
    .bit .ge 47 41 100,
    .and32 48 44 47,
    .immF 98 4636737291354636288,
    .bit .le 51 41 98,
    .and32 52 48 51,
    .bit .ge 55 42 100,
    .and32 56 52 55,
    .immF 118 4629137466983448576,
    .bit .le 59 42 118,
    .and32 60 56 59,
    .bit .ge 63 43 110,
    .and32 64 60 63,
    .immF 106 4696837146684686336,
    .bit .le 67 43 106,
    .and32 68 64 67,
    .bit .ge 71 44 108,
    .and32 72 68 71,
    .bit .le 75 44 110,
    .and32 76 72 75,
    .bit .ge 79 45 112,
    .and32 80 76 79,
    .bit .le 83 45 114,
    .and32 84 80 83,
    .immF 116 13852509503838224384,
    .bit .ge 87 46 116,
    .and32 88 84 87,
    .bit .le 91 46 118,
    .and32 92 88 91,
    .immF 120 13830554455654793216,
    .bit .ge 95 47 120,
    .and32 96 92 95,
    .bit .le 99 47 122,
    .and32 100 96 99,
    .immF 124 13826050856027422720,
    .bit .ge 103 48 124,
    .and32 104 100 103,
    .bit .le 107 48 126,
    .and32 108 104 107,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 154 1,
    .imm32 152 0], .next⟩,
  ⟨some 3, true, [
    .movF 179 183,
    .movF 180 184,
    .movF 183 176,
    .movF 184 175,
    .and32 114 154 108,
    .bin .mul 127 179 41,
    .bin .mul 130 180 42,
    .bin .add 133 127 130,
    .bin .mul 181 43 133,
    .immF 141 4517110426252607488,
    .bin .mul 139 181 141,
    .bin .sub 142 37 139,
    .immF 147 4598175219545276416,
    .bin .max 145 142 147,
    .immF 150 4607182418800017408,
    .bin .min 182 145 150,
    .immF 160 13898108450065350656,
    .bit .ge 117 179 160,
    .and32 118 114 117,
    .immF 162 4674736413210574848,
    .bit .le 121 179 162,
    .and32 122 118 121,
    .immF 164 13875590451928498176,
    .bit .ge 125 180 164,
    .and32 126 122 125,
    .immF 166 4652218415073722368,
    .bit .le 129 180 166,
    .and32 130 126 129,
    .bit .ge 133 183 160,
    .and32 134 130 133,
    .bit .le 137 183 162,
    .and32 138 134 137,
    .bit .ge 141 184 164,
    .and32 142 138 141,
    .bit .le 145 184 166,
    .and32 154 142 145,
    .add32 152 152 1,
    .setpR .lt 3 152 8,
    .movF 175 76,
    .movF 176 67], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 33 3,
    .madw 35 1 64 33,
    .cvta 37 4,
    .madw 39 1 4 37,
    .stF 35 0 179,
    .stF 35 8 180,
    .stF 35 16 181,
    .stF 35 24 182,
    .stF 35 32 183,
    .stF 35 40 184,
    .stF 35 48 176,
    .stF 35 56 175,
    .st32 39 0 154], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 31, 0, 33, 34, 35, 36, 37, 38, 39, 40, 41, 0, 8, 0, 0, 0, 9, 0, 0, 10, 0, 0, 11, 0, 0, 12, 0, 0, 13, 0, 14, 0, 0, 15, 0, 16, 0, 0, 17, 0, 18, 0, 0, 19, 0, 20, 0, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 0, 26, 0, 27, 0, 0, 28, 0, 29, 0, 0, 30, 0, 31, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 20, 21, 22, 23, 0, 25, 26, 0, 28, 0, 30, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(183, (.val 4)), (184, (.val 5)), (176, (.val 6)), (175, (.val 7)), (41, (.val 12)), (42, (.val 13)), (43, (.val 14)), (37, (.val 8)), (76, (.val 41)), (67, (.val 38))], [(154, (.flg true 0)), (108, (.flg false 4294967040)), (152, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(179, (.val 0)), (180, (.val 1)), (181, (.val 2)), (182, (.val 3)), (183, (.val 4)), (184, (.val 5)), (176, (.val 6)), (175, (.val 7))], [(1, .env), (154, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s5 s7 u2 u3 u8 u9 u11 x31 x39 x40 x41 n1 n5 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex31 : x31 = (u3 * u9))
    (ex39 : x39 = (u8 + x31))
    (ex40 : x40 = (u2 - x39))
    (ex41 : x41 = (u11 + x40))
    (en1 : n1 = s5)
    (en5 : n5 = s7)
    (ey0 : y0 = (u3 * u9))
    (ey1 : y1 = (n5 + x41))
    (ey2 : y2 = (n1 + y1))
    (ey3 : y3 = (s5 + s7))
    (ey4 : y4 = (y2 - y3))
    (ey5 : y5 = (u8 + y4))
    (ey6 : y6 = (y0 + y5))
    (ey7 : y7 = (u2 + u11))
    : y6 = y7 := by
  have h14 : x39 = u3*u9 + u8 := by linear_combination ex39 + ex31
  have h15 : x40 = u2 - u3*u9 - u8 := by linear_combination ex40 - h14
  have h16 : x41 = u11 + u2 - u3*u9 - u8 := by linear_combination ex41 + h15
  have h17 : y1 = s7 + u11 + u2 - u3*u9 - u8 := by linear_combination ey1 + en5 + h16
  have h18 : y2 = s5 + s7 + u11 + u2 - u3*u9 - u8 := by linear_combination ey2 + en1 + h17
  have h19 : y4 = u11 + u2 - u3*u9 - u8 := by linear_combination ey4 + h18 - ey3
  have h20 : y5 = u11 + u2 - u3*u9 := by linear_combination ey5 + h19
  have h21 : y6 = u11 + u2 := by linear_combination ey6 + ey0 + h20
  have h22 : y6 = y7 := by linear_combination h21 - ey7
  exact h22

/-- velocity error balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((u 3) * (u 9)) + ((u 8) + (((n 1) + ((n 5) + (n 7))) - ((s 5) + (s 7))))) = ((u 2) + (u 11))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 3 11 rfl rfl), ← (Graph.input wf s u 9 17 rfl rfl), ← (Graph.input wf s u 8 16 rfl rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.input wf s u 2 10 rfl rfl), ← (Graph.input wf s u 11 19 rfl rfl)]
  exact core0 (g.valR s u 5) (g.valR s u 7) (g.valR s u 10) (g.valR s u 11) (g.valR s u 16) (g.valR s u 17) (g.valR s u 19) (g.valR s u 31) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 11 31 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 19 39 (.bin .add 16 31) rfl rfl) (Graph.row wf s u 20 40 (.bin .sub 10 39) rfl rfl) (Graph.row wf s u 21 41 (.bin .add 19 40) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s4 s5 s6 s7 u1 u2 u3 u7 u8 u9 u10 u11 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 n0 n1 n4 n5 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 : ℝ)
    (ex31 : x31 = (u3 * u9))
    (ex32 : x32 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex33 : x33 = (x31 * x32))
    (ex34 : x34 = (u8 + x33))
    (ex35 : x35 = (u3 * x34))
    (ex36 : x36 = (u7 + x35))
    (ex37 : x37 = (u1 - x36))
    (ex38 : x38 = (u10 + x37))
    (ex39 : x39 = (u8 + x31))
    (ex40 : x40 = (u2 - x39))
    (ex41 : x41 = (u11 + x40))
    (en0 : n0 = s4)
    (en1 : n1 = s5)
    (en4 : n4 = s6)
    (en5 : n5 = s7)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (n4 + x38))
    (ey2 : y2 = (n0 + y1))
    (ey3 : y3 = (s4 + s6))
    (ey4 : y4 = (y2 - y3))
    (ey5 : y5 = (u1 + u10))
    (ey6 : y6 = (y5 - u7))
    (ey7 : y7 = (y6 - y4))
    (ey8 : y8 = (y0 * y7))
    (ey9 : y9 = (n5 + x41))
    (ey10 : y10 = (n1 + y9))
    (ey11 : y11 = (s5 + s7))
    (ey12 : y12 = (y10 - y11))
    (ey13 : y13 = (u2 + u8))
    (ey14 : y14 = (u11 + y13))
    (ey15 : y15 = (y14 - y12))
    (ey16 : y16 = (u3 * y15))
    : y8 = y16 := by
  have h24 : x33 = 1/2*u3*u9 := by linear_combination ex33 + (x32)*ex31 + (u3*u9)*ex32
  have h25 : x34 = 1/2*u3*u9 + u8 := by linear_combination ex34 + h24
  have h26 : x35 = u3*u8 + 1/2*u3^(2:ℕ)*u9 := by linear_combination ex35 + (u3)*h25
  have h27 : x36 = u3*u8 + 1/2*u3^(2:ℕ)*u9 + u7 := by linear_combination ex36 + h26
  have h28 : x37 = u1 - u3*u8 - 1/2*u3^(2:ℕ)*u9 - u7 := by linear_combination ex37 - h27
  have h29 : x38 = u1 + u10 - u3*u8 - 1/2*u3^(2:ℕ)*u9 - u7 := by linear_combination ex38 + h28
  have h30 : x39 = u3*u9 + u8 := by linear_combination ex39 + ex31
  have h31 : x40 = u2 - u3*u9 - u8 := by linear_combination ex40 - h30
  have h32 : x41 = u11 + u2 - u3*u9 - u8 := by linear_combination ex41 + h31
  have h33 : y1 = s6 + u1 + u10 - u3*u8 - 1/2*u3^(2:ℕ)*u9 - u7 := by linear_combination ey1 + en4 + h29
  have h34 : y2 = s4 + s6 + u1 + u10 - u3*u8 - 1/2*u3^(2:ℕ)*u9 - u7 := by linear_combination ey2 + en0 + h33
  have h35 : y6 = u1 + u10 - u7 := by linear_combination ey6 + ey5
  have h36 : y9 = s7 + u11 + u2 - u3*u9 - u8 := by linear_combination ey9 + en5 + h32
  have h37 : y10 = s5 + s7 + u11 + u2 - u3*u9 - u8 := by linear_combination ey10 + en1 + h36
  have h38 : y14 = u11 + u2 + u8 := by linear_combination ey14 + ey13
  have h39 : y12 = u11 + u2 - u3*u9 - u8 := by linear_combination ey12 + h37 - ey11
  have h40 : y15 = u3*u9 + 2*u8 := by linear_combination ey15 + h38 - h39
  have h41 : y4 = u1 + u10 - u3*u8 - 1/2*u3^(2:ℕ)*u9 - u7 := by linear_combination ey4 + h34 - ey3
  have h42 : y7 = u3*u8 + 1/2*u3^(2:ℕ)*u9 := by linear_combination ey7 + h35 - h41
  have h43 : y8 = 2*u3*u8 + u3^(2:ℕ)*u9 := by linear_combination ey8 + (y7)*ey0 + (2)*h42
  have h44 : y16 = 2*u3*u8 + u3^(2:ℕ)*u9 := by linear_combination ey16 + (u3)*h40
  have h45 : y8 = y16 := by linear_combination h43 - h44
  exact h45

/-- height balance from mean reference velocity -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((2:ℝ) * ((((u 1) + (u 10)) - (u 7)) - (((n 0) + ((n 4) + (n 6))) - ((s 4) + (s 6))))) = ((u 3) * (((u 11) + ((u 2) + (u 8))) - (((n 1) + ((n 5) + (n 7))) - ((s 5) + (s 7)))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 9 rfl rfl), ← (Graph.input wf s u 10 18 rfl rfl), ← (Graph.input wf s u 7 15 rfl rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.input wf s u 3 11 rfl rfl), ← (Graph.input wf s u 11 19 rfl rfl), ← (Graph.input wf s u 2 10 rfl rfl), ← (Graph.input wf s u 8 16 rfl rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 7 rfl)]
  exact core1 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) _ _ _ _ (2:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 11 31 (.bin .mul 11 17) rfl rfl) (Graph.row wf s u 12 32 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 13 33 (.bin .mul 31 32) rfl rfl) (Graph.row wf s u 14 34 (.bin .add 16 33) rfl rfl) (Graph.row wf s u 15 35 (.bin .mul 11 34) rfl rfl) (Graph.row wf s u 16 36 (.bin .add 15 35) rfl rfl) (Graph.row wf s u 17 37 (.bin .sub 9 36) rfl rfl) (Graph.row wf s u 18 38 (.bin .add 18 37) rfl rfl) (Graph.row wf s u 19 39 (.bin .add 16 31) rfl rfl) (Graph.row wf s u 20 40 (.bin .sub 10 39) rfl rfl) (Graph.row wf s u 21 41 (.bin .add 19 40) rfl rfl) rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s4 s5 u4 u5 u6 x20 x21 x22 x23 y0 y1 y2 y3 y4 : ℝ)
    (ex20 : x20 = (s4 * u4))
    (ex21 : x21 = (s5 * u5))
    (ex22 : x22 = (x20 + x21))
    (ex23 : x23 = (u6 * x22))
    (ey0 : y0 = (u5 * u6))
    (ey1 : y1 = (s5 * y0))
    (ey2 : y2 = (x23 - y1))
    (ey3 : y3 = (u4 * u6))
    (ey4 : y4 = (s4 * y3))
    : y2 = y4 := by
  have h10 : x22 = s4*u4 + s5*u5 := by linear_combination ex22 + ex20 + ex21
  have h11 : x23 = s4*u4*u6 + s5*u5*u6 := by linear_combination ex23 + (u6)*h10
  have h12 : y1 = s5*u5*u6 := by linear_combination ey1 + (s5)*ey0
  have h13 : y2 = s4*u4*u6 := by linear_combination ey2 + h11 - h12
  have h14 : y4 = s4*u4*u6 := by linear_combination ey4 + (s4)*ey3
  have h15 : y2 = y4 := by linear_combination h13 - h14
  exact h15

/-- delayed force residual -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 2) - ((s 5) * ((u 5) * (u 6)))) = ((s 4) * ((u 4) * (u 6)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 5 13 rfl rfl), ← (Graph.input wf s u 6 14 rfl rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.input wf s u 4 12 rfl rfl)]
  exact core2 (g.valR s u 4) (g.valR s u 5) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) _ _ _ _ _ (Graph.row wf s u 0 20 (.bin .mul 4 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .mul 5 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .add 20 21) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 14 22) rfl rfl) rfl rfl rfl rfl rfl

theorem core3 (s4 s5 u0 u4 u5 u6 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 y0 : ℝ)
    (ex20 : x20 = (s4 * u4))
    (ex21 : x21 = (s5 * u5))
    (ex22 : x22 = (x20 + x21))
    (ex23 : x23 = (u6 * x22))
    (ex24 : x24 = ((1:ℤ):ℝ)/((1048576:ℕ):ℝ))
    (ex25 : x25 = (x23 * x24))
    (ex26 : x26 = (u0 - x25))
    (ex27 : x27 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex28 : x28 = (max x26 x27))
    (ex29 : x29 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = (min x28 x29))
    (ey0 : y0 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    : y0 ≤ x30 := by
  rcases lt_or_ge x26 x27 with c0 | c0
  · have h17 : x28 = 1/4 := by linear_combination (max_no ex28 c0.le) + ex27
    have h18 : (0:ℝ) ≤ 3/4 := by norm_num
    have h19 : x28 ≤ x29 := by linear_combination h18 + h17 - ex29
    have h20 : x30 = 1/4 := by linear_combination (min_no ex30 h19) + h17
    have h21 : (0:ℝ) ≤ 0 := by norm_num
    have h22 : y0 ≤ x30 := by linear_combination h21 + ey0 - h20
    exact h22
  · rcases lt_or_ge x28 x29 with c1 | c1
    · have h12 : x22 = s4*u4 + s5*u5 := by linear_combination ex22 + ex20 + ex21
      have h13 : x23 = s4*u4*u6 + s5*u5*u6 := by linear_combination ex23 + (u6)*h12
      have h14 : x25 = 1/1048576*s4*u4*u6 + 1/1048576*s5*u5*u6 := by linear_combination ex25 + (x24)*h13 + (s4*u4*u6 + s5*u5*u6)*ex24
      have h15 : x26 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination ex26 - h14
      have h16 : (0:ℝ) ≤ -1/4 - 1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination c0 - ex27 + h15
      have h17 : x28 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination (max_yes ex28 c0) + h15
      have h19 : x30 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination (min_no ex30 c1.le) + h17
      have h20 : y0 ≤ x30 := by linear_combination h16 + ey0 - h19
      exact h20
    · have h19 : x30 = 1 := by linear_combination (min_yes ex30 c1) + ex29
      have h20 : (0:ℝ) ≤ 3/4 := by norm_num
      have h21 : y0 ≤ x30 := by linear_combination h20 + ey0 - h19
      exact h21

/-- minimum throttle -/
def Fact3 (s u n : Nat → ℝ) : Prop := (1/4:ℝ) ≤ (n 3)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 4) (g.valR s u 5) (g.valR s u 8) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (1/4:ℝ) (Graph.row wf s u 0 20 (.bin .mul 4 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .mul 5 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .add 20 21) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 14 22) rfl rfl) (Graph.row wf s u 4 24 (.lit 0x3eb0000000000000 (1) 1048576) rfl rfl) (Graph.row wf s u 5 25 (.bin .mul 23 24) rfl rfl) (Graph.row wf s u 6 26 (.bin .sub 8 25) rfl rfl) (Graph.row wf s u 7 27 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 8 28 (.bin .max 26 27) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 10 30 (.bin .min 28 29) rfl rfl) (by norm_num)

theorem core4 (x28 x29 x30 y0 : ℝ)
    (ex29 : x29 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = (min x28 x29))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    : x30 ≤ y0 := by
  have h19 : (0:ℝ) ≤ 1 - x30 := by linear_combination (ex30.trans_le (min_le_right _ _)) + ex29
  have h20 : x30 ≤ y0 := by linear_combination h19 - ey0
  exact h20

/-- maximum throttle -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 3) ≤ (1:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (1:ℝ) (Graph.row wf s u 9 29 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 10 30 (.bin .min 28 29) rfl rfl) (by norm_num)

theorem core5 (s4 s5 u0 u4 u5 u6 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex20 : x20 = (s4 * u4))
    (ex21 : x21 = (s5 * u5))
    (ex22 : x22 = (x20 + x21))
    (ex23 : x23 = (u6 * x22))
    (ex24 : x24 = ((1:ℤ):ℝ)/((1048576:ℕ):ℝ))
    (ex25 : x25 = (x23 * x24))
    (ex26 : x26 = (u0 - x25))
    (ex27 : x27 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex28 : x28 = (max x26 x27))
    (ex29 : x29 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = (min x28 x29))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1048576:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (x30 - u0))
    (ey3 : y3 = (y1 * y2))
    (ey4 : y4 = (x23 + y3))
    (ey5 : y5 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ey6 : y6 = (y5 - x30))
    (ey7 : y7 = (y4 * y6))
    : y0 ≤ y7 := by
  rcases lt_or_ge x26 x27 with c0 | c0
  · have h12 : x22 = s4*u4 + s5*u5 := by linear_combination ex22 + ex20 + ex21
    have h13 : x23 = s4*u4*u6 + s5*u5*u6 := by linear_combination ex23 + (u6)*h12
    have h17 : x28 = 1/4 := by linear_combination (max_no ex28 c0.le) + ex27
    have h18 : (0:ℝ) ≤ 3/4 := by norm_num
    have h19 : x28 ≤ x29 := by linear_combination h18 + h17 - ex29
    have h20 : x30 = 1/4 := by linear_combination (min_no ex30 h19) + h17
    have h21 : y2 = 1/4 - u0 := by linear_combination ey2 + h20
    have h22 : y3 = 262144 - 1048576*u0 := by linear_combination ey3 + (y2)*ey1 + (1048576)*h21
    have h23 : y4 = 262144 + s4*u4*u6 + s5*u5*u6 - 1048576*u0 := by linear_combination ey4 + h13 + h22
    have h24 : y6 = 0 := by linear_combination ey6 + ey5 - h20
    have h25 : y7 = 0 := by linear_combination ey7 + (y6)*h23 + (262144 + s4*u4*u6 + s5*u5*u6 - 1048576*u0)*h24
    have h26 : (0:ℝ) ≤ 0 := by norm_num
    have h27 : y0 ≤ y7 := by linear_combination h26 + ey0 - h25
    exact h27
  · rcases lt_or_ge x28 x29 with c1 | c1
    · have h12 : x22 = s4*u4 + s5*u5 := by linear_combination ex22 + ex20 + ex21
      have h13 : x23 = s4*u4*u6 + s5*u5*u6 := by linear_combination ex23 + (u6)*h12
      have h14 : x25 = 1/1048576*s4*u4*u6 + 1/1048576*s5*u5*u6 := by linear_combination ex25 + (x24)*h13 + (s4*u4*u6 + s5*u5*u6)*ex24
      have h15 : x26 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination ex26 - h14
      have h17 : x28 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination (max_yes ex28 c0) + h15
      have h19 : x30 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination (min_no ex30 c1.le) + h17
      have h20 : y2 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 := by linear_combination ey2 + h19
      have h21 : y3 = -s4*u4*u6 - s5*u5*u6 := by linear_combination ey3 + (y2)*ey1 + (1048576)*h20
      have h22 : y4 = 0 := by linear_combination ey4 + h13 + h21
      have h23 : y6 = 1/4 + 1/1048576*s4*u4*u6 + 1/1048576*s5*u5*u6 - u0 := by linear_combination ey6 + ey5 - h19
      have h24 : y7 = 0 := by linear_combination ey7 + (y6)*h22 + (0)*h23
      have h25 : (0:ℝ) ≤ 0 := by norm_num
      have h26 : y0 ≤ y7 := by linear_combination h25 + ey0 - h24
      exact h26
    · have h12 : x22 = s4*u4 + s5*u5 := by linear_combination ex22 + ex20 + ex21
      have h13 : x23 = s4*u4*u6 + s5*u5*u6 := by linear_combination ex23 + (u6)*h12
      have h14 : x25 = 1/1048576*s4*u4*u6 + 1/1048576*s5*u5*u6 := by linear_combination ex25 + (x24)*h13 + (s4*u4*u6 + s5*u5*u6)*ex24
      have h15 : x26 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination ex26 - h14
      have h17 : x28 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination (max_yes ex28 c0) + h15
      have h18 : (0:ℝ) ≤ -1 - 1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination c1 - ex29 + h17
      have h19 : x30 = 1 := by linear_combination (min_yes ex30 c1) + ex29
      have h20 : y2 = 1 - u0 := by linear_combination ey2 + h19
      have h21 : y3 = 1048576 - 1048576*u0 := by linear_combination ey3 + (y2)*ey1 + (1048576)*h20
      have h22 : y4 = 1048576 + s4*u4*u6 + s5*u5*u6 - 1048576*u0 := by linear_combination ey4 + h13 + h21
      have h23 : y6 = -3/4 := by linear_combination ey6 + ey5 - h19
      have h24 : y7 = -786432 - 3/4*s4*u4*u6 - 3/4*s5*u5*u6 + 786432*u0 := by linear_combination ey7 + (y6)*h22 + (1048576 + s4*u4*u6 + s5*u5*u6 - 1048576*u0)*h23
      have h25 : (0:ℝ) ≤ -786432 - 3/4*s4*u4*u6 - 3/4*s5*u5*u6 + 786432*u0 := by linear_combination 786432*h18
      have h26 : y0 ≤ y7 := by linear_combination h25 + ey0 - h24
      exact h26

/-- projection at the lower limit -/
def Fact5 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (((n 2) + ((1048576:ℝ) * ((n 3) - (u 0)))) * ((1/4:ℝ) - (n 3)))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 0 8 rfl rfl)]
  exact core5 (g.valR s u 4) (g.valR s u 5) (g.valR s u 8) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (0:ℝ) (1048576:ℝ) _ _ _ (1/4:ℝ) _ _ (Graph.row wf s u 0 20 (.bin .mul 4 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .mul 5 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .add 20 21) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 14 22) rfl rfl) (Graph.row wf s u 4 24 (.lit 0x3eb0000000000000 (1) 1048576) rfl rfl) (Graph.row wf s u 5 25 (.bin .mul 23 24) rfl rfl) (Graph.row wf s u 6 26 (.bin .sub 8 25) rfl rfl) (Graph.row wf s u 7 27 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 8 28 (.bin .max 26 27) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 10 30 (.bin .min 28 29) rfl rfl) (by norm_num) (by norm_num) rfl rfl rfl (by norm_num) rfl rfl

theorem core6 (s4 s5 u0 u4 u5 u6 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex20 : x20 = (s4 * u4))
    (ex21 : x21 = (s5 * u5))
    (ex22 : x22 = (x20 + x21))
    (ex23 : x23 = (u6 * x22))
    (ex24 : x24 = ((1:ℤ):ℝ)/((1048576:ℕ):ℝ))
    (ex25 : x25 = (x23 * x24))
    (ex26 : x26 = (u0 - x25))
    (ex27 : x27 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex28 : x28 = (max x26 x27))
    (ex29 : x29 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = (min x28 x29))
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1048576:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (x30 - u0))
    (ey3 : y3 = (y1 * y2))
    (ey4 : y4 = (x23 + y3))
    (ey5 : y5 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (y5 - x30))
    (ey7 : y7 = (y4 * y6))
    : y0 ≤ y7 := by
  rcases lt_or_ge x26 x27 with c0 | c0
  · have h12 : x22 = s4*u4 + s5*u5 := by linear_combination ex22 + ex20 + ex21
    have h13 : x23 = s4*u4*u6 + s5*u5*u6 := by linear_combination ex23 + (u6)*h12
    have h14 : x25 = 1/1048576*s4*u4*u6 + 1/1048576*s5*u5*u6 := by linear_combination ex25 + (x24)*h13 + (s4*u4*u6 + s5*u5*u6)*ex24
    have h15 : x26 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination ex26 - h14
    have h16 : (0:ℝ) < 1/4 + 1/1048576*s4*u4*u6 + 1/1048576*s5*u5*u6 - u0 := by linear_combination c0 - h15 + ex27
    have h17 : x28 = 1/4 := by linear_combination (max_no ex28 c0.le) + ex27
    have h18 : (0:ℝ) ≤ 3/4 := by norm_num
    have h19 : x28 ≤ x29 := by linear_combination h18 + h17 - ex29
    have h20 : x30 = 1/4 := by linear_combination (min_no ex30 h19) + h17
    have h21 : y2 = 1/4 - u0 := by linear_combination ey2 + h20
    have h22 : y3 = 262144 - 1048576*u0 := by linear_combination ey3 + (y2)*ey1 + (1048576)*h21
    have h23 : y4 = 262144 + s4*u4*u6 + s5*u5*u6 - 1048576*u0 := by linear_combination ey4 + h13 + h22
    have h24 : y6 = 3/4 := by linear_combination ey6 + ey5 - h20
    have h25 : y7 = 196608 + 3/4*s4*u4*u6 + 3/4*s5*u5*u6 - 786432*u0 := by linear_combination ey7 + (y6)*h23 + (262144 + s4*u4*u6 + s5*u5*u6 - 1048576*u0)*h24
    have h26 : (0:ℝ) ≤ 196608 + 3/4*s4*u4*u6 + 3/4*s5*u5*u6 - 786432*u0 := by linear_combination 786432*h16
    have h27 : y0 ≤ y7 := by linear_combination h26 + ey0 - h25
    exact h27
  · rcases lt_or_ge x28 x29 with c1 | c1
    · have h12 : x22 = s4*u4 + s5*u5 := by linear_combination ex22 + ex20 + ex21
      have h13 : x23 = s4*u4*u6 + s5*u5*u6 := by linear_combination ex23 + (u6)*h12
      have h14 : x25 = 1/1048576*s4*u4*u6 + 1/1048576*s5*u5*u6 := by linear_combination ex25 + (x24)*h13 + (s4*u4*u6 + s5*u5*u6)*ex24
      have h15 : x26 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination ex26 - h14
      have h17 : x28 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination (max_yes ex28 c0) + h15
      have h19 : x30 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 + u0 := by linear_combination (min_no ex30 c1.le) + h17
      have h20 : y2 = -1/1048576*s4*u4*u6 - 1/1048576*s5*u5*u6 := by linear_combination ey2 + h19
      have h21 : y3 = -s4*u4*u6 - s5*u5*u6 := by linear_combination ey3 + (y2)*ey1 + (1048576)*h20
      have h22 : y4 = 0 := by linear_combination ey4 + h13 + h21
      have h23 : y6 = 1 + 1/1048576*s4*u4*u6 + 1/1048576*s5*u5*u6 - u0 := by linear_combination ey6 + ey5 - h19
      have h24 : y7 = 0 := by linear_combination ey7 + (y6)*h22 + (0)*h23
      have h25 : (0:ℝ) ≤ 0 := by norm_num
      have h26 : y0 ≤ y7 := by linear_combination h25 + ey0 - h24
      exact h26
    · have h12 : x22 = s4*u4 + s5*u5 := by linear_combination ex22 + ex20 + ex21
      have h13 : x23 = s4*u4*u6 + s5*u5*u6 := by linear_combination ex23 + (u6)*h12
      have h19 : x30 = 1 := by linear_combination (min_yes ex30 c1) + ex29
      have h20 : y2 = 1 - u0 := by linear_combination ey2 + h19
      have h21 : y3 = 1048576 - 1048576*u0 := by linear_combination ey3 + (y2)*ey1 + (1048576)*h20
      have h22 : y4 = 1048576 + s4*u4*u6 + s5*u5*u6 - 1048576*u0 := by linear_combination ey4 + h13 + h21
      have h23 : y6 = 0 := by linear_combination ey6 + ey5 - h19
      have h24 : y7 = 0 := by linear_combination ey7 + (y6)*h22 + (1048576 + s4*u4*u6 + s5*u5*u6 - 1048576*u0)*h23
      have h25 : (0:ℝ) ≤ 0 := by norm_num
      have h26 : y0 ≤ y7 := by linear_combination h25 + ey0 - h24
      exact h26

/-- projection at the upper limit -/
def Fact6 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (((n 2) + ((1048576:ℝ) * ((n 3) - (u 0)))) * ((1:ℝ) - (n 3)))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 0 8 rfl rfl)]
  exact core6 (g.valR s u 4) (g.valR s u 5) (g.valR s u 8) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (0:ℝ) (1048576:ℝ) _ _ _ (1:ℝ) _ _ (Graph.row wf s u 0 20 (.bin .mul 4 12) rfl rfl) (Graph.row wf s u 1 21 (.bin .mul 5 13) rfl rfl) (Graph.row wf s u 2 22 (.bin .add 20 21) rfl rfl) (Graph.row wf s u 3 23 (.bin .mul 14 22) rfl rfl) (Graph.row wf s u 4 24 (.lit 0x3eb0000000000000 (1) 1048576) rfl rfl) (Graph.row wf s u 5 25 (.bin .mul 23 24) rfl rfl) (Graph.row wf s u 6 26 (.bin .sub 8 25) rfl rfl) (Graph.row wf s u 7 27 (.lit 0x3fd0000000000000 (1) 4) rfl rfl) (Graph.row wf s u 8 28 (.bin .max 26 27) rfl rfl) (Graph.row wf s u 9 29 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 10 30 (.bin .min 28 29) rfl rfl) (by norm_num) (by norm_num) rfl rfl rfl (by norm_num) rfl rfl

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

def gPlan : Near.Plan := (.leaf [.fwd 20 38])
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 0, 0), (2, 591431, 29), (3, 788575, 49), (4, 0, 0), (5, 0, 0), (6, 743049, 56), (7, 747649, 61)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (591431, 29), (788575, 49), (0, 0), (0, 0), (743049, 56), (747649, 61)], [], 1, [(0, 0), (0, 0), (591431, 29), (788575, 49), (0, 0), (0, 0), (743049, 56), (747649, 61)], []⟩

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
def stepSource : Source := ⟨8, 10, 2, [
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
    .act 0,
    .act 1,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .bin .mul 3 9,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 16 17,
    .bin .add 8 18,
    .bin .mul 3 19,
    .bin .add 7 20,
    .bin .sub 1 21,
    .bin .add 10 22,
    .bin .add 8 16,
    .bin .sub 2 24,
    .bin .add 11 25,
    .bin .mul 4 12,
    .bin .mul 5 13,
    .bin .add 27 28,
    .bin .mul 6 29,
    .lit 0x3eb0000000000000 (1) 1048576,
    .bin .mul 30 31,
    .bin .sub 0 32,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .max 33 34,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .min 35 36,
    .lit 0xc0e0000000000000 (-32768) 1,
    .lit 0x40e0000000000000 (32768) 1,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4090000000000000 (1024) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0xc0c3880000000000 (-10000) 1,
    .lit 0x40c3880000000000 (10000) 1,
    .lit 0xc069000000000000 (-200) 1,
    .lit 0x4069000000000000 (200) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0x4059000000000000 (100) 1,
    .lit 0x403e000000000000 (30) 1,
    .lit 0x412e848000000000 (1000000) 1,
    .lit 0xc03e000000000000 (-30) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0xbfe0000000000000 (-1) 2],
  [12, 13, 30, 37, 14, 15, 23, 26], [⟨.ge, 12, 38⟩, ⟨.le, 12, 39⟩, ⟨.ge, 13, 40⟩, ⟨.le, 13, 41⟩, ⟨.ge, 14, 38⟩, ⟨.le, 14, 39⟩, ⟨.ge, 15, 40⟩, ⟨.le, 15, 41⟩, ⟨.ge, 0, 42⟩, ⟨.le, 0, 36⟩, ⟨.ge, 1, 43⟩, ⟨.le, 1, 44⟩, ⟨.ge, 2, 45⟩, ⟨.le, 2, 46⟩, ⟨.ge, 3, 42⟩, ⟨.le, 3, 47⟩, ⟨.ge, 4, 42⟩, ⟨.le, 4, 48⟩, ⟨.ge, 5, 42⟩, ⟨.le, 5, 49⟩, ⟨.ge, 6, 44⟩, ⟨.le, 6, 50⟩, ⟨.ge, 7, 43⟩, ⟨.le, 7, 44⟩, ⟨.ge, 8, 45⟩, ⟨.le, 8, 46⟩, ⟨.ge, 9, 51⟩, ⟨.le, 9, 49⟩, ⟨.ge, 10, 52⟩, ⟨.le, 10, 36⟩, ⟨.ge, 11, 53⟩, ⟨.le, 11, 17⟩]⟩
def stepIds : List Nat := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 4, 5, 6, 7, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
