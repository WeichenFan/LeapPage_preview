import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨14, 3, [
    .bin .sub 0 14,
    .bin .sub 15 16,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 18 19 20 19,
    .una .neg 18,
    .ite .gt 22 19 20 19,
    .bin .add 21 23,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 24 25,
    .bin .sub 26 20,
    .bin .mul 5 27,
    .bin .mul 6 27,
    .bin .mul 7 27,
    .bin .mul 8 27,
    .bin .mul 9 27,
    .bin .mul 10 27,
    .bin .mul 11 27,
    .bin .mul 12 27,
    .bin .mul 13 27,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x40efffe000000000 (65535) 1],
  [0, 17, 2, 3, 4, 28, 29, 30, 31, 32, 33, 34, 35, 36], [⟨.ge, 0, 37⟩, ⟨.le, 0, 38⟩, ⟨.ge, 2, 39⟩, ⟨.le, 2, 40⟩, ⟨.ge, 3, 39⟩, ⟨.le, 3, 40⟩, ⟨.ge, 4, 39⟩, ⟨.le, 4, 40⟩, ⟨.ge, 5, 41⟩, ⟨.le, 5, 20⟩, ⟨.ge, 6, 41⟩, ⟨.le, 6, 20⟩, ⟨.ge, 7, 41⟩, ⟨.le, 7, 20⟩, ⟨.ge, 8, 41⟩, ⟨.le, 8, 20⟩, ⟨.ge, 9, 41⟩, ⟨.le, 9, 20⟩, ⟨.ge, 10, 41⟩, ⟨.le, 10, 20⟩, ⟨.ge, 11, 41⟩, ⟨.le, 11, 20⟩, ⟨.ge, 12, 41⟩, ⟨.le, 12, 20⟩, ⟨.ge, 13, 41⟩, ⟨.le, 13, 20⟩, ⟨.ge, 14, 41⟩, ⟨.le, 14, 20⟩, ⟨.ge, 15, 19⟩, ⟨.le, 15, 42⟩, ⟨.ge, 16, 19⟩, ⟨.le, 16, 42⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 155, 213, 53, [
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
    .madw 7 1 112 5,
    .ldF 45 7 0,
    .ldF 203 7 8,
    .ldF 47 7 16,
    .ldF 48 7 24,
    .ldF 49 7 32,
    .ldF 204 7 40,
    .ldF 205 7 48,
    .ldF 206 7 56,
    .ldF 207 7 64,
    .ldF 208 7 72,
    .ldF 209 7 80,
    .ldF 210 7 88,
    .ldF 211 7 96,
    .ldF 212 7 104,
    .cvta 23 2,
    .madw 25 1 24 23,
    .ldF 59 25 0,
    .ldF 60 25 8,
    .ldF 61 25 16,
    .bin .sub 62 45 59,
    .bin .sub 65 60 61,
    .immF 108 4607182418800017408,
    .immF 114 0,
    .sel .gt 68 65 114 108 114,
    .una .neg 73 65,
    .sel .gt 75 73 114 108 114,
    .bin .add 80 68 75,
    .immF 85 4611686018427387904,
    .bin .mul 83 80 85,
    .bin .sub 86 83 108,
    .immF 90 13844065254536904704,
    .bit .ge 15 45 90,
    .imm32 154 1,
    .and32 16 154 15,
    .immF 92 4620693217682128896,
    .bit .le 19 45 92,
    .and32 20 16 19,
    .immF 102 13848568854164275200,
    .bit .ge 23 47 102,
    .and32 24 20 23,
    .immF 104 4625196817309499392,
    .bit .le 27 47 104,
    .and32 28 24 27,
    .bit .ge 31 48 102,
    .and32 32 28 31,
    .bit .le 35 48 104,
    .and32 36 32 35,
    .bit .ge 39 49 102,
    .and32 40 36 39,
    .bit .le 43 49 104,
    .and32 44 40 43,
    .immF 106 13830554455654793216,
    .bit .ge 47 59 106,
    .and32 48 44 47,
    .bit .le 51 59 108,
    .and32 52 48 51,
    .bit .ge 55 60 114,
    .and32 56 52 55,
    .immF 116 4679239875398991872,
    .bit .le 59 60 116,
    .and32 60 56 59,
    .bit .ge 63 61 114,
    .and32 64 60 63,
    .bit .le 67 61 116,
    .and32 68 64 67,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 154 1,
    .imm32 152 0,
    .movF 194 212,
    .movF 195 211,
    .movF 196 210,
    .movF 197 209,
    .movF 198 208,
    .movF 199 207,
    .movF 200 206,
    .movF 201 205,
    .movF 202 204], .next⟩,
  ⟨some 3, true, [
    .and32 74 154 68,
    .bin .mul 204 202 86,
    .bin .mul 205 201 86,
    .bin .mul 206 200 86,
    .bin .mul 207 199 86,
    .bin .mul 208 198 86,
    .bin .mul 209 197 86,
    .bin .mul 210 196 86,
    .bin .mul 211 195 86,
    .bin .mul 212 194 86,
    .immF 177 13830554455654793216,
    .bit .ge 77 202 177,
    .and32 78 74 77,
    .immF 179 4607182418800017408,
    .bit .le 81 202 179,
    .and32 82 78 81,
    .bit .ge 85 201 177,
    .and32 86 82 85,
    .bit .le 89 201 179,
    .and32 90 86 89,
    .bit .ge 93 200 177,
    .and32 94 90 93,
    .bit .le 97 200 179,
    .and32 98 94 97,
    .bit .ge 101 199 177,
    .and32 102 98 101,
    .bit .le 105 199 179,
    .and32 106 102 105,
    .bit .ge 109 198 177,
    .and32 110 106 109,
    .bit .le 113 198 179,
    .and32 114 110 113,
    .bit .ge 117 197 177,
    .and32 118 114 117,
    .bit .le 121 197 179,
    .and32 122 118 121,
    .bit .ge 125 196 177,
    .and32 126 122 125,
    .bit .le 129 196 179,
    .and32 130 126 129,
    .bit .ge 133 195 177,
    .and32 134 130 133,
    .bit .le 137 195 179,
    .and32 138 134 137,
    .bit .ge 141 194 177,
    .and32 142 138 141,
    .bit .le 145 194 179,
    .and32 154 142 145,
    .add32 152 152 1,
    .setpR .lt 3 152 8,
    .movF 194 212,
    .movF 195 211,
    .movF 196 210,
    .movF 197 209,
    .movF 198 208,
    .movF 199 207,
    .movF 200 206,
    .movF 201 205,
    .movF 202 204,
    .movF 203 62], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 30 3,
    .madw 32 1 112 30,
    .cvta 34 4,
    .madw 36 1 4 34,
    .stF 32 0 45,
    .stF 32 8 203,
    .stF 32 16 47,
    .stF 32 24 48,
    .stF 32 32 49,
    .stF 32 40 204,
    .stF 32 48 205,
    .stF 32 56 206,
    .stF 32 64 207,
    .stF 32 72 208,
    .stF 32 80 209,
    .stF 32 88 210,
    .stF 32 96 211,
    .stF 32 104 212,
    .st32 36 0 154], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[0, 2, 3, 4, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 37, 38, 39, 40, 41, 42],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0, 14, 15, 16, 17, 18, 0, 0, 21, 22, 23, 24, 0, 26, 27, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0, 26, 0, 27, 0, 28, 0, 0, 29, 0, 30, 0, 31, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 0, 8, 0, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(202, (.val 5)), (86, (.val 27)), (201, (.val 6)), (200, (.val 7)), (199, (.val 8)), (198, (.val 9)), (197, (.val 10)), (196, (.val 11)), (195, (.val 12)), (194, (.val 13)), (62, (.val 17)), (45, (.val 0)), (47, (.val 2)), (48, (.val 3)), (49, (.val 4))], [(154, (.flg true 0)), (68, (.flg false 4227858687)), (152, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(45, (.val 0)), (203, (.val 1)), (47, (.val 2)), (48, (.val 3)), (49, (.val 4)), (204, (.val 5)), (205, (.val 6)), (206, (.val 7)), (207, (.val 8)), (208, (.val 9)), (209, (.val 10)), (210, (.val 11)), (211, (.val 12)), (212, (.val 13))], [(1, .env), (154, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 u0 x17 n0 y0 : ℝ)
    (ex17 : x17 = (s0 - u0))
    (en0 : n0 = s0)
    (ey0 : y0 = (n0 - x17))
    : y0 = u0 := by
  have h4 : y0 = u0 := by linear_combination ey0 + en0 - ex17
  exact h4

/-- inclusion margin recovered from the hit -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) - (n 1)) = (u 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 14 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 14) (g.valR s u 17) _ _ (Graph.row wf s u 0 17 (.bin .sub 0 14) rfl rfl) rfl rfl

theorem core1 (s5 s6 s7 s8 s9 s10 s11 s12 s13 u1 u2 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 : ℝ)
    (ex18 : x18 = (u1 - u2))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21a : x19 < x18 → x21 = x20)
    (ex21b : x18 ≤ x19 → x21 = x19)
    (ex22 : x22 = (-x18))
    (ex23a : x19 < x22 → x23 = x20)
    (ex23b : x22 ≤ x19 → x23 = x19)
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = (x26 - x20))
    (ex28 : x28 = (s5 * x27))
    (ex29 : x29 = (s6 * x27))
    (ex30 : x30 = (s7 * x27))
    (ex31 : x31 = (s8 * x27))
    (ex32 : x32 = (s9 * x27))
    (ex33 : x33 = (s10 * x27))
    (ex34 : x34 = (s11 * x27))
    (ex35 : x35 = (s12 * x27))
    (ex36 : x36 = (s13 * x27))
    (ey0 : y0 = (x28 - s5))
    (ey1 : y1 = (x29 - s6))
    (ey2 : y2 = (x30 - s7))
    (ey3 : y3 = (x31 - s8))
    (ey4 : y4 = (x32 - s9))
    (ey5 : y5 = (x33 - s10))
    (ey6 : y6 = (x34 - s11))
    (ey7 : y7 = (x35 - s12))
    (ey8 : y8 = (x36 - s13))
    (ey9 : y9 = (y0 * y0))
    (ey10 : y10 = (y1 * y1))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = (y2 * y2))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (y3 * y3))
    (ey15 : y15 = (y13 + y14))
    (ey16 : y16 = (y4 * y4))
    (ey17 : y17 = (y15 + y16))
    (ey18 : y18 = (y5 * y5))
    (ey19 : y19 = (y17 + y18))
    (ey20 : y20 = (y6 * y6))
    (ey21 : y21 = (y19 + y20))
    (ey22 : y22 = (y7 * y7))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (y8 * y8))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (u1 - u2))
    (ey27 : y27 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey28 : y28 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey29 : y29 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey30a : y26 < y28 → y30 = y29)
    (ey30b : y28 ≤ y26 → y30 = y28)
    (ey31a : y28 < y26 → y31 = y27)
    (ey31b : y26 ≤ y28 → y31 = y30)
    (ey32 : y32 = (y31 * y31))
    (ey33 : y33 = (y27 - y32))
    (ey34 : y34 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey35 : y35 = (y33 * y34))
    (ey36 : y36 = (s5 * s5))
    (ey37 : y37 = (s6 * s6))
    (ey38 : y38 = (y36 + y37))
    (ey39 : y39 = (s7 * s7))
    (ey40 : y40 = (y38 + y39))
    (ey41 : y41 = (s8 * s8))
    (ey42 : y42 = (y40 + y41))
    (ey43 : y43 = (s9 * s9))
    (ey44 : y44 = (y42 + y43))
    (ey45 : y45 = (s10 * s10))
    (ey46 : y46 = (y44 + y45))
    (ey47 : y47 = (s11 * s11))
    (ey48 : y48 = (y46 + y47))
    (ey49 : y49 = (s12 * s12))
    (ey50 : y50 = (y48 + y49))
    (ey51 : y51 = (s13 * s13))
    (ey52 : y52 = (y50 + y51))
    (ey53 : y53 = (y35 * y52))
    : y25 = y53 := by
  rcases lt_or_ge y28 y26 with c0 | c0
  · rcases lt_or_ge x19 x22 with c1 | c1
    · have h22 : x22 = -u1 + u2 := by linear_combination ex22 - ex18
      have h23 : (0:ℝ) < -u1 + u2 := by linear_combination c1 - ex19 + h22
      have h24 : (0:ℝ) < u1 - u2 := by linear_combination c0 - ey28 + ey26
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h23 + 1/2*h24)).elim
    · rcases lt_or_ge x19 x18 with c2 | c2
      · have h25 : x21 = 1 := by linear_combination (ex21a c2) + ex20
        have h26 : x23 = 0 := by linear_combination (ex23b c1) + ex19
        have h27 : x24 = 1 := by linear_combination ex24 + h25 + h26
        have h28 : x26 = 2 := by linear_combination ex26 + (x25)*h27 + (1)*ex25
        have h29 : x27 = 1 := by linear_combination ex27 + h28 - ex20
        have h30 : x28 = s5 := by linear_combination ex28 + (s5)*h29
        have h31 : x29 = s6 := by linear_combination ex29 + (s6)*h29
        have h32 : x30 = s7 := by linear_combination ex30 + (s7)*h29
        have h33 : x31 = s8 := by linear_combination ex31 + (s8)*h29
        have h34 : x32 = s9 := by linear_combination ex32 + (s9)*h29
        have h35 : x33 = s10 := by linear_combination ex33 + (s10)*h29
        have h36 : x34 = s11 := by linear_combination ex34 + (s11)*h29
        have h37 : x35 = s12 := by linear_combination ex35 + (s12)*h29
        have h38 : x36 = s13 := by linear_combination ex36 + (s13)*h29
        have h39 : y0 = 0 := by linear_combination ey0 + h30
        have h40 : y1 = 0 := by linear_combination ey1 + h31
        have h41 : y2 = 0 := by linear_combination ey2 + h32
        have h42 : y3 = 0 := by linear_combination ey3 + h33
        have h43 : y4 = 0 := by linear_combination ey4 + h34
        have h44 : y5 = 0 := by linear_combination ey5 + h35
        have h45 : y6 = 0 := by linear_combination ey6 + h36
        have h46 : y7 = 0 := by linear_combination ey7 + h37
        have h47 : y8 = 0 := by linear_combination ey8 + h38
        have h48 : y9 = 0 := by linear_combination ey9 + (y0)*h39 + (0)*h39
        have h49 : y10 = 0 := by linear_combination ey10 + (y1)*h40 + (0)*h40
        have h50 : y11 = 0 := by linear_combination ey11 + h48 + h49
        have h51 : y12 = 0 := by linear_combination ey12 + (y2)*h41 + (0)*h41
        have h52 : y13 = 0 := by linear_combination ey13 + h50 + h51
        have h53 : y14 = 0 := by linear_combination ey14 + (y3)*h42 + (0)*h42
        have h54 : y15 = 0 := by linear_combination ey15 + h52 + h53
        have h55 : y16 = 0 := by linear_combination ey16 + (y4)*h43 + (0)*h43
        have h56 : y17 = 0 := by linear_combination ey17 + h54 + h55
        have h57 : y18 = 0 := by linear_combination ey18 + (y5)*h44 + (0)*h44
        have h58 : y19 = 0 := by linear_combination ey19 + h56 + h57
        have h59 : y20 = 0 := by linear_combination ey20 + (y6)*h45 + (0)*h45
        have h60 : y21 = 0 := by linear_combination ey21 + h58 + h59
        have h61 : y22 = 0 := by linear_combination ey22 + (y7)*h46 + (0)*h46
        have h62 : y23 = 0 := by linear_combination ey23 + h60 + h61
        have h63 : y24 = 0 := by linear_combination ey24 + (y8)*h47 + (0)*h47
        have h64 : y25 = 0 := by linear_combination ey25 + h62 + h63
        have h65 : y31 = 1 := by linear_combination (ey31a c0) + ey27
        have h66 : y32 = 1 := by linear_combination ey32 + (y31)*h65 + (1)*h65
        have h67 : y33 = 0 := by linear_combination ey33 + ey27 - h66
        have h68 : y35 = 0 := by linear_combination ey35 + (y34)*h67 + (0)*ey34
        have h69 : y38 = s5^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey38 + ey36 + ey37
        have h70 : y40 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey40 + h69 + ey39
        have h71 : y42 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) := by linear_combination ey42 + h70 + ey41
        have h72 : y44 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey44 + h71 + ey43
        have h73 : y46 = s10^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey46 + h72 + ey45
        have h74 : y48 = s10^(2:ℕ) + s11^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey48 + h73 + ey47
        have h75 : y50 = s10^(2:ℕ) + s11^(2:ℕ) + s12^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey50 + h74 + ey49
        have h76 : y52 = s10^(2:ℕ) + s11^(2:ℕ) + s12^(2:ℕ) + s13^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey52 + h75 + ey51
        have h77 : y53 = 0 := by linear_combination ey53 + (y52)*h68 + (0)*h76
        have h78 : y25 = y53 := by linear_combination h64 - h77
        exact h78
      · have h22 : (0:ℝ) ≤ -u1 + u2 := by linear_combination c2 - ex18 + ex19
        have h25 : (0:ℝ) < u1 - u2 := by linear_combination c0 - ey28 + ey26
        exact (lt_irrefl (0:ℝ) (by linear_combination h22 + h25)).elim
  · rcases lt_or_ge y26 y28 with c1 | c1
    · rcases lt_or_ge x19 x22 with c2 | c2
      · rcases lt_or_ge x19 x18 with c3 | c3
        · have h22 : (0:ℝ) < u1 - u2 := by linear_combination c3 - ex19 + ex18
          have h23 : x22 = -u1 + u2 := by linear_combination ex22 - ex18
          have h24 : (0:ℝ) < -u1 + u2 := by linear_combination c2 - ex19 + h23
          exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h22 + 1/2*h24)).elim
        · have h25 : x21 = 0 := by linear_combination (ex21b c3) + ex19
          have h26 : x23 = 1 := by linear_combination (ex23a c2) + ex20
          have h27 : x24 = 1 := by linear_combination ex24 + h25 + h26
          have h28 : x26 = 2 := by linear_combination ex26 + (x25)*h27 + (1)*ex25
          have h29 : x27 = 1 := by linear_combination ex27 + h28 - ex20
          have h30 : x28 = s5 := by linear_combination ex28 + (s5)*h29
          have h31 : x29 = s6 := by linear_combination ex29 + (s6)*h29
          have h32 : x30 = s7 := by linear_combination ex30 + (s7)*h29
          have h33 : x31 = s8 := by linear_combination ex31 + (s8)*h29
          have h34 : x32 = s9 := by linear_combination ex32 + (s9)*h29
          have h35 : x33 = s10 := by linear_combination ex33 + (s10)*h29
          have h36 : x34 = s11 := by linear_combination ex34 + (s11)*h29
          have h37 : x35 = s12 := by linear_combination ex35 + (s12)*h29
          have h38 : x36 = s13 := by linear_combination ex36 + (s13)*h29
          have h39 : y0 = 0 := by linear_combination ey0 + h30
          have h40 : y1 = 0 := by linear_combination ey1 + h31
          have h41 : y2 = 0 := by linear_combination ey2 + h32
          have h42 : y3 = 0 := by linear_combination ey3 + h33
          have h43 : y4 = 0 := by linear_combination ey4 + h34
          have h44 : y5 = 0 := by linear_combination ey5 + h35
          have h45 : y6 = 0 := by linear_combination ey6 + h36
          have h46 : y7 = 0 := by linear_combination ey7 + h37
          have h47 : y8 = 0 := by linear_combination ey8 + h38
          have h48 : y9 = 0 := by linear_combination ey9 + (y0)*h39 + (0)*h39
          have h49 : y10 = 0 := by linear_combination ey10 + (y1)*h40 + (0)*h40
          have h50 : y11 = 0 := by linear_combination ey11 + h48 + h49
          have h51 : y12 = 0 := by linear_combination ey12 + (y2)*h41 + (0)*h41
          have h52 : y13 = 0 := by linear_combination ey13 + h50 + h51
          have h53 : y14 = 0 := by linear_combination ey14 + (y3)*h42 + (0)*h42
          have h54 : y15 = 0 := by linear_combination ey15 + h52 + h53
          have h55 : y16 = 0 := by linear_combination ey16 + (y4)*h43 + (0)*h43
          have h56 : y17 = 0 := by linear_combination ey17 + h54 + h55
          have h57 : y18 = 0 := by linear_combination ey18 + (y5)*h44 + (0)*h44
          have h58 : y19 = 0 := by linear_combination ey19 + h56 + h57
          have h59 : y20 = 0 := by linear_combination ey20 + (y6)*h45 + (0)*h45
          have h60 : y21 = 0 := by linear_combination ey21 + h58 + h59
          have h61 : y22 = 0 := by linear_combination ey22 + (y7)*h46 + (0)*h46
          have h62 : y23 = 0 := by linear_combination ey23 + h60 + h61
          have h63 : y24 = 0 := by linear_combination ey24 + (y8)*h47 + (0)*h47
          have h64 : y25 = 0 := by linear_combination ey25 + h62 + h63
          have h65 : y30 = -1 := by linear_combination (ey30a c1) + ey29
          have h66 : y31 = -1 := by linear_combination (ey31b c0) + h65
          have h67 : y32 = 1 := by linear_combination ey32 + (y31)*h66 + (-1)*h66
          have h68 : y33 = 0 := by linear_combination ey33 + ey27 - h67
          have h69 : y35 = 0 := by linear_combination ey35 + (y34)*h68 + (0)*ey34
          have h70 : y38 = s5^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey38 + ey36 + ey37
          have h71 : y40 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey40 + h70 + ey39
          have h72 : y42 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) := by linear_combination ey42 + h71 + ey41
          have h73 : y44 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey44 + h72 + ey43
          have h74 : y46 = s10^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey46 + h73 + ey45
          have h75 : y48 = s10^(2:ℕ) + s11^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey48 + h74 + ey47
          have h76 : y50 = s10^(2:ℕ) + s11^(2:ℕ) + s12^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey50 + h75 + ey49
          have h77 : y52 = s10^(2:ℕ) + s11^(2:ℕ) + s12^(2:ℕ) + s13^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey52 + h76 + ey51
          have h78 : y53 = 0 := by linear_combination ey53 + (y52)*h69 + (0)*h77
          have h79 : y25 = y53 := by linear_combination h64 - h78
          exact h79
      · have h22 : x22 = -u1 + u2 := by linear_combination ex22 - ex18
        have h23 : (0:ℝ) ≤ u1 - u2 := by linear_combination c2 - h22 + ex19
        have h25 : (0:ℝ) < -u1 + u2 := by linear_combination c1 - ey26 + ey28
        exact (lt_irrefl (0:ℝ) (by linear_combination h23 + h25)).elim
    · rcases lt_or_ge x19 x22 with c2 | c2
      · have h22 : x22 = -u1 + u2 := by linear_combination ex22 - ex18
        have h23 : (0:ℝ) < -u1 + u2 := by linear_combination c2 - ex19 + h22
        have h25 : (0:ℝ) ≤ u1 - u2 := by linear_combination c1 - ey28 + ey26
        exact (lt_irrefl (0:ℝ) (by linear_combination h23 + h25)).elim
      · rcases lt_or_ge x19 x18 with c3 | c3
        · have h22 : (0:ℝ) < u1 - u2 := by linear_combination c3 - ex19 + ex18
          have h25 : (0:ℝ) ≤ -u1 + u2 := by linear_combination c0 - ey26 + ey28
          exact (lt_irrefl (0:ℝ) (by linear_combination h22 + h25)).elim
        · have h25 : x21 = 0 := by linear_combination (ex21b c3) + ex19
          have h26 : x23 = 0 := by linear_combination (ex23b c2) + ex19
          have h27 : x24 = 0 := by linear_combination ex24 + h25 + h26
          have h28 : x26 = 0 := by linear_combination ex26 + (x25)*h27 + (0)*ex25
          have h29 : x27 = -1 := by linear_combination ex27 + h28 - ex20
          have h30 : x28 = -s5 := by linear_combination ex28 + (s5)*h29
          have h31 : x29 = -s6 := by linear_combination ex29 + (s6)*h29
          have h32 : x30 = -s7 := by linear_combination ex30 + (s7)*h29
          have h33 : x31 = -s8 := by linear_combination ex31 + (s8)*h29
          have h34 : x32 = -s9 := by linear_combination ex32 + (s9)*h29
          have h35 : x33 = -s10 := by linear_combination ex33 + (s10)*h29
          have h36 : x34 = -s11 := by linear_combination ex34 + (s11)*h29
          have h37 : x35 = -s12 := by linear_combination ex35 + (s12)*h29
          have h38 : x36 = -s13 := by linear_combination ex36 + (s13)*h29
          have h39 : y0 = -2*s5 := by linear_combination ey0 + h30
          have h40 : y1 = -2*s6 := by linear_combination ey1 + h31
          have h41 : y2 = -2*s7 := by linear_combination ey2 + h32
          have h42 : y3 = -2*s8 := by linear_combination ey3 + h33
          have h43 : y4 = -2*s9 := by linear_combination ey4 + h34
          have h44 : y5 = -2*s10 := by linear_combination ey5 + h35
          have h45 : y6 = -2*s11 := by linear_combination ey6 + h36
          have h46 : y7 = -2*s12 := by linear_combination ey7 + h37
          have h47 : y8 = -2*s13 := by linear_combination ey8 + h38
          have h48 : y9 = 4*s5^(2:ℕ) := by linear_combination ey9 + (y0)*h39 + (-2*s5)*h39
          have h49 : y10 = 4*s6^(2:ℕ) := by linear_combination ey10 + (y1)*h40 + (-2*s6)*h40
          have h50 : y11 = 4*s5^(2:ℕ) + 4*s6^(2:ℕ) := by linear_combination ey11 + h48 + h49
          have h51 : y12 = 4*s7^(2:ℕ) := by linear_combination ey12 + (y2)*h41 + (-2*s7)*h41
          have h52 : y13 = 4*s5^(2:ℕ) + 4*s6^(2:ℕ) + 4*s7^(2:ℕ) := by linear_combination ey13 + h50 + h51
          have h53 : y14 = 4*s8^(2:ℕ) := by linear_combination ey14 + (y3)*h42 + (-2*s8)*h42
          have h54 : y15 = 4*s5^(2:ℕ) + 4*s6^(2:ℕ) + 4*s7^(2:ℕ) + 4*s8^(2:ℕ) := by linear_combination ey15 + h52 + h53
          have h55 : y16 = 4*s9^(2:ℕ) := by linear_combination ey16 + (y4)*h43 + (-2*s9)*h43
          have h56 : y17 = 4*s5^(2:ℕ) + 4*s6^(2:ℕ) + 4*s7^(2:ℕ) + 4*s8^(2:ℕ) + 4*s9^(2:ℕ) := by linear_combination ey17 + h54 + h55
          have h57 : y18 = 4*s10^(2:ℕ) := by linear_combination ey18 + (y5)*h44 + (-2*s10)*h44
          have h58 : y19 = 4*s10^(2:ℕ) + 4*s5^(2:ℕ) + 4*s6^(2:ℕ) + 4*s7^(2:ℕ) + 4*s8^(2:ℕ) + 4*s9^(2:ℕ) := by linear_combination ey19 + h56 + h57
          have h59 : y20 = 4*s11^(2:ℕ) := by linear_combination ey20 + (y6)*h45 + (-2*s11)*h45
          have h60 : y21 = 4*s10^(2:ℕ) + 4*s11^(2:ℕ) + 4*s5^(2:ℕ) + 4*s6^(2:ℕ) + 4*s7^(2:ℕ) + 4*s8^(2:ℕ) + 4*s9^(2:ℕ) := by linear_combination ey21 + h58 + h59
          have h61 : y22 = 4*s12^(2:ℕ) := by linear_combination ey22 + (y7)*h46 + (-2*s12)*h46
          have h62 : y23 = 4*s10^(2:ℕ) + 4*s11^(2:ℕ) + 4*s12^(2:ℕ) + 4*s5^(2:ℕ) + 4*s6^(2:ℕ) + 4*s7^(2:ℕ) + 4*s8^(2:ℕ) + 4*s9^(2:ℕ) := by linear_combination ey23 + h60 + h61
          have h63 : y24 = 4*s13^(2:ℕ) := by linear_combination ey24 + (y8)*h47 + (-2*s13)*h47
          have h64 : y38 = s5^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey38 + ey36 + ey37
          have h65 : y40 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey40 + h64 + ey39
          have h66 : y42 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) := by linear_combination ey42 + h65 + ey41
          have h67 : y44 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey44 + h66 + ey43
          have h68 : y46 = s10^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey46 + h67 + ey45
          have h69 : y48 = s10^(2:ℕ) + s11^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey48 + h68 + ey47
          have h70 : y50 = s10^(2:ℕ) + s11^(2:ℕ) + s12^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey50 + h69 + ey49
          have h71 : y52 = s10^(2:ℕ) + s11^(2:ℕ) + s12^(2:ℕ) + s13^(2:ℕ) + s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey52 + h70 + ey51
          have h72 : y25 = 4*s10^(2:ℕ) + 4*s11^(2:ℕ) + 4*s12^(2:ℕ) + 4*s13^(2:ℕ) + 4*s5^(2:ℕ) + 4*s6^(2:ℕ) + 4*s7^(2:ℕ) + 4*s8^(2:ℕ) + 4*s9^(2:ℕ) := by linear_combination ey25 + h62 + h63
          have h73 : y30 = 0 := by linear_combination (ey30b c1) + ey28
          have h74 : y31 = 0 := by linear_combination (ey31b c0) + h73
          have h75 : y32 = 0 := by linear_combination ey32 + (y31)*h74 + (0)*h74
          have h76 : y33 = 1 := by linear_combination ey33 + ey27 - h75
          have h77 : y35 = 4 := by linear_combination ey35 + (y34)*h76 + (1)*ey34
          have h78 : y53 = 4*s10^(2:ℕ) + 4*s11^(2:ℕ) + 4*s12^(2:ℕ) + 4*s13^(2:ℕ) + 4*s5^(2:ℕ) + 4*s6^(2:ℕ) + 4*s7^(2:ℕ) + 4*s8^(2:ℕ) + 4*s9^(2:ℕ) := by linear_combination ey53 + (y52)*h77 + (4)*h71
          have h79 : y25 = y53 := by linear_combination h72 - h78
          exact h79

/-- squared frame change for matching first geoms -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((((((((((n 5) - (s 5)) * ((n 5) - (s 5))) + (((n 6) - (s 6)) * ((n 6) - (s 6)))) + (((n 7) - (s 7)) * ((n 7) - (s 7)))) + (((n 8) - (s 8)) * ((n 8) - (s 8)))) + (((n 9) - (s 9)) * ((n 9) - (s 9)))) + (((n 10) - (s 10)) * ((n 10) - (s 10)))) + (((n 11) - (s 11)) * ((n 11) - (s 11)))) + (((n 12) - (s 12)) * ((n 12) - (s 12)))) + (((n 13) - (s 13)) * ((n 13) - (s 13)))) = ((((1:ℝ) - ((if (0:ℝ) < ((u 1) - (u 2)) then (1:ℝ) else (if ((u 1) - (u 2)) < (0:ℝ) then (-1:ℝ) else (0:ℝ))) * (if (0:ℝ) < ((u 1) - (u 2)) then (1:ℝ) else (if ((u 1) - (u 2)) < (0:ℝ) then (-1:ℝ) else (0:ℝ))))) * (4:ℝ)) * ((((((((((s 5) * (s 5)) + ((s 6) * (s 6))) + ((s 7) * (s 7))) + ((s 8) * (s 8))) + ((s 9) * (s 9))) + ((s 10) * (s 10))) + ((s 11) * (s 11))) + ((s 12) * (s 12))) + ((s 13) * (s 13))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 12 rfl), ← (Graph.state wf s u 13 rfl), ← (Graph.input wf s u 1 15 rfl rfl), ← (Graph.input wf s u 2 16 rfl rfl)]
  exact core1 (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (1:ℝ) (0:ℝ) (-1:ℝ) (if ((g.valR s u 15) - (g.valR s u 16)) < (0:ℝ) then (-1:ℝ) else (0:ℝ)) (if (0:ℝ) < ((g.valR s u 15) - (g.valR s u 16)) then (1:ℝ) else (if ((g.valR s u 15) - (g.valR s u 16)) < (0:ℝ) then (-1:ℝ) else (0:ℝ))) _ _ (4:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 1 18 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 2 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 20 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 22 (.una .neg 18) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 8 25 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 10 27 (.bin .sub 26 20) rfl rfl) (Graph.row wf s u 11 28 (.bin .mul 5 27) rfl rfl) (Graph.row wf s u 12 29 (.bin .mul 6 27) rfl rfl) (Graph.row wf s u 13 30 (.bin .mul 7 27) rfl rfl) (Graph.row wf s u 14 31 (.bin .mul 8 27) rfl rfl) (Graph.row wf s u 15 32 (.bin .mul 9 27) rfl rfl) (Graph.row wf s u 16 33 (.bin .mul 10 27) rfl rfl) (Graph.row wf s u 17 34 (.bin .mul 11 27) rfl rfl) (Graph.row wf s u 18 35 (.bin .mul 12 27) rfl rfl) (Graph.row wf s u 19 36 (.bin .mul 13 27) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s5 s6 s7 u1 u2 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex18 : x18 = (u1 - u2))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21a : x19 < x18 → x21 = x20)
    (ex21b : x18 ≤ x19 → x21 = x19)
    (ex22 : x22 = (-x18))
    (ex23a : x19 < x22 → x23 = x20)
    (ex23b : x22 ≤ x19 → x23 = x19)
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = (x26 - x20))
    (ex28 : x28 = (s5 * x27))
    (ex29 : x29 = (s6 * x27))
    (ex30 : x30 = (s7 * x27))
    (ey0 : y0 = (x28 * x28))
    (ey1 : y1 = (x29 * x29))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x30 * x30))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s5 * s5))
    (ey6 : y6 = (s6 * s6))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s7 * s7))
    (ey9 : y9 = (y7 + y8))
    : y4 = y9 := by
  rcases lt_or_ge x19 x22 with c0 | c0
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h10 : (0:ℝ) < u1 - u2 := by linear_combination c1 - ex19 + ex18
      have h11 : x22 = -u1 + u2 := by linear_combination ex22 - ex18
      have h12 : (0:ℝ) < -u1 + u2 := by linear_combination c0 - ex19 + h11
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h10 + 1/2*h12)).elim
    · have h13 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h14 : x23 = 1 := by linear_combination (ex23a c0) + ex20
      have h15 : x24 = 1 := by linear_combination ex24 + h13 + h14
      have h16 : x26 = 2 := by linear_combination ex26 + (x25)*h15 + (1)*ex25
      have h17 : x27 = 1 := by linear_combination ex27 + h16 - ex20
      have h18 : x28 = s5 := by linear_combination ex28 + (s5)*h17
      have h19 : x29 = s6 := by linear_combination ex29 + (s6)*h17
      have h20 : x30 = s7 := by linear_combination ex30 + (s7)*h17
      have h21 : y0 = s5^(2:ℕ) := by linear_combination ey0 + (x28)*h18 + (s5)*h18
      have h22 : y1 = s6^(2:ℕ) := by linear_combination ey1 + (x29)*h19 + (s6)*h19
      have h23 : y2 = s5^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey2 + h21 + h22
      have h24 : y3 = s7^(2:ℕ) := by linear_combination ey3 + (x30)*h20 + (s7)*h20
      have h25 : y4 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey4 + h23 + h24
      have h26 : y7 = s5^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
      have h27 : y9 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey9 + h26 + ey8
      have h28 : y4 = y9 := by linear_combination h25 - h27
      exact h28
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h13 : x21 = 1 := by linear_combination (ex21a c1) + ex20
      have h14 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h15 : x24 = 1 := by linear_combination ex24 + h13 + h14
      have h16 : x26 = 2 := by linear_combination ex26 + (x25)*h15 + (1)*ex25
      have h17 : x27 = 1 := by linear_combination ex27 + h16 - ex20
      have h18 : x28 = s5 := by linear_combination ex28 + (s5)*h17
      have h19 : x29 = s6 := by linear_combination ex29 + (s6)*h17
      have h20 : x30 = s7 := by linear_combination ex30 + (s7)*h17
      have h21 : y0 = s5^(2:ℕ) := by linear_combination ey0 + (x28)*h18 + (s5)*h18
      have h22 : y1 = s6^(2:ℕ) := by linear_combination ey1 + (x29)*h19 + (s6)*h19
      have h23 : y2 = s5^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey2 + h21 + h22
      have h24 : y3 = s7^(2:ℕ) := by linear_combination ey3 + (x30)*h20 + (s7)*h20
      have h25 : y4 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey4 + h23 + h24
      have h26 : y7 = s5^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
      have h27 : y9 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey9 + h26 + ey8
      have h28 : y4 = y9 := by linear_combination h25 - h27
      exact h28
    · have h13 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h14 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h15 : x24 = 0 := by linear_combination ex24 + h13 + h14
      have h16 : x26 = 0 := by linear_combination ex26 + (x25)*h15 + (0)*ex25
      have h17 : x27 = -1 := by linear_combination ex27 + h16 - ex20
      have h18 : x28 = -s5 := by linear_combination ex28 + (s5)*h17
      have h19 : x29 = -s6 := by linear_combination ex29 + (s6)*h17
      have h20 : x30 = -s7 := by linear_combination ex30 + (s7)*h17
      have h21 : y0 = s5^(2:ℕ) := by linear_combination ey0 + (x28)*h18 + (-s5)*h18
      have h22 : y1 = s6^(2:ℕ) := by linear_combination ey1 + (x29)*h19 + (-s6)*h19
      have h23 : y2 = s5^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey2 + h21 + h22
      have h24 : y3 = s7^(2:ℕ) := by linear_combination ey3 + (x30)*h20 + (-s7)*h20
      have h25 : y4 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey4 + h23 + h24
      have h26 : y7 = s5^(2:ℕ) + s6^(2:ℕ) := by linear_combination ey7 + ey5 + ey6
      have h27 : y9 = s5^(2:ℕ) + s6^(2:ℕ) + s7^(2:ℕ) := by linear_combination ey9 + h26 + ey8
      have h28 : y4 = y9 := by linear_combination h25 - h27
      exact h28

/-- frame row inner product 0 and 0 -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((((n 5) * (n 5)) + ((n 6) * (n 6))) + ((n 7) * (n 7))) = ((((s 5) * (s 5)) + ((s 6) * (s 6))) + ((s 7) * (s 7)))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 7 rfl)]
  exact core2 (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 1 18 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 2 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 20 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 22 (.una .neg 18) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 8 25 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 10 27 (.bin .sub 26 20) rfl rfl) (Graph.row wf s u 11 28 (.bin .mul 5 27) rfl rfl) (Graph.row wf s u 12 29 (.bin .mul 6 27) rfl rfl) (Graph.row wf s u 13 30 (.bin .mul 7 27) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s5 s6 s7 s8 s9 s10 u1 u2 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex18 : x18 = (u1 - u2))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21a : x19 < x18 → x21 = x20)
    (ex21b : x18 ≤ x19 → x21 = x19)
    (ex22 : x22 = (-x18))
    (ex23a : x19 < x22 → x23 = x20)
    (ex23b : x22 ≤ x19 → x23 = x19)
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = (x26 - x20))
    (ex28 : x28 = (s5 * x27))
    (ex29 : x29 = (s6 * x27))
    (ex30 : x30 = (s7 * x27))
    (ex31 : x31 = (s8 * x27))
    (ex32 : x32 = (s9 * x27))
    (ex33 : x33 = (s10 * x27))
    (ey0 : y0 = (x28 * x31))
    (ey1 : y1 = (x29 * x32))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x30 * x33))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s5 * s8))
    (ey6 : y6 = (s6 * s9))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s7 * s10))
    (ey9 : y9 = (y7 + y8))
    : y4 = y9 := by
  rcases lt_or_ge x19 x22 with c0 | c0
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h16 : (0:ℝ) < u1 - u2 := by linear_combination c1 - ex19 + ex18
      have h17 : x22 = -u1 + u2 := by linear_combination ex22 - ex18
      have h18 : (0:ℝ) < -u1 + u2 := by linear_combination c0 - ex19 + h17
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h16 + 1/2*h18)).elim
    · have h19 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h20 : x23 = 1 := by linear_combination (ex23a c0) + ex20
      have h21 : x24 = 1 := by linear_combination ex24 + h19 + h20
      have h22 : x26 = 2 := by linear_combination ex26 + (x25)*h21 + (1)*ex25
      have h23 : x27 = 1 := by linear_combination ex27 + h22 - ex20
      have h24 : x28 = s5 := by linear_combination ex28 + (s5)*h23
      have h25 : x29 = s6 := by linear_combination ex29 + (s6)*h23
      have h26 : x30 = s7 := by linear_combination ex30 + (s7)*h23
      have h27 : x31 = s8 := by linear_combination ex31 + (s8)*h23
      have h28 : x32 = s9 := by linear_combination ex32 + (s9)*h23
      have h29 : x33 = s10 := by linear_combination ex33 + (s10)*h23
      have h30 : y0 = s5*s8 := by linear_combination ey0 + (x31)*h24 + (s5)*h27
      have h31 : y1 = s6*s9 := by linear_combination ey1 + (x32)*h25 + (s6)*h28
      have h32 : y2 = s5*s8 + s6*s9 := by linear_combination ey2 + h30 + h31
      have h33 : y3 = s10*s7 := by linear_combination ey3 + (x33)*h26 + (s7)*h29
      have h34 : y4 = s10*s7 + s5*s8 + s6*s9 := by linear_combination ey4 + h32 + h33
      have h35 : y7 = s5*s8 + s6*s9 := by linear_combination ey7 + ey5 + ey6
      have h36 : y9 = s10*s7 + s5*s8 + s6*s9 := by linear_combination ey9 + h35 + ey8
      have h37 : y4 = y9 := by linear_combination h34 - h36
      exact h37
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h19 : x21 = 1 := by linear_combination (ex21a c1) + ex20
      have h20 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h21 : x24 = 1 := by linear_combination ex24 + h19 + h20
      have h22 : x26 = 2 := by linear_combination ex26 + (x25)*h21 + (1)*ex25
      have h23 : x27 = 1 := by linear_combination ex27 + h22 - ex20
      have h24 : x28 = s5 := by linear_combination ex28 + (s5)*h23
      have h25 : x29 = s6 := by linear_combination ex29 + (s6)*h23
      have h26 : x30 = s7 := by linear_combination ex30 + (s7)*h23
      have h27 : x31 = s8 := by linear_combination ex31 + (s8)*h23
      have h28 : x32 = s9 := by linear_combination ex32 + (s9)*h23
      have h29 : x33 = s10 := by linear_combination ex33 + (s10)*h23
      have h30 : y0 = s5*s8 := by linear_combination ey0 + (x31)*h24 + (s5)*h27
      have h31 : y1 = s6*s9 := by linear_combination ey1 + (x32)*h25 + (s6)*h28
      have h32 : y2 = s5*s8 + s6*s9 := by linear_combination ey2 + h30 + h31
      have h33 : y3 = s10*s7 := by linear_combination ey3 + (x33)*h26 + (s7)*h29
      have h34 : y4 = s10*s7 + s5*s8 + s6*s9 := by linear_combination ey4 + h32 + h33
      have h35 : y7 = s5*s8 + s6*s9 := by linear_combination ey7 + ey5 + ey6
      have h36 : y9 = s10*s7 + s5*s8 + s6*s9 := by linear_combination ey9 + h35 + ey8
      have h37 : y4 = y9 := by linear_combination h34 - h36
      exact h37
    · have h19 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h20 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h21 : x24 = 0 := by linear_combination ex24 + h19 + h20
      have h22 : x26 = 0 := by linear_combination ex26 + (x25)*h21 + (0)*ex25
      have h23 : x27 = -1 := by linear_combination ex27 + h22 - ex20
      have h24 : x28 = -s5 := by linear_combination ex28 + (s5)*h23
      have h25 : x29 = -s6 := by linear_combination ex29 + (s6)*h23
      have h26 : x30 = -s7 := by linear_combination ex30 + (s7)*h23
      have h27 : x31 = -s8 := by linear_combination ex31 + (s8)*h23
      have h28 : x32 = -s9 := by linear_combination ex32 + (s9)*h23
      have h29 : x33 = -s10 := by linear_combination ex33 + (s10)*h23
      have h30 : y0 = s5*s8 := by linear_combination ey0 + (x31)*h24 + (-s5)*h27
      have h31 : y1 = s6*s9 := by linear_combination ey1 + (x32)*h25 + (-s6)*h28
      have h32 : y2 = s5*s8 + s6*s9 := by linear_combination ey2 + h30 + h31
      have h33 : y3 = s10*s7 := by linear_combination ey3 + (x33)*h26 + (-s7)*h29
      have h34 : y4 = s10*s7 + s5*s8 + s6*s9 := by linear_combination ey4 + h32 + h33
      have h35 : y7 = s5*s8 + s6*s9 := by linear_combination ey7 + ey5 + ey6
      have h36 : y9 = s10*s7 + s5*s8 + s6*s9 := by linear_combination ey9 + h35 + ey8
      have h37 : y4 = y9 := by linear_combination h34 - h36
      exact h37

/-- frame row inner product 1 and 0 -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((((n 5) * (n 8)) + ((n 6) * (n 9))) + ((n 7) * (n 10))) = ((((s 5) * (s 8)) + ((s 6) * (s 9))) + ((s 7) * (s 10)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 10 rfl)]
  exact core3 (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 1 18 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 2 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 20 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 22 (.una .neg 18) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 8 25 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 10 27 (.bin .sub 26 20) rfl rfl) (Graph.row wf s u 11 28 (.bin .mul 5 27) rfl rfl) (Graph.row wf s u 12 29 (.bin .mul 6 27) rfl rfl) (Graph.row wf s u 13 30 (.bin .mul 7 27) rfl rfl) (Graph.row wf s u 14 31 (.bin .mul 8 27) rfl rfl) (Graph.row wf s u 15 32 (.bin .mul 9 27) rfl rfl) (Graph.row wf s u 16 33 (.bin .mul 10 27) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s8 s9 s10 u1 u2 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 x32 x33 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex18 : x18 = (u1 - u2))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21a : x19 < x18 → x21 = x20)
    (ex21b : x18 ≤ x19 → x21 = x19)
    (ex22 : x22 = (-x18))
    (ex23a : x19 < x22 → x23 = x20)
    (ex23b : x22 ≤ x19 → x23 = x19)
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = (x26 - x20))
    (ex31 : x31 = (s8 * x27))
    (ex32 : x32 = (s9 * x27))
    (ex33 : x33 = (s10 * x27))
    (ey0 : y0 = (x31 * x31))
    (ey1 : y1 = (x32 * x32))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x33 * x33))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s8 * s8))
    (ey6 : y6 = (s9 * s9))
    (ey7 : y7 = (s10 * s10))
    (ey8 : y8 = (y5 + y6))
    (ey9 : y9 = (y7 + y8))
    : y4 = y9 := by
  rcases lt_or_ge x19 x22 with c0 | c0
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h10 : (0:ℝ) < u1 - u2 := by linear_combination c1 - ex19 + ex18
      have h11 : x22 = -u1 + u2 := by linear_combination ex22 - ex18
      have h12 : (0:ℝ) < -u1 + u2 := by linear_combination c0 - ex19 + h11
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h10 + 1/2*h12)).elim
    · have h13 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h14 : x23 = 1 := by linear_combination (ex23a c0) + ex20
      have h15 : x24 = 1 := by linear_combination ex24 + h13 + h14
      have h16 : x26 = 2 := by linear_combination ex26 + (x25)*h15 + (1)*ex25
      have h17 : x27 = 1 := by linear_combination ex27 + h16 - ex20
      have h18 : x31 = s8 := by linear_combination ex31 + (s8)*h17
      have h19 : x32 = s9 := by linear_combination ex32 + (s9)*h17
      have h20 : x33 = s10 := by linear_combination ex33 + (s10)*h17
      have h21 : y0 = s8^(2:ℕ) := by linear_combination ey0 + (x31)*h18 + (s8)*h18
      have h22 : y1 = s9^(2:ℕ) := by linear_combination ey1 + (x32)*h19 + (s9)*h19
      have h23 : y2 = s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey2 + h21 + h22
      have h24 : y3 = s10^(2:ℕ) := by linear_combination ey3 + (x33)*h20 + (s10)*h20
      have h25 : y4 = s10^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey4 + h23 + h24
      have h26 : y8 = s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey8 + ey5 + ey6
      have h27 : y9 = s10^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey9 + ey7 + h26
      have h28 : y4 = y9 := by linear_combination h25 - h27
      exact h28
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h13 : x21 = 1 := by linear_combination (ex21a c1) + ex20
      have h14 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h15 : x24 = 1 := by linear_combination ex24 + h13 + h14
      have h16 : x26 = 2 := by linear_combination ex26 + (x25)*h15 + (1)*ex25
      have h17 : x27 = 1 := by linear_combination ex27 + h16 - ex20
      have h18 : x31 = s8 := by linear_combination ex31 + (s8)*h17
      have h19 : x32 = s9 := by linear_combination ex32 + (s9)*h17
      have h20 : x33 = s10 := by linear_combination ex33 + (s10)*h17
      have h21 : y0 = s8^(2:ℕ) := by linear_combination ey0 + (x31)*h18 + (s8)*h18
      have h22 : y1 = s9^(2:ℕ) := by linear_combination ey1 + (x32)*h19 + (s9)*h19
      have h23 : y2 = s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey2 + h21 + h22
      have h24 : y3 = s10^(2:ℕ) := by linear_combination ey3 + (x33)*h20 + (s10)*h20
      have h25 : y4 = s10^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey4 + h23 + h24
      have h26 : y8 = s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey8 + ey5 + ey6
      have h27 : y9 = s10^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey9 + ey7 + h26
      have h28 : y4 = y9 := by linear_combination h25 - h27
      exact h28
    · have h13 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h14 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h15 : x24 = 0 := by linear_combination ex24 + h13 + h14
      have h16 : x26 = 0 := by linear_combination ex26 + (x25)*h15 + (0)*ex25
      have h17 : x27 = -1 := by linear_combination ex27 + h16 - ex20
      have h18 : x31 = -s8 := by linear_combination ex31 + (s8)*h17
      have h19 : x32 = -s9 := by linear_combination ex32 + (s9)*h17
      have h20 : x33 = -s10 := by linear_combination ex33 + (s10)*h17
      have h21 : y0 = s8^(2:ℕ) := by linear_combination ey0 + (x31)*h18 + (-s8)*h18
      have h22 : y1 = s9^(2:ℕ) := by linear_combination ey1 + (x32)*h19 + (-s9)*h19
      have h23 : y2 = s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey2 + h21 + h22
      have h24 : y3 = s10^(2:ℕ) := by linear_combination ey3 + (x33)*h20 + (-s10)*h20
      have h25 : y4 = s10^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey4 + h23 + h24
      have h26 : y8 = s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey8 + ey5 + ey6
      have h27 : y9 = s10^(2:ℕ) + s8^(2:ℕ) + s9^(2:ℕ) := by linear_combination ey9 + ey7 + h26
      have h28 : y4 = y9 := by linear_combination h25 - h27
      exact h28

/-- frame row inner product 1 and 1 -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((((n 8) * (n 8)) + ((n 9) * (n 9))) + ((n 10) * (n 10))) = (((s 10) * (s 10)) + (((s 8) * (s 8)) + ((s 9) * (s 9))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 9 rfl)]
  exact core4 (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 1 18 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 2 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 20 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 22 (.una .neg 18) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 8 25 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 10 27 (.bin .sub 26 20) rfl rfl) (Graph.row wf s u 14 31 (.bin .mul 8 27) rfl rfl) (Graph.row wf s u 15 32 (.bin .mul 9 27) rfl rfl) (Graph.row wf s u 16 33 (.bin .mul 10 27) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core5 (s5 s6 s7 s11 s12 s13 u1 u2 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x34 x35 x36 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex18 : x18 = (u1 - u2))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21a : x19 < x18 → x21 = x20)
    (ex21b : x18 ≤ x19 → x21 = x19)
    (ex22 : x22 = (-x18))
    (ex23a : x19 < x22 → x23 = x20)
    (ex23b : x22 ≤ x19 → x23 = x19)
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = (x26 - x20))
    (ex28 : x28 = (s5 * x27))
    (ex29 : x29 = (s6 * x27))
    (ex30 : x30 = (s7 * x27))
    (ex34 : x34 = (s11 * x27))
    (ex35 : x35 = (s12 * x27))
    (ex36 : x36 = (s13 * x27))
    (ey0 : y0 = (x28 * x34))
    (ey1 : y1 = (x29 * x35))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x30 * x36))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s5 * s11))
    (ey6 : y6 = (s6 * s12))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s7 * s13))
    (ey9 : y9 = (y7 + y8))
    : y4 = y9 := by
  rcases lt_or_ge x19 x22 with c0 | c0
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h16 : (0:ℝ) < u1 - u2 := by linear_combination c1 - ex19 + ex18
      have h17 : x22 = -u1 + u2 := by linear_combination ex22 - ex18
      have h18 : (0:ℝ) < -u1 + u2 := by linear_combination c0 - ex19 + h17
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h16 + 1/2*h18)).elim
    · have h19 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h20 : x23 = 1 := by linear_combination (ex23a c0) + ex20
      have h21 : x24 = 1 := by linear_combination ex24 + h19 + h20
      have h22 : x26 = 2 := by linear_combination ex26 + (x25)*h21 + (1)*ex25
      have h23 : x27 = 1 := by linear_combination ex27 + h22 - ex20
      have h24 : x28 = s5 := by linear_combination ex28 + (s5)*h23
      have h25 : x29 = s6 := by linear_combination ex29 + (s6)*h23
      have h26 : x30 = s7 := by linear_combination ex30 + (s7)*h23
      have h27 : x34 = s11 := by linear_combination ex34 + (s11)*h23
      have h28 : x35 = s12 := by linear_combination ex35 + (s12)*h23
      have h29 : x36 = s13 := by linear_combination ex36 + (s13)*h23
      have h30 : y0 = s11*s5 := by linear_combination ey0 + (x34)*h24 + (s5)*h27
      have h31 : y1 = s12*s6 := by linear_combination ey1 + (x35)*h25 + (s6)*h28
      have h32 : y2 = s11*s5 + s12*s6 := by linear_combination ey2 + h30 + h31
      have h33 : y3 = s13*s7 := by linear_combination ey3 + (x36)*h26 + (s7)*h29
      have h34 : y4 = s11*s5 + s12*s6 + s13*s7 := by linear_combination ey4 + h32 + h33
      have h35 : y7 = s11*s5 + s12*s6 := by linear_combination ey7 + ey5 + ey6
      have h36 : y9 = s11*s5 + s12*s6 + s13*s7 := by linear_combination ey9 + h35 + ey8
      have h37 : y4 = y9 := by linear_combination h34 - h36
      exact h37
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h19 : x21 = 1 := by linear_combination (ex21a c1) + ex20
      have h20 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h21 : x24 = 1 := by linear_combination ex24 + h19 + h20
      have h22 : x26 = 2 := by linear_combination ex26 + (x25)*h21 + (1)*ex25
      have h23 : x27 = 1 := by linear_combination ex27 + h22 - ex20
      have h24 : x28 = s5 := by linear_combination ex28 + (s5)*h23
      have h25 : x29 = s6 := by linear_combination ex29 + (s6)*h23
      have h26 : x30 = s7 := by linear_combination ex30 + (s7)*h23
      have h27 : x34 = s11 := by linear_combination ex34 + (s11)*h23
      have h28 : x35 = s12 := by linear_combination ex35 + (s12)*h23
      have h29 : x36 = s13 := by linear_combination ex36 + (s13)*h23
      have h30 : y0 = s11*s5 := by linear_combination ey0 + (x34)*h24 + (s5)*h27
      have h31 : y1 = s12*s6 := by linear_combination ey1 + (x35)*h25 + (s6)*h28
      have h32 : y2 = s11*s5 + s12*s6 := by linear_combination ey2 + h30 + h31
      have h33 : y3 = s13*s7 := by linear_combination ey3 + (x36)*h26 + (s7)*h29
      have h34 : y4 = s11*s5 + s12*s6 + s13*s7 := by linear_combination ey4 + h32 + h33
      have h35 : y7 = s11*s5 + s12*s6 := by linear_combination ey7 + ey5 + ey6
      have h36 : y9 = s11*s5 + s12*s6 + s13*s7 := by linear_combination ey9 + h35 + ey8
      have h37 : y4 = y9 := by linear_combination h34 - h36
      exact h37
    · have h19 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h20 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h21 : x24 = 0 := by linear_combination ex24 + h19 + h20
      have h22 : x26 = 0 := by linear_combination ex26 + (x25)*h21 + (0)*ex25
      have h23 : x27 = -1 := by linear_combination ex27 + h22 - ex20
      have h24 : x28 = -s5 := by linear_combination ex28 + (s5)*h23
      have h25 : x29 = -s6 := by linear_combination ex29 + (s6)*h23
      have h26 : x30 = -s7 := by linear_combination ex30 + (s7)*h23
      have h27 : x34 = -s11 := by linear_combination ex34 + (s11)*h23
      have h28 : x35 = -s12 := by linear_combination ex35 + (s12)*h23
      have h29 : x36 = -s13 := by linear_combination ex36 + (s13)*h23
      have h30 : y0 = s11*s5 := by linear_combination ey0 + (x34)*h24 + (-s5)*h27
      have h31 : y1 = s12*s6 := by linear_combination ey1 + (x35)*h25 + (-s6)*h28
      have h32 : y2 = s11*s5 + s12*s6 := by linear_combination ey2 + h30 + h31
      have h33 : y3 = s13*s7 := by linear_combination ey3 + (x36)*h26 + (-s7)*h29
      have h34 : y4 = s11*s5 + s12*s6 + s13*s7 := by linear_combination ey4 + h32 + h33
      have h35 : y7 = s11*s5 + s12*s6 := by linear_combination ey7 + ey5 + ey6
      have h36 : y9 = s11*s5 + s12*s6 + s13*s7 := by linear_combination ey9 + h35 + ey8
      have h37 : y4 = y9 := by linear_combination h34 - h36
      exact h37

/-- frame row inner product 2 and 0 -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((((n 5) * (n 11)) + ((n 6) * (n 12))) + ((n 7) * (n 13))) = ((((s 5) * (s 11)) + ((s 6) * (s 12))) + ((s 7) * (s 13)))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 12 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 13 rfl)]
  exact core5 (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 1 18 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 2 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 20 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 22 (.una .neg 18) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 8 25 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 10 27 (.bin .sub 26 20) rfl rfl) (Graph.row wf s u 11 28 (.bin .mul 5 27) rfl rfl) (Graph.row wf s u 12 29 (.bin .mul 6 27) rfl rfl) (Graph.row wf s u 13 30 (.bin .mul 7 27) rfl rfl) (Graph.row wf s u 17 34 (.bin .mul 11 27) rfl rfl) (Graph.row wf s u 18 35 (.bin .mul 12 27) rfl rfl) (Graph.row wf s u 19 36 (.bin .mul 13 27) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core6 (s8 s9 s10 s11 s12 s13 u1 u2 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 x32 x33 x34 x35 x36 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex18 : x18 = (u1 - u2))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21a : x19 < x18 → x21 = x20)
    (ex21b : x18 ≤ x19 → x21 = x19)
    (ex22 : x22 = (-x18))
    (ex23a : x19 < x22 → x23 = x20)
    (ex23b : x22 ≤ x19 → x23 = x19)
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = (x26 - x20))
    (ex31 : x31 = (s8 * x27))
    (ex32 : x32 = (s9 * x27))
    (ex33 : x33 = (s10 * x27))
    (ex34 : x34 = (s11 * x27))
    (ex35 : x35 = (s12 * x27))
    (ex36 : x36 = (s13 * x27))
    (ey0 : y0 = (x31 * x34))
    (ey1 : y1 = (x32 * x35))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x33 * x36))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s8 * s11))
    (ey6 : y6 = (s9 * s12))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s10 * s13))
    (ey9 : y9 = (y7 + y8))
    : y4 = y9 := by
  rcases lt_or_ge x19 x22 with c0 | c0
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h16 : (0:ℝ) < u1 - u2 := by linear_combination c1 - ex19 + ex18
      have h17 : x22 = -u1 + u2 := by linear_combination ex22 - ex18
      have h18 : (0:ℝ) < -u1 + u2 := by linear_combination c0 - ex19 + h17
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h16 + 1/2*h18)).elim
    · have h19 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h20 : x23 = 1 := by linear_combination (ex23a c0) + ex20
      have h21 : x24 = 1 := by linear_combination ex24 + h19 + h20
      have h22 : x26 = 2 := by linear_combination ex26 + (x25)*h21 + (1)*ex25
      have h23 : x27 = 1 := by linear_combination ex27 + h22 - ex20
      have h24 : x31 = s8 := by linear_combination ex31 + (s8)*h23
      have h25 : x32 = s9 := by linear_combination ex32 + (s9)*h23
      have h26 : x33 = s10 := by linear_combination ex33 + (s10)*h23
      have h27 : x34 = s11 := by linear_combination ex34 + (s11)*h23
      have h28 : x35 = s12 := by linear_combination ex35 + (s12)*h23
      have h29 : x36 = s13 := by linear_combination ex36 + (s13)*h23
      have h30 : y0 = s11*s8 := by linear_combination ey0 + (x34)*h24 + (s8)*h27
      have h31 : y1 = s12*s9 := by linear_combination ey1 + (x35)*h25 + (s9)*h28
      have h32 : y2 = s11*s8 + s12*s9 := by linear_combination ey2 + h30 + h31
      have h33 : y3 = s10*s13 := by linear_combination ey3 + (x36)*h26 + (s10)*h29
      have h34 : y4 = s10*s13 + s11*s8 + s12*s9 := by linear_combination ey4 + h32 + h33
      have h35 : y7 = s11*s8 + s12*s9 := by linear_combination ey7 + ey5 + ey6
      have h36 : y9 = s10*s13 + s11*s8 + s12*s9 := by linear_combination ey9 + h35 + ey8
      have h37 : y4 = y9 := by linear_combination h34 - h36
      exact h37
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h19 : x21 = 1 := by linear_combination (ex21a c1) + ex20
      have h20 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h21 : x24 = 1 := by linear_combination ex24 + h19 + h20
      have h22 : x26 = 2 := by linear_combination ex26 + (x25)*h21 + (1)*ex25
      have h23 : x27 = 1 := by linear_combination ex27 + h22 - ex20
      have h24 : x31 = s8 := by linear_combination ex31 + (s8)*h23
      have h25 : x32 = s9 := by linear_combination ex32 + (s9)*h23
      have h26 : x33 = s10 := by linear_combination ex33 + (s10)*h23
      have h27 : x34 = s11 := by linear_combination ex34 + (s11)*h23
      have h28 : x35 = s12 := by linear_combination ex35 + (s12)*h23
      have h29 : x36 = s13 := by linear_combination ex36 + (s13)*h23
      have h30 : y0 = s11*s8 := by linear_combination ey0 + (x34)*h24 + (s8)*h27
      have h31 : y1 = s12*s9 := by linear_combination ey1 + (x35)*h25 + (s9)*h28
      have h32 : y2 = s11*s8 + s12*s9 := by linear_combination ey2 + h30 + h31
      have h33 : y3 = s10*s13 := by linear_combination ey3 + (x36)*h26 + (s10)*h29
      have h34 : y4 = s10*s13 + s11*s8 + s12*s9 := by linear_combination ey4 + h32 + h33
      have h35 : y7 = s11*s8 + s12*s9 := by linear_combination ey7 + ey5 + ey6
      have h36 : y9 = s10*s13 + s11*s8 + s12*s9 := by linear_combination ey9 + h35 + ey8
      have h37 : y4 = y9 := by linear_combination h34 - h36
      exact h37
    · have h19 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h20 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h21 : x24 = 0 := by linear_combination ex24 + h19 + h20
      have h22 : x26 = 0 := by linear_combination ex26 + (x25)*h21 + (0)*ex25
      have h23 : x27 = -1 := by linear_combination ex27 + h22 - ex20
      have h24 : x31 = -s8 := by linear_combination ex31 + (s8)*h23
      have h25 : x32 = -s9 := by linear_combination ex32 + (s9)*h23
      have h26 : x33 = -s10 := by linear_combination ex33 + (s10)*h23
      have h27 : x34 = -s11 := by linear_combination ex34 + (s11)*h23
      have h28 : x35 = -s12 := by linear_combination ex35 + (s12)*h23
      have h29 : x36 = -s13 := by linear_combination ex36 + (s13)*h23
      have h30 : y0 = s11*s8 := by linear_combination ey0 + (x34)*h24 + (-s8)*h27
      have h31 : y1 = s12*s9 := by linear_combination ey1 + (x35)*h25 + (-s9)*h28
      have h32 : y2 = s11*s8 + s12*s9 := by linear_combination ey2 + h30 + h31
      have h33 : y3 = s10*s13 := by linear_combination ey3 + (x36)*h26 + (-s10)*h29
      have h34 : y4 = s10*s13 + s11*s8 + s12*s9 := by linear_combination ey4 + h32 + h33
      have h35 : y7 = s11*s8 + s12*s9 := by linear_combination ey7 + ey5 + ey6
      have h36 : y9 = s10*s13 + s11*s8 + s12*s9 := by linear_combination ey9 + h35 + ey8
      have h37 : y4 = y9 := by linear_combination h34 - h36
      exact h37

/-- frame row inner product 2 and 1 -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((((n 8) * (n 11)) + ((n 9) * (n 12))) + ((n 10) * (n 13))) = ((((s 8) * (s 11)) + ((s 9) * (s 12))) + ((s 10) * (s 13)))

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 12 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 13 rfl)]
  exact core6 (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 1 18 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 2 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 20 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 22 (.una .neg 18) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 8 25 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 10 27 (.bin .sub 26 20) rfl rfl) (Graph.row wf s u 14 31 (.bin .mul 8 27) rfl rfl) (Graph.row wf s u 15 32 (.bin .mul 9 27) rfl rfl) (Graph.row wf s u 16 33 (.bin .mul 10 27) rfl rfl) (Graph.row wf s u 17 34 (.bin .mul 11 27) rfl rfl) (Graph.row wf s u 18 35 (.bin .mul 12 27) rfl rfl) (Graph.row wf s u 19 36 (.bin .mul 13 27) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core7 (s11 s12 s13 u1 u2 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x34 x35 x36 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : ℝ)
    (ex18 : x18 = (u1 - u2))
    (ex19 : x19 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex20 : x20 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex21a : x19 < x18 → x21 = x20)
    (ex21b : x18 ≤ x19 → x21 = x19)
    (ex22 : x22 = (-x18))
    (ex23a : x19 < x22 → x23 = x20)
    (ex23b : x22 ≤ x19 → x23 = x19)
    (ex24 : x24 = (x21 + x23))
    (ex25 : x25 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = (x26 - x20))
    (ex34 : x34 = (s11 * x27))
    (ex35 : x35 = (s12 * x27))
    (ex36 : x36 = (s13 * x27))
    (ey0 : y0 = (x34 * x34))
    (ey1 : y1 = (x35 * x35))
    (ey2 : y2 = (y0 + y1))
    (ey3 : y3 = (x36 * x36))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s11 * s11))
    (ey6 : y6 = (s12 * s12))
    (ey7 : y7 = (s13 * s13))
    (ey8 : y8 = (y5 + y6))
    (ey9 : y9 = (y7 + y8))
    : y4 = y9 := by
  rcases lt_or_ge x19 x22 with c0 | c0
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h10 : (0:ℝ) < u1 - u2 := by linear_combination c1 - ex19 + ex18
      have h11 : x22 = -u1 + u2 := by linear_combination ex22 - ex18
      have h12 : (0:ℝ) < -u1 + u2 := by linear_combination c0 - ex19 + h11
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h10 + 1/2*h12)).elim
    · have h13 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h14 : x23 = 1 := by linear_combination (ex23a c0) + ex20
      have h15 : x24 = 1 := by linear_combination ex24 + h13 + h14
      have h16 : x26 = 2 := by linear_combination ex26 + (x25)*h15 + (1)*ex25
      have h17 : x27 = 1 := by linear_combination ex27 + h16 - ex20
      have h18 : x34 = s11 := by linear_combination ex34 + (s11)*h17
      have h19 : x35 = s12 := by linear_combination ex35 + (s12)*h17
      have h20 : x36 = s13 := by linear_combination ex36 + (s13)*h17
      have h21 : y0 = s11^(2:ℕ) := by linear_combination ey0 + (x34)*h18 + (s11)*h18
      have h22 : y1 = s12^(2:ℕ) := by linear_combination ey1 + (x35)*h19 + (s12)*h19
      have h23 : y2 = s11^(2:ℕ) + s12^(2:ℕ) := by linear_combination ey2 + h21 + h22
      have h24 : y3 = s13^(2:ℕ) := by linear_combination ey3 + (x36)*h20 + (s13)*h20
      have h25 : y4 = s11^(2:ℕ) + s12^(2:ℕ) + s13^(2:ℕ) := by linear_combination ey4 + h23 + h24
      have h26 : y8 = s11^(2:ℕ) + s12^(2:ℕ) := by linear_combination ey8 + ey5 + ey6
      have h27 : y9 = s11^(2:ℕ) + s12^(2:ℕ) + s13^(2:ℕ) := by linear_combination ey9 + ey7 + h26
      have h28 : y4 = y9 := by linear_combination h25 - h27
      exact h28
  · rcases lt_or_ge x19 x18 with c1 | c1
    · have h13 : x21 = 1 := by linear_combination (ex21a c1) + ex20
      have h14 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h15 : x24 = 1 := by linear_combination ex24 + h13 + h14
      have h16 : x26 = 2 := by linear_combination ex26 + (x25)*h15 + (1)*ex25
      have h17 : x27 = 1 := by linear_combination ex27 + h16 - ex20
      have h18 : x34 = s11 := by linear_combination ex34 + (s11)*h17
      have h19 : x35 = s12 := by linear_combination ex35 + (s12)*h17
      have h20 : x36 = s13 := by linear_combination ex36 + (s13)*h17
      have h21 : y0 = s11^(2:ℕ) := by linear_combination ey0 + (x34)*h18 + (s11)*h18
      have h22 : y1 = s12^(2:ℕ) := by linear_combination ey1 + (x35)*h19 + (s12)*h19
      have h23 : y2 = s11^(2:ℕ) + s12^(2:ℕ) := by linear_combination ey2 + h21 + h22
      have h24 : y3 = s13^(2:ℕ) := by linear_combination ey3 + (x36)*h20 + (s13)*h20
      have h25 : y4 = s11^(2:ℕ) + s12^(2:ℕ) + s13^(2:ℕ) := by linear_combination ey4 + h23 + h24
      have h26 : y8 = s11^(2:ℕ) + s12^(2:ℕ) := by linear_combination ey8 + ey5 + ey6
      have h27 : y9 = s11^(2:ℕ) + s12^(2:ℕ) + s13^(2:ℕ) := by linear_combination ey9 + ey7 + h26
      have h28 : y4 = y9 := by linear_combination h25 - h27
      exact h28
    · have h13 : x21 = 0 := by linear_combination (ex21b c1) + ex19
      have h14 : x23 = 0 := by linear_combination (ex23b c0) + ex19
      have h15 : x24 = 0 := by linear_combination ex24 + h13 + h14
      have h16 : x26 = 0 := by linear_combination ex26 + (x25)*h15 + (0)*ex25
      have h17 : x27 = -1 := by linear_combination ex27 + h16 - ex20
      have h18 : x34 = -s11 := by linear_combination ex34 + (s11)*h17
      have h19 : x35 = -s12 := by linear_combination ex35 + (s12)*h17
      have h20 : x36 = -s13 := by linear_combination ex36 + (s13)*h17
      have h21 : y0 = s11^(2:ℕ) := by linear_combination ey0 + (x34)*h18 + (-s11)*h18
      have h22 : y1 = s12^(2:ℕ) := by linear_combination ey1 + (x35)*h19 + (-s12)*h19
      have h23 : y2 = s11^(2:ℕ) + s12^(2:ℕ) := by linear_combination ey2 + h21 + h22
      have h24 : y3 = s13^(2:ℕ) := by linear_combination ey3 + (x36)*h20 + (-s13)*h20
      have h25 : y4 = s11^(2:ℕ) + s12^(2:ℕ) + s13^(2:ℕ) := by linear_combination ey4 + h23 + h24
      have h26 : y8 = s11^(2:ℕ) + s12^(2:ℕ) := by linear_combination ey8 + ey5 + ey6
      have h27 : y9 = s11^(2:ℕ) + s12^(2:ℕ) + s13^(2:ℕ) := by linear_combination ey9 + ey7 + h26
      have h28 : y4 = y9 := by linear_combination h25 - h27
      exact h28

/-- frame row inner product 2 and 2 -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((((n 11) * (n 11)) + ((n 12) * (n 12))) + ((n 13) * (n 13))) = (((s 13) * (s 13)) + (((s 11) * (s 11)) + ((s 12) * (s 12))))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 13 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 12 rfl)]
  exact core7 (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 15) (g.valR s u 16) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 1 18 (.bin .sub 15 16) rfl rfl) (Graph.row wf s u 2 19 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 20 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 4 21 (.ite .gt 18 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 5 22 (.una .neg 18) rfl rfl) (fun h => ite_yes (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 6 23 (.ite .gt 22 19 20 19) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 7 24 (.bin .add 21 23) rfl rfl) (Graph.row wf s u 8 25 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 9 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 10 27 (.bin .sub 26 20) rfl rfl) (Graph.row wf s u 17 34 (.bin .mul 11 27) rfl rfl) (Graph.row wf s u 18 35 (.bin .mul 12 27) rfl rfl) (Graph.row wf s u 19 36 (.bin .mul 13 27) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h⟩

def gPlan : Near.Plan := (.cut [.fwd 17 26] (18) (0) (.leaf [.fwd 21 2, .fwd 24 1, .fwd 26 11]) (.leaf [.fwd 22 3, .fwd 26 11]))
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 589825, 69), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 786433, 70), (6, 786433, 70), (7, 786433, 70), (8, 786433, 70), (9, 786433, 70), (10, 786433, 70), (11, 786433, 70), (12, 786433, 70), (13, 786433, 70)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0)], [(4, 1048561, 57), (6, 1048561, 57)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (589825, 69), (0, 0), (0, 0), (0, 0), (786433, 70), (786433, 70), (786433, 70), (786433, 70), (786433, 70), (786433, 70), (786433, 70), (786433, 70), (786433, 70)], [(4, 1048561, 57), (6, 1048561, 57)], 1, [(0, 0), (589825, 69), (0, 0), (0, 0), (0, 0), (786433, 70), (786433, 70), (786433, 70), (786433, 70), (786433, 70), (786433, 70), (786433, 70), (786433, 70), (786433, 70)], [(4, 1048561, 57), (6, 1048561, 57)]⟩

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
def stepSource : Source := ⟨14, 3, 0, [
    .state 0,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .state 8,
    .state 9,
    .state 10,
    .state 11,
    .state 12,
    .state 13,
    .inp 0,
    .inp 1,
    .inp 2,
    .bin .sub 14 15,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 16 17 18 17,
    .una .neg 16,
    .ite .gt 20 17 18 17,
    .bin .add 19 21,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 22 23,
    .bin .sub 24 18,
    .bin .sub 0 13,
    .bin .mul 4 25,
    .bin .mul 5 25,
    .bin .mul 6 25,
    .bin .mul 7 25,
    .bin .mul 8 25,
    .bin .mul 9 25,
    .bin .mul 10 25,
    .bin .mul 11 25,
    .bin .mul 12 25,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1,
    .lit 0xc030000000000000 (-16) 1,
    .lit 0x4030000000000000 (16) 1,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0x40efffe000000000 (65535) 1],
  [0, 26, 1, 2, 3, 27, 28, 29, 30, 31, 32, 33, 34, 35], [⟨.ge, 0, 36⟩, ⟨.le, 0, 37⟩, ⟨.ge, 1, 38⟩, ⟨.le, 1, 39⟩, ⟨.ge, 2, 38⟩, ⟨.le, 2, 39⟩, ⟨.ge, 3, 38⟩, ⟨.le, 3, 39⟩, ⟨.ge, 4, 40⟩, ⟨.le, 4, 18⟩, ⟨.ge, 5, 40⟩, ⟨.le, 5, 18⟩, ⟨.ge, 6, 40⟩, ⟨.le, 6, 18⟩, ⟨.ge, 7, 40⟩, ⟨.le, 7, 18⟩, ⟨.ge, 8, 40⟩, ⟨.le, 8, 18⟩, ⟨.ge, 9, 40⟩, ⟨.le, 9, 18⟩, ⟨.ge, 10, 40⟩, ⟨.le, 10, 18⟩, ⟨.ge, 11, 40⟩, ⟨.le, 11, 18⟩, ⟨.ge, 12, 40⟩, ⟨.le, 12, 18⟩, ⟨.ge, 13, 40⟩, ⟨.le, 13, 18⟩, ⟨.ge, 14, 17⟩, ⟨.le, 14, 41⟩, ⟨.ge, 15, 17⟩, ⟨.le, 15, 41⟩]⟩
def stepIds : List Nat := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 17, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
