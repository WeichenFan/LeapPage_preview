import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨3, 14, [
    .bin .sub 6 3,
    .bin .sub 7 4,
    .bin .sub 8 5,
    .bin .sub 12 9,
    .bin .sub 13 10,
    .bin .sub 14 11,
    .bin .mul 17 17,
    .bin .mul 18 18,
    .bin .add 23 24,
    .bin .mul 19 19,
    .bin .add 25 26,
    .una .sqrt 27,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 15 29 30 29,
    .bin .sub 28 15,
    .bin .mul 17 20,
    .bin .mul 18 21,
    .bin .add 33 34,
    .bin .mul 19 22,
    .bin .add 35 36,
    .bin .mul 31 32,
    .bin .sub 30 31,
    .bin .mul 37 39,
    .bin .add 38 40,
    .lit 0xbff0000000000000 (-1) 1,
    .ite .lt 41 29 42 29,
    .ite .gt 41 29 30 43,
    .bin .mul 44 44,
    .bin .sub 45 44,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 46 47,
    .bin .add 0 1,
    .bin .mul 47 49,
    .bin .mul 48 50,
    .bin .sub 30 48,
    .bin .mul 0 52,
    .bin .add 51 53,
    .bin .mul 1 48,
    .bin .mul 50 52,
    .bin .add 55 56,
    .bin .mul 2 48,
    .bin .mul 16 52,
    .bin .add 58 59,
    .lit 0x3ff0000040000000 (4194305) 4194304,
    .lit 0x4050000000000000 (64) 1,
    .lit 0xc190000000000000 (-67108864) 1,
    .lit 0x4190000000000000 (67108864) 1,
    .lit 0xc0f0000000000000 (-65536) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [54, 57, 60], [⟨.ge, 0, 29⟩, ⟨.le, 0, 30⟩, ⟨.ge, 1, 61⟩, ⟨.le, 1, 62⟩, ⟨.ge, 2, 63⟩, ⟨.le, 2, 64⟩, ⟨.ge, 3, 63⟩, ⟨.le, 3, 29⟩, ⟨.ge, 4, 63⟩, ⟨.le, 4, 64⟩, ⟨.ge, 5, 63⟩, ⟨.le, 5, 64⟩, ⟨.ge, 6, 30⟩, ⟨.le, 6, 64⟩, ⟨.ge, 7, 63⟩, ⟨.le, 7, 64⟩, ⟨.ge, 8, 63⟩, ⟨.le, 8, 64⟩, ⟨.ge, 9, 65⟩, ⟨.le, 9, 66⟩, ⟨.ge, 10, 65⟩, ⟨.le, 10, 66⟩, ⟨.ge, 11, 65⟩, ⟨.le, 11, 66⟩, ⟨.ge, 12, 65⟩, ⟨.le, 12, 66⟩, ⟨.ge, 13, 65⟩, ⟨.le, 13, 66⟩, ⟨.ge, 14, 65⟩, ⟨.le, 14, 66⟩, ⟨.ge, 15, 29⟩, ⟨.le, 15, 64⟩, ⟨.ge, 16, 63⟩, ⟨.le, 16, 64⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 163, 235, 42, [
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
    .madw 7 1 24 5,
    .ldF 232 7 0,
    .ldF 233 7 8,
    .ldF 234 7 16,
    .cvta 12 2,
    .madw 14 1 112 12,
    .ldF 19 14 0,
    .ldF 20 14 8,
    .ldF 21 14 16,
    .ldF 22 14 24,
    .ldF 23 14 32,
    .ldF 24 14 40,
    .ldF 25 14 48,
    .ldF 26 14 56,
    .ldF 27 14 64,
    .ldF 28 14 72,
    .ldF 29 14 80,
    .ldF 30 14 88,
    .ldF 31 14 96,
    .ldF 32 14 104,
    .bin .sub 33 22 19,
    .bin .sub 36 23 20,
    .bin .sub 39 24 21,
    .bin .sub 42 28 25,
    .bin .sub 45 29 26,
    .bin .sub 48 30 27,
    .bin .mul 51 33 33,
    .bin .mul 54 36 36,
    .bin .add 57 51 54,
    .bin .mul 60 39 39,
    .bin .add 63 57 60,
    .una .sqrt 66 63,
    .immF 141 4607182418800017408,
    .immF 177 0,
    .sel .gt 68 31 177 141 177,
    .bin .sub 73 66 31,
    .bin .mul 76 33 42,
    .bin .mul 79 36 45,
    .bin .add 82 76 79,
    .bin .mul 85 39 48,
    .bin .add 88 82 85,
    .bin .mul 91 68 73,
    .bin .sub 94 141 68,
    .bin .mul 97 88 94,
    .bin .add 100 91 97,
    .immF 106 13830554455654793216,
    .sel .lt 103 100 177 106 177,
    .sel .gt 108 100 177 141 103,
    .bin .mul 113 108 108,
    .bin .sub 116 113 108,
    .immF 121 4602678819172646912,
    .bin .mul 119 116 121,
    .bin .sub 122 141 119,
    .bin .mul 125 32 122,
    .immF 181 13947648045966426112,
    .bit .ge 15 19 181,
    .imm32 162 1,
    .and32 16 162 15,
    .bit .le 19 19 177,
    .and32 20 16 19,
    .bit .ge 23 20 181,
    .and32 24 20 23,
    .immF 183 4724276009111650304,
    .bit .le 27 20 183,
    .and32 28 24 27,
    .bit .ge 31 21 181,
    .and32 32 28 31,
    .bit .le 35 21 183,
    .and32 36 32 35,
    .bit .ge 39 22 141,
    .and32 40 36 39,
    .bit .le 43 22 183,
    .and32 44 40 43,
    .bit .ge 47 23 181,
    .and32 48 44 47,
    .bit .le 51 23 183,
    .and32 52 48 51,
    .bit .ge 55 24 181,
    .and32 56 52 55,
    .bit .le 59 24 183,
    .and32 60 56 59,
    .immF 173 13902612049692721152,
    .bit .ge 63 25 173,
    .and32 64 60 63,
    .immF 175 4679240012837945344,
    .bit .le 67 25 175,
    .and32 68 64 67,
    .bit .ge 71 26 173,
    .and32 72 68 71,
    .bit .le 75 26 175,
    .and32 76 72 75,
    .bit .ge 79 27 173,
    .and32 80 76 79,
    .bit .le 83 27 175,
    .and32 84 80 83,
    .bit .ge 87 28 173,
    .and32 88 84 87,
    .bit .le 91 28 175,
    .and32 92 88 91,
    .bit .ge 95 29 173,
    .and32 96 92 95,
    .bit .le 99 29 175,
    .and32 100 96 99,
    .bit .ge 103 30 173,
    .and32 104 100 103,
    .bit .le 107 30 175,
    .and32 108 104 107,
    .bit .ge 111 31 177,
    .and32 112 108 111,
    .bit .le 115 31 183,
    .and32 116 112 115,
    .bit .ge 119 32 181,
    .and32 120 116 119,
    .bit .le 123 32 183,
    .and32 124 120 123,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 162 1,
    .imm32 160 0,
    .movF 229 234,
    .movF 230 233,
    .movF 231 232], .next⟩,
  ⟨some 3, true, [
    .and32 130 162 124,
    .bin .add 184 231 230,
    .immF 188 4602678819172646912,
    .bin .mul 187 188 184,
    .bin .mul 190 119 187,
    .bin .mul 193 231 122,
    .bin .add 232 190 193,
    .bin .mul 199 230 119,
    .bin .mul 202 187 122,
    .bin .add 233 199 202,
    .bin .mul 208 229 119,
    .bin .add 234 208 125,
    .immF 215 0,
    .bit .ge 133 231 215,
    .and32 134 130 133,
    .immF 217 4607182418800017408,
    .bit .le 137 231 217,
    .and32 138 134 137,
    .immF 219 4607182419873759232,
    .bit .ge 141 230 219,
    .and32 142 138 141,
    .immF 221 4634204016564240384,
    .bit .le 145 230 221,
    .and32 146 142 145,
    .immF 223 13947648045966426112,
    .bit .ge 149 229 223,
    .and32 150 146 149,
    .immF 225 4724276009111650304,
    .bit .le 153 229 225,
    .and32 162 150 153,
    .add32 160 160 1,
    .setpR .lt 3 160 8,
    .movF 229 234,
    .movF 230 233,
    .movF 231 232], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 30 3,
    .madw 32 1 24 30,
    .cvta 34 4,
    .madw 36 1 4 34,
    .stF 32 0 232,
    .stF 32 8 233,
    .stF 32 16 234,
    .st32 36 0 162], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 52, 59, 61, 62, 63, 64, 65, 66],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 0, 0, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 0, 43, 44, 45, 46, 0, 48, 52, 59, 0, 6, 0, 0, 7, 0, 8, 0, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 0, 18, 0, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 0],
  [0, 0, 0, 0, 0],
  [0, 49, 0, 50, 51, 53, 54, 55, 56, 57, 58, 60, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(231, (.val 0)), (230, (.val 1)), (119, (.val 48)), (122, (.val 52)), (229, (.val 2)), (125, (.val 59))], [(162, (.flg true 0)), (124, (.flg false 17179869120)), (160, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(232, (.val 0)), (233, (.val 1)), (234, (.val 2))], [(1, .env), (162, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 y0 y1 y2 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 : ℝ)
    (ey0 : y0 = (u3 - u0))
    (ey1 : y1 = (u4 - u1))
    (ey2 : y2 = (u5 - u2))
    (ey9 : y9 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey10 : y10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey11a : y9 < u12 → y11 = y10)
    (ey11b : u12 ≤ y9 → y11 = y9)
    (ey12 : y12 = (y10 - y11))
    (ey13 : y13 = (y8 * y8))
    (ey14 : y14 = (u12 * u12))
    (ey15 : y15 = (y13 - y14))
    (ey16 : y16 = (u9 * y0))
    (ey17 : y17 = (u10 * y1))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (u11 * y2))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (u6 * y0))
    (ey22 : y22 = (u7 * y1))
    (ey23 : y23 = (y21 + y22))
    (ey24 : y24 = (u8 * y2))
    (ey25 : y25 = (y23 + y24))
    (ey26 : y26 = (y20 - y25))
    (ey27 : y27 = (y11 * y15))
    (ey28 : y28 = (y12 * y26))
    (ey29 : y29 = (y27 + y28))
    (ey30 : y30 = (u9 - u6))
    (ey31 : y31 = (u10 - u7))
    (ey32 : y32 = (u11 - u8))
    (ey33 : y33 = (y8 - u12))
    (ey34 : y34 = (y0 * y30))
    (ey35 : y35 = (y1 * y31))
    (ey36 : y36 = (y34 + y35))
    (ey37 : y37 = (y2 * y32))
    (ey38 : y38 = (y36 + y37))
    (ey39 : y39 = (y11 * y33))
    (ey40 : y40 = (y12 * y38))
    (ey41 : y41 = (y39 + y40))
    (ey42 : y42 = (u12 + y8))
    (ey43 : y43 = (y11 * y42))
    (ey44 : y44 = (y12 + y43))
    (ey45 : y45 = (y41 * y44))
    : y29 = y45 := by
  rcases lt_or_ge y9 u12 with c0 | c0
  · have h32 : y11 = 1 := by linear_combination (ey11a c0) + ey10
    have h33 : y12 = 0 := by linear_combination ey12 + ey10 - h32
    have h34 : y15 = -u12^(2:ℕ) + y8^(2:ℕ) := by linear_combination ey15 + ey13 - ey14
    have h35 : y16 = -u0*u9 + u3*u9 := by linear_combination ey16 + (u9)*ey0
    have h36 : y17 = -u1*u10 + u10*u4 := by linear_combination ey17 + (u10)*ey1
    have h37 : y18 = -u0*u9 - u1*u10 + u10*u4 + u3*u9 := by linear_combination ey18 + h35 + h36
    have h38 : y19 = -u11*u2 + u11*u5 := by linear_combination ey19 + (u11)*ey2
    have h39 : y20 = -u0*u9 - u1*u10 + u10*u4 - u11*u2 + u11*u5 + u3*u9 := by linear_combination ey20 + h37 + h38
    have h40 : y21 = -u0*u6 + u3*u6 := by linear_combination ey21 + (u6)*ey0
    have h41 : y22 = -u1*u7 + u4*u7 := by linear_combination ey22 + (u7)*ey1
    have h42 : y23 = -u0*u6 - u1*u7 + u3*u6 + u4*u7 := by linear_combination ey23 + h40 + h41
    have h43 : y24 = -u2*u8 + u5*u8 := by linear_combination ey24 + (u8)*ey2
    have h44 : y25 = -u0*u6 - u1*u7 - u2*u8 + u3*u6 + u4*u7 + u5*u8 := by linear_combination ey25 + h42 + h43
    have h45 : y26 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey26 + h39 - h44
    have h46 : y27 = -u12^(2:ℕ) + y8^(2:ℕ) := by linear_combination ey27 + (y15)*h32 + (1)*h34
    have h47 : y28 = 0 := by linear_combination ey28 + (y26)*h33 + (0)*h45
    have h48 : y29 = -u12^(2:ℕ) + y8^(2:ℕ) := by linear_combination ey29 + h46 + h47
    have h49 : y34 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey34 + (y30)*ey0 + (-u0 + u3)*ey30
    have h50 : y35 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey35 + (y31)*ey1 + (-u1 + u4)*ey31
    have h51 : y36 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey36 + h49 + h50
    have h52 : y37 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey37 + (y32)*ey2 + (-u2 + u5)*ey32
    have h53 : y38 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey38 + h51 + h52
    have h54 : y39 = -u12 + y8 := by linear_combination ey39 + (y33)*h32 + (1)*ey33
    have h55 : y40 = 0 := by linear_combination ey40 + (y38)*h33 + (0)*h53
    have h56 : y41 = -u12 + y8 := by linear_combination ey41 + h54 + h55
    have h57 : y43 = u12 + y8 := by linear_combination ey43 + (y42)*h32 + (1)*ey42
    have h58 : y44 = u12 + y8 := by linear_combination ey44 + h33 + h57
    have h59 : y45 = -u12^(2:ℕ) + y8^(2:ℕ) := by linear_combination ey45 + (y44)*h56 + (-u12 + y8)*h58
    have h60 : y29 = y45 := by linear_combination h48 - h59
    exact h60
  · have h27 : y16 = -u0*u9 + u3*u9 := by linear_combination ey16 + (u9)*ey0
    have h28 : y17 = -u1*u10 + u10*u4 := by linear_combination ey17 + (u10)*ey1
    have h29 : y18 = -u0*u9 - u1*u10 + u10*u4 + u3*u9 := by linear_combination ey18 + h27 + h28
    have h30 : y19 = -u11*u2 + u11*u5 := by linear_combination ey19 + (u11)*ey2
    have h31 : y20 = -u0*u9 - u1*u10 + u10*u4 - u11*u2 + u11*u5 + u3*u9 := by linear_combination ey20 + h29 + h30
    have h32 : y21 = -u0*u6 + u3*u6 := by linear_combination ey21 + (u6)*ey0
    have h33 : y22 = -u1*u7 + u4*u7 := by linear_combination ey22 + (u7)*ey1
    have h34 : y23 = -u0*u6 - u1*u7 + u3*u6 + u4*u7 := by linear_combination ey23 + h32 + h33
    have h35 : y24 = -u2*u8 + u5*u8 := by linear_combination ey24 + (u8)*ey2
    have h36 : y25 = -u0*u6 - u1*u7 - u2*u8 + u3*u6 + u4*u7 + u5*u8 := by linear_combination ey25 + h34 + h35
    have h37 : y34 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey34 + (y30)*ey0 + (-u0 + u3)*ey30
    have h38 : y35 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey35 + (y31)*ey1 + (-u1 + u4)*ey31
    have h39 : y36 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey36 + h37 + h38
    have h40 : y37 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey37 + (y32)*ey2 + (-u2 + u5)*ey32
    have h46 : y11 = 0 := by linear_combination (ey11b c0) + ey9
    have h47 : y12 = 1 := by linear_combination ey12 + ey10 - h46
    have h48 : y15 = -u12^(2:ℕ) + y8^(2:ℕ) := by linear_combination ey15 + ey13 - ey14
    have h49 : y26 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey26 + h31 - h36
    have h50 : y27 = 0 := by linear_combination ey27 + (y15)*h46 + (0)*h48
    have h51 : y28 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey28 + (y26)*h47 + (1)*h49
    have h52 : y29 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey29 + h50 + h51
    have h53 : y38 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey38 + h39 + h40
    have h54 : y39 = 0 := by linear_combination ey39 + (y33)*h46 + (0)*ey33
    have h55 : y40 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey40 + (y38)*h47 + (1)*h53
    have h56 : y41 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey41 + h54 + h55
    have h57 : y43 = 0 := by linear_combination ey43 + (y42)*h46 + (0)*ey42
    have h58 : y44 = 1 := by linear_combination ey44 + h47 + h57
    have h59 : y45 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey45 + (y44)*h56 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h58
    have h60 : y29 = y45 := by linear_combination h52 - h59
    exact h60

/-- the expanded witness factors through the sample -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * ((√(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2)))) * √(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2))))) - ((u 12) * (u 12)))) + (((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))) * (((((u 9) * ((u 3) - (u 0))) + ((u 10) * ((u 4) - (u 1)))) + ((u 11) * ((u 5) - (u 2)))) - ((((u 6) * ((u 3) - (u 0))) + ((u 7) * ((u 4) - (u 1)))) + ((u 8) * ((u 5) - (u 2))))))) = ((((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * (√(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2)))) - (u 12))) + (((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))) * (((((u 3) - (u 0)) * ((u 9) - (u 6))) + (((u 4) - (u 1)) * ((u 10) - (u 7)))) + (((u 5) - (u 2)) * ((u 11) - (u 8)))))) * (((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))) + ((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * ((u 12) + √(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2))))))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 12 15 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 9 12 rfl rfl), ← (Graph.input wf s u 10 13 rfl rfl), ← (Graph.input wf s u 11 14 rfl rfl), ← (Graph.input wf s u 6 9 rfl rfl), ← (Graph.input wf s u 7 10 rfl rfl), ← (Graph.input wf s u 8 11 rfl rfl)]
  exact core0 (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) _ _ _ √(((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 6) - (g.valR s u 3))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 7) - (g.valR s u 4)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 8) - (g.valR s u 5)))) (0:ℝ) (1:ℝ) (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core1 (u0 u3 u12 x29 x30 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 : ℝ)
    (ex29 : x29 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g7 : u0 ≤ x29 + ((0:ℕ):ℝ)/2^0)
    (g12 : x30 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u3 - u0))
    (ey4 : y4 = (y1 * y1))
    (ey5 : y5 = (y2 * y2))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (y3 * y3))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = √y8)
    (ey10 : y10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey11a : y0 < u12 → y11 = y10)
    (ey11b : u12 ≤ y0 → y11 = y0)
    (ey12 : y12 = (y10 - y11))
    (ey13 : y13 = (u12 + y9))
    (ey14 : y14 = (y11 * y13))
    (ey15 : y15 = (y12 + y14))
    : y0 < y15 := by
  rcases lt_or_ge y0 u12 with c0 | c0
  · have h1 : (0:ℝ) ≤ -u0 := by linear_combination g7 + ex29
    have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g12 - ex30
    have h12 : (0:ℝ) < u12 := by linear_combination c0 - ey0
    have h15 : y11 = 1 := by linear_combination (ey11a c0) + ey10
    have h16 : y12 = 0 := by linear_combination ey12 + ey10 - h15
    have h22 : y14 = u12 + y9 := by linear_combination ey14 + (y13)*h15 + (1)*ey13
    have h23 : y15 = u12 + y9 := by linear_combination ey15 + h16 + h22
    have h24 : (0:ℝ) < u3 := by linear_combination h6
    have h25 : (0:ℝ) < y1 := by linear_combination h24 + h1 - ey1
    have h26 : (0:ℝ) < y4 := by linear_combination (mul_pos h25 h25) - ey4
    have h27 : (0:ℝ) ≤ y5 := by linear_combination (mul_self_nonneg y2) - ey5
    have h30 : (0:ℝ) < y6 := by linear_combination h26 + h27 - ey6
    have h31 : (0:ℝ) ≤ y7 := by linear_combination (mul_self_nonneg y3) - ey7
    have h33 : (0:ℝ) < y8 := by linear_combination h30 + h31 - ey8
    have h34 : (0:ℝ) < y9 := sqrt_pos' ey9 h33
    have h35 : (0:ℝ) < u12 + y9 := by linear_combination h12 + h34
    have h36 : y0 < y15 := by linear_combination h35 + ey0 - h23
    exact h36
  · have h15 : y11 = 0 := by linear_combination (ey11b c0) + ey0
    have h16 : y12 = 1 := by linear_combination ey12 + ey10 - h15
    have h22 : y14 = 0 := by linear_combination ey14 + (y13)*h15 + (0)*ey13
    have h23 : y15 = 1 := by linear_combination ey15 + h16 + h22
    have h24 : (0:ℝ) < 1 := by norm_num
    have h25 : y0 < y15 := by linear_combination h24 + ey0 - h23
    exact h25

/-- the witness scale is positive -/
def Fact1 (s u n : Nat → ℝ) : Prop := (0:ℝ) < (((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))) + ((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * ((u 12) + √(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2)))))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 12 15 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl)]
  exact core1 (g.valR s u 3) (g.valR s u 6) (g.valR s u 15) (g.valR s u 29) (g.valR s u 30) (0:ℝ) _ ((g.valR s u 7) - (g.valR s u 4)) ((g.valR s u 8) - (g.valR s u 5)) _ _ _ _ _ _ (1:ℝ) (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) _ _ _ _ (Graph.row wf s u 12 29 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 13 30 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 7 ⟨.le, 3, 29⟩ rfl) (h.get 12 ⟨.ge, 6, 30⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl

theorem core2 (s0 s1 x30 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 y0 y1 y2 y3 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex49 : x49 = (s0 + s1))
    (ex50 : x50 = (x47 * x49))
    (ex51 : x51 = (x48 * x50))
    (ex52 : x52 = (x30 - x48))
    (ex53 : x53 = (s0 * x52))
    (ex54 : x54 = (x51 + x53))
    (ex55 : x55 = (s1 * x48))
    (ex56 : x56 = (x50 * x52))
    (ex57 : x57 = (x55 + x56))
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x57 - x54))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (s1 - s0))
    : y2 = y3 := by
  norm_num at ex30 ex47 ey0
  linear_combination (-1) * ey3 + ey2 + (y1) * ey0 + (2) * ey1 + (2) * ex57 + (2) * ex56 + (2) * ex55 + (-2) * ex54 + (-2) * ex53 + (-2*s0 + 2*x50) * ex52 + (-2*s0 + 2*x50) * ex30 + (-2) * ex51 + (2 - 4*x48) * ex50 + (-4*x48*x49 + 2*x49) * ex47 + (1 - 2*x48) * ex49

/-- bracket width halves -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((2:ℝ) * ((n 1) - (n 0))) = ((s 1) - (s 0))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 0 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 1) (g.valR s u 30) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (2:ℝ) _ _ _ (Graph.row wf s u 13 30 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 30 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 32 49 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 33 50 (.bin .mul 47 49) rfl rfl) (Graph.row wf s u 34 51 (.bin .mul 48 50) rfl rfl) (Graph.row wf s u 35 52 (.bin .sub 30 48) rfl rfl) (Graph.row wf s u 36 53 (.bin .mul 0 52) rfl rfl) (Graph.row wf s u 37 54 (.bin .add 51 53) rfl rfl) (Graph.row wf s u 38 55 (.bin .mul 1 48) rfl rfl) (Graph.row wf s u 39 56 (.bin .mul 50 52) rfl rfl) (Graph.row wf s u 40 57 (.bin .add 55 56) rfl rfl) (by norm_num) rfl rfl rfl

theorem core3 (s0 s1 x29 x30 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x61 : ℝ)
    (ex29 : x29 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = (x44 * x44))
    (ex46 : x46 = (x45 - x44))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (s0 + s1))
    (ex50 : x50 = (x47 * x49))
    (ex51 : x51 = (x48 * x50))
    (ex52 : x52 = (x30 - x48))
    (ex53 : x53 = (s0 * x52))
    (ex54 : x54 = (x51 + x53))
    (ex55 : x55 = (s1 * x48))
    (ex56 : x56 = (x50 * x52))
    (ex57 : x57 = (x55 + x56))
    (ex61 : x61 = ((4194305:ℤ):ℝ)/((4194304:ℕ):ℝ))
    (g0 : x29 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g2 : x61 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    : x54 < x57 := by
  have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex29
  have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex30
  have h2 : (0:ℝ) ≤ -4194305/4194304 + s1 := by linear_combination g2 - ex61
  have h30 : x46 = -x44 + x44^(2:ℕ) := by linear_combination ex46 + ex45
  have h31 : x48 = -1/2*x44 + 1/2*x44^(2:ℕ) := by linear_combination ex48 + (x47)*h30 + (-x44 + x44^(2:ℕ))*ex47
  have h32 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
  have h33 : x51 = -1/4*s0*x44 + 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex51 + (x50)*h31 + (-1/2*x44 + 1/2*x44^(2:ℕ))*h32
  have h34 : x52 = 1 + 1/2*x44 - 1/2*x44^(2:ℕ) := by linear_combination ex52 + ex30 - h31
  have h35 : x53 = s0 + 1/2*s0*x44 - 1/2*s0*x44^(2:ℕ) := by linear_combination ex53 + (s0)*h34
  have h36 : x54 = s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex54 + h33 + h35
  have h37 : x55 = -1/2*s1*x44 + 1/2*s1*x44^(2:ℕ) := by linear_combination ex55 + (s1)*h31
  have h38 : x56 = 1/2*s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) + 1/2*s1 + 1/4*s1*x44 - 1/4*s1*x44^(2:ℕ) := by linear_combination ex56 + (x52)*h32 + (1/2*s0 + 1/2*s1)*h34
  have h39 : x57 = 1/2*s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) + 1/2*s1 - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex57 + h37 + h38
  have h40 : (0:ℝ) < s1 := by linear_combination h2
  have h41 : (0:ℝ) < -1/2*s0 + 1/2*s1 := by linear_combination 1/8388610*h40 + 2097152/4194305*(mul_nonneg h0 h2) + 2097152/4194305*(mul_nonneg h40.le h1)
  have h42 : x54 < x57 := by linear_combination h41 + h36 - h39
  exact h42

/-- endpoints remain ordered -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 0) < (n 1)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 29) (g.valR s u 30) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 61) (Graph.row wf s u 12 29 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 13 30 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 28 45 (.bin .mul 44 44) rfl rfl) (Graph.row wf s u 29 46 (.bin .sub 45 44) rfl rfl) (Graph.row wf s u 30 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 31 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 32 49 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 33 50 (.bin .mul 47 49) rfl rfl) (Graph.row wf s u 34 51 (.bin .mul 48 50) rfl rfl) (Graph.row wf s u 35 52 (.bin .sub 30 48) rfl rfl) (Graph.row wf s u 36 53 (.bin .mul 0 52) rfl rfl) (Graph.row wf s u 37 54 (.bin .add 51 53) rfl rfl) (Graph.row wf s u 38 55 (.bin .mul 1 48) rfl rfl) (Graph.row wf s u 39 56 (.bin .mul 50 52) rfl rfl) (Graph.row wf s u 40 57 (.bin .add 55 56) rfl rfl) (Graph.row wf s u 44 61 (.lit 0x3ff0000040000000 (4194305) 4194304) rfl rfl) (h.get 0 ⟨.ge, 0, 29⟩ rfl) (h.get 1 ⟨.le, 0, 30⟩ rfl) (h.get 2 ⟨.ge, 1, 61⟩ rfl)

theorem core4 (s0 s1 u12 x29 x30 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x61 : ℝ)
    (ex29 : x29 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex42 : x42 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex43a : x41 < x29 → x43 = x42)
    (ex43b : x29 ≤ x41 → x43 = x29)
    (ex44a : x29 < x41 → x44 = x30)
    (ex44b : x41 ≤ x29 → x44 = x43)
    (ex45 : x45 = (x44 * x44))
    (ex46 : x46 = (x45 - x44))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (s0 + s1))
    (ex50 : x50 = (x47 * x49))
    (ex51 : x51 = (x48 * x50))
    (ex52 : x52 = (x30 - x48))
    (ex53 : x53 = (s0 * x52))
    (ex54 : x54 = (x51 + x53))
    (ex61 : x61 = ((4194305:ℤ):ℝ)/((4194304:ℕ):ℝ))
    (g0 : x29 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g2 : x61 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    : s0 ≤ x54 := by
  rcases lt_or_ge x29 u12 with c0 | c0
  · rcases lt_or_ge x29 x41 with c1 | c1
    · have h47 : x44 = 1 := by linear_combination (ex44a c1) + ex30
      have h48 : x45 = 1 := by linear_combination ex45 + (x44)*h47 + (1)*h47
      have h49 : x46 = 0 := by linear_combination ex46 + h48 - h47
      have h50 : x48 = 0 := by linear_combination ex48 + (x47)*h49 + (0)*ex47
      have h51 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
      have h52 : x51 = 0 := by linear_combination ex51 + (x50)*h50 + (0)*h51
      have h53 : x52 = 1 := by linear_combination ex52 + ex30 - h50
      have h54 : x53 = s0 := by linear_combination ex53 + (s0)*h53
      have h55 : x54 = s0 := by linear_combination ex54 + h52 + h54
      have h56 : (0:ℝ) ≤ 0 := by norm_num
      have h57 : s0 ≤ x54 := by linear_combination h56 - h55
      exact h57
    · rcases lt_or_ge x41 x29 with c2 | c2
      · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex29
        have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex30
        have h2 : (0:ℝ) ≤ -4194305/4194304 + s1 := by linear_combination g2 - ex61
        have h48 : x43 = -1 := by linear_combination (ex43a c2) + ex42
        have h49 : x44 = -1 := by linear_combination (ex44b c1) + h48
        have h50 : x45 = 1 := by linear_combination ex45 + (x44)*h49 + (-1)*h49
        have h51 : x46 = 2 := by linear_combination ex46 + h50 - h49
        have h52 : x48 = 1 := by linear_combination ex48 + (x47)*h51 + (2)*ex47
        have h53 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h54 : x51 = 1/2*s0 + 1/2*s1 := by linear_combination ex51 + (x50)*h52 + (1)*h53
        have h55 : x52 = 0 := by linear_combination ex52 + ex30 - h52
        have h56 : x53 = 0 := by linear_combination ex53 + (s0)*h55
        have h57 : x54 = 1/2*s0 + 1/2*s1 := by linear_combination ex54 + h54 + h56
        have h70 : (0:ℝ) < s1 := by linear_combination h2
        have h71 : (0:ℝ) ≤ -1/2*s0 + 1/2*s1 := by linear_combination 1/8388610*h70 + 2097152/4194305*(mul_nonneg h0 h2) + 2097152/4194305*(mul_nonneg h70.le h1)
        have h72 : s0 ≤ x54 := by linear_combination h71 - h57
        exact h72
      · have h61 : x43 = 0 := by linear_combination (ex43b c2) + ex29
        have h62 : x44 = 0 := by linear_combination (ex44b c1) + h61
        have h63 : x45 = 0 := by linear_combination ex45 + (x44)*h62 + (0)*h62
        have h64 : x46 = 0 := by linear_combination ex46 + h63 - h62
        have h65 : x48 = 0 := by linear_combination ex48 + (x47)*h64 + (0)*ex47
        have h66 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h67 : x51 = 0 := by linear_combination ex51 + (x50)*h65 + (0)*h66
        have h68 : x52 = 1 := by linear_combination ex52 + ex30 - h65
        have h69 : x53 = s0 := by linear_combination ex53 + (s0)*h68
        have h70 : x54 = s0 := by linear_combination ex54 + h67 + h69
        have h71 : (0:ℝ) ≤ 0 := by norm_num
        have h72 : s0 ≤ x54 := by linear_combination h71 - h70
        exact h72
  · rcases lt_or_ge x29 x41 with c1 | c1
    · have h47 : x44 = 1 := by linear_combination (ex44a c1) + ex30
      have h48 : x45 = 1 := by linear_combination ex45 + (x44)*h47 + (1)*h47
      have h49 : x46 = 0 := by linear_combination ex46 + h48 - h47
      have h50 : x48 = 0 := by linear_combination ex48 + (x47)*h49 + (0)*ex47
      have h51 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
      have h52 : x51 = 0 := by linear_combination ex51 + (x50)*h50 + (0)*h51
      have h53 : x52 = 1 := by linear_combination ex52 + ex30 - h50
      have h54 : x53 = s0 := by linear_combination ex53 + (s0)*h53
      have h55 : x54 = s0 := by linear_combination ex54 + h52 + h54
      have h56 : (0:ℝ) ≤ 0 := by norm_num
      have h57 : s0 ≤ x54 := by linear_combination h56 - h55
      exact h57
    · rcases lt_or_ge x41 x29 with c2 | c2
      · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex29
        have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex30
        have h2 : (0:ℝ) ≤ -4194305/4194304 + s1 := by linear_combination g2 - ex61
        have h48 : x43 = -1 := by linear_combination (ex43a c2) + ex42
        have h49 : x44 = -1 := by linear_combination (ex44b c1) + h48
        have h50 : x45 = 1 := by linear_combination ex45 + (x44)*h49 + (-1)*h49
        have h51 : x46 = 2 := by linear_combination ex46 + h50 - h49
        have h52 : x48 = 1 := by linear_combination ex48 + (x47)*h51 + (2)*ex47
        have h53 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h54 : x51 = 1/2*s0 + 1/2*s1 := by linear_combination ex51 + (x50)*h52 + (1)*h53
        have h55 : x52 = 0 := by linear_combination ex52 + ex30 - h52
        have h56 : x53 = 0 := by linear_combination ex53 + (s0)*h55
        have h57 : x54 = 1/2*s0 + 1/2*s1 := by linear_combination ex54 + h54 + h56
        have h70 : (0:ℝ) < s1 := by linear_combination h2
        have h71 : (0:ℝ) ≤ -1/2*s0 + 1/2*s1 := by linear_combination 1/8388610*h70 + 2097152/4194305*(mul_nonneg h0 h2) + 2097152/4194305*(mul_nonneg h70.le h1)
        have h72 : s0 ≤ x54 := by linear_combination h71 - h57
        exact h72
      · have h61 : x43 = 0 := by linear_combination (ex43b c2) + ex29
        have h62 : x44 = 0 := by linear_combination (ex44b c1) + h61
        have h63 : x45 = 0 := by linear_combination ex45 + (x44)*h62 + (0)*h62
        have h64 : x46 = 0 := by linear_combination ex46 + h63 - h62
        have h65 : x48 = 0 := by linear_combination ex48 + (x47)*h64 + (0)*ex47
        have h66 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h67 : x51 = 0 := by linear_combination ex51 + (x50)*h65 + (0)*h66
        have h68 : x52 = 1 := by linear_combination ex52 + ex30 - h65
        have h69 : x53 = s0 := by linear_combination ex53 + (s0)*h68
        have h70 : x54 = s0 := by linear_combination ex54 + h67 + h69
        have h71 : (0:ℝ) ≤ 0 := by norm_num
        have h72 : s0 ≤ x54 := by linear_combination h71 - h70
        exact h72

/-- lower time never decreases -/
def Fact4 (s u n : Nat → ℝ) : Prop := (s 0) ≤ (n 0)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 0 rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 15) (g.valR s u 29) (g.valR s u 30) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 61) (Graph.row wf s u 12 29 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 13 30 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 25 42 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 43 (.ite .lt 41 29 42 29) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 26 43 (.ite .lt 41 29 42 29) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 27 44 (.ite .gt 41 29 30 43) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 27 44 (.ite .gt 41 29 30 43) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 28 45 (.bin .mul 44 44) rfl rfl) (Graph.row wf s u 29 46 (.bin .sub 45 44) rfl rfl) (Graph.row wf s u 30 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 31 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 32 49 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 33 50 (.bin .mul 47 49) rfl rfl) (Graph.row wf s u 34 51 (.bin .mul 48 50) rfl rfl) (Graph.row wf s u 35 52 (.bin .sub 30 48) rfl rfl) (Graph.row wf s u 36 53 (.bin .mul 0 52) rfl rfl) (Graph.row wf s u 37 54 (.bin .add 51 53) rfl rfl) (Graph.row wf s u 44 61 (.lit 0x3ff0000040000000 (4194305) 4194304) rfl rfl) (h.get 0 ⟨.ge, 0, 29⟩ rfl) (h.get 1 ⟨.le, 0, 30⟩ rfl) (h.get 2 ⟨.ge, 1, 61⟩ rfl)

theorem core5 (s0 s1 u12 x29 x30 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x52 x55 x56 x57 x61 : ℝ)
    (ex29 : x29 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex42 : x42 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex43a : x41 < x29 → x43 = x42)
    (ex43b : x29 ≤ x41 → x43 = x29)
    (ex44a : x29 < x41 → x44 = x30)
    (ex44b : x41 ≤ x29 → x44 = x43)
    (ex45 : x45 = (x44 * x44))
    (ex46 : x46 = (x45 - x44))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (s0 + s1))
    (ex50 : x50 = (x47 * x49))
    (ex52 : x52 = (x30 - x48))
    (ex55 : x55 = (s1 * x48))
    (ex56 : x56 = (x50 * x52))
    (ex57 : x57 = (x55 + x56))
    (ex61 : x61 = ((4194305:ℤ):ℝ)/((4194304:ℕ):ℝ))
    (g0 : x29 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g2 : x61 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    : x57 ≤ s1 := by
  rcases lt_or_ge x29 u12 with c0 | c0
  · rcases lt_or_ge x29 x41 with c1 | c1
    · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex29
      have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex30
      have h2 : (0:ℝ) ≤ -4194305/4194304 + s1 := by linear_combination g2 - ex61
      have h47 : x44 = 1 := by linear_combination (ex44a c1) + ex30
      have h48 : x45 = 1 := by linear_combination ex45 + (x44)*h47 + (1)*h47
      have h49 : x46 = 0 := by linear_combination ex46 + h48 - h47
      have h50 : x48 = 0 := by linear_combination ex48 + (x47)*h49 + (0)*ex47
      have h51 : x55 = 0 := by linear_combination ex55 + (s1)*h50
      have h52 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
      have h53 : x52 = 1 := by linear_combination ex52 + ex30 - h50
      have h54 : x56 = 1/2*s0 + 1/2*s1 := by linear_combination ex56 + (x52)*h52 + (1/2*s0 + 1/2*s1)*h53
      have h55 : x57 = 1/2*s0 + 1/2*s1 := by linear_combination ex57 + h51 + h54
      have h56 : (0:ℝ) < s1 := by linear_combination h2
      have h69 : (0:ℝ) ≤ -1/2*s0 + 1/2*s1 := by linear_combination 1/8388610*h56 + 2097152/4194305*(mul_nonneg h56.le h1) + 2097152/4194305*(mul_nonneg h0 h2)
      have h70 : x57 ≤ s1 := by linear_combination h69 + h55
      exact h70
    · rcases lt_or_ge x41 x29 with c2 | c2
      · have h48 : x43 = -1 := by linear_combination (ex43a c2) + ex42
        have h49 : x44 = -1 := by linear_combination (ex44b c1) + h48
        have h50 : x45 = 1 := by linear_combination ex45 + (x44)*h49 + (-1)*h49
        have h51 : x46 = 2 := by linear_combination ex46 + h50 - h49
        have h52 : x48 = 1 := by linear_combination ex48 + (x47)*h51 + (2)*ex47
        have h53 : x55 = s1 := by linear_combination ex55 + (s1)*h52
        have h54 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h55 : x52 = 0 := by linear_combination ex52 + ex30 - h52
        have h56 : x56 = 0 := by linear_combination ex56 + (x52)*h54 + (1/2*s0 + 1/2*s1)*h55
        have h57 : x57 = s1 := by linear_combination ex57 + h53 + h56
        have h58 : (0:ℝ) ≤ 0 := by norm_num
        have h59 : x57 ≤ s1 := by linear_combination h58 + h57
        exact h59
      · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex29
        have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex30
        have h2 : (0:ℝ) ≤ -4194305/4194304 + s1 := by linear_combination g2 - ex61
        have h61 : x43 = 0 := by linear_combination (ex43b c2) + ex29
        have h62 : x44 = 0 := by linear_combination (ex44b c1) + h61
        have h63 : x45 = 0 := by linear_combination ex45 + (x44)*h62 + (0)*h62
        have h64 : x46 = 0 := by linear_combination ex46 + h63 - h62
        have h65 : x48 = 0 := by linear_combination ex48 + (x47)*h64 + (0)*ex47
        have h66 : x55 = 0 := by linear_combination ex55 + (s1)*h65
        have h67 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h68 : x52 = 1 := by linear_combination ex52 + ex30 - h65
        have h69 : x56 = 1/2*s0 + 1/2*s1 := by linear_combination ex56 + (x52)*h67 + (1/2*s0 + 1/2*s1)*h68
        have h70 : x57 = 1/2*s0 + 1/2*s1 := by linear_combination ex57 + h66 + h69
        have h71 : (0:ℝ) < s1 := by linear_combination h2
        have h72 : (0:ℝ) ≤ -1/2*s0 + 1/2*s1 := by linear_combination 1/8388610*h71 + 2097152/4194305*(mul_nonneg h71.le h1) + 2097152/4194305*(mul_nonneg h0 h2)
        have h73 : x57 ≤ s1 := by linear_combination h72 + h70
        exact h73
  · rcases lt_or_ge x29 x41 with c1 | c1
    · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex29
      have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex30
      have h2 : (0:ℝ) ≤ -4194305/4194304 + s1 := by linear_combination g2 - ex61
      have h47 : x44 = 1 := by linear_combination (ex44a c1) + ex30
      have h48 : x45 = 1 := by linear_combination ex45 + (x44)*h47 + (1)*h47
      have h49 : x46 = 0 := by linear_combination ex46 + h48 - h47
      have h50 : x48 = 0 := by linear_combination ex48 + (x47)*h49 + (0)*ex47
      have h51 : x55 = 0 := by linear_combination ex55 + (s1)*h50
      have h52 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
      have h53 : x52 = 1 := by linear_combination ex52 + ex30 - h50
      have h54 : x56 = 1/2*s0 + 1/2*s1 := by linear_combination ex56 + (x52)*h52 + (1/2*s0 + 1/2*s1)*h53
      have h55 : x57 = 1/2*s0 + 1/2*s1 := by linear_combination ex57 + h51 + h54
      have h56 : (0:ℝ) < s1 := by linear_combination h2
      have h69 : (0:ℝ) ≤ -1/2*s0 + 1/2*s1 := by linear_combination 1/8388610*h56 + 2097152/4194305*(mul_nonneg h56.le h1) + 2097152/4194305*(mul_nonneg h0 h2)
      have h70 : x57 ≤ s1 := by linear_combination h69 + h55
      exact h70
    · rcases lt_or_ge x41 x29 with c2 | c2
      · have h48 : x43 = -1 := by linear_combination (ex43a c2) + ex42
        have h49 : x44 = -1 := by linear_combination (ex44b c1) + h48
        have h50 : x45 = 1 := by linear_combination ex45 + (x44)*h49 + (-1)*h49
        have h51 : x46 = 2 := by linear_combination ex46 + h50 - h49
        have h52 : x48 = 1 := by linear_combination ex48 + (x47)*h51 + (2)*ex47
        have h53 : x55 = s1 := by linear_combination ex55 + (s1)*h52
        have h54 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h55 : x52 = 0 := by linear_combination ex52 + ex30 - h52
        have h56 : x56 = 0 := by linear_combination ex56 + (x52)*h54 + (1/2*s0 + 1/2*s1)*h55
        have h57 : x57 = s1 := by linear_combination ex57 + h53 + h56
        have h58 : (0:ℝ) ≤ 0 := by norm_num
        have h59 : x57 ≤ s1 := by linear_combination h58 + h57
        exact h59
      · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex29
        have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex30
        have h2 : (0:ℝ) ≤ -4194305/4194304 + s1 := by linear_combination g2 - ex61
        have h61 : x43 = 0 := by linear_combination (ex43b c2) + ex29
        have h62 : x44 = 0 := by linear_combination (ex44b c1) + h61
        have h63 : x45 = 0 := by linear_combination ex45 + (x44)*h62 + (0)*h62
        have h64 : x46 = 0 := by linear_combination ex46 + h63 - h62
        have h65 : x48 = 0 := by linear_combination ex48 + (x47)*h64 + (0)*ex47
        have h66 : x55 = 0 := by linear_combination ex55 + (s1)*h65
        have h67 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h68 : x52 = 1 := by linear_combination ex52 + ex30 - h65
        have h69 : x56 = 1/2*s0 + 1/2*s1 := by linear_combination ex56 + (x52)*h67 + (1/2*s0 + 1/2*s1)*h68
        have h70 : x57 = 1/2*s0 + 1/2*s1 := by linear_combination ex57 + h66 + h69
        have h71 : (0:ℝ) < s1 := by linear_combination h2
        have h72 : (0:ℝ) ≤ -1/2*s0 + 1/2*s1 := by linear_combination 1/8388610*h71 + 2097152/4194305*(mul_nonneg h71.le h1) + 2097152/4194305*(mul_nonneg h0 h2)
        have h73 : x57 ≤ s1 := by linear_combination h72 + h70
        exact h73

/-- upper time never increases -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (s 1)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 1 rfl)]
  exact core5 (g.valR s u 0) (g.valR s u 1) (g.valR s u 15) (g.valR s u 29) (g.valR s u 30) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 52) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 61) (Graph.row wf s u 12 29 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 13 30 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 25 42 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 43 (.ite .lt 41 29 42 29) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 26 43 (.ite .lt 41 29 42 29) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 27 44 (.ite .gt 41 29 30 43) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 27 44 (.ite .gt 41 29 30 43) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 28 45 (.bin .mul 44 44) rfl rfl) (Graph.row wf s u 29 46 (.bin .sub 45 44) rfl rfl) (Graph.row wf s u 30 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 31 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 32 49 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 33 50 (.bin .mul 47 49) rfl rfl) (Graph.row wf s u 35 52 (.bin .sub 30 48) rfl rfl) (Graph.row wf s u 38 55 (.bin .mul 1 48) rfl rfl) (Graph.row wf s u 39 56 (.bin .mul 50 52) rfl rfl) (Graph.row wf s u 40 57 (.bin .add 55 56) rfl rfl) (Graph.row wf s u 44 61 (.lit 0x3ff0000040000000 (4194305) 4194304) rfl rfl) (h.get 0 ⟨.ge, 0, 29⟩ rfl) (h.get 1 ⟨.le, 0, 30⟩ rfl) (h.get 2 ⟨.ge, 1, 61⟩ rfl)

theorem core6 (s0 s1 u12 x29 x30 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 y0 y1 y2 y3 : ℝ)
    (ex29 : x29 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex42 : x42 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex43a : x41 < x29 → x43 = x42)
    (ex43b : x29 ≤ x41 → x43 = x29)
    (ex44a : x29 < x41 → x44 = x30)
    (ex44b : x41 ≤ x29 → x44 = x43)
    (ex45 : x45 = (x44 * x44))
    (ex46 : x46 = (x45 - x44))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (s0 + s1))
    (ex50 : x50 = (x47 * x49))
    (ex51 : x51 = (x48 * x50))
    (ex52 : x52 = (x30 - x48))
    (ex53 : x53 = (s0 * x52))
    (ex54 : x54 = (x51 + x53))
    (ex55 : x55 = (s1 * x48))
    (ex56 : x56 = (x50 * x52))
    (ex57 : x57 = (x55 + x56))
    (ey0 : y0 = (x54 - s0))
    (ey1 : y1 = (s1 - x57))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y2 = y3 := by
  rcases lt_or_ge x29 u12 with c0 | c0
  · rcases lt_or_ge x29 x41 with c1 | c1
    · have h47 : x44 = 1 := by linear_combination (ex44a c1) + ex30
      have h48 : x45 = 1 := by linear_combination ex45 + (x44)*h47 + (1)*h47
      have h49 : x46 = 0 := by linear_combination ex46 + h48 - h47
      have h50 : x48 = 0 := by linear_combination ex48 + (x47)*h49 + (0)*ex47
      have h51 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
      have h52 : x51 = 0 := by linear_combination ex51 + (x50)*h50 + (0)*h51
      have h53 : x52 = 1 := by linear_combination ex52 + ex30 - h50
      have h54 : x53 = s0 := by linear_combination ex53 + (s0)*h53
      have h55 : x54 = s0 := by linear_combination ex54 + h52 + h54
      have h56 : x55 = 0 := by linear_combination ex55 + (s1)*h50
      have h57 : x56 = 1/2*s0 + 1/2*s1 := by linear_combination ex56 + (x52)*h51 + (1/2*s0 + 1/2*s1)*h53
      have h58 : x57 = 1/2*s0 + 1/2*s1 := by linear_combination ex57 + h56 + h57
      have h59 : y0 = 0 := by linear_combination ey0 + h55
      have h60 : y1 = -1/2*s0 + 1/2*s1 := by linear_combination ey1 - h58
      have h61 : y2 = 0 := by linear_combination ey2 + (y1)*h59 + (0)*h60
      have h62 : y2 = y3 := by linear_combination h61 - ey3
      exact h62
    · rcases lt_or_ge x41 x29 with c2 | c2
      · have h48 : x43 = -1 := by linear_combination (ex43a c2) + ex42
        have h49 : x44 = -1 := by linear_combination (ex44b c1) + h48
        have h50 : x45 = 1 := by linear_combination ex45 + (x44)*h49 + (-1)*h49
        have h51 : x46 = 2 := by linear_combination ex46 + h50 - h49
        have h52 : x48 = 1 := by linear_combination ex48 + (x47)*h51 + (2)*ex47
        have h53 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h54 : x51 = 1/2*s0 + 1/2*s1 := by linear_combination ex51 + (x50)*h52 + (1)*h53
        have h55 : x52 = 0 := by linear_combination ex52 + ex30 - h52
        have h56 : x53 = 0 := by linear_combination ex53 + (s0)*h55
        have h57 : x54 = 1/2*s0 + 1/2*s1 := by linear_combination ex54 + h54 + h56
        have h58 : x55 = s1 := by linear_combination ex55 + (s1)*h52
        have h59 : x56 = 0 := by linear_combination ex56 + (x52)*h53 + (1/2*s0 + 1/2*s1)*h55
        have h60 : x57 = s1 := by linear_combination ex57 + h58 + h59
        have h61 : y0 = -1/2*s0 + 1/2*s1 := by linear_combination ey0 + h57
        have h62 : y1 = 0 := by linear_combination ey1 - h60
        have h63 : y2 = 0 := by linear_combination ey2 + (y1)*h61 + (-1/2*s0 + 1/2*s1)*h62
        have h64 : y2 = y3 := by linear_combination h63 - ey3
        exact h64
      · have h61 : x43 = 0 := by linear_combination (ex43b c2) + ex29
        have h62 : x44 = 0 := by linear_combination (ex44b c1) + h61
        have h63 : x45 = 0 := by linear_combination ex45 + (x44)*h62 + (0)*h62
        have h64 : x46 = 0 := by linear_combination ex46 + h63 - h62
        have h65 : x48 = 0 := by linear_combination ex48 + (x47)*h64 + (0)*ex47
        have h66 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h67 : x51 = 0 := by linear_combination ex51 + (x50)*h65 + (0)*h66
        have h68 : x52 = 1 := by linear_combination ex52 + ex30 - h65
        have h69 : x53 = s0 := by linear_combination ex53 + (s0)*h68
        have h70 : x54 = s0 := by linear_combination ex54 + h67 + h69
        have h71 : x55 = 0 := by linear_combination ex55 + (s1)*h65
        have h72 : x56 = 1/2*s0 + 1/2*s1 := by linear_combination ex56 + (x52)*h66 + (1/2*s0 + 1/2*s1)*h68
        have h73 : x57 = 1/2*s0 + 1/2*s1 := by linear_combination ex57 + h71 + h72
        have h74 : y0 = 0 := by linear_combination ey0 + h70
        have h75 : y1 = -1/2*s0 + 1/2*s1 := by linear_combination ey1 - h73
        have h76 : y2 = 0 := by linear_combination ey2 + (y1)*h74 + (0)*h75
        have h77 : y2 = y3 := by linear_combination h76 - ey3
        exact h77
  · rcases lt_or_ge x29 x41 with c1 | c1
    · have h47 : x44 = 1 := by linear_combination (ex44a c1) + ex30
      have h48 : x45 = 1 := by linear_combination ex45 + (x44)*h47 + (1)*h47
      have h49 : x46 = 0 := by linear_combination ex46 + h48 - h47
      have h50 : x48 = 0 := by linear_combination ex48 + (x47)*h49 + (0)*ex47
      have h51 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
      have h52 : x51 = 0 := by linear_combination ex51 + (x50)*h50 + (0)*h51
      have h53 : x52 = 1 := by linear_combination ex52 + ex30 - h50
      have h54 : x53 = s0 := by linear_combination ex53 + (s0)*h53
      have h55 : x54 = s0 := by linear_combination ex54 + h52 + h54
      have h56 : x55 = 0 := by linear_combination ex55 + (s1)*h50
      have h57 : x56 = 1/2*s0 + 1/2*s1 := by linear_combination ex56 + (x52)*h51 + (1/2*s0 + 1/2*s1)*h53
      have h58 : x57 = 1/2*s0 + 1/2*s1 := by linear_combination ex57 + h56 + h57
      have h59 : y0 = 0 := by linear_combination ey0 + h55
      have h60 : y1 = -1/2*s0 + 1/2*s1 := by linear_combination ey1 - h58
      have h61 : y2 = 0 := by linear_combination ey2 + (y1)*h59 + (0)*h60
      have h62 : y2 = y3 := by linear_combination h61 - ey3
      exact h62
    · rcases lt_or_ge x41 x29 with c2 | c2
      · have h48 : x43 = -1 := by linear_combination (ex43a c2) + ex42
        have h49 : x44 = -1 := by linear_combination (ex44b c1) + h48
        have h50 : x45 = 1 := by linear_combination ex45 + (x44)*h49 + (-1)*h49
        have h51 : x46 = 2 := by linear_combination ex46 + h50 - h49
        have h52 : x48 = 1 := by linear_combination ex48 + (x47)*h51 + (2)*ex47
        have h53 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h54 : x51 = 1/2*s0 + 1/2*s1 := by linear_combination ex51 + (x50)*h52 + (1)*h53
        have h55 : x52 = 0 := by linear_combination ex52 + ex30 - h52
        have h56 : x53 = 0 := by linear_combination ex53 + (s0)*h55
        have h57 : x54 = 1/2*s0 + 1/2*s1 := by linear_combination ex54 + h54 + h56
        have h58 : x55 = s1 := by linear_combination ex55 + (s1)*h52
        have h59 : x56 = 0 := by linear_combination ex56 + (x52)*h53 + (1/2*s0 + 1/2*s1)*h55
        have h60 : x57 = s1 := by linear_combination ex57 + h58 + h59
        have h61 : y0 = -1/2*s0 + 1/2*s1 := by linear_combination ey0 + h57
        have h62 : y1 = 0 := by linear_combination ey1 - h60
        have h63 : y2 = 0 := by linear_combination ey2 + (y1)*h61 + (-1/2*s0 + 1/2*s1)*h62
        have h64 : y2 = y3 := by linear_combination h63 - ey3
        exact h64
      · have h61 : x43 = 0 := by linear_combination (ex43b c2) + ex29
        have h62 : x44 = 0 := by linear_combination (ex44b c1) + h61
        have h63 : x45 = 0 := by linear_combination ex45 + (x44)*h62 + (0)*h62
        have h64 : x46 = 0 := by linear_combination ex46 + h63 - h62
        have h65 : x48 = 0 := by linear_combination ex48 + (x47)*h64 + (0)*ex47
        have h66 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h67 : x51 = 0 := by linear_combination ex51 + (x50)*h65 + (0)*h66
        have h68 : x52 = 1 := by linear_combination ex52 + ex30 - h65
        have h69 : x53 = s0 := by linear_combination ex53 + (s0)*h68
        have h70 : x54 = s0 := by linear_combination ex54 + h67 + h69
        have h71 : x55 = 0 := by linear_combination ex55 + (s1)*h65
        have h72 : x56 = 1/2*s0 + 1/2*s1 := by linear_combination ex56 + (x52)*h66 + (1/2*s0 + 1/2*s1)*h68
        have h73 : x57 = 1/2*s0 + 1/2*s1 := by linear_combination ex57 + h71 + h72
        have h74 : y0 = 0 := by linear_combination ey0 + h70
        have h75 : y1 = -1/2*s0 + 1/2*s1 := by linear_combination ey1 - h73
        have h76 : y2 = 0 := by linear_combination ey2 + (y1)*h74 + (0)*h75
        have h77 : y2 = y3 := by linear_combination h76 - ey3
        exact h77

/-- one endpoint stays fixed -/
def Fact6 (s u n : Nat → ℝ) : Prop := (((n 0) - (s 0)) * ((s 1) - (n 1))) = (0:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core6 (g.valR s u 0) (g.valR s u 1) (g.valR s u 15) (g.valR s u 29) (g.valR s u 30) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) _ _ _ (0:ℝ) (Graph.row wf s u 12 29 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 13 30 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 25 42 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 43 (.ite .lt 41 29 42 29) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 26 43 (.ite .lt 41 29 42 29) rfl rfl) (not_lt.2 h)) (fun h => ite_yes (Graph.row wf s u 27 44 (.ite .gt 41 29 30 43) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 27 44 (.ite .gt 41 29 30 43) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 28 45 (.bin .mul 44 44) rfl rfl) (Graph.row wf s u 29 46 (.bin .sub 45 44) rfl rfl) (Graph.row wf s u 30 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 31 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 32 49 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 33 50 (.bin .mul 47 49) rfl rfl) (Graph.row wf s u 34 51 (.bin .mul 48 50) rfl rfl) (Graph.row wf s u 35 52 (.bin .sub 30 48) rfl rfl) (Graph.row wf s u 36 53 (.bin .mul 0 52) rfl rfl) (Graph.row wf s u 37 54 (.bin .add 51 53) rfl rfl) (Graph.row wf s u 38 55 (.bin .mul 1 48) rfl rfl) (Graph.row wf s u 39 56 (.bin .mul 50 52) rfl rfl) (Graph.row wf s u 40 57 (.bin .add 55 56) rfl rfl) rfl rfl rfl (by norm_num)

theorem core7 (s0 s1 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x61 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 : ℝ)
    (ex17 : x17 = (u3 - u0))
    (ex18 : x18 = (u4 - u1))
    (ex19 : x19 = (u5 - u2))
    (ex20 : x20 = (u9 - u6))
    (ex21 : x21 = (u10 - u7))
    (ex22 : x22 = (u11 - u8))
    (ex23 : x23 = (x17 * x17))
    (ex24 : x24 = (x18 * x18))
    (ex25 : x25 = (x23 + x24))
    (ex26 : x26 = (x19 * x19))
    (ex27 : x27 = (x25 + x26))
    (ex28 : x28 = √x27)
    (ex29 : x29 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31a : x29 < u12 → x31 = x30)
    (ex31b : u12 ≤ x29 → x31 = x29)
    (ex32 : x32 = (x28 - u12))
    (ex33 : x33 = (x17 * x20))
    (ex34 : x34 = (x18 * x21))
    (ex35 : x35 = (x33 + x34))
    (ex36 : x36 = (x19 * x22))
    (ex37 : x37 = (x35 + x36))
    (ex38 : x38 = (x31 * x32))
    (ex39 : x39 = (x30 - x31))
    (ex40 : x40 = (x37 * x39))
    (ex41 : x41 = (x38 + x40))
    (ex42 : x42 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex43a : x41 < x29 → x43 = x42)
    (ex44a : x29 < x41 → x44 = x30)
    (ex44b : x41 ≤ x29 → x44 = x43)
    (ex45 : x45 = (x44 * x44))
    (ex46 : x46 = (x45 - x44))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (s0 + s1))
    (ex50 : x50 = (x47 * x49))
    (ex51 : x51 = (x48 * x50))
    (ex52 : x52 = (x30 - x48))
    (ex53 : x53 = (s0 * x52))
    (ex54 : x54 = (x51 + x53))
    (ex61 : x61 = ((4194305:ℤ):ℝ)/((4194304:ℕ):ℝ))
    (g0 : x29 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g2 : x61 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u3 - u0))
    (ey1 : y1 = (u4 - u1))
    (ey2 : y2 = (u5 - u2))
    (ey3 : y3 = (u9 - u6))
    (ey4 : y4 = (u10 - u7))
    (ey5 : y5 = (u11 - u8))
    (ey6 : y6 = (y0 * y0))
    (ey7 : y7 = (y1 * y1))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (y2 * y2))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = √y10)
    (ey12 : y12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey13 : y13 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey14a : y12 < u12 → y14 = y13)
    (ey14b : u12 ≤ y12 → y14 = y12)
    (ey15 : y15 = (y11 - u12))
    (ey16 : y16 = (y0 * y3))
    (ey17 : y17 = (y1 * y4))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y2 * y5))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (y14 * y15))
    (ey22 : y22 = (y13 - y14))
    (ey23 : y23 = (y20 * y22))
    (ey24 : y24 = (y21 + y23))
    (ey25 : y25 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey26a : y24 < y12 → y26 = y25)
    (ey26b : y12 ≤ y24 → y26 = y12)
    (ey27a : y12 < y24 → y27 = y13)
    (ey27b : y24 ≤ y12 → y27 = y26)
    (ey28 : y28 = (x54 - s0))
    (ey29 : y29 = (y27 * y28))
    : y29 ≤ y12 := by
  rcases lt_or_ge y12 u12 with c0 | c0
  · rcases lt_or_ge y12 y24 with c1 | c1
    · rcases lt_or_ge x29 x41 with c2 | c2
      · have h66 : y27 = 1 := by linear_combination (ey27a c1) + ey13
        have h67 : x44 = 1 := by linear_combination (ex44a c2) + ex30
        have h68 : x45 = 1 := by linear_combination ex45 + (x44)*h67 + (1)*h67
        have h69 : x46 = 0 := by linear_combination ex46 + h68 - h67
        have h70 : x48 = 0 := by linear_combination ex48 + (x47)*h69 + (0)*ex47
        have h71 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h72 : x51 = 0 := by linear_combination ex51 + (x50)*h70 + (0)*h71
        have h73 : x52 = 1 := by linear_combination ex52 + ex30 - h70
        have h74 : x53 = s0 := by linear_combination ex53 + (s0)*h73
        have h75 : x54 = s0 := by linear_combination ex54 + h72 + h74
        have h76 : y28 = 0 := by linear_combination ey28 + h75
        have h77 : y29 = 0 := by linear_combination ey29 + (y28)*h66 + (1)*h76
        have h78 : (0:ℝ) ≤ 0 := by norm_num
        have h79 : y29 ≤ y12 := by linear_combination h78 + h77 - ey12
        exact h79
      · have h28 : (0:ℝ) < u12 := by linear_combination c0 - ey12
        have h31 : x29 < u12 := by linear_combination h28 + ex29
        have h32 : x31 = 1 := by linear_combination (ex31a h31) + ex30
        have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
        have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
        have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
        have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
        have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
        have h38 : x38 = -u12 + x28 := by linear_combination ex38 + (x32)*h32 + (1)*ex32
        have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
        have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
        have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
        have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
        have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
        have h44 : x39 = 0 := by linear_combination ex39 + ex30 - h32
        have h45 : x40 = 0 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
        have h46 : x41 = -u12 + x28 := by linear_combination ex41 + h38 + h45
        have h47 : (0:ℝ) ≤ u12 - x28 := by linear_combination c2 - h46 + ex29
        have h61 : y14 = 1 := by linear_combination (ey14a c0) + ey13
        have h62 : y6 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey6 + (y0)*ey0 + (-u0 + u3)*ey0
        have h63 : y7 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u1 + u4)*ey1
        have h64 : y8 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + h62 + h63
        have h65 : y9 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey9 + (y2)*ey2 + (-u2 + u5)*ey2
        have h66 : y10 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + h64 + h65
        have h67 : y10 = x27 := by linear_combination h66 - h37
        have h68 : y11 = x28 := ey11.trans ((congrArg Real.sqrt h67).trans ex28.symm)
        have h69 : y15 = -u12 + x28 := by linear_combination ey15 + h68
        have h70 : y21 = -u12 + x28 := by linear_combination ey21 + (y15)*h61 + (1)*h69
        have h71 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y3)*ey0 + (-u0 + u3)*ey3
        have h72 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y4)*ey1 + (-u1 + u4)*ey4
        have h73 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h71 + h72
        have h74 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y5)*ey2 + (-u2 + u5)*ey5
        have h75 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h73 + h74
        have h76 : y22 = 0 := by linear_combination ey22 + ey13 - h61
        have h77 : y23 = 0 := by linear_combination ey23 + (y22)*h75 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h76
        have h78 : y24 = -u12 + x28 := by linear_combination ey24 + h70 + h77
        have h79 : (0:ℝ) < -u12 + x28 := by linear_combination c1 - ey12 + h78
        exact (lt_irrefl (0:ℝ) (by linear_combination h47 + h79)).elim
    · rcases lt_or_ge y24 y12 with c2 | c2
      · rcases lt_or_ge x29 x41 with c3 | c3
        · have h28 : (0:ℝ) < u12 := by linear_combination c0 - ey12
          have h31 : x29 < u12 := by linear_combination h28 + ex29
          have h32 : x31 = 1 := by linear_combination (ex31a h31) + ex30
          have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
          have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
          have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
          have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
          have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
          have h38 : x38 = -u12 + x28 := by linear_combination ex38 + (x32)*h32 + (1)*ex32
          have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
          have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
          have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
          have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
          have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
          have h44 : x39 = 0 := by linear_combination ex39 + ex30 - h32
          have h45 : x40 = 0 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
          have h46 : x41 = -u12 + x28 := by linear_combination ex41 + h38 + h45
          have h47 : (0:ℝ) < -u12 + x28 := by linear_combination c3 - ex29 + h46
          have h61 : y14 = 1 := by linear_combination (ey14a c0) + ey13
          have h62 : y6 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey6 + (y0)*ey0 + (-u0 + u3)*ey0
          have h63 : y7 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u1 + u4)*ey1
          have h64 : y8 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + h62 + h63
          have h65 : y9 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey9 + (y2)*ey2 + (-u2 + u5)*ey2
          have h66 : y10 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + h64 + h65
          have h67 : y10 = x27 := by linear_combination h66 - h37
          have h68 : y11 = x28 := ey11.trans ((congrArg Real.sqrt h67).trans ex28.symm)
          have h69 : y15 = -u12 + x28 := by linear_combination ey15 + h68
          have h70 : y21 = -u12 + x28 := by linear_combination ey21 + (y15)*h61 + (1)*h69
          have h71 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y3)*ey0 + (-u0 + u3)*ey3
          have h72 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y4)*ey1 + (-u1 + u4)*ey4
          have h73 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h71 + h72
          have h74 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y5)*ey2 + (-u2 + u5)*ey5
          have h75 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h73 + h74
          have h76 : y22 = 0 := by linear_combination ey22 + ey13 - h61
          have h77 : y23 = 0 := by linear_combination ey23 + (y22)*h75 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h76
          have h78 : y24 = -u12 + x28 := by linear_combination ey24 + h70 + h77
          have h80 : (0:ℝ) < u12 - x28 := by linear_combination c2 - h78 + ey12
          exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h47 + 1/2*h80)).elim
        · rcases lt_or_ge x41 x29 with c4 | c4
          · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex29
            have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex30
            have h2 : (0:ℝ) ≤ -4194305/4194304 + s1 := by linear_combination g2 - ex61
            have h67 : y26 = -1 := by linear_combination (ey26a c2) + ey25
            have h68 : y27 = -1 := by linear_combination (ey27b c1) + h67
            have h69 : x43 = -1 := by linear_combination (ex43a c4) + ex42
            have h70 : x44 = -1 := by linear_combination (ex44b c3) + h69
            have h71 : x45 = 1 := by linear_combination ex45 + (x44)*h70 + (-1)*h70
            have h72 : x46 = 2 := by linear_combination ex46 + h71 - h70
            have h73 : x48 = 1 := by linear_combination ex48 + (x47)*h72 + (2)*ex47
            have h74 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
            have h75 : x51 = 1/2*s0 + 1/2*s1 := by linear_combination ex51 + (x50)*h73 + (1)*h74
            have h76 : x52 = 0 := by linear_combination ex52 + ex30 - h73
            have h77 : x53 = 0 := by linear_combination ex53 + (s0)*h76
            have h78 : x54 = 1/2*s0 + 1/2*s1 := by linear_combination ex54 + h75 + h77
            have h79 : y28 = -1/2*s0 + 1/2*s1 := by linear_combination ey28 + h78
            have h80 : y29 = 1/2*s0 - 1/2*s1 := by linear_combination ey29 + (y28)*h68 + (-1)*h79
            have h93 : (0:ℝ) < s1 := by linear_combination h2
            have h94 : (0:ℝ) ≤ -1/2*s0 + 1/2*s1 := by linear_combination 1/8388610*h93 + 2097152/4194305*(mul_nonneg h0 h2) + 2097152/4194305*(mul_nonneg h93.le h1)
            have h95 : y29 ≤ y12 := by linear_combination h94 + h80 - ey12
            exact h95
          · have h28 : (0:ℝ) < u12 := by linear_combination c0 - ey12
            have h31 : x29 < u12 := by linear_combination h28 + ex29
            have h32 : x31 = 1 := by linear_combination (ex31a h31) + ex30
            have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
            have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
            have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
            have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
            have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
            have h38 : x38 = -u12 + x28 := by linear_combination ex38 + (x32)*h32 + (1)*ex32
            have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
            have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
            have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
            have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
            have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
            have h44 : x39 = 0 := by linear_combination ex39 + ex30 - h32
            have h45 : x40 = 0 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
            have h46 : x41 = -u12 + x28 := by linear_combination ex41 + h38 + h45
            have h48 : (0:ℝ) ≤ -u12 + x28 := by linear_combination c4 - ex29 + h46
            have h62 : y14 = 1 := by linear_combination (ey14a c0) + ey13
            have h63 : y6 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey6 + (y0)*ey0 + (-u0 + u3)*ey0
            have h64 : y7 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u1 + u4)*ey1
            have h65 : y8 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + h63 + h64
            have h66 : y9 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey9 + (y2)*ey2 + (-u2 + u5)*ey2
            have h67 : y10 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + h65 + h66
            have h68 : y10 = x27 := by linear_combination h67 - h37
            have h69 : y11 = x28 := ey11.trans ((congrArg Real.sqrt h68).trans ex28.symm)
            have h70 : y15 = -u12 + x28 := by linear_combination ey15 + h69
            have h71 : y21 = -u12 + x28 := by linear_combination ey21 + (y15)*h62 + (1)*h70
            have h72 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y3)*ey0 + (-u0 + u3)*ey3
            have h73 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y4)*ey1 + (-u1 + u4)*ey4
            have h74 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h72 + h73
            have h75 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y5)*ey2 + (-u2 + u5)*ey5
            have h76 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h74 + h75
            have h77 : y22 = 0 := by linear_combination ey22 + ey13 - h62
            have h78 : y23 = 0 := by linear_combination ey23 + (y22)*h76 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h77
            have h79 : y24 = -u12 + x28 := by linear_combination ey24 + h71 + h78
            have h80 : (0:ℝ) < u12 - x28 := by linear_combination c2 - h79 + ey12
            exact (lt_irrefl (0:ℝ) (by linear_combination h48 + h80)).elim
      · have h80 : y26 = 0 := by linear_combination (ey26b c2) + ey12
        have h81 : y27 = 0 := by linear_combination (ey27b c1) + h80
        have h82 : x46 = -x44 + x44^(2:ℕ) := by linear_combination ex46 + ex45
        have h83 : x48 = -1/2*x44 + 1/2*x44^(2:ℕ) := by linear_combination ex48 + (x47)*h82 + (-x44 + x44^(2:ℕ))*ex47
        have h84 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h85 : x51 = -1/4*s0*x44 + 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex51 + (x50)*h83 + (-1/2*x44 + 1/2*x44^(2:ℕ))*h84
        have h86 : x52 = 1 + 1/2*x44 - 1/2*x44^(2:ℕ) := by linear_combination ex52 + ex30 - h83
        have h87 : x53 = s0 + 1/2*s0*x44 - 1/2*s0*x44^(2:ℕ) := by linear_combination ex53 + (s0)*h86
        have h88 : x54 = s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex54 + h85 + h87
        have h89 : y28 = 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ey28 + h88
        have h90 : y29 = 0 := by linear_combination ey29 + (y28)*h81 + (0)*h89
        have h91 : (0:ℝ) ≤ 0 := by norm_num
        have h92 : y29 ≤ y12 := by linear_combination h91 + h90 - ey12
        exact h92
  · rcases lt_or_ge y12 y24 with c1 | c1
    · rcases lt_or_ge x29 x41 with c2 | c2
      · have h66 : y27 = 1 := by linear_combination (ey27a c1) + ey13
        have h67 : x44 = 1 := by linear_combination (ex44a c2) + ex30
        have h68 : x45 = 1 := by linear_combination ex45 + (x44)*h67 + (1)*h67
        have h69 : x46 = 0 := by linear_combination ex46 + h68 - h67
        have h70 : x48 = 0 := by linear_combination ex48 + (x47)*h69 + (0)*ex47
        have h71 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h72 : x51 = 0 := by linear_combination ex51 + (x50)*h70 + (0)*h71
        have h73 : x52 = 1 := by linear_combination ex52 + ex30 - h70
        have h74 : x53 = s0 := by linear_combination ex53 + (s0)*h73
        have h75 : x54 = s0 := by linear_combination ex54 + h72 + h74
        have h76 : y28 = 0 := by linear_combination ey28 + h75
        have h77 : y29 = 0 := by linear_combination ey29 + (y28)*h66 + (1)*h76
        have h78 : (0:ℝ) ≤ 0 := by norm_num
        have h79 : y29 ≤ y12 := by linear_combination h78 + h77 - ey12
        exact h79
      · have h28 : (0:ℝ) ≤ -u12 := by linear_combination c0 + ey12
        have h31 : u12 ≤ x29 := by linear_combination h28 - ex29
        have h32 : x31 = 0 := by linear_combination (ex31b h31) + ex29
        have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
        have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
        have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
        have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
        have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
        have h38 : x38 = 0 := by linear_combination ex38 + (x32)*h32 + (0)*ex32
        have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
        have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
        have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
        have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
        have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
        have h44 : x39 = 1 := by linear_combination ex39 + ex30 - h32
        have h45 : x40 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
        have h46 : x41 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex41 + h38 + h45
        have h47 : (0:ℝ) ≤ -u0*u6 + u0*u9 + u1*u10 - u1*u7 - u10*u4 + u11*u2 - u11*u5 - u2*u8 + u3*u6 - u3*u9 + u4*u7 + u5*u8 := by linear_combination c2 - h46 + ex29
        have h61 : y14 = 0 := by linear_combination (ey14b c0) + ey12
        have h62 : y6 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey6 + (y0)*ey0 + (-u0 + u3)*ey0
        have h63 : y7 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u1 + u4)*ey1
        have h64 : y8 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + h62 + h63
        have h65 : y9 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey9 + (y2)*ey2 + (-u2 + u5)*ey2
        have h66 : y10 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + h64 + h65
        have h67 : y10 = x27 := by linear_combination h66 - h37
        have h68 : y11 = x28 := ey11.trans ((congrArg Real.sqrt h67).trans ex28.symm)
        have h69 : y15 = -u12 + x28 := by linear_combination ey15 + h68
        have h70 : y21 = 0 := by linear_combination ey21 + (y15)*h61 + (0)*h69
        have h71 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y3)*ey0 + (-u0 + u3)*ey3
        have h72 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y4)*ey1 + (-u1 + u4)*ey4
        have h73 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h71 + h72
        have h74 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y5)*ey2 + (-u2 + u5)*ey5
        have h75 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h73 + h74
        have h76 : y22 = 1 := by linear_combination ey22 + ey13 - h61
        have h77 : y23 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey23 + (y22)*h75 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h76
        have h78 : y24 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey24 + h70 + h77
        have h79 : (0:ℝ) < u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination c1 - ey12 + h78
        exact (lt_irrefl (0:ℝ) (by linear_combination h47 + h79)).elim
    · rcases lt_or_ge y24 y12 with c2 | c2
      · rcases lt_or_ge x29 x41 with c3 | c3
        · have h28 : (0:ℝ) ≤ -u12 := by linear_combination c0 + ey12
          have h31 : u12 ≤ x29 := by linear_combination h28 - ex29
          have h32 : x31 = 0 := by linear_combination (ex31b h31) + ex29
          have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
          have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
          have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
          have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
          have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
          have h38 : x38 = 0 := by linear_combination ex38 + (x32)*h32 + (0)*ex32
          have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
          have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
          have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
          have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
          have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
          have h44 : x39 = 1 := by linear_combination ex39 + ex30 - h32
          have h45 : x40 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
          have h46 : x41 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex41 + h38 + h45
          have h47 : (0:ℝ) < u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination c3 - ex29 + h46
          have h61 : y14 = 0 := by linear_combination (ey14b c0) + ey12
          have h62 : y6 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey6 + (y0)*ey0 + (-u0 + u3)*ey0
          have h63 : y7 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u1 + u4)*ey1
          have h64 : y8 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + h62 + h63
          have h65 : y9 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey9 + (y2)*ey2 + (-u2 + u5)*ey2
          have h66 : y10 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + h64 + h65
          have h67 : y10 = x27 := by linear_combination h66 - h37
          have h68 : y11 = x28 := ey11.trans ((congrArg Real.sqrt h67).trans ex28.symm)
          have h69 : y15 = -u12 + x28 := by linear_combination ey15 + h68
          have h70 : y21 = 0 := by linear_combination ey21 + (y15)*h61 + (0)*h69
          have h71 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y3)*ey0 + (-u0 + u3)*ey3
          have h72 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y4)*ey1 + (-u1 + u4)*ey4
          have h73 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h71 + h72
          have h74 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y5)*ey2 + (-u2 + u5)*ey5
          have h75 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h73 + h74
          have h76 : y22 = 1 := by linear_combination ey22 + ey13 - h61
          have h77 : y23 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey23 + (y22)*h75 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h76
          have h78 : y24 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey24 + h70 + h77
          have h80 : (0:ℝ) < -u0*u6 + u0*u9 + u1*u10 - u1*u7 - u10*u4 + u11*u2 - u11*u5 - u2*u8 + u3*u6 - u3*u9 + u4*u7 + u5*u8 := by linear_combination c2 - h78 + ey12
          exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h47 + 1/2*h80)).elim
        · rcases lt_or_ge x41 x29 with c4 | c4
          · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex29
            have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex30
            have h2 : (0:ℝ) ≤ -4194305/4194304 + s1 := by linear_combination g2 - ex61
            have h67 : y26 = -1 := by linear_combination (ey26a c2) + ey25
            have h68 : y27 = -1 := by linear_combination (ey27b c1) + h67
            have h69 : x43 = -1 := by linear_combination (ex43a c4) + ex42
            have h70 : x44 = -1 := by linear_combination (ex44b c3) + h69
            have h71 : x45 = 1 := by linear_combination ex45 + (x44)*h70 + (-1)*h70
            have h72 : x46 = 2 := by linear_combination ex46 + h71 - h70
            have h73 : x48 = 1 := by linear_combination ex48 + (x47)*h72 + (2)*ex47
            have h74 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
            have h75 : x51 = 1/2*s0 + 1/2*s1 := by linear_combination ex51 + (x50)*h73 + (1)*h74
            have h76 : x52 = 0 := by linear_combination ex52 + ex30 - h73
            have h77 : x53 = 0 := by linear_combination ex53 + (s0)*h76
            have h78 : x54 = 1/2*s0 + 1/2*s1 := by linear_combination ex54 + h75 + h77
            have h79 : y28 = -1/2*s0 + 1/2*s1 := by linear_combination ey28 + h78
            have h80 : y29 = 1/2*s0 - 1/2*s1 := by linear_combination ey29 + (y28)*h68 + (-1)*h79
            have h93 : (0:ℝ) < s1 := by linear_combination h2
            have h94 : (0:ℝ) ≤ -1/2*s0 + 1/2*s1 := by linear_combination 1/8388610*h93 + 2097152/4194305*(mul_nonneg h0 h2) + 2097152/4194305*(mul_nonneg h93.le h1)
            have h95 : y29 ≤ y12 := by linear_combination h94 + h80 - ey12
            exact h95
          · have h28 : (0:ℝ) ≤ -u12 := by linear_combination c0 + ey12
            have h31 : u12 ≤ x29 := by linear_combination h28 - ex29
            have h32 : x31 = 0 := by linear_combination (ex31b h31) + ex29
            have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
            have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
            have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
            have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
            have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
            have h38 : x38 = 0 := by linear_combination ex38 + (x32)*h32 + (0)*ex32
            have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
            have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
            have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
            have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
            have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
            have h44 : x39 = 1 := by linear_combination ex39 + ex30 - h32
            have h45 : x40 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
            have h46 : x41 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex41 + h38 + h45
            have h48 : (0:ℝ) ≤ u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination c4 - ex29 + h46
            have h62 : y14 = 0 := by linear_combination (ey14b c0) + ey12
            have h63 : y6 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey6 + (y0)*ey0 + (-u0 + u3)*ey0
            have h64 : y7 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u1 + u4)*ey1
            have h65 : y8 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + h63 + h64
            have h66 : y9 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey9 + (y2)*ey2 + (-u2 + u5)*ey2
            have h67 : y10 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + h65 + h66
            have h68 : y10 = x27 := by linear_combination h67 - h37
            have h69 : y11 = x28 := ey11.trans ((congrArg Real.sqrt h68).trans ex28.symm)
            have h70 : y15 = -u12 + x28 := by linear_combination ey15 + h69
            have h71 : y21 = 0 := by linear_combination ey21 + (y15)*h62 + (0)*h70
            have h72 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y3)*ey0 + (-u0 + u3)*ey3
            have h73 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y4)*ey1 + (-u1 + u4)*ey4
            have h74 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h72 + h73
            have h75 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y5)*ey2 + (-u2 + u5)*ey5
            have h76 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h74 + h75
            have h77 : y22 = 1 := by linear_combination ey22 + ey13 - h62
            have h78 : y23 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey23 + (y22)*h76 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h77
            have h79 : y24 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey24 + h71 + h78
            have h80 : (0:ℝ) < -u0*u6 + u0*u9 + u1*u10 - u1*u7 - u10*u4 + u11*u2 - u11*u5 - u2*u8 + u3*u6 - u3*u9 + u4*u7 + u5*u8 := by linear_combination c2 - h79 + ey12
            exact (lt_irrefl (0:ℝ) (by linear_combination h48 + h80)).elim
      · have h80 : y26 = 0 := by linear_combination (ey26b c2) + ey12
        have h81 : y27 = 0 := by linear_combination (ey27b c1) + h80
        have h82 : x46 = -x44 + x44^(2:ℕ) := by linear_combination ex46 + ex45
        have h83 : x48 = -1/2*x44 + 1/2*x44^(2:ℕ) := by linear_combination ex48 + (x47)*h82 + (-x44 + x44^(2:ℕ))*ex47
        have h84 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h85 : x51 = -1/4*s0*x44 + 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex51 + (x50)*h83 + (-1/2*x44 + 1/2*x44^(2:ℕ))*h84
        have h86 : x52 = 1 + 1/2*x44 - 1/2*x44^(2:ℕ) := by linear_combination ex52 + ex30 - h83
        have h87 : x53 = s0 + 1/2*s0*x44 - 1/2*s0*x44^(2:ℕ) := by linear_combination ex53 + (s0)*h86
        have h88 : x54 = s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex54 + h85 + h87
        have h89 : y28 = 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ey28 + h88
        have h90 : y29 = 0 := by linear_combination ey29 + (y28)*h81 + (0)*h89
        have h91 : (0:ℝ) ≤ 0 := by norm_num
        have h92 : y29 ≤ y12 := by linear_combination h91 + h90 - ey12
        exact h92

/-- positive samples cannot raise the lower time -/
def Fact7 (s u n : Nat → ℝ) : Prop := ((if (0:ℝ) < (((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * (√(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2)))) - (u 12))) + ((((((u 3) - (u 0)) * ((u 9) - (u 6))) + (((u 4) - (u 1)) * ((u 10) - (u 7)))) + (((u 5) - (u 2)) * ((u 11) - (u 8)))) * ((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))))) then (1:ℝ) else (if (((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * (√(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2)))) - (u 12))) + ((((((u 3) - (u 0)) * ((u 9) - (u 6))) + (((u 4) - (u 1)) * ((u 10) - (u 7)))) + (((u 5) - (u 2)) * ((u 11) - (u 8)))) * ((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))))) < (0:ℝ) then (-1:ℝ) else (0:ℝ))) * ((n 0) - (s 0))) ≤ (0:ℝ)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 12 15 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 9 12 rfl rfl), ← (Graph.input wf s u 6 9 rfl rfl), ← (Graph.input wf s u 10 13 rfl rfl), ← (Graph.input wf s u 7 10 rfl rfl), ← (Graph.input wf s u 11 14 rfl rfl), ← (Graph.input wf s u 8 11 rfl rfl), ← (Graph.state wf s u 0 rfl)]
  exact core7 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 61) _ _ _ _ _ _ _ _ _ _ _ _ (0:ℝ) (1:ℝ) (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) _ _ _ _ _ _ _ _ _ _ (-1:ℝ) (if (((if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) * (√(((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 6) - (g.valR s u 3))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 7) - (g.valR s u 4)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 8) - (g.valR s u 5)))) - (g.valR s u 15))) + ((((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 12) - (g.valR s u 9))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 13) - (g.valR s u 10)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 14) - (g.valR s u 11)))) * ((1:ℝ) - (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ))))) < (0:ℝ) then (-1:ℝ) else (0:ℝ)) (if (0:ℝ) < (((if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) * (√(((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 6) - (g.valR s u 3))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 7) - (g.valR s u 4)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 8) - (g.valR s u 5)))) - (g.valR s u 15))) + ((((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 12) - (g.valR s u 9))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 13) - (g.valR s u 10)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 14) - (g.valR s u 11)))) * ((1:ℝ) - (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ))))) then (1:ℝ) else (if (((if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) * (√(((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 6) - (g.valR s u 3))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 7) - (g.valR s u 4)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 8) - (g.valR s u 5)))) - (g.valR s u 15))) + ((((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 12) - (g.valR s u 9))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 13) - (g.valR s u 10)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 14) - (g.valR s u 11)))) * ((1:ℝ) - (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ))))) < (0:ℝ) then (-1:ℝ) else (0:ℝ))) _ _ (Graph.row wf s u 0 17 (.bin .sub 6 3) rfl rfl) (Graph.row wf s u 1 18 (.bin .sub 7 4) rfl rfl) (Graph.row wf s u 2 19 (.bin .sub 8 5) rfl rfl) (Graph.row wf s u 3 20 (.bin .sub 12 9) rfl rfl) (Graph.row wf s u 4 21 (.bin .sub 13 10) rfl rfl) (Graph.row wf s u 5 22 (.bin .sub 14 11) rfl rfl) (Graph.row wf s u 6 23 (.bin .mul 17 17) rfl rfl) (Graph.row wf s u 7 24 (.bin .mul 18 18) rfl rfl) (Graph.row wf s u 8 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 9 26 (.bin .mul 19 19) rfl rfl) (Graph.row wf s u 10 27 (.bin .add 25 26) rfl rfl) (Graph.row wf s u 11 28 (.una .sqrt 27) rfl rfl) (Graph.row wf s u 12 29 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 13 30 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 31 (.ite .gt 15 29 30 29) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 31 (.ite .gt 15 29 30 29) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 32 (.bin .sub 28 15) rfl rfl) (Graph.row wf s u 16 33 (.bin .mul 17 20) rfl rfl) (Graph.row wf s u 17 34 (.bin .mul 18 21) rfl rfl) (Graph.row wf s u 18 35 (.bin .add 33 34) rfl rfl) (Graph.row wf s u 19 36 (.bin .mul 19 22) rfl rfl) (Graph.row wf s u 20 37 (.bin .add 35 36) rfl rfl) (Graph.row wf s u 21 38 (.bin .mul 31 32) rfl rfl) (Graph.row wf s u 22 39 (.bin .sub 30 31) rfl rfl) (Graph.row wf s u 23 40 (.bin .mul 37 39) rfl rfl) (Graph.row wf s u 24 41 (.bin .add 38 40) rfl rfl) (Graph.row wf s u 25 42 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 43 (.ite .lt 41 29 42 29) rfl rfl) h) (fun h => ite_yes (Graph.row wf s u 27 44 (.ite .gt 41 29 30 43) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 27 44 (.ite .gt 41 29 30 43) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 28 45 (.bin .mul 44 44) rfl rfl) (Graph.row wf s u 29 46 (.bin .sub 45 44) rfl rfl) (Graph.row wf s u 30 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 31 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 32 49 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 33 50 (.bin .mul 47 49) rfl rfl) (Graph.row wf s u 34 51 (.bin .mul 48 50) rfl rfl) (Graph.row wf s u 35 52 (.bin .sub 30 48) rfl rfl) (Graph.row wf s u 36 53 (.bin .mul 0 52) rfl rfl) (Graph.row wf s u 37 54 (.bin .add 51 53) rfl rfl) (Graph.row wf s u 44 61 (.lit 0x3ff0000040000000 (4194305) 4194304) rfl rfl) (h.get 0 ⟨.ge, 0, 29⟩ rfl) (h.get 1 ⟨.le, 0, 30⟩ rfl) (h.get 2 ⟨.ge, 1, 61⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core8 (s0 s1 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x52 x55 x56 x57 x61 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 : ℝ)
    (ex17 : x17 = (u3 - u0))
    (ex18 : x18 = (u4 - u1))
    (ex19 : x19 = (u5 - u2))
    (ex20 : x20 = (u9 - u6))
    (ex21 : x21 = (u10 - u7))
    (ex22 : x22 = (u11 - u8))
    (ex23 : x23 = (x17 * x17))
    (ex24 : x24 = (x18 * x18))
    (ex25 : x25 = (x23 + x24))
    (ex26 : x26 = (x19 * x19))
    (ex27 : x27 = (x25 + x26))
    (ex28 : x28 = √x27)
    (ex29 : x29 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31a : x29 < u12 → x31 = x30)
    (ex31b : u12 ≤ x29 → x31 = x29)
    (ex32 : x32 = (x28 - u12))
    (ex33 : x33 = (x17 * x20))
    (ex34 : x34 = (x18 * x21))
    (ex35 : x35 = (x33 + x34))
    (ex36 : x36 = (x19 * x22))
    (ex37 : x37 = (x35 + x36))
    (ex38 : x38 = (x31 * x32))
    (ex39 : x39 = (x30 - x31))
    (ex40 : x40 = (x37 * x39))
    (ex41 : x41 = (x38 + x40))
    (ex42 : x42 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex43a : x41 < x29 → x43 = x42)
    (ex44a : x29 < x41 → x44 = x30)
    (ex44b : x41 ≤ x29 → x44 = x43)
    (ex45 : x45 = (x44 * x44))
    (ex46 : x46 = (x45 - x44))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (s0 + s1))
    (ex50 : x50 = (x47 * x49))
    (ex52 : x52 = (x30 - x48))
    (ex55 : x55 = (s1 * x48))
    (ex56 : x56 = (x50 * x52))
    (ex57 : x57 = (x55 + x56))
    (ex61 : x61 = ((4194305:ℤ):ℝ)/((4194304:ℕ):ℝ))
    (g0 : x29 ≤ s0 + ((0:ℕ):ℝ)/2^0)
    (g1 : s0 ≤ x30 + ((0:ℕ):ℝ)/2^0)
    (g2 : x61 ≤ s1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u3 - u0))
    (ey2 : y2 = (u4 - u1))
    (ey3 : y3 = (u5 - u2))
    (ey4 : y4 = (u9 - u6))
    (ey5 : y5 = (u10 - u7))
    (ey6 : y6 = (u11 - u8))
    (ey7 : y7 = (y1 * y1))
    (ey8 : y8 = (y2 * y2))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (y3 * y3))
    (ey11 : y11 = (y9 + y10))
    (ey12 : y12 = √y11)
    (ey13 : y13 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey14a : y0 < u12 → y14 = y13)
    (ey14b : u12 ≤ y0 → y14 = y0)
    (ey15 : y15 = (y12 - u12))
    (ey16 : y16 = (y1 * y4))
    (ey17 : y17 = (y2 * y5))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y3 * y6))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (y14 * y15))
    (ey22 : y22 = (y13 - y14))
    (ey23 : y23 = (y20 * y22))
    (ey24 : y24 = (y21 + y23))
    (ey25 : y25 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey26a : y24 < y0 → y26 = y25)
    (ey26b : y0 ≤ y24 → y26 = y0)
    (ey27a : y0 < y24 → y27 = y13)
    (ey27b : y24 ≤ y0 → y27 = y26)
    (ey28 : y28 = (s1 - x57))
    (ey29 : y29 = (y27 * y28))
    : y0 ≤ y29 := by
  rcases lt_or_ge y0 u12 with c0 | c0
  · rcases lt_or_ge y0 y24 with c1 | c1
    · rcases lt_or_ge x29 x41 with c2 | c2
      · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex29
        have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex30
        have h2 : (0:ℝ) ≤ -4194305/4194304 + s1 := by linear_combination g2 - ex61
        have h66 : y27 = 1 := by linear_combination (ey27a c1) + ey13
        have h67 : x44 = 1 := by linear_combination (ex44a c2) + ex30
        have h68 : x45 = 1 := by linear_combination ex45 + (x44)*h67 + (1)*h67
        have h69 : x46 = 0 := by linear_combination ex46 + h68 - h67
        have h70 : x48 = 0 := by linear_combination ex48 + (x47)*h69 + (0)*ex47
        have h71 : x55 = 0 := by linear_combination ex55 + (s1)*h70
        have h72 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h73 : x52 = 1 := by linear_combination ex52 + ex30 - h70
        have h74 : x56 = 1/2*s0 + 1/2*s1 := by linear_combination ex56 + (x52)*h72 + (1/2*s0 + 1/2*s1)*h73
        have h75 : x57 = 1/2*s0 + 1/2*s1 := by linear_combination ex57 + h71 + h74
        have h76 : y28 = -1/2*s0 + 1/2*s1 := by linear_combination ey28 - h75
        have h77 : y29 = -1/2*s0 + 1/2*s1 := by linear_combination ey29 + (y28)*h66 + (1)*h76
        have h78 : (0:ℝ) < s1 := by linear_combination h2
        have h91 : (0:ℝ) ≤ -1/2*s0 + 1/2*s1 := by linear_combination 1/8388610*h78 + 2097152/4194305*(mul_nonneg h78.le h1) + 2097152/4194305*(mul_nonneg h0 h2)
        have h92 : y0 ≤ y29 := by linear_combination h91 + ey0 - h77
        exact h92
      · have h28 : (0:ℝ) < u12 := by linear_combination c0 - ey0
        have h31 : x29 < u12 := by linear_combination h28 + ex29
        have h32 : x31 = 1 := by linear_combination (ex31a h31) + ex30
        have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
        have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
        have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
        have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
        have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
        have h38 : x38 = -u12 + x28 := by linear_combination ex38 + (x32)*h32 + (1)*ex32
        have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
        have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
        have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
        have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
        have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
        have h44 : x39 = 0 := by linear_combination ex39 + ex30 - h32
        have h45 : x40 = 0 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
        have h46 : x41 = -u12 + x28 := by linear_combination ex41 + h38 + h45
        have h47 : (0:ℝ) ≤ u12 - x28 := by linear_combination c2 - h46 + ex29
        have h61 : y14 = 1 := by linear_combination (ey14a c0) + ey13
        have h62 : y7 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u0 + u3)*ey1
        have h63 : y8 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + (y2)*ey2 + (-u1 + u4)*ey2
        have h64 : y9 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey9 + h62 + h63
        have h65 : y10 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + (y3)*ey3 + (-u2 + u5)*ey3
        have h66 : y11 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey11 + h64 + h65
        have h67 : y11 = x27 := by linear_combination h66 - h37
        have h68 : y12 = x28 := ey12.trans ((congrArg Real.sqrt h67).trans ex28.symm)
        have h69 : y15 = -u12 + x28 := by linear_combination ey15 + h68
        have h70 : y21 = -u12 + x28 := by linear_combination ey21 + (y15)*h61 + (1)*h69
        have h71 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y4)*ey1 + (-u0 + u3)*ey4
        have h72 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y5)*ey2 + (-u1 + u4)*ey5
        have h73 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h71 + h72
        have h74 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y6)*ey3 + (-u2 + u5)*ey6
        have h75 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h73 + h74
        have h76 : y22 = 0 := by linear_combination ey22 + ey13 - h61
        have h77 : y23 = 0 := by linear_combination ey23 + (y22)*h75 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h76
        have h78 : y24 = -u12 + x28 := by linear_combination ey24 + h70 + h77
        have h79 : (0:ℝ) < -u12 + x28 := by linear_combination c1 - ey0 + h78
        exact (lt_irrefl (0:ℝ) (by linear_combination h47 + h79)).elim
    · rcases lt_or_ge y24 y0 with c2 | c2
      · rcases lt_or_ge x29 x41 with c3 | c3
        · have h28 : (0:ℝ) < u12 := by linear_combination c0 - ey0
          have h31 : x29 < u12 := by linear_combination h28 + ex29
          have h32 : x31 = 1 := by linear_combination (ex31a h31) + ex30
          have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
          have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
          have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
          have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
          have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
          have h38 : x38 = -u12 + x28 := by linear_combination ex38 + (x32)*h32 + (1)*ex32
          have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
          have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
          have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
          have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
          have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
          have h44 : x39 = 0 := by linear_combination ex39 + ex30 - h32
          have h45 : x40 = 0 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
          have h46 : x41 = -u12 + x28 := by linear_combination ex41 + h38 + h45
          have h47 : (0:ℝ) < -u12 + x28 := by linear_combination c3 - ex29 + h46
          have h61 : y14 = 1 := by linear_combination (ey14a c0) + ey13
          have h62 : y7 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u0 + u3)*ey1
          have h63 : y8 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + (y2)*ey2 + (-u1 + u4)*ey2
          have h64 : y9 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey9 + h62 + h63
          have h65 : y10 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + (y3)*ey3 + (-u2 + u5)*ey3
          have h66 : y11 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey11 + h64 + h65
          have h67 : y11 = x27 := by linear_combination h66 - h37
          have h68 : y12 = x28 := ey12.trans ((congrArg Real.sqrt h67).trans ex28.symm)
          have h69 : y15 = -u12 + x28 := by linear_combination ey15 + h68
          have h70 : y21 = -u12 + x28 := by linear_combination ey21 + (y15)*h61 + (1)*h69
          have h71 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y4)*ey1 + (-u0 + u3)*ey4
          have h72 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y5)*ey2 + (-u1 + u4)*ey5
          have h73 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h71 + h72
          have h74 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y6)*ey3 + (-u2 + u5)*ey6
          have h75 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h73 + h74
          have h76 : y22 = 0 := by linear_combination ey22 + ey13 - h61
          have h77 : y23 = 0 := by linear_combination ey23 + (y22)*h75 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h76
          have h78 : y24 = -u12 + x28 := by linear_combination ey24 + h70 + h77
          have h80 : (0:ℝ) < u12 - x28 := by linear_combination c2 - h78 + ey0
          exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h47 + 1/2*h80)).elim
        · rcases lt_or_ge x41 x29 with c4 | c4
          · have h67 : y26 = -1 := by linear_combination (ey26a c2) + ey25
            have h68 : y27 = -1 := by linear_combination (ey27b c1) + h67
            have h69 : x43 = -1 := by linear_combination (ex43a c4) + ex42
            have h70 : x44 = -1 := by linear_combination (ex44b c3) + h69
            have h71 : x45 = 1 := by linear_combination ex45 + (x44)*h70 + (-1)*h70
            have h72 : x46 = 2 := by linear_combination ex46 + h71 - h70
            have h73 : x48 = 1 := by linear_combination ex48 + (x47)*h72 + (2)*ex47
            have h74 : x55 = s1 := by linear_combination ex55 + (s1)*h73
            have h75 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
            have h76 : x52 = 0 := by linear_combination ex52 + ex30 - h73
            have h77 : x56 = 0 := by linear_combination ex56 + (x52)*h75 + (1/2*s0 + 1/2*s1)*h76
            have h78 : x57 = s1 := by linear_combination ex57 + h74 + h77
            have h79 : y28 = 0 := by linear_combination ey28 - h78
            have h80 : y29 = 0 := by linear_combination ey29 + (y28)*h68 + (-1)*h79
            have h81 : (0:ℝ) ≤ 0 := by norm_num
            have h82 : y0 ≤ y29 := by linear_combination h81 + ey0 - h80
            exact h82
          · have h28 : (0:ℝ) < u12 := by linear_combination c0 - ey0
            have h31 : x29 < u12 := by linear_combination h28 + ex29
            have h32 : x31 = 1 := by linear_combination (ex31a h31) + ex30
            have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
            have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
            have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
            have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
            have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
            have h38 : x38 = -u12 + x28 := by linear_combination ex38 + (x32)*h32 + (1)*ex32
            have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
            have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
            have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
            have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
            have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
            have h44 : x39 = 0 := by linear_combination ex39 + ex30 - h32
            have h45 : x40 = 0 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
            have h46 : x41 = -u12 + x28 := by linear_combination ex41 + h38 + h45
            have h48 : (0:ℝ) ≤ -u12 + x28 := by linear_combination c4 - ex29 + h46
            have h62 : y14 = 1 := by linear_combination (ey14a c0) + ey13
            have h63 : y7 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u0 + u3)*ey1
            have h64 : y8 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + (y2)*ey2 + (-u1 + u4)*ey2
            have h65 : y9 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey9 + h63 + h64
            have h66 : y10 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + (y3)*ey3 + (-u2 + u5)*ey3
            have h67 : y11 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey11 + h65 + h66
            have h68 : y11 = x27 := by linear_combination h67 - h37
            have h69 : y12 = x28 := ey12.trans ((congrArg Real.sqrt h68).trans ex28.symm)
            have h70 : y15 = -u12 + x28 := by linear_combination ey15 + h69
            have h71 : y21 = -u12 + x28 := by linear_combination ey21 + (y15)*h62 + (1)*h70
            have h72 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y4)*ey1 + (-u0 + u3)*ey4
            have h73 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y5)*ey2 + (-u1 + u4)*ey5
            have h74 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h72 + h73
            have h75 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y6)*ey3 + (-u2 + u5)*ey6
            have h76 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h74 + h75
            have h77 : y22 = 0 := by linear_combination ey22 + ey13 - h62
            have h78 : y23 = 0 := by linear_combination ey23 + (y22)*h76 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h77
            have h79 : y24 = -u12 + x28 := by linear_combination ey24 + h71 + h78
            have h80 : (0:ℝ) < u12 - x28 := by linear_combination c2 - h79 + ey0
            exact (lt_irrefl (0:ℝ) (by linear_combination h48 + h80)).elim
      · have h80 : y26 = 0 := by linear_combination (ey26b c2) + ey0
        have h81 : y27 = 0 := by linear_combination (ey27b c1) + h80
        have h82 : x46 = -x44 + x44^(2:ℕ) := by linear_combination ex46 + ex45
        have h83 : x48 = -1/2*x44 + 1/2*x44^(2:ℕ) := by linear_combination ex48 + (x47)*h82 + (-x44 + x44^(2:ℕ))*ex47
        have h84 : x55 = -1/2*s1*x44 + 1/2*s1*x44^(2:ℕ) := by linear_combination ex55 + (s1)*h83
        have h85 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h86 : x52 = 1 + 1/2*x44 - 1/2*x44^(2:ℕ) := by linear_combination ex52 + ex30 - h83
        have h87 : x56 = 1/2*s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) + 1/2*s1 + 1/4*s1*x44 - 1/4*s1*x44^(2:ℕ) := by linear_combination ex56 + (x52)*h85 + (1/2*s0 + 1/2*s1)*h86
        have h88 : x57 = 1/2*s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) + 1/2*s1 - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex57 + h84 + h87
        have h89 : y28 = -1/2*s0 - 1/4*s0*x44 + 1/4*s0*x44^(2:ℕ) + 1/2*s1 + 1/4*s1*x44 - 1/4*s1*x44^(2:ℕ) := by linear_combination ey28 - h88
        have h90 : y29 = 0 := by linear_combination ey29 + (y28)*h81 + (0)*h89
        have h91 : (0:ℝ) ≤ 0 := by norm_num
        have h92 : y0 ≤ y29 := by linear_combination h91 + ey0 - h90
        exact h92
  · rcases lt_or_ge y0 y24 with c1 | c1
    · rcases lt_or_ge x29 x41 with c2 | c2
      · have h0 : (0:ℝ) ≤ s0 := by linear_combination g0 - ex29
        have h1 : (0:ℝ) ≤ 1 - s0 := by linear_combination g1 + ex30
        have h2 : (0:ℝ) ≤ -4194305/4194304 + s1 := by linear_combination g2 - ex61
        have h66 : y27 = 1 := by linear_combination (ey27a c1) + ey13
        have h67 : x44 = 1 := by linear_combination (ex44a c2) + ex30
        have h68 : x45 = 1 := by linear_combination ex45 + (x44)*h67 + (1)*h67
        have h69 : x46 = 0 := by linear_combination ex46 + h68 - h67
        have h70 : x48 = 0 := by linear_combination ex48 + (x47)*h69 + (0)*ex47
        have h71 : x55 = 0 := by linear_combination ex55 + (s1)*h70
        have h72 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h73 : x52 = 1 := by linear_combination ex52 + ex30 - h70
        have h74 : x56 = 1/2*s0 + 1/2*s1 := by linear_combination ex56 + (x52)*h72 + (1/2*s0 + 1/2*s1)*h73
        have h75 : x57 = 1/2*s0 + 1/2*s1 := by linear_combination ex57 + h71 + h74
        have h76 : y28 = -1/2*s0 + 1/2*s1 := by linear_combination ey28 - h75
        have h77 : y29 = -1/2*s0 + 1/2*s1 := by linear_combination ey29 + (y28)*h66 + (1)*h76
        have h78 : (0:ℝ) < s1 := by linear_combination h2
        have h91 : (0:ℝ) ≤ -1/2*s0 + 1/2*s1 := by linear_combination 1/8388610*h78 + 2097152/4194305*(mul_nonneg h78.le h1) + 2097152/4194305*(mul_nonneg h0 h2)
        have h92 : y0 ≤ y29 := by linear_combination h91 + ey0 - h77
        exact h92
      · have h28 : (0:ℝ) ≤ -u12 := by linear_combination c0 + ey0
        have h31 : u12 ≤ x29 := by linear_combination h28 - ex29
        have h32 : x31 = 0 := by linear_combination (ex31b h31) + ex29
        have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
        have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
        have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
        have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
        have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
        have h38 : x38 = 0 := by linear_combination ex38 + (x32)*h32 + (0)*ex32
        have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
        have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
        have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
        have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
        have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
        have h44 : x39 = 1 := by linear_combination ex39 + ex30 - h32
        have h45 : x40 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
        have h46 : x41 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex41 + h38 + h45
        have h47 : (0:ℝ) ≤ -u0*u6 + u0*u9 + u1*u10 - u1*u7 - u10*u4 + u11*u2 - u11*u5 - u2*u8 + u3*u6 - u3*u9 + u4*u7 + u5*u8 := by linear_combination c2 - h46 + ex29
        have h61 : y14 = 0 := by linear_combination (ey14b c0) + ey0
        have h62 : y7 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u0 + u3)*ey1
        have h63 : y8 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + (y2)*ey2 + (-u1 + u4)*ey2
        have h64 : y9 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey9 + h62 + h63
        have h65 : y10 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + (y3)*ey3 + (-u2 + u5)*ey3
        have h66 : y11 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey11 + h64 + h65
        have h67 : y11 = x27 := by linear_combination h66 - h37
        have h68 : y12 = x28 := ey12.trans ((congrArg Real.sqrt h67).trans ex28.symm)
        have h69 : y15 = -u12 + x28 := by linear_combination ey15 + h68
        have h70 : y21 = 0 := by linear_combination ey21 + (y15)*h61 + (0)*h69
        have h71 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y4)*ey1 + (-u0 + u3)*ey4
        have h72 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y5)*ey2 + (-u1 + u4)*ey5
        have h73 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h71 + h72
        have h74 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y6)*ey3 + (-u2 + u5)*ey6
        have h75 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h73 + h74
        have h76 : y22 = 1 := by linear_combination ey22 + ey13 - h61
        have h77 : y23 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey23 + (y22)*h75 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h76
        have h78 : y24 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey24 + h70 + h77
        have h79 : (0:ℝ) < u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination c1 - ey0 + h78
        exact (lt_irrefl (0:ℝ) (by linear_combination h47 + h79)).elim
    · rcases lt_or_ge y24 y0 with c2 | c2
      · rcases lt_or_ge x29 x41 with c3 | c3
        · have h28 : (0:ℝ) ≤ -u12 := by linear_combination c0 + ey0
          have h31 : u12 ≤ x29 := by linear_combination h28 - ex29
          have h32 : x31 = 0 := by linear_combination (ex31b h31) + ex29
          have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
          have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
          have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
          have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
          have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
          have h38 : x38 = 0 := by linear_combination ex38 + (x32)*h32 + (0)*ex32
          have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
          have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
          have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
          have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
          have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
          have h44 : x39 = 1 := by linear_combination ex39 + ex30 - h32
          have h45 : x40 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
          have h46 : x41 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex41 + h38 + h45
          have h47 : (0:ℝ) < u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination c3 - ex29 + h46
          have h61 : y14 = 0 := by linear_combination (ey14b c0) + ey0
          have h62 : y7 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u0 + u3)*ey1
          have h63 : y8 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + (y2)*ey2 + (-u1 + u4)*ey2
          have h64 : y9 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey9 + h62 + h63
          have h65 : y10 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + (y3)*ey3 + (-u2 + u5)*ey3
          have h66 : y11 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey11 + h64 + h65
          have h67 : y11 = x27 := by linear_combination h66 - h37
          have h68 : y12 = x28 := ey12.trans ((congrArg Real.sqrt h67).trans ex28.symm)
          have h69 : y15 = -u12 + x28 := by linear_combination ey15 + h68
          have h70 : y21 = 0 := by linear_combination ey21 + (y15)*h61 + (0)*h69
          have h71 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y4)*ey1 + (-u0 + u3)*ey4
          have h72 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y5)*ey2 + (-u1 + u4)*ey5
          have h73 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h71 + h72
          have h74 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y6)*ey3 + (-u2 + u5)*ey6
          have h75 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h73 + h74
          have h76 : y22 = 1 := by linear_combination ey22 + ey13 - h61
          have h77 : y23 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey23 + (y22)*h75 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h76
          have h78 : y24 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey24 + h70 + h77
          have h80 : (0:ℝ) < -u0*u6 + u0*u9 + u1*u10 - u1*u7 - u10*u4 + u11*u2 - u11*u5 - u2*u8 + u3*u6 - u3*u9 + u4*u7 + u5*u8 := by linear_combination c2 - h78 + ey0
          exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h47 + 1/2*h80)).elim
        · rcases lt_or_ge x41 x29 with c4 | c4
          · have h67 : y26 = -1 := by linear_combination (ey26a c2) + ey25
            have h68 : y27 = -1 := by linear_combination (ey27b c1) + h67
            have h69 : x43 = -1 := by linear_combination (ex43a c4) + ex42
            have h70 : x44 = -1 := by linear_combination (ex44b c3) + h69
            have h71 : x45 = 1 := by linear_combination ex45 + (x44)*h70 + (-1)*h70
            have h72 : x46 = 2 := by linear_combination ex46 + h71 - h70
            have h73 : x48 = 1 := by linear_combination ex48 + (x47)*h72 + (2)*ex47
            have h74 : x55 = s1 := by linear_combination ex55 + (s1)*h73
            have h75 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
            have h76 : x52 = 0 := by linear_combination ex52 + ex30 - h73
            have h77 : x56 = 0 := by linear_combination ex56 + (x52)*h75 + (1/2*s0 + 1/2*s1)*h76
            have h78 : x57 = s1 := by linear_combination ex57 + h74 + h77
            have h79 : y28 = 0 := by linear_combination ey28 - h78
            have h80 : y29 = 0 := by linear_combination ey29 + (y28)*h68 + (-1)*h79
            have h81 : (0:ℝ) ≤ 0 := by norm_num
            have h82 : y0 ≤ y29 := by linear_combination h81 + ey0 - h80
            exact h82
          · have h28 : (0:ℝ) ≤ -u12 := by linear_combination c0 + ey0
            have h31 : u12 ≤ x29 := by linear_combination h28 - ex29
            have h32 : x31 = 0 := by linear_combination (ex31b h31) + ex29
            have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
            have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
            have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
            have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
            have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
            have h38 : x38 = 0 := by linear_combination ex38 + (x32)*h32 + (0)*ex32
            have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
            have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
            have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
            have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
            have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
            have h44 : x39 = 1 := by linear_combination ex39 + ex30 - h32
            have h45 : x40 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
            have h46 : x41 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex41 + h38 + h45
            have h48 : (0:ℝ) ≤ u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination c4 - ex29 + h46
            have h62 : y14 = 0 := by linear_combination (ey14b c0) + ey0
            have h63 : y7 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u0 + u3)*ey1
            have h64 : y8 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + (y2)*ey2 + (-u1 + u4)*ey2
            have h65 : y9 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey9 + h63 + h64
            have h66 : y10 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + (y3)*ey3 + (-u2 + u5)*ey3
            have h67 : y11 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey11 + h65 + h66
            have h68 : y11 = x27 := by linear_combination h67 - h37
            have h69 : y12 = x28 := ey12.trans ((congrArg Real.sqrt h68).trans ex28.symm)
            have h70 : y15 = -u12 + x28 := by linear_combination ey15 + h69
            have h71 : y21 = 0 := by linear_combination ey21 + (y15)*h62 + (0)*h70
            have h72 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y4)*ey1 + (-u0 + u3)*ey4
            have h73 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y5)*ey2 + (-u1 + u4)*ey5
            have h74 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h72 + h73
            have h75 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y6)*ey3 + (-u2 + u5)*ey6
            have h76 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h74 + h75
            have h77 : y22 = 1 := by linear_combination ey22 + ey13 - h62
            have h78 : y23 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey23 + (y22)*h76 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h77
            have h79 : y24 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey24 + h71 + h78
            have h80 : (0:ℝ) < -u0*u6 + u0*u9 + u1*u10 - u1*u7 - u10*u4 + u11*u2 - u11*u5 - u2*u8 + u3*u6 - u3*u9 + u4*u7 + u5*u8 := by linear_combination c2 - h79 + ey0
            exact (lt_irrefl (0:ℝ) (by linear_combination h48 + h80)).elim
      · have h80 : y26 = 0 := by linear_combination (ey26b c2) + ey0
        have h81 : y27 = 0 := by linear_combination (ey27b c1) + h80
        have h82 : x46 = -x44 + x44^(2:ℕ) := by linear_combination ex46 + ex45
        have h83 : x48 = -1/2*x44 + 1/2*x44^(2:ℕ) := by linear_combination ex48 + (x47)*h82 + (-x44 + x44^(2:ℕ))*ex47
        have h84 : x55 = -1/2*s1*x44 + 1/2*s1*x44^(2:ℕ) := by linear_combination ex55 + (s1)*h83
        have h85 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h86 : x52 = 1 + 1/2*x44 - 1/2*x44^(2:ℕ) := by linear_combination ex52 + ex30 - h83
        have h87 : x56 = 1/2*s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) + 1/2*s1 + 1/4*s1*x44 - 1/4*s1*x44^(2:ℕ) := by linear_combination ex56 + (x52)*h85 + (1/2*s0 + 1/2*s1)*h86
        have h88 : x57 = 1/2*s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) + 1/2*s1 - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex57 + h84 + h87
        have h89 : y28 = -1/2*s0 - 1/4*s0*x44 + 1/4*s0*x44^(2:ℕ) + 1/2*s1 + 1/4*s1*x44 - 1/4*s1*x44^(2:ℕ) := by linear_combination ey28 - h88
        have h90 : y29 = 0 := by linear_combination ey29 + (y28)*h81 + (0)*h89
        have h91 : (0:ℝ) ≤ 0 := by norm_num
        have h92 : y0 ≤ y29 := by linear_combination h91 + ey0 - h90
        exact h92

/-- negative samples cannot lower the upper time -/
def Fact8 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ ((if (0:ℝ) < (((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * (√(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2)))) - (u 12))) + ((((((u 3) - (u 0)) * ((u 9) - (u 6))) + (((u 4) - (u 1)) * ((u 10) - (u 7)))) + (((u 5) - (u 2)) * ((u 11) - (u 8)))) * ((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))))) then (1:ℝ) else (if (((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * (√(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2)))) - (u 12))) + ((((((u 3) - (u 0)) * ((u 9) - (u 6))) + (((u 4) - (u 1)) * ((u 10) - (u 7)))) + (((u 5) - (u 2)) * ((u 11) - (u 8)))) * ((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))))) < (0:ℝ) then (-1:ℝ) else (0:ℝ))) * ((s 1) - (n 1)))

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.input wf s u 12 15 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 9 12 rfl rfl), ← (Graph.input wf s u 6 9 rfl rfl), ← (Graph.input wf s u 10 13 rfl rfl), ← (Graph.input wf s u 7 10 rfl rfl), ← (Graph.input wf s u 11 14 rfl rfl), ← (Graph.input wf s u 8 11 rfl rfl), ← (Graph.state wf s u 1 rfl)]
  exact core8 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 52) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 61) (0:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ (1:ℝ) (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) _ _ _ _ _ _ _ _ _ _ (-1:ℝ) (if (((if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) * (√(((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 6) - (g.valR s u 3))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 7) - (g.valR s u 4)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 8) - (g.valR s u 5)))) - (g.valR s u 15))) + ((((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 12) - (g.valR s u 9))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 13) - (g.valR s u 10)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 14) - (g.valR s u 11)))) * ((1:ℝ) - (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ))))) < (0:ℝ) then (-1:ℝ) else (0:ℝ)) (if (0:ℝ) < (((if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) * (√(((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 6) - (g.valR s u 3))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 7) - (g.valR s u 4)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 8) - (g.valR s u 5)))) - (g.valR s u 15))) + ((((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 12) - (g.valR s u 9))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 13) - (g.valR s u 10)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 14) - (g.valR s u 11)))) * ((1:ℝ) - (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ))))) then (1:ℝ) else (if (((if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) * (√(((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 6) - (g.valR s u 3))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 7) - (g.valR s u 4)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 8) - (g.valR s u 5)))) - (g.valR s u 15))) + ((((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 12) - (g.valR s u 9))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 13) - (g.valR s u 10)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 14) - (g.valR s u 11)))) * ((1:ℝ) - (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ))))) < (0:ℝ) then (-1:ℝ) else (0:ℝ))) _ _ (Graph.row wf s u 0 17 (.bin .sub 6 3) rfl rfl) (Graph.row wf s u 1 18 (.bin .sub 7 4) rfl rfl) (Graph.row wf s u 2 19 (.bin .sub 8 5) rfl rfl) (Graph.row wf s u 3 20 (.bin .sub 12 9) rfl rfl) (Graph.row wf s u 4 21 (.bin .sub 13 10) rfl rfl) (Graph.row wf s u 5 22 (.bin .sub 14 11) rfl rfl) (Graph.row wf s u 6 23 (.bin .mul 17 17) rfl rfl) (Graph.row wf s u 7 24 (.bin .mul 18 18) rfl rfl) (Graph.row wf s u 8 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 9 26 (.bin .mul 19 19) rfl rfl) (Graph.row wf s u 10 27 (.bin .add 25 26) rfl rfl) (Graph.row wf s u 11 28 (.una .sqrt 27) rfl rfl) (Graph.row wf s u 12 29 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 13 30 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 31 (.ite .gt 15 29 30 29) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 31 (.ite .gt 15 29 30 29) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 32 (.bin .sub 28 15) rfl rfl) (Graph.row wf s u 16 33 (.bin .mul 17 20) rfl rfl) (Graph.row wf s u 17 34 (.bin .mul 18 21) rfl rfl) (Graph.row wf s u 18 35 (.bin .add 33 34) rfl rfl) (Graph.row wf s u 19 36 (.bin .mul 19 22) rfl rfl) (Graph.row wf s u 20 37 (.bin .add 35 36) rfl rfl) (Graph.row wf s u 21 38 (.bin .mul 31 32) rfl rfl) (Graph.row wf s u 22 39 (.bin .sub 30 31) rfl rfl) (Graph.row wf s u 23 40 (.bin .mul 37 39) rfl rfl) (Graph.row wf s u 24 41 (.bin .add 38 40) rfl rfl) (Graph.row wf s u 25 42 (.lit 0xbff0000000000000 (-1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 26 43 (.ite .lt 41 29 42 29) rfl rfl) h) (fun h => ite_yes (Graph.row wf s u 27 44 (.ite .gt 41 29 30 43) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 27 44 (.ite .gt 41 29 30 43) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 28 45 (.bin .mul 44 44) rfl rfl) (Graph.row wf s u 29 46 (.bin .sub 45 44) rfl rfl) (Graph.row wf s u 30 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 31 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 32 49 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 33 50 (.bin .mul 47 49) rfl rfl) (Graph.row wf s u 35 52 (.bin .sub 30 48) rfl rfl) (Graph.row wf s u 38 55 (.bin .mul 1 48) rfl rfl) (Graph.row wf s u 39 56 (.bin .mul 50 52) rfl rfl) (Graph.row wf s u 40 57 (.bin .add 55 56) rfl rfl) (Graph.row wf s u 44 61 (.lit 0x3ff0000040000000 (4194305) 4194304) rfl rfl) (h.get 0 ⟨.ge, 0, 29⟩ rfl) (h.get 1 ⟨.le, 0, 30⟩ rfl) (h.get 2 ⟨.ge, 1, 61⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl

theorem core9 (s0 s1 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : ℝ)
    (ex17 : x17 = (u3 - u0))
    (ex18 : x18 = (u4 - u1))
    (ex19 : x19 = (u5 - u2))
    (ex20 : x20 = (u9 - u6))
    (ex21 : x21 = (u10 - u7))
    (ex22 : x22 = (u11 - u8))
    (ex23 : x23 = (x17 * x17))
    (ex24 : x24 = (x18 * x18))
    (ex25 : x25 = (x23 + x24))
    (ex26 : x26 = (x19 * x19))
    (ex27 : x27 = (x25 + x26))
    (ex28 : x28 = √x27)
    (ex29 : x29 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex30 : x30 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex31a : x29 < u12 → x31 = x30)
    (ex31b : u12 ≤ x29 → x31 = x29)
    (ex32 : x32 = (x28 - u12))
    (ex33 : x33 = (x17 * x20))
    (ex34 : x34 = (x18 * x21))
    (ex35 : x35 = (x33 + x34))
    (ex36 : x36 = (x19 * x22))
    (ex37 : x37 = (x35 + x36))
    (ex38 : x38 = (x31 * x32))
    (ex39 : x39 = (x30 - x31))
    (ex40 : x40 = (x37 * x39))
    (ex41 : x41 = (x38 + x40))
    (ex43b : x29 ≤ x41 → x43 = x29)
    (ex44b : x41 ≤ x29 → x44 = x43)
    (ex45 : x45 = (x44 * x44))
    (ex46 : x46 = (x45 - x44))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex48 : x48 = (x46 * x47))
    (ex49 : x49 = (s0 + s1))
    (ex50 : x50 = (x47 * x49))
    (ex51 : x51 = (x48 * x50))
    (ex52 : x52 = (x30 - x48))
    (ex53 : x53 = (s0 * x52))
    (ex54 : x54 = (x51 + x53))
    (ey0 : y0 = (u3 - u0))
    (ey1 : y1 = (u4 - u1))
    (ey2 : y2 = (u5 - u2))
    (ey3 : y3 = (u9 - u6))
    (ey4 : y4 = (u10 - u7))
    (ey5 : y5 = (u11 - u8))
    (ey6 : y6 = (y0 * y0))
    (ey7 : y7 = (y1 * y1))
    (ey8 : y8 = (y6 + y7))
    (ey9 : y9 = (y2 * y2))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = √y10)
    (ey12 : y12 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey13 : y13 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey14a : y12 < u12 → y14 = y13)
    (ey14b : u12 ≤ y12 → y14 = y12)
    (ey15 : y15 = (y11 - u12))
    (ey16 : y16 = (y0 * y3))
    (ey17 : y17 = (y1 * y4))
    (ey18 : y18 = (y16 + y17))
    (ey19 : y19 = (y2 * y5))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (y14 * y15))
    (ey22 : y22 = (y13 - y14))
    (ey23 : y23 = (y20 * y22))
    (ey24 : y24 = (y21 + y23))
    (ey25 : y25 = ((-1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey26a : y24 < y12 → y26 = y25)
    (ey26b : y12 ≤ y24 → y26 = y12)
    (ey27a : y12 < y24 → y27 = y13)
    (ey27b : y24 ≤ y12 → y27 = y26)
    (ey28 : y28 = (y27 * y27))
    (ey29 : y29 = (x54 - s0))
    (ey30 : y30 = (y13 - y28))
    (ey31 : y31 = (y29 * y30))
    : y31 = y12 := by
  rcases lt_or_ge y12 u12 with c0 | c0
  · rcases lt_or_ge y12 y24 with c1 | c1
    · have h79 : x46 = -x44 + x44^(2:ℕ) := by linear_combination ex46 + ex45
      have h80 : x48 = -1/2*x44 + 1/2*x44^(2:ℕ) := by linear_combination ex48 + (x47)*h79 + (-x44 + x44^(2:ℕ))*ex47
      have h81 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
      have h82 : x51 = -1/4*s0*x44 + 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex51 + (x50)*h80 + (-1/2*x44 + 1/2*x44^(2:ℕ))*h81
      have h83 : x52 = 1 + 1/2*x44 - 1/2*x44^(2:ℕ) := by linear_combination ex52 + ex30 - h80
      have h84 : x53 = s0 + 1/2*s0*x44 - 1/2*s0*x44^(2:ℕ) := by linear_combination ex53 + (s0)*h83
      have h85 : x54 = s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex54 + h82 + h84
      have h86 : y27 = 1 := by linear_combination (ey27a c1) + ey13
      have h87 : y28 = 1 := by linear_combination ey28 + (y27)*h86 + (1)*h86
      have h88 : y29 = 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ey29 + h85
      have h89 : y30 = 0 := by linear_combination ey30 + ey13 - h87
      have h90 : y31 = 0 := by linear_combination ey31 + (y30)*h88 + (1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ))*h89
      have h91 : y31 = y12 := by linear_combination h90 - ey12
      exact h91
    · rcases lt_or_ge y24 y12 with c2 | c2
      · have h80 : x46 = -x44 + x44^(2:ℕ) := by linear_combination ex46 + ex45
        have h81 : x48 = -1/2*x44 + 1/2*x44^(2:ℕ) := by linear_combination ex48 + (x47)*h80 + (-x44 + x44^(2:ℕ))*ex47
        have h82 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h83 : x51 = -1/4*s0*x44 + 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex51 + (x50)*h81 + (-1/2*x44 + 1/2*x44^(2:ℕ))*h82
        have h84 : x52 = 1 + 1/2*x44 - 1/2*x44^(2:ℕ) := by linear_combination ex52 + ex30 - h81
        have h85 : x53 = s0 + 1/2*s0*x44 - 1/2*s0*x44^(2:ℕ) := by linear_combination ex53 + (s0)*h84
        have h86 : x54 = s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex54 + h83 + h85
        have h87 : y26 = -1 := by linear_combination (ey26a c2) + ey25
        have h88 : y27 = -1 := by linear_combination (ey27b c1) + h87
        have h89 : y28 = 1 := by linear_combination ey28 + (y27)*h88 + (-1)*h88
        have h90 : y29 = 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ey29 + h86
        have h91 : y30 = 0 := by linear_combination ey30 + ey13 - h89
        have h92 : y31 = 0 := by linear_combination ey31 + (y30)*h90 + (1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ))*h91
        have h93 : y31 = y12 := by linear_combination h92 - ey12
        exact h93
      · rcases lt_or_ge x29 x41 with c3 | c3
        · have h28 : (0:ℝ) < u12 := by linear_combination c0 - ey12
          have h31 : x29 < u12 := by linear_combination h28 + ex29
          have h32 : x31 = 1 := by linear_combination (ex31a h31) + ex30
          have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
          have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
          have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
          have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
          have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
          have h38 : x38 = -u12 + x28 := by linear_combination ex38 + (x32)*h32 + (1)*ex32
          have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
          have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
          have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
          have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
          have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
          have h44 : x39 = 0 := by linear_combination ex39 + ex30 - h32
          have h45 : x40 = 0 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
          have h46 : x41 = -u12 + x28 := by linear_combination ex41 + h38 + h45
          have h47 : (0:ℝ) < -u12 + x28 := by linear_combination c3 - ex29 + h46
          have h61 : y14 = 1 := by linear_combination (ey14a c0) + ey13
          have h62 : y6 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey6 + (y0)*ey0 + (-u0 + u3)*ey0
          have h63 : y7 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u1 + u4)*ey1
          have h64 : y8 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + h62 + h63
          have h65 : y9 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey9 + (y2)*ey2 + (-u2 + u5)*ey2
          have h66 : y10 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + h64 + h65
          have h67 : y10 = x27 := by linear_combination h66 - h37
          have h68 : y11 = x28 := ey11.trans ((congrArg Real.sqrt h67).trans ex28.symm)
          have h69 : y15 = -u12 + x28 := by linear_combination ey15 + h68
          have h70 : y21 = -u12 + x28 := by linear_combination ey21 + (y15)*h61 + (1)*h69
          have h71 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y3)*ey0 + (-u0 + u3)*ey3
          have h72 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y4)*ey1 + (-u1 + u4)*ey4
          have h73 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h71 + h72
          have h74 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y5)*ey2 + (-u2 + u5)*ey5
          have h75 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h73 + h74
          have h76 : y22 = 0 := by linear_combination ey22 + ey13 - h61
          have h77 : y23 = 0 := by linear_combination ey23 + (y22)*h75 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h76
          have h78 : y24 = -u12 + x28 := by linear_combination ey24 + h70 + h77
          have h79 : (0:ℝ) ≤ u12 - x28 := by linear_combination c1 - h78 + ey12
          exact (lt_irrefl (0:ℝ) (by linear_combination h47 + h79)).elim
        · rcases lt_or_ge x41 x29 with c4 | c4
          · have h28 : (0:ℝ) < u12 := by linear_combination c0 - ey12
            have h31 : x29 < u12 := by linear_combination h28 + ex29
            have h32 : x31 = 1 := by linear_combination (ex31a h31) + ex30
            have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
            have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
            have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
            have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
            have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
            have h38 : x38 = -u12 + x28 := by linear_combination ex38 + (x32)*h32 + (1)*ex32
            have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
            have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
            have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
            have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
            have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
            have h44 : x39 = 0 := by linear_combination ex39 + ex30 - h32
            have h45 : x40 = 0 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
            have h46 : x41 = -u12 + x28 := by linear_combination ex41 + h38 + h45
            have h48 : (0:ℝ) < u12 - x28 := by linear_combination c4 - h46 + ex29
            have h62 : y14 = 1 := by linear_combination (ey14a c0) + ey13
            have h63 : y6 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey6 + (y0)*ey0 + (-u0 + u3)*ey0
            have h64 : y7 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u1 + u4)*ey1
            have h65 : y8 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + h63 + h64
            have h66 : y9 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey9 + (y2)*ey2 + (-u2 + u5)*ey2
            have h67 : y10 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + h65 + h66
            have h68 : y10 = x27 := by linear_combination h67 - h37
            have h69 : y11 = x28 := ey11.trans ((congrArg Real.sqrt h68).trans ex28.symm)
            have h70 : y15 = -u12 + x28 := by linear_combination ey15 + h69
            have h71 : y21 = -u12 + x28 := by linear_combination ey21 + (y15)*h62 + (1)*h70
            have h72 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y3)*ey0 + (-u0 + u3)*ey3
            have h73 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y4)*ey1 + (-u1 + u4)*ey4
            have h74 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h72 + h73
            have h75 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y5)*ey2 + (-u2 + u5)*ey5
            have h76 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h74 + h75
            have h77 : y22 = 0 := by linear_combination ey22 + ey13 - h62
            have h78 : y23 = 0 := by linear_combination ey23 + (y22)*h76 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h77
            have h79 : y24 = -u12 + x28 := by linear_combination ey24 + h71 + h78
            have h80 : (0:ℝ) ≤ -u12 + x28 := by linear_combination c2 - ey12 + h79
            exact (lt_irrefl (0:ℝ) (by linear_combination h48 + h80)).elim
          · have h80 : x43 = 0 := by linear_combination (ex43b c4) + ex29
            have h81 : x44 = 0 := by linear_combination (ex44b c3) + h80
            have h82 : x45 = 0 := by linear_combination ex45 + (x44)*h81 + (0)*h81
            have h83 : x46 = 0 := by linear_combination ex46 + h82 - h81
            have h84 : x48 = 0 := by linear_combination ex48 + (x47)*h83 + (0)*ex47
            have h85 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
            have h86 : x51 = 0 := by linear_combination ex51 + (x50)*h84 + (0)*h85
            have h87 : x52 = 1 := by linear_combination ex52 + ex30 - h84
            have h88 : x53 = s0 := by linear_combination ex53 + (s0)*h87
            have h89 : x54 = s0 := by linear_combination ex54 + h86 + h88
            have h90 : y26 = 0 := by linear_combination (ey26b c2) + ey12
            have h91 : y27 = 0 := by linear_combination (ey27b c1) + h90
            have h92 : y28 = 0 := by linear_combination ey28 + (y27)*h91 + (0)*h91
            have h93 : y29 = 0 := by linear_combination ey29 + h89
            have h94 : y30 = 1 := by linear_combination ey30 + ey13 - h92
            have h95 : y31 = 0 := by linear_combination ey31 + (y30)*h93 + (0)*h94
            have h96 : y31 = y12 := by linear_combination h95 - ey12
            exact h96
  · rcases lt_or_ge y12 y24 with c1 | c1
    · have h79 : x46 = -x44 + x44^(2:ℕ) := by linear_combination ex46 + ex45
      have h80 : x48 = -1/2*x44 + 1/2*x44^(2:ℕ) := by linear_combination ex48 + (x47)*h79 + (-x44 + x44^(2:ℕ))*ex47
      have h81 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
      have h82 : x51 = -1/4*s0*x44 + 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex51 + (x50)*h80 + (-1/2*x44 + 1/2*x44^(2:ℕ))*h81
      have h83 : x52 = 1 + 1/2*x44 - 1/2*x44^(2:ℕ) := by linear_combination ex52 + ex30 - h80
      have h84 : x53 = s0 + 1/2*s0*x44 - 1/2*s0*x44^(2:ℕ) := by linear_combination ex53 + (s0)*h83
      have h85 : x54 = s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex54 + h82 + h84
      have h86 : y27 = 1 := by linear_combination (ey27a c1) + ey13
      have h87 : y28 = 1 := by linear_combination ey28 + (y27)*h86 + (1)*h86
      have h88 : y29 = 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ey29 + h85
      have h89 : y30 = 0 := by linear_combination ey30 + ey13 - h87
      have h90 : y31 = 0 := by linear_combination ey31 + (y30)*h88 + (1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ))*h89
      have h91 : y31 = y12 := by linear_combination h90 - ey12
      exact h91
    · rcases lt_or_ge y24 y12 with c2 | c2
      · have h80 : x46 = -x44 + x44^(2:ℕ) := by linear_combination ex46 + ex45
        have h81 : x48 = -1/2*x44 + 1/2*x44^(2:ℕ) := by linear_combination ex48 + (x47)*h80 + (-x44 + x44^(2:ℕ))*ex47
        have h82 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
        have h83 : x51 = -1/4*s0*x44 + 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex51 + (x50)*h81 + (-1/2*x44 + 1/2*x44^(2:ℕ))*h82
        have h84 : x52 = 1 + 1/2*x44 - 1/2*x44^(2:ℕ) := by linear_combination ex52 + ex30 - h81
        have h85 : x53 = s0 + 1/2*s0*x44 - 1/2*s0*x44^(2:ℕ) := by linear_combination ex53 + (s0)*h84
        have h86 : x54 = s0 + 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ex54 + h83 + h85
        have h87 : y26 = -1 := by linear_combination (ey26a c2) + ey25
        have h88 : y27 = -1 := by linear_combination (ey27b c1) + h87
        have h89 : y28 = 1 := by linear_combination ey28 + (y27)*h88 + (-1)*h88
        have h90 : y29 = 1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ) := by linear_combination ey29 + h86
        have h91 : y30 = 0 := by linear_combination ey30 + ey13 - h89
        have h92 : y31 = 0 := by linear_combination ey31 + (y30)*h90 + (1/4*s0*x44 - 1/4*s0*x44^(2:ℕ) - 1/4*s1*x44 + 1/4*s1*x44^(2:ℕ))*h91
        have h93 : y31 = y12 := by linear_combination h92 - ey12
        exact h93
      · rcases lt_or_ge x29 x41 with c3 | c3
        · have h28 : (0:ℝ) ≤ -u12 := by linear_combination c0 + ey12
          have h31 : u12 ≤ x29 := by linear_combination h28 - ex29
          have h32 : x31 = 0 := by linear_combination (ex31b h31) + ex29
          have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
          have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
          have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
          have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
          have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
          have h38 : x38 = 0 := by linear_combination ex38 + (x32)*h32 + (0)*ex32
          have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
          have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
          have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
          have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
          have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
          have h44 : x39 = 1 := by linear_combination ex39 + ex30 - h32
          have h45 : x40 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
          have h46 : x41 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex41 + h38 + h45
          have h47 : (0:ℝ) < u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination c3 - ex29 + h46
          have h61 : y14 = 0 := by linear_combination (ey14b c0) + ey12
          have h62 : y6 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey6 + (y0)*ey0 + (-u0 + u3)*ey0
          have h63 : y7 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u1 + u4)*ey1
          have h64 : y8 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + h62 + h63
          have h65 : y9 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey9 + (y2)*ey2 + (-u2 + u5)*ey2
          have h66 : y10 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + h64 + h65
          have h67 : y10 = x27 := by linear_combination h66 - h37
          have h68 : y11 = x28 := ey11.trans ((congrArg Real.sqrt h67).trans ex28.symm)
          have h69 : y15 = -u12 + x28 := by linear_combination ey15 + h68
          have h70 : y21 = 0 := by linear_combination ey21 + (y15)*h61 + (0)*h69
          have h71 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y3)*ey0 + (-u0 + u3)*ey3
          have h72 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y4)*ey1 + (-u1 + u4)*ey4
          have h73 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h71 + h72
          have h74 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y5)*ey2 + (-u2 + u5)*ey5
          have h75 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h73 + h74
          have h76 : y22 = 1 := by linear_combination ey22 + ey13 - h61
          have h77 : y23 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey23 + (y22)*h75 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h76
          have h78 : y24 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey24 + h70 + h77
          have h79 : (0:ℝ) ≤ -u0*u6 + u0*u9 + u1*u10 - u1*u7 - u10*u4 + u11*u2 - u11*u5 - u2*u8 + u3*u6 - u3*u9 + u4*u7 + u5*u8 := by linear_combination c1 - h78 + ey12
          exact (lt_irrefl (0:ℝ) (by linear_combination h47 + h79)).elim
        · rcases lt_or_ge x41 x29 with c4 | c4
          · have h28 : (0:ℝ) ≤ -u12 := by linear_combination c0 + ey12
            have h31 : u12 ≤ x29 := by linear_combination h28 - ex29
            have h32 : x31 = 0 := by linear_combination (ex31b h31) + ex29
            have h33 : x23 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ex23 + (x17)*ex17 + (-u0 + u3)*ex17
            have h34 : x24 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex24 + (x18)*ex18 + (-u1 + u4)*ex18
            have h35 : x25 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ex25 + h33 + h34
            have h36 : x26 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex26 + (x19)*ex19 + (-u2 + u5)*ex19
            have h37 : x27 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ex27 + h35 + h36
            have h38 : x38 = 0 := by linear_combination ex38 + (x32)*h32 + (0)*ex32
            have h39 : x33 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ex33 + (x20)*ex17 + (-u0 + u3)*ex20
            have h40 : x34 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ex34 + (x21)*ex18 + (-u1 + u4)*ex21
            have h41 : x35 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ex35 + h39 + h40
            have h42 : x36 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ex36 + (x22)*ex19 + (-u2 + u5)*ex22
            have h43 : x37 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex37 + h41 + h42
            have h44 : x39 = 1 := by linear_combination ex39 + ex30 - h32
            have h45 : x40 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex40 + (x39)*h43 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h44
            have h46 : x41 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ex41 + h38 + h45
            have h48 : (0:ℝ) < -u0*u6 + u0*u9 + u1*u10 - u1*u7 - u10*u4 + u11*u2 - u11*u5 - u2*u8 + u3*u6 - u3*u9 + u4*u7 + u5*u8 := by linear_combination c4 - h46 + ex29
            have h62 : y14 = 0 := by linear_combination (ey14b c0) + ey12
            have h63 : y6 = -2*u0*u3 + u0^(2:ℕ) + u3^(2:ℕ) := by linear_combination ey6 + (y0)*ey0 + (-u0 + u3)*ey0
            have h64 : y7 = -2*u1*u4 + u1^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey7 + (y1)*ey1 + (-u1 + u4)*ey1
            have h65 : y8 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey8 + h63 + h64
            have h66 : y9 = -2*u2*u5 + u2^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey9 + (y2)*ey2 + (-u2 + u5)*ey2
            have h67 : y10 = -2*u0*u3 + u0^(2:ℕ) - 2*u1*u4 + u1^(2:ℕ) - 2*u2*u5 + u2^(2:ℕ) + u3^(2:ℕ) + u4^(2:ℕ) + u5^(2:ℕ) := by linear_combination ey10 + h65 + h66
            have h68 : y10 = x27 := by linear_combination h67 - h37
            have h69 : y11 = x28 := ey11.trans ((congrArg Real.sqrt h68).trans ex28.symm)
            have h70 : y15 = -u12 + x28 := by linear_combination ey15 + h69
            have h71 : y21 = 0 := by linear_combination ey21 + (y15)*h62 + (0)*h70
            have h72 : y16 = u0*u6 - u0*u9 - u3*u6 + u3*u9 := by linear_combination ey16 + (y3)*ey0 + (-u0 + u3)*ey3
            have h73 : y17 = -u1*u10 + u1*u7 + u10*u4 - u4*u7 := by linear_combination ey17 + (y4)*ey1 + (-u1 + u4)*ey4
            have h74 : y18 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u3*u6 + u3*u9 - u4*u7 := by linear_combination ey18 + h72 + h73
            have h75 : y19 = -u11*u2 + u11*u5 + u2*u8 - u5*u8 := by linear_combination ey19 + (y5)*ey2 + (-u2 + u5)*ey5
            have h76 : y20 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey20 + h74 + h75
            have h77 : y22 = 1 := by linear_combination ey22 + ey13 - h62
            have h78 : y23 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey23 + (y22)*h76 + (u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8)*h77
            have h79 : y24 = u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination ey24 + h71 + h78
            have h80 : (0:ℝ) ≤ u0*u6 - u0*u9 - u1*u10 + u1*u7 + u10*u4 - u11*u2 + u11*u5 + u2*u8 - u3*u6 + u3*u9 - u4*u7 - u5*u8 := by linear_combination c2 - ey12 + h79
            exact (lt_irrefl (0:ℝ) (by linear_combination h48 + h80)).elim
          · have h80 : x43 = 0 := by linear_combination (ex43b c4) + ex29
            have h81 : x44 = 0 := by linear_combination (ex44b c3) + h80
            have h82 : x45 = 0 := by linear_combination ex45 + (x44)*h81 + (0)*h81
            have h83 : x46 = 0 := by linear_combination ex46 + h82 - h81
            have h84 : x48 = 0 := by linear_combination ex48 + (x47)*h83 + (0)*ex47
            have h85 : x50 = 1/2*s0 + 1/2*s1 := by linear_combination ex50 + (x49)*ex47 + (1/2)*ex49
            have h86 : x51 = 0 := by linear_combination ex51 + (x50)*h84 + (0)*h85
            have h87 : x52 = 1 := by linear_combination ex52 + ex30 - h84
            have h88 : x53 = s0 := by linear_combination ex53 + (s0)*h87
            have h89 : x54 = s0 := by linear_combination ex54 + h86 + h88
            have h90 : y26 = 0 := by linear_combination (ey26b c2) + ey12
            have h91 : y27 = 0 := by linear_combination (ey27b c1) + h90
            have h92 : y28 = 0 := by linear_combination ey28 + (y27)*h91 + (0)*h91
            have h93 : y29 = 0 := by linear_combination ey29 + h89
            have h94 : y30 = 1 := by linear_combination ey30 + ey13 - h92
            have h95 : y31 = 0 := by linear_combination ey31 + (y30)*h93 + (0)*h94
            have h96 : y31 = y12 := by linear_combination h95 - ey12
            exact h96

/-- zero leaves the lower time fixed -/
def Fact9 (s u n : Nat → ℝ) : Prop := (((n 0) - (s 0)) * ((1:ℝ) - ((if (0:ℝ) < (((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * (√(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2)))) - (u 12))) + ((((((u 3) - (u 0)) * ((u 9) - (u 6))) + (((u 4) - (u 1)) * ((u 10) - (u 7)))) + (((u 5) - (u 2)) * ((u 11) - (u 8)))) * ((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))))) then (1:ℝ) else (if (((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * (√(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2)))) - (u 12))) + ((((((u 3) - (u 0)) * ((u 9) - (u 6))) + (((u 4) - (u 1)) * ((u 10) - (u 7)))) + (((u 5) - (u 2)) * ((u 11) - (u 8)))) * ((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))))) < (0:ℝ) then (-1:ℝ) else (0:ℝ))) * (if (0:ℝ) < (((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * (√(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2)))) - (u 12))) + ((((((u 3) - (u 0)) * ((u 9) - (u 6))) + (((u 4) - (u 1)) * ((u 10) - (u 7)))) + (((u 5) - (u 2)) * ((u 11) - (u 8)))) * ((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))))) then (1:ℝ) else (if (((if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ)) * (√(((((u 3) - (u 0)) * ((u 3) - (u 0))) + (((u 4) - (u 1)) * ((u 4) - (u 1)))) + (((u 5) - (u 2)) * ((u 5) - (u 2)))) - (u 12))) + ((((((u 3) - (u 0)) * ((u 9) - (u 6))) + (((u 4) - (u 1)) * ((u 10) - (u 7)))) + (((u 5) - (u 2)) * ((u 11) - (u 8)))) * ((1:ℝ) - (if (0:ℝ) < (u 12) then (1:ℝ) else (0:ℝ))))) < (0:ℝ) then (-1:ℝ) else (0:ℝ)))))) = (0:ℝ)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 12 15 rfl rfl), ← (Graph.input wf s u 3 6 rfl rfl), ← (Graph.input wf s u 0 3 rfl rfl), ← (Graph.input wf s u 4 7 rfl rfl), ← (Graph.input wf s u 1 4 rfl rfl), ← (Graph.input wf s u 5 8 rfl rfl), ← (Graph.input wf s u 2 5 rfl rfl), ← (Graph.input wf s u 9 12 rfl rfl), ← (Graph.input wf s u 6 9 rfl rfl), ← (Graph.input wf s u 10 13 rfl rfl), ← (Graph.input wf s u 7 10 rfl rfl), ← (Graph.input wf s u 11 14 rfl rfl), ← (Graph.input wf s u 8 11 rfl rfl)]
  exact core9 (g.valR s u 0) (g.valR s u 1) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) _ _ _ _ _ _ _ _ _ _ _ _ (0:ℝ) (1:ℝ) (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) _ _ _ _ _ _ _ _ _ _ (-1:ℝ) (if (((if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) * (√(((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 6) - (g.valR s u 3))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 7) - (g.valR s u 4)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 8) - (g.valR s u 5)))) - (g.valR s u 15))) + ((((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 12) - (g.valR s u 9))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 13) - (g.valR s u 10)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 14) - (g.valR s u 11)))) * ((1:ℝ) - (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ))))) < (0:ℝ) then (-1:ℝ) else (0:ℝ)) (if (0:ℝ) < (((if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) * (√(((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 6) - (g.valR s u 3))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 7) - (g.valR s u 4)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 8) - (g.valR s u 5)))) - (g.valR s u 15))) + ((((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 12) - (g.valR s u 9))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 13) - (g.valR s u 10)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 14) - (g.valR s u 11)))) * ((1:ℝ) - (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ))))) then (1:ℝ) else (if (((if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ)) * (√(((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 6) - (g.valR s u 3))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 7) - (g.valR s u 4)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 8) - (g.valR s u 5)))) - (g.valR s u 15))) + ((((((g.valR s u 6) - (g.valR s u 3)) * ((g.valR s u 12) - (g.valR s u 9))) + (((g.valR s u 7) - (g.valR s u 4)) * ((g.valR s u 13) - (g.valR s u 10)))) + (((g.valR s u 8) - (g.valR s u 5)) * ((g.valR s u 14) - (g.valR s u 11)))) * ((1:ℝ) - (if (0:ℝ) < (g.valR s u 15) then (1:ℝ) else (0:ℝ))))) < (0:ℝ) then (-1:ℝ) else (0:ℝ))) _ _ _ _ (Graph.row wf s u 0 17 (.bin .sub 6 3) rfl rfl) (Graph.row wf s u 1 18 (.bin .sub 7 4) rfl rfl) (Graph.row wf s u 2 19 (.bin .sub 8 5) rfl rfl) (Graph.row wf s u 3 20 (.bin .sub 12 9) rfl rfl) (Graph.row wf s u 4 21 (.bin .sub 13 10) rfl rfl) (Graph.row wf s u 5 22 (.bin .sub 14 11) rfl rfl) (Graph.row wf s u 6 23 (.bin .mul 17 17) rfl rfl) (Graph.row wf s u 7 24 (.bin .mul 18 18) rfl rfl) (Graph.row wf s u 8 25 (.bin .add 23 24) rfl rfl) (Graph.row wf s u 9 26 (.bin .mul 19 19) rfl rfl) (Graph.row wf s u 10 27 (.bin .add 25 26) rfl rfl) (Graph.row wf s u 11 28 (.una .sqrt 27) rfl rfl) (Graph.row wf s u 12 29 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 13 30 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 31 (.ite .gt 15 29 30 29) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 31 (.ite .gt 15 29 30 29) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 32 (.bin .sub 28 15) rfl rfl) (Graph.row wf s u 16 33 (.bin .mul 17 20) rfl rfl) (Graph.row wf s u 17 34 (.bin .mul 18 21) rfl rfl) (Graph.row wf s u 18 35 (.bin .add 33 34) rfl rfl) (Graph.row wf s u 19 36 (.bin .mul 19 22) rfl rfl) (Graph.row wf s u 20 37 (.bin .add 35 36) rfl rfl) (Graph.row wf s u 21 38 (.bin .mul 31 32) rfl rfl) (Graph.row wf s u 22 39 (.bin .sub 30 31) rfl rfl) (Graph.row wf s u 23 40 (.bin .mul 37 39) rfl rfl) (Graph.row wf s u 24 41 (.bin .add 38 40) rfl rfl) (fun h => ite_no (Graph.row wf s u 26 43 (.ite .lt 41 29 42 29) rfl rfl) (not_lt.2 h)) (fun h => ite_no (Graph.row wf s u 27 44 (.ite .gt 41 29 30 43) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 28 45 (.bin .mul 44 44) rfl rfl) (Graph.row wf s u 29 46 (.bin .sub 45 44) rfl rfl) (Graph.row wf s u 30 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 31 48 (.bin .mul 46 47) rfl rfl) (Graph.row wf s u 32 49 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 33 50 (.bin .mul 47 49) rfl rfl) (Graph.row wf s u 34 51 (.bin .mul 48 50) rfl rfl) (Graph.row wf s u 35 52 (.bin .sub 30 48) rfl rfl) (Graph.row wf s u 36 53 (.bin .mul 0 52) rfl rfl) (Graph.row wf s u 37 54 (.bin .add 51 53) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) (fun h => ite_yes rfl h) (fun h => ite_no rfl (not_lt.2 h)) rfl rfl rfl rfl

theorem core10 (s0 s1 s2 u13 x30 x47 x48 x49 x50 x52 x55 x56 x57 x58 x59 x60 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex30 : x30 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex47 : x47 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex49 : x49 = (s0 + s1))
    (ex50 : x50 = (x47 * x49))
    (ex52 : x52 = (x30 - x48))
    (ex55 : x55 = (s1 * x48))
    (ex56 : x56 = (x50 * x52))
    (ex57 : x57 = (x55 + x56))
    (ex58 : x58 = (s2 * x48))
    (ex59 : x59 = (u13 * x52))
    (ex60 : x60 = (x58 + x59))
    (ey0 : y0 = (s1 - s0))
    (ey1 : y1 = (x60 - s2))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (s1 - x57))
    (ey5 : y5 = (y3 * y4))
    (ey6 : y6 = (u13 - s2))
    (ey7 : y7 = (y5 * y6))
    : y2 = y7 := by
  norm_num at ex30 ex47 ey3
  linear_combination (-1) * ey7 + (-y5) * ey6 + (s2 - u13) * ey5 + (s2*y4 - u13*y4) * ey3 + (2*s2 - 2*u13) * ey4 + ey2 + (y0) * ey1 + (-s2 + x60) * ey0 + (-s0 + s1) * ex60 + (-s0 + s1) * ex59 + (-s0 + s1) * ex58 + (-2*s2 + 2*u13) * ex57 + (-2*s2 + 2*u13) * ex56 + (-2*s2 + 2*u13) * ex55 + (-s0*u13 + s1*u13 - 2*s2*x50 + 2*u13*x50) * ex52 + (-s0*u13 + s1*u13 - 2*s2*x50 + 2*u13*x50) * ex30 + (-2*s2 + 2*s2*x48 + 2*u13 - 2*u13*x48) * ex50 + (2*s2*x48*x49 - 2*s2*x49 - 2*u13*x48*x49 + 2*u13*x49) * ex47 + (-s2 + s2*x48 + u13 - u13*x48) * ex49

/-- the stored entry follows the upper time -/
def Fact10 (s u n : Nat → ℝ) : Prop := (((s 1) - (s 0)) * ((n 2) - (s 2))) = (((2:ℝ) * ((s 1) - (n 1))) * ((u 13) - (s 2)))

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 13 16 rfl rfl)]
  exact core10 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 16) (g.valR s u 30) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 52) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) _ _ _ (2:ℝ) _ _ _ _ (Graph.row wf s u 13 30 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 30 47 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 32 49 (.bin .add 0 1) rfl rfl) (Graph.row wf s u 33 50 (.bin .mul 47 49) rfl rfl) (Graph.row wf s u 35 52 (.bin .sub 30 48) rfl rfl) (Graph.row wf s u 38 55 (.bin .mul 1 48) rfl rfl) (Graph.row wf s u 39 56 (.bin .mul 50 52) rfl rfl) (Graph.row wf s u 40 57 (.bin .add 55 56) rfl rfl) (Graph.row wf s u 41 58 (.bin .mul 2 48) rfl rfl) (Graph.row wf s u 42 59 (.bin .mul 16 52) rfl rfl) (Graph.row wf s u 43 60 (.bin .add 58 59) rfl rfl) rfl rfl rfl (by norm_num) rfl rfl rfl rfl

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
    Fact10 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h⟩

def gPlan : Near.Plan := (.branch [.fwd 17 50] (43) (.leaf [.back 41, .fwd 43 4, .fwd 48 1, .fwd 51 7, .fwd 59 2]) (.branch [.back 41, .fwd 43 2, .fwd 46 1, .fwd 48 1, .fwd 51 10] (44) (.leaf [.fwd 44 3, .fwd 48 1, .fwd 51 10]) (.leaf [.back 41, .fwd 41 1, .fwd 44 3, .fwd 48 1, .fwd 51 10])))
def gStep : StepCert := ⟨100, gPlan, [(0, 875521, 65), (1, 756225, 64), (2, 917505, 44)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0)], [(14, 0, 0), (26, 753667, 24), (27, 753667, 24)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(875521, 65), (756225, 64), (917505, 44)], [(14, 0, 0), (26, 753667, 24), (27, 753667, 24)], 1, [(875521, 65), (756225, 64), (917505, 44)], [(14, 0, 0), (26, 753667, 24), (27, 753667, 24)]⟩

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
def stepSource : Source := ⟨3, 14, 0, [
    .state 0,
    .state 1,
    .state 2,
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
    .bin .sub 6 3,
    .bin .sub 7 4,
    .bin .sub 8 5,
    .bin .sub 12 9,
    .bin .sub 13 10,
    .bin .sub 14 11,
    .bin .mul 17 17,
    .bin .mul 18 18,
    .bin .add 23 24,
    .bin .mul 19 19,
    .bin .add 25 26,
    .una .sqrt 27,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 15 29 30 29,
    .bin .sub 28 15,
    .bin .mul 17 20,
    .bin .mul 18 21,
    .bin .add 33 34,
    .bin .mul 19 22,
    .bin .add 35 36,
    .bin .mul 31 32,
    .bin .sub 30 31,
    .bin .mul 37 39,
    .bin .add 38 40,
    .lit 0xbff0000000000000 (-1) 1,
    .ite .lt 41 29 42 29,
    .ite .gt 41 29 30 43,
    .bin .mul 44 44,
    .bin .sub 45 44,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 46 47,
    .bin .add 0 1,
    .bin .mul 47 49,
    .bin .mul 48 50,
    .bin .sub 30 48,
    .bin .mul 0 52,
    .bin .add 51 53,
    .bin .mul 1 48,
    .bin .mul 50 52,
    .bin .add 55 56,
    .bin .mul 2 48,
    .bin .mul 16 52,
    .bin .add 58 59,
    .lit 0x3ff0000040000000 (4194305) 4194304,
    .lit 0x4050000000000000 (64) 1,
    .lit 0xc190000000000000 (-67108864) 1,
    .lit 0x4190000000000000 (67108864) 1,
    .lit 0xc0f0000000000000 (-65536) 1,
    .lit 0x40f0000000000000 (65536) 1],
  [54, 57, 60], [⟨.ge, 0, 29⟩, ⟨.le, 0, 30⟩, ⟨.ge, 1, 61⟩, ⟨.le, 1, 62⟩, ⟨.ge, 2, 63⟩, ⟨.le, 2, 64⟩, ⟨.ge, 3, 63⟩, ⟨.le, 3, 29⟩, ⟨.ge, 4, 63⟩, ⟨.le, 4, 64⟩, ⟨.ge, 5, 63⟩, ⟨.le, 5, 64⟩, ⟨.ge, 6, 30⟩, ⟨.le, 6, 64⟩, ⟨.ge, 7, 63⟩, ⟨.le, 7, 64⟩, ⟨.ge, 8, 63⟩, ⟨.le, 8, 64⟩, ⟨.ge, 9, 65⟩, ⟨.le, 9, 66⟩, ⟨.ge, 10, 65⟩, ⟨.le, 10, 66⟩, ⟨.ge, 11, 65⟩, ⟨.le, 11, 66⟩, ⟨.ge, 12, 65⟩, ⟨.le, 12, 66⟩, ⟨.ge, 13, 65⟩, ⟨.le, 13, 66⟩, ⟨.ge, 14, 65⟩, ⟨.le, 14, 66⟩, ⟨.ge, 15, 29⟩, ⟨.le, 15, 64⟩, ⟨.ge, 16, 63⟩, ⟨.le, 16, 64⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
