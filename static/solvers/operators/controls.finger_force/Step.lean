import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 13, [
    .bin .mul 1 5,
    .bin .add 4 14,
    .bin .add 2 6,
    .bin .mul 7 15,
    .bin .add 8 17,
    .bin .mul 9 16,
    .bin .add 18 19,
    .bin .mul 3 10,
    .bin .add 20 21,
    .bin .sub 11 22,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 23 24 25 24,
    .bin .sub 22 12,
    .ite .gt 27 24 25 24,
    .bin .mul 11 26,
    .bin .sub 25 26,
    .bin .sub 30 28,
    .bin .mul 22 31,
    .bin .add 29 32,
    .bin .mul 12 28,
    .bin .add 33 34,
    .bin .mul 13 35,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1],
  [36], [⟨.ge, 1, 37⟩, ⟨.le, 1, 25⟩, ⟨.ge, 2, 38⟩, ⟨.le, 2, 39⟩, ⟨.ge, 3, 38⟩, ⟨.le, 3, 39⟩, ⟨.ge, 4, 38⟩, ⟨.le, 4, 39⟩, ⟨.ge, 5, 38⟩, ⟨.le, 5, 39⟩, ⟨.ge, 6, 38⟩, ⟨.le, 6, 39⟩, ⟨.ge, 7, 38⟩, ⟨.le, 7, 39⟩, ⟨.ge, 8, 38⟩, ⟨.le, 8, 39⟩, ⟨.ge, 9, 38⟩, ⟨.le, 9, 39⟩, ⟨.ge, 10, 38⟩, ⟨.le, 10, 39⟩, ⟨.ge, 11, 38⟩, ⟨.le, 11, 24⟩, ⟨.ge, 12, 24⟩, ⟨.le, 12, 39⟩, ⟨.ge, 13, 38⟩, ⟨.le, 13, 39⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 131, 139, 37, [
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
    .madw 7 1 8 5,
    .ldF 138 7 0,
    .cvta 10 2,
    .madw 12 1 104 10,
    .ldF 5 12 0,
    .ldF 6 12 8,
    .ldF 7 12 16,
    .ldF 8 12 24,
    .ldF 9 12 32,
    .ldF 10 12 40,
    .ldF 11 12 48,
    .ldF 12 12 56,
    .ldF 13 12 64,
    .ldF 14 12 72,
    .ldF 15 12 80,
    .ldF 16 12 88,
    .ldF 17 12 96,
    .bin .mul 18 5 9,
    .bin .add 21 8 18,
    .bin .add 24 6 10,
    .bin .mul 27 11 21,
    .bin .add 30 12 27,
    .bin .mul 33 13 24,
    .bin .add 36 30 33,
    .bin .mul 39 7 14,
    .bin .add 42 36 39,
    .bin .sub 45 15 42,
    .immF 88 4607182418800017408,
    .immF 130 0,
    .sel .gt 48 45 130 88 130,
    .bin .sub 53 42 16,
    .sel .gt 56 53 130 88 130,
    .bin .mul 61 15 48,
    .bin .sub 64 88 48,
    .bin .sub 67 64 56,
    .bin .mul 70 42 67,
    .bin .add 73 61 70,
    .bin .mul 76 16 56,
    .bin .add 79 73 76,
    .bin .mul 82 17 79,
    .immF 86 13830554455654793216,
    .bit .ge 15 5 86,
    .imm32 130 1,
    .and32 16 130 15,
    .bit .le 19 5 88,
    .and32 20 16 19,
    .immF 134 13839561654909534208,
    .bit .ge 23 6 134,
    .and32 24 20 23,
    .immF 136 4616189618054758400,
    .bit .le 27 6 136,
    .and32 28 24 27,
    .bit .ge 31 7 134,
    .and32 32 28 31,
    .bit .le 35 7 136,
    .and32 36 32 35,
    .bit .ge 39 8 134,
    .and32 40 36 39,
    .bit .le 43 8 136,
    .and32 44 40 43,
    .bit .ge 47 9 134,
    .and32 48 44 47,
    .bit .le 51 9 136,
    .and32 52 48 51,
    .bit .ge 55 10 134,
    .and32 56 52 55,
    .bit .le 59 10 136,
    .and32 60 56 59,
    .bit .ge 63 11 134,
    .and32 64 60 63,
    .bit .le 67 11 136,
    .and32 68 64 67,
    .bit .ge 71 12 134,
    .and32 72 68 71,
    .bit .le 75 12 136,
    .and32 76 72 75,
    .bit .ge 79 13 134,
    .and32 80 76 79,
    .bit .le 83 13 136,
    .and32 84 80 83,
    .bit .ge 87 14 134,
    .and32 88 84 87,
    .bit .le 91 14 136,
    .and32 92 88 91,
    .bit .ge 95 15 134,
    .and32 96 92 95,
    .bit .le 99 15 130,
    .and32 100 96 99,
    .bit .ge 103 16 130,
    .and32 104 100 103,
    .bit .le 107 16 136,
    .and32 108 104 107,
    .bit .ge 111 17 134,
    .and32 112 108 111,
    .bit .le 115 17 136,
    .and32 116 112 115,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 130 1,
    .imm32 128 0], .next⟩,
  ⟨some 3, true, [
    .and32 130 130 116,
    .add32 128 128 1,
    .setpR .lt 3 128 8,
    .movF 138 82], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 27 3,
    .madw 29 1 8 27,
    .cvta 31 4,
    .madw 33 1 4 31,
    .stF 29 0 138,
    .st32 33 0 130], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 0, 0, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 0],
  [0, 0],
  [0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(82, (.val 36))], [(130, (.flg true 0)), (116, (.flg false 67108863)), (128, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(138, (.val 0))], [(1, .env), (130, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex14 : x14 = (u0 * u4))
    (ex15 : x15 = (u3 + x14))
    (ex16 : x16 = (u1 + u5))
    (ex17 : x17 = (u6 * x15))
    (ex18 : x18 = (u7 + x17))
    (ex19 : x19 = (u8 * x16))
    (ex20 : x20 = (x18 + x19))
    (ex21 : x21 = (u2 * u9))
    (ex22 : x22 = (x20 + x21))
    (ex23 : x23 = (u10 - x22))
    (ex24 : x24 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26a : x24 < x23 → x26 = x25)
    (ex26b : x23 ≤ x24 → x26 = x24)
    (ex27 : x27 = (x22 - u11))
    (ex28a : x24 < x27 → x28 = x25)
    (ex28b : x27 ≤ x24 → x28 = x24)
    (ex29 : x29 = (u10 * x26))
    (ex30 : x30 = (x25 - x26))
    (ex31 : x31 = (x30 - x28))
    (ex32 : x32 = (x22 * x31))
    (ex33 : x33 = (x29 + x32))
    (ex34 : x34 = (u11 * x28))
    (ex35 : x35 = (x33 + x34))
    (ex36 : x36 = (u12 * x35))
    (g21 : u10 ≤ x24 + ((0:ℕ):ℝ)/2^0)
    (g22 : x24 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u10 * u12))
    (ey1 : y1 = (y0 - x36))
    (ey2 : y2 = (u11 * u12))
    (ey3 : y3 = (y2 - x36))
    (ey4 : y4 = (y1 * y3))
    (ey5 : y5 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y4 ≤ y5 := by
  rcases lt_or_ge x24 x27 with c0 | c0
  · rcases lt_or_ge x24 x23 with c1 | c1
    · have h21 : (0:ℝ) ≤ -u10 := by linear_combination g21 + ex24
      have h22 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex24
      have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h32 : x23 = -u0*u4*u6 - u1*u8 + u10 - u2*u9 - u3*u6 - u5*u8 - u7 := by linear_combination ex23 - h31
      have h33 : (0:ℝ) < -u0*u4*u6 - u1*u8 + u10 - u2*u9 - u3*u6 - u5*u8 - u7 := by linear_combination c1 - ex24 + h32
      have h34 : x27 = u0*u4*u6 + u1*u8 - u11 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex27 + h31
      have h35 : (0:ℝ) < u0*u4*u6 + u1*u8 - u11 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination c0 - ex24 + h34
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h21 + 1/2*h22 + 1/2*h33 + 1/2*h35)).elim
    · have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h36 : x26 = 0 := by linear_combination (ex26b c1) + ex24
      have h37 : x29 = 0 := by linear_combination ex29 + (u10)*h36
      have h38 : x30 = 1 := by linear_combination ex30 + ex25 - h36
      have h39 : x28 = 1 := by linear_combination (ex28a c0) + ex25
      have h40 : x31 = 0 := by linear_combination ex31 + h38 - h39
      have h41 : x32 = 0 := by linear_combination ex32 + (x31)*h31 + (u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7)*h40
      have h42 : x33 = 0 := by linear_combination ex33 + h37 + h41
      have h43 : x34 = u11 := by linear_combination ex34 + (u11)*h39
      have h44 : x35 = u11 := by linear_combination ex35 + h42 + h43
      have h45 : x36 = u11*u12 := by linear_combination ex36 + (u12)*h44
      have h46 : y1 = u10*u12 - u11*u12 := by linear_combination ey1 + ey0 - h45
      have h47 : y3 = 0 := by linear_combination ey3 + ey2 - h45
      have h48 : y4 = 0 := by linear_combination ey4 + (y3)*h46 + (u10*u12 - u11*u12)*h47
      have h49 : (0:ℝ) ≤ 0 := by norm_num
      have h50 : y4 ≤ y5 := by linear_combination h49 + h48 - ey5
      exact h50
  · rcases lt_or_ge x24 x23 with c1 | c1
    · have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h36 : x26 = 1 := by linear_combination (ex26a c1) + ex25
      have h37 : x29 = u10 := by linear_combination ex29 + (u10)*h36
      have h38 : x30 = 0 := by linear_combination ex30 + ex25 - h36
      have h39 : x28 = 0 := by linear_combination (ex28b c0) + ex24
      have h40 : x31 = 0 := by linear_combination ex31 + h38 - h39
      have h41 : x32 = 0 := by linear_combination ex32 + (x31)*h31 + (u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7)*h40
      have h42 : x33 = u10 := by linear_combination ex33 + h37 + h41
      have h43 : x34 = 0 := by linear_combination ex34 + (u11)*h39
      have h44 : x35 = u10 := by linear_combination ex35 + h42 + h43
      have h45 : x36 = u10*u12 := by linear_combination ex36 + (u12)*h44
      have h46 : y1 = 0 := by linear_combination ey1 + ey0 - h45
      have h47 : y3 = -u10*u12 + u11*u12 := by linear_combination ey3 + ey2 - h45
      have h48 : y4 = 0 := by linear_combination ey4 + (y3)*h46 + (0)*h47
      have h49 : (0:ℝ) ≤ 0 := by norm_num
      have h50 : y4 ≤ y5 := by linear_combination h49 + h48 - ey5
      exact h50
    · have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h32 : x23 = -u0*u4*u6 - u1*u8 + u10 - u2*u9 - u3*u6 - u5*u8 - u7 := by linear_combination ex23 - h31
      have h33 : (0:ℝ) ≤ u0*u4*u6 + u1*u8 - u10 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination c1 - h32 + ex24
      have h34 : x27 = u0*u4*u6 + u1*u8 - u11 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex27 + h31
      have h35 : (0:ℝ) ≤ -u0*u4*u6 - u1*u8 + u11 - u2*u9 - u3*u6 - u5*u8 - u7 := by linear_combination c0 - h34 + ex24
      have h36 : x26 = 0 := by linear_combination (ex26b c1) + ex24
      have h37 : x29 = 0 := by linear_combination ex29 + (u10)*h36
      have h38 : x30 = 1 := by linear_combination ex30 + ex25 - h36
      have h39 : x28 = 0 := by linear_combination (ex28b c0) + ex24
      have h40 : x31 = 1 := by linear_combination ex31 + h38 - h39
      have h41 : x32 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex32 + (x31)*h31 + (u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7)*h40
      have h42 : x33 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex33 + h37 + h41
      have h43 : x34 = 0 := by linear_combination ex34 + (u11)*h39
      have h44 : x35 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex35 + h42 + h43
      have h45 : x36 = u0*u12*u4*u6 + u1*u12*u8 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ex36 + (u12)*h44
      have h46 : y1 = -u0*u12*u4*u6 - u1*u12*u8 + u10*u12 - u12*u2*u9 - u12*u3*u6 - u12*u5*u8 - u12*u7 := by linear_combination ey1 + ey0 - h45
      have h47 : y3 = -u0*u12*u4*u6 - u1*u12*u8 + u11*u12 - u12*u2*u9 - u12*u3*u6 - u12*u5*u8 - u12*u7 := by linear_combination ey3 + ey2 - h45
      have h48 : y4 = 2*u0*u1*u12^(2:ℕ)*u4*u6*u8 - u0*u10*u12^(2:ℕ)*u4*u6 - u0*u11*u12^(2:ℕ)*u4*u6 + 2*u0*u12^(2:ℕ)*u2*u4*u6*u9 + 2*u0*u12^(2:ℕ)*u3*u4*u6^(2:ℕ) + 2*u0*u12^(2:ℕ)*u4*u5*u6*u8 + 2*u0*u12^(2:ℕ)*u4*u6*u7 + u0^(2:ℕ)*u12^(2:ℕ)*u4^(2:ℕ)*u6^(2:ℕ) - u1*u10*u12^(2:ℕ)*u8 - u1*u11*u12^(2:ℕ)*u8 + 2*u1*u12^(2:ℕ)*u2*u8*u9 + 2*u1*u12^(2:ℕ)*u3*u6*u8 + 2*u1*u12^(2:ℕ)*u5*u8^(2:ℕ) + 2*u1*u12^(2:ℕ)*u7*u8 + u1^(2:ℕ)*u12^(2:ℕ)*u8^(2:ℕ) + u10*u11*u12^(2:ℕ) - u10*u12^(2:ℕ)*u2*u9 - u10*u12^(2:ℕ)*u3*u6 - u10*u12^(2:ℕ)*u5*u8 - u10*u12^(2:ℕ)*u7 - u11*u12^(2:ℕ)*u2*u9 - u11*u12^(2:ℕ)*u3*u6 - u11*u12^(2:ℕ)*u5*u8 - u11*u12^(2:ℕ)*u7 + 2*u12^(2:ℕ)*u2*u3*u6*u9 + 2*u12^(2:ℕ)*u2*u5*u8*u9 + 2*u12^(2:ℕ)*u2*u7*u9 + u12^(2:ℕ)*u2^(2:ℕ)*u9^(2:ℕ) + 2*u12^(2:ℕ)*u3*u5*u6*u8 + 2*u12^(2:ℕ)*u3*u6*u7 + u12^(2:ℕ)*u3^(2:ℕ)*u6^(2:ℕ) + 2*u12^(2:ℕ)*u5*u7*u8 + u12^(2:ℕ)*u5^(2:ℕ)*u8^(2:ℕ) + u12^(2:ℕ)*u7^(2:ℕ) := by linear_combination ey4 + (y3)*h46 + (-u0*u12*u4*u6 - u1*u12*u8 + u10*u12 - u12*u2*u9 - u12*u3*u6 - u12*u5*u8 - u12*u7)*h47
      have h49 : (0:ℝ) ≤ -2*u0*u1*u4*u6*u8 + u0*u10*u4*u6 + u0*u11*u4*u6 - 2*u0*u2*u4*u6*u9 - 2*u0*u3*u4*u6^(2:ℕ) - 2*u0*u4*u5*u6*u8 - 2*u0*u4*u6*u7 - u0^(2:ℕ)*u4^(2:ℕ)*u6^(2:ℕ) + u1*u10*u8 + u1*u11*u8 - 2*u1*u2*u8*u9 - 2*u1*u3*u6*u8 - 2*u1*u5*u8^(2:ℕ) - 2*u1*u7*u8 - u1^(2:ℕ)*u8^(2:ℕ) - u10*u11 + u10*u2*u9 + u10*u3*u6 + u10*u5*u8 + u10*u7 + u11*u2*u9 + u11*u3*u6 + u11*u5*u8 + u11*u7 - 2*u2*u3*u6*u9 - 2*u2*u5*u8*u9 - 2*u2*u7*u9 - u2^(2:ℕ)*u9^(2:ℕ) - 2*u3*u5*u6*u8 - 2*u3*u6*u7 - u3^(2:ℕ)*u6^(2:ℕ) - 2*u5*u7*u8 - u5^(2:ℕ)*u8^(2:ℕ) - u7^(2:ℕ) := by linear_combination (mul_nonneg h33 h35)
      have h50 : (0:ℝ) ≤ -2*u0*u1*u12^(2:ℕ)*u4*u6*u8 + u0*u10*u12^(2:ℕ)*u4*u6 + u0*u11*u12^(2:ℕ)*u4*u6 - 2*u0*u12^(2:ℕ)*u2*u4*u6*u9 - 2*u0*u12^(2:ℕ)*u3*u4*u6^(2:ℕ) - 2*u0*u12^(2:ℕ)*u4*u5*u6*u8 - 2*u0*u12^(2:ℕ)*u4*u6*u7 - u0^(2:ℕ)*u12^(2:ℕ)*u4^(2:ℕ)*u6^(2:ℕ) + u1*u10*u12^(2:ℕ)*u8 + u1*u11*u12^(2:ℕ)*u8 - 2*u1*u12^(2:ℕ)*u2*u8*u9 - 2*u1*u12^(2:ℕ)*u3*u6*u8 - 2*u1*u12^(2:ℕ)*u5*u8^(2:ℕ) - 2*u1*u12^(2:ℕ)*u7*u8 - u1^(2:ℕ)*u12^(2:ℕ)*u8^(2:ℕ) - u10*u11*u12^(2:ℕ) + u10*u12^(2:ℕ)*u2*u9 + u10*u12^(2:ℕ)*u3*u6 + u10*u12^(2:ℕ)*u5*u8 + u10*u12^(2:ℕ)*u7 + u11*u12^(2:ℕ)*u2*u9 + u11*u12^(2:ℕ)*u3*u6 + u11*u12^(2:ℕ)*u5*u8 + u11*u12^(2:ℕ)*u7 - 2*u12^(2:ℕ)*u2*u3*u6*u9 - 2*u12^(2:ℕ)*u2*u5*u8*u9 - 2*u12^(2:ℕ)*u2*u7*u9 - u12^(2:ℕ)*u2^(2:ℕ)*u9^(2:ℕ) - 2*u12^(2:ℕ)*u3*u5*u6*u8 - 2*u12^(2:ℕ)*u3*u6*u7 - u12^(2:ℕ)*u3^(2:ℕ)*u6^(2:ℕ) - 2*u12^(2:ℕ)*u5*u7*u8 - u12^(2:ℕ)*u5^(2:ℕ)*u8^(2:ℕ) - u12^(2:ℕ)*u7^(2:ℕ) := by linear_combination (mul_nonneg (sq_nonneg (u12^(1:ℕ))) h49)
      have h51 : y4 ≤ y5 := by linear_combination h50 + h48 - ey5
      exact h51

/-- force between geared limits -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((((u 10) * (u 12)) - (n 0)) * (((u 11) * (u 12)) - (n 0))) ≤ (0:ℝ)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 10 11 rfl rfl), ← (Graph.input wf s u 12 13 rfl rfl), ← (Graph.input wf s u 11 12 rfl rfl)]
  exact core0 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 14 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 1 15 (.bin .add 4 14) rfl rfl) (Graph.row wf s u 2 16 (.bin .add 2 6) rfl rfl) (Graph.row wf s u 3 17 (.bin .mul 7 15) rfl rfl) (Graph.row wf s u 4 18 (.bin .add 8 17) rfl rfl) (Graph.row wf s u 5 19 (.bin .mul 9 16) rfl rfl) (Graph.row wf s u 6 20 (.bin .add 18 19) rfl rfl) (Graph.row wf s u 7 21 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 8 22 (.bin .add 20 21) rfl rfl) (Graph.row wf s u 9 23 (.bin .sub 11 22) rfl rfl) (Graph.row wf s u 10 24 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 11 25 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 12 26 (.ite .gt 23 24 25 24) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 12 26 (.ite .gt 23 24 25 24) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 13 27 (.bin .sub 22 12) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 28 (.ite .gt 27 24 25 24) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 28 (.ite .gt 27 24 25 24) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 29 (.bin .mul 11 26) rfl rfl) (Graph.row wf s u 16 30 (.bin .sub 25 26) rfl rfl) (Graph.row wf s u 17 31 (.bin .sub 30 28) rfl rfl) (Graph.row wf s u 18 32 (.bin .mul 22 31) rfl rfl) (Graph.row wf s u 19 33 (.bin .add 29 32) rfl rfl) (Graph.row wf s u 20 34 (.bin .mul 12 28) rfl rfl) (Graph.row wf s u 21 35 (.bin .add 33 34) rfl rfl) (Graph.row wf s u 22 36 (.bin .mul 13 35) rfl rfl) (h.get 21 ⟨.le, 11, 24⟩ rfl) (h.get 22 ⟨.ge, 12, 24⟩ rfl) rfl rfl rfl rfl rfl (by norm_num)

theorem core1 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 : ℝ)
    (ex14 : x14 = (u0 * u4))
    (ex15 : x15 = (u3 + x14))
    (ex16 : x16 = (u1 + u5))
    (ex17 : x17 = (u6 * x15))
    (ex18 : x18 = (u7 + x17))
    (ex19 : x19 = (u8 * x16))
    (ex20 : x20 = (x18 + x19))
    (ex21 : x21 = (u2 * u9))
    (ex22 : x22 = (x20 + x21))
    (ex23 : x23 = (u10 - x22))
    (ex24 : x24 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26a : x24 < x23 → x26 = x25)
    (ex26b : x23 ≤ x24 → x26 = x24)
    (ex27 : x27 = (x22 - u11))
    (ex28a : x24 < x27 → x28 = x25)
    (ex28b : x27 ≤ x24 → x28 = x24)
    (ex29 : x29 = (u10 * x26))
    (ex30 : x30 = (x25 - x26))
    (ex31 : x31 = (x30 - x28))
    (ex32 : x32 = (x22 * x31))
    (ex33 : x33 = (x29 + x32))
    (ex34 : x34 = (u11 * x28))
    (ex35 : x35 = (x33 + x34))
    (ex36 : x36 = (u12 * x35))
    (g21 : u10 ≤ x24 + ((0:ℕ):ℝ)/2^0)
    (g22 : x24 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u2 * u9))
    (ey1 : y1 = (u3 * u6))
    (ey2 : y2 = (u7 + y1))
    (ey3 : y3 = (u5 * u8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u4 * u6))
    (ey6 : y6 = (u0 * y5))
    (ey7 : y7 = (y4 + y6))
    (ey8 : y8 = (u1 * u8))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (y0 + y9))
    (ey11 : y11 = (u12 * y10))
    (ey12 : y12 = (y11 - x36))
    (ey13 : y13 = (u10 * u12))
    (ey14 : y14 = (y13 - x36))
    (ey15 : y15 = (y12 * y14))
    (ey16 : y16 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y15 ≤ y16 := by
  rcases lt_or_ge x24 x27 with c0 | c0
  · rcases lt_or_ge x24 x23 with c1 | c1
    · have h21 : (0:ℝ) ≤ -u10 := by linear_combination g21 + ex24
      have h22 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex24
      have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h32 : x23 = -u0*u4*u6 - u1*u8 + u10 - u2*u9 - u3*u6 - u5*u8 - u7 := by linear_combination ex23 - h31
      have h33 : (0:ℝ) < -u0*u4*u6 - u1*u8 + u10 - u2*u9 - u3*u6 - u5*u8 - u7 := by linear_combination c1 - ex24 + h32
      have h34 : x27 = u0*u4*u6 + u1*u8 - u11 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex27 + h31
      have h35 : (0:ℝ) < u0*u4*u6 + u1*u8 - u11 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination c0 - ex24 + h34
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h21 + 1/2*h22 + 1/2*h33 + 1/2*h35)).elim
    · have h21 : (0:ℝ) ≤ -u10 := by linear_combination g21 + ex24
      have h22 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex24
      have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h34 : x27 = u0*u4*u6 + u1*u8 - u11 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex27 + h31
      have h35 : (0:ℝ) < u0*u4*u6 + u1*u8 - u11 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination c0 - ex24 + h34
      have h36 : y2 = u3*u6 + u7 := by linear_combination ey2 + ey1
      have h37 : y4 = u3*u6 + u5*u8 + u7 := by linear_combination ey4 + h36 + ey3
      have h38 : y6 = u0*u4*u6 := by linear_combination ey6 + (u0)*ey5
      have h39 : y7 = u0*u4*u6 + u3*u6 + u5*u8 + u7 := by linear_combination ey7 + h37 + h38
      have h40 : y9 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ey9 + h39 + ey8
      have h41 : y10 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ey10 + ey0 + h40
      have h42 : y11 = u0*u12*u4*u6 + u1*u12*u8 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ey11 + (u12)*h41
      have h43 : x26 = 0 := by linear_combination (ex26b c1) + ex24
      have h44 : x29 = 0 := by linear_combination ex29 + (u10)*h43
      have h45 : x30 = 1 := by linear_combination ex30 + ex25 - h43
      have h46 : x28 = 1 := by linear_combination (ex28a c0) + ex25
      have h47 : x31 = 0 := by linear_combination ex31 + h45 - h46
      have h48 : x32 = 0 := by linear_combination ex32 + (x31)*h31 + (u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7)*h47
      have h49 : x33 = 0 := by linear_combination ex33 + h44 + h48
      have h50 : x34 = u11 := by linear_combination ex34 + (u11)*h46
      have h51 : x35 = u11 := by linear_combination ex35 + h49 + h50
      have h52 : x36 = u11*u12 := by linear_combination ex36 + (u12)*h51
      have h53 : y12 = u0*u12*u4*u6 + u1*u12*u8 - u11*u12 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ey12 + h42 - h52
      have h54 : y14 = u10*u12 - u11*u12 := by linear_combination ey14 + ey13 - h52
      have h55 : y15 = u0*u10*u12^(2:ℕ)*u4*u6 - u0*u11*u12^(2:ℕ)*u4*u6 + u1*u10*u12^(2:ℕ)*u8 - u1*u11*u12^(2:ℕ)*u8 - u10*u11*u12^(2:ℕ) + u10*u12^(2:ℕ)*u2*u9 + u10*u12^(2:ℕ)*u3*u6 + u10*u12^(2:ℕ)*u5*u8 + u10*u12^(2:ℕ)*u7 - u11*u12^(2:ℕ)*u2*u9 - u11*u12^(2:ℕ)*u3*u6 - u11*u12^(2:ℕ)*u5*u8 - u11*u12^(2:ℕ)*u7 + u11^(2:ℕ)*u12^(2:ℕ) := by linear_combination ey15 + (y14)*h53 + (u0*u12*u4*u6 + u1*u12*u8 - u11*u12 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7)*h54
      have h56 : (0:ℝ) ≤ -u10 + u11 := by linear_combination h21 + h22
      have h57 : (0:ℝ) ≤ -u0*u10*u4*u6 + u0*u11*u4*u6 - u1*u10*u8 + u1*u11*u8 + u10*u11 - u10*u2*u9 - u10*u3*u6 - u10*u5*u8 - u10*u7 + u11*u2*u9 + u11*u3*u6 + u11*u5*u8 + u11*u7 - u11^(2:ℕ) := by linear_combination (mul_nonneg h35.le h56)
      have h58 : (0:ℝ) ≤ -u0*u10*u12^(2:ℕ)*u4*u6 + u0*u11*u12^(2:ℕ)*u4*u6 - u1*u10*u12^(2:ℕ)*u8 + u1*u11*u12^(2:ℕ)*u8 + u10*u11*u12^(2:ℕ) - u10*u12^(2:ℕ)*u2*u9 - u10*u12^(2:ℕ)*u3*u6 - u10*u12^(2:ℕ)*u5*u8 - u10*u12^(2:ℕ)*u7 + u11*u12^(2:ℕ)*u2*u9 + u11*u12^(2:ℕ)*u3*u6 + u11*u12^(2:ℕ)*u5*u8 + u11*u12^(2:ℕ)*u7 - u11^(2:ℕ)*u12^(2:ℕ) := by linear_combination (mul_nonneg (sq_nonneg (u12^(1:ℕ))) h57)
      have h59 : y15 ≤ y16 := by linear_combination h58 + h55 - ey16
      exact h59
  · rcases lt_or_ge x24 x23 with c1 | c1
    · have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h36 : y2 = u3*u6 + u7 := by linear_combination ey2 + ey1
      have h37 : y4 = u3*u6 + u5*u8 + u7 := by linear_combination ey4 + h36 + ey3
      have h38 : y6 = u0*u4*u6 := by linear_combination ey6 + (u0)*ey5
      have h39 : y7 = u0*u4*u6 + u3*u6 + u5*u8 + u7 := by linear_combination ey7 + h37 + h38
      have h40 : y9 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ey9 + h39 + ey8
      have h41 : y10 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ey10 + ey0 + h40
      have h42 : y11 = u0*u12*u4*u6 + u1*u12*u8 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ey11 + (u12)*h41
      have h43 : x26 = 1 := by linear_combination (ex26a c1) + ex25
      have h44 : x29 = u10 := by linear_combination ex29 + (u10)*h43
      have h45 : x30 = 0 := by linear_combination ex30 + ex25 - h43
      have h46 : x28 = 0 := by linear_combination (ex28b c0) + ex24
      have h47 : x31 = 0 := by linear_combination ex31 + h45 - h46
      have h48 : x32 = 0 := by linear_combination ex32 + (x31)*h31 + (u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7)*h47
      have h49 : x33 = u10 := by linear_combination ex33 + h44 + h48
      have h50 : x34 = 0 := by linear_combination ex34 + (u11)*h46
      have h51 : x35 = u10 := by linear_combination ex35 + h49 + h50
      have h52 : x36 = u10*u12 := by linear_combination ex36 + (u12)*h51
      have h53 : y12 = u0*u12*u4*u6 + u1*u12*u8 - u10*u12 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ey12 + h42 - h52
      have h54 : y14 = 0 := by linear_combination ey14 + ey13 - h52
      have h55 : y15 = 0 := by linear_combination ey15 + (y14)*h53 + (u0*u12*u4*u6 + u1*u12*u8 - u10*u12 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7)*h54
      have h56 : (0:ℝ) ≤ 0 := by norm_num
      have h57 : y15 ≤ y16 := by linear_combination h56 + h55 - ey16
      exact h57
    · have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h36 : y2 = u3*u6 + u7 := by linear_combination ey2 + ey1
      have h37 : y4 = u3*u6 + u5*u8 + u7 := by linear_combination ey4 + h36 + ey3
      have h38 : y6 = u0*u4*u6 := by linear_combination ey6 + (u0)*ey5
      have h39 : y7 = u0*u4*u6 + u3*u6 + u5*u8 + u7 := by linear_combination ey7 + h37 + h38
      have h40 : y9 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ey9 + h39 + ey8
      have h41 : y10 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ey10 + ey0 + h40
      have h42 : y11 = u0*u12*u4*u6 + u1*u12*u8 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ey11 + (u12)*h41
      have h43 : x26 = 0 := by linear_combination (ex26b c1) + ex24
      have h44 : x29 = 0 := by linear_combination ex29 + (u10)*h43
      have h45 : x30 = 1 := by linear_combination ex30 + ex25 - h43
      have h46 : x28 = 0 := by linear_combination (ex28b c0) + ex24
      have h47 : x31 = 1 := by linear_combination ex31 + h45 - h46
      have h48 : x32 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex32 + (x31)*h31 + (u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7)*h47
      have h49 : x33 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex33 + h44 + h48
      have h50 : x34 = 0 := by linear_combination ex34 + (u11)*h46
      have h51 : x35 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex35 + h49 + h50
      have h52 : x36 = u0*u12*u4*u6 + u1*u12*u8 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ex36 + (u12)*h51
      have h53 : y12 = 0 := by linear_combination ey12 + h42 - h52
      have h54 : y14 = -u0*u12*u4*u6 - u1*u12*u8 + u10*u12 - u12*u2*u9 - u12*u3*u6 - u12*u5*u8 - u12*u7 := by linear_combination ey14 + ey13 - h52
      have h55 : y15 = 0 := by linear_combination ey15 + (y14)*h53 + (0)*h54
      have h56 : (0:ℝ) ≤ 0 := by norm_num
      have h57 : y15 ≤ y16 := by linear_combination h56 + h55 - ey16
      exact h57

/-- projection residual toward geared lo -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((((u 12) * (((u 2) * (u 9)) + (((((u 7) + ((u 3) * (u 6))) + ((u 5) * (u 8))) + ((u 0) * ((u 4) * (u 6)))) + ((u 1) * (u 8))))) - (n 0)) * (((u 10) * (u 12)) - (n 0))) ≤ (0:ℝ)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 12 13 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 9 10 rfl rfl), ← (Graph.input wf s u 7 8 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 6 7 rfl rfl), ← (Graph.input wf s u 5 6 rfl rfl), ← (Graph.input wf s u 8 9 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 4 5 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 10 11 rfl rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 14 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 1 15 (.bin .add 4 14) rfl rfl) (Graph.row wf s u 2 16 (.bin .add 2 6) rfl rfl) (Graph.row wf s u 3 17 (.bin .mul 7 15) rfl rfl) (Graph.row wf s u 4 18 (.bin .add 8 17) rfl rfl) (Graph.row wf s u 5 19 (.bin .mul 9 16) rfl rfl) (Graph.row wf s u 6 20 (.bin .add 18 19) rfl rfl) (Graph.row wf s u 7 21 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 8 22 (.bin .add 20 21) rfl rfl) (Graph.row wf s u 9 23 (.bin .sub 11 22) rfl rfl) (Graph.row wf s u 10 24 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 11 25 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 12 26 (.ite .gt 23 24 25 24) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 12 26 (.ite .gt 23 24 25 24) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 13 27 (.bin .sub 22 12) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 28 (.ite .gt 27 24 25 24) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 28 (.ite .gt 27 24 25 24) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 29 (.bin .mul 11 26) rfl rfl) (Graph.row wf s u 16 30 (.bin .sub 25 26) rfl rfl) (Graph.row wf s u 17 31 (.bin .sub 30 28) rfl rfl) (Graph.row wf s u 18 32 (.bin .mul 22 31) rfl rfl) (Graph.row wf s u 19 33 (.bin .add 29 32) rfl rfl) (Graph.row wf s u 20 34 (.bin .mul 12 28) rfl rfl) (Graph.row wf s u 21 35 (.bin .add 33 34) rfl rfl) (Graph.row wf s u 22 36 (.bin .mul 13 35) rfl rfl) (h.get 21 ⟨.le, 11, 24⟩ rfl) (h.get 22 ⟨.ge, 12, 24⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core2 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 : ℝ)
    (ex14 : x14 = (u0 * u4))
    (ex15 : x15 = (u3 + x14))
    (ex16 : x16 = (u1 + u5))
    (ex17 : x17 = (u6 * x15))
    (ex18 : x18 = (u7 + x17))
    (ex19 : x19 = (u8 * x16))
    (ex20 : x20 = (x18 + x19))
    (ex21 : x21 = (u2 * u9))
    (ex22 : x22 = (x20 + x21))
    (ex23 : x23 = (u10 - x22))
    (ex24 : x24 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex26a : x24 < x23 → x26 = x25)
    (ex26b : x23 ≤ x24 → x26 = x24)
    (ex27 : x27 = (x22 - u11))
    (ex28a : x24 < x27 → x28 = x25)
    (ex28b : x27 ≤ x24 → x28 = x24)
    (ex29 : x29 = (u10 * x26))
    (ex30 : x30 = (x25 - x26))
    (ex31 : x31 = (x30 - x28))
    (ex32 : x32 = (x22 * x31))
    (ex33 : x33 = (x29 + x32))
    (ex34 : x34 = (u11 * x28))
    (ex35 : x35 = (x33 + x34))
    (ex36 : x36 = (u12 * x35))
    (g21 : u10 ≤ x24 + ((0:ℕ):ℝ)/2^0)
    (g22 : x24 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u2 * u9))
    (ey1 : y1 = (u3 * u6))
    (ey2 : y2 = (u7 + y1))
    (ey3 : y3 = (u5 * u8))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (u4 * u6))
    (ey6 : y6 = (u0 * y5))
    (ey7 : y7 = (y4 + y6))
    (ey8 : y8 = (u1 * u8))
    (ey9 : y9 = (y7 + y8))
    (ey10 : y10 = (y0 + y9))
    (ey11 : y11 = (u12 * y10))
    (ey12 : y12 = (y11 - x36))
    (ey13 : y13 = (u11 * u12))
    (ey14 : y14 = (y13 - x36))
    (ey15 : y15 = (y12 * y14))
    (ey16 : y16 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y15 ≤ y16 := by
  rcases lt_or_ge x24 x27 with c0 | c0
  · rcases lt_or_ge x24 x23 with c1 | c1
    · have h21 : (0:ℝ) ≤ -u10 := by linear_combination g21 + ex24
      have h22 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex24
      have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h32 : x23 = -u0*u4*u6 - u1*u8 + u10 - u2*u9 - u3*u6 - u5*u8 - u7 := by linear_combination ex23 - h31
      have h33 : (0:ℝ) < -u0*u4*u6 - u1*u8 + u10 - u2*u9 - u3*u6 - u5*u8 - u7 := by linear_combination c1 - ex24 + h32
      have h34 : x27 = u0*u4*u6 + u1*u8 - u11 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex27 + h31
      have h35 : (0:ℝ) < u0*u4*u6 + u1*u8 - u11 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination c0 - ex24 + h34
      exact (lt_irrefl (0:ℝ) (by linear_combination 1/2*h21 + 1/2*h22 + 1/2*h33 + 1/2*h35)).elim
    · have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h36 : y2 = u3*u6 + u7 := by linear_combination ey2 + ey1
      have h37 : y4 = u3*u6 + u5*u8 + u7 := by linear_combination ey4 + h36 + ey3
      have h38 : y6 = u0*u4*u6 := by linear_combination ey6 + (u0)*ey5
      have h39 : y7 = u0*u4*u6 + u3*u6 + u5*u8 + u7 := by linear_combination ey7 + h37 + h38
      have h40 : y9 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ey9 + h39 + ey8
      have h41 : y10 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ey10 + ey0 + h40
      have h42 : y11 = u0*u12*u4*u6 + u1*u12*u8 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ey11 + (u12)*h41
      have h43 : x26 = 0 := by linear_combination (ex26b c1) + ex24
      have h44 : x29 = 0 := by linear_combination ex29 + (u10)*h43
      have h45 : x30 = 1 := by linear_combination ex30 + ex25 - h43
      have h46 : x28 = 1 := by linear_combination (ex28a c0) + ex25
      have h47 : x31 = 0 := by linear_combination ex31 + h45 - h46
      have h48 : x32 = 0 := by linear_combination ex32 + (x31)*h31 + (u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7)*h47
      have h49 : x33 = 0 := by linear_combination ex33 + h44 + h48
      have h50 : x34 = u11 := by linear_combination ex34 + (u11)*h46
      have h51 : x35 = u11 := by linear_combination ex35 + h49 + h50
      have h52 : x36 = u11*u12 := by linear_combination ex36 + (u12)*h51
      have h53 : y12 = u0*u12*u4*u6 + u1*u12*u8 - u11*u12 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ey12 + h42 - h52
      have h54 : y14 = 0 := by linear_combination ey14 + ey13 - h52
      have h55 : y15 = 0 := by linear_combination ey15 + (y14)*h53 + (u0*u12*u4*u6 + u1*u12*u8 - u11*u12 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7)*h54
      have h56 : (0:ℝ) ≤ 0 := by norm_num
      have h57 : y15 ≤ y16 := by linear_combination h56 + h55 - ey16
      exact h57
  · rcases lt_or_ge x24 x23 with c1 | c1
    · have h21 : (0:ℝ) ≤ -u10 := by linear_combination g21 + ex24
      have h22 : (0:ℝ) ≤ u11 := by linear_combination g22 - ex24
      have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h32 : x23 = -u0*u4*u6 - u1*u8 + u10 - u2*u9 - u3*u6 - u5*u8 - u7 := by linear_combination ex23 - h31
      have h33 : (0:ℝ) < -u0*u4*u6 - u1*u8 + u10 - u2*u9 - u3*u6 - u5*u8 - u7 := by linear_combination c1 - ex24 + h32
      have h36 : y2 = u3*u6 + u7 := by linear_combination ey2 + ey1
      have h37 : y4 = u3*u6 + u5*u8 + u7 := by linear_combination ey4 + h36 + ey3
      have h38 : y6 = u0*u4*u6 := by linear_combination ey6 + (u0)*ey5
      have h39 : y7 = u0*u4*u6 + u3*u6 + u5*u8 + u7 := by linear_combination ey7 + h37 + h38
      have h40 : y9 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ey9 + h39 + ey8
      have h41 : y10 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ey10 + ey0 + h40
      have h42 : y11 = u0*u12*u4*u6 + u1*u12*u8 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ey11 + (u12)*h41
      have h43 : x26 = 1 := by linear_combination (ex26a c1) + ex25
      have h44 : x29 = u10 := by linear_combination ex29 + (u10)*h43
      have h45 : x30 = 0 := by linear_combination ex30 + ex25 - h43
      have h46 : x28 = 0 := by linear_combination (ex28b c0) + ex24
      have h47 : x31 = 0 := by linear_combination ex31 + h45 - h46
      have h48 : x32 = 0 := by linear_combination ex32 + (x31)*h31 + (u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7)*h47
      have h49 : x33 = u10 := by linear_combination ex33 + h44 + h48
      have h50 : x34 = 0 := by linear_combination ex34 + (u11)*h46
      have h51 : x35 = u10 := by linear_combination ex35 + h49 + h50
      have h52 : x36 = u10*u12 := by linear_combination ex36 + (u12)*h51
      have h53 : y12 = u0*u12*u4*u6 + u1*u12*u8 - u10*u12 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ey12 + h42 - h52
      have h54 : y14 = -u10*u12 + u11*u12 := by linear_combination ey14 + ey13 - h52
      have h55 : y15 = -u0*u10*u12^(2:ℕ)*u4*u6 + u0*u11*u12^(2:ℕ)*u4*u6 - u1*u10*u12^(2:ℕ)*u8 + u1*u11*u12^(2:ℕ)*u8 - u10*u11*u12^(2:ℕ) - u10*u12^(2:ℕ)*u2*u9 - u10*u12^(2:ℕ)*u3*u6 - u10*u12^(2:ℕ)*u5*u8 - u10*u12^(2:ℕ)*u7 + u10^(2:ℕ)*u12^(2:ℕ) + u11*u12^(2:ℕ)*u2*u9 + u11*u12^(2:ℕ)*u3*u6 + u11*u12^(2:ℕ)*u5*u8 + u11*u12^(2:ℕ)*u7 := by linear_combination ey15 + (y14)*h53 + (u0*u12*u4*u6 + u1*u12*u8 - u10*u12 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7)*h54
      have h56 : (0:ℝ) ≤ -u10 + u11 := by linear_combination h21 + h22
      have h57 : (0:ℝ) ≤ u0*u10*u4*u6 - u0*u11*u4*u6 + u1*u10*u8 - u1*u11*u8 + u10*u11 + u10*u2*u9 + u10*u3*u6 + u10*u5*u8 + u10*u7 - u10^(2:ℕ) - u11*u2*u9 - u11*u3*u6 - u11*u5*u8 - u11*u7 := by linear_combination (mul_nonneg h33.le h56)
      have h58 : (0:ℝ) ≤ u0*u10*u12^(2:ℕ)*u4*u6 - u0*u11*u12^(2:ℕ)*u4*u6 + u1*u10*u12^(2:ℕ)*u8 - u1*u11*u12^(2:ℕ)*u8 + u10*u11*u12^(2:ℕ) + u10*u12^(2:ℕ)*u2*u9 + u10*u12^(2:ℕ)*u3*u6 + u10*u12^(2:ℕ)*u5*u8 + u10*u12^(2:ℕ)*u7 - u10^(2:ℕ)*u12^(2:ℕ) - u11*u12^(2:ℕ)*u2*u9 - u11*u12^(2:ℕ)*u3*u6 - u11*u12^(2:ℕ)*u5*u8 - u11*u12^(2:ℕ)*u7 := by linear_combination (mul_nonneg (sq_nonneg (u12^(1:ℕ))) h57)
      have h59 : y15 ≤ y16 := by linear_combination h58 + h55 - ey16
      exact h59
    · have h26 : x15 = u0*u4 + u3 := by linear_combination ex15 + ex14
      have h27 : x17 = u0*u4*u6 + u3*u6 := by linear_combination ex17 + (u6)*h26
      have h28 : x18 = u0*u4*u6 + u3*u6 + u7 := by linear_combination ex18 + h27
      have h29 : x19 = u1*u8 + u5*u8 := by linear_combination ex19 + (u8)*ex16
      have h30 : x20 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ex20 + h28 + h29
      have h31 : x22 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex22 + h30 + ex21
      have h36 : y2 = u3*u6 + u7 := by linear_combination ey2 + ey1
      have h37 : y4 = u3*u6 + u5*u8 + u7 := by linear_combination ey4 + h36 + ey3
      have h38 : y6 = u0*u4*u6 := by linear_combination ey6 + (u0)*ey5
      have h39 : y7 = u0*u4*u6 + u3*u6 + u5*u8 + u7 := by linear_combination ey7 + h37 + h38
      have h40 : y9 = u0*u4*u6 + u1*u8 + u3*u6 + u5*u8 + u7 := by linear_combination ey9 + h39 + ey8
      have h41 : y10 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ey10 + ey0 + h40
      have h42 : y11 = u0*u12*u4*u6 + u1*u12*u8 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ey11 + (u12)*h41
      have h43 : x26 = 0 := by linear_combination (ex26b c1) + ex24
      have h44 : x29 = 0 := by linear_combination ex29 + (u10)*h43
      have h45 : x30 = 1 := by linear_combination ex30 + ex25 - h43
      have h46 : x28 = 0 := by linear_combination (ex28b c0) + ex24
      have h47 : x31 = 1 := by linear_combination ex31 + h45 - h46
      have h48 : x32 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex32 + (x31)*h31 + (u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7)*h47
      have h49 : x33 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex33 + h44 + h48
      have h50 : x34 = 0 := by linear_combination ex34 + (u11)*h46
      have h51 : x35 = u0*u4*u6 + u1*u8 + u2*u9 + u3*u6 + u5*u8 + u7 := by linear_combination ex35 + h49 + h50
      have h52 : x36 = u0*u12*u4*u6 + u1*u12*u8 + u12*u2*u9 + u12*u3*u6 + u12*u5*u8 + u12*u7 := by linear_combination ex36 + (u12)*h51
      have h53 : y12 = 0 := by linear_combination ey12 + h42 - h52
      have h54 : y14 = -u0*u12*u4*u6 - u1*u12*u8 + u11*u12 - u12*u2*u9 - u12*u3*u6 - u12*u5*u8 - u12*u7 := by linear_combination ey14 + ey13 - h52
      have h55 : y15 = 0 := by linear_combination ey15 + (y14)*h53 + (0)*h54
      have h56 : (0:ℝ) ≤ 0 := by norm_num
      have h57 : y15 ≤ y16 := by linear_combination h56 + h55 - ey16
      exact h57

/-- projection residual toward geared hi -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((((u 12) * (((u 2) * (u 9)) + (((((u 7) + ((u 3) * (u 6))) + ((u 5) * (u 8))) + ((u 0) * ((u 4) * (u 6)))) + ((u 1) * (u 8))))) - (n 0)) * (((u 11) * (u 12)) - (n 0))) ≤ (0:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 12 13 rfl rfl), ← (Graph.input wf s u 2 3 rfl rfl), ← (Graph.input wf s u 9 10 rfl rfl), ← (Graph.input wf s u 7 8 rfl rfl), ← (Graph.input wf s u 3 4 rfl rfl), ← (Graph.input wf s u 6 7 rfl rfl), ← (Graph.input wf s u 5 6 rfl rfl), ← (Graph.input wf s u 8 9 rfl rfl), ← (Graph.input wf s u 0 1 rfl rfl), ← (Graph.input wf s u 4 5 rfl rfl), ← (Graph.input wf s u 1 2 rfl rfl), ← (Graph.input wf s u 11 12 rfl rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 14 (.bin .mul 1 5) rfl rfl) (Graph.row wf s u 1 15 (.bin .add 4 14) rfl rfl) (Graph.row wf s u 2 16 (.bin .add 2 6) rfl rfl) (Graph.row wf s u 3 17 (.bin .mul 7 15) rfl rfl) (Graph.row wf s u 4 18 (.bin .add 8 17) rfl rfl) (Graph.row wf s u 5 19 (.bin .mul 9 16) rfl rfl) (Graph.row wf s u 6 20 (.bin .add 18 19) rfl rfl) (Graph.row wf s u 7 21 (.bin .mul 3 10) rfl rfl) (Graph.row wf s u 8 22 (.bin .add 20 21) rfl rfl) (Graph.row wf s u 9 23 (.bin .sub 11 22) rfl rfl) (Graph.row wf s u 10 24 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 11 25 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 12 26 (.ite .gt 23 24 25 24) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 12 26 (.ite .gt 23 24 25 24) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 13 27 (.bin .sub 22 12) rfl rfl) (fun h => ite_yes (Graph.row wf s u 14 28 (.ite .gt 27 24 25 24) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 14 28 (.ite .gt 27 24 25 24) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 15 29 (.bin .mul 11 26) rfl rfl) (Graph.row wf s u 16 30 (.bin .sub 25 26) rfl rfl) (Graph.row wf s u 17 31 (.bin .sub 30 28) rfl rfl) (Graph.row wf s u 18 32 (.bin .mul 22 31) rfl rfl) (Graph.row wf s u 19 33 (.bin .add 29 32) rfl rfl) (Graph.row wf s u 20 34 (.bin .mul 12 28) rfl rfl) (Graph.row wf s u 21 35 (.bin .add 33 34) rfl rfl) (Graph.row wf s u 22 36 (.bin .mul 13 35) rfl rfl) (h.get 21 ⟨.le, 11, 24⟩ rfl) (h.get 22 ⟨.ge, 12, 24⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 14 26])
def gStep : StepCert := ⟨100, gPlan, [(0, 892929, 61)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0)], [(12, 892929, 64), (14, 892929, 64)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(892929, 61)], [(12, 892929, 64), (14, 892929, 64)], 1, [(892929, 61)], [(12, 892929, 64), (14, 892929, 64)]⟩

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
def stepSource : Source := ⟨1, 13, 0, [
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
    .bin .mul 0 4,
    .bin .add 3 13,
    .bin .add 1 5,
    .bin .mul 6 14,
    .bin .add 7 16,
    .bin .mul 8 15,
    .bin .add 17 18,
    .bin .mul 2 9,
    .bin .add 19 20,
    .bin .sub 10 21,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 22 23 24 23,
    .bin .sub 21 11,
    .ite .gt 26 23 24 23,
    .bin .mul 10 25,
    .bin .sub 24 25,
    .bin .sub 29 27,
    .bin .mul 21 30,
    .bin .add 28 31,
    .bin .mul 11 27,
    .bin .add 32 33,
    .bin .mul 12 34,
    .lit 0xbff0000000000000 (-1) 1,
    .lit 0xc010000000000000 (-4) 1,
    .lit 0x4010000000000000 (4) 1],
  [35], [⟨.ge, 0, 36⟩, ⟨.le, 0, 24⟩, ⟨.ge, 1, 37⟩, ⟨.le, 1, 38⟩, ⟨.ge, 2, 37⟩, ⟨.le, 2, 38⟩, ⟨.ge, 3, 37⟩, ⟨.le, 3, 38⟩, ⟨.ge, 4, 37⟩, ⟨.le, 4, 38⟩, ⟨.ge, 5, 37⟩, ⟨.le, 5, 38⟩, ⟨.ge, 6, 37⟩, ⟨.le, 6, 38⟩, ⟨.ge, 7, 37⟩, ⟨.le, 7, 38⟩, ⟨.ge, 8, 37⟩, ⟨.le, 8, 38⟩, ⟨.ge, 9, 37⟩, ⟨.le, 9, 38⟩, ⟨.ge, 10, 37⟩, ⟨.le, 10, 23⟩, ⟨.ge, 11, 23⟩, ⟨.le, 11, 38⟩, ⟨.ge, 12, 37⟩, ⟨.le, 12, 38⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
