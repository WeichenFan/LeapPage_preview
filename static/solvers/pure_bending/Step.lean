import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 6, [
    .lit 0x4018000000000000 (6) 1,
    .bin .mul 9 10,
    .bin .mul 7 8,
    .bin .mul 8 12,
    .una .rcp 13,
    .bin .mul 11 14,
    .bin .sub 15 5,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 15 17,
    .una .rcp 5,
    .bin .mul 18 19,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 21 20,
    .una .sqrt 22,
    .una .rcp 23,
    .bin .mul 5 24,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 16 26 25 15,
    .una .rcp 4,
    .bin .mul 27 28,
    .bin .mul 17 29,
    .una .rcp 8,
    .bin .mul 30 31,
    .bin .mul 6 32,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 33 34,
    .bin .mul 6 35,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 16 26 37 26,
    .lit 0x41cdcd6500000000 (1000000000) 1,
    .lit 0x426d1a94a2000000 (1000000000000) 1,
    .lit 0x412e848000000000 (1000000) 1,
    .lit 0x4202a05f20000000 (10000000000) 1,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x4024000000000000 (10) 1,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x416312d000000000 (10000000) 1,
    .lit 0x3f589374bc6a7efa (3458764513820541) 2305843009213693952],
  [32, 33, 36, 38], [⟨.ge, 4, 39⟩, ⟨.le, 4, 40⟩, ⟨.ge, 5, 41⟩, ⟨.le, 5, 42⟩, ⟨.ge, 6, 43⟩, ⟨.le, 6, 44⟩, ⟨.ge, 7, 45⟩, ⟨.le, 7, 37⟩, ⟨.ge, 8, 45⟩, ⟨.le, 8, 37⟩, ⟨.ge, 9, 26⟩, ⟨.le, 9, 46⟩, ⟨.ge, 22, 47⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 82, 124, 36, [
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
    .ldF 120 7 0,
    .ldF 121 7 8,
    .ldF 122 7 16,
    .ldF 123 7 24,
    .cvta 13 2,
    .madw 15 1 48 13,
    .ldF 17 15 0,
    .ldF 18 15 8,
    .ldF 19 15 16,
    .ldF 20 15 24,
    .ldF 21 15 32,
    .ldF 22 15 40,
    .immF 25 4618441417868443648,
    .bin .mul 23 22 25,
    .bin .mul 26 20 21,
    .bin .mul 29 21 26,
    .una .rcp 32 29,
    .bin .mul 34 23 32,
    .bin .sub 37 34 18,
    .immF 69 4611686018427387904,
    .bin .mul 40 34 69,
    .una .rcp 43 18,
    .bin .mul 45 40 43,
    .immF 49 4613937818241073152,
    .bin .sub 48 49 45,
    .una .sqrt 51 48,
    .una .rcp 53 51,
    .bin .mul 55 18 53,
    .immF 111 0,
    .sel .gt 58 37 111 55 34,
    .una .rcp 63 17,
    .bin .mul 65 58 63,
    .bin .mul 68 69 65,
    .una .rcp 71 21,
    .bin .mul 73 68 71,
    .bin .mul 76 19 73,
    .immF 81 4602678819172646912,
    .bin .mul 79 76 81,
    .bin .mul 82 19 79,
    .immF 109 4607182418800017408,
    .sel .gt 85 37 111 109 111,
    .immF 91 4741671816366391296,
    .bit .ge 15 17 91,
    .imm32 81 1,
    .and32 16 81 15,
    .immF 93 4786511204640096256,
    .bit .le 19 17 93,
    .and32 20 16 19,
    .immF 95 4696837146684686336,
    .bit .ge 23 18 95,
    .and32 24 20 23,
    .immF 97 4756540486875873280,
    .bit .le 27 18 97,
    .and32 28 24 27,
    .immF 99 4576918229304087675,
    .bit .ge 31 19 99,
    .and32 32 28 31,
    .immF 101 4621819117588971520,
    .bit .le 35 19 101,
    .and32 36 32 35,
    .immF 107 4562254508917369340,
    .bit .ge 39 20 107,
    .and32 40 36 39,
    .bit .le 43 20 109,
    .and32 44 40 43,
    .bit .ge 47 21 107,
    .and32 48 44 47,
    .bit .le 51 21 109,
    .and32 52 48 51,
    .bit .ge 55 22 111,
    .and32 56 52 55,
    .immF 113 4711630319722168320,
    .bit .le 59 22 113,
    .and32 60 56 59,
    .immF 115 4564560351926583034,
    .bit .ge 63 48 115,
    .and32 64 60 63,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 81 1,
    .imm32 79 0], .next⟩,
  ⟨some 3, true, [
    .and32 81 81 64,
    .add32 79 79 1,
    .setpR .lt 3 79 8,
    .movF 120 73,
    .movF 121 76,
    .movF 122 82,
    .movF 123 85], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 23 3,
    .madw 25 1 32 23,
    .cvta 27 4,
    .madw 29 1 4 27,
    .stF 25 0 120,
    .stF 25 8 121,
    .stF 25 16 122,
    .stF 25 24 123,
    .st32 29 0 81], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 14, 15, 16, 0, 18, 19, 20, 0, 22, 23, 24, 25, 0, 27, 28, 29, 30, 31, 32, 33, 0, 35, 36, 0, 38, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 0, 11, 0, 0, 12, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(73, (.val 32)), (76, (.val 33)), (82, (.val 36)), (85, (.val 38))], [(81, (.flg true 0)), (64, (.flg false 8191)), (79, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(120, (.val 0)), (121, (.val 1)), (122, (.val 2)), (123, (.val 3))], [(1, .env), (81, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (884361, 68)]

theorem core0 (u0 u1 u2 u3 u4 u5 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x39 x41 x43 x45 x47 y0 : ℝ)
    (ex10 : x10 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u5 * x10))
    (ex12 : x12 = (u3 * u4))
    (ex13 : x13 = (u4 * x12))
    (ex14 : x14 = x13⁻¹)
    (ex15 : x15 = (x11 * x14))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x15 * x17))
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = √x22)
    (ex24 : x24 = x23⁻¹)
    (ex25 : x25 = (u1 * x24))
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27a : x26 < x16 → x27 = x25)
    (ex27b : x16 ≤ x26 → x27 = x15)
    (ex28 : x28 = u0⁻¹)
    (ex29 : x29 = (x27 * x28))
    (ex30 : x30 = (x17 * x29))
    (ex31 : x31 = u4⁻¹)
    (ex32 : x32 = (x30 * x31))
    (ex33 : x33 = (u2 * x32))
    (ex39 : x39 = ((1000000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex41 : x41 = ((1000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex43 : x43 = ((5764607523034235:ℤ):ℝ)/((576460752303423488:ℕ):ℝ))
    (ex45 : x45 = ((1152921504606847:ℤ):ℝ)/((1152921504606846976:ℕ):ℝ))
    (ex47 : x47 = ((3458764513820541:ℤ):ℝ)/((2305843009213693952:ℕ):ℝ))
    (g0 : x39 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x41 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x43 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x45 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x45 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x26 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g12 : x47 ≤ x22 + ((884361:ℕ):ℝ)/2^68)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x33 := by
  rcases lt_or_ge x26 x16 with c0 | c0
  · have h0 : (0:ℝ) ≤ -1000000000 + u0 := by linear_combination g0 - ex39
    have h2 : (0:ℝ) ≤ -1000000 + u1 := by linear_combination g2 - ex41
    have h4 : (0:ℝ) ≤ -5764607523034235/576460752303423488 + u2 := by linear_combination g4 - ex43
    have h8 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
    have h12 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
    have h14 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h12
    have h17 : x18 = 12*u5*x14 := by linear_combination ex18 + (x17)*h14 + (6*u5*x14)*ex17
    have h18 : x20 = 12*u5*x14*x19 := by linear_combination ex20 + (x19)*h17
    have h19 : x22 = 3 - 12*u5*x14*x19 := by linear_combination ex22 + ex21 - h18
    have h20 : (0:ℝ) ≤ 885000993680290332681/295147905179352825856 - 12*u5*x14*x19 := by linear_combination g12 - ex47 + h19
    have h21 : x27 = u1*x24 := by linear_combination (ex27a c0) + ex25
    have h22 : x29 = u1*x24*x28 := by linear_combination ex29 + (x28)*h21
    have h23 : x30 = 2*u1*x24*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h22
    have h24 : x32 = 2*u1*x24*x28*x31 := by linear_combination ex32 + (x31)*h23
    have h25 : x33 = 2*u1*u2*x24*x28*x31 := by linear_combination ex33 + (u2)*h24
    have h26 : (0:ℝ) < u1 := by linear_combination h2
    have h27 : (0:ℝ) < u2 := by linear_combination h4
    have h29 : (0:ℝ) < 3 - 12*u5*x14*x19 := by linear_combination h20
    have h30 : (0:ℝ) < x22 := by linear_combination h29 - h19
    have h31 : (0:ℝ) < x23 := sqrt_pos' ex23 h30
    have h32 : (0:ℝ) < x24 := rcp_pos ex24 h31
    have h33 : (0:ℝ) < u0 := by linear_combination h0
    have h34 : (0:ℝ) < x28 := rcp_pos ex28 h33
    have h35 : (0:ℝ) < u4 := by linear_combination h8
    have h36 : (0:ℝ) < x31 := rcp_pos ex31 h35
    have h37 : (0:ℝ) ≤ 2*u1*u2*x24*x28*x31 := by linear_combination 2*(mul_pos (mul_pos (mul_pos (mul_pos h26 h27) h32) h34) h36)
    have h38 : y0 ≤ x33 := by linear_combination h37 + ey0 - h25
    exact h38
  · have h0 : (0:ℝ) ≤ -1000000000 + u0 := by linear_combination g0 - ex39
    have h4 : (0:ℝ) ≤ -5764607523034235/576460752303423488 + u2 := by linear_combination g4 - ex43
    have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
    have h8 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
    have h10 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex26
    have h12 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
    have h14 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h12
    have h21 : x27 = 6*u5*x14 := by linear_combination (ex27b c0) + h14
    have h22 : x29 = 6*u5*x14*x28 := by linear_combination ex29 + (x28)*h21
    have h23 : x30 = 12*u5*x14*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h22
    have h24 : x32 = 12*u5*x14*x28*x31 := by linear_combination ex32 + (x31)*h23
    have h25 : x33 = 12*u2*u5*x14*x28*x31 := by linear_combination ex33 + (u2)*h24
    have h26 : (0:ℝ) < u2 := by linear_combination h4
    have h27 : (0:ℝ) < u4 := by linear_combination h8
    have h28 : (0:ℝ) < u3 := by linear_combination h6
    have h29 : (0:ℝ) < x12 := by linear_combination (mul_pos h28 h27) - ex12
    have h30 : (0:ℝ) < x13 := by linear_combination (mul_pos h27 h29) - ex13
    have h31 : (0:ℝ) < x14 := rcp_pos ex14 h30
    have h32 : (0:ℝ) < u0 := by linear_combination h0
    have h33 : (0:ℝ) < x28 := rcp_pos ex28 h32
    have h34 : (0:ℝ) < x31 := rcp_pos ex31 h27
    have h35 : (0:ℝ) ≤ 12*u2*u5*x14*x28*x31 := by linear_combination 12*(mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h26.le h10) h31.le) h33.le) h34.le)
    have h36 : y0 ≤ x33 := by linear_combination h35 + ey0 - h25
    exact h36

/-- turns with the couple -/
def Fact0 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 1)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 39) (g.valR s u 41) (g.valR s u 43) (g.valR s u 45) (g.valR s u 47) (0:ℝ) (Graph.row wf s u 0 10 (.lit 0x4018000000000000 (6) 1) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 2 12 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 3 13 (.bin .mul 8 12) rfl rfl) (Graph.row wf s u 4 14 (.una .rcp 13) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 11 14) rfl rfl) (Graph.row wf s u 7 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 15 17) rfl rfl) (Graph.row wf s u 10 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 11 21 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 12 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 13 23 (.una .sqrt 22) rfl rfl) (Graph.row wf s u 14 24 (.una .rcp 23) rfl rfl) (Graph.row wf s u 15 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s u 16 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 18 28 (.una .rcp 4) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 20 30 (.bin .mul 17 29) rfl rfl) (Graph.row wf s u 21 31 (.una .rcp 8) rfl rfl) (Graph.row wf s u 22 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 23 33 (.bin .mul 6 32) rfl rfl) (Graph.row wf s u 29 39 (.lit 0x41cdcd6500000000 (1000000000) 1) rfl rfl) (Graph.row wf s u 31 41 (.lit 0x412e848000000000 (1000000) 1) rfl rfl) (Graph.row wf s u 33 43 (.lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488) rfl rfl) (Graph.row wf s u 35 45 (.lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976) rfl rfl) (Graph.row wf s u 37 47 (.lit 0x3f589374bc6a7efa (3458764513820541) 2305843009213693952) rfl rfl) (h.get 0 ⟨.ge, 4, 39⟩ rfl) (h.get 2 ⟨.ge, 5, 41⟩ rfl) (h.get 4 ⟨.ge, 6, 43⟩ rfl) (h.get 6 ⟨.ge, 7, 45⟩ rfl) (h.get 8 ⟨.ge, 8, 45⟩ rfl) (h.get 10 ⟨.ge, 9, 26⟩ rfl) (h.get 12 ⟨.ge, 22, 47⟩ rfl) (by norm_num)

theorem core1 (u2 x17 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 y0 y1 y2 : ℝ)
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = (x27 * x28))
    (ex30 : x30 = (x17 * x29))
    (ex32 : x32 = (x30 * x31))
    (ex33 : x33 = (u2 * x32))
    (ex34 : x34 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex35 : x35 = (x33 * x34))
    (ex36 : x36 = (u2 * x35))
    (ey0 : y0 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey1 : y1 = (x33 * u2))
    (ey2 : y2 = (y0 * y1))
    : x36 = y2 := by
  have h19 : x30 = 2*x27*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*ex29
  have h20 : x32 = 2*x27*x28*x31 := by linear_combination ex32 + (x31)*h19
  have h21 : x33 = 2*u2*x27*x28*x31 := by linear_combination ex33 + (u2)*h20
  have h22 : x35 = u2*x27*x28*x31 := by linear_combination ex35 + (x34)*h21 + (2*u2*x27*x28*x31)*ex34
  have h23 : y1 = 2*u2^(2:ℕ)*x27*x28*x31 := by linear_combination ey1 + (u2)*h21
  have h25 : x36 = u2^(2:ℕ)*x27*x28*x31 := by linear_combination ex36 + (u2)*h22
  have h26 : y2 = u2^(2:ℕ)*x27*x28*x31 := by linear_combination ey2 + (y1)*ey0 + (1/2)*h23
  have h27 : x36 = y2 := by linear_combination h25 - h26
  exact h27

/-- tip of a circular arc -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 2) = ((1/2:ℝ) * ((n 1) * (u 2)))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 2 6 rfl rfl)]
  exact core1 (g.valR s u 6) (g.valR s u 17) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (1/2:ℝ) _ _ (Graph.row wf s u 7 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 20 30 (.bin .mul 17 29) rfl rfl) (Graph.row wf s u 22 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 23 33 (.bin .mul 6 32) rfl rfl) (Graph.row wf s u 24 34 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 25 35 (.bin .mul 33 34) rfl rfl) (Graph.row wf s u 26 36 (.bin .mul 6 35) rfl rfl) (by norm_num) rfl rfl

theorem core2 (u0 u1 u3 u4 u5 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x39 x41 x45 x47 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex10 : x10 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u5 * x10))
    (ex12 : x12 = (u3 * u4))
    (ex13 : x13 = (u4 * x12))
    (ex14 : x14 = x13⁻¹)
    (ex15 : x15 = (x11 * x14))
    (ex16 : x16 = (x15 - u1))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x15 * x17))
    (ex19 : x19 = u1⁻¹)
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = √x22)
    (ex24 : x24 = x23⁻¹)
    (ex25 : x25 = (u1 * x24))
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27a : x26 < x16 → x27 = x25)
    (ex27b : x16 ≤ x26 → x27 = x15)
    (ex28 : x28 = u0⁻¹)
    (ex29 : x29 = (x27 * x28))
    (ex30 : x30 = (x17 * x29))
    (ex31 : x31 = u4⁻¹)
    (ex32 : x32 = (x30 * x31))
    (ex39 : x39 = ((1000000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex41 : x41 = ((1000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = ((1152921504606847:ℤ):ℝ)/((1152921504606846976:ℕ):ℝ))
    (ex47 : x47 = ((3458764513820541:ℤ):ℝ)/((2305843009213693952:ℕ):ℝ))
    (g0 : x39 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x41 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x45 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x45 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x26 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g12 : x47 ≤ x22 + ((884361:ℕ):ℝ)/2^68)
    (ey0 : y0 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u5 * y0))
    (ey2 : y2 = (x32 * u0))
    (ey3 : y3 = (u3 * y2))
    (ey4 : y4 = (u4 * y3))
    (ey5 : y5 = (u4 * y4))
    (ey6 : y6 = (u4 * y5))
    : y1 ≤ y6 := by
  rcases lt_or_ge x26 x16 with c0 | c0
  · have h0 : (0:ℝ) ≤ -1000000000 + u0 := by linear_combination g0 - ex39
    have h2 : (0:ℝ) ≤ -1000000 + u1 := by linear_combination g2 - ex41
    have h4 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
    have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
    have h8 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex26
    have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
    have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
    have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
    have h13 : x16 = -u1 + 6*u5*x14 := by linear_combination ex16 + h12
    have h14 : (0:ℝ) < -u1 + 6*u5*x14 := by linear_combination c0 - ex26 + h13
    have h15 : x18 = 12*u5*x14 := by linear_combination ex18 + (x17)*h12 + (6*u5*x14)*ex17
    have h16 : x20 = 12*u5*x14*x19 := by linear_combination ex20 + (x19)*h15
    have h17 : x22 = 3 - 12*u5*x14*x19 := by linear_combination ex22 + ex21 - h16
    have h18 : (0:ℝ) ≤ 885000993680290332681/295147905179352825856 - 12*u5*x14*x19 := by linear_combination g12 - ex47 + h17
    have h19 : y1 = 12*u5 := by linear_combination ey1 + (u5)*ey0
    have h20 : x27 = u1*x24 := by linear_combination (ex27a c0) + ex25
    have h21 : x29 = u1*x24*x28 := by linear_combination ex29 + (x28)*h20
    have h22 : x30 = 2*u1*x24*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h21
    have h23 : x32 = 2*u1*x24*x28*x31 := by linear_combination ex32 + (x31)*h22
    have h24 : y2 = 2*u0*u1*x24*x28*x31 := by linear_combination ey2 + (u0)*h23
    have h25 : y3 = 2*u0*u1*u3*x24*x28*x31 := by linear_combination ey3 + (u3)*h24
    have h26 : y4 = 2*u0*u1*u3*u4*x24*x28*x31 := by linear_combination ey4 + (u4)*h25
    have h27 : y5 = 2*u0*u1*u3*u4^(2:ℕ)*x24*x28*x31 := by linear_combination ey5 + (u4)*h26
    have h28 : y6 = 2*u0*u1*u3*u4^(3:ℕ)*x24*x28*x31 := by linear_combination ey6 + (u4)*h27
    have h29 : (0:ℝ) < u0 := by linear_combination h0
    have h30 : (0:ℝ) < u1 := by linear_combination h2
    have h31 : (0:ℝ) < u3 := by linear_combination h4
    have h32 : (0:ℝ) < u4 := by linear_combination h6
    have h34 : (0:ℝ) < 3 - 12*u5*x14*x19 := by linear_combination h18
    have h35 : (0:ℝ) < x22 := by linear_combination h34 - h17
    have h36 : (0:ℝ) < x23 := sqrt_pos' ex23 h35
    have h40 : (u4)*x31 = 1 := by linear_combination (rcp_rel ex31 h32.ne')
    have h41 : (u0)*x28 = 1 := by linear_combination (rcp_rel ex28 h29.ne')
    have h42 : (x23)*x24 = 1 := by linear_combination (rcp_rel ex24 h36.ne')
    have h43 : (0:ℝ) < x12 := by linear_combination (mul_pos h31 h32) - ex12
    have h44 : (0:ℝ) < x13 := by linear_combination (mul_pos h32 h43) - ex13
    have h45 : (0:ℝ) < u3*u4^(2:ℕ) := by linear_combination h44 + h11
    have h46 : (u3*u4^(2:ℕ))*x14 = 1 := by linear_combination (rcp_rel ex14 h44.ne') + (-x14)*h11
    have h47 : (0:ℝ) < -u1*u3*u4^(2:ℕ) + 6*u5 := by linear_combination (mul_pos (pow_pos h45 1) h14) + ((6*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ)))*h46
    have h48 : (u1)*x19 = 1 := by linear_combination (rcp_rel ex19 h30.ne')
    have h51 : x23^(2:ℕ) = 3 - 12*u5*x14*x19 := by linear_combination (sqrt_rel ex23 h35.le) + h17
    have h54 : (0:ℝ) ≤ 2*u1*u3*u4^(2:ℕ) := by linear_combination 2*(mul_pos (mul_pos h30 h31) (pow_pos h32 2))
    have h55 : (0:ℝ) ≤ 4*u1*u3*u4^(2:ℕ) + 48*u5 := by linear_combination 4*(mul_pos (mul_pos h30 h31) (pow_pos h32 2)) + 48*h8
    have h56 : (0:ℝ) ≤ -24*u1*u3*u4^(2:ℕ)*u5 - 4*u1^(2:ℕ)*u3^(2:ℕ)*u4^(4:ℕ) + 288*u5^(2:ℕ) := by linear_combination (mul_nonneg h47.le h55)
    have h57 : (0:ℝ) ≤ -432*u1*u3*u4^(2:ℕ)*u5^(2:ℕ) + 4*u1^(3:ℕ)*u3^(3:ℕ)*u4^(6:ℕ) + 1728*u5^(3:ℕ) := by linear_combination (mul_nonneg h47.le h56)
    have h58 : (0:ℝ) ≤ -432*u1*u5^(2:ℕ) + 4*u1^(3:ℕ)*u3^(2:ℕ)*u4^(4:ℕ) + 1728*u5^(3:ℕ)*x14 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h57 + (-((1728*u5^(3:ℕ))*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ))))*h46)
    have h59 : (0:ℝ) ≤ 4*u1^(2:ℕ)*u3^(2:ℕ)*u4^(4:ℕ) - 432*u5^(2:ℕ) + 1728*u5^(3:ℕ)*x14*x19 := nonneg_of_mul (pow_pos h30 1) (by linear_combination h58 + (-((1728*u5^(3:ℕ)*x14)*(u1)^(0:ℕ)*(((u1)*x19)^(0:ℕ))))*h48)
    have h60 : (0:ℝ) ≤ 2*u1*u3*u4^(2:ℕ) - 12*u5*x23 := by have := add_root (A := 2*u1*u3*u4^(2:ℕ)) (B := -12*u5) (R := 3 - 12*u5*x14*x19) h51 h54 (by linear_combination h59); linear_combination this
    have h61 : (0:ℝ) ≤ 2*u0*u1*u3*u4^(3:ℕ) - 12*u0*u4*u5*x23 := by linear_combination (mul_nonneg (mul_pos h29 h32).le h60)
    have h62 : (0:ℝ) ≤ 2*u0*u1*u3*u4^(3:ℕ)*x24 - 12*u0*u4*u5 := nonneg_of_mul (pow_pos h36 1) (by linear_combination h61 + (-((2*u0*u1*u3*u4^(3:ℕ))*(x23)^(0:ℕ)*(((x23)*x24)^(0:ℕ))))*h42)
    have h63 : (0:ℝ) ≤ 2*u0*u1*u3*u4^(3:ℕ)*x24*x28 - 12*u4*u5 := nonneg_of_mul (pow_pos h29 1) (by linear_combination h62 + (-((2*u0*u1*u3*u4^(3:ℕ)*x24)*(u0)^(0:ℕ)*(((u0)*x28)^(0:ℕ))))*h41)
    have h64 : (0:ℝ) ≤ 2*u0*u1*u3*u4^(3:ℕ)*x24*x28*x31 - 12*u5 := nonneg_of_mul (pow_pos h32 1) (by linear_combination h63 + (-((2*u0*u1*u3*u4^(3:ℕ)*x24*x28)*(u4)^(0:ℕ)*(((u4)*x31)^(0:ℕ))))*h40)
    have h65 : y1 ≤ y6 := by linear_combination h64 + h19 - h28
    exact h65
  · have h0 : (0:ℝ) ≤ -1000000000 + u0 := by linear_combination g0 - ex39
    have h4 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
    have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
    have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
    have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
    have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
    have h19 : y1 = 12*u5 := by linear_combination ey1 + (u5)*ey0
    have h20 : x27 = 6*u5*x14 := by linear_combination (ex27b c0) + h12
    have h21 : x29 = 6*u5*x14*x28 := by linear_combination ex29 + (x28)*h20
    have h22 : x30 = 12*u5*x14*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h21
    have h23 : x32 = 12*u5*x14*x28*x31 := by linear_combination ex32 + (x31)*h22
    have h24 : y2 = 12*u0*u5*x14*x28*x31 := by linear_combination ey2 + (u0)*h23
    have h25 : y3 = 12*u0*u3*u5*x14*x28*x31 := by linear_combination ey3 + (u3)*h24
    have h26 : y4 = 12*u0*u3*u4*u5*x14*x28*x31 := by linear_combination ey4 + (u4)*h25
    have h27 : y5 = 12*u0*u3*u4^(2:ℕ)*u5*x14*x28*x31 := by linear_combination ey5 + (u4)*h26
    have h28 : y6 = 12*u0*u3*u4^(3:ℕ)*u5*x14*x28*x31 := by linear_combination ey6 + (u4)*h27
    have h29 : (0:ℝ) < u0 := by linear_combination h0
    have h30 : (0:ℝ) < u3 := by linear_combination h4
    have h31 : (0:ℝ) < u4 := by linear_combination h6
    have h32 : (0:ℝ) < x12 := by linear_combination (mul_pos h30 h31) - ex12
    have h33 : (0:ℝ) < x13 := by linear_combination (mul_pos h31 h32) - ex13
    have h37 : (u4)*x31 = 1 := by linear_combination (rcp_rel ex31 h31.ne')
    have h38 : (u0)*x28 = 1 := by linear_combination (rcp_rel ex28 h29.ne')
    have h39 : (0:ℝ) < u3*u4^(2:ℕ) := by linear_combination h33 + h11
    have h40 : (u3*u4^(2:ℕ))*x14 = 1 := by linear_combination (rcp_rel ex14 h33.ne') + (-x14)*h11
    have h41 : (0:ℝ) ≤ 0 := by norm_num
    have h42 : (0:ℝ) ≤ 12*u0*u3*u4^(3:ℕ)*u5*x14 - 12*u0*u4*u5 := nonneg_of_mul (pow_pos h39 1) (by linear_combination h41 + (-((12*u0*u3*u4^(3:ℕ)*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ))))*h40)
    have h43 : (0:ℝ) ≤ 12*u0*u3*u4^(3:ℕ)*u5*x14*x28 - 12*u4*u5 := nonneg_of_mul (pow_pos h29 1) (by linear_combination h42 + (-((12*u0*u3*u4^(3:ℕ)*u5*x14)*(u0)^(0:ℕ)*(((u0)*x28)^(0:ℕ))))*h38)
    have h44 : (0:ℝ) ≤ 12*u0*u3*u4^(3:ℕ)*u5*x14*x28*x31 - 12*u5 := nonneg_of_mul (pow_pos h31 1) (by linear_combination h43 + (-((12*u0*u3*u4^(3:ℕ)*u5*x14*x28)*(u4)^(0:ℕ)*(((u4)*x31)^(0:ℕ))))*h37)
    have h45 : y1 ≤ y6 := by linear_combination h44 + h19 - h28
    exact h45

/-- at least the elastic curvature -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((u 5) * (12:ℝ)) ≤ ((u 4) * ((u 4) * ((u 4) * ((u 3) * ((n 0) * (u 0))))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 5 9 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 0 4 rfl rfl)]
  exact core2 (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 39) (g.valR s u 41) (g.valR s u 45) (g.valR s u 47) (12:ℝ) _ _ _ _ _ _ (Graph.row wf s u 0 10 (.lit 0x4018000000000000 (6) 1) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 2 12 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 3 13 (.bin .mul 8 12) rfl rfl) (Graph.row wf s u 4 14 (.una .rcp 13) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 11 14) rfl rfl) (Graph.row wf s u 6 16 (.bin .sub 15 5) rfl rfl) (Graph.row wf s u 7 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 15 17) rfl rfl) (Graph.row wf s u 9 19 (.una .rcp 5) rfl rfl) (Graph.row wf s u 10 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 11 21 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 12 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 13 23 (.una .sqrt 22) rfl rfl) (Graph.row wf s u 14 24 (.una .rcp 23) rfl rfl) (Graph.row wf s u 15 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s u 16 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 18 28 (.una .rcp 4) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 20 30 (.bin .mul 17 29) rfl rfl) (Graph.row wf s u 21 31 (.una .rcp 8) rfl rfl) (Graph.row wf s u 22 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 29 39 (.lit 0x41cdcd6500000000 (1000000000) 1) rfl rfl) (Graph.row wf s u 31 41 (.lit 0x412e848000000000 (1000000) 1) rfl rfl) (Graph.row wf s u 35 45 (.lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976) rfl rfl) (Graph.row wf s u 37 47 (.lit 0x3f589374bc6a7efa (3458764513820541) 2305843009213693952) rfl rfl) (h.get 0 ⟨.ge, 4, 39⟩ rfl) (h.get 2 ⟨.ge, 5, 41⟩ rfl) (h.get 6 ⟨.ge, 7, 45⟩ rfl) (h.get 8 ⟨.ge, 8, 45⟩ rfl) (h.get 10 ⟨.ge, 9, 26⟩ rfl) (h.get 12 ⟨.ge, 22, 47⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl

theorem core3 (u0 u1 u3 u4 u5 x10 x11 x12 x13 x14 x15 x16 x17 x24 x25 x26 x27 x28 x29 x30 x31 x32 x37 x38 x39 x45 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex10 : x10 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u5 * x10))
    (ex12 : x12 = (u3 * u4))
    (ex13 : x13 = (u4 * x12))
    (ex14 : x14 = x13⁻¹)
    (ex15 : x15 = (x11 * x14))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex25 : x25 = (u1 * x24))
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27a : x26 < x16 → x27 = x25)
    (ex27b : x16 ≤ x26 → x27 = x15)
    (ex28 : x28 = u0⁻¹)
    (ex29 : x29 = (x27 * x28))
    (ex30 : x30 = (x17 * x29))
    (ex31 : x31 = u4⁻¹)
    (ex32 : x32 = (x30 * x31))
    (ex37 : x37 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38a : x26 < x16 → x38 = x37)
    (ex38b : x16 ≤ x26 → x38 = x26)
    (ex39 : x39 = ((1000000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = ((1152921504606847:ℤ):ℝ)/((1152921504606846976:ℕ):ℝ))
    (g0 : x39 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g6 : x45 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x45 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x32 * u0))
    (ey2 : y2 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (u5 * y2))
    (ey4 : y4 = (u3 * y1))
    (ey5 : y5 = (u4 * y4))
    (ey6 : y6 = (u4 * y5))
    (ey7 : y7 = (u4 * y6))
    (ey8 : y8 = (y0 - x38))
    (ey9 : y9 = (y7 - y3))
    (ey10 : y10 = (y8 * y9))
    (ey11 : y11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y10 = y11 := by
  rcases lt_or_ge x26 x16 with c0 | c0
  · have h19 : x27 = u1*x24 := by linear_combination (ex27a c0) + ex25
    have h20 : x29 = u1*x24*x28 := by linear_combination ex29 + (x28)*h19
    have h21 : x30 = 2*u1*x24*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h20
    have h22 : x32 = 2*u1*x24*x28*x31 := by linear_combination ex32 + (x31)*h21
    have h23 : x38 = 1 := by linear_combination (ex38a c0) + ex37
    have h24 : y1 = 2*u0*u1*x24*x28*x31 := by linear_combination ey1 + (u0)*h22
    have h25 : y3 = 12*u5 := by linear_combination ey3 + (u5)*ey2
    have h26 : y4 = 2*u0*u1*u3*x24*x28*x31 := by linear_combination ey4 + (u3)*h24
    have h27 : y5 = 2*u0*u1*u3*u4*x24*x28*x31 := by linear_combination ey5 + (u4)*h26
    have h28 : y6 = 2*u0*u1*u3*u4^(2:ℕ)*x24*x28*x31 := by linear_combination ey6 + (u4)*h27
    have h29 : y7 = 2*u0*u1*u3*u4^(3:ℕ)*x24*x28*x31 := by linear_combination ey7 + (u4)*h28
    have h30 : y8 = 0 := by linear_combination ey8 + ey0 - h23
    have h31 : y9 = 2*u0*u1*u3*u4^(3:ℕ)*x24*x28*x31 - 12*u5 := by linear_combination ey9 + h29 - h25
    have h32 : y10 = 0 := by linear_combination ey10 + (y9)*h30 + (0)*h31
    have h33 : y10 = y11 := by linear_combination h32 - ey11
    exact h33
  · have h0 : (0:ℝ) ≤ -1000000000 + u0 := by linear_combination g0 - ex39
    have h4 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
    have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
    have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
    have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
    have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
    have h19 : x27 = 6*u5*x14 := by linear_combination (ex27b c0) + h12
    have h20 : x29 = 6*u5*x14*x28 := by linear_combination ex29 + (x28)*h19
    have h21 : x30 = 12*u5*x14*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h20
    have h22 : x32 = 12*u5*x14*x28*x31 := by linear_combination ex32 + (x31)*h21
    have h23 : x38 = 0 := by linear_combination (ex38b c0) + ex26
    have h24 : y1 = 12*u0*u5*x14*x28*x31 := by linear_combination ey1 + (u0)*h22
    have h25 : y3 = 12*u5 := by linear_combination ey3 + (u5)*ey2
    have h26 : y4 = 12*u0*u3*u5*x14*x28*x31 := by linear_combination ey4 + (u3)*h24
    have h27 : y5 = 12*u0*u3*u4*u5*x14*x28*x31 := by linear_combination ey5 + (u4)*h26
    have h28 : y6 = 12*u0*u3*u4^(2:ℕ)*u5*x14*x28*x31 := by linear_combination ey6 + (u4)*h27
    have h29 : y7 = 12*u0*u3*u4^(3:ℕ)*u5*x14*x28*x31 := by linear_combination ey7 + (u4)*h28
    have h30 : y8 = 1 := by linear_combination ey8 + ey0 - h23
    have h31 : y9 = 12*u0*u3*u4^(3:ℕ)*u5*x14*x28*x31 - 12*u5 := by linear_combination ey9 + h29 - h25
    have h32 : y10 = 12*u0*u3*u4^(3:ℕ)*u5*x14*x28*x31 - 12*u5 := by linear_combination ey10 + (y9)*h30 + (1)*h31
    have h33 : (0:ℝ) < u4 := by linear_combination h6
    have h34 : (u4)*x31 = 1 := by linear_combination (rcp_rel ex31 h33.ne')
    have h35 : (0:ℝ) < u0 := by linear_combination h0
    have h36 : (u0)*x28 = 1 := by linear_combination (rcp_rel ex28 h35.ne')
    have h37 : (0:ℝ) < u3 := by linear_combination h4
    have h38 : (0:ℝ) < x12 := by linear_combination (mul_pos h37 h33) - ex12
    have h39 : (0:ℝ) < x13 := by linear_combination (mul_pos h33 h38) - ex13
    have h40 : (0:ℝ) < u3*u4^(2:ℕ) := by linear_combination h39 + h11
    have h41 : (u3*u4^(2:ℕ))*x14 = 1 := by linear_combination (rcp_rel ex14 h39.ne') + (-x14)*h11
    have h42 : u3*u4^(3:ℕ)*x14 - u4 = 0 := zero_of_mul (pow_pos h40 1).ne' (by linear_combination ((u3*u4^(3:ℕ))*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ)))*h41)
    have h43 : -u0*u3*u4^(3:ℕ)*x14 + u0*u4 = 0 := by linear_combination (-u0)*h42
    have h44 : -u0*u3*u4^(3:ℕ)*x14*x28 + u4 = 0 := zero_of_mul (pow_pos h35 1).ne' (by linear_combination h43 + ((-u0*u3*u4^(3:ℕ)*x14)*(u0)^(0:ℕ)*(((u0)*x28)^(0:ℕ)))*h36)
    have h45 : 1 - u0*u3*u4^(3:ℕ)*x14*x28*x31 = 0 := zero_of_mul (pow_pos h33 1).ne' (by linear_combination h44 + ((-u0*u3*u4^(3:ℕ)*x14*x28)*(u4)^(0:ℕ)*(((u4)*x31)^(0:ℕ)))*h34)
    have h46 : 12*u0*u3*u4^(3:ℕ)*u5*x14*x28*x31 - 12*u5 = 0 := by linear_combination (-12*u5)*h45
    have h47 : y10 = y11 := by linear_combination h32 - ey11 + h46
    exact h47

/-- couple of the linear stress -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((1:ℝ) - (n 3)) * (((u 4) * ((u 4) * ((u 4) * ((u 3) * ((n 0) * (u 0)))))) - ((u 5) * (12:ℝ)))) = (0:ℝ)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl)]
  exact core3 (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 45) (1:ℝ) _ (12:ℝ) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 10 (.lit 0x4018000000000000 (6) 1) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 2 12 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 3 13 (.bin .mul 8 12) rfl rfl) (Graph.row wf s u 4 14 (.una .rcp 13) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 11 14) rfl rfl) (Graph.row wf s u 7 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 15 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s u 16 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 18 28 (.una .rcp 4) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 20 30 (.bin .mul 17 29) rfl rfl) (Graph.row wf s u 21 31 (.una .rcp 8) rfl rfl) (Graph.row wf s u 22 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 27 37 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 38 (.ite .gt 16 26 37 26) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 38 (.ite .gt 16 26 37 26) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 39 (.lit 0x41cdcd6500000000 (1000000000) 1) rfl rfl) (Graph.row wf s u 35 45 (.lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976) rfl rfl) (h.get 0 ⟨.ge, 4, 39⟩ rfl) (h.get 6 ⟨.ge, 7, 45⟩ rfl) (h.get 8 ⟨.ge, 8, 45⟩ rfl) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core4 (u0 u1 u3 u4 u5 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x37 x38 x39 x41 x45 x47 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 : ℝ)
    (ex10 : x10 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u5 * x10))
    (ex12 : x12 = (u3 * u4))
    (ex13 : x13 = (u4 * x12))
    (ex14 : x14 = x13⁻¹)
    (ex15 : x15 = (x11 * x14))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x15 * x17))
    (ex19 : x19 = u1⁻¹)
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = √x22)
    (ex24 : x24 = x23⁻¹)
    (ex25 : x25 = (u1 * x24))
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27a : x26 < x16 → x27 = x25)
    (ex27b : x16 ≤ x26 → x27 = x15)
    (ex28 : x28 = u0⁻¹)
    (ex29 : x29 = (x27 * x28))
    (ex30 : x30 = (x17 * x29))
    (ex31 : x31 = u4⁻¹)
    (ex32 : x32 = (x30 * x31))
    (ex37 : x37 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38a : x26 < x16 → x38 = x37)
    (ex38b : x16 ≤ x26 → x38 = x26)
    (ex39 : x39 = ((1000000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex41 : x41 = ((1000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = ((1152921504606847:ℤ):ℝ)/((1152921504606846976:ℕ):ℝ))
    (ex47 : x47 = ((3458764513820541:ℤ):ℝ)/((2305843009213693952:ℕ):ℝ))
    (g0 : x39 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x41 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x45 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x45 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g12 : x47 ≤ x22 + ((884361:ℕ):ℝ)/2^68)
    (ey0 : y0 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x32 * u0))
    (ey2 : y2 = ((12:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey3 : y3 = (u5 * y2))
    (ey4 : y4 = (u1 * u3))
    (ey5 : y5 = (u4 * y0))
    (ey6 : y6 = (u4 * y5))
    (ey7 : y7 = (y1 * y6))
    (ey8 : y8 = (y1 * y7))
    (ey9 : y9 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey10 : y10 = (u1 * y9))
    (ey11 : y11 = (u1 * y10))
    (ey12 : y12 = (y8 - y11))
    (ey13 : y13 = (y4 * y12))
    (ey14 : y14 = (y1 * y3))
    (ey15 : y15 = (y1 * y14))
    (ey16 : y16 = (y13 - y15))
    (ey17 : y17 = (x38 * y16))
    (ey18 : y18 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y17 = y18 := by
  rcases lt_or_ge x26 x16 with c0 | c0
  · have h0 : (0:ℝ) ≤ -1000000000 + u0 := by linear_combination g0 - ex39
    have h2 : (0:ℝ) ≤ -1000000 + u1 := by linear_combination g2 - ex41
    have h4 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
    have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
    have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
    have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
    have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
    have h15 : x18 = 12*u5*x14 := by linear_combination ex18 + (x17)*h12 + (6*u5*x14)*ex17
    have h16 : x20 = 12*u5*x14*x19 := by linear_combination ex20 + (x19)*h15
    have h17 : x22 = 3 - 12*u5*x14*x19 := by linear_combination ex22 + ex21 - h16
    have h18 : (0:ℝ) ≤ 885000993680290332681/295147905179352825856 - 12*u5*x14*x19 := by linear_combination g12 - ex47 + h17
    have h19 : x27 = u1*x24 := by linear_combination (ex27a c0) + ex25
    have h20 : x29 = u1*x24*x28 := by linear_combination ex29 + (x28)*h19
    have h21 : x30 = 2*u1*x24*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h20
    have h22 : x32 = 2*u1*x24*x28*x31 := by linear_combination ex32 + (x31)*h21
    have h23 : x38 = 1 := by linear_combination (ex38a c0) + ex37
    have h24 : y1 = 2*u0*u1*x24*x28*x31 := by linear_combination ey1 + (u0)*h22
    have h25 : y3 = 12*u5 := by linear_combination ey3 + (u5)*ey2
    have h26 : y5 = 3*u4 := by linear_combination ey5 + (u4)*ey0
    have h27 : y6 = 3*u4^(2:ℕ) := by linear_combination ey6 + (u4)*h26
    have h28 : y7 = 6*u0*u1*u4^(2:ℕ)*x24*x28*x31 := by linear_combination ey7 + (y6)*h24 + (2*u0*u1*x24*x28*x31)*h27
    have h29 : y8 = 12*u0^(2:ℕ)*u1^(2:ℕ)*u4^(2:ℕ)*x24^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) := by linear_combination ey8 + (y7)*h24 + (2*u0*u1*x24*x28*x31)*h28
    have h30 : y10 = 4*u1 := by linear_combination ey10 + (u1)*ey9
    have h31 : y11 = 4*u1^(2:ℕ) := by linear_combination ey11 + (u1)*h30
    have h32 : y12 = 12*u0^(2:ℕ)*u1^(2:ℕ)*u4^(2:ℕ)*x24^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) - 4*u1^(2:ℕ) := by linear_combination ey12 + h29 - h31
    have h33 : y13 = 12*u0^(2:ℕ)*u1^(3:ℕ)*u3*u4^(2:ℕ)*x24^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) - 4*u1^(3:ℕ)*u3 := by linear_combination ey13 + (y12)*ey4 + (u1*u3)*h32
    have h34 : y14 = 24*u0*u1*u5*x24*x28*x31 := by linear_combination ey14 + (y3)*h24 + (2*u0*u1*x24*x28*x31)*h25
    have h35 : y15 = 48*u0^(2:ℕ)*u1^(2:ℕ)*u5*x24^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) := by linear_combination ey15 + (y14)*h24 + (2*u0*u1*x24*x28*x31)*h34
    have h36 : y16 = -48*u0^(2:ℕ)*u1^(2:ℕ)*u5*x24^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) + 12*u0^(2:ℕ)*u1^(3:ℕ)*u3*u4^(2:ℕ)*x24^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) - 4*u1^(3:ℕ)*u3 := by linear_combination ey16 + h33 - h35
    have h37 : y17 = -48*u0^(2:ℕ)*u1^(2:ℕ)*u5*x24^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) + 12*u0^(2:ℕ)*u1^(3:ℕ)*u3*u4^(2:ℕ)*x24^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) - 4*u1^(3:ℕ)*u3 := by linear_combination ey17 + (y16)*h23 + (1)*h36
    have h38 : (0:ℝ) < u4 := by linear_combination h6
    have h39 : (u4)*x31 = 1 := by linear_combination (rcp_rel ex31 h38.ne')
    have h40 : (0:ℝ) < u0 := by linear_combination h0
    have h41 : (u0)*x28 = 1 := by linear_combination (rcp_rel ex28 h40.ne')
    have h43 : (0:ℝ) < 3 - 12*u5*x14*x19 := by linear_combination h18
    have h44 : (0:ℝ) < x22 := by linear_combination h43 - h17
    have h45 : (0:ℝ) < x23 := sqrt_pos' ex23 h44
    have h46 : (x23)*x24 = 1 := by linear_combination (rcp_rel ex24 h45.ne')
    have h47 : x23^(2:ℕ) = 3 - 12*u5*x14*x19 := by linear_combination (sqrt_rel ex23 h44.le) + h17
    have h48 : (0:ℝ) < u1 := by linear_combination h2
    have h49 : (u1)*x19 = 1 := by linear_combination (rcp_rel ex19 h48.ne')
    have h50 : (0:ℝ) < u3 := by linear_combination h4
    have h51 : (0:ℝ) < x12 := by linear_combination (mul_pos h50 h38) - ex12
    have h52 : (0:ℝ) < x13 := by linear_combination (mul_pos h38 h51) - ex13
    have h53 : (0:ℝ) < u3*u4^(2:ℕ) := by linear_combination h52 + h11
    have h54 : (u3*u4^(2:ℕ))*x14 = 1 := by linear_combination (rcp_rel ex14 h52.ne') + (-x14)*h11
    have h55 : 1 - u3*u4^(2:ℕ)*x14 = 0 := zero_of_mul (pow_pos h53 1).ne' (by linear_combination ((-u3*u4^(2:ℕ))*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ)))*h54)
    have h56 : u1^(3:ℕ) - u1^(3:ℕ)*u3*u4^(2:ℕ)*x14 = 0 := by linear_combination (u1^(3:ℕ))*h55
    have h57 : u1^(2:ℕ) - u1^(3:ℕ)*u3*u4^(2:ℕ)*x14*x19 = 0 := zero_of_mul (pow_pos h48 1).ne' (by linear_combination h56 + ((-u1^(3:ℕ)*u3*u4^(2:ℕ)*x14)*(u1)^(0:ℕ)*(((u1)*x19)^(0:ℕ)))*h49)
    have h58 : u1^(2:ℕ)*u5 - u1^(3:ℕ)*u3*u4^(2:ℕ)*u5*x14*x19 = 0 := by linear_combination (u5)*h57
    have h59 : u1^(2:ℕ)*u5 - 1/4*u1^(3:ℕ)*u3*u4^(2:ℕ) + 1/12*u1^(3:ℕ)*u3*u4^(2:ℕ)*x23^(2:ℕ) = 0 := by linear_combination h58 + ((1/12*u1^(3:ℕ)*u3*u4^(2:ℕ))*(x23^(0:ℕ)*(3 - 12*u5*x14*x19)^(0:ℕ)))*h47
    have h60 : u1^(2:ℕ)*u5*x24^(2:ℕ) + 1/12*u1^(3:ℕ)*u3*u4^(2:ℕ) - 1/4*u1^(3:ℕ)*u3*u4^(2:ℕ)*x24^(2:ℕ) = 0 := zero_of_mul (pow_pos h45 2).ne' (by linear_combination h59 + ((u1^(2:ℕ)*u5 - 1/4*u1^(3:ℕ)*u3*u4^(2:ℕ))*(x23)^(0:ℕ)*(((x23)*x24)^(0:ℕ) + ((x23)*x24)^(1:ℕ)))*h46)
    have h61 : -48*u0^(2:ℕ)*u1^(2:ℕ)*u5*x24^(2:ℕ) - 4*u0^(2:ℕ)*u1^(3:ℕ)*u3*u4^(2:ℕ) + 12*u0^(2:ℕ)*u1^(3:ℕ)*u3*u4^(2:ℕ)*x24^(2:ℕ) = 0 := by linear_combination (-48*u0^(2:ℕ))*h60
    have h62 : -48*u0^(2:ℕ)*u1^(2:ℕ)*u5*x24^(2:ℕ)*x28^(2:ℕ) + 12*u0^(2:ℕ)*u1^(3:ℕ)*u3*u4^(2:ℕ)*x24^(2:ℕ)*x28^(2:ℕ) - 4*u1^(3:ℕ)*u3*u4^(2:ℕ) = 0 := zero_of_mul (pow_pos h40 2).ne' (by linear_combination h61 + ((-48*u0^(2:ℕ)*u1^(2:ℕ)*u5*x24^(2:ℕ) + 12*u0^(2:ℕ)*u1^(3:ℕ)*u3*u4^(2:ℕ)*x24^(2:ℕ))*(u0)^(0:ℕ)*(((u0)*x28)^(0:ℕ) + ((u0)*x28)^(1:ℕ)))*h41)
    have h63 : -48*u0^(2:ℕ)*u1^(2:ℕ)*u5*x24^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) + 12*u0^(2:ℕ)*u1^(3:ℕ)*u3*u4^(2:ℕ)*x24^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) - 4*u1^(3:ℕ)*u3 = 0 := zero_of_mul (pow_pos h38 2).ne' (by linear_combination h62 + ((-48*u0^(2:ℕ)*u1^(2:ℕ)*u5*x24^(2:ℕ)*x28^(2:ℕ) + 12*u0^(2:ℕ)*u1^(3:ℕ)*u3*u4^(2:ℕ)*x24^(2:ℕ)*x28^(2:ℕ))*(u4)^(0:ℕ)*(((u4)*x31)^(0:ℕ) + ((u4)*x31)^(1:ℕ)))*h39)
    have h64 : y17 = y18 := by linear_combination h37 - ey18 + h63
    exact h64
  · have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
    have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
    have h19 : x27 = 6*u5*x14 := by linear_combination (ex27b c0) + h12
    have h20 : x29 = 6*u5*x14*x28 := by linear_combination ex29 + (x28)*h19
    have h21 : x30 = 12*u5*x14*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h20
    have h22 : x32 = 12*u5*x14*x28*x31 := by linear_combination ex32 + (x31)*h21
    have h23 : x38 = 0 := by linear_combination (ex38b c0) + ex26
    have h24 : y1 = 12*u0*u5*x14*x28*x31 := by linear_combination ey1 + (u0)*h22
    have h25 : y3 = 12*u5 := by linear_combination ey3 + (u5)*ey2
    have h26 : y5 = 3*u4 := by linear_combination ey5 + (u4)*ey0
    have h27 : y6 = 3*u4^(2:ℕ) := by linear_combination ey6 + (u4)*h26
    have h28 : y7 = 36*u0*u4^(2:ℕ)*u5*x14*x28*x31 := by linear_combination ey7 + (y6)*h24 + (12*u0*u5*x14*x28*x31)*h27
    have h29 : y8 = 432*u0^(2:ℕ)*u4^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) := by linear_combination ey8 + (y7)*h24 + (12*u0*u5*x14*x28*x31)*h28
    have h30 : y10 = 4*u1 := by linear_combination ey10 + (u1)*ey9
    have h31 : y11 = 4*u1^(2:ℕ) := by linear_combination ey11 + (u1)*h30
    have h32 : y12 = 432*u0^(2:ℕ)*u4^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) - 4*u1^(2:ℕ) := by linear_combination ey12 + h29 - h31
    have h33 : y13 = 432*u0^(2:ℕ)*u1*u3*u4^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) - 4*u1^(3:ℕ)*u3 := by linear_combination ey13 + (y12)*ey4 + (u1*u3)*h32
    have h34 : y14 = 144*u0*u5^(2:ℕ)*x14*x28*x31 := by linear_combination ey14 + (y3)*h24 + (12*u0*u5*x14*x28*x31)*h25
    have h35 : y15 = 1728*u0^(2:ℕ)*u5^(3:ℕ)*x14^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) := by linear_combination ey15 + (y14)*h24 + (12*u0*u5*x14*x28*x31)*h34
    have h36 : y16 = 432*u0^(2:ℕ)*u1*u3*u4^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) - 1728*u0^(2:ℕ)*u5^(3:ℕ)*x14^(2:ℕ)*x28^(2:ℕ)*x31^(2:ℕ) - 4*u1^(3:ℕ)*u3 := by linear_combination ey16 + h33 - h35
    have h37 : y17 = 0 := by linear_combination ey17 + (y16)*h23 + (0)*h36
    have h38 : y17 = y18 := by linear_combination h37 - ey18
    exact h38

/-- couple of the capped stress -/
def Fact4 (s u n : Nat → ℝ) : Prop := ((n 3) * ((((u 1) * (u 3)) * ((((n 0) * (u 0)) * (((n 0) * (u 0)) * ((u 4) * ((u 4) * (3:ℝ))))) - ((u 1) * ((u 1) * (4:ℝ))))) - (((n 0) * (u 0)) * (((n 0) * (u 0)) * ((u 5) * (12:ℝ)))))) = (0:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl)]
  exact core4 (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 41) (g.valR s u 45) (g.valR s u 47) (3:ℝ) _ (12:ℝ) _ _ _ _ _ _ (4:ℝ) _ _ _ _ _ _ _ _ (0:ℝ) (Graph.row wf s u 0 10 (.lit 0x4018000000000000 (6) 1) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 2 12 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 3 13 (.bin .mul 8 12) rfl rfl) (Graph.row wf s u 4 14 (.una .rcp 13) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 11 14) rfl rfl) (Graph.row wf s u 7 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 15 17) rfl rfl) (Graph.row wf s u 9 19 (.una .rcp 5) rfl rfl) (Graph.row wf s u 10 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 11 21 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 12 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 13 23 (.una .sqrt 22) rfl rfl) (Graph.row wf s u 14 24 (.una .rcp 23) rfl rfl) (Graph.row wf s u 15 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s u 16 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 18 28 (.una .rcp 4) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 20 30 (.bin .mul 17 29) rfl rfl) (Graph.row wf s u 21 31 (.una .rcp 8) rfl rfl) (Graph.row wf s u 22 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 27 37 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 28 38 (.ite .gt 16 26 37 26) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 28 38 (.ite .gt 16 26 37 26) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 29 39 (.lit 0x41cdcd6500000000 (1000000000) 1) rfl rfl) (Graph.row wf s u 31 41 (.lit 0x412e848000000000 (1000000) 1) rfl rfl) (Graph.row wf s u 35 45 (.lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976) rfl rfl) (Graph.row wf s u 37 47 (.lit 0x3f589374bc6a7efa (3458764513820541) 2305843009213693952) rfl rfl) (h.get 0 ⟨.ge, 4, 39⟩ rfl) (h.get 2 ⟨.ge, 5, 41⟩ rfl) (h.get 6 ⟨.ge, 7, 45⟩ rfl) (h.get 8 ⟨.ge, 8, 45⟩ rfl) (h.get 12 ⟨.ge, 22, 47⟩ rfl) (by norm_num) rfl (by norm_num) rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num)

theorem core5 (u0 u1 u3 u4 u5 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x39 x41 x45 x47 U0 U1 U3 U4 U5 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 X30 X31 X32 X47 : ℝ)
    (ex10 : x10 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u5 * x10))
    (ex12 : x12 = (u3 * u4))
    (ex13 : x13 = (u4 * x12))
    (ex14 : x14 = x13⁻¹)
    (ex15 : x15 = (x11 * x14))
    (ex16 : x16 = (x15 - u1))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x15 * x17))
    (ex19 : x19 = u1⁻¹)
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = √x22)
    (ex24 : x24 = x23⁻¹)
    (ex25 : x25 = (u1 * x24))
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27a : x26 < x16 → x27 = x25)
    (ex27b : x16 ≤ x26 → x27 = x15)
    (ex28 : x28 = u0⁻¹)
    (ex29 : x29 = (x27 * x28))
    (ex30 : x30 = (x17 * x29))
    (ex31 : x31 = u4⁻¹)
    (ex32 : x32 = (x30 * x31))
    (ex39 : x39 = ((1000000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex41 : x41 = ((1000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = ((1152921504606847:ℤ):ℝ)/((1152921504606846976:ℕ):ℝ))
    (ex47 : x47 = ((3458764513820541:ℤ):ℝ)/((2305843009213693952:ℕ):ℝ))
    (g0 : x39 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x41 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x45 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x45 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x26 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g12 : x47 ≤ x22 + ((884361:ℕ):ℝ)/2^68)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eX10 : X10 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX11 : X11 = (U5 * X10))
    (eX12 : X12 = (U3 * U4))
    (eX13 : X13 = (U4 * X12))
    (eX14 : X14 = X13⁻¹)
    (eX15 : X15 = (X11 * X14))
    (eX16 : X16 = (X15 - U1))
    (eX17 : X17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX18 : X18 = (X15 * X17))
    (eX19 : X19 = U1⁻¹)
    (eX20 : X20 = (X18 * X19))
    (eX21 : X21 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX22 : X22 = (X21 - X20))
    (eX23 : X23 = √X22)
    (eX24 : X24 = X23⁻¹)
    (eX25 : X25 = (U1 * X24))
    (eX26 : X26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX27a : X26 < X16 → X27 = X25)
    (eX27b : X16 ≤ X26 → X27 = X15)
    (eX28 : X28 = U0⁻¹)
    (eX29 : X29 = (X27 * X28))
    (eX30 : X30 = (X17 * X29))
    (eX31 : X31 = U4⁻¹)
    (eX32 : X32 = (X30 * X31))
    (eX47 : X47 = ((3458764513820541:ℤ):ℝ)/((2305843009213693952:ℕ):ℝ))
    (G12 : X47 ≤ X22 + ((884361:ℕ):ℝ)/2^68)
    (hl : u5 ≤ U5)
    : x32 ≤ X32 := by
  rcases lt_or_ge X26 X16 with c0 | c0
  · rcases lt_or_ge x26 x16 with c1 | c1
    · have h0 : (0:ℝ) ≤ -1000000000 + u0 := by linear_combination g0 - ex39
      have h2 : (0:ℝ) ≤ -1000000 + u1 := by linear_combination g2 - ex41
      have h4 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
      have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
      have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
      have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
      have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
      have h15 : x18 = 12*u5*x14 := by linear_combination ex18 + (x17)*h12 + (6*u5*x14)*ex17
      have h16 : x20 = 12*u5*x14*x19 := by linear_combination ex20 + (x19)*h15
      have h17 : x22 = 3 - 12*u5*x14*x19 := by linear_combination ex22 + ex21 - h16
      have h18 : (0:ℝ) ≤ 885000993680290332681/295147905179352825856 - 12*u5*x14*x19 := by linear_combination g12 - ex47 + h17
      have h21 : (0:ℝ) ≤ U5 - u5 := by linear_combination hl
      have h22 : X11 = 6*U5 := by linear_combination eX11 + (U5)*eX10
      have h23 : X12 = u3*u4 := by linear_combination eX12 + (U4)*eU3 + (u3)*eU4
      have h24 : X13 = u3*u4^(2:ℕ) := by linear_combination eX13 + (X12)*eU4 + (u4)*h23
      have h25 : X13 = x13 := by linear_combination h24 - h11
      have h26 : X14 = x14 := eX14.trans ((congrArg Inv.inv h25).trans ex14.symm)
      have h27 : X15 = 6*U5*x14 := by linear_combination eX15 + (X14)*h22 + (6*U5)*h26
      have h30 : X18 = 12*U5*x14 := by linear_combination eX18 + (X17)*h27 + (6*U5*x14)*eX17
      have h31 : U1 = u1 := by linear_combination eU1
      have h32 : X19 = x19 := eX19.trans ((congrArg Inv.inv h31).trans ex19.symm)
      have h33 : X20 = 12*U5*x14*x19 := by linear_combination eX20 + (X19)*h30 + (12*U5*x14)*h32
      have h34 : X22 = 3 - 12*U5*x14*x19 := by linear_combination eX22 + eX21 - h33
      have h35 : (0:ℝ) ≤ 885000993680290332681/295147905179352825856 - 12*U5*x14*x19 := by linear_combination G12 - eX47 + h34
      have h36 : x27 = u1*x24 := by linear_combination (ex27a c1) + ex25
      have h37 : x29 = u1*x24*x28 := by linear_combination ex29 + (x28)*h36
      have h38 : x30 = 2*u1*x24*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h37
      have h39 : x32 = 2*u1*x24*x28*x31 := by linear_combination ex32 + (x31)*h38
      have h40 : (0:ℝ) < u4 := by linear_combination h6
      have h41 : (0:ℝ) < u3 := by linear_combination h4
      have h42 : (0:ℝ) < x12 := by linear_combination (mul_pos h41 h40) - ex12
      have h43 : (0:ℝ) < x13 := by linear_combination (mul_pos h40 h42) - ex13
      have h45 : (0:ℝ) < u1 := by linear_combination h2
      have h47 : (u1)*x19 = 1 := by linear_combination (rcp_rel ex19 h45.ne')
      have h48 : (0:ℝ) < u3*u4^(2:ℕ) := by linear_combination h43 + h11
      have h49 : (u3*u4^(2:ℕ))*x14 = 1 := by linear_combination (rcp_rel ex14 h43.ne') + (-x14)*h11
      have h50 : (0:ℝ) ≤ 12*U5 - 12*u5 := by linear_combination 12*h21
      have h51 : (0:ℝ) ≤ 12*U5*x14 - 12*u5*x14 := nonneg_of_mul (pow_pos h48 1) (by linear_combination h50 + (-((12*U5 - 12*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ))))*h49)
      have h52 : (0:ℝ) ≤ 12*U5*x14*x19 - 12*u5*x14*x19 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h51 + (-((12*U5*x14 - 12*u5*x14)*(u1)^(0:ℕ)*(((u1)*x19)^(0:ℕ))))*h47)
      have h53 : X22 ≤ x22 := by linear_combination h52 + h34 - h17
      have h54 : X23 ≤ x23 := by rw [eX23, ex23]; exact Real.sqrt_le_sqrt h53
      have h55 : (0:ℝ) ≤ -X23 + x23 := by linear_combination h54
      have h56 : X25 = X24*u1 := by linear_combination eX25 + (X24)*eU1
      have h57 : X27 = X24*u1 := by linear_combination (eX27a c0) + h56
      have h58 : U0 = u0 := by linear_combination eU0
      have h59 : X28 = x28 := eX28.trans ((congrArg Inv.inv h58).trans ex28.symm)
      have h60 : X29 = X24*u1*x28 := by linear_combination eX29 + (X28)*h57 + (X24*u1)*h59
      have h61 : X30 = 2*X24*u1*x28 := by linear_combination eX30 + (X29)*eX17 + (2)*h60
      have h62 : U4 = u4 := by linear_combination eU4
      have h63 : X31 = x31 := eX31.trans ((congrArg Inv.inv h62).trans ex31.symm)
      have h64 : X32 = 2*X24*u1*x28*x31 := by linear_combination eX32 + (X31)*h61 + (2*X24*u1*x28)*h63
      have h66 : (0:ℝ) < 3 - 12*U5*x14*x19 := by linear_combination h35
      have h67 : (0:ℝ) < X22 := by linear_combination h66 - h34
      have h68 : (0:ℝ) < X23 := sqrt_pos' eX23 h67
      have h70 : (0:ℝ) < u0 := by linear_combination h0
      have h74 : (0:ℝ) < 3 - 12*u5*x14*x19 := by linear_combination h18
      have h75 : (0:ℝ) < x22 := by linear_combination h74 - h17
      have h76 : (0:ℝ) < x23 := sqrt_pos' ex23 h75
      have h78 : (X23)*X24 = 1 := by linear_combination (rcp_rel eX24 h68.ne')
      have h79 : (u4)*x31 = 1 := by linear_combination (rcp_rel ex31 h40.ne')
      have h80 : (u0)*x28 = 1 := by linear_combination (rcp_rel ex28 h70.ne')
      have h81 : (x23)*x24 = 1 := by linear_combination (rcp_rel ex24 h76.ne')
      have h82 : (0:ℝ) ≤ -2*X23 + 2*x23 := by linear_combination 2*h55
      have h83 : (0:ℝ) ≤ -2*X23*u1 + 2*u1*x23 := by linear_combination (mul_nonneg h45.le h82)
      have h84 : (0:ℝ) ≤ -2*X23*u1*x24 + 2*u1 := nonneg_of_mul (pow_pos h76 1) (by linear_combination h83 + (-((-2*X23*u1)*(x23)^(0:ℕ)*(((x23)*x24)^(0:ℕ))))*h81)
      have h85 : (0:ℝ) ≤ -2*X23*u1*x24*x28 + 2*u1*x28 := nonneg_of_mul (pow_pos h70 1) (by linear_combination h84 + (-((-2*X23*u1*x24 + 2*u1)*(u0)^(0:ℕ)*(((u0)*x28)^(0:ℕ))))*h80)
      have h86 : (0:ℝ) ≤ -2*X23*u1*x24*x28*x31 + 2*u1*x28*x31 := nonneg_of_mul (pow_pos h40 1) (by linear_combination h85 + (-((-2*X23*u1*x24*x28 + 2*u1*x28)*(u4)^(0:ℕ)*(((u4)*x31)^(0:ℕ))))*h79)
      have h87 : (0:ℝ) ≤ 2*X24*u1*x28*x31 - 2*u1*x24*x28*x31 := nonneg_of_mul (pow_pos h68 1) (by linear_combination h86 + (-((2*u1*x28*x31)*(X23)^(0:ℕ)*(((X23)*X24)^(0:ℕ))))*h78)
      have h88 : x32 ≤ X32 := by linear_combination h87 + h39 - h64
      exact h88
    · have h0 : (0:ℝ) ≤ -1000000000 + u0 := by linear_combination g0 - ex39
      have h2 : (0:ℝ) ≤ -1000000 + u1 := by linear_combination g2 - ex41
      have h4 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
      have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
      have h8 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex26
      have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
      have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
      have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
      have h13 : x16 = -u1 + 6*u5*x14 := by linear_combination ex16 + h12
      have h14 : (0:ℝ) ≤ u1 - 6*u5*x14 := by linear_combination c1 - h13 + ex26
      have h22 : X11 = 6*U5 := by linear_combination eX11 + (U5)*eX10
      have h23 : X12 = u3*u4 := by linear_combination eX12 + (U4)*eU3 + (u3)*eU4
      have h24 : X13 = u3*u4^(2:ℕ) := by linear_combination eX13 + (X12)*eU4 + (u4)*h23
      have h25 : X13 = x13 := by linear_combination h24 - h11
      have h26 : X14 = x14 := eX14.trans ((congrArg Inv.inv h25).trans ex14.symm)
      have h27 : X15 = 6*U5*x14 := by linear_combination eX15 + (X14)*h22 + (6*U5)*h26
      have h28 : X16 = 6*U5*x14 - u1 := by linear_combination eX16 + h27 - eU1
      have h29 : (0:ℝ) < 6*U5*x14 - u1 := by linear_combination c0 - eX26 + h28
      have h30 : X18 = 12*U5*x14 := by linear_combination eX18 + (X17)*h27 + (6*U5*x14)*eX17
      have h31 : U1 = u1 := by linear_combination eU1
      have h32 : X19 = x19 := eX19.trans ((congrArg Inv.inv h31).trans ex19.symm)
      have h33 : X20 = 12*U5*x14*x19 := by linear_combination eX20 + (X19)*h30 + (12*U5*x14)*h32
      have h34 : X22 = 3 - 12*U5*x14*x19 := by linear_combination eX22 + eX21 - h33
      have h35 : (0:ℝ) ≤ 885000993680290332681/295147905179352825856 - 12*U5*x14*x19 := by linear_combination G12 - eX47 + h34
      have h36 : x27 = 6*u5*x14 := by linear_combination (ex27b c1) + h12
      have h37 : x29 = 6*u5*x14*x28 := by linear_combination ex29 + (x28)*h36
      have h38 : x30 = 12*u5*x14*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h37
      have h39 : x32 = 12*u5*x14*x28*x31 := by linear_combination ex32 + (x31)*h38
      have h40 : X25 = X24*u1 := by linear_combination eX25 + (X24)*eU1
      have h41 : X27 = X24*u1 := by linear_combination (eX27a c0) + h40
      have h42 : U0 = u0 := by linear_combination eU0
      have h43 : X28 = x28 := eX28.trans ((congrArg Inv.inv h42).trans ex28.symm)
      have h44 : X29 = X24*u1*x28 := by linear_combination eX29 + (X28)*h41 + (X24*u1)*h43
      have h45 : X30 = 2*X24*u1*x28 := by linear_combination eX30 + (X29)*eX17 + (2)*h44
      have h46 : U4 = u4 := by linear_combination eU4
      have h47 : X31 = x31 := eX31.trans ((congrArg Inv.inv h46).trans ex31.symm)
      have h48 : X32 = 2*X24*u1*x28*x31 := by linear_combination eX32 + (X31)*h45 + (2*X24*u1*x28)*h47
      have h50 : (0:ℝ) < 3 - 12*U5*x14*x19 := by linear_combination h35
      have h51 : (0:ℝ) < X22 := by linear_combination h50 - h34
      have h52 : (0:ℝ) < X23 := sqrt_pos' eX23 h51
      have h54 : (0:ℝ) < u1 := by linear_combination h2
      have h55 : (0:ℝ) < u0 := by linear_combination h0
      have h57 : (0:ℝ) < u4 := by linear_combination h6
      have h59 : (0:ℝ) < u3 := by linear_combination h4
      have h60 : (0:ℝ) < x12 := by linear_combination (mul_pos h59 h57) - ex12
      have h61 : (0:ℝ) < x13 := by linear_combination (mul_pos h57 h60) - ex13
      have h63 : (X23)*X24 = 1 := by linear_combination (rcp_rel eX24 h52.ne')
      have h64 : (u4)*x31 = 1 := by linear_combination (rcp_rel ex31 h57.ne')
      have h65 : (u0)*x28 = 1 := by linear_combination (rcp_rel ex28 h55.ne')
      have h66 : (0:ℝ) < u3*u4^(2:ℕ) := by linear_combination h61 + h11
      have h67 : (u3*u4^(2:ℕ))*x14 = 1 := by linear_combination (rcp_rel ex14 h61.ne') + (-x14)*h11
      have h68 : (0:ℝ) ≤ u1*u3*u4^(2:ℕ) - 6*u5 := by linear_combination (mul_nonneg (pow_pos h66 1).le h14) + ((-6*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ)))*h67
      have h69 : (u1)*x19 = 1 := by linear_combination (rcp_rel ex19 h54.ne')
      have h72 : (0:ℝ) < 6*U5 - u1*u3*u4^(2:ℕ) := by linear_combination (mul_pos (pow_pos h66 1) h29) + ((6*U5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ)))*h67
      have h75 : X23^(2:ℕ) = 3 - 12*U5*x14*x19 := by linear_combination (sqrt_rel eX23 h51.le) + h34
      have h77 : (0:ℝ) ≤ 2*u1*u3*u4^(2:ℕ) := by linear_combination 2*(mul_pos (mul_pos h54 h59) (pow_pos h57 2))
      have h78 : (0:ℝ) ≤ 1728*U5*u5^(2:ℕ) - 432*u1*u3*u4^(2:ℕ)*u5^(2:ℕ) + 4*u1^(3:ℕ)*u3^(3:ℕ)*u4^(6:ℕ) := by linear_combination 4*(mul_nonneg (mul_pos (mul_pos (pow_pos h54 2) (pow_pos h59 2)) (pow_pos h57 4)).le h68) + 24*(mul_nonneg (mul_nonneg (mul_pos (mul_pos h54 h59) (pow_pos h57 2)).le h8) h68) + 288*(mul_nonneg (sq_nonneg (u5^(1:ℕ))) h72.le)
      have h79 : (0:ℝ) ≤ 1728*U5*u5^(2:ℕ)*x14 - 432*u1*u5^(2:ℕ) + 4*u1^(3:ℕ)*u3^(2:ℕ)*u4^(4:ℕ) := nonneg_of_mul (pow_pos h66 1) (by linear_combination h78 + (-((1728*U5*u5^(2:ℕ))*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ))))*h67)
      have h80 : (0:ℝ) ≤ 1728*U5*u5^(2:ℕ)*x14*x19 + 4*u1^(2:ℕ)*u3^(2:ℕ)*u4^(4:ℕ) - 432*u5^(2:ℕ) := nonneg_of_mul (pow_pos h54 1) (by linear_combination h79 + (-((1728*U5*u5^(2:ℕ)*x14)*(u1)^(0:ℕ)*(((u1)*x19)^(0:ℕ))))*h69)
      have h81 : (0:ℝ) ≤ -12*X23*u5 + 2*u1*u3*u4^(2:ℕ) := by have := add_root (A := 2*u1*u3*u4^(2:ℕ)) (B := -12*u5) (R := 3 - 12*U5*x14*x19) h75 h77 (by linear_combination h80); linear_combination this
      have h82 : (0:ℝ) ≤ -12*X23*u5*x14 + 2*u1 := nonneg_of_mul (pow_pos h66 1) (by linear_combination h81 + (-((-12*X23*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ))))*h67)
      have h83 : (0:ℝ) ≤ -12*X23*u5*x14*x28 + 2*u1*x28 := nonneg_of_mul (pow_pos h55 1) (by linear_combination h82 + (-((-12*X23*u5*x14 + 2*u1)*(u0)^(0:ℕ)*(((u0)*x28)^(0:ℕ))))*h65)
      have h84 : (0:ℝ) ≤ -12*X23*u5*x14*x28*x31 + 2*u1*x28*x31 := nonneg_of_mul (pow_pos h57 1) (by linear_combination h83 + (-((-12*X23*u5*x14*x28 + 2*u1*x28)*(u4)^(0:ℕ)*(((u4)*x31)^(0:ℕ))))*h64)
      have h85 : (0:ℝ) ≤ 2*X24*u1*x28*x31 - 12*u5*x14*x28*x31 := nonneg_of_mul (pow_pos h52 1) (by linear_combination h84 + (-((2*u1*x28*x31)*(X23)^(0:ℕ)*(((X23)*X24)^(0:ℕ))))*h63)
      have h86 : x32 ≤ X32 := by linear_combination h85 + h39 - h48
      exact h86
  · rcases lt_or_ge x26 x16 with c1 | c1
    · have h4 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
      have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
      have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
      have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
      have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
      have h13 : x16 = -u1 + 6*u5*x14 := by linear_combination ex16 + h12
      have h14 : (0:ℝ) < -u1 + 6*u5*x14 := by linear_combination c1 - ex26 + h13
      have h21 : (0:ℝ) ≤ U5 - u5 := by linear_combination hl
      have h22 : X11 = 6*U5 := by linear_combination eX11 + (U5)*eX10
      have h23 : X12 = u3*u4 := by linear_combination eX12 + (U4)*eU3 + (u3)*eU4
      have h24 : X13 = u3*u4^(2:ℕ) := by linear_combination eX13 + (X12)*eU4 + (u4)*h23
      have h25 : X13 = x13 := by linear_combination h24 - h11
      have h26 : X14 = x14 := eX14.trans ((congrArg Inv.inv h25).trans ex14.symm)
      have h27 : X15 = 6*U5*x14 := by linear_combination eX15 + (X14)*h22 + (6*U5)*h26
      have h28 : X16 = 6*U5*x14 - u1 := by linear_combination eX16 + h27 - eU1
      have h29 : (0:ℝ) ≤ -6*U5*x14 + u1 := by linear_combination c0 - h28 + eX26
      have h36 : (0:ℝ) < u4 := by linear_combination h6
      have h37 : (0:ℝ) < u3 := by linear_combination h4
      have h38 : (0:ℝ) < x12 := by linear_combination (mul_pos h37 h36) - ex12
      have h39 : (0:ℝ) < x13 := by linear_combination (mul_pos h36 h38) - ex13
      have h41 : (0:ℝ) < u3*u4^(2:ℕ) := by linear_combination h39 + h11
      have h42 : (u3*u4^(2:ℕ))*x14 = 1 := by linear_combination (rcp_rel ex14 h39.ne') + (-x14)*h11
      have h43 : (0:ℝ) < -u1*u3*u4^(2:ℕ) + 6*u5 := by linear_combination (mul_pos (pow_pos h41 1) h14) + ((6*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ)))*h42
      have h48 : (0:ℝ) ≤ -6*U5 + u1*u3*u4^(2:ℕ) := by linear_combination (mul_nonneg (pow_pos h41 1).le h29) + ((-6*U5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ)))*h42
      exact (lt_irrefl (0:ℝ) (by linear_combination h43 + 6*h21 + h48)).elim
    · have h0 : (0:ℝ) ≤ -1000000000 + u0 := by linear_combination g0 - ex39
      have h4 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
      have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
      have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
      have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
      have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
      have h21 : (0:ℝ) ≤ U5 - u5 := by linear_combination hl
      have h22 : X11 = 6*U5 := by linear_combination eX11 + (U5)*eX10
      have h23 : X12 = u3*u4 := by linear_combination eX12 + (U4)*eU3 + (u3)*eU4
      have h24 : X13 = u3*u4^(2:ℕ) := by linear_combination eX13 + (X12)*eU4 + (u4)*h23
      have h25 : X13 = x13 := by linear_combination h24 - h11
      have h26 : X14 = x14 := eX14.trans ((congrArg Inv.inv h25).trans ex14.symm)
      have h27 : X15 = 6*U5*x14 := by linear_combination eX15 + (X14)*h22 + (6*U5)*h26
      have h36 : x27 = 6*u5*x14 := by linear_combination (ex27b c1) + h12
      have h37 : x29 = 6*u5*x14*x28 := by linear_combination ex29 + (x28)*h36
      have h38 : x30 = 12*u5*x14*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h37
      have h39 : x32 = 12*u5*x14*x28*x31 := by linear_combination ex32 + (x31)*h38
      have h40 : X27 = 6*U5*x14 := by linear_combination (eX27b c0) + h27
      have h41 : U0 = u0 := by linear_combination eU0
      have h42 : X28 = x28 := eX28.trans ((congrArg Inv.inv h41).trans ex28.symm)
      have h43 : X29 = 6*U5*x14*x28 := by linear_combination eX29 + (X28)*h40 + (6*U5*x14)*h42
      have h44 : X30 = 12*U5*x14*x28 := by linear_combination eX30 + (X29)*eX17 + (2)*h43
      have h45 : U4 = u4 := by linear_combination eU4
      have h46 : X31 = x31 := eX31.trans ((congrArg Inv.inv h45).trans ex31.symm)
      have h47 : X32 = 12*U5*x14*x28*x31 := by linear_combination eX32 + (X31)*h44 + (12*U5*x14*x28)*h46
      have h48 : (0:ℝ) < u4 := by linear_combination h6
      have h49 : (0:ℝ) < u3 := by linear_combination h4
      have h50 : (0:ℝ) < x12 := by linear_combination (mul_pos h49 h48) - ex12
      have h51 : (0:ℝ) < x13 := by linear_combination (mul_pos h48 h50) - ex13
      have h53 : (0:ℝ) < u0 := by linear_combination h0
      have h56 : (u4)*x31 = 1 := by linear_combination (rcp_rel ex31 h48.ne')
      have h57 : (u0)*x28 = 1 := by linear_combination (rcp_rel ex28 h53.ne')
      have h58 : (0:ℝ) < u3*u4^(2:ℕ) := by linear_combination h51 + h11
      have h59 : (u3*u4^(2:ℕ))*x14 = 1 := by linear_combination (rcp_rel ex14 h51.ne') + (-x14)*h11
      have h60 : (0:ℝ) ≤ 12*U5 - 12*u5 := by linear_combination 12*h21
      have h61 : (0:ℝ) ≤ 12*U5*x14 - 12*u5*x14 := nonneg_of_mul (pow_pos h58 1) (by linear_combination h60 + (-((12*U5 - 12*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ))))*h59)
      have h62 : (0:ℝ) ≤ 12*U5*x14*x28 - 12*u5*x14*x28 := nonneg_of_mul (pow_pos h53 1) (by linear_combination h61 + (-((12*U5*x14 - 12*u5*x14)*(u0)^(0:ℕ)*(((u0)*x28)^(0:ℕ))))*h57)
      have h63 : (0:ℝ) ≤ 12*U5*x14*x28*x31 - 12*u5*x14*x28*x31 := nonneg_of_mul (pow_pos h48 1) (by linear_combination h62 + (-((12*U5*x14*x28 - 12*u5*x14*x28)*(u4)^(0:ℕ)*(((u4)*x31)^(0:ℕ))))*h56)
      have h64 : x32 ≤ X32 := by linear_combination h63 + h39 - h47
      exact h64

/-- curvature with the couple -/
def Fact5 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 5 → u' i = u i) → u 5 ≤ u' 5 → (n 0) ≤ (n' 0)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact5 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact5
  intro hs hu le
  exact core5 (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 39) (g.valR s u 41) (g.valR s u 45) (g.valR s u 47) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (g.valR s' u' 47) (Graph.row wf s u 0 10 (.lit 0x4018000000000000 (6) 1) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 2 12 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 3 13 (.bin .mul 8 12) rfl rfl) (Graph.row wf s u 4 14 (.una .rcp 13) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 11 14) rfl rfl) (Graph.row wf s u 6 16 (.bin .sub 15 5) rfl rfl) (Graph.row wf s u 7 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 15 17) rfl rfl) (Graph.row wf s u 9 19 (.una .rcp 5) rfl rfl) (Graph.row wf s u 10 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 11 21 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 12 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 13 23 (.una .sqrt 22) rfl rfl) (Graph.row wf s u 14 24 (.una .rcp 23) rfl rfl) (Graph.row wf s u 15 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s u 16 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 18 28 (.una .rcp 4) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 20 30 (.bin .mul 17 29) rfl rfl) (Graph.row wf s u 21 31 (.una .rcp 8) rfl rfl) (Graph.row wf s u 22 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 29 39 (.lit 0x41cdcd6500000000 (1000000000) 1) rfl rfl) (Graph.row wf s u 31 41 (.lit 0x412e848000000000 (1000000) 1) rfl rfl) (Graph.row wf s u 35 45 (.lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976) rfl rfl) (Graph.row wf s u 37 47 (.lit 0x3f589374bc6a7efa (3458764513820541) 2305843009213693952) rfl rfl) (h.get 0 ⟨.ge, 4, 39⟩ rfl) (h.get 2 ⟨.ge, 5, 41⟩ rfl) (h.get 6 ⟨.ge, 7, 45⟩ rfl) (h.get 8 ⟨.ge, 8, 45⟩ rfl) (h.get 10 ⟨.ge, 9, 26⟩ rfl) (h.get 12 ⟨.ge, 22, 47⟩ rfl) ((Graph.input wf s' u' 0 4 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 4 rfl rfl).symm)) ((Graph.input wf s' u' 1 5 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 5 rfl rfl).symm)) ((Graph.input wf s' u' 3 7 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 7 rfl rfl).symm)) ((Graph.input wf s' u' 4 8 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 8 rfl rfl).symm)) (Graph.row wf s' u' 0 10 (.lit 0x4018000000000000 (6) 1) rfl rfl) (Graph.row wf s' u' 1 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s' u' 2 12 (.bin .mul 7 8) rfl rfl) (Graph.row wf s' u' 3 13 (.bin .mul 8 12) rfl rfl) (Graph.row wf s' u' 4 14 (.una .rcp 13) rfl rfl) (Graph.row wf s' u' 5 15 (.bin .mul 11 14) rfl rfl) (Graph.row wf s' u' 6 16 (.bin .sub 15 5) rfl rfl) (Graph.row wf s' u' 7 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 8 18 (.bin .mul 15 17) rfl rfl) (Graph.row wf s' u' 9 19 (.una .rcp 5) rfl rfl) (Graph.row wf s' u' 10 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s' u' 11 21 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s' u' 12 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s' u' 13 23 (.una .sqrt 22) rfl rfl) (Graph.row wf s' u' 14 24 (.una .rcp 23) rfl rfl) (Graph.row wf s' u' 15 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s' u' 16 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s' u' 17 27 (.ite .gt 16 26 25 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s' u' 17 27 (.ite .gt 16 26 25 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s' u' 18 28 (.una .rcp 4) rfl rfl) (Graph.row wf s' u' 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s' u' 20 30 (.bin .mul 17 29) rfl rfl) (Graph.row wf s' u' 21 31 (.una .rcp 8) rfl rfl) (Graph.row wf s' u' 22 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s' u' 37 47 (.lit 0x3f589374bc6a7efa (3458764513820541) 2305843009213693952) rfl rfl) (h'.get 12 ⟨.ge, 22, 47⟩ rfl) ((Graph.input wf s u 5 9 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 5 9 rfl rfl).symm))

theorem core6 (u0 u1 u3 u4 u5 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x39 x41 x45 x47 U0 U1 U3 U4 U5 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 X30 X31 X32 X39 : ℝ)
    (ex10 : x10 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (u5 * x10))
    (ex12 : x12 = (u3 * u4))
    (ex13 : x13 = (u4 * x12))
    (ex14 : x14 = x13⁻¹)
    (ex15 : x15 = (x11 * x14))
    (ex16 : x16 = (x15 - u1))
    (ex17 : x17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x15 * x17))
    (ex19 : x19 = u1⁻¹)
    (ex20 : x20 = (x18 * x19))
    (ex21 : x21 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex22 : x22 = (x21 - x20))
    (ex23 : x23 = √x22)
    (ex24 : x24 = x23⁻¹)
    (ex25 : x25 = (u1 * x24))
    (ex26 : x26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27a : x26 < x16 → x27 = x25)
    (ex27b : x16 ≤ x26 → x27 = x15)
    (ex28 : x28 = u0⁻¹)
    (ex29 : x29 = (x27 * x28))
    (ex30 : x30 = (x17 * x29))
    (ex31 : x31 = u4⁻¹)
    (ex32 : x32 = (x30 * x31))
    (ex39 : x39 = ((1000000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex41 : x41 = ((1000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = ((1152921504606847:ℤ):ℝ)/((1152921504606846976:ℕ):ℝ))
    (ex47 : x47 = ((3458764513820541:ℤ):ℝ)/((2305843009213693952:ℕ):ℝ))
    (g0 : x39 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x41 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x45 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x45 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x26 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g12 : x47 ≤ x22 + ((884361:ℕ):ℝ)/2^68)
    (eU1 : U1 = u1)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eU5 : U5 = u5)
    (eX10 : X10 = ((6:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX11 : X11 = (U5 * X10))
    (eX12 : X12 = (U3 * U4))
    (eX13 : X13 = (U4 * X12))
    (eX14 : X14 = X13⁻¹)
    (eX15 : X15 = (X11 * X14))
    (eX16 : X16 = (X15 - U1))
    (eX17 : X17 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX18 : X18 = (X15 * X17))
    (eX19 : X19 = U1⁻¹)
    (eX20 : X20 = (X18 * X19))
    (eX21 : X21 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX22 : X22 = (X21 - X20))
    (eX23 : X23 = √X22)
    (eX24 : X24 = X23⁻¹)
    (eX25 : X25 = (U1 * X24))
    (eX26 : X26 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX27a : X26 < X16 → X27 = X25)
    (eX27b : X16 ≤ X26 → X27 = X15)
    (eX28 : X28 = U0⁻¹)
    (eX29 : X29 = (X27 * X28))
    (eX30 : X30 = (X17 * X29))
    (eX31 : X31 = U4⁻¹)
    (eX32 : X32 = (X30 * X31))
    (eX39 : X39 = ((1000000000:ℤ):ℝ)/((1:ℕ):ℝ))
    (G0 : X39 ≤ U0 + ((0:ℕ):ℝ)/2^0)
    (hl : u0 ≤ U0)
    : X32 ≤ x32 := by
  rcases lt_or_ge X26 X16 with c0 | c0
  · rcases lt_or_ge x26 x16 with c1 | c1
    · have h0 : (0:ℝ) ≤ -1000000000 + u0 := by linear_combination g0 - ex39
      have h2 : (0:ℝ) ≤ -1000000 + u1 := by linear_combination g2 - ex41
      have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
      have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
      have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
      have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
      have h15 : x18 = 12*u5*x14 := by linear_combination ex18 + (x17)*h12 + (6*u5*x14)*ex17
      have h16 : x20 = 12*u5*x14*x19 := by linear_combination ex20 + (x19)*h15
      have h17 : x22 = 3 - 12*u5*x14*x19 := by linear_combination ex22 + ex21 - h16
      have h18 : (0:ℝ) ≤ 885000993680290332681/295147905179352825856 - 12*u5*x14*x19 := by linear_combination g12 - ex47 + h17
      have h19 : (0:ℝ) ≤ -1000000000 + U0 := by linear_combination G0 - eX39
      have h21 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
      have h22 : X11 = 6*u5 := by linear_combination eX11 + (X10)*eU5 + (u5)*eX10
      have h23 : X12 = u3*u4 := by linear_combination eX12 + (U4)*eU3 + (u3)*eU4
      have h24 : X13 = u3*u4^(2:ℕ) := by linear_combination eX13 + (X12)*eU4 + (u4)*h23
      have h25 : X13 = x13 := by linear_combination h24 - h11
      have h26 : X14 = x14 := eX14.trans ((congrArg Inv.inv h25).trans ex14.symm)
      have h27 : X15 = 6*u5*x14 := by linear_combination eX15 + (X14)*h22 + (6*u5)*h26
      have h29 : X18 = 12*u5*x14 := by linear_combination eX18 + (X17)*h27 + (6*u5*x14)*eX17
      have h30 : U1 = u1 := by linear_combination eU1
      have h31 : X19 = x19 := eX19.trans ((congrArg Inv.inv h30).trans ex19.symm)
      have h32 : X20 = 12*u5*x14*x19 := by linear_combination eX20 + (X19)*h29 + (12*u5*x14)*h31
      have h33 : X22 = 3 - 12*u5*x14*x19 := by linear_combination eX22 + eX21 - h32
      have h34 : X25 = X24*u1 := by linear_combination eX25 + (X24)*eU1
      have h35 : X27 = X24*u1 := by linear_combination (eX27a c0) + h34
      have h36 : X29 = X24*X28*u1 := by linear_combination eX29 + (X28)*h35
      have h37 : X30 = 2*X24*X28*u1 := by linear_combination eX30 + (X29)*eX17 + (2)*h36
      have h38 : X32 = 2*X24*X28*X31*u1 := by linear_combination eX32 + (X31)*h37
      have h39 : x22 = X22 := by linear_combination h17 - h33
      have h40 : x23 = X23 := ex23.trans ((congrArg Real.sqrt h39).trans eX23.symm)
      have h41 : x24 = X24 := ex24.trans ((congrArg Inv.inv h40).trans eX24.symm)
      have h42 : x25 = X24*u1 := by linear_combination ex25 + (u1)*h41
      have h43 : x27 = X24*u1 := by linear_combination (ex27a c1) + h42
      have h44 : x29 = X24*u1*x28 := by linear_combination ex29 + (x28)*h43
      have h45 : x30 = 2*X24*u1*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h44
      have h46 : u4 = U4 := by linear_combination -eU4
      have h47 : x31 = X31 := ex31.trans ((congrArg Inv.inv h46).trans eX31.symm)
      have h48 : x32 = 2*X24*X31*u1*x28 := by linear_combination ex32 + (x31)*h45 + (2*X24*u1*x28)*h47
      have h50 : (0:ℝ) < 3 - 12*u5*x14*x19 := by linear_combination h18
      have h51 : (0:ℝ) < X22 := by linear_combination h50 - h33
      have h52 : (0:ℝ) < X23 := sqrt_pos' eX23 h51
      have h54 : (0:ℝ) < u4 := by linear_combination h6
      have h55 : (0:ℝ) < U4 := by linear_combination h54 - eU4
      have h57 : (0:ℝ) < u1 := by linear_combination h2
      have h58 : (0:ℝ) < u0 := by linear_combination h0
      have h60 : (0:ℝ) < U0 := by linear_combination h19
      have h62 : (u4)*X31 = 1 := by linear_combination (rcp_rel eX31 h55.ne') + (-X31)*eU4
      have h63 : (U0)*X28 = 1 := by linear_combination (rcp_rel eX28 h60.ne')
      have h64 : (X23)*X24 = 1 := by linear_combination (rcp_rel eX24 h52.ne')
      have h65 : (u0)*x28 = 1 := by linear_combination (rcp_rel ex28 h58.ne')
      have h66 : (0:ℝ) ≤ 2*U0 - 2*u0 := by linear_combination 2*h21
      have h67 : (0:ℝ) ≤ 2*U0*u1 - 2*u0*u1 := by linear_combination (mul_nonneg h57.le h66)
      have h68 : (0:ℝ) ≤ 2*U0*u1*x28 - 2*u1 := nonneg_of_mul (pow_pos h58 1) (by linear_combination h67 + (-((2*U0*u1)*(u0)^(0:ℕ)*(((u0)*x28)^(0:ℕ))))*h65)
      have h69 : (0:ℝ) ≤ 2*U0*X24*u1*x28 - 2*X24*u1 := nonneg_of_mul (pow_pos h52 1) (by linear_combination h68 + (-((2*U0*u1*x28 - 2*u1)*(X23)^(0:ℕ)*(((X23)*X24)^(0:ℕ))))*h64)
      have h70 : (0:ℝ) ≤ -2*X24*X28*u1 + 2*X24*u1*x28 := nonneg_of_mul (pow_pos h60 1) (by linear_combination h69 + (-((-2*X24*u1)*(U0)^(0:ℕ)*(((U0)*X28)^(0:ℕ))))*h63)
      have h71 : (0:ℝ) ≤ -2*X24*X28*X31*u1 + 2*X24*X31*u1*x28 := nonneg_of_mul (pow_pos h54 1) (by linear_combination h70 + (-((-2*X24*X28*u1 + 2*X24*u1*x28)*(u4)^(0:ℕ)*(((u4)*X31)^(0:ℕ))))*h62)
      have h72 : X32 ≤ x32 := by linear_combination h71 + h38 - h48
      exact h72
    · have h4 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
      have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
      have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
      have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
      have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
      have h13 : x16 = -u1 + 6*u5*x14 := by linear_combination ex16 + h12
      have h14 : (0:ℝ) ≤ u1 - 6*u5*x14 := by linear_combination c1 - h13 + ex26
      have h19 : (0:ℝ) < u4 := by linear_combination h6
      have h20 : (0:ℝ) < u3 := by linear_combination h4
      have h21 : (0:ℝ) < x12 := by linear_combination (mul_pos h20 h19) - ex12
      have h22 : (0:ℝ) < x13 := by linear_combination (mul_pos h19 h21) - ex13
      have h24 : (0:ℝ) < u3*u4^(2:ℕ) := by linear_combination h22 + h11
      have h25 : (u3*u4^(2:ℕ))*x14 = 1 := by linear_combination (rcp_rel ex14 h22.ne') + (-x14)*h11
      have h26 : (0:ℝ) ≤ u1*u3*u4^(2:ℕ) - 6*u5 := by linear_combination (mul_nonneg (pow_pos h24 1).le h14) + ((-6*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ)))*h25
      have h34 : X11 = 6*u5 := by linear_combination eX11 + (X10)*eU5 + (u5)*eX10
      have h35 : X12 = u3*u4 := by linear_combination eX12 + (U4)*eU3 + (u3)*eU4
      have h36 : X13 = u3*u4^(2:ℕ) := by linear_combination eX13 + (X12)*eU4 + (u4)*h35
      have h37 : X13 = x13 := by linear_combination h36 - h11
      have h38 : X14 = x14 := eX14.trans ((congrArg Inv.inv h37).trans ex14.symm)
      have h39 : X15 = 6*u5*x14 := by linear_combination eX15 + (X14)*h34 + (6*u5)*h38
      have h40 : X16 = -u1 + 6*u5*x14 := by linear_combination eX16 + h39 - eU1
      have h41 : (0:ℝ) < -u1 + 6*u5*x14 := by linear_combination c0 - eX26 + h40
      have h47 : (0:ℝ) < -u1*u3*u4^(2:ℕ) + 6*u5 := by linear_combination (mul_pos (pow_pos h24 1) h41) + ((6*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ)))*h25
      exact (lt_irrefl (0:ℝ) (by linear_combination h26 + h47)).elim
  · rcases lt_or_ge x26 x16 with c1 | c1
    · have h4 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
      have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
      have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
      have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
      have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
      have h13 : x16 = -u1 + 6*u5*x14 := by linear_combination ex16 + h12
      have h14 : (0:ℝ) < -u1 + 6*u5*x14 := by linear_combination c1 - ex26 + h13
      have h22 : X11 = 6*u5 := by linear_combination eX11 + (X10)*eU5 + (u5)*eX10
      have h23 : X12 = u3*u4 := by linear_combination eX12 + (U4)*eU3 + (u3)*eU4
      have h24 : X13 = u3*u4^(2:ℕ) := by linear_combination eX13 + (X12)*eU4 + (u4)*h23
      have h25 : X13 = x13 := by linear_combination h24 - h11
      have h26 : X14 = x14 := eX14.trans ((congrArg Inv.inv h25).trans ex14.symm)
      have h27 : X15 = 6*u5*x14 := by linear_combination eX15 + (X14)*h22 + (6*u5)*h26
      have h28 : X16 = -u1 + 6*u5*x14 := by linear_combination eX16 + h27 - eU1
      have h29 : (0:ℝ) ≤ u1 - 6*u5*x14 := by linear_combination c0 - h28 + eX26
      have h36 : (0:ℝ) < u4 := by linear_combination h6
      have h37 : (0:ℝ) < u3 := by linear_combination h4
      have h38 : (0:ℝ) < x12 := by linear_combination (mul_pos h37 h36) - ex12
      have h39 : (0:ℝ) < x13 := by linear_combination (mul_pos h36 h38) - ex13
      have h40 : (0:ℝ) < u3*u4^(2:ℕ) := by linear_combination h39 + h11
      have h41 : (u3*u4^(2:ℕ))*x14 = 1 := by linear_combination (rcp_rel ex14 h39.ne') + (-x14)*h11
      have h42 : (0:ℝ) < -u1*u3*u4^(2:ℕ) + 6*u5 := by linear_combination (mul_pos (pow_pos h40 1) h14) + ((6*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ)))*h41
      have h47 : (0:ℝ) ≤ u1*u3*u4^(2:ℕ) - 6*u5 := by linear_combination (mul_nonneg (pow_pos h40 1).le h29) + ((-6*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ)))*h41
      exact (lt_irrefl (0:ℝ) (by linear_combination h42 + h47)).elim
    · have h0 : (0:ℝ) ≤ -1000000000 + u0 := by linear_combination g0 - ex39
      have h4 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u3 := by linear_combination g6 - ex45
      have h6 : (0:ℝ) ≤ -1152921504606847/1152921504606846976 + u4 := by linear_combination g8 - ex45
      have h8 : (0:ℝ) ≤ u5 := by linear_combination g10 - ex26
      have h10 : x11 = 6*u5 := by linear_combination ex11 + (u5)*ex10
      have h11 : x13 = u3*u4^(2:ℕ) := by linear_combination ex13 + (u4)*ex12
      have h12 : x15 = 6*u5*x14 := by linear_combination ex15 + (x14)*h10
      have h19 : (0:ℝ) ≤ -1000000000 + U0 := by linear_combination G0 - eX39
      have h21 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
      have h22 : X11 = 6*u5 := by linear_combination eX11 + (X10)*eU5 + (u5)*eX10
      have h23 : X12 = u3*u4 := by linear_combination eX12 + (U4)*eU3 + (u3)*eU4
      have h24 : X13 = u3*u4^(2:ℕ) := by linear_combination eX13 + (X12)*eU4 + (u4)*h23
      have h25 : X13 = x13 := by linear_combination h24 - h11
      have h26 : X14 = x14 := eX14.trans ((congrArg Inv.inv h25).trans ex14.symm)
      have h27 : X15 = 6*u5*x14 := by linear_combination eX15 + (X14)*h22 + (6*u5)*h26
      have h34 : X27 = 6*u5*x14 := by linear_combination (eX27b c0) + h27
      have h35 : X29 = 6*X28*u5*x14 := by linear_combination eX29 + (X28)*h34
      have h36 : X30 = 12*X28*u5*x14 := by linear_combination eX30 + (X29)*eX17 + (2)*h35
      have h37 : X32 = 12*X28*X31*u5*x14 := by linear_combination eX32 + (X31)*h36
      have h38 : x27 = 6*u5*x14 := by linear_combination (ex27b c1) + h12
      have h39 : x29 = 6*u5*x14*x28 := by linear_combination ex29 + (x28)*h38
      have h40 : x30 = 12*u5*x14*x28 := by linear_combination ex30 + (x29)*ex17 + (2)*h39
      have h41 : u4 = U4 := by linear_combination -eU4
      have h42 : x31 = X31 := ex31.trans ((congrArg Inv.inv h41).trans eX31.symm)
      have h43 : x32 = 12*X31*u5*x14*x28 := by linear_combination ex32 + (x31)*h40 + (12*u5*x14*x28)*h42
      have h44 : (0:ℝ) < u4 := by linear_combination h6
      have h45 : (0:ℝ) < U4 := by linear_combination h44 - eU4
      have h47 : (0:ℝ) < u3 := by linear_combination h4
      have h48 : (0:ℝ) < x12 := by linear_combination (mul_pos h47 h44) - ex12
      have h49 : (0:ℝ) < x13 := by linear_combination (mul_pos h44 h48) - ex13
      have h51 : (0:ℝ) < u0 := by linear_combination h0
      have h53 : (0:ℝ) < U0 := by linear_combination h19
      have h55 : (u4)*X31 = 1 := by linear_combination (rcp_rel eX31 h45.ne') + (-X31)*eU4
      have h56 : (U0)*X28 = 1 := by linear_combination (rcp_rel eX28 h53.ne')
      have h57 : (u0)*x28 = 1 := by linear_combination (rcp_rel ex28 h51.ne')
      have h58 : (0:ℝ) < u3*u4^(2:ℕ) := by linear_combination h49 + h11
      have h59 : (u3*u4^(2:ℕ))*x14 = 1 := by linear_combination (rcp_rel ex14 h49.ne') + (-x14)*h11
      have h60 : (0:ℝ) ≤ 12*U0 - 12*u0 := by linear_combination 12*h21
      have h61 : (0:ℝ) ≤ 12*U0*u5 - 12*u0*u5 := by linear_combination (mul_nonneg h8 h60)
      have h62 : (0:ℝ) ≤ 12*U0*u5*x14 - 12*u0*u5*x14 := nonneg_of_mul (pow_pos h58 1) (by linear_combination h61 + (-((12*U0*u5 - 12*u0*u5)*(u3*u4^(2:ℕ))^(0:ℕ)*(((u3*u4^(2:ℕ))*x14)^(0:ℕ))))*h59)
      have h63 : (0:ℝ) ≤ 12*U0*u5*x14*x28 - 12*u5*x14 := nonneg_of_mul (pow_pos h51 1) (by linear_combination h62 + (-((12*U0*u5*x14)*(u0)^(0:ℕ)*(((u0)*x28)^(0:ℕ))))*h57)
      have h64 : (0:ℝ) ≤ -12*X28*u5*x14 + 12*u5*x14*x28 := nonneg_of_mul (pow_pos h53 1) (by linear_combination h63 + (-((-12*u5*x14)*(U0)^(0:ℕ)*(((U0)*X28)^(0:ℕ))))*h56)
      have h65 : (0:ℝ) ≤ -12*X28*X31*u5*x14 + 12*X31*u5*x14*x28 := nonneg_of_mul (pow_pos h44 1) (by linear_combination h64 + (-((-12*X28*u5*x14 + 12*u5*x14*x28)*(u4)^(0:ℕ)*(((u4)*X31)^(0:ℕ))))*h55)
      have h66 : X32 ≤ x32 := by linear_combination h65 + h37 - h43
      exact h66

/-- curvature with the modulus -/
def Fact6 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n' 0) ≤ (n 0)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact6 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact6
  intro hs hu le
  exact core6 (g.valR s u 4) (g.valR s u 5) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 39) (g.valR s u 41) (g.valR s u 45) (g.valR s u 47) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (g.valR s' u' 39) (Graph.row wf s u 0 10 (.lit 0x4018000000000000 (6) 1) rfl rfl) (Graph.row wf s u 1 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s u 2 12 (.bin .mul 7 8) rfl rfl) (Graph.row wf s u 3 13 (.bin .mul 8 12) rfl rfl) (Graph.row wf s u 4 14 (.una .rcp 13) rfl rfl) (Graph.row wf s u 5 15 (.bin .mul 11 14) rfl rfl) (Graph.row wf s u 6 16 (.bin .sub 15 5) rfl rfl) (Graph.row wf s u 7 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 8 18 (.bin .mul 15 17) rfl rfl) (Graph.row wf s u 9 19 (.una .rcp 5) rfl rfl) (Graph.row wf s u 10 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s u 11 21 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s u 12 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s u 13 23 (.una .sqrt 22) rfl rfl) (Graph.row wf s u 14 24 (.una .rcp 23) rfl rfl) (Graph.row wf s u 15 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s u 16 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s u 17 27 (.ite .gt 16 26 25 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 18 28 (.una .rcp 4) rfl rfl) (Graph.row wf s u 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s u 20 30 (.bin .mul 17 29) rfl rfl) (Graph.row wf s u 21 31 (.una .rcp 8) rfl rfl) (Graph.row wf s u 22 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s u 29 39 (.lit 0x41cdcd6500000000 (1000000000) 1) rfl rfl) (Graph.row wf s u 31 41 (.lit 0x412e848000000000 (1000000) 1) rfl rfl) (Graph.row wf s u 35 45 (.lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976) rfl rfl) (Graph.row wf s u 37 47 (.lit 0x3f589374bc6a7efa (3458764513820541) 2305843009213693952) rfl rfl) (h.get 0 ⟨.ge, 4, 39⟩ rfl) (h.get 2 ⟨.ge, 5, 41⟩ rfl) (h.get 6 ⟨.ge, 7, 45⟩ rfl) (h.get 8 ⟨.ge, 8, 45⟩ rfl) (h.get 10 ⟨.ge, 9, 26⟩ rfl) (h.get 12 ⟨.ge, 22, 47⟩ rfl) ((Graph.input wf s' u' 1 5 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 5 rfl rfl).symm)) ((Graph.input wf s' u' 3 7 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 7 rfl rfl).symm)) ((Graph.input wf s' u' 4 8 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 8 rfl rfl).symm)) ((Graph.input wf s' u' 5 9 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 9 rfl rfl).symm)) (Graph.row wf s' u' 0 10 (.lit 0x4018000000000000 (6) 1) rfl rfl) (Graph.row wf s' u' 1 11 (.bin .mul 9 10) rfl rfl) (Graph.row wf s' u' 2 12 (.bin .mul 7 8) rfl rfl) (Graph.row wf s' u' 3 13 (.bin .mul 8 12) rfl rfl) (Graph.row wf s' u' 4 14 (.una .rcp 13) rfl rfl) (Graph.row wf s' u' 5 15 (.bin .mul 11 14) rfl rfl) (Graph.row wf s' u' 6 16 (.bin .sub 15 5) rfl rfl) (Graph.row wf s' u' 7 17 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 8 18 (.bin .mul 15 17) rfl rfl) (Graph.row wf s' u' 9 19 (.una .rcp 5) rfl rfl) (Graph.row wf s' u' 10 20 (.bin .mul 18 19) rfl rfl) (Graph.row wf s' u' 11 21 (.lit 0x4008000000000000 (3) 1) rfl rfl) (Graph.row wf s' u' 12 22 (.bin .sub 21 20) rfl rfl) (Graph.row wf s' u' 13 23 (.una .sqrt 22) rfl rfl) (Graph.row wf s' u' 14 24 (.una .rcp 23) rfl rfl) (Graph.row wf s' u' 15 25 (.bin .mul 5 24) rfl rfl) (Graph.row wf s' u' 16 26 (.lit 0x0000000000000000 (0) 1) rfl rfl) (fun h => ite_yes (Graph.row wf s' u' 17 27 (.ite .gt 16 26 25 15) rfl rfl) h) (fun h => ite_no (Graph.row wf s' u' 17 27 (.ite .gt 16 26 25 15) rfl rfl) (not_lt.2 h)) (Graph.row wf s' u' 18 28 (.una .rcp 4) rfl rfl) (Graph.row wf s' u' 19 29 (.bin .mul 27 28) rfl rfl) (Graph.row wf s' u' 20 30 (.bin .mul 17 29) rfl rfl) (Graph.row wf s' u' 21 31 (.una .rcp 8) rfl rfl) (Graph.row wf s' u' 22 32 (.bin .mul 30 31) rfl rfl) (Graph.row wf s' u' 29 39 (.lit 0x41cdcd6500000000 (1000000000) 1) rfl rfl) (h'.get 0 ⟨.ge, 4, 39⟩ rfl) ((Graph.input wf s u 0 4 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 4 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact5 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact6 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fun _ _ h' => fact5 h h', fun _ _ h' => fact6 h h'⟩

def gPlan : Near.Plan := (.leaf [.fwd 10 38, .test 12, .back 22, .back 20, .back 18, .fwd 16 1, .fwd 20 1, .fwd 22 4, .fwd 27 1, .fwd 29 2, .fwd 32 2, .fwd 35 2])
def gStep : StepCert := ⟨100, gPlan, [(0, 252295, 39), (1, 19713, 32), (2, 788717, 35), (3, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 884361, 68)], [(17, 686299, 36), (28, 686299, 36)], false⟩
def gRun : RunCert := ⟨100, 1000, [0, 1, 2, 3], false, [⟨[], [], gPlan, [581752160721177467823504, 5818248372476558968599647, 29098509515030637746645568, 0], [(0, [581752160721177467823504, 5818248372476558968599647, 29098509515030637746645568, 0], [[], [], [], []])]⟩], [(0, 252295, 39), (1, 19713, 32), (2, 788717, 35), (3, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 884361, 68)], [(17, 686299, 36), (28, 686299, 36)], false⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (884361, 68)], [(252295, 39), (19713, 32), (788717, 35), (0, 0)], [(17, 686299, 36), (28, 686299, 36)], 1000, [(252295, 39), (19713, 32), (788717, 35), (0, 0)], [(17, 686299, 36), (28, 686299, 36)]⟩

theorem accepted : check g K c = true := by decide +kernel

theorem ranged : g.ranged = true := by decide +kernel

theorem oneStep : stepOk g gStep = true := by decide +kernel

theorem oneStepFits : bounds.fitsStep g gStep = true := by decide +kernel

theorem allSteps : runOk g gRun = true := by decide +kernel

theorem allStepsFits : bounds.fitsRun g gRun = true := by decide +kernel

theorem law : Verified K g Facts bounds :=
  verified (P := Facts) (n := bounds) accepted wf ranged facts oneStep oneStepFits allSteps allStepsFits

#print axioms law
#eval IO.println K.text

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open LeapLib.Law.KernelIR
def stepSource : Source := ⟨4, 5, 1, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .act 0,
    .lit 0x4018000000000000 (6) 1,
    .bin .mul 5 6,
    .bin .mul 3 4,
    .bin .mul 4 8,
    .una .rcp 9,
    .bin .mul 7 10,
    .bin .sub 11 1,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 11 13,
    .una .rcp 1,
    .bin .mul 14 15,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 17 16,
    .una .sqrt 18,
    .una .rcp 19,
    .bin .mul 1 20,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 12 22 21 11,
    .una .rcp 0,
    .bin .mul 23 24,
    .bin .mul 13 25,
    .una .rcp 4,
    .bin .mul 26 27,
    .bin .mul 2 28,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 29 30,
    .bin .mul 2 31,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 12 22 33 22,
    .lit 0x41cdcd6500000000 (1000000000) 1,
    .lit 0x426d1a94a2000000 (1000000000000) 1,
    .lit 0x412e848000000000 (1000000) 1,
    .lit 0x4202a05f20000000 (10000000000) 1,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488,
    .lit 0x4024000000000000 (10) 1,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x416312d000000000 (10000000) 1,
    .lit 0x3f589374bc6a7efa (3458764513820541) 2305843009213693952],
  [28, 29, 32, 34], [⟨.ge, 0, 35⟩, ⟨.le, 0, 36⟩, ⟨.ge, 1, 37⟩, ⟨.le, 1, 38⟩, ⟨.ge, 2, 39⟩, ⟨.le, 2, 40⟩, ⟨.ge, 3, 41⟩, ⟨.le, 3, 33⟩, ⟨.ge, 4, 41⟩, ⟨.le, 4, 33⟩, ⟨.ge, 5, 22⟩, ⟨.le, 5, 42⟩, ⟨.ge, 18, 43⟩]⟩
def stepIds : List Nat := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
