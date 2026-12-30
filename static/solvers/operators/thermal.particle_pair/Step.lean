import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨1, 6, [
    .una .rcp 2,
    .bin .mul 1 7,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 9 8,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 10 11,
    .bin .mul 12 12,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 14 8,
    .bin .max 15 11,
    .bin .mul 16 16,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 17 18,
    .bin .sub 13 19,
    .lit 0x3fe8000000000000 (3) 4,
    .bin .mul 20 21,
    .bin .mul 2 2,
    .bin .mul 23 23,
    .lit 0x400921fb54442d18 (3141592653589793) 1000000000000000,
    .bin .mul 24 25,
    .una .rcp 26,
    .bin .mul 22 27,
    .bin .mul 5 9,
    .bin .mul 6 29,
    .bin .add 5 6,
    .una .rcp 31,
    .bin .mul 30 32,
    .bin .mul 9 33,
    .bin .mul 3 34,
    .bin .mul 4 35,
    .bin .mul 1 36,
    .bin .max 28 11,
    .bin .mul 37 38,
    .bin .mul 1 1,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .mul 2 41,
    .bin .mul 42 42,
    .bin .add 40 43,
    .una .rcp 44,
    .bin .mul 39 45,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 2 9,
    .bin .sub 1 49],
  [46], [⟨.ge, 1, 47⟩, ⟨.le, 1, 9⟩, ⟨.ge, 2, 47⟩, ⟨.le, 2, 14⟩, ⟨.ge, 3, 48⟩, ⟨.le, 3, 9⟩, ⟨.ge, 4, 48⟩, ⟨.le, 4, 9⟩, ⟨.ge, 5, 48⟩, ⟨.le, 5, 18⟩, ⟨.ge, 6, 48⟩, ⟨.le, 6, 18⟩, ⟨.le, 50, 11⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 79, 140, 30, [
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
    .ldF 139 7 0,
    .cvta 10 2,
    .madw 12 1 48 10,
    .ldF 5 12 0,
    .ldF 6 12 8,
    .ldF 7 12 16,
    .ldF 8 12 24,
    .ldF 9 12 32,
    .ldF 10 12 40,
    .una .rcp 11 6,
    .bin .mul 13 5 11,
    .immF 127 4611686018427387904,
    .bin .sub 16 127 13,
    .immF 137 0,
    .bin .max 19 16 137,
    .bin .mul 22 19 19,
    .immF 119 4607182418800017408,
    .bin .sub 25 119 13,
    .bin .max 28 25 137,
    .bin .mul 31 28 28,
    .immF 135 4616189618054758400,
    .bin .mul 34 31 135,
    .bin .sub 37 22 34,
    .immF 42 4604930618986332160,
    .bin .mul 40 37 42,
    .bin .mul 43 6 6,
    .bin .mul 46 43 43,
    .immF 51 4614256656552045848,
    .bin .mul 49 46 51,
    .una .rcp 52 49,
    .bin .mul 54 40 52,
    .bin .mul 57 9 127,
    .bin .mul 60 10 57,
    .bin .add 63 9 10,
    .una .rcp 66 63,
    .bin .mul 68 60 66,
    .bin .mul 71 127 68,
    .bin .mul 74 7 71,
    .bin .mul 77 8 74,
    .bin .mul 80 5 77,
    .bin .max 83 54 137,
    .bin .mul 86 80 83,
    .bin .mul 89 5 5,
    .immF 94 4581421828931458171,
    .bin .mul 92 6 94,
    .bin .mul 95 92 92,
    .bin .add 98 89 95,
    .una .rcp 101 98,
    .bin .mul 103 86 101,
    .bin .mul 106 6 127,
    .bin .sub 109 5 106,
    .immF 117 4593671619917905920,
    .bit .ge 15 5 117,
    .imm32 78 1,
    .and32 16 78 15,
    .bit .le 19 5 127,
    .and32 20 16 19,
    .bit .ge 23 6 117,
    .and32 24 20 23,
    .bit .le 27 6 119,
    .and32 28 24 27,
    .immF 133 4602678819172646912,
    .bit .ge 31 7 133,
    .and32 32 28 31,
    .bit .le 35 7 127,
    .and32 36 32 35,
    .bit .ge 39 8 133,
    .and32 40 36 39,
    .bit .le 43 8 127,
    .and32 44 40 43,
    .bit .ge 47 9 133,
    .and32 48 44 47,
    .bit .le 51 9 135,
    .and32 52 48 51,
    .bit .ge 55 10 133,
    .and32 56 52 55,
    .bit .le 59 10 135,
    .and32 60 56 59,
    .bit .le 63 109 137,
    .and32 64 60 63,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 78 1,
    .imm32 76 0], .next⟩,
  ⟨some 3, true, [
    .and32 78 78 64,
    .add32 76 76 1,
    .setpR .lt 3 76 8,
    .movF 139 103], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 20 3,
    .madw 22 1 8 20,
    .cvta 24 4,
    .madw 26 1 4 24,
    .stF 22 0 139,
    .st32 26 0 78], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 0, 12, 13, 0, 15, 16, 17, 0, 19, 20, 0, 22, 23, 24, 0, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 0, 42, 43, 44, 45, 46, 49, 50, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 0],
  [0, 0],
  [0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  []],
  ⟨[(103, (.val 46))], [(78, (.flg true 0)), (64, (.flg false 8191)), (76, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(139, (.val 0))], [(1, .env), (78, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1015809, 71)]

theorem core0 (u0 u1 u2 u3 u4 u5 x9 x11 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 y0 : ℝ)
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex29 : x29 = (u4 * x9))
    (ex30 : x30 = (u5 * x29))
    (ex31 : x31 = (u4 + u5))
    (ex32 : x32 = x31⁻¹)
    (ex33 : x33 = (x30 * x32))
    (ex34 : x34 = (x9 * x33))
    (ex35 : x35 = (u2 * x34))
    (ex36 : x36 = (u3 * x35))
    (ex37 : x37 = (u0 * x36))
    (ex38 : x38 = (max x28 x11))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (u0 * u0))
    (ex41 : x41 = ((1:ℤ):ℝ)/((50:ℕ):ℝ))
    (ex42 : x42 = (u1 * x41))
    (ex43 : x43 = (x42 * x42))
    (ex44 : x44 = (x40 + x43))
    (ex45 : x45 = x44⁻¹)
    (ex46 : x46 = (x39 * x45))
    (ex47 : x47 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex48 : x48 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x47 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x47 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x48 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x48 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x48 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x48 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x46 := by
  have h0 : (0:ℝ) ≤ -1/8 + u0 := by linear_combination g0 - ex47
  have h2 : (0:ℝ) ≤ -1/8 + u1 := by linear_combination g2 - ex47
  have h4 : (0:ℝ) ≤ -1/2 + u2 := by linear_combination g4 - ex48
  have h6 : (0:ℝ) ≤ -1/2 + u3 := by linear_combination g6 - ex48
  have h8 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex48
  have h10 : (0:ℝ) ≤ -1/2 + u5 := by linear_combination g10 - ex48
  have h13 : (0:ℝ) < u0 := by linear_combination h0
  have h14 : (0:ℝ) < u1 := by linear_combination h2
  have h40 : x29 = 2*u4 := by linear_combination ex29 + (u4)*ex9
  have h41 : x30 = 2*u4*u5 := by linear_combination ex30 + (u5)*h40
  have h42 : x33 = 2*u4*u5*x32 := by linear_combination ex33 + (x32)*h41
  have h43 : x34 = 4*u4*u5*x32 := by linear_combination ex34 + (x33)*ex9 + (2)*h42
  have h44 : x35 = 4*u2*u4*u5*x32 := by linear_combination ex35 + (u2)*h43
  have h45 : x36 = 4*u2*u3*u4*u5*x32 := by linear_combination ex36 + (u3)*h44
  have h46 : x37 = 4*u0*u2*u3*u4*u5*x32 := by linear_combination ex37 + (u0)*h45
  have h48 : (0:ℝ) ≤ x38 := by linear_combination ((le_max_right _ _).trans_eq ex38.symm) - ex11
  have h49 : x39 = 4*u0*u2*u3*u4*u5*x32*x38 := by linear_combination ex39 + (x38)*h46
  have h53 : x46 = 4*u0*u2*u3*u4*u5*x32*x38*x45 := by linear_combination ex46 + (x45)*h49
  have h54 : (0:ℝ) < u2 := by linear_combination h4
  have h55 : (0:ℝ) < u3 := by linear_combination h6
  have h56 : (0:ℝ) < u4 := by linear_combination h8
  have h57 : (0:ℝ) < u5 := by linear_combination h10
  have h58 : (0:ℝ) < x31 := by linear_combination h56 + h57 - ex31
  have h59 : (0:ℝ) < x32 := rcp_pos ex32 h58
  have h63 : (0:ℝ) < x40 := by linear_combination (mul_pos h13 h13) - ex40
  have h64 : (0:ℝ) < x41 := by linear_combination -ex41
  have h65 : (0:ℝ) < x42 := by linear_combination (mul_pos h14 h64) - ex42
  have h66 : (0:ℝ) < x43 := by linear_combination (mul_pos h65 h65) - ex43
  have h67 : (0:ℝ) < x44 := by linear_combination h63 + h66 - ex44
  have h68 : (0:ℝ) < x45 := rcp_pos ex45 h67
  have h69 : (0:ℝ) ≤ 4*u0*u2*u3*u4*u5*x32*x38*x45 := by linear_combination 4*(mul_nonneg (mul_nonneg (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h13 h54) h55) h56) h57) h59).le h48) h68.le)
  have h70 : y0 ≤ x46 := by linear_combination h69 + ey0 - h53
  exact h70

/-- conductance is nonnegative -/
def Fact0 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 9) (g.valR s u 11) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (0:ℝ) (Graph.row wf s u 2 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 4 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 22 29 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 23 30 (.bin .mul 6 29) rfl rfl) (Graph.row wf s u 24 31 (.bin .add 5 6) rfl rfl) (Graph.row wf s u 25 32 (.una .rcp 31) rfl rfl) (Graph.row wf s u 26 33 (.bin .mul 30 32) rfl rfl) (Graph.row wf s u 27 34 (.bin .mul 9 33) rfl rfl) (Graph.row wf s u 28 35 (.bin .mul 3 34) rfl rfl) (Graph.row wf s u 29 36 (.bin .mul 4 35) rfl rfl) (Graph.row wf s u 30 37 (.bin .mul 1 36) rfl rfl) (Graph.row wf s u 31 38 (.bin .max 28 11) rfl rfl) (Graph.row wf s u 32 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 33 40 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 34 41 (.lit 0x3f947ae147ae147b (1) 50) rfl rfl) (Graph.row wf s u 35 42 (.bin .mul 2 41) rfl rfl) (Graph.row wf s u 36 43 (.bin .mul 42 42) rfl rfl) (Graph.row wf s u 37 44 (.bin .add 40 43) rfl rfl) (Graph.row wf s u 38 45 (.una .rcp 44) rfl rfl) (Graph.row wf s u 39 46 (.bin .mul 39 45) rfl rfl) (Graph.row wf s u 40 47 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 41 48 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 0 ⟨.ge, 1, 47⟩ rfl) (h.get 2 ⟨.ge, 2, 47⟩ rfl) (h.get 4 ⟨.ge, 3, 48⟩ rfl) (h.get 6 ⟨.ge, 4, 48⟩ rfl) (h.get 8 ⟨.ge, 5, 48⟩ rfl) (h.get 10 ⟨.ge, 6, 48⟩ rfl) (by norm_num)

theorem core1 (u0 u1 u2 u3 u4 u5 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 y0 : ℝ)
    (ex7 : x7 = u1⁻¹)
    (ex8 : x8 = (u0 * x7))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (x9 - x8))
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = (max x10 x11))
    (ex13 : x13 = (x12 * x12))
    (ex14 : x14 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (x14 - x8))
    (ex16 : x16 = (max x15 x11))
    (ex17 : x17 = (x16 * x16))
    (ex18 : x18 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (x17 * x18))
    (ex20 : x20 = (x13 - x19))
    (ex21 : x21 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex22 : x22 = (x20 * x21))
    (ex23 : x23 = (u1 * u1))
    (ex24 : x24 = (x23 * x23))
    (ex25 : x25 = ((3141592653589793:ℤ):ℝ)/((1000000000000000:ℕ):ℝ))
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = x26⁻¹)
    (ex28 : x28 = (x22 * x27))
    (ex29 : x29 = (u4 * x9))
    (ex30 : x30 = (u5 * x29))
    (ex31 : x31 = (u4 + u5))
    (ex32 : x32 = x31⁻¹)
    (ex33 : x33 = (x30 * x32))
    (ex34 : x34 = (x9 * x33))
    (ex35 : x35 = (u2 * x34))
    (ex36 : x36 = (u3 * x35))
    (ex37 : x37 = (u0 * x36))
    (ex38 : x38 = (max x28 x11))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (u0 * u0))
    (ex41 : x41 = ((1:ℤ):ℝ)/((50:ℕ):ℝ))
    (ex42 : x42 = (u1 * x41))
    (ex43 : x43 = (x42 * x42))
    (ex44 : x44 = (x40 + x43))
    (ex45 : x45 = x44⁻¹)
    (ex46 : x46 = (x39 * x45))
    (ex47 : x47 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex48 : x48 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x47 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g1 : u0 ≤ x9 + ((0:ℕ):ℝ)/2^0)
    (g2 : x47 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x48 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g5 : u2 ≤ x9 + ((0:ℕ):ℝ)/2^0)
    (g6 : x48 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g7 : u3 ≤ x9 + ((0:ℕ):ℝ)/2^0)
    (g8 : x48 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g9 : u4 ≤ x18 + ((0:ℕ):ℝ)/2^0)
    (g10 : x48 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g11 : u5 ≤ x18 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1073741824:ℤ):ℝ)/((1:ℕ):ℝ))
    : x46 ≤ y0 := by
  have bd0 : (1/8:ℝ) ≤ u0 := by linear_combination g0 - ex47
  have bd1 : u0 ≤ (2:ℝ) := by linear_combination g1 + ex9
  have bd2 : -(2:ℝ) ≤ (1/8:ℝ) := by norm_num
  have bd3 : (2:ℝ) ≤ (2:ℝ) := by norm_num
  have bd4 : |u0| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd0, bd1.trans bd3⟩
  have bd5 : (1/2:ℝ) ≤ u3 := by linear_combination g6 - ex48
  have bd6 : u3 ≤ (2:ℝ) := by linear_combination g7 + ex9
  have bd7 : -(2:ℝ) ≤ (1/2:ℝ) := by norm_num
  have bd8 : |u3| ≤ (2:ℝ) := abs_le.mpr ⟨bd7.trans bd5, bd6.trans bd3⟩
  have bd9 : (1/2:ℝ) ≤ u2 := by linear_combination g4 - ex48
  have bd10 : u2 ≤ (2:ℝ) := by linear_combination g5 + ex9
  have bd11 : |u2| ≤ (2:ℝ) := abs_le.mpr ⟨bd7.trans bd9, bd10.trans bd3⟩
  have bd12 : |x9| ≤ (2:ℝ) := by rw [ex9]; norm_num
  have bd13 : (1/2:ℝ) ≤ u5 := by linear_combination g10 - ex48
  have bd14 : u5 ≤ (4:ℝ) := by linear_combination g11 + ex18
  have bd15 : -(4:ℝ) ≤ (1/2:ℝ) := by norm_num
  have bd16 : (4:ℝ) ≤ (4:ℝ) := by norm_num
  have bd17 : |u5| ≤ (4:ℝ) := abs_le.mpr ⟨bd15.trans bd13, bd14.trans bd16⟩
  have bd18 : (1/2:ℝ) ≤ u4 := by linear_combination g8 - ex48
  have bd19 : u4 ≤ (4:ℝ) := by linear_combination g9 + ex18
  have bd20 : |u4| ≤ (4:ℝ) := abs_le.mpr ⟨bd15.trans bd18, bd19.trans bd16⟩
  have bd21 : (4:ℝ) * (2:ℝ) = (8:ℝ) := by norm_num
  have bd22 : |x29| ≤ (8:ℝ) := by rw [ex29, abs_mul]; exact (mul_le_mul bd20 bd12 (abs_nonneg _) ((abs_nonneg _).trans bd20)).trans_eq bd21
  have bd23 : (4:ℝ) * (8:ℝ) = (32:ℝ) := by norm_num
  have bd24 : |x30| ≤ (32:ℝ) := by rw [ex30, abs_mul]; exact (mul_le_mul bd17 bd22 (abs_nonneg _) ((abs_nonneg _).trans bd17)).trans_eq bd23
  have bd25 : (1:ℝ) = (1/2:ℝ) + (1/2:ℝ) := by norm_num
  have bd26 : (1:ℝ) ≤ x31 := bd25.trans_le ((add_le_add bd18 bd13).trans_eq ex31.symm)
  have bd27 : 0 < (1:ℝ) := by norm_num
  have bd28 : 1 / (1:ℝ) = (1:ℝ) := by norm_num
  have bd29 : |x32| ≤ (1:ℝ) := by rw [ex32, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd27 (bd26.trans (le_abs_self _))).trans_eq bd28
  have bd30 : (32:ℝ) * (1:ℝ) = (32:ℝ) := by norm_num
  have bd31 : |x33| ≤ (32:ℝ) := by rw [ex33, abs_mul]; exact (mul_le_mul bd24 bd29 (abs_nonneg _) ((abs_nonneg _).trans bd24)).trans_eq bd30
  have bd32 : (2:ℝ) * (32:ℝ) = (64:ℝ) := by norm_num
  have bd33 : |x34| ≤ (64:ℝ) := by rw [ex34, abs_mul]; exact (mul_le_mul bd12 bd31 (abs_nonneg _) ((abs_nonneg _).trans bd12)).trans_eq bd32
  have bd34 : (2:ℝ) * (64:ℝ) = (128:ℝ) := by norm_num
  have bd35 : |x35| ≤ (128:ℝ) := by rw [ex35, abs_mul]; exact (mul_le_mul bd11 bd33 (abs_nonneg _) ((abs_nonneg _).trans bd11)).trans_eq bd34
  have bd36 : (2:ℝ) * (128:ℝ) = (256:ℝ) := by norm_num
  have bd37 : |x36| ≤ (256:ℝ) := by rw [ex36, abs_mul]; exact (mul_le_mul bd8 bd35 (abs_nonneg _) ((abs_nonneg _).trans bd8)).trans_eq bd36
  have bd38 : (2:ℝ) * (256:ℝ) = (512:ℝ) := by norm_num
  have bd39 : |x37| ≤ (512:ℝ) := by rw [ex37, abs_mul]; exact (mul_le_mul bd4 bd37 (abs_nonneg _) ((abs_nonneg _).trans bd4)).trans_eq bd38
  have bd40 : (1/8:ℝ) ≤ u1 := by linear_combination g2 - ex47
  have bd41 : 0 ≤ (1/8:ℝ) := by norm_num
  have bd42 : 0 ≤ u1 := bd41.trans bd40
  have bd43 : 0 ≤ x7 := by rw [ex7]; exact inv_nonneg.mpr bd42
  have bd44 : 0 ≤ (0:ℝ) := by norm_num
  have bd45 : 0 ≤ u0 := bd41.trans bd0
  have bd46 : (0:ℝ) = (1/8:ℝ) * (0:ℝ) := by norm_num
  have bd47 : (0:ℝ) ≤ x8 := bd46.trans_le ((mul_le_mul bd0 bd43 bd44 bd45).trans_eq ex8.symm)
  have bd48 : x10 ≤ (2:ℝ) := by linear_combination ex10 + ex9 + bd47
  have bd49 : x11 = 0 := by rw [ex11]; norm_num
  have bd50 : 0 ≤ (2:ℝ) := by norm_num
  have bd51 : |x12| ≤ (2:ℝ) := by rw [ex12, bd49, abs_of_nonneg (le_max_right _ _)]; exact max_le bd48 bd50
  have bd52 : (2:ℝ) * (2:ℝ) = (4:ℝ) := by norm_num
  have bd53 : |x13| ≤ (4:ℝ) := by rw [ex13, abs_mul]; exact (mul_le_mul bd51 bd51 (abs_nonneg _) ((abs_nonneg _).trans bd51)).trans_eq bd52
  have bd54 : x15 ≤ (1:ℝ) := by linear_combination ex15 + ex14 + bd47
  have bd55 : 0 ≤ (1:ℝ) := by norm_num
  have bd56 : |x16| ≤ (1:ℝ) := by rw [ex16, bd49, abs_of_nonneg (le_max_right _ _)]; exact max_le bd54 bd55
  have bd57 : (1:ℝ) * (1:ℝ) = (1:ℝ) := by norm_num
  have bd58 : |x17| ≤ (1:ℝ) := by rw [ex17, abs_mul]; exact (mul_le_mul bd56 bd56 (abs_nonneg _) ((abs_nonneg _).trans bd56)).trans_eq bd57
  have bd59 : |x18| ≤ (4:ℝ) := by rw [ex18]; norm_num
  have bd60 : (1:ℝ) * (4:ℝ) = (4:ℝ) := by norm_num
  have bd61 : |x19| ≤ (4:ℝ) := by rw [ex19, abs_mul]; exact (mul_le_mul bd58 bd59 (abs_nonneg _) ((abs_nonneg _).trans bd58)).trans_eq bd60
  have bd62 : (4:ℝ) + (4:ℝ) = (8:ℝ) := by norm_num
  have bd63 : |x20| ≤ (8:ℝ) := by rw [ex20, sub_eq_add_neg]; exact (abs_add_le _ _).trans ((add_le_add bd53 ((abs_neg x19).trans_le bd61)).trans_eq bd62)
  have bd64 : |x21| ≤ (3/4:ℝ) := by rw [ex21]; norm_num
  have bd65 : (8:ℝ) * (3/4:ℝ) = (6:ℝ) := by norm_num
  have bd66 : |x22| ≤ (6:ℝ) := by rw [ex22, abs_mul]; exact (mul_le_mul bd63 bd64 (abs_nonneg _) ((abs_nonneg _).trans bd63)).trans_eq bd65
  have bd67 : (1/64:ℝ) = (1/8:ℝ) * (1/8:ℝ) := by norm_num
  have bd68 : (1/64:ℝ) ≤ x23 := bd67.trans_le ((mul_le_mul bd40 bd40 bd41 bd42).trans_eq ex23.symm)
  have bd69 : 0 ≤ (1/64:ℝ) := by norm_num
  have bd70 : 0 ≤ x23 := bd69.trans bd68
  have bd71 : (1/4096:ℝ) = (1/64:ℝ) * (1/64:ℝ) := by norm_num
  have bd72 : (1/4096:ℝ) ≤ x24 := bd71.trans_le ((mul_le_mul bd68 bd68 bd69 bd70).trans_eq ex24.symm)
  have bd73 : (3141592653589793/1000000000000000:ℝ) ≤ x25 := by rw [ex25]; norm_num
  have bd74 : 0 ≤ (3141592653589793/1000000000000000:ℝ) := by norm_num
  have bd75 : 0 ≤ (1/4096:ℝ) := by norm_num
  have bd76 : 0 ≤ x24 := bd75.trans bd72
  have bd77 : (3141592653589793/4096000000000000000:ℝ) = (1/4096:ℝ) * (3141592653589793/1000000000000000:ℝ) := by norm_num
  have bd78 : (3141592653589793/4096000000000000000:ℝ) ≤ x26 := bd77.trans_le ((mul_le_mul bd72 bd73 bd74 bd76).trans_eq ex26.symm)
  have bd79 : 0 < (3141592653589793/4096000000000000000:ℝ) := by norm_num
  have bd80 : 1 / (3141592653589793/4096000000000000000:ℝ) = (4096000000000000000/3141592653589793:ℝ) := by norm_num
  have bd81 : |x27| ≤ (4096000000000000000/3141592653589793:ℝ) := by rw [ex27, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd79 (bd78.trans (le_abs_self _))).trans_eq bd80
  have bd82 : (6:ℝ) * (4096000000000000000/3141592653589793:ℝ) = (24576000000000000000/3141592653589793:ℝ) := by norm_num
  have bd83 : |x28| ≤ (24576000000000000000/3141592653589793:ℝ) := by rw [ex28, abs_mul]; exact (mul_le_mul bd66 bd81 (abs_nonneg _) ((abs_nonneg _).trans bd66)).trans_eq bd82
  have bd84 : x28 ≤ (24576000000000000000/3141592653589793:ℝ) := (le_abs_self _).trans bd83
  have bd85 : 0 ≤ (24576000000000000000/3141592653589793:ℝ) := by norm_num
  have bd86 : |x38| ≤ (24576000000000000000/3141592653589793:ℝ) := by rw [ex38, bd49, abs_of_nonneg (le_max_right _ _)]; exact max_le bd84 bd85
  have bd87 : (512:ℝ) * (24576000000000000000/3141592653589793:ℝ) = (12582912000000000000000/3141592653589793:ℝ) := by norm_num
  have bd88 : |x39| ≤ (12582912000000000000000/3141592653589793:ℝ) := by rw [ex39, abs_mul]; exact (mul_le_mul bd39 bd86 (abs_nonneg _) ((abs_nonneg _).trans bd39)).trans_eq bd87
  have bd89 : (1/64:ℝ) ≤ x40 := bd67.trans_le ((mul_le_mul bd0 bd0 bd41 bd45).trans_eq ex40.symm)
  have bd90 : (1/50:ℝ) ≤ x41 := by rw [ex41]; norm_num
  have bd91 : 0 ≤ (1/50:ℝ) := by norm_num
  have bd92 : (1/400:ℝ) = (1/8:ℝ) * (1/50:ℝ) := by norm_num
  have bd93 : (1/400:ℝ) ≤ x42 := bd92.trans_le ((mul_le_mul bd40 bd90 bd91 bd42).trans_eq ex42.symm)
  have bd94 : 0 ≤ (1/400:ℝ) := by norm_num
  have bd95 : 0 ≤ x42 := bd94.trans bd93
  have bd96 : (1/160000:ℝ) = (1/400:ℝ) * (1/400:ℝ) := by norm_num
  have bd97 : (1/160000:ℝ) ≤ x43 := bd96.trans_le ((mul_le_mul bd93 bd93 bd94 bd95).trans_eq ex43.symm)
  have bd98 : (2501/160000:ℝ) = (1/64:ℝ) + (1/160000:ℝ) := by norm_num
  have bd99 : (2501/160000:ℝ) ≤ x44 := bd98.trans_le ((add_le_add bd89 bd97).trans_eq ex44.symm)
  have bd100 : 0 < (2501/160000:ℝ) := by norm_num
  have bd101 : 1 / (2501/160000:ℝ) = (160000/2501:ℝ) := by norm_num
  have bd102 : |x45| ≤ (160000/2501:ℝ) := by rw [ex45, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd100 (bd99.trans (le_abs_self _))).trans_eq bd101
  have bd103 : (12582912000000000000000/3141592653589793:ℝ) * (160000/2501:ℝ) = (2013265920000000000000000000/7857123226628072293:ℝ) := by norm_num
  have bd104 : |x46| ≤ (2013265920000000000000000000/7857123226628072293:ℝ) := by rw [ex46, abs_mul]; exact (mul_le_mul bd88 bd102 (abs_nonneg _) ((abs_nonneg _).trans bd88)).trans_eq bd103
  exact le_trans ((le_abs_self _).trans bd104) (by rw [ey0]; norm_num)

/-- conductance has a finite range -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (1073741824:ℝ)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (1073741824:ℝ) (Graph.row wf s u 0 7 (.una .rcp 2) rfl rfl) (Graph.row wf s u 1 8 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 2 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 3 10 (.bin .sub 9 8) rfl rfl) (Graph.row wf s u 4 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 12 (.bin .max 10 11) rfl rfl) (Graph.row wf s u 6 13 (.bin .mul 12 12) rfl rfl) (Graph.row wf s u 7 14 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 15 (.bin .sub 14 8) rfl rfl) (Graph.row wf s u 9 16 (.bin .max 15 11) rfl rfl) (Graph.row wf s u 10 17 (.bin .mul 16 16) rfl rfl) (Graph.row wf s u 11 18 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 12 19 (.bin .mul 17 18) rfl rfl) (Graph.row wf s u 13 20 (.bin .sub 13 19) rfl rfl) (Graph.row wf s u 14 21 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 15 22 (.bin .mul 20 21) rfl rfl) (Graph.row wf s u 16 23 (.bin .mul 2 2) rfl rfl) (Graph.row wf s u 17 24 (.bin .mul 23 23) rfl rfl) (Graph.row wf s u 18 25 (.lit 0x400921fb54442d18 (3141592653589793) 1000000000000000) rfl rfl) (Graph.row wf s u 19 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 20 27 (.una .rcp 26) rfl rfl) (Graph.row wf s u 21 28 (.bin .mul 22 27) rfl rfl) (Graph.row wf s u 22 29 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 23 30 (.bin .mul 6 29) rfl rfl) (Graph.row wf s u 24 31 (.bin .add 5 6) rfl rfl) (Graph.row wf s u 25 32 (.una .rcp 31) rfl rfl) (Graph.row wf s u 26 33 (.bin .mul 30 32) rfl rfl) (Graph.row wf s u 27 34 (.bin .mul 9 33) rfl rfl) (Graph.row wf s u 28 35 (.bin .mul 3 34) rfl rfl) (Graph.row wf s u 29 36 (.bin .mul 4 35) rfl rfl) (Graph.row wf s u 30 37 (.bin .mul 1 36) rfl rfl) (Graph.row wf s u 31 38 (.bin .max 28 11) rfl rfl) (Graph.row wf s u 32 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 33 40 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 34 41 (.lit 0x3f947ae147ae147b (1) 50) rfl rfl) (Graph.row wf s u 35 42 (.bin .mul 2 41) rfl rfl) (Graph.row wf s u 36 43 (.bin .mul 42 42) rfl rfl) (Graph.row wf s u 37 44 (.bin .add 40 43) rfl rfl) (Graph.row wf s u 38 45 (.una .rcp 44) rfl rfl) (Graph.row wf s u 39 46 (.bin .mul 39 45) rfl rfl) (Graph.row wf s u 40 47 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 41 48 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 0 ⟨.ge, 1, 47⟩ rfl) (h.get 1 ⟨.le, 1, 9⟩ rfl) (h.get 2 ⟨.ge, 2, 47⟩ rfl) (h.get 4 ⟨.ge, 3, 48⟩ rfl) (h.get 5 ⟨.le, 3, 9⟩ rfl) (h.get 6 ⟨.ge, 4, 48⟩ rfl) (h.get 7 ⟨.le, 4, 9⟩ rfl) (h.get 8 ⟨.ge, 5, 48⟩ rfl) (h.get 9 ⟨.le, 5, 18⟩ rfl) (h.get 10 ⟨.ge, 6, 48⟩ rfl) (h.get 11 ⟨.le, 6, 18⟩ rfl) (by norm_num)

theorem core2 (u0 u1 u2 u3 u4 u5 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 U0 U1 U2 U3 U4 U5 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 X30 X31 X32 X33 X34 X35 X36 X37 X38 X39 X40 X41 X42 X43 X44 X45 X46 : ℝ)
    (ex7 : x7 = u1⁻¹)
    (ex8 : x8 = (u0 * x7))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (x9 - x8))
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = (max x10 x11))
    (ex13 : x13 = (x12 * x12))
    (ex14 : x14 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (x14 - x8))
    (ex16 : x16 = (max x15 x11))
    (ex17 : x17 = (x16 * x16))
    (ex18 : x18 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (x17 * x18))
    (ex20 : x20 = (x13 - x19))
    (ex21 : x21 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex22 : x22 = (x20 * x21))
    (ex23 : x23 = (u1 * u1))
    (ex24 : x24 = (x23 * x23))
    (ex25 : x25 = ((3141592653589793:ℤ):ℝ)/((1000000000000000:ℕ):ℝ))
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = x26⁻¹)
    (ex28 : x28 = (x22 * x27))
    (ex29 : x29 = (u4 * x9))
    (ex30 : x30 = (u5 * x29))
    (ex31 : x31 = (u4 + u5))
    (ex32 : x32 = x31⁻¹)
    (ex33 : x33 = (x30 * x32))
    (ex34 : x34 = (x9 * x33))
    (ex35 : x35 = (u2 * x34))
    (ex36 : x36 = (u3 * x35))
    (ex37 : x37 = (u0 * x36))
    (ex38 : x38 = (max x28 x11))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (u0 * u0))
    (ex41 : x41 = ((1:ℤ):ℝ)/((50:ℕ):ℝ))
    (ex42 : x42 = (u1 * x41))
    (ex43 : x43 = (x42 * x42))
    (ex44 : x44 = (x40 + x43))
    (ex45 : x45 = x44⁻¹)
    (ex46 : x46 = (x39 * x45))
    (ex47 : x47 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex48 : x48 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x47 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x47 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g6 : x48 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x48 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x48 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eU5 : U5 = u5)
    (eX7 : X7 = U1⁻¹)
    (eX8 : X8 = (U0 * X7))
    (eX9 : X9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX10 : X10 = (X9 - X8))
    (eX11 : X11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX12 : X12 = (max X10 X11))
    (eX13 : X13 = (X12 * X12))
    (eX14 : X14 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX15 : X15 = (X14 - X8))
    (eX16 : X16 = (max X15 X11))
    (eX17 : X17 = (X16 * X16))
    (eX18 : X18 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX19 : X19 = (X17 * X18))
    (eX20 : X20 = (X13 - X19))
    (eX21 : X21 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (eX22 : X22 = (X20 * X21))
    (eX23 : X23 = (U1 * U1))
    (eX24 : X24 = (X23 * X23))
    (eX25 : X25 = ((3141592653589793:ℤ):ℝ)/((1000000000000000:ℕ):ℝ))
    (eX26 : X26 = (X24 * X25))
    (eX27 : X27 = X26⁻¹)
    (eX28 : X28 = (X22 * X27))
    (eX29 : X29 = (U4 * X9))
    (eX30 : X30 = (U5 * X29))
    (eX31 : X31 = (U4 + U5))
    (eX32 : X32 = X31⁻¹)
    (eX33 : X33 = (X30 * X32))
    (eX34 : X34 = (X9 * X33))
    (eX35 : X35 = (U2 * X34))
    (eX36 : X36 = (U3 * X35))
    (eX37 : X37 = (U0 * X36))
    (eX38 : X38 = (max X28 X11))
    (eX39 : X39 = (X37 * X38))
    (eX40 : X40 = (U0 * U0))
    (eX41 : X41 = ((1:ℤ):ℝ)/((50:ℕ):ℝ))
    (eX42 : X42 = (U1 * X41))
    (eX43 : X43 = (X42 * X42))
    (eX44 : X44 = (X40 + X43))
    (eX45 : X45 = X44⁻¹)
    (eX46 : X46 = (X39 * X45))
    (hl : u2 ≤ U2)
    : x46 ≤ X46 := by
  have h0 : (0:ℝ) ≤ -1/8 + u0 := by linear_combination g0 - ex47
  have h2 : (0:ℝ) ≤ -1/8 + u1 := by linear_combination g2 - ex47
  have h6 : (0:ℝ) ≤ -1/2 + u3 := by linear_combination g6 - ex48
  have h8 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex48
  have h10 : (0:ℝ) ≤ -1/2 + u5 := by linear_combination g10 - ex48
  have h12 : x10 = 2 - u0*x7 := by linear_combination ex10 + ex9 - ex8
  have h13 : (0:ℝ) < u0 := by linear_combination h0
  have h14 : (0:ℝ) < u1 := by linear_combination h2
  have h19 : x15 = 1 - u0*x7 := by linear_combination ex15 + ex14 - ex8
  have h22 : x19 = 4*x16^(2:ℕ) := by linear_combination ex19 + (x18)*ex17 + (x16^(2:ℕ))*ex18
  have h23 : x20 = x12^(2:ℕ) - 4*x16^(2:ℕ) := by linear_combination ex20 + ex13 - h22
  have h24 : x22 = 3/4*x12^(2:ℕ) - 3*x16^(2:ℕ) := by linear_combination ex22 + (x21)*h23 + (x12^(2:ℕ) - 4*x16^(2:ℕ))*ex21
  have h25 : x24 = u1^(4:ℕ) := by linear_combination ex24 + (x23)*ex23 + (u1^(2:ℕ))*ex23
  have h26 : x26 = 3141592653589793/1000000000000000*u1^(4:ℕ) := by linear_combination ex26 + (x25)*h25 + (u1^(4:ℕ))*ex25
  have h27 : x28 = 3/4*x12^(2:ℕ)*x27 - 3*x16^(2:ℕ)*x27 := by linear_combination ex28 + (x27)*h24
  have h42 : (0:ℝ) ≤ U2 - u2 := by linear_combination hl
  have h43 : U1 = u1 := by linear_combination eU1
  have h44 : X7 = x7 := eX7.trans ((congrArg Inv.inv h43).trans ex7.symm)
  have h45 : X8 = u0*x7 := by linear_combination eX8 + (X7)*eU0 + (u0)*h44
  have h46 : X10 = 2 - u0*x7 := by linear_combination eX10 + eX9 - h45
  have h47 : X10 = x10 := by linear_combination h46 - h12
  have h48 : X11 = x11 := by linear_combination eX11 - ex11
  have h49 : X12 = x12 := eX12.trans ((congrArg₂ max h47 h48).trans ex12.symm)
  have h50 : X13 = x12^(2:ℕ) := by linear_combination eX13 + (X12)*h49 + (x12)*h49
  have h51 : X15 = 1 - u0*x7 := by linear_combination eX15 + eX14 - h45
  have h52 : X15 = x15 := by linear_combination h51 - h19
  have h53 : X16 = x16 := eX16.trans ((congrArg₂ max h52 h48).trans ex16.symm)
  have h54 : X17 = x16^(2:ℕ) := by linear_combination eX17 + (X16)*h53 + (x16)*h53
  have h55 : X19 = 4*x16^(2:ℕ) := by linear_combination eX19 + (X18)*h54 + (x16^(2:ℕ))*eX18
  have h56 : X20 = x12^(2:ℕ) - 4*x16^(2:ℕ) := by linear_combination eX20 + h50 - h55
  have h57 : X22 = 3/4*x12^(2:ℕ) - 3*x16^(2:ℕ) := by linear_combination eX22 + (X21)*h56 + (x12^(2:ℕ) - 4*x16^(2:ℕ))*eX21
  have h58 : X23 = u1^(2:ℕ) := by linear_combination eX23 + (U1)*eU1 + (u1)*eU1
  have h59 : X24 = u1^(4:ℕ) := by linear_combination eX24 + (X23)*h58 + (u1^(2:ℕ))*h58
  have h60 : X26 = 3141592653589793/1000000000000000*u1^(4:ℕ) := by linear_combination eX26 + (X25)*h59 + (u1^(4:ℕ))*eX25
  have h61 : X26 = x26 := by linear_combination h60 - h26
  have h62 : X27 = x27 := eX27.trans ((congrArg Inv.inv h61).trans ex27.symm)
  have h63 : X28 = 3/4*x12^(2:ℕ)*x27 - 3*x16^(2:ℕ)*x27 := by linear_combination eX28 + (X27)*h57 + (3/4*x12^(2:ℕ) - 3*x16^(2:ℕ))*h62
  have h64 : x29 = 2*u4 := by linear_combination ex29 + (u4)*ex9
  have h65 : x30 = 2*u4*u5 := by linear_combination ex30 + (u5)*h64
  have h66 : x33 = 2*u4*u5*x32 := by linear_combination ex33 + (x32)*h65
  have h67 : x34 = 4*u4*u5*x32 := by linear_combination ex34 + (x33)*ex9 + (2)*h66
  have h68 : x35 = 4*u2*u4*u5*x32 := by linear_combination ex35 + (u2)*h67
  have h69 : x36 = 4*u2*u3*u4*u5*x32 := by linear_combination ex36 + (u3)*h68
  have h70 : x37 = 4*u0*u2*u3*u4*u5*x32 := by linear_combination ex37 + (u0)*h69
  have h72 : (0:ℝ) ≤ x38 := by linear_combination ((le_max_right _ _).trans_eq ex38.symm) - ex11
  have h73 : x39 = 4*u0*u2*u3*u4*u5*x32*x38 := by linear_combination ex39 + (x38)*h70
  have h74 : x42 = 1/50*u1 := by linear_combination ex42 + (u1)*ex41
  have h75 : x43 = 1/2500*u1^(2:ℕ) := by linear_combination ex43 + (x42)*h74 + (1/50*u1)*h74
  have h76 : x44 = u0^(2:ℕ) + 1/2500*u1^(2:ℕ) := by linear_combination ex44 + ex40 + h75
  have h77 : x46 = 4*u0*u2*u3*u4*u5*x32*x38*x45 := by linear_combination ex46 + (x45)*h73
  have h78 : X29 = 2*u4 := by linear_combination eX29 + (X9)*eU4 + (u4)*eX9
  have h79 : X30 = 2*u4*u5 := by linear_combination eX30 + (X29)*eU5 + (u5)*h78
  have h80 : X31 = u4 + u5 := by linear_combination eX31 + eU4 + eU5
  have h81 : X31 = x31 := by linear_combination h80 - ex31
  have h82 : X32 = x32 := eX32.trans ((congrArg Inv.inv h81).trans ex32.symm)
  have h83 : X33 = 2*u4*u5*x32 := by linear_combination eX33 + (X32)*h79 + (2*u4*u5)*h82
  have h84 : X34 = 4*u4*u5*x32 := by linear_combination eX34 + (X33)*eX9 + (2)*h83
  have h85 : X35 = 4*U2*u4*u5*x32 := by linear_combination eX35 + (U2)*h84
  have h86 : X36 = 4*U2*u3*u4*u5*x32 := by linear_combination eX36 + (X35)*eU3 + (u3)*h85
  have h87 : X37 = 4*U2*u0*u3*u4*u5*x32 := by linear_combination eX37 + (X36)*eU0 + (u0)*h86
  have h88 : X28 = x28 := by linear_combination h63 - h27
  have h89 : X38 = x38 := eX38.trans ((congrArg₂ max h88 h48).trans ex38.symm)
  have h90 : X39 = 4*U2*u0*u3*u4*u5*x32*x38 := by linear_combination eX39 + (X38)*h87 + (4*U2*u0*u3*u4*u5*x32)*h89
  have h91 : X40 = u0^(2:ℕ) := by linear_combination eX40 + (U0)*eU0 + (u0)*eU0
  have h92 : X42 = 1/50*u1 := by linear_combination eX42 + (X41)*eU1 + (u1)*eX41
  have h93 : X43 = 1/2500*u1^(2:ℕ) := by linear_combination eX43 + (X42)*h92 + (1/50*u1)*h92
  have h94 : X44 = u0^(2:ℕ) + 1/2500*u1^(2:ℕ) := by linear_combination eX44 + h91 + h93
  have h95 : X44 = x44 := by linear_combination h94 - h76
  have h96 : X45 = x45 := eX45.trans ((congrArg Inv.inv h95).trans ex45.symm)
  have h97 : X46 = 4*U2*u0*u3*u4*u5*x32*x38*x45 := by linear_combination eX46 + (X45)*h90 + (4*U2*u0*u3*u4*u5*x32*x38)*h96
  have h99 : (0:ℝ) < u3 := by linear_combination h6
  have h100 : (0:ℝ) < u4 := by linear_combination h8
  have h101 : (0:ℝ) < u5 := by linear_combination h10
  have h102 : (0:ℝ) < x31 := by linear_combination h100 + h101 - ex31
  have h107 : (0:ℝ) < x40 := by linear_combination (mul_pos h13 h13) - ex40
  have h108 : (0:ℝ) < x41 := by linear_combination -ex41
  have h109 : (0:ℝ) < x42 := by linear_combination (mul_pos h14 h108) - ex42
  have h110 : (0:ℝ) < x43 := by linear_combination (mul_pos h109 h109) - ex43
  have h111 : (0:ℝ) < x44 := by linear_combination h107 + h110 - ex44
  have h114 : (0:ℝ) < u0^(2:ℕ) + 1/2500*u1^(2:ℕ) := by linear_combination h111 + h76
  have h115 : (u0^(2:ℕ) + 1/2500*u1^(2:ℕ))*x45 = 1 := by linear_combination (rcp_rel ex45 h111.ne') + (-x45)*h76
  have h116 : (0:ℝ) < u4 + u5 := by linear_combination h102 + ex31
  have h117 : (u4 + u5)*x32 = 1 := by linear_combination (rcp_rel ex32 h102.ne') + (-x32)*ex31
  have h118 : (0:ℝ) ≤ 4*U2 - 4*u2 := by linear_combination 4*h42
  have h119 : (0:ℝ) ≤ 4*U2*u0*u3*u4*u5*x38 - 4*u0*u2*u3*u4*u5*x38 := by linear_combination (mul_nonneg (mul_nonneg (mul_pos (mul_pos (mul_pos h13 h99) h100) h101).le h72) h118)
  have h120 : (0:ℝ) ≤ 4*U2*u0*u3*u4*u5*x32*x38 - 4*u0*u2*u3*u4*u5*x32*x38 := nonneg_of_mul (pow_pos h116 1) (by linear_combination h119 + (-((4*U2*u0*u3*u4*u5*x38 - 4*u0*u2*u3*u4*u5*x38)*(u4 + u5)^(0:ℕ)*(((u4 + u5)*x32)^(0:ℕ))))*h117)
  have h121 : (0:ℝ) ≤ 4*U2*u0*u3*u4*u5*x32*x38*x45 - 4*u0*u2*u3*u4*u5*x32*x38*x45 := nonneg_of_mul (pow_pos h114 1) (by linear_combination h120 + (-((4*U2*u0*u3*u4*u5*x32*x38 - 4*u0*u2*u3*u4*u5*x32*x38)*(u0^(2:ℕ) + 1/2500*u1^(2:ℕ))^(0:ℕ)*(((u0^(2:ℕ) + 1/2500*u1^(2:ℕ))*x45)^(0:ℕ))))*h115)
  have h122 : x46 ≤ X46 := by linear_combination h121 + h77 - h97
  exact h122

/-- conductance grows with volume i -/
def Fact2 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 2 → u' i = u i) → u 2 ≤ u' 2 → (n 0) ≤ (n' 0)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact2 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact2
  intro hs hu le
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (Graph.row wf s u 0 7 (.una .rcp 2) rfl rfl) (Graph.row wf s u 1 8 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 2 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 3 10 (.bin .sub 9 8) rfl rfl) (Graph.row wf s u 4 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 12 (.bin .max 10 11) rfl rfl) (Graph.row wf s u 6 13 (.bin .mul 12 12) rfl rfl) (Graph.row wf s u 7 14 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 15 (.bin .sub 14 8) rfl rfl) (Graph.row wf s u 9 16 (.bin .max 15 11) rfl rfl) (Graph.row wf s u 10 17 (.bin .mul 16 16) rfl rfl) (Graph.row wf s u 11 18 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 12 19 (.bin .mul 17 18) rfl rfl) (Graph.row wf s u 13 20 (.bin .sub 13 19) rfl rfl) (Graph.row wf s u 14 21 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 15 22 (.bin .mul 20 21) rfl rfl) (Graph.row wf s u 16 23 (.bin .mul 2 2) rfl rfl) (Graph.row wf s u 17 24 (.bin .mul 23 23) rfl rfl) (Graph.row wf s u 18 25 (.lit 0x400921fb54442d18 (3141592653589793) 1000000000000000) rfl rfl) (Graph.row wf s u 19 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 20 27 (.una .rcp 26) rfl rfl) (Graph.row wf s u 21 28 (.bin .mul 22 27) rfl rfl) (Graph.row wf s u 22 29 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 23 30 (.bin .mul 6 29) rfl rfl) (Graph.row wf s u 24 31 (.bin .add 5 6) rfl rfl) (Graph.row wf s u 25 32 (.una .rcp 31) rfl rfl) (Graph.row wf s u 26 33 (.bin .mul 30 32) rfl rfl) (Graph.row wf s u 27 34 (.bin .mul 9 33) rfl rfl) (Graph.row wf s u 28 35 (.bin .mul 3 34) rfl rfl) (Graph.row wf s u 29 36 (.bin .mul 4 35) rfl rfl) (Graph.row wf s u 30 37 (.bin .mul 1 36) rfl rfl) (Graph.row wf s u 31 38 (.bin .max 28 11) rfl rfl) (Graph.row wf s u 32 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 33 40 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 34 41 (.lit 0x3f947ae147ae147b (1) 50) rfl rfl) (Graph.row wf s u 35 42 (.bin .mul 2 41) rfl rfl) (Graph.row wf s u 36 43 (.bin .mul 42 42) rfl rfl) (Graph.row wf s u 37 44 (.bin .add 40 43) rfl rfl) (Graph.row wf s u 38 45 (.una .rcp 44) rfl rfl) (Graph.row wf s u 39 46 (.bin .mul 39 45) rfl rfl) (Graph.row wf s u 40 47 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 41 48 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 0 ⟨.ge, 1, 47⟩ rfl) (h.get 2 ⟨.ge, 2, 47⟩ rfl) (h.get 6 ⟨.ge, 4, 48⟩ rfl) (h.get 8 ⟨.ge, 5, 48⟩ rfl) (h.get 10 ⟨.ge, 6, 48⟩ rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 3 4 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 4 rfl rfl).symm)) ((Graph.input wf s' u' 4 5 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 6 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 6 rfl rfl).symm)) (Graph.row wf s' u' 0 7 (.una .rcp 2) rfl rfl) (Graph.row wf s' u' 1 8 (.bin .mul 1 7) rfl rfl) (Graph.row wf s' u' 2 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 3 10 (.bin .sub 9 8) rfl rfl) (Graph.row wf s' u' 4 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s' u' 5 12 (.bin .max 10 11) rfl rfl) (Graph.row wf s' u' 6 13 (.bin .mul 12 12) rfl rfl) (Graph.row wf s' u' 7 14 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s' u' 8 15 (.bin .sub 14 8) rfl rfl) (Graph.row wf s' u' 9 16 (.bin .max 15 11) rfl rfl) (Graph.row wf s' u' 10 17 (.bin .mul 16 16) rfl rfl) (Graph.row wf s' u' 11 18 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s' u' 12 19 (.bin .mul 17 18) rfl rfl) (Graph.row wf s' u' 13 20 (.bin .sub 13 19) rfl rfl) (Graph.row wf s' u' 14 21 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s' u' 15 22 (.bin .mul 20 21) rfl rfl) (Graph.row wf s' u' 16 23 (.bin .mul 2 2) rfl rfl) (Graph.row wf s' u' 17 24 (.bin .mul 23 23) rfl rfl) (Graph.row wf s' u' 18 25 (.lit 0x400921fb54442d18 (3141592653589793) 1000000000000000) rfl rfl) (Graph.row wf s' u' 19 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s' u' 20 27 (.una .rcp 26) rfl rfl) (Graph.row wf s' u' 21 28 (.bin .mul 22 27) rfl rfl) (Graph.row wf s' u' 22 29 (.bin .mul 5 9) rfl rfl) (Graph.row wf s' u' 23 30 (.bin .mul 6 29) rfl rfl) (Graph.row wf s' u' 24 31 (.bin .add 5 6) rfl rfl) (Graph.row wf s' u' 25 32 (.una .rcp 31) rfl rfl) (Graph.row wf s' u' 26 33 (.bin .mul 30 32) rfl rfl) (Graph.row wf s' u' 27 34 (.bin .mul 9 33) rfl rfl) (Graph.row wf s' u' 28 35 (.bin .mul 3 34) rfl rfl) (Graph.row wf s' u' 29 36 (.bin .mul 4 35) rfl rfl) (Graph.row wf s' u' 30 37 (.bin .mul 1 36) rfl rfl) (Graph.row wf s' u' 31 38 (.bin .max 28 11) rfl rfl) (Graph.row wf s' u' 32 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s' u' 33 40 (.bin .mul 1 1) rfl rfl) (Graph.row wf s' u' 34 41 (.lit 0x3f947ae147ae147b (1) 50) rfl rfl) (Graph.row wf s' u' 35 42 (.bin .mul 2 41) rfl rfl) (Graph.row wf s' u' 36 43 (.bin .mul 42 42) rfl rfl) (Graph.row wf s' u' 37 44 (.bin .add 40 43) rfl rfl) (Graph.row wf s' u' 38 45 (.una .rcp 44) rfl rfl) (Graph.row wf s' u' 39 46 (.bin .mul 39 45) rfl rfl) ((Graph.input wf s u 2 3 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 2 3 rfl rfl).symm))

theorem core3 (u0 u1 u2 u3 u4 u5 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 U0 U1 U2 U3 U4 U5 X7 X8 X9 X10 X11 X12 X13 X14 X15 X16 X17 X18 X19 X20 X21 X22 X23 X24 X25 X26 X27 X28 X29 X30 X31 X32 X33 X34 X35 X36 X37 X38 X39 X40 X41 X42 X43 X44 X45 X46 : ℝ)
    (ex7 : x7 = u1⁻¹)
    (ex8 : x8 = (u0 * x7))
    (ex9 : x9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex10 : x10 = (x9 - x8))
    (ex11 : x11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex12 : x12 = (max x10 x11))
    (ex13 : x13 = (x12 * x12))
    (ex14 : x14 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex15 : x15 = (x14 - x8))
    (ex16 : x16 = (max x15 x11))
    (ex17 : x17 = (x16 * x16))
    (ex18 : x18 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex19 : x19 = (x17 * x18))
    (ex20 : x20 = (x13 - x19))
    (ex21 : x21 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (ex22 : x22 = (x20 * x21))
    (ex23 : x23 = (u1 * u1))
    (ex24 : x24 = (x23 * x23))
    (ex25 : x25 = ((3141592653589793:ℤ):ℝ)/((1000000000000000:ℕ):ℝ))
    (ex26 : x26 = (x24 * x25))
    (ex27 : x27 = x26⁻¹)
    (ex28 : x28 = (x22 * x27))
    (ex29 : x29 = (u4 * x9))
    (ex30 : x30 = (u5 * x29))
    (ex31 : x31 = (u4 + u5))
    (ex32 : x32 = x31⁻¹)
    (ex33 : x33 = (x30 * x32))
    (ex34 : x34 = (x9 * x33))
    (ex35 : x35 = (u2 * x34))
    (ex36 : x36 = (u3 * x35))
    (ex37 : x37 = (u0 * x36))
    (ex38 : x38 = (max x28 x11))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (u0 * u0))
    (ex41 : x41 = ((1:ℤ):ℝ)/((50:ℕ):ℝ))
    (ex42 : x42 = (u1 * x41))
    (ex43 : x43 = (x42 * x42))
    (ex44 : x44 = (x40 + x43))
    (ex45 : x45 = x44⁻¹)
    (ex46 : x46 = (x39 * x45))
    (ex47 : x47 = ((1:ℤ):ℝ)/((8:ℕ):ℝ))
    (ex48 : x48 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g0 : x47 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g2 : x47 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x48 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g8 : x48 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g10 : x48 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (eU0 : U0 = u0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU4 : U4 = u4)
    (eU5 : U5 = u5)
    (eX7 : X7 = U1⁻¹)
    (eX8 : X8 = (U0 * X7))
    (eX9 : X9 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX10 : X10 = (X9 - X8))
    (eX11 : X11 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX12 : X12 = (max X10 X11))
    (eX13 : X13 = (X12 * X12))
    (eX14 : X14 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX15 : X15 = (X14 - X8))
    (eX16 : X16 = (max X15 X11))
    (eX17 : X17 = (X16 * X16))
    (eX18 : X18 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX19 : X19 = (X17 * X18))
    (eX20 : X20 = (X13 - X19))
    (eX21 : X21 = ((3:ℤ):ℝ)/((4:ℕ):ℝ))
    (eX22 : X22 = (X20 * X21))
    (eX23 : X23 = (U1 * U1))
    (eX24 : X24 = (X23 * X23))
    (eX25 : X25 = ((3141592653589793:ℤ):ℝ)/((1000000000000000:ℕ):ℝ))
    (eX26 : X26 = (X24 * X25))
    (eX27 : X27 = X26⁻¹)
    (eX28 : X28 = (X22 * X27))
    (eX29 : X29 = (U4 * X9))
    (eX30 : X30 = (U5 * X29))
    (eX31 : X31 = (U4 + U5))
    (eX32 : X32 = X31⁻¹)
    (eX33 : X33 = (X30 * X32))
    (eX34 : X34 = (X9 * X33))
    (eX35 : X35 = (U2 * X34))
    (eX36 : X36 = (U3 * X35))
    (eX37 : X37 = (U0 * X36))
    (eX38 : X38 = (max X28 X11))
    (eX39 : X39 = (X37 * X38))
    (eX40 : X40 = (U0 * U0))
    (eX41 : X41 = ((1:ℤ):ℝ)/((50:ℕ):ℝ))
    (eX42 : X42 = (U1 * X41))
    (eX43 : X43 = (X42 * X42))
    (eX44 : X44 = (X40 + X43))
    (eX45 : X45 = X44⁻¹)
    (eX46 : X46 = (X39 * X45))
    (hl : u3 ≤ U3)
    : x46 ≤ X46 := by
  have h0 : (0:ℝ) ≤ -1/8 + u0 := by linear_combination g0 - ex47
  have h2 : (0:ℝ) ≤ -1/8 + u1 := by linear_combination g2 - ex47
  have h4 : (0:ℝ) ≤ -1/2 + u2 := by linear_combination g4 - ex48
  have h8 : (0:ℝ) ≤ -1/2 + u4 := by linear_combination g8 - ex48
  have h10 : (0:ℝ) ≤ -1/2 + u5 := by linear_combination g10 - ex48
  have h12 : x10 = 2 - u0*x7 := by linear_combination ex10 + ex9 - ex8
  have h13 : (0:ℝ) < u0 := by linear_combination h0
  have h14 : (0:ℝ) < u1 := by linear_combination h2
  have h19 : x15 = 1 - u0*x7 := by linear_combination ex15 + ex14 - ex8
  have h22 : x19 = 4*x16^(2:ℕ) := by linear_combination ex19 + (x18)*ex17 + (x16^(2:ℕ))*ex18
  have h23 : x20 = x12^(2:ℕ) - 4*x16^(2:ℕ) := by linear_combination ex20 + ex13 - h22
  have h24 : x22 = 3/4*x12^(2:ℕ) - 3*x16^(2:ℕ) := by linear_combination ex22 + (x21)*h23 + (x12^(2:ℕ) - 4*x16^(2:ℕ))*ex21
  have h25 : x24 = u1^(4:ℕ) := by linear_combination ex24 + (x23)*ex23 + (u1^(2:ℕ))*ex23
  have h26 : x26 = 3141592653589793/1000000000000000*u1^(4:ℕ) := by linear_combination ex26 + (x25)*h25 + (u1^(4:ℕ))*ex25
  have h27 : x28 = 3/4*x12^(2:ℕ)*x27 - 3*x16^(2:ℕ)*x27 := by linear_combination ex28 + (x27)*h24
  have h42 : (0:ℝ) ≤ U3 - u3 := by linear_combination hl
  have h43 : U1 = u1 := by linear_combination eU1
  have h44 : X7 = x7 := eX7.trans ((congrArg Inv.inv h43).trans ex7.symm)
  have h45 : X8 = u0*x7 := by linear_combination eX8 + (X7)*eU0 + (u0)*h44
  have h46 : X10 = 2 - u0*x7 := by linear_combination eX10 + eX9 - h45
  have h47 : X10 = x10 := by linear_combination h46 - h12
  have h48 : X11 = x11 := by linear_combination eX11 - ex11
  have h49 : X12 = x12 := eX12.trans ((congrArg₂ max h47 h48).trans ex12.symm)
  have h50 : X13 = x12^(2:ℕ) := by linear_combination eX13 + (X12)*h49 + (x12)*h49
  have h51 : X15 = 1 - u0*x7 := by linear_combination eX15 + eX14 - h45
  have h52 : X15 = x15 := by linear_combination h51 - h19
  have h53 : X16 = x16 := eX16.trans ((congrArg₂ max h52 h48).trans ex16.symm)
  have h54 : X17 = x16^(2:ℕ) := by linear_combination eX17 + (X16)*h53 + (x16)*h53
  have h55 : X19 = 4*x16^(2:ℕ) := by linear_combination eX19 + (X18)*h54 + (x16^(2:ℕ))*eX18
  have h56 : X20 = x12^(2:ℕ) - 4*x16^(2:ℕ) := by linear_combination eX20 + h50 - h55
  have h57 : X22 = 3/4*x12^(2:ℕ) - 3*x16^(2:ℕ) := by linear_combination eX22 + (X21)*h56 + (x12^(2:ℕ) - 4*x16^(2:ℕ))*eX21
  have h58 : X23 = u1^(2:ℕ) := by linear_combination eX23 + (U1)*eU1 + (u1)*eU1
  have h59 : X24 = u1^(4:ℕ) := by linear_combination eX24 + (X23)*h58 + (u1^(2:ℕ))*h58
  have h60 : X26 = 3141592653589793/1000000000000000*u1^(4:ℕ) := by linear_combination eX26 + (X25)*h59 + (u1^(4:ℕ))*eX25
  have h61 : X26 = x26 := by linear_combination h60 - h26
  have h62 : X27 = x27 := eX27.trans ((congrArg Inv.inv h61).trans ex27.symm)
  have h63 : X28 = 3/4*x12^(2:ℕ)*x27 - 3*x16^(2:ℕ)*x27 := by linear_combination eX28 + (X27)*h57 + (3/4*x12^(2:ℕ) - 3*x16^(2:ℕ))*h62
  have h64 : x29 = 2*u4 := by linear_combination ex29 + (u4)*ex9
  have h65 : x30 = 2*u4*u5 := by linear_combination ex30 + (u5)*h64
  have h66 : x33 = 2*u4*u5*x32 := by linear_combination ex33 + (x32)*h65
  have h67 : x34 = 4*u4*u5*x32 := by linear_combination ex34 + (x33)*ex9 + (2)*h66
  have h68 : x35 = 4*u2*u4*u5*x32 := by linear_combination ex35 + (u2)*h67
  have h69 : x36 = 4*u2*u3*u4*u5*x32 := by linear_combination ex36 + (u3)*h68
  have h70 : x37 = 4*u0*u2*u3*u4*u5*x32 := by linear_combination ex37 + (u0)*h69
  have h72 : (0:ℝ) ≤ x38 := by linear_combination ((le_max_right _ _).trans_eq ex38.symm) - ex11
  have h73 : x39 = 4*u0*u2*u3*u4*u5*x32*x38 := by linear_combination ex39 + (x38)*h70
  have h74 : x42 = 1/50*u1 := by linear_combination ex42 + (u1)*ex41
  have h75 : x43 = 1/2500*u1^(2:ℕ) := by linear_combination ex43 + (x42)*h74 + (1/50*u1)*h74
  have h76 : x44 = u0^(2:ℕ) + 1/2500*u1^(2:ℕ) := by linear_combination ex44 + ex40 + h75
  have h77 : x46 = 4*u0*u2*u3*u4*u5*x32*x38*x45 := by linear_combination ex46 + (x45)*h73
  have h78 : X29 = 2*u4 := by linear_combination eX29 + (X9)*eU4 + (u4)*eX9
  have h79 : X30 = 2*u4*u5 := by linear_combination eX30 + (X29)*eU5 + (u5)*h78
  have h80 : X31 = u4 + u5 := by linear_combination eX31 + eU4 + eU5
  have h81 : X31 = x31 := by linear_combination h80 - ex31
  have h82 : X32 = x32 := eX32.trans ((congrArg Inv.inv h81).trans ex32.symm)
  have h83 : X33 = 2*u4*u5*x32 := by linear_combination eX33 + (X32)*h79 + (2*u4*u5)*h82
  have h84 : X34 = 4*u4*u5*x32 := by linear_combination eX34 + (X33)*eX9 + (2)*h83
  have h85 : X35 = 4*u2*u4*u5*x32 := by linear_combination eX35 + (X34)*eU2 + (u2)*h84
  have h86 : X36 = 4*U3*u2*u4*u5*x32 := by linear_combination eX36 + (U3)*h85
  have h87 : X37 = 4*U3*u0*u2*u4*u5*x32 := by linear_combination eX37 + (X36)*eU0 + (u0)*h86
  have h88 : X28 = x28 := by linear_combination h63 - h27
  have h89 : X38 = x38 := eX38.trans ((congrArg₂ max h88 h48).trans ex38.symm)
  have h90 : X39 = 4*U3*u0*u2*u4*u5*x32*x38 := by linear_combination eX39 + (X38)*h87 + (4*U3*u0*u2*u4*u5*x32)*h89
  have h91 : X40 = u0^(2:ℕ) := by linear_combination eX40 + (U0)*eU0 + (u0)*eU0
  have h92 : X42 = 1/50*u1 := by linear_combination eX42 + (X41)*eU1 + (u1)*eX41
  have h93 : X43 = 1/2500*u1^(2:ℕ) := by linear_combination eX43 + (X42)*h92 + (1/50*u1)*h92
  have h94 : X44 = u0^(2:ℕ) + 1/2500*u1^(2:ℕ) := by linear_combination eX44 + h91 + h93
  have h95 : X44 = x44 := by linear_combination h94 - h76
  have h96 : X45 = x45 := eX45.trans ((congrArg Inv.inv h95).trans ex45.symm)
  have h97 : X46 = 4*U3*u0*u2*u4*u5*x32*x38*x45 := by linear_combination eX46 + (X45)*h90 + (4*U3*u0*u2*u4*u5*x32*x38)*h96
  have h99 : (0:ℝ) < u2 := by linear_combination h4
  have h100 : (0:ℝ) < u4 := by linear_combination h8
  have h101 : (0:ℝ) < u5 := by linear_combination h10
  have h102 : (0:ℝ) < x31 := by linear_combination h100 + h101 - ex31
  have h107 : (0:ℝ) < x40 := by linear_combination (mul_pos h13 h13) - ex40
  have h108 : (0:ℝ) < x41 := by linear_combination -ex41
  have h109 : (0:ℝ) < x42 := by linear_combination (mul_pos h14 h108) - ex42
  have h110 : (0:ℝ) < x43 := by linear_combination (mul_pos h109 h109) - ex43
  have h111 : (0:ℝ) < x44 := by linear_combination h107 + h110 - ex44
  have h114 : (0:ℝ) < u0^(2:ℕ) + 1/2500*u1^(2:ℕ) := by linear_combination h111 + h76
  have h115 : (u0^(2:ℕ) + 1/2500*u1^(2:ℕ))*x45 = 1 := by linear_combination (rcp_rel ex45 h111.ne') + (-x45)*h76
  have h116 : (0:ℝ) < u4 + u5 := by linear_combination h102 + ex31
  have h117 : (u4 + u5)*x32 = 1 := by linear_combination (rcp_rel ex32 h102.ne') + (-x32)*ex31
  have h118 : (0:ℝ) ≤ 4*U3 - 4*u3 := by linear_combination 4*h42
  have h119 : (0:ℝ) ≤ 4*U3*u0*u2*u4*u5*x38 - 4*u0*u2*u3*u4*u5*x38 := by linear_combination (mul_nonneg (mul_nonneg (mul_pos (mul_pos (mul_pos h13 h99) h100) h101).le h72) h118)
  have h120 : (0:ℝ) ≤ 4*U3*u0*u2*u4*u5*x32*x38 - 4*u0*u2*u3*u4*u5*x32*x38 := nonneg_of_mul (pow_pos h116 1) (by linear_combination h119 + (-((4*U3*u0*u2*u4*u5*x38 - 4*u0*u2*u3*u4*u5*x38)*(u4 + u5)^(0:ℕ)*(((u4 + u5)*x32)^(0:ℕ))))*h117)
  have h121 : (0:ℝ) ≤ 4*U3*u0*u2*u4*u5*x32*x38*x45 - 4*u0*u2*u3*u4*u5*x32*x38*x45 := nonneg_of_mul (pow_pos h114 1) (by linear_combination h120 + (-((4*U3*u0*u2*u4*u5*x32*x38 - 4*u0*u2*u3*u4*u5*x32*x38)*(u0^(2:ℕ) + 1/2500*u1^(2:ℕ))^(0:ℕ)*(((u0^(2:ℕ) + 1/2500*u1^(2:ℕ))*x45)^(0:ℕ))))*h115)
  have h122 : x46 ≤ X46 := by linear_combination h121 + h77 - h97
  exact h122

/-- conductance grows with volume j -/
def Fact3 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 3 → u' i = u i) → u 3 ≤ u' 3 → (n 0) ≤ (n' 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact3 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact3
  intro hs hu le
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s' u' 1) (g.valR s' u' 2) (g.valR s' u' 3) (g.valR s' u' 4) (g.valR s' u' 5) (g.valR s' u' 6) (g.valR s' u' 7) (g.valR s' u' 8) (g.valR s' u' 9) (g.valR s' u' 10) (g.valR s' u' 11) (g.valR s' u' 12) (g.valR s' u' 13) (g.valR s' u' 14) (g.valR s' u' 15) (g.valR s' u' 16) (g.valR s' u' 17) (g.valR s' u' 18) (g.valR s' u' 19) (g.valR s' u' 20) (g.valR s' u' 21) (g.valR s' u' 22) (g.valR s' u' 23) (g.valR s' u' 24) (g.valR s' u' 25) (g.valR s' u' 26) (g.valR s' u' 27) (g.valR s' u' 28) (g.valR s' u' 29) (g.valR s' u' 30) (g.valR s' u' 31) (g.valR s' u' 32) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (Graph.row wf s u 0 7 (.una .rcp 2) rfl rfl) (Graph.row wf s u 1 8 (.bin .mul 1 7) rfl rfl) (Graph.row wf s u 2 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 3 10 (.bin .sub 9 8) rfl rfl) (Graph.row wf s u 4 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 12 (.bin .max 10 11) rfl rfl) (Graph.row wf s u 6 13 (.bin .mul 12 12) rfl rfl) (Graph.row wf s u 7 14 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 8 15 (.bin .sub 14 8) rfl rfl) (Graph.row wf s u 9 16 (.bin .max 15 11) rfl rfl) (Graph.row wf s u 10 17 (.bin .mul 16 16) rfl rfl) (Graph.row wf s u 11 18 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 12 19 (.bin .mul 17 18) rfl rfl) (Graph.row wf s u 13 20 (.bin .sub 13 19) rfl rfl) (Graph.row wf s u 14 21 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s u 15 22 (.bin .mul 20 21) rfl rfl) (Graph.row wf s u 16 23 (.bin .mul 2 2) rfl rfl) (Graph.row wf s u 17 24 (.bin .mul 23 23) rfl rfl) (Graph.row wf s u 18 25 (.lit 0x400921fb54442d18 (3141592653589793) 1000000000000000) rfl rfl) (Graph.row wf s u 19 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s u 20 27 (.una .rcp 26) rfl rfl) (Graph.row wf s u 21 28 (.bin .mul 22 27) rfl rfl) (Graph.row wf s u 22 29 (.bin .mul 5 9) rfl rfl) (Graph.row wf s u 23 30 (.bin .mul 6 29) rfl rfl) (Graph.row wf s u 24 31 (.bin .add 5 6) rfl rfl) (Graph.row wf s u 25 32 (.una .rcp 31) rfl rfl) (Graph.row wf s u 26 33 (.bin .mul 30 32) rfl rfl) (Graph.row wf s u 27 34 (.bin .mul 9 33) rfl rfl) (Graph.row wf s u 28 35 (.bin .mul 3 34) rfl rfl) (Graph.row wf s u 29 36 (.bin .mul 4 35) rfl rfl) (Graph.row wf s u 30 37 (.bin .mul 1 36) rfl rfl) (Graph.row wf s u 31 38 (.bin .max 28 11) rfl rfl) (Graph.row wf s u 32 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 33 40 (.bin .mul 1 1) rfl rfl) (Graph.row wf s u 34 41 (.lit 0x3f947ae147ae147b (1) 50) rfl rfl) (Graph.row wf s u 35 42 (.bin .mul 2 41) rfl rfl) (Graph.row wf s u 36 43 (.bin .mul 42 42) rfl rfl) (Graph.row wf s u 37 44 (.bin .add 40 43) rfl rfl) (Graph.row wf s u 38 45 (.una .rcp 44) rfl rfl) (Graph.row wf s u 39 46 (.bin .mul 39 45) rfl rfl) (Graph.row wf s u 40 47 (.lit 0x3fc0000000000000 (1) 8) rfl rfl) (Graph.row wf s u 41 48 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 0 ⟨.ge, 1, 47⟩ rfl) (h.get 2 ⟨.ge, 2, 47⟩ rfl) (h.get 4 ⟨.ge, 3, 48⟩ rfl) (h.get 8 ⟨.ge, 5, 48⟩ rfl) (h.get 10 ⟨.ge, 6, 48⟩ rfl) ((Graph.input wf s' u' 0 1 rfl rfl).trans ((hu 0 (by decide)).trans (Graph.input wf s u 0 1 rfl rfl).symm)) ((Graph.input wf s' u' 1 2 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 2 rfl rfl).symm)) ((Graph.input wf s' u' 2 3 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 3 rfl rfl).symm)) ((Graph.input wf s' u' 4 5 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 5 rfl rfl).symm)) ((Graph.input wf s' u' 5 6 rfl rfl).trans ((hu 5 (by decide)).trans (Graph.input wf s u 5 6 rfl rfl).symm)) (Graph.row wf s' u' 0 7 (.una .rcp 2) rfl rfl) (Graph.row wf s' u' 1 8 (.bin .mul 1 7) rfl rfl) (Graph.row wf s' u' 2 9 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 3 10 (.bin .sub 9 8) rfl rfl) (Graph.row wf s' u' 4 11 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s' u' 5 12 (.bin .max 10 11) rfl rfl) (Graph.row wf s' u' 6 13 (.bin .mul 12 12) rfl rfl) (Graph.row wf s' u' 7 14 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s' u' 8 15 (.bin .sub 14 8) rfl rfl) (Graph.row wf s' u' 9 16 (.bin .max 15 11) rfl rfl) (Graph.row wf s' u' 10 17 (.bin .mul 16 16) rfl rfl) (Graph.row wf s' u' 11 18 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s' u' 12 19 (.bin .mul 17 18) rfl rfl) (Graph.row wf s' u' 13 20 (.bin .sub 13 19) rfl rfl) (Graph.row wf s' u' 14 21 (.lit 0x3fe8000000000000 (3) 4) rfl rfl) (Graph.row wf s' u' 15 22 (.bin .mul 20 21) rfl rfl) (Graph.row wf s' u' 16 23 (.bin .mul 2 2) rfl rfl) (Graph.row wf s' u' 17 24 (.bin .mul 23 23) rfl rfl) (Graph.row wf s' u' 18 25 (.lit 0x400921fb54442d18 (3141592653589793) 1000000000000000) rfl rfl) (Graph.row wf s' u' 19 26 (.bin .mul 24 25) rfl rfl) (Graph.row wf s' u' 20 27 (.una .rcp 26) rfl rfl) (Graph.row wf s' u' 21 28 (.bin .mul 22 27) rfl rfl) (Graph.row wf s' u' 22 29 (.bin .mul 5 9) rfl rfl) (Graph.row wf s' u' 23 30 (.bin .mul 6 29) rfl rfl) (Graph.row wf s' u' 24 31 (.bin .add 5 6) rfl rfl) (Graph.row wf s' u' 25 32 (.una .rcp 31) rfl rfl) (Graph.row wf s' u' 26 33 (.bin .mul 30 32) rfl rfl) (Graph.row wf s' u' 27 34 (.bin .mul 9 33) rfl rfl) (Graph.row wf s' u' 28 35 (.bin .mul 3 34) rfl rfl) (Graph.row wf s' u' 29 36 (.bin .mul 4 35) rfl rfl) (Graph.row wf s' u' 30 37 (.bin .mul 1 36) rfl rfl) (Graph.row wf s' u' 31 38 (.bin .max 28 11) rfl rfl) (Graph.row wf s' u' 32 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s' u' 33 40 (.bin .mul 1 1) rfl rfl) (Graph.row wf s' u' 34 41 (.lit 0x3f947ae147ae147b (1) 50) rfl rfl) (Graph.row wf s' u' 35 42 (.bin .mul 2 41) rfl rfl) (Graph.row wf s' u' 36 43 (.bin .mul 42 42) rfl rfl) (Graph.row wf s' u' 37 44 (.bin .add 40 43) rfl rfl) (Graph.row wf s' u' 38 45 (.una .rcp 44) rfl rfl) (Graph.row wf s' u' 39 46 (.bin .mul 39 45) rfl rfl) ((Graph.input wf s u 3 4 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 3 4 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact2 s u (g.stepR u s) s' u' (g.stepR u' s')) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact3 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fun _ _ h' => fact2 h h', fun _ _ h' => fact3 h h'⟩

def gPlan : Near.Plan := (.cut [.fwd 7 44, .test 12] (42) (4951760157141521099596496896) (.cut [.back 42, .fwd 7 2, .fwd 10 1, .fwd 12 2, .fwd 15 3, .fwd 19 2, .fwd 22 3, .fwd 26 3, .fwd 38 2, .fwd 42 5, .fwd 49 2] (8) (2535301200456458802993406410752) (.cut [.back 8, .fwd 8 1, .fwd 10 1, .fwd 12 2, .fwd 15 3, .fwd 19 2, .fwd 22 1, .fwd 28 1, .fwd 37 4, .fwd 44 3] (5) (2535301200456458802993406410752) (.cut [.fwd 29 9, .fwd 39 1, .fwd 46 1] (6) (2535301200456458802993406410752) (.leaf [.fwd 30 8, .fwd 39 1, .fwd 46 1]) (.leaf [.fwd 30 8, .fwd 39 1, .fwd 46 1])) (.cut [.fwd 29 9, .fwd 39 1, .fwd 46 1] (6) (2535301200456458802993406410752) (.leaf [.fwd 30 8, .fwd 39 1, .fwd 46 1]) (.leaf [.fwd 30 8, .fwd 39 1, .fwd 46 1]))) (.leaf [.back 8, .fwd 10 1, .fwd 12 2, .fwd 15 3, .fwd 19 2, .fwd 22 1, .fwd 28 1, .fwd 37 4, .fwd 44 3, .fwd 50 1])) (.cut [.back 42, .fwd 7 2, .fwd 10 1, .fwd 12 2, .fwd 15 3, .fwd 19 2, .fwd 22 3, .fwd 26 3, .fwd 38 2, .fwd 43 1, .fwd 46 1, .fwd 49 1] (8) (1267650600228229401496703205376) (.cut [.back 8, .fwd 8 1, .fwd 10 1, .fwd 12 2, .fwd 15 3, .fwd 19 2, .fwd 22 1, .fwd 28 1, .fwd 37 4, .fwd 44 3] (23) (158456325028528675187087900672) (.cut [.back 23, .fwd 7 2, .fwd 10 1, .fwd 12 2, .fwd 15 3, .fwd 19 2, .fwd 22 1, .fwd 24 1, .fwd 26 3, .fwd 38 2, .fwd 42 5, .fwd 49 2] (1) (316912650057057350374175801344) (.leaf [.fwd 8 1, .fwd 37 1, .fwd 39 2, .fwd 44 3, .fwd 50 1]) (.leaf [.fwd 8 1, .fwd 10 1, .fwd 12 2, .fwd 15 3, .fwd 19 2, .fwd 22 1, .fwd 28 1, .fwd 37 4, .fwd 44 3, .fwd 50 1])) (.leaf [.fwd 24 1, .fwd 26 3, .fwd 38 2, .fwd 46 1])) (.cut [.back 8, .fwd 10 1, .fwd 12 2, .fwd 15 3, .fwd 19 2, .fwd 22 1, .fwd 28 1, .fwd 37 4, .fwd 44 3, .fwd 50 1] (23) (79228162514264337593543950336) (.cut [.back 23, .fwd 7 1, .fwd 24 1, .fwd 26 3, .fwd 38 2, .fwd 42 3, .fwd 46 1, .fwd 49 2] (8) (2535301200456458802993406410752) (.leaf [.back 8, .fwd 8 1, .fwd 10 1, .fwd 12 2, .fwd 15 1, .fwd 20 1, .fwd 22 1, .fwd 28 1, .fwd 37 4, .fwd 44 3]) (.leaf [.back 8, .fwd 10 1, .fwd 12 2, .fwd 15 3, .fwd 19 2, .fwd 22 1, .fwd 28 1, .fwd 37 4, .fwd 44 3, .fwd 50 1])) (.cut [.fwd 24 1, .fwd 26 3, .fwd 38 2, .fwd 46 1] (1) (633825300114114700748351602688) (.leaf [.fwd 8 1, .fwd 10 1, .fwd 12 2, .fwd 15 1, .fwd 20 1, .fwd 22 1, .fwd 28 1, .fwd 37 4, .fwd 44 3]) (.leaf [.fwd 37 1, .fwd 40 1, .fwd 44 3, .fwd 50 1])))))
def gStep : StepCert := ⟨100, gPlan, [(0, 954129, 46)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 1015809, 71)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1015809, 71)], [(954129, 46)], [], 1, [(954129, 46)], []⟩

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
def stepSource : Source := ⟨1, 6, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .una .rcp 1,
    .bin .mul 0 6,
    .lit 0x4000000000000000 (2) 1,
    .bin .sub 8 7,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 9 10,
    .bin .mul 11 11,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 13 7,
    .bin .max 14 10,
    .bin .mul 15 15,
    .lit 0x4010000000000000 (4) 1,
    .bin .mul 16 17,
    .bin .sub 12 18,
    .lit 0x3fe8000000000000 (3) 4,
    .bin .mul 19 20,
    .bin .mul 1 1,
    .bin .mul 22 22,
    .lit 0x400921fb54442d18 (3141592653589793) 1000000000000000,
    .bin .mul 23 24,
    .una .rcp 25,
    .bin .mul 21 26,
    .bin .mul 4 8,
    .bin .mul 5 28,
    .bin .add 4 5,
    .una .rcp 30,
    .bin .mul 29 31,
    .bin .mul 8 32,
    .bin .mul 2 33,
    .bin .mul 3 34,
    .bin .mul 0 35,
    .bin .max 27 10,
    .bin .mul 36 37,
    .bin .mul 0 0,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .mul 1 40,
    .bin .mul 41 41,
    .bin .add 39 42,
    .una .rcp 43,
    .bin .mul 38 44,
    .bin .mul 1 8,
    .bin .sub 0 46,
    .lit 0x3fc0000000000000 (1) 8,
    .lit 0x3fe0000000000000 (1) 2],
  [45], [⟨.ge, 0, 48⟩, ⟨.le, 0, 8⟩, ⟨.ge, 1, 48⟩, ⟨.le, 1, 13⟩, ⟨.ge, 2, 49⟩, ⟨.le, 2, 8⟩, ⟨.ge, 3, 49⟩, ⟨.le, 3, 8⟩, ⟨.ge, 4, 49⟩, ⟨.le, 4, 17⟩, ⟨.ge, 5, 49⟩, ⟨.le, 5, 17⟩, ⟨.le, 47, 10⟩]⟩
def stepIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 47, 48]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
