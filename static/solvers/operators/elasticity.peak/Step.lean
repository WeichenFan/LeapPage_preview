import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 5, [
    .bin .mul 4 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 10 9,
    .una .rcp 11,
    .bin .add 4 10,
    .lit 0x3fe0000000000000 (1) 2,
    .una .rcp 13,
    .bin .mul 14 15,
    .bin .mul 5 12,
    .bin .mul 6 16,
    .bin .add 17 18,
    .bin .add 0 19,
    .bin .mul 4 12,
    .bin .mul 7 21,
    .bin .mul 8 16,
    .bin .add 22 23,
    .bin .add 1 24,
    .bin .mul 8 21,
    .bin .mul 7 16,
    .bin .add 26 27,
    .bin .add 2 28,
    .bin .mul 6 12,
    .bin .mul 5 16,
    .bin .add 30 31,
    .bin .add 3 32,
    .lit 0xc0a0000000000000 (-2048) 1,
    .lit 0x40a0000000000000 (2048) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fdf800000000000 (63) 128,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4090000000000000 (1024) 1],
  [20, 25, 29, 33], [⟨.ge, 0, 34⟩, ⟨.le, 0, 35⟩, ⟨.ge, 1, 34⟩, ⟨.le, 1, 35⟩, ⟨.ge, 2, 34⟩, ⟨.le, 2, 35⟩, ⟨.ge, 3, 34⟩, ⟨.le, 3, 35⟩, ⟨.ge, 4, 36⟩, ⟨.le, 4, 37⟩, ⟨.ge, 5, 38⟩, ⟨.le, 5, 39⟩, ⟨.ge, 6, 38⟩, ⟨.le, 6, 39⟩, ⟨.ge, 7, 38⟩, ⟨.le, 7, 39⟩, ⟨.ge, 8, 38⟩, ⟨.le, 8, 39⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 102, 145, 35, [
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
    .ldF 141 7 0,
    .ldF 142 7 8,
    .ldF 143 7 16,
    .ldF 144 7 24,
    .cvta 13 2,
    .madw 15 1 40 13,
    .ldF 25 15 0,
    .ldF 26 15 8,
    .ldF 27 15 16,
    .ldF 28 15 24,
    .ldF 29 15 32,
    .bin .mul 30 25 25,
    .immF 40 4607182418800017408,
    .bin .sub 33 40 30,
    .una .rcp 36 33,
    .bin .add 38 25 40,
    .una .rcp 41 38,
    .immF 44 4602678819172646912,
    .bin .mul 43 44 41,
    .bin .mul 46 26 36,
    .bin .mul 49 27 43,
    .bin .add 52 46 49,
    .bin .mul 55 25 36,
    .bin .mul 58 28 55,
    .bin .mul 61 29 43,
    .bin .add 64 58 61,
    .bin .mul 67 29 55,
    .bin .mul 70 28 43,
    .bin .add 73 67 70,
    .bin .mul 76 27 36,
    .bin .mul 79 26 43,
    .bin .add 82 76 79,
    .immF 86 0,
    .bit .ge 15 25 86,
    .imm32 101 1,
    .and32 16 101 15,
    .immF 88 4602538081684291584,
    .bit .le 19 25 88,
    .and32 20 16 19,
    .immF 102 13875590451928498176,
    .bit .ge 23 26 102,
    .and32 24 20 23,
    .immF 104 4652218415073722368,
    .bit .le 27 26 104,
    .and32 28 24 27,
    .bit .ge 31 27 102,
    .and32 32 28 31,
    .bit .le 35 27 104,
    .and32 36 32 35,
    .bit .ge 39 28 102,
    .and32 40 36 39,
    .bit .le 43 28 104,
    .and32 44 40 43,
    .bit .ge 47 29 102,
    .and32 48 44 47,
    .bit .le 51 29 104,
    .and32 52 48 51,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 101 1,
    .imm32 99 0,
    .movF 137 144,
    .movF 138 143,
    .movF 139 142,
    .movF 140 141], .next⟩,
  ⟨some 3, true, [
    .and32 58 101 52,
    .bin .add 141 140 52,
    .bin .add 142 139 64,
    .bin .add 143 138 73,
    .bin .add 144 137 82,
    .immF 130 13880094051555868672,
    .bit .ge 61 140 130,
    .and32 62 58 61,
    .immF 132 4656722014701092864,
    .bit .le 65 140 132,
    .and32 66 62 65,
    .bit .ge 69 139 130,
    .and32 70 66 69,
    .bit .le 73 139 132,
    .and32 74 70 73,
    .bit .ge 77 138 130,
    .and32 78 74 77,
    .bit .le 81 138 132,
    .and32 82 78 81,
    .bit .ge 85 137 130,
    .and32 86 82 85,
    .bit .le 89 137 132,
    .and32 101 86 89,
    .add32 99 99 1,
    .setpR .lt 3 99 8,
    .movF 137 144,
    .movF 138 143,
    .movF 139 142,
    .movF 140 141], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 22 3,
    .madw 24 1 32 22,
    .cvta 26 4,
    .madw 28 1 4 26,
    .stF 24 0 141,
    .stF 24 8 142,
    .stF 24 16 143,
    .stF 24 24 144,
    .st32 28 0 101], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 0, 11, 12, 13, 15, 0, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 0, 8, 0, 0, 0, 9, 0, 0, 10, 0, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 20, 25, 29, 33, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(140, (.val 0)), (52, (.val 19)), (139, (.val 1)), (64, (.val 24)), (138, (.val 2)), (73, (.val 28)), (137, (.val 3)), (82, (.val 32))], [(101, (.flg true 0)), (52, (.flg false 261888)), (99, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(141, (.val 0)), (142, (.val 1)), (143, (.val 2)), (144, (.val 3))], [(1, .env), (101, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 s3 u0 u1 u2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x30 x31 x32 x33 x36 x37 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : ℝ)
    (ex9 : x9 = (u0 * u0))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x10 - x9))
    (ex12 : x12 = x11⁻¹)
    (ex13 : x13 = (u0 + x10))
    (ex14 : x14 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex15 : x15 = x13⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (u1 * x12))
    (ex18 : x18 = (u2 * x16))
    (ex19 : x19 = (x17 + x18))
    (ex20 : x20 = (s0 + x19))
    (ex30 : x30 = (u2 * x12))
    (ex31 : x31 = (u1 * x16))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (s3 + x32))
    (ex36 : x36 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex37 : x37 = ((63:ℤ):ℝ)/((128:ℕ):ℝ))
    (g8 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u0))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y1 - y0))
    (ey3 : y3 = (x20 - s0))
    (ey4 : y4 = (x33 - s3))
    (ey5 : y5 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (y2 * y5))
    (ey7 : y7 = (y3 + y4))
    (ey8 : y8 = (y6 * y7))
    (ey9 : y9 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey10 : y10 = (y9 - u0))
    (ey11 : y11 = (u1 + u2))
    (ey12 : y12 = (y10 * y11))
    : y8 = y12 := by
  have bd0 : (0:ℝ) ≤ u0 := by linear_combination g8 - ex36
  have bd1 : (1:ℝ) ≤ x10 := by rw [ex10]; norm_num
  have bd2 : (1:ℝ) = (0:ℝ) + (1:ℝ) := by norm_num
  have bd3 : (1:ℝ) ≤ x13 := bd2.trans_le ((add_le_add bd0 bd1).trans_eq ex13.symm)
  have bd4 : 0 < (1:ℝ) := by norm_num
  have bd5 : 0 < x13 := lt_of_lt_of_le bd4 bd3
  have bd6 : x13 = 1 + u0 := by norm_num [ex13, ex10] <;> ring
  have bd7 : (1 + u0) * x15 = 1 := by rw [← bd6, ex15]; exact mul_inv_cancel₀ bd5.ne'
  have bd8 : u0 ≤ (63/128:ℝ) := by linear_combination g9 + ex37
  have bd9 : -(63/128:ℝ) ≤ (0:ℝ) := by norm_num
  have bd10 : (63/128:ℝ) ≤ (63/128:ℝ) := by norm_num
  have bd11 : |u0| ≤ (63/128:ℝ) := abs_le.mpr ⟨bd9.trans bd0, bd8.trans bd10⟩
  have bd12 : (63/128:ℝ) * (63/128:ℝ) = (3969/16384:ℝ) := by norm_num
  have bd13 : |x9| ≤ (3969/16384:ℝ) := by rw [ex9, abs_mul]; exact (mul_le_mul bd11 bd11 (abs_nonneg _) ((abs_nonneg _).trans bd11)).trans_eq bd12
  have bd14 : (12415/16384:ℝ) = (1:ℝ) - (3969/16384:ℝ) := by norm_num
  have bd15 : (12415/16384:ℝ) ≤ x11 := bd14.trans_le ((sub_le_sub bd1 ((le_abs_self _).trans bd13)).trans_eq ex11.symm)
  have bd16 : 0 < (12415/16384:ℝ) := by norm_num
  have bd17 : 0 < x11 := lt_of_lt_of_le bd16 bd15
  have bd18 : x11 = 1 - u0^(2:ℕ) := by norm_num [ex11, ex10, ex9] <;> ring
  have bd19 : (1 - u0^(2:ℕ)) * x12 = 1 := by rw [← bd18, ex12]; exact mul_inv_cancel₀ bd17.ne'
  norm_num at ex14 ey1 ey5 ey9
  linear_combination (-1) * ey12 + (-y10) * ey11 + (-u1 - u2) * ey10 + (-u1 - u2) * ey9 + ey8 + (y6) * ey7 + (y3 + y4) * ey6 + (y2*y3 + y2*y4) * ey5 + (2*y2) * ey4 + (2*y2) * ey3 + (-2*s0 - 2*s3 + 2*x20 + 2*x33) * ey2 + (-2*s0 - 2*s3 + 2*x20 + 2*x33) * ey1 + (2*s0 + 2*s3 - 2*x20 - 2*x33) * ey0 + (2 - 2*u0^(2:ℕ)) * ex33 + (2 - 2*u0^(2:ℕ)) * ex32 + (2 - 2*u0^(2:ℕ)) * ex31 + (2 - 2*u0^(2:ℕ)) * ex30 + (2 - 2*u0^(2:ℕ)) * ex20 + (2 - 2*u0^(2:ℕ)) * ex19 + (2 - 2*u0^(2:ℕ)) * ex18 + (2 - 2*u0^(2:ℕ)) * ex17 + (-2*u0^(2:ℕ)*u1 - 2*u0^(2:ℕ)*u2 + 2*u1 + 2*u2) * ex16 + (-2*u0^(2:ℕ)*u1*x15 - 2*u0^(2:ℕ)*u2*x15 + 2*u1*x15 + 2*u2*x15) * ex14 + (-u0*u1 - u0*u2 + u1 + u2) * bd7 + (2*u1 + 2*u2) * bd19

/-- normal trace balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((((1:ℝ) - ((u 0) * (u 0))) * (2:ℝ)) * (((n 0) - (s 0)) + ((n 3) - (s 3)))) = (((3:ℝ) - (u 0)) * ((u 1) + (u 2)))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 2 6 rfl rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 36) (g.valR s u 37) _ (1:ℝ) _ _ _ (2:ℝ) _ _ _ (3:ℝ) _ _ _ (Graph.row wf s u 0 9 (.bin .mul 4 4) rfl rfl) (Graph.row wf s u 1 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .sub 10 9) rfl rfl) (Graph.row wf s u 3 12 (.una .rcp 11) rfl rfl) (Graph.row wf s u 4 13 (.bin .add 4 10) rfl rfl) (Graph.row wf s u 5 14 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 15 (.una .rcp 13) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 8 17 (.bin .mul 5 12) rfl rfl) (Graph.row wf s u 9 18 (.bin .mul 6 16) rfl rfl) (Graph.row wf s u 10 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 11 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s u 21 30 (.bin .mul 6 12) rfl rfl) (Graph.row wf s u 22 31 (.bin .mul 5 16) rfl rfl) (Graph.row wf s u 23 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 24 33 (.bin .add 3 32) rfl rfl) (Graph.row wf s u 27 36 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 28 37 (.lit 0x3fdf800000000000 (63) 128) rfl rfl) (h.get 8 ⟨.ge, 4, 36⟩ rfl) (h.get 9 ⟨.le, 4, 37⟩ rfl) rfl (by norm_num) rfl rfl rfl (by norm_num) rfl rfl rfl (by norm_num) rfl rfl rfl

theorem core1 (s0 s3 u0 u1 u2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x30 x31 x32 x33 x36 x37 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex9 : x9 = (u0 * u0))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x10 - x9))
    (ex12 : x12 = x11⁻¹)
    (ex13 : x13 = (u0 + x10))
    (ex14 : x14 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex15 : x15 = x13⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex17 : x17 = (u1 * x12))
    (ex18 : x18 = (u2 * x16))
    (ex19 : x19 = (x17 + x18))
    (ex20 : x20 = (s0 + x19))
    (ex30 : x30 = (u2 * x12))
    (ex31 : x31 = (u1 * x16))
    (ex32 : x32 = (x30 + x31))
    (ex33 : x33 = (s3 + x32))
    (ex36 : x36 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex37 : x37 = ((63:ℤ):ℝ)/((128:ℕ):ℝ))
    (g8 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x20 - s0))
    (ey2 : y2 = (x33 - s3))
    (ey3 : y3 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y0 - u0))
    (ey5 : y5 = (y3 * y4))
    (ey6 : y6 = (y1 - y2))
    (ey7 : y7 = (y5 * y6))
    (ey8 : y8 = (u1 - u2))
    : y7 = y8 := by
  have h4 : (0:ℝ) ≤ u0 := by linear_combination g8 - ex36
  have h5 : (0:ℝ) ≤ 63/128 - u0 := by linear_combination g9 + ex37
  have h10 : x11 = 1 - u0^(2:ℕ) := by linear_combination ex11 + ex10 - ex9
  have h11 : x13 = 1 + u0 := by linear_combination ex13 + ex10
  have h12 : x16 = 1/2*x15 := by linear_combination ex16 + (x15)*ex14
  have h13 : x18 = 1/2*u2*x15 := by linear_combination ex18 + (u2)*h12
  have h14 : x19 = u1*x12 + 1/2*u2*x15 := by linear_combination ex19 + ex17 + h13
  have h15 : x20 = s0 + u1*x12 + 1/2*u2*x15 := by linear_combination ex20 + h14
  have h16 : x31 = 1/2*u1*x15 := by linear_combination ex31 + (u1)*h12
  have h17 : x32 = 1/2*u1*x15 + u2*x12 := by linear_combination ex32 + ex30 + h16
  have h18 : x33 = s3 + 1/2*u1*x15 + u2*x12 := by linear_combination ex33 + h17
  have h19 : y4 = 1 - u0 := by linear_combination ey4 + ey0
  have h20 : y5 = 2 - 2*u0 := by linear_combination ey5 + (y4)*ey3 + (2)*h19
  have h21 : y1 = u1*x12 + 1/2*u2*x15 := by linear_combination ey1 + h15
  have h22 : y2 = 1/2*u1*x15 + u2*x12 := by linear_combination ey2 + h18
  have h23 : y6 = u1*x12 - 1/2*u1*x15 - u2*x12 + 1/2*u2*x15 := by linear_combination ey6 + h21 - h22
  have h24 : y7 = -2*u0*u1*x12 + u0*u1*x15 + 2*u0*u2*x12 - u0*u2*x15 + 2*u1*x12 - u1*x15 - 2*u2*x12 + u2*x15 := by linear_combination ey7 + (y6)*h20 + (2 - 2*u0)*h23
  have h25 : (0:ℝ) < x10 := by linear_combination -ex10
  have h26 : (0:ℝ) < x13 := by linear_combination h4 + h25 - ex13
  have h27 : (0:ℝ) < 1 + u0 := by linear_combination h26 + h11
  have h28 : (1 + u0)*x15 = 1 := by linear_combination (rcp_rel ex15 h26.ne') + (-x15)*h11
  have h29 : (0:ℝ) < 1 - u0^(2:ℕ) := by linear_combination 63/128*h5 + (mul_nonneg h4 h5)
  have h30 : (0:ℝ) < x11 := by linear_combination h29 - h10
  have h31 : (1 - u0^(2:ℕ))*x12 = 1 := by linear_combination (rcp_rel ex12 h30.ne') + (-x12)*h10
  have h32 : 2 + 2*u0^(2:ℕ)*x12 - 2*x12 = 0 := zero_of_mul (pow_pos h29 1).ne' (by linear_combination ((-2 + 2*u0^(2:ℕ))*(1 - u0^(2:ℕ))^(0:ℕ)*(((1 - u0^(2:ℕ))*x12)^(0:ℕ)))*h31)
  have h33 : 1 + 2*u0*x12 - u0*x15 - 2*x12 + x15 = 0 := zero_of_mul (pow_pos h27 1).ne' (by linear_combination h32 + ((1 - u0)*(1 + u0)^(0:ℕ)*(((1 + u0)*x15)^(0:ℕ)))*h28)
  have h34 : -2*u0*u1*x12 + u0*u1*x15 + 2*u0*u2*x12 - u0*u2*x15 - u1 + 2*u1*x12 - u1*x15 + u2 - 2*u2*x12 + u2*x15 = 0 := by linear_combination (-u1 + u2)*h33
  have h35 : y7 = y8 := by linear_combination h24 - ey8 + h34
  exact h35

/-- normal difference balance -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((2:ℝ) * ((1:ℝ) - (u 0))) * (((n 0) - (s 0)) - ((n 3) - (s 3)))) = ((u 1) - (u 2))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 2 6 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 36) (g.valR s u 37) (1:ℝ) _ _ (2:ℝ) _ _ _ _ _ (Graph.row wf s u 0 9 (.bin .mul 4 4) rfl rfl) (Graph.row wf s u 1 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .sub 10 9) rfl rfl) (Graph.row wf s u 3 12 (.una .rcp 11) rfl rfl) (Graph.row wf s u 4 13 (.bin .add 4 10) rfl rfl) (Graph.row wf s u 5 14 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 15 (.una .rcp 13) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 8 17 (.bin .mul 5 12) rfl rfl) (Graph.row wf s u 9 18 (.bin .mul 6 16) rfl rfl) (Graph.row wf s u 10 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 11 20 (.bin .add 0 19) rfl rfl) (Graph.row wf s u 21 30 (.bin .mul 6 12) rfl rfl) (Graph.row wf s u 22 31 (.bin .mul 5 16) rfl rfl) (Graph.row wf s u 23 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 24 33 (.bin .add 3 32) rfl rfl) (Graph.row wf s u 27 36 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 28 37 (.lit 0x3fdf800000000000 (63) 128) rfl rfl) (h.get 8 ⟨.ge, 4, 36⟩ rfl) (h.get 9 ⟨.le, 4, 37⟩ rfl) (by norm_num) rfl rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core2 (s1 s2 u0 u3 u4 x9 x10 x11 x12 x13 x14 x15 x16 x21 x22 x23 x24 x25 x26 x27 x28 x29 x36 x37 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex9 : x9 = (u0 * u0))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x10 - x9))
    (ex12 : x12 = x11⁻¹)
    (ex13 : x13 = (u0 + x10))
    (ex14 : x14 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex15 : x15 = x13⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex21 : x21 = (u0 * x12))
    (ex22 : x22 = (u3 * x21))
    (ex23 : x23 = (u4 * x16))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (s1 + x24))
    (ex26 : x26 = (u4 * x21))
    (ex27 : x27 = (u3 * x16))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (s2 + x28))
    (ex36 : x36 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex37 : x37 = ((63:ℤ):ℝ)/((128:ℕ):ℝ))
    (g8 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (x25 - s1))
    (ey2 : y2 = (x29 - s2))
    (ey3 : y3 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (y0 - u0))
    (ey5 : y5 = (y3 * y4))
    (ey6 : y6 = (y1 + y2))
    (ey7 : y7 = (y5 * y6))
    (ey8 : y8 = (u3 + u4))
    : y7 = y8 := by
  have h4 : (0:ℝ) ≤ u0 := by linear_combination g8 - ex36
  have h5 : (0:ℝ) ≤ 63/128 - u0 := by linear_combination g9 + ex37
  have h10 : x11 = 1 - u0^(2:ℕ) := by linear_combination ex11 + ex10 - ex9
  have h11 : x13 = 1 + u0 := by linear_combination ex13 + ex10
  have h12 : x16 = 1/2*x15 := by linear_combination ex16 + (x15)*ex14
  have h13 : x22 = u0*u3*x12 := by linear_combination ex22 + (u3)*ex21
  have h14 : x23 = 1/2*u4*x15 := by linear_combination ex23 + (u4)*h12
  have h15 : x24 = u0*u3*x12 + 1/2*u4*x15 := by linear_combination ex24 + h13 + h14
  have h16 : x25 = s1 + u0*u3*x12 + 1/2*u4*x15 := by linear_combination ex25 + h15
  have h17 : x26 = u0*u4*x12 := by linear_combination ex26 + (u4)*ex21
  have h18 : x27 = 1/2*u3*x15 := by linear_combination ex27 + (u3)*h12
  have h19 : x28 = u0*u4*x12 + 1/2*u3*x15 := by linear_combination ex28 + h17 + h18
  have h20 : x29 = s2 + u0*u4*x12 + 1/2*u3*x15 := by linear_combination ex29 + h19
  have h21 : y4 = 1 - u0 := by linear_combination ey4 + ey0
  have h22 : y5 = 2 - 2*u0 := by linear_combination ey5 + (y4)*ey3 + (2)*h21
  have h23 : y1 = u0*u3*x12 + 1/2*u4*x15 := by linear_combination ey1 + h16
  have h24 : y2 = u0*u4*x12 + 1/2*u3*x15 := by linear_combination ey2 + h20
  have h25 : y6 = u0*u3*x12 + u0*u4*x12 + 1/2*u3*x15 + 1/2*u4*x15 := by linear_combination ey6 + h23 + h24
  have h26 : y7 = 2*u0*u3*x12 - u0*u3*x15 + 2*u0*u4*x12 - u0*u4*x15 - 2*u0^(2:ℕ)*u3*x12 - 2*u0^(2:ℕ)*u4*x12 + u3*x15 + u4*x15 := by linear_combination ey7 + (y6)*h22 + (2 - 2*u0)*h25
  have h27 : (0:ℝ) < x10 := by linear_combination -ex10
  have h28 : (0:ℝ) < x13 := by linear_combination h4 + h27 - ex13
  have h29 : (0:ℝ) < 1 + u0 := by linear_combination h28 + h11
  have h30 : (1 + u0)*x15 = 1 := by linear_combination (rcp_rel ex15 h28.ne') + (-x15)*h11
  have h31 : (0:ℝ) < 1 - u0^(2:ℕ) := by linear_combination 63/128*h5 + (mul_nonneg h4 h5)
  have h32 : (0:ℝ) < x11 := by linear_combination h31 - h10
  have h33 : (1 - u0^(2:ℕ))*x12 = 1 := by linear_combination (rcp_rel ex12 h32.ne') + (-x12)*h10
  have h34 : 2*u0 - 2*u0*x12 + 2*u0^(3:ℕ)*x12 = 0 := zero_of_mul (pow_pos h31 1).ne' (by linear_combination ((-2*u0 + 2*u0^(3:ℕ))*(1 - u0^(2:ℕ))^(0:ℕ)*(((1 - u0^(2:ℕ))*x12)^(0:ℕ)))*h33)
  have h35 : 1 - 2*u0*x12 + u0*x15 + 2*u0^(2:ℕ)*x12 - x15 = 0 := zero_of_mul (pow_pos h29 1).ne' (by linear_combination h34 + ((-1 + u0)*(1 + u0)^(0:ℕ)*(((1 + u0)*x15)^(0:ℕ)))*h30)
  have h36 : 2*u0*u3*x12 - u0*u3*x15 + 2*u0*u4*x12 - u0*u4*x15 - 2*u0^(2:ℕ)*u3*x12 - 2*u0^(2:ℕ)*u4*x12 - u3 + u3*x15 - u4 + u4*x15 = 0 := by linear_combination (-u3 - u4)*h35
  have h37 : y7 = y8 := by linear_combination h26 - ey8 + h36
  exact h37

/-- mixed sum balance -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((2:ℝ) * ((1:ℝ) - (u 0))) * (((n 1) - (s 1)) + ((n 2) - (s 2)))) = ((u 3) + (u 4))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl)]
  exact core2 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 36) (g.valR s u 37) (1:ℝ) _ _ (2:ℝ) _ _ _ _ _ (Graph.row wf s u 0 9 (.bin .mul 4 4) rfl rfl) (Graph.row wf s u 1 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .sub 10 9) rfl rfl) (Graph.row wf s u 3 12 (.una .rcp 11) rfl rfl) (Graph.row wf s u 4 13 (.bin .add 4 10) rfl rfl) (Graph.row wf s u 5 14 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 15 (.una .rcp 13) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 12 21 (.bin .mul 4 12) rfl rfl) (Graph.row wf s u 13 22 (.bin .mul 7 21) rfl rfl) (Graph.row wf s u 14 23 (.bin .mul 8 16) rfl rfl) (Graph.row wf s u 15 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .add 1 24) rfl rfl) (Graph.row wf s u 17 26 (.bin .mul 8 21) rfl rfl) (Graph.row wf s u 18 27 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 19 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 2 28) rfl rfl) (Graph.row wf s u 27 36 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 28 37 (.lit 0x3fdf800000000000 (63) 128) rfl rfl) (h.get 8 ⟨.ge, 4, 36⟩ rfl) (h.get 9 ⟨.le, 4, 37⟩ rfl) (by norm_num) rfl rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core3 (s1 s2 u0 u3 u4 x9 x10 x11 x12 x13 x14 x15 x16 x21 x22 x23 x24 x25 x26 x27 x28 x29 x36 x37 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : ℝ)
    (ex9 : x9 = (u0 * u0))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x10 - x9))
    (ex12 : x12 = x11⁻¹)
    (ex13 : x13 = (u0 + x10))
    (ex14 : x14 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex15 : x15 = x13⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex21 : x21 = (u0 * x12))
    (ex22 : x22 = (u3 * x21))
    (ex23 : x23 = (u4 * x16))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (s1 + x24))
    (ex26 : x26 = (u4 * x21))
    (ex27 : x27 = (u3 * x16))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (s2 + x28))
    (ex36 : x36 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex37 : x37 = ((63:ℤ):ℝ)/((128:ℕ):ℝ))
    (g8 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u0 * u0))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (y1 - y0))
    (ey3 : y3 = (x25 - s1))
    (ey4 : y4 = (x29 - s2))
    (ey5 : y5 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (y2 * y5))
    (ey7 : y7 = (y3 - y4))
    (ey8 : y8 = (y6 * y7))
    (ey9 : y9 = ((3:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey10 : y10 = (u0 * y9))
    (ey11 : y11 = (y10 - y1))
    (ey12 : y12 = (u3 - u4))
    (ey13 : y13 = (y11 * y12))
    : y8 = y13 := by
  have bd0 : (0:ℝ) ≤ u0 := by linear_combination g8 - ex36
  have bd1 : (1:ℝ) ≤ x10 := by rw [ex10]; norm_num
  have bd2 : (1:ℝ) = (0:ℝ) + (1:ℝ) := by norm_num
  have bd3 : (1:ℝ) ≤ x13 := bd2.trans_le ((add_le_add bd0 bd1).trans_eq ex13.symm)
  have bd4 : 0 < (1:ℝ) := by norm_num
  have bd5 : 0 < x13 := lt_of_lt_of_le bd4 bd3
  have bd6 : x13 = 1 + u0 := by norm_num [ex13, ex10] <;> ring
  have bd7 : (1 + u0) * x15 = 1 := by rw [← bd6, ex15]; exact mul_inv_cancel₀ bd5.ne'
  have bd8 : u0 ≤ (63/128:ℝ) := by linear_combination g9 + ex37
  have bd9 : -(63/128:ℝ) ≤ (0:ℝ) := by norm_num
  have bd10 : (63/128:ℝ) ≤ (63/128:ℝ) := by norm_num
  have bd11 : |u0| ≤ (63/128:ℝ) := abs_le.mpr ⟨bd9.trans bd0, bd8.trans bd10⟩
  have bd12 : (63/128:ℝ) * (63/128:ℝ) = (3969/16384:ℝ) := by norm_num
  have bd13 : |x9| ≤ (3969/16384:ℝ) := by rw [ex9, abs_mul]; exact (mul_le_mul bd11 bd11 (abs_nonneg _) ((abs_nonneg _).trans bd11)).trans_eq bd12
  have bd14 : (12415/16384:ℝ) = (1:ℝ) - (3969/16384:ℝ) := by norm_num
  have bd15 : (12415/16384:ℝ) ≤ x11 := bd14.trans_le ((sub_le_sub bd1 ((le_abs_self _).trans bd13)).trans_eq ex11.symm)
  have bd16 : 0 < (12415/16384:ℝ) := by norm_num
  have bd17 : 0 < x11 := lt_of_lt_of_le bd16 bd15
  have bd18 : x11 = 1 - u0^(2:ℕ) := by norm_num [ex11, ex10, ex9] <;> ring
  have bd19 : (1 - u0^(2:ℕ)) * x12 = 1 := by rw [← bd18, ex12]; exact mul_inv_cancel₀ bd17.ne'
  norm_num at ex14 ey1 ey5 ey9
  linear_combination (-1) * ey13 + (-y11) * ey12 + (-u3 + u4) * ey11 + (-2*s1 + 2*s2 + u3 - u4 + 2*x25 - 2*x29) * ey1 + (-u3 + u4) * ey10 + (-u0*u3 + u0*u4) * ey9 + ey8 + (y6) * ey7 + (y3 - y4) * ey6 + (y2*y3 - y2*y4) * ey5 + (-2*y2) * ey4 + (2*y2) * ey3 + (-2*s1 + 2*s2 + 2*x25 - 2*x29) * ey2 + (2*s1 - 2*s2 - 2*x25 + 2*x29) * ey0 + (-2 + 2*u0^(2:ℕ)) * ex29 + (-2 + 2*u0^(2:ℕ)) * ex28 + (-2 + 2*u0^(2:ℕ)) * ex27 + (-2 + 2*u0^(2:ℕ)) * ex26 + (2 - 2*u0^(2:ℕ)) * ex25 + (2 - 2*u0^(2:ℕ)) * ex24 + (2 - 2*u0^(2:ℕ)) * ex23 + (2 - 2*u0^(2:ℕ)) * ex22 + (-2*u0^(2:ℕ)*u3 + 2*u0^(2:ℕ)*u4 + 2*u3 - 2*u4) * ex21 + (2*u0^(2:ℕ)*u3 - 2*u0^(2:ℕ)*u4 - 2*u3 + 2*u4) * ex16 + (2*u0^(2:ℕ)*u3*x15 - 2*u0^(2:ℕ)*u4*x15 - 2*u3*x15 + 2*u4*x15) * ex14 + (u0*u3 - u0*u4 - u3 + u4) * bd7 + (2*u0*u3 - 2*u0*u4) * bd19

/-- mixed difference balance -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((((1:ℝ) - ((u 0) * (u 0))) * (2:ℝ)) * (((n 1) - (s 1)) - ((n 2) - (s 2)))) = ((((u 0) * (3:ℝ)) - (1:ℝ)) * ((u 3) - (u 4)))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 36) (g.valR s u 37) _ (1:ℝ) _ _ _ (2:ℝ) _ _ _ (3:ℝ) _ _ _ _ (Graph.row wf s u 0 9 (.bin .mul 4 4) rfl rfl) (Graph.row wf s u 1 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .sub 10 9) rfl rfl) (Graph.row wf s u 3 12 (.una .rcp 11) rfl rfl) (Graph.row wf s u 4 13 (.bin .add 4 10) rfl rfl) (Graph.row wf s u 5 14 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 15 (.una .rcp 13) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 12 21 (.bin .mul 4 12) rfl rfl) (Graph.row wf s u 13 22 (.bin .mul 7 21) rfl rfl) (Graph.row wf s u 14 23 (.bin .mul 8 16) rfl rfl) (Graph.row wf s u 15 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .add 1 24) rfl rfl) (Graph.row wf s u 17 26 (.bin .mul 8 21) rfl rfl) (Graph.row wf s u 18 27 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 19 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 2 28) rfl rfl) (Graph.row wf s u 27 36 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 28 37 (.lit 0x3fdf800000000000 (63) 128) rfl rfl) (h.get 8 ⟨.ge, 4, 36⟩ rfl) (h.get 9 ⟨.le, 4, 37⟩ rfl) rfl (by norm_num) rfl rfl rfl (by norm_num) rfl rfl rfl (by norm_num) rfl rfl rfl rfl

theorem core4 (s1 s2 u0 u3 u4 x9 x10 x11 x12 x13 x14 x15 x16 x21 x22 x23 x24 x25 x26 x27 x28 x29 x36 x37 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex9 : x9 = (u0 * u0))
    (ex10 : x10 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex11 : x11 = (x10 - x9))
    (ex12 : x12 = x11⁻¹)
    (ex13 : x13 = (u0 + x10))
    (ex14 : x14 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex15 : x15 = x13⁻¹)
    (ex16 : x16 = (x14 * x15))
    (ex21 : x21 = (u0 * x12))
    (ex22 : x22 = (u3 * x21))
    (ex23 : x23 = (u4 * x16))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (s1 + x24))
    (ex26 : x26 = (u4 * x21))
    (ex27 : x27 = (u3 * x16))
    (ex28 : x28 = (x26 + x27))
    (ex29 : x29 = (s2 + x28))
    (ex36 : x36 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex37 : x37 = ((63:ℤ):ℝ)/((128:ℕ):ℝ))
    (g8 : x36 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x37 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x25 - s1))
    (ey1 : y1 = (x29 - s2))
    (ey2 : y2 = (y0 - y1))
    (ey3 : y3 = (y2 * y2))
    (ey4 : y4 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (y3 * y4))
    (ey6 : y6 = (u3 - u4))
    (ey7 : y7 = (y6 * y6))
    : y5 ≤ y7 := by
  have h4 : (0:ℝ) ≤ u0 := by linear_combination g8 - ex36
  have h5 : (0:ℝ) ≤ 63/128 - u0 := by linear_combination g9 + ex37
  have h10 : x11 = 1 - u0^(2:ℕ) := by linear_combination ex11 + ex10 - ex9
  have h11 : x22 = u0*u3*x12 := by linear_combination ex22 + (u3)*ex21
  have h12 : x13 = 1 + u0 := by linear_combination ex13 + ex10
  have h13 : x16 = 1/2*x15 := by linear_combination ex16 + (x15)*ex14
  have h14 : x23 = 1/2*u4*x15 := by linear_combination ex23 + (u4)*h13
  have h15 : x24 = u0*u3*x12 + 1/2*u4*x15 := by linear_combination ex24 + h11 + h14
  have h16 : x25 = s1 + u0*u3*x12 + 1/2*u4*x15 := by linear_combination ex25 + h15
  have h17 : y0 = u0*u3*x12 + 1/2*u4*x15 := by linear_combination ey0 + h16
  have h18 : x26 = u0*u4*x12 := by linear_combination ex26 + (u4)*ex21
  have h19 : x27 = 1/2*u3*x15 := by linear_combination ex27 + (u3)*h13
  have h20 : x28 = u0*u4*x12 + 1/2*u3*x15 := by linear_combination ex28 + h18 + h19
  have h21 : x29 = s2 + u0*u4*x12 + 1/2*u3*x15 := by linear_combination ex29 + h20
  have h22 : y1 = u0*u4*x12 + 1/2*u3*x15 := by linear_combination ey1 + h21
  have h23 : y2 = u0*u3*x12 - u0*u4*x12 - 1/2*u3*x15 + 1/2*u4*x15 := by linear_combination ey2 + h17 - h22
  have h24 : y3 = 2*u0*u3*u4*x12*x15 - u0*u3^(2:ℕ)*x12*x15 - u0*u4^(2:ℕ)*x12*x15 - 2*u0^(2:ℕ)*u3*u4*x12^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*x12^(2:ℕ) + u0^(2:ℕ)*u4^(2:ℕ)*x12^(2:ℕ) - 1/2*u3*u4*x15^(2:ℕ) + 1/4*u3^(2:ℕ)*x15^(2:ℕ) + 1/4*u4^(2:ℕ)*x15^(2:ℕ) := by linear_combination ey3 + (y2)*h23 + (u0*u3*x12 - u0*u4*x12 - 1/2*u3*x15 + 1/2*u4*x15)*h23
  have h25 : y5 = 8*u0*u3*u4*x12*x15 - 4*u0*u3^(2:ℕ)*x12*x15 - 4*u0*u4^(2:ℕ)*x12*x15 - 8*u0^(2:ℕ)*u3*u4*x12^(2:ℕ) + 4*u0^(2:ℕ)*u3^(2:ℕ)*x12^(2:ℕ) + 4*u0^(2:ℕ)*u4^(2:ℕ)*x12^(2:ℕ) - 2*u3*u4*x15^(2:ℕ) + u3^(2:ℕ)*x15^(2:ℕ) + u4^(2:ℕ)*x15^(2:ℕ) := by linear_combination ey5 + (y4)*h24 + (2*u0*u3*u4*x12*x15 - u0*u3^(2:ℕ)*x12*x15 - u0*u4^(2:ℕ)*x12*x15 - 2*u0^(2:ℕ)*u3*u4*x12^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ)*x12^(2:ℕ) + u0^(2:ℕ)*u4^(2:ℕ)*x12^(2:ℕ) - 1/2*u3*u4*x15^(2:ℕ) + 1/4*u3^(2:ℕ)*x15^(2:ℕ) + 1/4*u4^(2:ℕ)*x15^(2:ℕ))*ey4
  have h26 : y7 = -2*u3*u4 + u3^(2:ℕ) + u4^(2:ℕ) := by linear_combination ey7 + (y6)*ey6 + (u3 - u4)*ey6
  have h27 : (0:ℝ) < x10 := by linear_combination -ex10
  have h28 : (0:ℝ) < x13 := by linear_combination h4 + h27 - ex13
  have h29 : (0:ℝ) < 1 + u0 := by linear_combination h28 + h12
  have h30 : (1 + u0)*x15 = 1 := by linear_combination (rcp_rel ex15 h28.ne') + (-x15)*h12
  have h31 : (0:ℝ) < 1 - u0^(2:ℕ) := by linear_combination 63/128*h5 + (mul_nonneg h4 h5)
  have h32 : (0:ℝ) < x11 := by linear_combination h31 - h10
  have h33 : (1 - u0^(2:ℕ))*x12 = 1 := by linear_combination (rcp_rel ex12 h32.ne') + (-x12)*h10
  have h34 : (0:ℝ) ≤ 6 - 11*u0 + u0^(3:ℕ) := by linear_combination 11*h5 + (pow_nonneg h4 3)
  have h35 : (0:ℝ) ≤ 22*u0*u3*u4 - 11*u0*u3^(2:ℕ) - 11*u0*u4^(2:ℕ) - 2*u0^(3:ℕ)*u3*u4 + u0^(3:ℕ)*u3^(2:ℕ) + u0^(3:ℕ)*u4^(2:ℕ) - 12*u3*u4 + 6*u3^(2:ℕ) + 6*u4^(2:ℕ) := by linear_combination (mul_nonneg (sq_nonneg (u3 - u4)) h34)
  have h36 : (0:ℝ) ≤ -2*u0*u3*u4 + u0*u3^(2:ℕ) + u0*u4^(2:ℕ) + 32*u0^(2:ℕ)*u3*u4 - 16*u0^(2:ℕ)*u3^(2:ℕ) - 16*u0^(2:ℕ)*u4^(2:ℕ) + 20*u0^(3:ℕ)*u3*u4 - 10*u0^(3:ℕ)*u3^(2:ℕ) - 10*u0^(3:ℕ)*u4^(2:ℕ) - 4*u0^(4:ℕ)*u3*u4 + 2*u0^(4:ℕ)*u3^(2:ℕ) + 2*u0^(4:ℕ)*u4^(2:ℕ) - 2*u0^(5:ℕ)*u3*u4 + u0^(5:ℕ)*u3^(2:ℕ) + u0^(5:ℕ)*u4^(2:ℕ) - 12*u3*u4 + 6*u3^(2:ℕ) + 6*u4^(2:ℕ) := by linear_combination (mul_nonneg (sq_nonneg (1 + u0)) h35)
  have h37 : (0:ℝ) ≤ -12*u0*u3*u4 + 6*u0*u3^(2:ℕ) + 6*u0*u4^(2:ℕ) - 2*u0^(2:ℕ)*u3*u4 + u0^(2:ℕ)*u3^(2:ℕ) + u0^(2:ℕ)*u4^(2:ℕ) + 32*u0^(3:ℕ)*u3*u4 - 16*u0^(3:ℕ)*u3^(2:ℕ) - 16*u0^(3:ℕ)*u4^(2:ℕ) + 20*u0^(4:ℕ)*u3*u4 - 10*u0^(4:ℕ)*u3^(2:ℕ) - 10*u0^(4:ℕ)*u4^(2:ℕ) - 4*u0^(5:ℕ)*u3*u4 + 2*u0^(5:ℕ)*u3^(2:ℕ) + 2*u0^(5:ℕ)*u4^(2:ℕ) - 2*u0^(6:ℕ)*u3*u4 + u0^(6:ℕ)*u3^(2:ℕ) + u0^(6:ℕ)*u4^(2:ℕ) := by linear_combination (mul_nonneg h4 h36)
  have h38 : (0:ℝ) ≤ -4*u0*u3*u4 - 8*u0*u3*u4*x12 + 2*u0*u3^(2:ℕ) + 4*u0*u3^(2:ℕ)*x12 + 2*u0*u4^(2:ℕ) + 4*u0*u4^(2:ℕ)*x12 - 2*u0^(2:ℕ)*u3*u4 - 8*u0^(2:ℕ)*u3*u4*x12 + 8*u0^(2:ℕ)*u3*u4*x12^(2:ℕ) + u0^(2:ℕ)*u3^(2:ℕ) + 4*u0^(2:ℕ)*u3^(2:ℕ)*x12 - 4*u0^(2:ℕ)*u3^(2:ℕ)*x12^(2:ℕ) + u0^(2:ℕ)*u4^(2:ℕ) + 4*u0^(2:ℕ)*u4^(2:ℕ)*x12 - 4*u0^(2:ℕ)*u4^(2:ℕ)*x12^(2:ℕ) + 16*u0^(3:ℕ)*u3*u4*x12^(2:ℕ) - 8*u0^(3:ℕ)*u3^(2:ℕ)*x12^(2:ℕ) - 8*u0^(3:ℕ)*u4^(2:ℕ)*x12^(2:ℕ) + 8*u0^(4:ℕ)*u3*u4*x12^(2:ℕ) - 4*u0^(4:ℕ)*u3^(2:ℕ)*x12^(2:ℕ) - 4*u0^(4:ℕ)*u4^(2:ℕ)*x12^(2:ℕ) := nonneg_of_mul (pow_pos h31 2) (by linear_combination h37 + (-((8*u0^(2:ℕ)*u3*u4 - 4*u0^(2:ℕ)*u3^(2:ℕ) - 4*u0^(2:ℕ)*u4^(2:ℕ) + 16*u0^(3:ℕ)*u3*u4 - 8*u0^(3:ℕ)*u3^(2:ℕ) - 8*u0^(3:ℕ)*u4^(2:ℕ) + 8*u0^(4:ℕ)*u3*u4 - 4*u0^(4:ℕ)*u3^(2:ℕ) - 4*u0^(4:ℕ)*u4^(2:ℕ))*(1 - u0^(2:ℕ))^(0:ℕ)*(((1 - u0^(2:ℕ))*x12)^(0:ℕ) + ((1 - u0^(2:ℕ))*x12)^(1:ℕ)) + (-8*u0*u3*u4 + 4*u0*u3^(2:ℕ) + 4*u0*u4^(2:ℕ) - 8*u0^(2:ℕ)*u3*u4 + 4*u0^(2:ℕ)*u3^(2:ℕ) + 4*u0^(2:ℕ)*u4^(2:ℕ))*(1 - u0^(2:ℕ))^(1:ℕ)*(((1 - u0^(2:ℕ))*x12)^(0:ℕ))))*h33)
  have h39 : (0:ℝ) ≤ -8*u0*u3*u4*x12*x15 + 4*u0*u3^(2:ℕ)*x12*x15 + 4*u0*u4^(2:ℕ)*x12*x15 + 8*u0^(2:ℕ)*u3*u4*x12^(2:ℕ) - 4*u0^(2:ℕ)*u3^(2:ℕ)*x12^(2:ℕ) - 4*u0^(2:ℕ)*u4^(2:ℕ)*x12^(2:ℕ) - 2*u3*u4 + 2*u3*u4*x15^(2:ℕ) + u3^(2:ℕ) - u3^(2:ℕ)*x15^(2:ℕ) + u4^(2:ℕ) - u4^(2:ℕ)*x15^(2:ℕ) := nonneg_of_mul (pow_pos h29 2) (by linear_combination h38 + (-((-8*u0*u3*u4*x12 + 4*u0*u3^(2:ℕ)*x12 + 4*u0*u4^(2:ℕ)*x12)*(1 + u0)^(1:ℕ)*(((1 + u0)*x15)^(0:ℕ)) + (2*u3*u4 - u3^(2:ℕ) - u4^(2:ℕ))*(1 + u0)^(0:ℕ)*(((1 + u0)*x15)^(0:ℕ) + ((1 + u0)*x15)^(1:ℕ))))*h30)
  have h40 : y5 ≤ y7 := by linear_combination h39 + h25 - h26
  exact h40

/-- mixed difference contraction -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((((n 1) - (s 1)) - ((n 2) - (s 2))) * (((n 1) - (s 1)) - ((n 2) - (s 2)))) * (4:ℝ)) ≤ (((u 3) - (u 4)) * ((u 3) - (u 4)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl)]
  exact core4 (g.valR s u 1) (g.valR s u 2) (g.valR s u 4) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 36) (g.valR s u 37) _ _ _ _ (4:ℝ) _ _ _ (Graph.row wf s u 0 9 (.bin .mul 4 4) rfl rfl) (Graph.row wf s u 1 10 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 2 11 (.bin .sub 10 9) rfl rfl) (Graph.row wf s u 3 12 (.una .rcp 11) rfl rfl) (Graph.row wf s u 4 13 (.bin .add 4 10) rfl rfl) (Graph.row wf s u 5 14 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 6 15 (.una .rcp 13) rfl rfl) (Graph.row wf s u 7 16 (.bin .mul 14 15) rfl rfl) (Graph.row wf s u 12 21 (.bin .mul 4 12) rfl rfl) (Graph.row wf s u 13 22 (.bin .mul 7 21) rfl rfl) (Graph.row wf s u 14 23 (.bin .mul 8 16) rfl rfl) (Graph.row wf s u 15 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 16 25 (.bin .add 1 24) rfl rfl) (Graph.row wf s u 17 26 (.bin .mul 8 21) rfl rfl) (Graph.row wf s u 18 27 (.bin .mul 7 16) rfl rfl) (Graph.row wf s u 19 28 (.bin .add 26 27) rfl rfl) (Graph.row wf s u 20 29 (.bin .add 2 28) rfl rfl) (Graph.row wf s u 27 36 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 28 37 (.lit 0x3fdf800000000000 (63) 128) rfl rfl) (h.get 8 ⟨.ge, 4, 36⟩ rfl) (h.get 9 ⟨.le, 4, 37⟩ rfl) rfl rfl rfl rfl (by norm_num) rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 9 31])
def gStep : StepCert := ⟨100, gPlan, [(0, 787767, 59), (1, 298349, 58), (2, 298349, 58), (3, 787767, 59)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(787767, 59), (298349, 58), (298349, 58), (787767, 59)], [], 1, [(787767, 59), (298349, 58), (298349, 58), (787767, 59)], []⟩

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
def stepSource : Source := ⟨4, 5, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .bin .mul 4 4,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .sub 10 9,
    .una .rcp 11,
    .bin .add 4 10,
    .lit 0x3fe0000000000000 (1) 2,
    .una .rcp 13,
    .bin .mul 14 15,
    .bin .mul 4 12,
    .bin .mul 5 12,
    .bin .mul 6 16,
    .bin .add 18 19,
    .bin .add 0 20,
    .bin .mul 7 17,
    .bin .mul 8 16,
    .bin .add 22 23,
    .bin .add 1 24,
    .bin .mul 8 17,
    .bin .mul 7 16,
    .bin .add 26 27,
    .bin .add 2 28,
    .bin .mul 6 12,
    .bin .mul 5 16,
    .bin .add 30 31,
    .bin .add 3 32,
    .lit 0xc0a0000000000000 (-2048) 1,
    .lit 0x40a0000000000000 (2048) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fdf800000000000 (63) 128,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4090000000000000 (1024) 1],
  [21, 25, 29, 33], [⟨.ge, 0, 34⟩, ⟨.le, 0, 35⟩, ⟨.ge, 1, 34⟩, ⟨.le, 1, 35⟩, ⟨.ge, 2, 34⟩, ⟨.le, 2, 35⟩, ⟨.ge, 3, 34⟩, ⟨.le, 3, 35⟩, ⟨.ge, 4, 36⟩, ⟨.le, 4, 37⟩, ⟨.ge, 5, 38⟩, ⟨.le, 5, 39⟩, ⟨.ge, 6, 38⟩, ⟨.le, 6, 39⟩, ⟨.ge, 7, 38⟩, ⟨.le, 7, 39⟩, ⟨.ge, 8, 38⟩, ⟨.le, 8, 39⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
