import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨4, 19, [
    .bin .sub 4 8,
    .bin .sub 12 16,
    .una .rcp 21,
    .bin .mul 20 25,
    .una .rcp 22,
    .bin .mul 20 27,
    .bin .mul 23 26,
    .bin .add 0 29,
    .bin .mul 24 28,
    .bin .add 30 31,
    .bin .sub 5 9,
    .bin .sub 14 18,
    .bin .mul 26 33,
    .bin .add 1 35,
    .bin .mul 28 34,
    .bin .add 36 37,
    .bin .sub 13 17,
    .bin .sub 6 10,
    .bin .mul 26 40,
    .bin .add 2 41,
    .bin .mul 28 39,
    .bin .add 42 43,
    .bin .sub 7 11,
    .bin .sub 15 19,
    .bin .mul 26 45,
    .bin .add 3 47,
    .bin .mul 28 46,
    .bin .add 48 49,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3fa0000000000000 (1) 32],
  [32, 38, 44, 50], [⟨.ge, 0, 51⟩, ⟨.le, 0, 52⟩, ⟨.ge, 1, 53⟩, ⟨.le, 1, 54⟩, ⟨.ge, 2, 53⟩, ⟨.le, 2, 54⟩, ⟨.ge, 3, 52⟩, ⟨.le, 3, 55⟩, ⟨.ge, 4, 56⟩, ⟨.le, 4, 52⟩, ⟨.ge, 5, 56⟩, ⟨.le, 5, 52⟩, ⟨.ge, 6, 56⟩, ⟨.le, 6, 52⟩, ⟨.ge, 7, 56⟩, ⟨.le, 7, 52⟩, ⟨.ge, 8, 56⟩, ⟨.le, 8, 52⟩, ⟨.ge, 9, 56⟩, ⟨.le, 9, 52⟩, ⟨.ge, 10, 56⟩, ⟨.le, 10, 52⟩, ⟨.ge, 11, 56⟩, ⟨.le, 11, 52⟩, ⟨.ge, 12, 56⟩, ⟨.le, 12, 52⟩, ⟨.ge, 13, 56⟩, ⟨.le, 13, 52⟩, ⟨.ge, 14, 56⟩, ⟨.le, 14, 52⟩, ⟨.ge, 15, 56⟩, ⟨.le, 15, 52⟩, ⟨.ge, 16, 56⟩, ⟨.le, 16, 52⟩, ⟨.ge, 17, 56⟩, ⟨.le, 17, 52⟩, ⟨.ge, 18, 56⟩, ⟨.le, 18, 52⟩, ⟨.ge, 19, 56⟩, ⟨.le, 19, 52⟩, ⟨.ge, 20, 57⟩, ⟨.le, 20, 58⟩, ⟨.ge, 21, 54⟩, ⟨.le, 21, 52⟩, ⟨.ge, 22, 54⟩, ⟨.le, 22, 52⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 214, 234, 49, [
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
    .ldF 230 7 0,
    .ldF 231 7 8,
    .ldF 232 7 16,
    .ldF 233 7 24,
    .cvta 13 2,
    .madw 15 1 152 13,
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
    .ldF 47 15 144,
    .bin .sub 48 29 33,
    .bin .sub 51 37 41,
    .una .rcp 54 46,
    .bin .mul 56 45 54,
    .una .rcp 59 47,
    .bin .mul 61 45 59,
    .bin .mul 64 48 56,
    .bin .mul 67 51 61,
    .bin .sub 70 30 34,
    .bin .sub 73 39 43,
    .bin .mul 76 56 70,
    .bin .mul 79 61 73,
    .bin .sub 82 38 42,
    .bin .sub 85 31 35,
    .bin .mul 88 56 85,
    .bin .mul 91 61 82,
    .bin .sub 94 32 36,
    .bin .sub 97 40 44,
    .bin .mul 100 56 94,
    .bin .mul 103 61 97,
    .immF 167 13835058055282163712,
    .bit .ge 15 29 167,
    .imm32 213 1,
    .and32 16 213 15,
    .immF 181 4611686018427387904,
    .bit .le 19 29 181,
    .and32 20 16 19,
    .bit .ge 23 30 167,
    .and32 24 20 23,
    .bit .le 27 30 181,
    .and32 28 24 27,
    .bit .ge 31 31 167,
    .and32 32 28 31,
    .bit .le 35 31 181,
    .and32 36 32 35,
    .bit .ge 39 32 167,
    .and32 40 36 39,
    .bit .le 43 32 181,
    .and32 44 40 43,
    .bit .ge 47 33 167,
    .and32 48 44 47,
    .bit .le 51 33 181,
    .and32 52 48 51,
    .bit .ge 55 34 167,
    .and32 56 52 55,
    .bit .le 59 34 181,
    .and32 60 56 59,
    .bit .ge 63 35 167,
    .and32 64 60 63,
    .bit .le 67 35 181,
    .and32 68 64 67,
    .bit .ge 71 36 167,
    .and32 72 68 71,
    .bit .le 75 36 181,
    .and32 76 72 75,
    .bit .ge 79 37 167,
    .and32 80 76 79,
    .bit .le 83 37 181,
    .and32 84 80 83,
    .bit .ge 87 38 167,
    .and32 88 84 87,
    .bit .le 91 38 181,
    .and32 92 88 91,
    .bit .ge 95 39 167,
    .and32 96 92 95,
    .bit .le 99 39 181,
    .and32 100 96 99,
    .bit .ge 103 40 167,
    .and32 104 100 103,
    .bit .le 107 40 181,
    .and32 108 104 107,
    .bit .ge 111 41 167,
    .and32 112 108 111,
    .bit .le 115 41 181,
    .and32 116 112 115,
    .bit .ge 119 42 167,
    .and32 120 116 119,
    .bit .le 123 42 181,
    .and32 124 120 123,
    .bit .ge 127 43 167,
    .and32 128 124 127,
    .bit .le 131 43 181,
    .and32 132 128 131,
    .bit .ge 135 44 167,
    .and32 136 132 135,
    .bit .le 139 44 181,
    .and32 140 136 139,
    .immF 171 4575657221408423936,
    .bit .ge 143 45 171,
    .and32 144 140 143,
    .immF 173 4584664420663164928,
    .bit .le 147 45 173,
    .and32 148 144 147,
    .immF 179 4602678819172646912,
    .bit .ge 151 46 179,
    .and32 152 148 151,
    .bit .le 155 46 181,
    .and32 156 152 155,
    .bit .ge 159 47 179,
    .and32 160 156 159,
    .bit .le 163 47 181,
    .and32 164 160 163,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 213 1,
    .imm32 211 0,
    .movF 226 233,
    .movF 227 232,
    .movF 228 231,
    .movF 229 230], .next⟩,
  ⟨some 3, true, [
    .and32 170 213 164,
    .bin .add 182 229 64,
    .bin .add 230 182 67,
    .bin .add 188 228 76,
    .bin .add 231 188 79,
    .bin .add 194 227 88,
    .bin .add 232 194 91,
    .bin .add 200 226 100,
    .bin .add 233 200 103,
    .immF 207 4607182418800017408,
    .bit .ge 173 229 207,
    .and32 174 170 173,
    .immF 219 4611686018427387904,
    .bit .le 177 229 219,
    .and32 178 174 177,
    .immF 215 13826050856027422720,
    .bit .ge 181 228 215,
    .and32 182 178 181,
    .immF 217 4602678819172646912,
    .bit .le 185 228 217,
    .and32 186 182 185,
    .bit .ge 189 227 215,
    .and32 190 186 189,
    .bit .le 193 227 217,
    .and32 194 190 193,
    .bit .ge 197 226 219,
    .and32 198 194 197,
    .immF 221 4616189618054758400,
    .bit .le 201 226 221,
    .and32 213 198 201,
    .add32 211 211 1,
    .setpR .lt 3 211 8,
    .movF 226 233,
    .movF 227 232,
    .movF 228 231,
    .movF 229 230], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 36 3,
    .madw 38 1 32 36,
    .cvta 40 4,
    .madw 42 1 4 40,
    .stF 38 0 230,
    .stF 38 8 231,
    .stF 38 16 232,
    .stF 38 24 233,
    .st32 42 0 213], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 37, 39, 40, 41, 43, 45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 37, 39, 40, 41, 43, 45, 46, 47, 49, 0, 8, 0, 0, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 0, 40, 0, 0, 41, 0, 0, 42, 0, 43, 0, 44, 0, 45, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 30, 32, 36, 38, 42, 44, 48, 50, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(229, (.val 0)), (64, (.val 29)), (67, (.val 31)), (228, (.val 1)), (76, (.val 35)), (79, (.val 37)), (227, (.val 2)), (88, (.val 41)), (91, (.val 43)), (226, (.val 3)), (100, (.val 47)), (103, (.val 49))], [(213, (.flg true 0)), (164, (.flg false 70368744177408)), (211, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(230, (.val 0)), (231, (.val 1)), (232, (.val 2)), (233, (.val 3))], [(1, .env), (213, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u16 u17 u18 x54 y0 y1 y2 y3 y4 y5 : ℝ)
    (ex54 : x54 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g42 : x54 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g44 : x54 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = u17⁻¹)
    (ey1 : y1 = (u16 * y0))
    (ey2 : y2 = (u17 * y1))
    (ey3 : y3 = u18⁻¹)
    (ey4 : y4 = (u16 * y3))
    (ey5 : y5 = (u18 * y4))
    : y2 = y5 := by
  have bd0 : (1/2:ℝ) ≤ u18 := by linear_combination g44 - ex54
  have bd1 : 0 < (1/2:ℝ) := by norm_num
  have bd2 : 0 < u18 := lt_of_lt_of_le bd1 bd0
  have bd3 : u18 * y3 = 1 := by rw [ey3]; exact mul_inv_cancel₀ bd2.ne'
  have bd4 : (1/2:ℝ) ≤ u17 := by linear_combination g42 - ex54
  have bd5 : 0 < u17 := lt_of_lt_of_le bd1 bd4
  have bd6 : u17 * y0 = 1 := by rw [ey0]; exact mul_inv_cancel₀ bd5.ne'
  linear_combination (-1) * ey5 + (-u18) * ey4 + (-u16) * bd3 + ey2 + (u17) * ey1 + (u16) * bd6

/-- common time increment -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((u 17) * ((u 16) * (u 17)⁻¹)) = ((u 18) * ((u 16) * (u 18)⁻¹))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 18 22 rfl rfl)]
  exact core0 (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 54) _ _ _ _ _ _ (Graph.row wf s u 31 54 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 42 ⟨.ge, 21, 54⟩ rfl) (h.get 44 ⟨.ge, 22, 54⟩ rfl) rfl rfl rfl rfl rfl rfl

theorem core1 (s0 u0 u4 u8 u12 u16 u17 u18 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x54 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex23 : x23 = (u0 - u4))
    (ex24 : x24 = (u8 - u12))
    (ex25 : x25 = u17⁻¹)
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = u18⁻¹)
    (ex28 : x28 = (u16 * x27))
    (ex29 : x29 = (x23 * x26))
    (ex30 : x30 = (s0 + x29))
    (ex31 : x31 = (x24 * x28))
    (ex32 : x32 = (x30 + x31))
    (ex54 : x54 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g42 : x54 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g44 : x54 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x32 - s0))
    (ey1 : y1 = (u17 * u18))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u0 - u4))
    (ey4 : y4 = (u8 - u12))
    (ey5 : y5 = (u17 * y4))
    (ey6 : y6 = (u18 * y3))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (u16 * y7))
    : y2 = y8 := by
  have bd0 : (1/2:ℝ) ≤ u18 := by linear_combination g44 - ex54
  have bd1 : 0 < (1/2:ℝ) := by norm_num
  have bd2 : 0 < u18 := lt_of_lt_of_le bd1 bd0
  have bd3 : u18 * x27 = 1 := by rw [ex27]; exact mul_inv_cancel₀ bd2.ne'
  have bd4 : (1/2:ℝ) ≤ u17 := by linear_combination g42 - ex54
  have bd5 : 0 < u17 := lt_of_lt_of_le bd1 bd4
  have bd6 : u17 * x25 = 1 := by rw [ex25]; exact mul_inv_cancel₀ bd5.ne'
  linear_combination (-1) * ey8 + (-u16) * ey7 + (-u16) * ey6 + (-u16) * ey5 + (-u16*u17) * ey4 + (-u16*u18) * ey3 + ey2 + (y0) * ey1 + (u17*u18) * ey0 + (u17*u18) * ex32 + (u17*u18) * ex31 + (u17*u18) * ex30 + (u17*u18) * ex29 + (u17*u18*x24) * ex28 + (u16*u17*x24) * bd3 + (u17*u18*x23) * ex26 + (u16*u18*x23) * bd6 + (u16*u17) * ex24 + (u16*u18) * ex23

/-- area balance 0 -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((n 0) - (s 0)) * ((u 17) * (u 18))) = ((u 16) * (((u 17) * ((u 8) - (u 12))) + ((u 18) * ((u 0) - (u 4)))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.input wf s u 18 22 rfl rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 8 12 rfl rfl), ← (Graph.input wf s u 12 16 rfl rfl), ← (Graph.input wf s u 0 4 rfl rfl), ← (Graph.input wf s u 4 8 rfl rfl)]
  exact core1 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 54) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 23 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 24 (.bin .sub 12 16) rfl rfl) (Graph.row wf s u 2 25 (.una .rcp 21) rfl rfl) (Graph.row wf s u 3 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 4 27 (.una .rcp 22) rfl rfl) (Graph.row wf s u 5 28 (.bin .mul 20 27) rfl rfl) (Graph.row wf s u 6 29 (.bin .mul 23 26) rfl rfl) (Graph.row wf s u 7 30 (.bin .add 0 29) rfl rfl) (Graph.row wf s u 8 31 (.bin .mul 24 28) rfl rfl) (Graph.row wf s u 9 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 31 54 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 42 ⟨.ge, 21, 54⟩ rfl) (h.get 44 ⟨.ge, 22, 54⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s0 u0 u4 u8 u12 u16 u17 u18 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x52 x54 x56 x57 x58 y0 y1 y2 : ℝ)
    (ex23 : x23 = (u0 - u4))
    (ex24 : x24 = (u8 - u12))
    (ex25 : x25 = u17⁻¹)
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = u18⁻¹)
    (ex28 : x28 = (u16 * x27))
    (ex29 : x29 = (x23 * x26))
    (ex30 : x30 = (s0 + x29))
    (ex31 : x31 = (x24 * x28))
    (ex32 : x32 = (x30 + x31))
    (ex52 : x52 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex56 : x56 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex57 : x57 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex58 : x58 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g8 : x56 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g9 : u0 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g16 : x56 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g17 : u4 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g24 : x56 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g25 : u8 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g32 : x56 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g33 : u12 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g40 : x57 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g41 : u16 ≤ x58 + ((0:ℕ):ℝ)/2^0)
    (g42 : x54 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g44 : x54 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x32 - s0))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    : y1 ≤ y2 := by
  have bd0 : (-2:ℝ) ≤ u0 := by linear_combination g8 - ex56
  have bd1 : u0 ≤ (2:ℝ) := by linear_combination g9 + ex52
  have bd2 : -(2:ℝ) ≤ (-2:ℝ) := by norm_num
  have bd3 : (2:ℝ) ≤ (2:ℝ) := by norm_num
  have bd4 : |u0| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd0, bd1.trans bd3⟩
  have bd5 : (1/128:ℝ) ≤ u16 := by linear_combination g40 - ex57
  have bd6 : u16 ≤ (1/32:ℝ) := by linear_combination g41 + ex58
  have bd7 : -(1/32:ℝ) ≤ (1/128:ℝ) := by norm_num
  have bd8 : (1/32:ℝ) ≤ (1/32:ℝ) := by norm_num
  have bd9 : |u16| ≤ (1/32:ℝ) := abs_le.mpr ⟨bd7.trans bd5, bd6.trans bd8⟩
  have bd10 : (2:ℝ) * (1/32:ℝ) = (1/16:ℝ) := by norm_num
  have bd11 : |(u0 * u16)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd4 bd9 (abs_nonneg _) ((abs_nonneg _).trans bd4)).trans_eq bd10
  have bd12 : (1/2:ℝ) ≤ u17 := by linear_combination g42 - ex54
  have bd13 : 0 < (1/2:ℝ) := by norm_num
  have bd14 : 1 / (1/2:ℝ) = (2:ℝ) := by norm_num
  have bd15 : |x25| ≤ (2:ℝ) := by rw [ex25, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd13 (bd12.trans (le_abs_self _))).trans_eq bd14
  have bd16 : (1/16:ℝ) * (2:ℝ) = (1/8:ℝ) := by norm_num
  have bd17 : |((u0 * u16) * x25)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd11 bd15 (abs_nonneg _) ((abs_nonneg _).trans bd11)).trans_eq bd16
  have bd18 : (-2:ℝ) ≤ u12 := by linear_combination g32 - ex56
  have bd19 : u12 ≤ (2:ℝ) := by linear_combination g33 + ex52
  have bd20 : |u12| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd18, bd19.trans bd3⟩
  have bd21 : |(u12 * u16)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd20 bd9 (abs_nonneg _) ((abs_nonneg _).trans bd20)).trans_eq bd10
  have bd22 : (1/2:ℝ) ≤ u18 := by linear_combination g44 - ex54
  have bd23 : |x27| ≤ (2:ℝ) := by rw [ex27, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd13 (bd22.trans (le_abs_self _))).trans_eq bd14
  have bd24 : |((u12 * u16) * x27)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd21 bd23 (abs_nonneg _) ((abs_nonneg _).trans bd21)).trans_eq bd16
  have bd25 : (-2:ℝ) ≤ u4 := by linear_combination g16 - ex56
  have bd26 : u4 ≤ (2:ℝ) := by linear_combination g17 + ex52
  have bd27 : |u4| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd25, bd26.trans bd3⟩
  have bd28 : (1/32:ℝ) * (2:ℝ) = (1/16:ℝ) := by norm_num
  have bd29 : |(u16 * u4)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd9 bd27 (abs_nonneg _) ((abs_nonneg _).trans bd9)).trans_eq bd28
  have bd30 : |((u16 * u4) * x25)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd29 bd15 (abs_nonneg _) ((abs_nonneg _).trans bd29)).trans_eq bd16
  have bd31 : (-2:ℝ) ≤ u8 := by linear_combination g24 - ex56
  have bd32 : u8 ≤ (2:ℝ) := by linear_combination g25 + ex52
  have bd33 : |u8| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd31, bd32.trans bd3⟩
  have bd34 : |(u16 * u8)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd9 bd33 (abs_nonneg _) ((abs_nonneg _).trans bd9)).trans_eq bd28
  have bd35 : |((u16 * u8) * x27)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd34 bd23 (abs_nonneg _) ((abs_nonneg _).trans bd34)).trans_eq bd16
  have bd36 : y0 = u0*u16*x25 - u12*u16*x27 - u16*u4*x25 + u16*u8*x27 := by norm_num [ey0, ex32, ex31, ex30, ex29, ex28, ex26, ex24, ex23] <;> ring
  have bd37 : -(1/2:ℝ) ≤ y0 := by linear_combination -bd36 + (1:ℝ) * (abs_le.mp bd17).1 + (1:ℝ) * (abs_le.mp bd24).2 + (1:ℝ) * (abs_le.mp bd30).2 + (1:ℝ) * (abs_le.mp bd35).1
  have bd38 : y0 ≤ (1/2:ℝ) := by linear_combination bd36 + (1:ℝ) * (abs_le.mp bd17).2 + (1:ℝ) * (abs_le.mp bd24).1 + (1:ℝ) * (abs_le.mp bd30).1 + (1:ℝ) * (abs_le.mp bd35).2
  have bd39 : |y0| ≤ (1/2:ℝ) := abs_le.mpr ⟨bd37, bd38⟩
  have bd40 : y0 * y0 ≤ (1/2:ℝ) * (1/2:ℝ) := by simpa only [← pow_two, sq_abs] using mul_le_mul bd39 bd39 (abs_nonneg _) ((abs_nonneg _).trans bd39)
  rw [ey1, ey2]
  exact bd40.trans (by norm_num)

/-- squared increment 0 -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 0) - (s 0)) * ((n 0) - (s 0))) ≤ (1/4:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 0 rfl)]
  exact core2 (g.valR s u 0) (g.valR s u 4) (g.valR s u 8) (g.valR s u 12) (g.valR s u 16) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 52) (g.valR s u 54) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) _ _ (1/4:ℝ) (Graph.row wf s u 0 23 (.bin .sub 4 8) rfl rfl) (Graph.row wf s u 1 24 (.bin .sub 12 16) rfl rfl) (Graph.row wf s u 2 25 (.una .rcp 21) rfl rfl) (Graph.row wf s u 3 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 4 27 (.una .rcp 22) rfl rfl) (Graph.row wf s u 5 28 (.bin .mul 20 27) rfl rfl) (Graph.row wf s u 6 29 (.bin .mul 23 26) rfl rfl) (Graph.row wf s u 7 30 (.bin .add 0 29) rfl rfl) (Graph.row wf s u 8 31 (.bin .mul 24 28) rfl rfl) (Graph.row wf s u 9 32 (.bin .add 30 31) rfl rfl) (Graph.row wf s u 29 52 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 31 54 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 33 56 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 34 57 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 35 58 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 8 ⟨.ge, 4, 56⟩ rfl) (h.get 9 ⟨.le, 4, 52⟩ rfl) (h.get 16 ⟨.ge, 8, 56⟩ rfl) (h.get 17 ⟨.le, 8, 52⟩ rfl) (h.get 24 ⟨.ge, 12, 56⟩ rfl) (h.get 25 ⟨.le, 12, 52⟩ rfl) (h.get 32 ⟨.ge, 16, 56⟩ rfl) (h.get 33 ⟨.le, 16, 52⟩ rfl) (h.get 40 ⟨.ge, 20, 57⟩ rfl) (h.get 41 ⟨.le, 20, 58⟩ rfl) (h.get 42 ⟨.ge, 21, 54⟩ rfl) (h.get 44 ⟨.ge, 22, 54⟩ rfl) rfl rfl (by norm_num)

theorem core3 (s1 u1 u5 u10 u14 u16 u17 u18 x25 x26 x27 x28 x33 x34 x35 x36 x37 x38 x54 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex25 : x25 = u17⁻¹)
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = u18⁻¹)
    (ex28 : x28 = (u16 * x27))
    (ex33 : x33 = (u1 - u5))
    (ex34 : x34 = (u10 - u14))
    (ex35 : x35 = (x26 * x33))
    (ex36 : x36 = (s1 + x35))
    (ex37 : x37 = (x28 * x34))
    (ex38 : x38 = (x36 + x37))
    (ex54 : x54 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g42 : x54 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g44 : x54 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u17 * u18))
    (ey1 : y1 = (x38 - s1))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u1 - u5))
    (ey4 : y4 = (u10 - u14))
    (ey5 : y5 = (u17 * y4))
    (ey6 : y6 = (u18 * y3))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (u16 * y7))
    : y2 = y8 := by
  have bd0 : (1/2:ℝ) ≤ u18 := by linear_combination g44 - ex54
  have bd1 : 0 < (1/2:ℝ) := by norm_num
  have bd2 : 0 < u18 := lt_of_lt_of_le bd1 bd0
  have bd3 : u18 * x27 = 1 := by rw [ex27]; exact mul_inv_cancel₀ bd2.ne'
  have bd4 : (1/2:ℝ) ≤ u17 := by linear_combination g42 - ex54
  have bd5 : 0 < u17 := lt_of_lt_of_le bd1 bd4
  have bd6 : u17 * x25 = 1 := by rw [ex25]; exact mul_inv_cancel₀ bd5.ne'
  linear_combination (-1) * ey8 + (-u16) * ey7 + (-u16) * ey6 + (-u16) * ey5 + (-u16*u17) * ey4 + (-u16*u18) * ey3 + ey2 + (y0) * ey1 + (-s1 + x38) * ey0 + (u17*u18) * ex38 + (u17*u18) * ex37 + (u17*u18) * ex36 + (u17*u18) * ex35 + (u17*u18*x28) * ex34 + (u17*u18*x26) * ex33 + (u10*u17*u18 - u14*u17*u18) * ex28 + (u10*u16*u17 - u14*u16*u17) * bd3 + (u1*u17*u18 - u17*u18*u5) * ex26 + (u1*u16*u18 - u16*u18*u5) * bd6

/-- area balance 1 -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((u 17) * (u 18)) * ((n 1) - (s 1))) = ((u 16) * (((u 17) * ((u 10) - (u 14))) + ((u 18) * ((u 1) - (u 5)))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.input wf s u 18 22 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 10 14 rfl rfl), ← (Graph.input wf s u 14 18 rfl rfl), ← (Graph.input wf s u 1 5 rfl rfl), ← (Graph.input wf s u 5 9 rfl rfl)]
  exact core3 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 54) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 2 25 (.una .rcp 21) rfl rfl) (Graph.row wf s u 3 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 4 27 (.una .rcp 22) rfl rfl) (Graph.row wf s u 5 28 (.bin .mul 20 27) rfl rfl) (Graph.row wf s u 10 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 11 34 (.bin .sub 14 18) rfl rfl) (Graph.row wf s u 12 35 (.bin .mul 26 33) rfl rfl) (Graph.row wf s u 13 36 (.bin .add 1 35) rfl rfl) (Graph.row wf s u 14 37 (.bin .mul 28 34) rfl rfl) (Graph.row wf s u 15 38 (.bin .add 36 37) rfl rfl) (Graph.row wf s u 31 54 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 42 ⟨.ge, 21, 54⟩ rfl) (h.get 44 ⟨.ge, 22, 54⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s1 u1 u5 u10 u14 u16 u17 u18 x25 x26 x27 x28 x33 x34 x35 x36 x37 x38 x52 x54 x56 x57 x58 y0 y1 y2 : ℝ)
    (ex25 : x25 = u17⁻¹)
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = u18⁻¹)
    (ex28 : x28 = (u16 * x27))
    (ex33 : x33 = (u1 - u5))
    (ex34 : x34 = (u10 - u14))
    (ex35 : x35 = (x26 * x33))
    (ex36 : x36 = (s1 + x35))
    (ex37 : x37 = (x28 * x34))
    (ex38 : x38 = (x36 + x37))
    (ex52 : x52 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex56 : x56 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex57 : x57 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex58 : x58 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g10 : x56 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g11 : u1 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g18 : x56 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g19 : u5 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g28 : x56 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g29 : u10 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g36 : x56 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g37 : u14 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g40 : x57 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g41 : u16 ≤ x58 + ((0:ℕ):ℝ)/2^0)
    (g42 : x54 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g44 : x54 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x38 - s1))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    : y1 ≤ y2 := by
  have bd0 : (-2:ℝ) ≤ u1 := by linear_combination g10 - ex56
  have bd1 : u1 ≤ (2:ℝ) := by linear_combination g11 + ex52
  have bd2 : -(2:ℝ) ≤ (-2:ℝ) := by norm_num
  have bd3 : (2:ℝ) ≤ (2:ℝ) := by norm_num
  have bd4 : |u1| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd0, bd1.trans bd3⟩
  have bd5 : (1/128:ℝ) ≤ u16 := by linear_combination g40 - ex57
  have bd6 : u16 ≤ (1/32:ℝ) := by linear_combination g41 + ex58
  have bd7 : -(1/32:ℝ) ≤ (1/128:ℝ) := by norm_num
  have bd8 : (1/32:ℝ) ≤ (1/32:ℝ) := by norm_num
  have bd9 : |u16| ≤ (1/32:ℝ) := abs_le.mpr ⟨bd7.trans bd5, bd6.trans bd8⟩
  have bd10 : (2:ℝ) * (1/32:ℝ) = (1/16:ℝ) := by norm_num
  have bd11 : |(u1 * u16)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd4 bd9 (abs_nonneg _) ((abs_nonneg _).trans bd4)).trans_eq bd10
  have bd12 : (1/2:ℝ) ≤ u17 := by linear_combination g42 - ex54
  have bd13 : 0 < (1/2:ℝ) := by norm_num
  have bd14 : 1 / (1/2:ℝ) = (2:ℝ) := by norm_num
  have bd15 : |x25| ≤ (2:ℝ) := by rw [ex25, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd13 (bd12.trans (le_abs_self _))).trans_eq bd14
  have bd16 : (1/16:ℝ) * (2:ℝ) = (1/8:ℝ) := by norm_num
  have bd17 : |((u1 * u16) * x25)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd11 bd15 (abs_nonneg _) ((abs_nonneg _).trans bd11)).trans_eq bd16
  have bd18 : (-2:ℝ) ≤ u10 := by linear_combination g28 - ex56
  have bd19 : u10 ≤ (2:ℝ) := by linear_combination g29 + ex52
  have bd20 : |u10| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd18, bd19.trans bd3⟩
  have bd21 : |(u10 * u16)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd20 bd9 (abs_nonneg _) ((abs_nonneg _).trans bd20)).trans_eq bd10
  have bd22 : (1/2:ℝ) ≤ u18 := by linear_combination g44 - ex54
  have bd23 : |x27| ≤ (2:ℝ) := by rw [ex27, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd13 (bd22.trans (le_abs_self _))).trans_eq bd14
  have bd24 : |((u10 * u16) * x27)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd21 bd23 (abs_nonneg _) ((abs_nonneg _).trans bd21)).trans_eq bd16
  have bd25 : (-2:ℝ) ≤ u14 := by linear_combination g36 - ex56
  have bd26 : u14 ≤ (2:ℝ) := by linear_combination g37 + ex52
  have bd27 : |u14| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd25, bd26.trans bd3⟩
  have bd28 : |(u14 * u16)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd27 bd9 (abs_nonneg _) ((abs_nonneg _).trans bd27)).trans_eq bd10
  have bd29 : |((u14 * u16) * x27)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd28 bd23 (abs_nonneg _) ((abs_nonneg _).trans bd28)).trans_eq bd16
  have bd30 : (-2:ℝ) ≤ u5 := by linear_combination g18 - ex56
  have bd31 : u5 ≤ (2:ℝ) := by linear_combination g19 + ex52
  have bd32 : |u5| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd30, bd31.trans bd3⟩
  have bd33 : (1/32:ℝ) * (2:ℝ) = (1/16:ℝ) := by norm_num
  have bd34 : |(u16 * u5)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd9 bd32 (abs_nonneg _) ((abs_nonneg _).trans bd9)).trans_eq bd33
  have bd35 : |((u16 * u5) * x25)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd34 bd15 (abs_nonneg _) ((abs_nonneg _).trans bd34)).trans_eq bd16
  have bd36 : y0 = u1*u16*x25 + u10*u16*x27 - u14*u16*x27 - u16*u5*x25 := by norm_num [ey0, ex38, ex37, ex36, ex35, ex34, ex33, ex28, ex26] <;> ring
  have bd37 : -(1/2:ℝ) ≤ y0 := by linear_combination -bd36 + (1:ℝ) * (abs_le.mp bd17).1 + (1:ℝ) * (abs_le.mp bd24).1 + (1:ℝ) * (abs_le.mp bd29).2 + (1:ℝ) * (abs_le.mp bd35).2
  have bd38 : y0 ≤ (1/2:ℝ) := by linear_combination bd36 + (1:ℝ) * (abs_le.mp bd17).2 + (1:ℝ) * (abs_le.mp bd24).2 + (1:ℝ) * (abs_le.mp bd29).1 + (1:ℝ) * (abs_le.mp bd35).1
  have bd39 : |y0| ≤ (1/2:ℝ) := abs_le.mpr ⟨bd37, bd38⟩
  have bd40 : y0 * y0 ≤ (1/2:ℝ) * (1/2:ℝ) := by simpa only [← pow_two, sq_abs] using mul_le_mul bd39 bd39 (abs_nonneg _) ((abs_nonneg _).trans bd39)
  rw [ey1, ey2]
  exact bd40.trans (by norm_num)

/-- squared increment 1 -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((n 1) - (s 1)) * ((n 1) - (s 1))) ≤ (1/4:ℝ)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 1 rfl)]
  exact core4 (g.valR s u 1) (g.valR s u 5) (g.valR s u 9) (g.valR s u 14) (g.valR s u 18) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 52) (g.valR s u 54) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) _ _ (1/4:ℝ) (Graph.row wf s u 2 25 (.una .rcp 21) rfl rfl) (Graph.row wf s u 3 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 4 27 (.una .rcp 22) rfl rfl) (Graph.row wf s u 5 28 (.bin .mul 20 27) rfl rfl) (Graph.row wf s u 10 33 (.bin .sub 5 9) rfl rfl) (Graph.row wf s u 11 34 (.bin .sub 14 18) rfl rfl) (Graph.row wf s u 12 35 (.bin .mul 26 33) rfl rfl) (Graph.row wf s u 13 36 (.bin .add 1 35) rfl rfl) (Graph.row wf s u 14 37 (.bin .mul 28 34) rfl rfl) (Graph.row wf s u 15 38 (.bin .add 36 37) rfl rfl) (Graph.row wf s u 29 52 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 31 54 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 33 56 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 34 57 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 35 58 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 10 ⟨.ge, 5, 56⟩ rfl) (h.get 11 ⟨.le, 5, 52⟩ rfl) (h.get 18 ⟨.ge, 9, 56⟩ rfl) (h.get 19 ⟨.le, 9, 52⟩ rfl) (h.get 28 ⟨.ge, 14, 56⟩ rfl) (h.get 29 ⟨.le, 14, 52⟩ rfl) (h.get 36 ⟨.ge, 18, 56⟩ rfl) (h.get 37 ⟨.le, 18, 52⟩ rfl) (h.get 40 ⟨.ge, 20, 57⟩ rfl) (h.get 41 ⟨.le, 20, 58⟩ rfl) (h.get 42 ⟨.ge, 21, 54⟩ rfl) (h.get 44 ⟨.ge, 22, 54⟩ rfl) rfl rfl (by norm_num)

theorem core5 (s2 u2 u6 u9 u13 u16 u17 u18 x25 x26 x27 x28 x39 x40 x41 x42 x43 x44 x54 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex25 : x25 = u17⁻¹)
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = u18⁻¹)
    (ex28 : x28 = (u16 * x27))
    (ex39 : x39 = (u9 - u13))
    (ex40 : x40 = (u2 - u6))
    (ex41 : x41 = (x26 * x40))
    (ex42 : x42 = (s2 + x41))
    (ex43 : x43 = (x28 * x39))
    (ex44 : x44 = (x42 + x43))
    (ex54 : x54 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g42 : x54 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g44 : x54 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u17 * u18))
    (ey1 : y1 = (x44 - s2))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u9 - u13))
    (ey4 : y4 = (u17 * y3))
    (ey5 : y5 = (u2 - u6))
    (ey6 : y6 = (u18 * y5))
    (ey7 : y7 = (y4 + y6))
    (ey8 : y8 = (u16 * y7))
    : y2 = y8 := by
  have bd0 : (1/2:ℝ) ≤ u18 := by linear_combination g44 - ex54
  have bd1 : 0 < (1/2:ℝ) := by norm_num
  have bd2 : 0 < u18 := lt_of_lt_of_le bd1 bd0
  have bd3 : u18 * x27 = 1 := by rw [ex27]; exact mul_inv_cancel₀ bd2.ne'
  have bd4 : (1/2:ℝ) ≤ u17 := by linear_combination g42 - ex54
  have bd5 : 0 < u17 := lt_of_lt_of_le bd1 bd4
  have bd6 : u17 * x25 = 1 := by rw [ex25]; exact mul_inv_cancel₀ bd5.ne'
  linear_combination (-1) * ey8 + (-u16) * ey7 + (-u16) * ey6 + (-u16*u18) * ey5 + (-u16) * ey4 + (-u16*u17) * ey3 + ey2 + (y0) * ey1 + (-s2 + x44) * ey0 + (u17*u18) * ex44 + (u17*u18) * ex43 + (u17*u18) * ex42 + (u17*u18) * ex41 + (u17*u18*x26) * ex40 + (u17*u18*x28) * ex39 + (-u13*u17*u18 + u17*u18*u9) * ex28 + (-u13*u16*u17 + u16*u17*u9) * bd3 + (u17*u18*u2 - u17*u18*u6) * ex26 + (u16*u18*u2 - u16*u18*u6) * bd6

/-- area balance 2 -/
def Fact5 (s u n : Nat → ℝ) : Prop := (((u 17) * (u 18)) * ((n 2) - (s 2))) = ((u 16) * (((u 17) * ((u 9) - (u 13))) + ((u 18) * ((u 2) - (u 6)))))

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.input wf s u 18 22 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 9 13 rfl rfl), ← (Graph.input wf s u 13 17 rfl rfl), ← (Graph.input wf s u 2 6 rfl rfl), ← (Graph.input wf s u 6 10 rfl rfl)]
  exact core5 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 54) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 2 25 (.una .rcp 21) rfl rfl) (Graph.row wf s u 3 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 4 27 (.una .rcp 22) rfl rfl) (Graph.row wf s u 5 28 (.bin .mul 20 27) rfl rfl) (Graph.row wf s u 16 39 (.bin .sub 13 17) rfl rfl) (Graph.row wf s u 17 40 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 18 41 (.bin .mul 26 40) rfl rfl) (Graph.row wf s u 19 42 (.bin .add 2 41) rfl rfl) (Graph.row wf s u 20 43 (.bin .mul 28 39) rfl rfl) (Graph.row wf s u 21 44 (.bin .add 42 43) rfl rfl) (Graph.row wf s u 31 54 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 42 ⟨.ge, 21, 54⟩ rfl) (h.get 44 ⟨.ge, 22, 54⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core6 (s2 u2 u6 u9 u13 u16 u17 u18 x25 x26 x27 x28 x39 x40 x41 x42 x43 x44 x52 x54 x56 x57 x58 y0 y1 y2 : ℝ)
    (ex25 : x25 = u17⁻¹)
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = u18⁻¹)
    (ex28 : x28 = (u16 * x27))
    (ex39 : x39 = (u9 - u13))
    (ex40 : x40 = (u2 - u6))
    (ex41 : x41 = (x26 * x40))
    (ex42 : x42 = (s2 + x41))
    (ex43 : x43 = (x28 * x39))
    (ex44 : x44 = (x42 + x43))
    (ex52 : x52 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex56 : x56 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex57 : x57 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex58 : x58 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g12 : x56 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g13 : u2 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g20 : x56 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g21 : u6 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g26 : x56 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g27 : u9 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g34 : x56 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g35 : u13 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g40 : x57 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g41 : u16 ≤ x58 + ((0:ℕ):ℝ)/2^0)
    (g42 : x54 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g44 : x54 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x44 - s2))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    : y1 ≤ y2 := by
  have bd0 : (-2:ℝ) ≤ u13 := by linear_combination g34 - ex56
  have bd1 : u13 ≤ (2:ℝ) := by linear_combination g35 + ex52
  have bd2 : -(2:ℝ) ≤ (-2:ℝ) := by norm_num
  have bd3 : (2:ℝ) ≤ (2:ℝ) := by norm_num
  have bd4 : |u13| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd0, bd1.trans bd3⟩
  have bd5 : (1/128:ℝ) ≤ u16 := by linear_combination g40 - ex57
  have bd6 : u16 ≤ (1/32:ℝ) := by linear_combination g41 + ex58
  have bd7 : -(1/32:ℝ) ≤ (1/128:ℝ) := by norm_num
  have bd8 : (1/32:ℝ) ≤ (1/32:ℝ) := by norm_num
  have bd9 : |u16| ≤ (1/32:ℝ) := abs_le.mpr ⟨bd7.trans bd5, bd6.trans bd8⟩
  have bd10 : (2:ℝ) * (1/32:ℝ) = (1/16:ℝ) := by norm_num
  have bd11 : |(u13 * u16)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd4 bd9 (abs_nonneg _) ((abs_nonneg _).trans bd4)).trans_eq bd10
  have bd12 : (1/2:ℝ) ≤ u18 := by linear_combination g44 - ex54
  have bd13 : 0 < (1/2:ℝ) := by norm_num
  have bd14 : 1 / (1/2:ℝ) = (2:ℝ) := by norm_num
  have bd15 : |x27| ≤ (2:ℝ) := by rw [ex27, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd13 (bd12.trans (le_abs_self _))).trans_eq bd14
  have bd16 : (1/16:ℝ) * (2:ℝ) = (1/8:ℝ) := by norm_num
  have bd17 : |((u13 * u16) * x27)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd11 bd15 (abs_nonneg _) ((abs_nonneg _).trans bd11)).trans_eq bd16
  have bd18 : (-2:ℝ) ≤ u2 := by linear_combination g12 - ex56
  have bd19 : u2 ≤ (2:ℝ) := by linear_combination g13 + ex52
  have bd20 : |u2| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd18, bd19.trans bd3⟩
  have bd21 : (1/32:ℝ) * (2:ℝ) = (1/16:ℝ) := by norm_num
  have bd22 : |(u16 * u2)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd9 bd20 (abs_nonneg _) ((abs_nonneg _).trans bd9)).trans_eq bd21
  have bd23 : (1/2:ℝ) ≤ u17 := by linear_combination g42 - ex54
  have bd24 : |x25| ≤ (2:ℝ) := by rw [ex25, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd13 (bd23.trans (le_abs_self _))).trans_eq bd14
  have bd25 : |((u16 * u2) * x25)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd22 bd24 (abs_nonneg _) ((abs_nonneg _).trans bd22)).trans_eq bd16
  have bd26 : (-2:ℝ) ≤ u6 := by linear_combination g20 - ex56
  have bd27 : u6 ≤ (2:ℝ) := by linear_combination g21 + ex52
  have bd28 : |u6| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd26, bd27.trans bd3⟩
  have bd29 : |(u16 * u6)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd9 bd28 (abs_nonneg _) ((abs_nonneg _).trans bd9)).trans_eq bd21
  have bd30 : |((u16 * u6) * x25)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd29 bd24 (abs_nonneg _) ((abs_nonneg _).trans bd29)).trans_eq bd16
  have bd31 : (-2:ℝ) ≤ u9 := by linear_combination g26 - ex56
  have bd32 : u9 ≤ (2:ℝ) := by linear_combination g27 + ex52
  have bd33 : |u9| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd31, bd32.trans bd3⟩
  have bd34 : |(u16 * u9)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd9 bd33 (abs_nonneg _) ((abs_nonneg _).trans bd9)).trans_eq bd21
  have bd35 : |((u16 * u9) * x27)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd34 bd15 (abs_nonneg _) ((abs_nonneg _).trans bd34)).trans_eq bd16
  have bd36 : y0 = -u13*u16*x27 + u16*u2*x25 - u16*u6*x25 + u16*u9*x27 := by norm_num [ey0, ex44, ex43, ex42, ex41, ex40, ex39, ex28, ex26] <;> ring
  have bd37 : -(1/2:ℝ) ≤ y0 := by linear_combination -bd36 + (1:ℝ) * (abs_le.mp bd17).2 + (1:ℝ) * (abs_le.mp bd25).1 + (1:ℝ) * (abs_le.mp bd30).2 + (1:ℝ) * (abs_le.mp bd35).1
  have bd38 : y0 ≤ (1/2:ℝ) := by linear_combination bd36 + (1:ℝ) * (abs_le.mp bd17).1 + (1:ℝ) * (abs_le.mp bd25).2 + (1:ℝ) * (abs_le.mp bd30).1 + (1:ℝ) * (abs_le.mp bd35).2
  have bd39 : |y0| ≤ (1/2:ℝ) := abs_le.mpr ⟨bd37, bd38⟩
  have bd40 : y0 * y0 ≤ (1/2:ℝ) * (1/2:ℝ) := by simpa only [← pow_two, sq_abs] using mul_le_mul bd39 bd39 (abs_nonneg _) ((abs_nonneg _).trans bd39)
  rw [ey1, ey2]
  exact bd40.trans (by norm_num)

/-- squared increment 2 -/
def Fact6 (s u n : Nat → ℝ) : Prop := (((n 2) - (s 2)) * ((n 2) - (s 2))) ≤ (1/4:ℝ)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 2 rfl)]
  exact core6 (g.valR s u 2) (g.valR s u 6) (g.valR s u 10) (g.valR s u 13) (g.valR s u 17) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 52) (g.valR s u 54) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) _ _ (1/4:ℝ) (Graph.row wf s u 2 25 (.una .rcp 21) rfl rfl) (Graph.row wf s u 3 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 4 27 (.una .rcp 22) rfl rfl) (Graph.row wf s u 5 28 (.bin .mul 20 27) rfl rfl) (Graph.row wf s u 16 39 (.bin .sub 13 17) rfl rfl) (Graph.row wf s u 17 40 (.bin .sub 6 10) rfl rfl) (Graph.row wf s u 18 41 (.bin .mul 26 40) rfl rfl) (Graph.row wf s u 19 42 (.bin .add 2 41) rfl rfl) (Graph.row wf s u 20 43 (.bin .mul 28 39) rfl rfl) (Graph.row wf s u 21 44 (.bin .add 42 43) rfl rfl) (Graph.row wf s u 29 52 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 31 54 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 33 56 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 34 57 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 35 58 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 12 ⟨.ge, 6, 56⟩ rfl) (h.get 13 ⟨.le, 6, 52⟩ rfl) (h.get 20 ⟨.ge, 10, 56⟩ rfl) (h.get 21 ⟨.le, 10, 52⟩ rfl) (h.get 26 ⟨.ge, 13, 56⟩ rfl) (h.get 27 ⟨.le, 13, 52⟩ rfl) (h.get 34 ⟨.ge, 17, 56⟩ rfl) (h.get 35 ⟨.le, 17, 52⟩ rfl) (h.get 40 ⟨.ge, 20, 57⟩ rfl) (h.get 41 ⟨.le, 20, 58⟩ rfl) (h.get 42 ⟨.ge, 21, 54⟩ rfl) (h.get 44 ⟨.ge, 22, 54⟩ rfl) rfl rfl (by norm_num)

theorem core7 (s3 u3 u7 u11 u15 u16 u17 u18 x25 x26 x27 x28 x45 x46 x47 x48 x49 x50 x54 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex25 : x25 = u17⁻¹)
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = u18⁻¹)
    (ex28 : x28 = (u16 * x27))
    (ex45 : x45 = (u3 - u7))
    (ex46 : x46 = (u11 - u15))
    (ex47 : x47 = (x26 * x45))
    (ex48 : x48 = (s3 + x47))
    (ex49 : x49 = (x28 * x46))
    (ex50 : x50 = (x48 + x49))
    (ex54 : x54 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g42 : x54 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g44 : x54 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (u17 * u18))
    (ey1 : y1 = (x50 - s3))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = (u3 - u7))
    (ey4 : y4 = (u11 - u15))
    (ey5 : y5 = (u17 * y4))
    (ey6 : y6 = (u18 * y3))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (u16 * y7))
    : y2 = y8 := by
  have bd0 : (1/2:ℝ) ≤ u18 := by linear_combination g44 - ex54
  have bd1 : 0 < (1/2:ℝ) := by norm_num
  have bd2 : 0 < u18 := lt_of_lt_of_le bd1 bd0
  have bd3 : u18 * x27 = 1 := by rw [ex27]; exact mul_inv_cancel₀ bd2.ne'
  have bd4 : (1/2:ℝ) ≤ u17 := by linear_combination g42 - ex54
  have bd5 : 0 < u17 := lt_of_lt_of_le bd1 bd4
  have bd6 : u17 * x25 = 1 := by rw [ex25]; exact mul_inv_cancel₀ bd5.ne'
  linear_combination (-1) * ey8 + (-u16) * ey7 + (-u16) * ey6 + (-u16) * ey5 + (-u16*u17) * ey4 + (-u16*u18) * ey3 + ey2 + (y0) * ey1 + (-s3 + x50) * ey0 + (u17*u18) * ex50 + (u17*u18) * ex49 + (u17*u18) * ex48 + (u17*u18) * ex47 + (u17*u18*x28) * ex46 + (u17*u18*x26) * ex45 + (u11*u17*u18 - u15*u17*u18) * ex28 + (u11*u16*u17 - u15*u16*u17) * bd3 + (u17*u18*u3 - u17*u18*u7) * ex26 + (u16*u18*u3 - u16*u18*u7) * bd6

/-- area balance 3 -/
def Fact7 (s u n : Nat → ℝ) : Prop := (((u 17) * (u 18)) * ((n 3) - (s 3))) = ((u 16) * (((u 17) * ((u 11) - (u 15))) + ((u 18) * ((u 3) - (u 7)))))

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.input wf s u 17 21 rfl rfl), ← (Graph.input wf s u 18 22 rfl rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.input wf s u 16 20 rfl rfl), ← (Graph.input wf s u 11 15 rfl rfl), ← (Graph.input wf s u 15 19 rfl rfl), ← (Graph.input wf s u 3 7 rfl rfl), ← (Graph.input wf s u 7 11 rfl rfl)]
  exact core7 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 54) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 2 25 (.una .rcp 21) rfl rfl) (Graph.row wf s u 3 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 4 27 (.una .rcp 22) rfl rfl) (Graph.row wf s u 5 28 (.bin .mul 20 27) rfl rfl) (Graph.row wf s u 22 45 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 23 46 (.bin .sub 15 19) rfl rfl) (Graph.row wf s u 24 47 (.bin .mul 26 45) rfl rfl) (Graph.row wf s u 25 48 (.bin .add 3 47) rfl rfl) (Graph.row wf s u 26 49 (.bin .mul 28 46) rfl rfl) (Graph.row wf s u 27 50 (.bin .add 48 49) rfl rfl) (Graph.row wf s u 31 54 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 42 ⟨.ge, 21, 54⟩ rfl) (h.get 44 ⟨.ge, 22, 54⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core8 (s3 u3 u7 u11 u15 u16 u17 u18 x25 x26 x27 x28 x45 x46 x47 x48 x49 x50 x52 x54 x56 x57 x58 y0 y1 y2 : ℝ)
    (ex25 : x25 = u17⁻¹)
    (ex26 : x26 = (u16 * x25))
    (ex27 : x27 = u18⁻¹)
    (ex28 : x28 = (u16 * x27))
    (ex45 : x45 = (u3 - u7))
    (ex46 : x46 = (u11 - u15))
    (ex47 : x47 = (x26 * x45))
    (ex48 : x48 = (s3 + x47))
    (ex49 : x49 = (x28 * x46))
    (ex50 : x50 = (x48 + x49))
    (ex52 : x52 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex54 : x54 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex56 : x56 = ((-2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex57 : x57 = ((1:ℤ):ℝ)/((128:ℕ):ℝ))
    (ex58 : x58 = ((1:ℤ):ℝ)/((32:ℕ):ℝ))
    (g14 : x56 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g15 : u3 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g22 : x56 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g23 : u7 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g30 : x56 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g31 : u11 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g38 : x56 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (g39 : u15 ≤ x52 + ((0:ℕ):ℝ)/2^0)
    (g40 : x57 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (g41 : u16 ≤ x58 + ((0:ℕ):ℝ)/2^0)
    (g42 : x54 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (g44 : x54 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x50 - s3))
    (ey1 : y1 = (y0 * y0))
    (ey2 : y2 = ((1:ℤ):ℝ)/((4:ℕ):ℝ))
    : y1 ≤ y2 := by
  have bd0 : (-2:ℝ) ≤ u11 := by linear_combination g30 - ex56
  have bd1 : u11 ≤ (2:ℝ) := by linear_combination g31 + ex52
  have bd2 : -(2:ℝ) ≤ (-2:ℝ) := by norm_num
  have bd3 : (2:ℝ) ≤ (2:ℝ) := by norm_num
  have bd4 : |u11| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd0, bd1.trans bd3⟩
  have bd5 : (1/128:ℝ) ≤ u16 := by linear_combination g40 - ex57
  have bd6 : u16 ≤ (1/32:ℝ) := by linear_combination g41 + ex58
  have bd7 : -(1/32:ℝ) ≤ (1/128:ℝ) := by norm_num
  have bd8 : (1/32:ℝ) ≤ (1/32:ℝ) := by norm_num
  have bd9 : |u16| ≤ (1/32:ℝ) := abs_le.mpr ⟨bd7.trans bd5, bd6.trans bd8⟩
  have bd10 : (2:ℝ) * (1/32:ℝ) = (1/16:ℝ) := by norm_num
  have bd11 : |(u11 * u16)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd4 bd9 (abs_nonneg _) ((abs_nonneg _).trans bd4)).trans_eq bd10
  have bd12 : (1/2:ℝ) ≤ u18 := by linear_combination g44 - ex54
  have bd13 : 0 < (1/2:ℝ) := by norm_num
  have bd14 : 1 / (1/2:ℝ) = (2:ℝ) := by norm_num
  have bd15 : |x27| ≤ (2:ℝ) := by rw [ex27, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd13 (bd12.trans (le_abs_self _))).trans_eq bd14
  have bd16 : (1/16:ℝ) * (2:ℝ) = (1/8:ℝ) := by norm_num
  have bd17 : |((u11 * u16) * x27)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd11 bd15 (abs_nonneg _) ((abs_nonneg _).trans bd11)).trans_eq bd16
  have bd18 : (-2:ℝ) ≤ u15 := by linear_combination g38 - ex56
  have bd19 : u15 ≤ (2:ℝ) := by linear_combination g39 + ex52
  have bd20 : |u15| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd18, bd19.trans bd3⟩
  have bd21 : |(u15 * u16)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd20 bd9 (abs_nonneg _) ((abs_nonneg _).trans bd20)).trans_eq bd10
  have bd22 : |((u15 * u16) * x27)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd21 bd15 (abs_nonneg _) ((abs_nonneg _).trans bd21)).trans_eq bd16
  have bd23 : (-2:ℝ) ≤ u3 := by linear_combination g14 - ex56
  have bd24 : u3 ≤ (2:ℝ) := by linear_combination g15 + ex52
  have bd25 : |u3| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd23, bd24.trans bd3⟩
  have bd26 : (1/32:ℝ) * (2:ℝ) = (1/16:ℝ) := by norm_num
  have bd27 : |(u16 * u3)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd9 bd25 (abs_nonneg _) ((abs_nonneg _).trans bd9)).trans_eq bd26
  have bd28 : (1/2:ℝ) ≤ u17 := by linear_combination g42 - ex54
  have bd29 : |x25| ≤ (2:ℝ) := by rw [ex25, abs_inv, ← one_div]; exact (one_div_le_one_div_of_le bd13 (bd28.trans (le_abs_self _))).trans_eq bd14
  have bd30 : |((u16 * u3) * x25)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd27 bd29 (abs_nonneg _) ((abs_nonneg _).trans bd27)).trans_eq bd16
  have bd31 : (-2:ℝ) ≤ u7 := by linear_combination g22 - ex56
  have bd32 : u7 ≤ (2:ℝ) := by linear_combination g23 + ex52
  have bd33 : |u7| ≤ (2:ℝ) := abs_le.mpr ⟨bd2.trans bd31, bd32.trans bd3⟩
  have bd34 : |(u16 * u7)| ≤ (1/16:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd9 bd33 (abs_nonneg _) ((abs_nonneg _).trans bd9)).trans_eq bd26
  have bd35 : |((u16 * u7) * x25)| ≤ (1/8:ℝ) := by rw [abs_mul]; exact (mul_le_mul bd34 bd29 (abs_nonneg _) ((abs_nonneg _).trans bd34)).trans_eq bd16
  have bd36 : y0 = u11*u16*x27 - u15*u16*x27 + u16*u3*x25 - u16*u7*x25 := by norm_num [ey0, ex50, ex49, ex48, ex47, ex46, ex45, ex28, ex26] <;> ring
  have bd37 : -(1/2:ℝ) ≤ y0 := by linear_combination -bd36 + (1:ℝ) * (abs_le.mp bd17).1 + (1:ℝ) * (abs_le.mp bd22).2 + (1:ℝ) * (abs_le.mp bd30).1 + (1:ℝ) * (abs_le.mp bd35).2
  have bd38 : y0 ≤ (1/2:ℝ) := by linear_combination bd36 + (1:ℝ) * (abs_le.mp bd17).2 + (1:ℝ) * (abs_le.mp bd22).1 + (1:ℝ) * (abs_le.mp bd30).2 + (1:ℝ) * (abs_le.mp bd35).1
  have bd39 : |y0| ≤ (1/2:ℝ) := abs_le.mpr ⟨bd37, bd38⟩
  have bd40 : y0 * y0 ≤ (1/2:ℝ) * (1/2:ℝ) := by simpa only [← pow_two, sq_abs] using mul_le_mul bd39 bd39 (abs_nonneg _) ((abs_nonneg _).trans bd39)
  rw [ey1, ey2]
  exact bd40.trans (by norm_num)

/-- squared increment 3 -/
def Fact8 (s u n : Nat → ℝ) : Prop := (((n 3) - (s 3)) * ((n 3) - (s 3))) ≤ (1/4:ℝ)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 3 rfl)]
  exact core8 (g.valR s u 3) (g.valR s u 7) (g.valR s u 11) (g.valR s u 15) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 52) (g.valR s u 54) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) _ _ (1/4:ℝ) (Graph.row wf s u 2 25 (.una .rcp 21) rfl rfl) (Graph.row wf s u 3 26 (.bin .mul 20 25) rfl rfl) (Graph.row wf s u 4 27 (.una .rcp 22) rfl rfl) (Graph.row wf s u 5 28 (.bin .mul 20 27) rfl rfl) (Graph.row wf s u 22 45 (.bin .sub 7 11) rfl rfl) (Graph.row wf s u 23 46 (.bin .sub 15 19) rfl rfl) (Graph.row wf s u 24 47 (.bin .mul 26 45) rfl rfl) (Graph.row wf s u 25 48 (.bin .add 3 47) rfl rfl) (Graph.row wf s u 26 49 (.bin .mul 28 46) rfl rfl) (Graph.row wf s u 27 50 (.bin .add 48 49) rfl rfl) (Graph.row wf s u 29 52 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 31 54 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 33 56 (.lit 0xc000000000000000 (-2) 1) rfl rfl) (Graph.row wf s u 34 57 (.lit 0x3f80000000000000 (1) 128) rfl rfl) (Graph.row wf s u 35 58 (.lit 0x3fa0000000000000 (1) 32) rfl rfl) (h.get 14 ⟨.ge, 7, 56⟩ rfl) (h.get 15 ⟨.le, 7, 52⟩ rfl) (h.get 22 ⟨.ge, 11, 56⟩ rfl) (h.get 23 ⟨.le, 11, 52⟩ rfl) (h.get 30 ⟨.ge, 15, 56⟩ rfl) (h.get 31 ⟨.le, 15, 52⟩ rfl) (h.get 38 ⟨.ge, 19, 56⟩ rfl) (h.get 39 ⟨.le, 19, 52⟩ rfl) (h.get 40 ⟨.ge, 20, 57⟩ rfl) (h.get 41 ⟨.le, 20, 58⟩ rfl) (h.get 42 ⟨.ge, 21, 54⟩ rfl) (h.get 44 ⟨.ge, 22, 54⟩ rfl) rfl rfl (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    Fact7 s u (g.stepR u s) ∧
    Fact8 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 23 36])
def gStep : StepCert := ⟨100, gPlan, [(0, 884737, 70), (1, 983041, 71), (2, 983041, 71), (3, 704513, 69)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0), (44, 0, 0), (45, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(884737, 70), (983041, 71), (983041, 71), (704513, 69)], [], 1, [(884737, 70), (983041, 71), (983041, 71), (704513, 69)], []⟩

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
def stepSource : Source := ⟨4, 19, 0, [
    .inp 16,
    .inp 17,
    .state 0,
    .inp 0,
    .inp 4,
    .bin .sub 3 4,
    .inp 8,
    .inp 12,
    .bin .sub 6 7,
    .state 1,
    .inp 1,
    .inp 5,
    .bin .sub 10 11,
    .inp 9,
    .inp 13,
    .bin .sub 13 14,
    .state 2,
    .inp 2,
    .inp 6,
    .bin .sub 17 18,
    .inp 10,
    .inp 14,
    .bin .sub 20 21,
    .state 3,
    .inp 3,
    .inp 7,
    .bin .sub 24 25,
    .inp 11,
    .inp 15,
    .bin .sub 27 28,
    .inp 18,
    .una .rcp 1,
    .bin .mul 0 31,
    .una .rcp 30,
    .bin .mul 0 33,
    .bin .mul 5 32,
    .bin .add 2 35,
    .bin .mul 8 34,
    .bin .add 36 37,
    .bin .mul 12 32,
    .bin .add 9 39,
    .bin .mul 22 34,
    .bin .add 40 41,
    .bin .mul 19 32,
    .bin .add 16 43,
    .bin .mul 15 34,
    .bin .add 44 45,
    .bin .mul 26 32,
    .bin .add 23 47,
    .bin .mul 29 34,
    .bin .add 48 49,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4000000000000000 (2) 1,
    .lit 0xbfe0000000000000 (-1) 2,
    .lit 0x3fe0000000000000 (1) 2,
    .lit 0x4010000000000000 (4) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x3f80000000000000 (1) 128,
    .lit 0x3fa0000000000000 (1) 32],
  [38, 42, 46, 50], [⟨.ge, 2, 51⟩, ⟨.le, 2, 52⟩, ⟨.ge, 9, 53⟩, ⟨.le, 9, 54⟩, ⟨.ge, 16, 53⟩, ⟨.le, 16, 54⟩, ⟨.ge, 23, 52⟩, ⟨.le, 23, 55⟩, ⟨.ge, 3, 56⟩, ⟨.le, 3, 52⟩, ⟨.ge, 10, 56⟩, ⟨.le, 10, 52⟩, ⟨.ge, 17, 56⟩, ⟨.le, 17, 52⟩, ⟨.ge, 24, 56⟩, ⟨.le, 24, 52⟩, ⟨.ge, 4, 56⟩, ⟨.le, 4, 52⟩, ⟨.ge, 11, 56⟩, ⟨.le, 11, 52⟩, ⟨.ge, 18, 56⟩, ⟨.le, 18, 52⟩, ⟨.ge, 25, 56⟩, ⟨.le, 25, 52⟩, ⟨.ge, 6, 56⟩, ⟨.le, 6, 52⟩, ⟨.ge, 13, 56⟩, ⟨.le, 13, 52⟩, ⟨.ge, 20, 56⟩, ⟨.le, 20, 52⟩, ⟨.ge, 27, 56⟩, ⟨.le, 27, 52⟩, ⟨.ge, 7, 56⟩, ⟨.le, 7, 52⟩, ⟨.ge, 14, 56⟩, ⟨.le, 14, 52⟩, ⟨.ge, 21, 56⟩, ⟨.le, 21, 52⟩, ⟨.ge, 28, 56⟩, ⟨.le, 28, 52⟩, ⟨.ge, 0, 57⟩, ⟨.le, 0, 58⟩, ⟨.ge, 1, 54⟩, ⟨.le, 1, 52⟩, ⟨.ge, 30, 54⟩, ⟨.le, 30, 52⟩]⟩
def stepIds : List Nat := [20, 21, 0, 4, 8, 23, 12, 16, 24, 1, 5, 9, 33, 13, 17, 39, 2, 6, 10, 40, 14, 18, 34, 3, 7, 11, 45, 15, 19, 46, 22, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 41, 42, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
