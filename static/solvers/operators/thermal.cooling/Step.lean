import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨9, 6, [
    .lit 0x404e000000000000 (60) 1,
    .bin .mul 9 15,
    .lit 0x4010000000000000 (4) 1,
    .bin .add 16 17,
    .bin .add 11 12,
    .bin .sub 7 6,
    .bin .mul 18 20,
    .bin .add 10 21,
    .bin .sub 19 21,
    .lit 0x3f70000000000000 (1) 256,
    .bin .mul 22 24,
    .bin .add 6 25,
    .lit 0x3f60000000000000 (1) 512,
    .bin .mul 23 27,
    .bin .add 7 28,
    .bin .sub 29 26,
    .bin .mul 18 30,
    .bin .add 10 31,
    .bin .add 22 32,
    .bin .mul 27 33,
    .bin .add 6 34,
    .bin .sub 19 31,
    .bin .add 23 36,
    .lit 0x3f50000000000000 (1) 1024,
    .bin .mul 37 38,
    .bin .add 7 39,
    .bin .add 8 13,
    .bin .add 14 41,
    .una .neg 6,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 43 44 45 44,
    .una .neg 7,
    .ite .gt 47 44 45 44,
    .bin .add 46 48,
    .una .neg 26,
    .ite .gt 50 44 45 44,
    .bin .add 49 51,
    .una .neg 29,
    .ite .gt 53 44 45 44,
    .bin .add 52 54,
    .una .neg 35,
    .ite .gt 56 44 45 44,
    .bin .add 55 57,
    .una .neg 40,
    .ite .gt 59 44 45 44,
    .bin .add 58 60,
    .bin .add 42 61,
    .ite .gt 62 44 45 44,
    .lit 0x406e000000000000 (240) 1,
    .lit 0x4074000000000000 (320) 1,
    .lit 0x4070000000000000 (256) 1,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4098000000000000 (1536) 1,
    .lit 0x4060000000000000 (128) 1,
    .bin .sub 45 9,
    .bin .mul 9 70],
  [6, 10, 11, 12, 13, 14, 35, 40, 63], [⟨.ge, 6, 64⟩, ⟨.le, 6, 65⟩, ⟨.ge, 7, 66⟩, ⟨.le, 7, 65⟩, ⟨.ge, 8, 44⟩, ⟨.le, 8, 44⟩, ⟨.ge, 9, 44⟩, ⟨.le, 9, 45⟩, ⟨.ge, 10, 67⟩, ⟨.le, 10, 44⟩, ⟨.ge, 11, 44⟩, ⟨.le, 11, 68⟩, ⟨.ge, 12, 44⟩, ⟨.le, 12, 69⟩, ⟨.ge, 13, 44⟩, ⟨.le, 13, 44⟩, ⟨.ge, 14, 44⟩, ⟨.le, 14, 44⟩, ⟨.ge, 71, 44⟩, ⟨.le, 71, 44⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 110, 248, 46, [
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
    .madw 7 1 72 5,
    .ldF 239 7 0,
    .ldF 240 7 8,
    .ldF 241 7 16,
    .ldF 242 7 24,
    .ldF 243 7 32,
    .ldF 244 7 40,
    .ldF 245 7 48,
    .ldF 246 7 56,
    .ldF 247 7 64,
    .cvta 18 2,
    .madw 20 1 48 18,
    .ldF 41 20 0,
    .ldF 42 20 8,
    .ldF 43 20 16,
    .ldF 44 20 24,
    .ldF 45 20 32,
    .ldF 46 20 40,
    .immF 49 4633641066610819072,
    .bin .mul 47 41 49,
    .immF 52 4616189618054758400,
    .bin .add 50 47 52,
    .bin .add 53 43 44,
    .immF 65 4607182418800017408,
    .bin .sub 56 65 41,
    .bin .mul 59 41 56,
    .immF 89 0,
    .bit .ge 15 41 89,
    .imm32 109 1,
    .and32 16 109 15,
    .bit .le 19 41 65,
    .and32 20 16 19,
    .immF 67 13875590451928498176,
    .bit .ge 23 42 67,
    .and32 24 20 23,
    .bit .le 27 42 89,
    .and32 28 24 27,
    .bit .ge 31 43 89,
    .and32 32 28 31,
    .immF 73 4654470214887407616,
    .bit .le 35 43 73,
    .and32 36 32 35,
    .bit .ge 39 44 89,
    .and32 40 36 39,
    .immF 77 4638707616191610880,
    .bit .le 43 44 77,
    .and32 44 40 43,
    .bit .ge 47 45 89,
    .and32 48 44 47,
    .bit .le 51 45 89,
    .and32 52 48 51,
    .bit .ge 55 46 89,
    .and32 56 52 55,
    .bit .le 59 46 89,
    .and32 60 56 59,
    .bit .ge 63 59 89,
    .and32 64 60 63,
    .bit .le 67 59 89,
    .and32 68 64 67,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 109 1,
    .imm32 107 0,
    .movF 236 247,
    .movF 237 246], .next⟩,
  ⟨some 3, true, [
    .movF 239 245,
    .and32 74 109 68,
    .bin .sub 90 237 239,
    .bin .mul 93 50 90,
    .bin .add 96 42 93,
    .bin .sub 99 53 93,
    .immF 104 4571153621781053440,
    .bin .mul 102 96 104,
    .bin .add 105 239 102,
    .immF 127 4566650022153682944,
    .bin .mul 108 99 127,
    .bin .add 111 237 108,
    .bin .sub 114 111 105,
    .bin .mul 117 50 114,
    .bin .add 120 42 117,
    .bin .add 123 96 120,
    .bin .mul 126 127 123,
    .bin .add 245 239 126,
    .bin .sub 132 53 117,
    .bin .add 135 99 132,
    .immF 140 4562146422526312448,
    .bin .mul 138 135 140,
    .bin .add 246 237 138,
    .bin .add 144 236 45,
    .bin .add 147 46 144,
    .una .neg 150 239,
    .immF 213 4607182418800017408,
    .immF 226 0,
    .sel .gt 152 150 226 213 226,
    .una .neg 157 237,
    .sel .gt 159 157 226 213 226,
    .bin .add 164 152 159,
    .una .neg 167 105,
    .sel .gt 169 167 226 213 226,
    .bin .add 174 164 169,
    .una .neg 177 111,
    .sel .gt 179 177 226 213 226,
    .bin .add 184 174 179,
    .una .neg 187 245,
    .sel .gt 189 187 226 213 226,
    .bin .add 194 184 189,
    .una .neg 197 246,
    .sel .gt 199 197 226 213 226,
    .bin .add 204 194 199,
    .bin .add 207 147 204,
    .sel .gt 247 207 226 213 226,
    .immF 216 4642648265865560064,
    .bit .ge 77 239 216,
    .and32 78 74 77,
    .immF 222 4644337115725824000,
    .bit .le 81 239 222,
    .and32 82 78 81,
    .immF 220 4643211215818981376,
    .bit .ge 85 237 220,
    .and32 86 82 85,
    .bit .le 89 237 222,
    .and32 90 86 89,
    .bit .ge 93 236 226,
    .and32 94 90 93,
    .bit .le 97 236 226,
    .and32 109 94 97,
    .add32 107 107 1,
    .setpR .lt 3 107 8,
    .movF 236 247,
    .movF 237 246,
    .movF 240 42,
    .movF 241 43,
    .movF 242 44,
    .movF 243 45,
    .movF 244 46], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 28 3,
    .madw 30 1 72 28,
    .cvta 32 4,
    .madw 34 1 4 32,
    .stF 30 0 239,
    .stF 30 8 240,
    .stF 30 16 241,
    .stF 30 24 242,
    .stF 30 32 243,
    .stF 30 40 244,
    .stF 30 48 245,
    .stF 30 56 246,
    .stF 30 64 247,
    .st32 34 0 109], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 27, 38, 44, 45, 64, 65, 66, 67, 68, 69, 70, 71],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 9, 10, 11, 12, 13, 14, 0, 16, 0, 18, 19, 0, 70, 71, 0, 6, 0, 0, 7, 0, 0, 8, 0, 9, 0, 10, 0, 0, 11, 0, 12, 0, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 0],
  [0, 0, 0, 0],
  [0, 0, 20, 21, 22, 23, 0, 25, 26, 0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 0, 39, 40, 41, 42, 43, 0, 0, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(245, (.val 6)), (237, (.val 7)), (50, (.val 18)), (42, (.val 10)), (53, (.val 19)), (236, (.val 8)), (45, (.val 13)), (46, (.val 14)), (43, (.val 11)), (44, (.val 12))], [(109, (.flg true 0)), (68, (.flg false 1048512)), (107, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(239, (.val 0)), (240, (.val 1)), (241, (.val 2)), (242, (.val 3)), (243, (.val 4)), (244, (.val 5)), (245, (.val 6)), (246, (.val 7)), (247, (.val 8))], [(1, .env), (109, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 639), (3, 639)]

theorem core0 (s6 s7 u0 u1 u2 u3 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ)
    (ex15 : x15 = ((60:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = (u0 * x15))
    (ex17 : x17 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x16 + x17))
    (ex19 : x19 = (u2 + u3))
    (ex20 : x20 = (s7 - s6))
    (ex21 : x21 = (x18 * x20))
    (ex22 : x22 = (u1 + x21))
    (ex23 : x23 = (x19 - x21))
    (ex24 : x24 = ((1:ℤ):ℝ)/((256:ℕ):ℝ))
    (ex25 : x25 = (x22 * x24))
    (ex26 : x26 = (s6 + x25))
    (ex27 : x27 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (ex28 : x28 = (x23 * x27))
    (ex29 : x29 = (s7 + x28))
    (ex30 : x30 = (x29 - x26))
    (ex31 : x31 = (x18 * x30))
    (ex32 : x32 = (u1 + x31))
    (ex33 : x33 = (x22 + x32))
    (ex34 : x34 = (x27 * x33))
    (ex35 : x35 = (s6 + x34))
    (ex36 : x36 = (x19 - x31))
    (ex37 : x37 = (x23 + x36))
    (ex38 : x38 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s7 + x39))
    (ey0 : y0 = ((512:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (x35 - s6))
    (ey3 : y3 = (y0 * y2))
    (ey4 : y4 = (x40 - s7))
    (ey5 : y5 = (y1 * y4))
    (ey6 : y6 = (y3 + y5))
    (ey7 : y7 = (u2 + u3))
    (ey8 : y8 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey9 : y9 = (u1 + y7))
    (ey10 : y10 = (y8 * y9))
    : y6 = y10 := by
  have h12 : x16 = 60*u0 := by linear_combination ex16 + (u0)*ex15
  have h13 : x18 = 4 + 60*u0 := by linear_combination ex18 + h12 + ex17
  have h14 : x21 = -4*s6 - 60*s6*u0 + 4*s7 + 60*s7*u0 := by linear_combination ex21 + (x20)*h13 + (4 + 60*u0)*ex20
  have h15 : x22 = -4*s6 - 60*s6*u0 + 4*s7 + 60*s7*u0 + u1 := by linear_combination ex22 + h14
  have h16 : x23 = 4*s6 + 60*s6*u0 - 4*s7 - 60*s7*u0 + u2 + u3 := by linear_combination ex23 + ex19 - h14
  have h17 : x28 = 1/128*s6 + 15/128*s6*u0 - 1/128*s7 - 15/128*s7*u0 + 1/512*u2 + 1/512*u3 := by linear_combination ex28 + (x27)*h16 + (4*s6 + 60*s6*u0 - 4*s7 - 60*s7*u0 + u2 + u3)*ex27
  have h18 : x29 = 1/128*s6 + 15/128*s6*u0 + 127/128*s7 - 15/128*s7*u0 + 1/512*u2 + 1/512*u3 := by linear_combination ex29 + h17
  have h19 : x25 = -1/64*s6 - 15/64*s6*u0 + 1/64*s7 + 15/64*s7*u0 + 1/256*u1 := by linear_combination ex25 + (x24)*h15 + (-4*s6 - 60*s6*u0 + 4*s7 + 60*s7*u0 + u1)*ex24
  have h20 : x26 = 63/64*s6 - 15/64*s6*u0 + 1/64*s7 + 15/64*s7*u0 + 1/256*u1 := by linear_combination ex26 + h19
  have h21 : x30 = -125/128*s6 + 45/128*s6*u0 + 125/128*s7 - 45/128*s7*u0 - 1/256*u1 + 1/512*u2 + 1/512*u3 := by linear_combination ex30 + h18 - h20
  have h22 : x31 = -125/32*s6 - 915/16*s6*u0 + 675/32*s6*u0^(2:ℕ) + 125/32*s7 + 915/16*s7*u0 - 675/32*s7*u0^(2:ℕ) - 15/64*u0*u1 + 15/128*u0*u2 + 15/128*u0*u3 - 1/64*u1 + 1/128*u2 + 1/128*u3 := by linear_combination ex31 + (x30)*h13 + (4 + 60*u0)*h21
  have h23 : x32 = -125/32*s6 - 915/16*s6*u0 + 675/32*s6*u0^(2:ℕ) + 125/32*s7 + 915/16*s7*u0 - 675/32*s7*u0^(2:ℕ) - 15/64*u0*u1 + 15/128*u0*u2 + 15/128*u0*u3 + 63/64*u1 + 1/128*u2 + 1/128*u3 := by linear_combination ex32 + h22
  have h24 : x33 = -253/32*s6 - 1875/16*s6*u0 + 675/32*s6*u0^(2:ℕ) + 253/32*s7 + 1875/16*s7*u0 - 675/32*s7*u0^(2:ℕ) - 15/64*u0*u1 + 15/128*u0*u2 + 15/128*u0*u3 + 127/64*u1 + 1/128*u2 + 1/128*u3 := by linear_combination ex33 + h15 + h23
  have h25 : x34 = -253/16384*s6 - 1875/8192*s6*u0 + 675/16384*s6*u0^(2:ℕ) + 253/16384*s7 + 1875/8192*s7*u0 - 675/16384*s7*u0^(2:ℕ) - 15/32768*u0*u1 + 15/65536*u0*u2 + 15/65536*u0*u3 + 127/32768*u1 + 1/65536*u2 + 1/65536*u3 := by linear_combination ex34 + (x33)*ex27 + (1/512)*h24
  have h26 : x35 = 16131/16384*s6 - 1875/8192*s6*u0 + 675/16384*s6*u0^(2:ℕ) + 253/16384*s7 + 1875/8192*s7*u0 - 675/16384*s7*u0^(2:ℕ) - 15/32768*u0*u1 + 15/65536*u0*u2 + 15/65536*u0*u3 + 127/32768*u1 + 1/65536*u2 + 1/65536*u3 := by linear_combination ex35 + h25
  have h27 : x36 = 125/32*s6 + 915/16*s6*u0 - 675/32*s6*u0^(2:ℕ) - 125/32*s7 - 915/16*s7*u0 + 675/32*s7*u0^(2:ℕ) + 15/64*u0*u1 - 15/128*u0*u2 - 15/128*u0*u3 + 1/64*u1 + 127/128*u2 + 127/128*u3 := by linear_combination ex36 + ex19 - h22
  have h28 : x37 = 253/32*s6 + 1875/16*s6*u0 - 675/32*s6*u0^(2:ℕ) - 253/32*s7 - 1875/16*s7*u0 + 675/32*s7*u0^(2:ℕ) + 15/64*u0*u1 - 15/128*u0*u2 - 15/128*u0*u3 + 1/64*u1 + 255/128*u2 + 255/128*u3 := by linear_combination ex37 + h16 + h27
  have h29 : x39 = 253/32768*s6 + 1875/16384*s6*u0 - 675/32768*s6*u0^(2:ℕ) - 253/32768*s7 - 1875/16384*s7*u0 + 675/32768*s7*u0^(2:ℕ) + 15/65536*u0*u1 - 15/131072*u0*u2 - 15/131072*u0*u3 + 1/65536*u1 + 255/131072*u2 + 255/131072*u3 := by linear_combination ex39 + (x38)*h28 + (253/32*s6 + 1875/16*s6*u0 - 675/32*s6*u0^(2:ℕ) - 253/32*s7 - 1875/16*s7*u0 + 675/32*s7*u0^(2:ℕ) + 15/64*u0*u1 - 15/128*u0*u2 - 15/128*u0*u3 + 1/64*u1 + 255/128*u2 + 255/128*u3)*ex38
  have h30 : x40 = 253/32768*s6 + 1875/16384*s6*u0 - 675/32768*s6*u0^(2:ℕ) + 32515/32768*s7 - 1875/16384*s7*u0 + 675/32768*s7*u0^(2:ℕ) + 15/65536*u0*u1 - 15/131072*u0*u2 - 15/131072*u0*u3 + 1/65536*u1 + 255/131072*u2 + 255/131072*u3 := by linear_combination ex40 + h29
  have h31 : y9 = u1 + u2 + u3 := by linear_combination ey9 + ey7
  have h32 : y2 = -253/16384*s6 - 1875/8192*s6*u0 + 675/16384*s6*u0^(2:ℕ) + 253/16384*s7 + 1875/8192*s7*u0 - 675/16384*s7*u0^(2:ℕ) - 15/32768*u0*u1 + 15/65536*u0*u2 + 15/65536*u0*u3 + 127/32768*u1 + 1/65536*u2 + 1/65536*u3 := by linear_combination ey2 + h26
  have h33 : y3 = -253/32*s6 - 1875/16*s6*u0 + 675/32*s6*u0^(2:ℕ) + 253/32*s7 + 1875/16*s7*u0 - 675/32*s7*u0^(2:ℕ) - 15/64*u0*u1 + 15/128*u0*u2 + 15/128*u0*u3 + 127/64*u1 + 1/128*u2 + 1/128*u3 := by linear_combination ey3 + (y2)*ey0 + (512)*h32
  have h34 : y4 = 253/32768*s6 + 1875/16384*s6*u0 - 675/32768*s6*u0^(2:ℕ) - 253/32768*s7 - 1875/16384*s7*u0 + 675/32768*s7*u0^(2:ℕ) + 15/65536*u0*u1 - 15/131072*u0*u2 - 15/131072*u0*u3 + 1/65536*u1 + 255/131072*u2 + 255/131072*u3 := by linear_combination ey4 + h30
  have h35 : y5 = 253/32*s6 + 1875/16*s6*u0 - 675/32*s6*u0^(2:ℕ) - 253/32*s7 - 1875/16*s7*u0 + 675/32*s7*u0^(2:ℕ) + 15/64*u0*u1 - 15/128*u0*u2 - 15/128*u0*u3 + 1/64*u1 + 255/128*u2 + 255/128*u3 := by linear_combination ey5 + (y4)*ey1 + (1024)*h34
  have h36 : y6 = 2*u1 + 2*u2 + 2*u3 := by linear_combination ey6 + h33 + h35
  have h37 : y10 = 2*u1 + 2*u2 + 2*u3 := by linear_combination ey10 + (y9)*ey8 + (2)*h31
  have h38 : y6 = y10 := by linear_combination h36 - h37
  exact h38

/-- signed heat balance in joules -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((512:ℝ) * ((n 6) - (s 6))) + ((1024:ℝ) * ((n 7) - (s 7)))) = ((2:ℝ) * ((u 1) + ((u 2) + (u 3))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.input wf s u 1 10 rfl rfl), ← (Graph.input wf s u 2 11 rfl rfl), ← (Graph.input wf s u 3 12 rfl rfl)]
  exact core0 (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (512:ℝ) (1024:ℝ) _ _ _ _ _ _ (2:ℝ) _ _ (Graph.row wf s u 0 15 (.lit 0x404e000000000000 (60) 1) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 2 17 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 3 18 (.bin .add 16 17) rfl rfl) (Graph.row wf s u 4 19 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 5 20 (.bin .sub 7 6) rfl rfl) (Graph.row wf s u 6 21 (.bin .mul 18 20) rfl rfl) (Graph.row wf s u 7 22 (.bin .add 10 21) rfl rfl) (Graph.row wf s u 8 23 (.bin .sub 19 21) rfl rfl) (Graph.row wf s u 9 24 (.lit 0x3f70000000000000 (1) 256) rfl rfl) (Graph.row wf s u 10 25 (.bin .mul 22 24) rfl rfl) (Graph.row wf s u 11 26 (.bin .add 6 25) rfl rfl) (Graph.row wf s u 12 27 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (Graph.row wf s u 13 28 (.bin .mul 23 27) rfl rfl) (Graph.row wf s u 14 29 (.bin .add 7 28) rfl rfl) (Graph.row wf s u 15 30 (.bin .sub 29 26) rfl rfl) (Graph.row wf s u 16 31 (.bin .mul 18 30) rfl rfl) (Graph.row wf s u 17 32 (.bin .add 10 31) rfl rfl) (Graph.row wf s u 18 33 (.bin .add 22 32) rfl rfl) (Graph.row wf s u 19 34 (.bin .mul 27 33) rfl rfl) (Graph.row wf s u 20 35 (.bin .add 6 34) rfl rfl) (Graph.row wf s u 21 36 (.bin .sub 19 31) rfl rfl) (Graph.row wf s u 22 37 (.bin .add 23 36) rfl rfl) (Graph.row wf s u 23 38 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 24 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 25 40 (.bin .add 7 39) rfl rfl) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl

theorem core1 (s6 s7 u0 u1 u2 u3 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 : ℝ)
    (ex15 : x15 = ((60:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = (u0 * x15))
    (ex17 : x17 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x16 + x17))
    (ex19 : x19 = (u2 + u3))
    (ex20 : x20 = (s7 - s6))
    (ex21 : x21 = (x18 * x20))
    (ex22 : x22 = (u1 + x21))
    (ex23 : x23 = (x19 - x21))
    (ex24 : x24 = ((1:ℤ):ℝ)/((256:ℕ):ℝ))
    (ex25 : x25 = (x22 * x24))
    (ex26 : x26 = (s6 + x25))
    (ex27 : x27 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (ex28 : x28 = (x23 * x27))
    (ex29 : x29 = (s7 + x28))
    (ex30 : x30 = (x29 - x26))
    (ex31 : x31 = (x18 * x30))
    (ex32 : x32 = (u1 + x31))
    (ex33 : x33 = (x22 + x32))
    (ex34 : x34 = (x27 * x33))
    (ex35 : x35 = (s6 + x34))
    (ex36 : x36 = (x19 - x31))
    (ex37 : x37 = (x23 + x36))
    (ex38 : x38 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s7 + x39))
    (ey0 : y0 = (s7 - s6))
    (ey1 : y1 = (x40 - x35))
    (ey2 : y2 = (y1 - y0))
    (ey3 : y3 = ((60:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (u0 * y3))
    (ey5 : y5 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (u2 + u3))
    (ey8 : y8 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (ey9 : y9 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ey10 : y10 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey11 : y11 = (y6 * y10))
    (ey12 : y12 = (y8 * y11))
    (ey13 : y13 = (y9 * y11))
    (ey14 : y14 = (y12 + y13))
    (ey15 : y15 = (y7 * y10))
    (ey16 : y16 = (y9 * y15))
    (ey17 : y17 = (u1 * y10))
    (ey18 : y18 = (y8 * y17))
    (ey19 : y19 = (y16 - y18))
    (ey20 : y20 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ey21 : y21 = (y14 * y20))
    (ey22 : y22 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey23 : y23 = (y22 - y21))
    (ey24 : y24 = (y0 * y14))
    (ey25 : y25 = (y19 - y24))
    (ey26 : y26 = (y23 * y25))
    : y2 = y26 := by
  have h12 : x16 = 60*u0 := by linear_combination ex16 + (u0)*ex15
  have h13 : x18 = 4 + 60*u0 := by linear_combination ex18 + h12 + ex17
  have h14 : x21 = -4*s6 - 60*s6*u0 + 4*s7 + 60*s7*u0 := by linear_combination ex21 + (x20)*h13 + (4 + 60*u0)*ex20
  have h15 : x22 = -4*s6 - 60*s6*u0 + 4*s7 + 60*s7*u0 + u1 := by linear_combination ex22 + h14
  have h16 : x23 = 4*s6 + 60*s6*u0 - 4*s7 - 60*s7*u0 + u2 + u3 := by linear_combination ex23 + ex19 - h14
  have h17 : x25 = -1/64*s6 - 15/64*s6*u0 + 1/64*s7 + 15/64*s7*u0 + 1/256*u1 := by linear_combination ex25 + (x24)*h15 + (-4*s6 - 60*s6*u0 + 4*s7 + 60*s7*u0 + u1)*ex24
  have h18 : x26 = 63/64*s6 - 15/64*s6*u0 + 1/64*s7 + 15/64*s7*u0 + 1/256*u1 := by linear_combination ex26 + h17
  have h19 : x28 = 1/128*s6 + 15/128*s6*u0 - 1/128*s7 - 15/128*s7*u0 + 1/512*u2 + 1/512*u3 := by linear_combination ex28 + (x27)*h16 + (4*s6 + 60*s6*u0 - 4*s7 - 60*s7*u0 + u2 + u3)*ex27
  have h20 : x29 = 1/128*s6 + 15/128*s6*u0 + 127/128*s7 - 15/128*s7*u0 + 1/512*u2 + 1/512*u3 := by linear_combination ex29 + h19
  have h21 : x30 = -125/128*s6 + 45/128*s6*u0 + 125/128*s7 - 45/128*s7*u0 - 1/256*u1 + 1/512*u2 + 1/512*u3 := by linear_combination ex30 + h20 - h18
  have h22 : x31 = -125/32*s6 - 915/16*s6*u0 + 675/32*s6*u0^(2:ℕ) + 125/32*s7 + 915/16*s7*u0 - 675/32*s7*u0^(2:ℕ) - 15/64*u0*u1 + 15/128*u0*u2 + 15/128*u0*u3 - 1/64*u1 + 1/128*u2 + 1/128*u3 := by linear_combination ex31 + (x30)*h13 + (4 + 60*u0)*h21
  have h23 : x32 = -125/32*s6 - 915/16*s6*u0 + 675/32*s6*u0^(2:ℕ) + 125/32*s7 + 915/16*s7*u0 - 675/32*s7*u0^(2:ℕ) - 15/64*u0*u1 + 15/128*u0*u2 + 15/128*u0*u3 + 63/64*u1 + 1/128*u2 + 1/128*u3 := by linear_combination ex32 + h22
  have h24 : x33 = -253/32*s6 - 1875/16*s6*u0 + 675/32*s6*u0^(2:ℕ) + 253/32*s7 + 1875/16*s7*u0 - 675/32*s7*u0^(2:ℕ) - 15/64*u0*u1 + 15/128*u0*u2 + 15/128*u0*u3 + 127/64*u1 + 1/128*u2 + 1/128*u3 := by linear_combination ex33 + h15 + h23
  have h25 : x34 = -253/16384*s6 - 1875/8192*s6*u0 + 675/16384*s6*u0^(2:ℕ) + 253/16384*s7 + 1875/8192*s7*u0 - 675/16384*s7*u0^(2:ℕ) - 15/32768*u0*u1 + 15/65536*u0*u2 + 15/65536*u0*u3 + 127/32768*u1 + 1/65536*u2 + 1/65536*u3 := by linear_combination ex34 + (x33)*ex27 + (1/512)*h24
  have h26 : x35 = 16131/16384*s6 - 1875/8192*s6*u0 + 675/16384*s6*u0^(2:ℕ) + 253/16384*s7 + 1875/8192*s7*u0 - 675/16384*s7*u0^(2:ℕ) - 15/32768*u0*u1 + 15/65536*u0*u2 + 15/65536*u0*u3 + 127/32768*u1 + 1/65536*u2 + 1/65536*u3 := by linear_combination ex35 + h25
  have h27 : x36 = 125/32*s6 + 915/16*s6*u0 - 675/32*s6*u0^(2:ℕ) - 125/32*s7 - 915/16*s7*u0 + 675/32*s7*u0^(2:ℕ) + 15/64*u0*u1 - 15/128*u0*u2 - 15/128*u0*u3 + 1/64*u1 + 127/128*u2 + 127/128*u3 := by linear_combination ex36 + ex19 - h22
  have h28 : x37 = 253/32*s6 + 1875/16*s6*u0 - 675/32*s6*u0^(2:ℕ) - 253/32*s7 - 1875/16*s7*u0 + 675/32*s7*u0^(2:ℕ) + 15/64*u0*u1 - 15/128*u0*u2 - 15/128*u0*u3 + 1/64*u1 + 255/128*u2 + 255/128*u3 := by linear_combination ex37 + h16 + h27
  have h29 : x39 = 253/32768*s6 + 1875/16384*s6*u0 - 675/32768*s6*u0^(2:ℕ) - 253/32768*s7 - 1875/16384*s7*u0 + 675/32768*s7*u0^(2:ℕ) + 15/65536*u0*u1 - 15/131072*u0*u2 - 15/131072*u0*u3 + 1/65536*u1 + 255/131072*u2 + 255/131072*u3 := by linear_combination ex39 + (x38)*h28 + (253/32*s6 + 1875/16*s6*u0 - 675/32*s6*u0^(2:ℕ) - 253/32*s7 - 1875/16*s7*u0 + 675/32*s7*u0^(2:ℕ) + 15/64*u0*u1 - 15/128*u0*u2 - 15/128*u0*u3 + 1/64*u1 + 255/128*u2 + 255/128*u3)*ex38
  have h30 : x40 = 253/32768*s6 + 1875/16384*s6*u0 - 675/32768*s6*u0^(2:ℕ) + 32515/32768*s7 - 1875/16384*s7*u0 + 675/32768*s7*u0^(2:ℕ) + 15/65536*u0*u1 - 15/131072*u0*u2 - 15/131072*u0*u3 + 1/65536*u1 + 255/131072*u2 + 255/131072*u3 := by linear_combination ex40 + h29
  have h31 : y1 = -32009/32768*s6 + 5625/16384*s6*u0 - 2025/32768*s6*u0^(2:ℕ) + 32009/32768*s7 - 5625/16384*s7*u0 + 2025/32768*s7*u0^(2:ℕ) + 45/65536*u0*u1 - 45/131072*u0*u2 - 45/131072*u0*u3 - 253/65536*u1 + 253/131072*u2 + 253/131072*u3 := by linear_combination ey1 + h30 - h26
  have h32 : y4 = 60*u0 := by linear_combination ey4 + (u0)*ey3
  have h33 : y6 = 4 + 60*u0 := by linear_combination ey6 + h32 + ey5
  have h34 : y11 = 8 + 120*u0 := by linear_combination ey11 + (y10)*h33 + (4 + 60*u0)*ey10
  have h35 : y12 = 1/64 + 15/64*u0 := by linear_combination ey12 + (y11)*ey8 + (1/512)*h34
  have h36 : y13 = 1/128 + 15/128*u0 := by linear_combination ey13 + (y11)*ey9 + (1/1024)*h34
  have h37 : y14 = 3/128 + 45/128*u0 := by linear_combination ey14 + h35 + h36
  have h38 : y15 = 2*u2 + 2*u3 := by linear_combination ey15 + (y10)*ey7 + (u2 + u3)*ey10
  have h39 : y16 = 1/512*u2 + 1/512*u3 := by linear_combination ey16 + (y15)*ey9 + (1/1024)*h38
  have h40 : y17 = 2*u1 := by linear_combination ey17 + (u1)*ey10
  have h41 : y18 = 1/256*u1 := by linear_combination ey18 + (y17)*ey8 + (1/512)*h40
  have h42 : y19 = -1/256*u1 + 1/512*u2 + 1/512*u3 := by linear_combination ey19 + h39 - h41
  have h43 : y21 = 3/256 + 45/256*u0 := by linear_combination ey21 + (y20)*h37 + (3/128 + 45/128*u0)*ey20
  have h44 : y23 = 253/256 - 45/256*u0 := by linear_combination ey23 + ey22 - h43
  have h45 : y24 = -3/128*s6 - 45/128*s6*u0 + 3/128*s7 + 45/128*s7*u0 := by linear_combination ey24 + (y14)*ey0 + (-s6 + s7)*h37
  have h46 : y25 = 3/128*s6 + 45/128*s6*u0 - 3/128*s7 - 45/128*s7*u0 - 1/256*u1 + 1/512*u2 + 1/512*u3 := by linear_combination ey25 + h42 - h45
  have h47 : y2 = 759/32768*s6 + 5625/16384*s6*u0 - 2025/32768*s6*u0^(2:ℕ) - 759/32768*s7 - 5625/16384*s7*u0 + 2025/32768*s7*u0^(2:ℕ) + 45/65536*u0*u1 - 45/131072*u0*u2 - 45/131072*u0*u3 - 253/65536*u1 + 253/131072*u2 + 253/131072*u3 := by linear_combination ey2 + h31 - ey0
  have h48 : y26 = 759/32768*s6 + 5625/16384*s6*u0 - 2025/32768*s6*u0^(2:ℕ) - 759/32768*s7 - 5625/16384*s7*u0 + 2025/32768*s7*u0^(2:ℕ) + 45/65536*u0*u1 - 45/131072*u0*u2 - 45/131072*u0*u3 - 253/65536*u1 + 253/131072*u2 + 253/131072*u3 := by linear_combination ey26 + (y25)*h44 + (253/256 - 45/256*u0)*h46
  have h49 : y2 = y26 := by linear_combination h47 - h48
  exact h49

/-- Heun change in room minus load temperature -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((n 7) - (n 6)) - ((s 7) - (s 6))) = (((1:ℝ) - ((((1/512:ℝ) * ((((u 0) * (60:ℝ)) + (4:ℝ)) * (2:ℝ))) + ((1/1024:ℝ) * ((((u 0) * (60:ℝ)) + (4:ℝ)) * (2:ℝ)))) * (1/2:ℝ))) * ((((1/1024:ℝ) * (((u 2) + (u 3)) * (2:ℝ))) - ((1/512:ℝ) * ((u 1) * (2:ℝ)))) - (((s 7) - (s 6)) * (((1/512:ℝ) * ((((u 0) * (60:ℝ)) + (4:ℝ)) * (2:ℝ))) + ((1/1024:ℝ) * ((((u 0) * (60:ℝ)) + (4:ℝ)) * (2:ℝ)))))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.input wf s u 0 9 rfl rfl), ← (Graph.input wf s u 2 11 rfl rfl), ← (Graph.input wf s u 3 12 rfl rfl), ← (Graph.input wf s u 1 10 rfl rfl)]
  exact core1 (g.valR s u 6) (g.valR s u 7) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) _ _ _ (60:ℝ) _ (4:ℝ) _ _ (1/512:ℝ) (1/1024:ℝ) (2:ℝ) _ _ _ _ _ _ _ _ _ (1/2:ℝ) _ (1:ℝ) _ _ _ _ (Graph.row wf s u 0 15 (.lit 0x404e000000000000 (60) 1) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 2 17 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 3 18 (.bin .add 16 17) rfl rfl) (Graph.row wf s u 4 19 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 5 20 (.bin .sub 7 6) rfl rfl) (Graph.row wf s u 6 21 (.bin .mul 18 20) rfl rfl) (Graph.row wf s u 7 22 (.bin .add 10 21) rfl rfl) (Graph.row wf s u 8 23 (.bin .sub 19 21) rfl rfl) (Graph.row wf s u 9 24 (.lit 0x3f70000000000000 (1) 256) rfl rfl) (Graph.row wf s u 10 25 (.bin .mul 22 24) rfl rfl) (Graph.row wf s u 11 26 (.bin .add 6 25) rfl rfl) (Graph.row wf s u 12 27 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (Graph.row wf s u 13 28 (.bin .mul 23 27) rfl rfl) (Graph.row wf s u 14 29 (.bin .add 7 28) rfl rfl) (Graph.row wf s u 15 30 (.bin .sub 29 26) rfl rfl) (Graph.row wf s u 16 31 (.bin .mul 18 30) rfl rfl) (Graph.row wf s u 17 32 (.bin .add 10 31) rfl rfl) (Graph.row wf s u 18 33 (.bin .add 22 32) rfl rfl) (Graph.row wf s u 19 34 (.bin .mul 27 33) rfl rfl) (Graph.row wf s u 20 35 (.bin .add 6 34) rfl rfl) (Graph.row wf s u 21 36 (.bin .sub 19 31) rfl rfl) (Graph.row wf s u 22 37 (.bin .add 23 36) rfl rfl) (Graph.row wf s u 23 38 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 24 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 25 40 (.bin .add 7 39) rfl rfl) rfl rfl rfl (by norm_num) rfl (by norm_num) rfl rfl (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl (by norm_num) rfl rfl rfl rfl

theorem core2 (s6 s7 s8 u0 u1 u2 u3 u4 u5 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x66 x67 y0 : ℝ)
    (ex15 : x15 = ((60:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex16 : x16 = (u0 * x15))
    (ex17 : x17 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex18 : x18 = (x16 + x17))
    (ex19 : x19 = (u2 + u3))
    (ex20 : x20 = (s7 - s6))
    (ex21 : x21 = (x18 * x20))
    (ex22 : x22 = (u1 + x21))
    (ex23 : x23 = (x19 - x21))
    (ex24 : x24 = ((1:ℤ):ℝ)/((256:ℕ):ℝ))
    (ex25 : x25 = (x22 * x24))
    (ex26 : x26 = (s6 + x25))
    (ex27 : x27 = ((1:ℤ):ℝ)/((512:ℕ):ℝ))
    (ex28 : x28 = (x23 * x27))
    (ex29 : x29 = (s7 + x28))
    (ex30 : x30 = (x29 - x26))
    (ex31 : x31 = (x18 * x30))
    (ex32 : x32 = (u1 + x31))
    (ex33 : x33 = (x22 + x32))
    (ex34 : x34 = (x27 * x33))
    (ex35 : x35 = (s6 + x34))
    (ex36 : x36 = (x19 - x31))
    (ex37 : x37 = (x23 + x36))
    (ex38 : x38 = ((1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s7 + x39))
    (ex41 : x41 = (s8 + u4))
    (ex42 : x42 = (u5 + x41))
    (ex43 : x43 = (-s6))
    (ex44 : x44 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex46b : x43 ≤ x44 → x46 = x44)
    (ex47 : x47 = (-s7))
    (ex48b : x47 ≤ x44 → x48 = x44)
    (ex49 : x49 = (x46 + x48))
    (ex50 : x50 = (-x26))
    (ex51b : x50 ≤ x44 → x51 = x44)
    (ex52 : x52 = (x49 + x51))
    (ex53 : x53 = (-x29))
    (ex54b : x53 ≤ x44 → x54 = x44)
    (ex55 : x55 = (x52 + x54))
    (ex56 : x56 = (-x35))
    (ex57b : x56 ≤ x44 → x57 = x44)
    (ex58 : x58 = (x55 + x57))
    (ex59 : x59 = (-x40))
    (ex60b : x59 ≤ x44 → x60 = x44)
    (ex61 : x61 = (x58 + x60))
    (ex62 : x62 = (x42 + x61))
    (ex63b : x62 ≤ x44 → x63 = x44)
    (ex64 : x64 = ((240:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex66 : x66 = ((256:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex67 : x67 = ((-1024:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x64 ≤ s6 + ((0:ℕ):ℝ)/2^0)
    (g2 : x66 ≤ s7 + ((0:ℕ):ℝ)/2^0)
    (g5 : s8 ≤ x44 + ((0:ℕ):ℝ)/2^0)
    (g6 : x44 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g7 : u0 ≤ x45 + ((0:ℕ):ℝ)/2^0)
    (g8 : x67 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g9 : u1 ≤ x44 + ((0:ℕ):ℝ)/2^0)
    (g10 : x44 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g12 : x44 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g15 : u4 ≤ x44 + ((0:ℕ):ℝ)/2^0)
    (g17 : u5 ≤ x44 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : x63 = y0 := by
  have h0 : (0:ℝ) ≤ -240 + s6 := by linear_combination g0 - ex64
  have h2 : (0:ℝ) ≤ -256 + s7 := by linear_combination g2 - ex66
  have h5 : (0:ℝ) ≤ -s8 := by linear_combination g5 + ex44
  have h6 : (0:ℝ) ≤ u0 := by linear_combination g6 - ex44
  have h7 : (0:ℝ) ≤ 1 - u0 := by linear_combination g7 + ex45
  have h8 : (0:ℝ) ≤ 1024 + u1 := by linear_combination g8 - ex67
  have h9 : (0:ℝ) ≤ -u1 := by linear_combination g9 + ex44
  have h10 : (0:ℝ) ≤ u2 := by linear_combination g10 - ex44
  have h12 : (0:ℝ) ≤ u3 := by linear_combination g12 - ex44
  have h15 : (0:ℝ) ≤ -u4 := by linear_combination g15 + ex44
  have h17 : (0:ℝ) ≤ -u5 := by linear_combination g17 + ex44
  have h18 : (0:ℝ) ≤ s6 := by linear_combination h0
  have h19 : x43 ≤ x44 := by linear_combination h18 + ex43 - ex44
  have h20 : (0:ℝ) ≤ s7 := by linear_combination h2
  have h21 : x47 ≤ x44 := by linear_combination h20 + ex47 - ex44
  have h22 : x16 = 60*u0 := by linear_combination ex16 + (u0)*ex15
  have h23 : x18 = 4 + 60*u0 := by linear_combination ex18 + h22 + ex17
  have h24 : x21 = -4*s6 - 60*s6*u0 + 4*s7 + 60*s7*u0 := by linear_combination ex21 + (x20)*h23 + (4 + 60*u0)*ex20
  have h25 : x22 = -4*s6 - 60*s6*u0 + 4*s7 + 60*s7*u0 + u1 := by linear_combination ex22 + h24
  have h26 : x25 = -1/64*s6 - 15/64*s6*u0 + 1/64*s7 + 15/64*s7*u0 + 1/256*u1 := by linear_combination ex25 + (x24)*h25 + (-4*s6 - 60*s6*u0 + 4*s7 + 60*s7*u0 + u1)*ex24
  have h27 : x26 = 63/64*s6 - 15/64*s6*u0 + 1/64*s7 + 15/64*s7*u0 + 1/256*u1 := by linear_combination ex26 + h26
  have h28 : x50 = -63/64*s6 + 15/64*s6*u0 - 1/64*s7 - 15/64*s7*u0 - 1/256*u1 := by linear_combination ex50 - h27
  have h29 : (0:ℝ) < s6 := by linear_combination h0
  have h30 : (0:ℝ) < s7 := by linear_combination h2
  have h31 : (0:ℝ) ≤ 63/64*s6 - 15/64*s6*u0 + 1/64*s7 + 15/64*s7*u0 + 1/256*u1 := by linear_combination 3/4*h29 + 15/64*(mul_nonneg h30.le h6) + 15/64*(mul_nonneg h29.le h7) + 1/65536*(mul_nonneg h9 h2) + 1/65536*(mul_nonneg h30.le h8)
  have h32 : x50 ≤ x44 := by linear_combination h31 + h28 - ex44
  have h33 : x23 = 4*s6 + 60*s6*u0 - 4*s7 - 60*s7*u0 + u2 + u3 := by linear_combination ex23 + ex19 - h24
  have h34 : x28 = 1/128*s6 + 15/128*s6*u0 - 1/128*s7 - 15/128*s7*u0 + 1/512*u2 + 1/512*u3 := by linear_combination ex28 + (x27)*h33 + (4*s6 + 60*s6*u0 - 4*s7 - 60*s7*u0 + u2 + u3)*ex27
  have h35 : x29 = 1/128*s6 + 15/128*s6*u0 + 127/128*s7 - 15/128*s7*u0 + 1/512*u2 + 1/512*u3 := by linear_combination ex29 + h34
  have h36 : x53 = -1/128*s6 - 15/128*s6*u0 - 127/128*s7 + 15/128*s7*u0 - 1/512*u2 - 1/512*u3 := by linear_combination ex53 - h35
  have h37 : (0:ℝ) ≤ 1/128*s6 + 15/128*s6*u0 + 127/128*s7 - 15/128*s7*u0 + 1/512*u2 + 1/512*u3 := by linear_combination 1/512*h10 + 1/512*h12 + 7/8*h30 + 15/128*(mul_nonneg h29.le h6) + 1/128*h29 + 15/128*(mul_nonneg h30.le h7)
  have h38 : x53 ≤ x44 := by linear_combination h37 + h36 - ex44
  have h39 : x30 = -125/128*s6 + 45/128*s6*u0 + 125/128*s7 - 45/128*s7*u0 - 1/256*u1 + 1/512*u2 + 1/512*u3 := by linear_combination ex30 + h35 - h27
  have h40 : x31 = -125/32*s6 - 915/16*s6*u0 + 675/32*s6*u0^(2:ℕ) + 125/32*s7 + 915/16*s7*u0 - 675/32*s7*u0^(2:ℕ) - 15/64*u0*u1 + 15/128*u0*u2 + 15/128*u0*u3 - 1/64*u1 + 1/128*u2 + 1/128*u3 := by linear_combination ex31 + (x30)*h23 + (4 + 60*u0)*h39
  have h41 : x32 = -125/32*s6 - 915/16*s6*u0 + 675/32*s6*u0^(2:ℕ) + 125/32*s7 + 915/16*s7*u0 - 675/32*s7*u0^(2:ℕ) - 15/64*u0*u1 + 15/128*u0*u2 + 15/128*u0*u3 + 63/64*u1 + 1/128*u2 + 1/128*u3 := by linear_combination ex32 + h40
  have h42 : x33 = -253/32*s6 - 1875/16*s6*u0 + 675/32*s6*u0^(2:ℕ) + 253/32*s7 + 1875/16*s7*u0 - 675/32*s7*u0^(2:ℕ) - 15/64*u0*u1 + 15/128*u0*u2 + 15/128*u0*u3 + 127/64*u1 + 1/128*u2 + 1/128*u3 := by linear_combination ex33 + h25 + h41
  have h43 : x34 = -253/16384*s6 - 1875/8192*s6*u0 + 675/16384*s6*u0^(2:ℕ) + 253/16384*s7 + 1875/8192*s7*u0 - 675/16384*s7*u0^(2:ℕ) - 15/32768*u0*u1 + 15/65536*u0*u2 + 15/65536*u0*u3 + 127/32768*u1 + 1/65536*u2 + 1/65536*u3 := by linear_combination ex34 + (x33)*ex27 + (1/512)*h42
  have h44 : x35 = 16131/16384*s6 - 1875/8192*s6*u0 + 675/16384*s6*u0^(2:ℕ) + 253/16384*s7 + 1875/8192*s7*u0 - 675/16384*s7*u0^(2:ℕ) - 15/32768*u0*u1 + 15/65536*u0*u2 + 15/65536*u0*u3 + 127/32768*u1 + 1/65536*u2 + 1/65536*u3 := by linear_combination ex35 + h43
  have h45 : x56 = -16131/16384*s6 + 1875/8192*s6*u0 - 675/16384*s6*u0^(2:ℕ) - 253/16384*s7 - 1875/8192*s7*u0 + 675/16384*s7*u0^(2:ℕ) + 15/32768*u0*u1 - 15/65536*u0*u2 - 15/65536*u0*u3 - 127/32768*u1 - 1/65536*u2 - 1/65536*u3 := by linear_combination ex56 - h44
  have h46 : (0:ℝ) ≤ 16131/16384*s6 - 1875/8192*s6*u0 + 675/16384*s6*u0^(2:ℕ) + 253/16384*s7 + 1875/8192*s7*u0 - 675/16384*s7*u0^(2:ℕ) - 15/32768*u0*u1 + 15/65536*u0*u2 + 15/65536*u0*u3 + 127/32768*u1 + 1/65536*u2 + 1/65536*u3 := by linear_combination 1/65536*h10 + 1/65536*h12 + 185699/245760*h29 + 3075/16384*(mul_nonneg h30.le h6) + 15/65536*(mul_nonneg h6 h10) + 15/65536*(mul_nonneg h6 h12) + 675/16384*(mul_nonneg h29.le (sq_nonneg (u0^(1:ℕ)))) + 15/32768*(mul_nonneg h6 h9) + 1875/8192*(mul_nonneg h29.le h7) + 1/15728640*(mul_nonneg h29.le h8) + 1/15728640*(mul_nonneg h9 h0) + 253/16777216*(mul_nonneg h9 h2) + 675/16384*(mul_nonneg (mul_nonneg h30.le h6) h7) + 253/16777216*(mul_nonneg h30.le h8)
  have h47 : x56 ≤ x44 := by linear_combination h46 + h45 - ex44
  have h48 : x36 = 125/32*s6 + 915/16*s6*u0 - 675/32*s6*u0^(2:ℕ) - 125/32*s7 - 915/16*s7*u0 + 675/32*s7*u0^(2:ℕ) + 15/64*u0*u1 - 15/128*u0*u2 - 15/128*u0*u3 + 1/64*u1 + 127/128*u2 + 127/128*u3 := by linear_combination ex36 + ex19 - h40
  have h49 : x37 = 253/32*s6 + 1875/16*s6*u0 - 675/32*s6*u0^(2:ℕ) - 253/32*s7 - 1875/16*s7*u0 + 675/32*s7*u0^(2:ℕ) + 15/64*u0*u1 - 15/128*u0*u2 - 15/128*u0*u3 + 1/64*u1 + 255/128*u2 + 255/128*u3 := by linear_combination ex37 + h33 + h48
  have h50 : x39 = 253/32768*s6 + 1875/16384*s6*u0 - 675/32768*s6*u0^(2:ℕ) - 253/32768*s7 - 1875/16384*s7*u0 + 675/32768*s7*u0^(2:ℕ) + 15/65536*u0*u1 - 15/131072*u0*u2 - 15/131072*u0*u3 + 1/65536*u1 + 255/131072*u2 + 255/131072*u3 := by linear_combination ex39 + (x38)*h49 + (253/32*s6 + 1875/16*s6*u0 - 675/32*s6*u0^(2:ℕ) - 253/32*s7 - 1875/16*s7*u0 + 675/32*s7*u0^(2:ℕ) + 15/64*u0*u1 - 15/128*u0*u2 - 15/128*u0*u3 + 1/64*u1 + 255/128*u2 + 255/128*u3)*ex38
  have h51 : x40 = 253/32768*s6 + 1875/16384*s6*u0 - 675/32768*s6*u0^(2:ℕ) + 32515/32768*s7 - 1875/16384*s7*u0 + 675/32768*s7*u0^(2:ℕ) + 15/65536*u0*u1 - 15/131072*u0*u2 - 15/131072*u0*u3 + 1/65536*u1 + 255/131072*u2 + 255/131072*u3 := by linear_combination ex40 + h50
  have h52 : x59 = -253/32768*s6 - 1875/16384*s6*u0 + 675/32768*s6*u0^(2:ℕ) - 32515/32768*s7 + 1875/16384*s7*u0 - 675/32768*s7*u0^(2:ℕ) - 15/65536*u0*u1 + 15/131072*u0*u2 + 15/131072*u0*u3 - 1/65536*u1 - 255/131072*u2 - 255/131072*u3 := by linear_combination ex59 - h51
  have h53 : (0:ℝ) ≤ 253/32768*s6 + 1875/16384*s6*u0 - 675/32768*s6*u0^(2:ℕ) + 32515/32768*s7 - 1875/16384*s7*u0 + 675/32768*s7*u0^(2:ℕ) + 15/65536*u0*u1 - 15/131072*u0*u2 - 15/131072*u0*u3 + 1/65536*u1 + 255/131072*u2 + 255/131072*u3 := by linear_combination 15/8192*h10 + 15/8192*h12 + 28763/32768*h30 + 3043/32768*(mul_nonneg h29.le h6) + 253/32768*h29 + 675/32768*(mul_nonneg h30.le (sq_nonneg (u0^(1:ℕ)))) + 1875/16384*(mul_nonneg h30.le h7) + 1/16777216*(mul_nonneg h30.le h8) + 15/131072*(mul_nonneg h10 h7) + 15/131072*(mul_nonneg h12 h7) + 675/32768*(mul_nonneg (mul_nonneg h29.le h6) h7) + 1/1048576*(mul_nonneg (mul_nonneg h29.le h6) h8) + 1/1048576*(mul_nonneg (mul_nonneg h6 h9) h0) + 1/16777216*(mul_nonneg h9 h2)
  have h54 : x59 ≤ x44 := by linear_combination h53 + h52 - ex44
  have h55 : x42 = s8 + u4 + u5 := by linear_combination ex42 + ex41
  have h56 : x46 = 0 := by linear_combination (ex46b h19) + ex44
  have h57 : x48 = 0 := by linear_combination (ex48b h21) + ex44
  have h58 : x49 = 0 := by linear_combination ex49 + h56 + h57
  have h59 : x51 = 0 := by linear_combination (ex51b h32) + ex44
  have h60 : x52 = 0 := by linear_combination ex52 + h58 + h59
  have h61 : x54 = 0 := by linear_combination (ex54b h38) + ex44
  have h62 : x55 = 0 := by linear_combination ex55 + h60 + h61
  have h63 : x57 = 0 := by linear_combination (ex57b h47) + ex44
  have h64 : x58 = 0 := by linear_combination ex58 + h62 + h63
  have h65 : x60 = 0 := by linear_combination (ex60b h54) + ex44
  have h66 : x61 = 0 := by linear_combination ex61 + h64 + h65
  have h67 : x62 = s8 + u4 + u5 := by linear_combination ex62 + h55 + h66
  have h68 : (0:ℝ) ≤ -s8 - u4 - u5 := by linear_combination h5 + h15 + h17
  have h69 : x62 ≤ x44 := by linear_combination h68 + h67 - ex44
  have h70 : x63 = 0 := by linear_combination (ex63b h69) + ex44
  have h71 : x63 = y0 := by linear_combination h70 - ey0
  exact h71

/-- point interval remains valid -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 8) = (0:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 66) (g.valR s u 67) (0:ℝ) (Graph.row wf s u 0 15 (.lit 0x404e000000000000 (60) 1) rfl rfl) (Graph.row wf s u 1 16 (.bin .mul 9 15) rfl rfl) (Graph.row wf s u 2 17 (.lit 0x4010000000000000 (4) 1) rfl rfl) (Graph.row wf s u 3 18 (.bin .add 16 17) rfl rfl) (Graph.row wf s u 4 19 (.bin .add 11 12) rfl rfl) (Graph.row wf s u 5 20 (.bin .sub 7 6) rfl rfl) (Graph.row wf s u 6 21 (.bin .mul 18 20) rfl rfl) (Graph.row wf s u 7 22 (.bin .add 10 21) rfl rfl) (Graph.row wf s u 8 23 (.bin .sub 19 21) rfl rfl) (Graph.row wf s u 9 24 (.lit 0x3f70000000000000 (1) 256) rfl rfl) (Graph.row wf s u 10 25 (.bin .mul 22 24) rfl rfl) (Graph.row wf s u 11 26 (.bin .add 6 25) rfl rfl) (Graph.row wf s u 12 27 (.lit 0x3f60000000000000 (1) 512) rfl rfl) (Graph.row wf s u 13 28 (.bin .mul 23 27) rfl rfl) (Graph.row wf s u 14 29 (.bin .add 7 28) rfl rfl) (Graph.row wf s u 15 30 (.bin .sub 29 26) rfl rfl) (Graph.row wf s u 16 31 (.bin .mul 18 30) rfl rfl) (Graph.row wf s u 17 32 (.bin .add 10 31) rfl rfl) (Graph.row wf s u 18 33 (.bin .add 22 32) rfl rfl) (Graph.row wf s u 19 34 (.bin .mul 27 33) rfl rfl) (Graph.row wf s u 20 35 (.bin .add 6 34) rfl rfl) (Graph.row wf s u 21 36 (.bin .sub 19 31) rfl rfl) (Graph.row wf s u 22 37 (.bin .add 23 36) rfl rfl) (Graph.row wf s u 23 38 (.lit 0x3f50000000000000 (1) 1024) rfl rfl) (Graph.row wf s u 24 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 25 40 (.bin .add 7 39) rfl rfl) (Graph.row wf s u 26 41 (.bin .add 8 13) rfl rfl) (Graph.row wf s u 27 42 (.bin .add 14 41) rfl rfl) (Graph.row wf s u 28 43 (.una .neg 6) rfl rfl) (Graph.row wf s u 29 44 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 30 45 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (fun h => ite_no (Graph.row wf s u 31 46 (.ite .gt 43 44 45 44) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 32 47 (.una .neg 7) rfl rfl) (fun h => ite_no (Graph.row wf s u 33 48 (.ite .gt 47 44 45 44) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 34 49 (.bin .add 46 48) rfl rfl) (Graph.row wf s u 35 50 (.una .neg 26) rfl rfl) (fun h => ite_no (Graph.row wf s u 36 51 (.ite .gt 50 44 45 44) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 37 52 (.bin .add 49 51) rfl rfl) (Graph.row wf s u 38 53 (.una .neg 29) rfl rfl) (fun h => ite_no (Graph.row wf s u 39 54 (.ite .gt 53 44 45 44) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 40 55 (.bin .add 52 54) rfl rfl) (Graph.row wf s u 41 56 (.una .neg 35) rfl rfl) (fun h => ite_no (Graph.row wf s u 42 57 (.ite .gt 56 44 45 44) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 43 58 (.bin .add 55 57) rfl rfl) (Graph.row wf s u 44 59 (.una .neg 40) rfl rfl) (fun h => ite_no (Graph.row wf s u 45 60 (.ite .gt 59 44 45 44) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 46 61 (.bin .add 58 60) rfl rfl) (Graph.row wf s u 47 62 (.bin .add 42 61) rfl rfl) (fun h => ite_no (Graph.row wf s u 48 63 (.ite .gt 62 44 45 44) rfl rfl) (not_lt.2 h)) (Graph.row wf s u 49 64 (.lit 0x406e000000000000 (240) 1) rfl rfl) (Graph.row wf s u 51 66 (.lit 0x4070000000000000 (256) 1) rfl rfl) (Graph.row wf s u 52 67 (.lit 0xc090000000000000 (-1024) 1) rfl rfl) (h.get 0 ⟨.ge, 6, 64⟩ rfl) (h.get 2 ⟨.ge, 7, 66⟩ rfl) (h.get 5 ⟨.le, 8, 44⟩ rfl) (h.get 6 ⟨.ge, 9, 44⟩ rfl) (h.get 7 ⟨.le, 9, 45⟩ rfl) (h.get 8 ⟨.ge, 10, 67⟩ rfl) (h.get 9 ⟨.le, 10, 44⟩ rfl) (h.get 10 ⟨.ge, 11, 44⟩ rfl) (h.get 12 ⟨.ge, 12, 44⟩ rfl) (h.get 15 ⟨.le, 13, 44⟩ rfl) (h.get 17 ⟨.le, 14, 44⟩ rfl) (by norm_num)

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 15 57, .test 18, .test 19])
def gStep : StepCert := ⟨640, gPlan, [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 633217, 63), (7, 977153, 64), (8, 0, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 3, 639), (19, 3, 639)], [(31, 0, 0), (33, 0, 0), (36, 942081, 64), (39, 813057, 64), (42, 633217, 63), (45, 977153, 64), (48, 0, 0)], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 639), (3, 639)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (633217, 63), (977153, 64), (0, 0)], [], 1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (633217, 63), (977153, 64), (0, 0)], []⟩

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
def stepSource : Source := ⟨9, 0, 6, [
    .state 6,
    .state 7,
    .state 8,
    .act 0,
    .act 1,
    .act 2,
    .act 3,
    .act 4,
    .act 5,
    .lit 0x404e000000000000 (60) 1,
    .bin .mul 3 9,
    .lit 0x4010000000000000 (4) 1,
    .bin .add 10 11,
    .bin .add 5 6,
    .bin .sub 1 0,
    .bin .mul 12 14,
    .bin .add 4 15,
    .bin .sub 13 15,
    .lit 0x3f70000000000000 (1) 256,
    .bin .mul 16 18,
    .bin .add 0 19,
    .lit 0x3f60000000000000 (1) 512,
    .bin .mul 17 21,
    .bin .add 1 22,
    .bin .sub 23 20,
    .bin .mul 12 24,
    .bin .add 4 25,
    .bin .sub 13 25,
    .bin .add 16 26,
    .bin .mul 21 28,
    .bin .add 0 29,
    .bin .add 17 27,
    .lit 0x3f50000000000000 (1) 1024,
    .bin .mul 31 32,
    .bin .add 1 33,
    .bin .add 2 7,
    .bin .add 8 35,
    .una .neg 0,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 37 38 39 38,
    .una .neg 1,
    .ite .gt 41 38 39 38,
    .bin .add 40 42,
    .una .neg 20,
    .ite .gt 44 38 39 38,
    .bin .add 43 45,
    .una .neg 23,
    .ite .gt 47 38 39 38,
    .bin .add 46 48,
    .una .neg 30,
    .ite .gt 50 38 39 38,
    .bin .add 49 51,
    .una .neg 34,
    .ite .gt 53 38 39 38,
    .bin .add 52 54,
    .bin .add 36 55,
    .ite .gt 56 38 39 38,
    .bin .sub 39 3,
    .bin .mul 3 58,
    .lit 0x406e000000000000 (240) 1,
    .lit 0x4074000000000000 (320) 1,
    .lit 0x4070000000000000 (256) 1,
    .lit 0xc090000000000000 (-1024) 1,
    .lit 0x4098000000000000 (1536) 1,
    .lit 0x4060000000000000 (128) 1],
  [0, 4, 5, 6, 7, 8, 30, 34, 57], [⟨.ge, 0, 60⟩, ⟨.le, 0, 61⟩, ⟨.ge, 1, 62⟩, ⟨.le, 1, 61⟩, ⟨.ge, 2, 38⟩, ⟨.le, 2, 38⟩, ⟨.ge, 3, 38⟩, ⟨.le, 3, 39⟩, ⟨.ge, 4, 63⟩, ⟨.le, 4, 38⟩, ⟨.ge, 5, 38⟩, ⟨.le, 5, 64⟩, ⟨.ge, 6, 38⟩, ⟨.le, 6, 65⟩, ⟨.ge, 7, 38⟩, ⟨.le, 7, 38⟩, ⟨.ge, 8, 38⟩, ⟨.le, 8, 38⟩, ⟨.ge, 59, 38⟩, ⟨.le, 59, 38⟩]⟩
def stepIds : List Nat := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 70, 71, 64, 65, 66, 67, 68, 69]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
