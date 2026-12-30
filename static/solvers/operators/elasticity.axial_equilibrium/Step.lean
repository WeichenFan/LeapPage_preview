import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨32, 5, [
    .lit 0x4000000000000000 (2) 1,
    .una .rcp 33,
    .una .rcp 34,
    .bin .add 38 39,
    .una .rcp 35,
    .una .rcp 36,
    .bin .add 41 42,
    .bin .mul 37 43,
    .bin .add 40 44,
    .una .rcp 45,
    .bin .mul 32 46,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 47 48,
    .bin .mul 32 49,
    .bin .mul 38 49,
    .bin .mul 48 49,
    .bin .mul 51 52,
    .bin .mul 39 49,
    .bin .mul 52 54,
    .bin .mul 44 47,
    .bin .mul 48 56,
    .bin .mul 49 57,
    .lit 0xbfb0000000000000 (-1) 16,
    .lit 0xbf50000000000000 (-1) 1024,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4050000000000000 (64) 1],
  [47, 50, 49, 51, 53, 49, 54, 55, 49, 51, 53, 49, 54, 55, 49, 51, 53, 49, 54, 55, 49, 51, 53, 49, 54, 55, 47, 57, 58, 47, 57, 58], [⟨.ge, 32, 59⟩, ⟨.le, 32, 60⟩, ⟨.ge, 33, 61⟩, ⟨.le, 33, 62⟩, ⟨.ge, 34, 61⟩, ⟨.le, 34, 62⟩, ⟨.ge, 35, 61⟩, ⟨.le, 35, 62⟩, ⟨.ge, 36, 61⟩, ⟨.le, 36, 62⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 70, 250, 91, [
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
    .madw 7 1 256 5,
    .ldF 239 7 0,
    .ldF 238 7 8,
    .ldF 237 7 16,
    .ldF 236 7 24,
    .ldF 235 7 32,
    .ldF 234 7 40,
    .ldF 233 7 48,
    .ldF 232 7 56,
    .ldF 231 7 64,
    .ldF 230 7 72,
    .ldF 229 7 80,
    .ldF 228 7 88,
    .ldF 227 7 96,
    .ldF 226 7 104,
    .ldF 225 7 112,
    .ldF 224 7 120,
    .ldF 223 7 128,
    .ldF 222 7 136,
    .ldF 221 7 144,
    .ldF 220 7 152,
    .ldF 219 7 160,
    .ldF 218 7 168,
    .ldF 240 7 176,
    .ldF 241 7 184,
    .ldF 242 7 192,
    .ldF 243 7 200,
    .ldF 244 7 208,
    .ldF 245 7 216,
    .ldF 246 7 224,
    .ldF 247 7 232,
    .ldF 248 7 240,
    .ldF 249 7 248,
    .cvta 41 2,
    .madw 43 1 40 41,
    .ldF 106 43 0,
    .ldF 107 43 8,
    .ldF 108 43 16,
    .ldF 109 43 24,
    .ldF 110 43 32,
    .una .rcp 111 107,
    .una .rcp 113 108,
    .bin .add 115 111 113,
    .una .rcp 118 109,
    .una .rcp 120 110,
    .bin .add 122 118 120,
    .immF 126 4611686018427387904,
    .bin .mul 125 126 122,
    .bin .add 128 115 125,
    .una .rcp 131 128,
    .bin .mul 133 106 131,
    .immF 161 4602678819172646912,
    .bin .mul 136 133 161,
    .bin .mul 139 106 136,
    .bin .mul 142 111 136,
    .bin .mul 145 161 136,
    .bin .mul 148 142 145,
    .bin .mul 151 113 136,
    .bin .mul 154 145 151,
    .bin .mul 157 125 133,
    .bin .mul 160 161 157,
    .bin .mul 163 136 160,
    .immF 167 13812540057145311232,
    .bit .ge 15 106 167,
    .imm32 69 1,
    .and32 16 69 15,
    .immF 169 13785518459381088256,
    .bit .le 19 106 169,
    .and32 20 16 19,
    .immF 183 4607182418800017408,
    .bit .ge 23 107 183,
    .and32 24 20 23,
    .immF 185 4634204016564240384,
    .bit .le 27 107 185,
    .and32 28 24 27,
    .bit .ge 31 108 183,
    .and32 32 28 31,
    .bit .le 35 108 185,
    .and32 36 32 35,
    .bit .ge 39 109 183,
    .and32 40 36 39,
    .bit .le 43 109 185,
    .and32 44 40 43,
    .bit .ge 47 110 183,
    .and32 48 44 47,
    .bit .le 51 110 185,
    .and32 52 48 51,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 69 1,
    .imm32 67 0], .next⟩,
  ⟨some 3, true, [
    .and32 69 69 52,
    .add32 67 67 1,
    .setpR .lt 3 67 8,
    .movF 218 142,
    .movF 219 136,
    .movF 220 154,
    .movF 221 151,
    .movF 222 136,
    .movF 223 148,
    .movF 224 142,
    .movF 225 136,
    .movF 226 154,
    .movF 227 151,
    .movF 228 136,
    .movF 229 148,
    .movF 230 142,
    .movF 231 136,
    .movF 232 154,
    .movF 233 151,
    .movF 234 136,
    .movF 235 148,
    .movF 236 142,
    .movF 237 136,
    .movF 238 139,
    .movF 239 133,
    .movF 240 148,
    .movF 241 136,
    .movF 242 151,
    .movF 243 154,
    .movF 244 133,
    .movF 245 160,
    .movF 246 163,
    .movF 247 133,
    .movF 248 160,
    .movF 249 163], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 50 3,
    .madw 52 1 256 50,
    .cvta 54 4,
    .madw 56 1 4 54,
    .stF 52 0 239,
    .stF 52 8 238,
    .stF 52 16 237,
    .stF 52 24 236,
    .stF 52 32 235,
    .stF 52 40 234,
    .stF 52 48 233,
    .stF 52 56 232,
    .stF 52 64 231,
    .stF 52 72 230,
    .stF 52 80 229,
    .stF 52 88 228,
    .stF 52 96 227,
    .stF 52 104 226,
    .stF 52 112 225,
    .stF 52 120 224,
    .stF 52 128 223,
    .stF 52 136 222,
    .stF 52 144 221,
    .stF 52 152 220,
    .stF 52 160 219,
    .stF 52 168 218,
    .stF 52 176 240,
    .stF 52 184 241,
    .stF 52 192 242,
    .stF 52 200 243,
    .stF 52 208 244,
    .stF 52 216 245,
    .stF 52 224 246,
    .stF 52 232 247,
    .stF 52 240 248,
    .stF 52 248 249,
    .st32 56 0 69], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 0, 0, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 0, 44, 45, 46, 47, 0, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(142, (.val 51)), (136, (.val 49)), (154, (.val 55)), (151, (.val 54)), (148, (.val 53)), (139, (.val 50)), (133, (.val 47)), (160, (.val 57)), (163, (.val 58))], [(69, (.flg true 0)), (52, (.flg false 1023)), (67, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(239, (.val 0)), (238, (.val 1)), (237, (.val 2)), (236, (.val 3)), (235, (.val 4)), (234, (.val 5)), (233, (.val 6)), (232, (.val 7)), (231, (.val 8)), (230, (.val 9)), (229, (.val 10)), (228, (.val 11)), (227, (.val 12)), (226, (.val 13)), (225, (.val 14)), (224, (.val 15)), (223, (.val 16)), (222, (.val 17)), (221, (.val 18)), (220, (.val 19)), (219, (.val 20)), (218, (.val 21)), (240, (.val 22)), (241, (.val 23)), (242, (.val 24)), (243, (.val 25)), (244, (.val 26)), (245, (.val 27)), (246, (.val 28)), (247, (.val 29)), (248, (.val 30)), (249, (.val 31))], [(1, .env), (69, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (x47 x48 x49 y0 : ℝ)
    (ex48 : x48 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex49 : x49 = (x47 * x48))
    (ey0 : y0 = (x49 + x49))
    : y0 = x47 := by
  norm_num at ex48
  linear_combination ey0 + (2) * ex49 + (2*x47) * ex48

/-- parallel force balance -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 2) + (n 14)) = (n 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  exact core0 (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) _ (Graph.row wf s u 11 48 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 49 (.bin .mul 47 48) rfl rfl) rfl

theorem core1 (u1 x38 x49 x51 x61 y0 : ℝ)
    (ex38 : x38 = u1⁻¹)
    (ex51 : x51 = (x38 * x49))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x61 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x51 * u1))
    : y0 = x49 := by
  have bd0 : (1:ℝ) ≤ u1 := by linear_combination g2 - ex61
  have bd1 : 0 < (1:ℝ) := by norm_num
  have bd2 : 0 < u1 := lt_of_lt_of_le bd1 bd0
  have bd3 : u1 * x38 = 1 := by rw [ex38]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination ey0 + (u1) * ex51 + (x49) * bd3

/-- first bond equilibrium -/
def Fact1 (s u n : Nat → ℝ) : Prop := ((n 3) * (u 1)) = (n 2)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 1 33 rfl rfl)]
  exact core1 (g.valR s u 33) (g.valR s u 38) (g.valR s u 49) (g.valR s u 51) (g.valR s u 61) _ (Graph.row wf s u 1 38 (.una .rcp 33) rfl rfl) (Graph.row wf s u 14 51 (.bin .mul 38 49) rfl rfl) (Graph.row wf s u 24 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 33, 61⟩ rfl) rfl

theorem core2 (u2 x39 x49 x54 x61 y0 : ℝ)
    (ex39 : x39 = u2⁻¹)
    (ex54 : x54 = (x39 * x49))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x61 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x54 * u2))
    : y0 = x49 := by
  have bd0 : (1:ℝ) ≤ u2 := by linear_combination g4 - ex61
  have bd1 : 0 < (1:ℝ) := by norm_num
  have bd2 : 0 < u2 := lt_of_lt_of_le bd1 bd0
  have bd3 : u2 * x39 = 1 := by rw [ex39]; exact mul_inv_cancel₀ bd2.ne'
  linear_combination ey0 + (u2) * ex54 + (x49) * bd3

/-- second bond equilibrium -/
def Fact2 (s u n : Nat → ℝ) : Prop := ((n 6) * (u 2)) = (n 5)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 2 34 rfl rfl)]
  exact core2 (g.valR s u 34) (g.valR s u 39) (g.valR s u 49) (g.valR s u 54) (g.valR s u 61) _ (Graph.row wf s u 2 39 (.una .rcp 34) rfl rfl) (Graph.row wf s u 17 54 (.bin .mul 39 49) rfl rfl) (Graph.row wf s u 24 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 4 ⟨.ge, 34, 61⟩ rfl) rfl

theorem core3 (u0 u1 u2 u3 u4 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x51 x54 x56 x57 x61 y0 y1 y2 y3 y4 : ℝ)
    (ex37 : x37 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = u1⁻¹)
    (ex39 : x39 = u2⁻¹)
    (ex40 : x40 = (x38 + x39))
    (ex41 : x41 = u3⁻¹)
    (ex42 : x42 = u4⁻¹)
    (ex43 : x43 = (x41 + x42))
    (ex44 : x44 = (x37 * x43))
    (ex45 : x45 = (x40 + x44))
    (ex46 : x46 = x45⁻¹)
    (ex47 : x47 = (u0 * x46))
    (ex48 : x48 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex49 : x49 = (x47 * x48))
    (ex51 : x51 = (x38 * x49))
    (ex54 : x54 = (x39 * x49))
    (ex56 : x56 = (x44 * x47))
    (ex57 : x57 = (x48 * x56))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x61 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x61 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x61 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x61 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x51 + x54))
    (ey1 : y1 = (x51 + y0))
    (ey2 : y2 = (x54 + y1))
    (ey3 : y3 = (x57 + x57))
    (ey4 : y4 = (y2 + y3))
    : y4 = u0 := by
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g2 - ex61
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g4 - ex61
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g6 - ex61
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g8 - ex61
  have h10 : x44 = 2*x41 + 2*x42 := by linear_combination ex44 + (x43)*ex37 + (2)*ex43
  have h11 : x45 = x38 + x39 + 2*x41 + 2*x42 := by linear_combination ex45 + ex40 + h10
  have h12 : x49 = 1/2*u0*x46 := by linear_combination ex49 + (x48)*ex47 + (u0*x46)*ex48
  have h13 : x51 = 1/2*u0*x38*x46 := by linear_combination ex51 + (x38)*h12
  have h14 : x54 = 1/2*u0*x39*x46 := by linear_combination ex54 + (x39)*h12
  have h15 : x56 = 2*u0*x41*x46 + 2*u0*x42*x46 := by linear_combination ex56 + (x47)*h10 + (2*x41 + 2*x42)*ex47
  have h16 : x57 = u0*x41*x46 + u0*x42*x46 := by linear_combination ex57 + (x56)*ex48 + (1/2)*h15
  have h17 : y0 = 1/2*u0*x38*x46 + 1/2*u0*x39*x46 := by linear_combination ey0 + h13 + h14
  have h18 : y1 = u0*x38*x46 + 1/2*u0*x39*x46 := by linear_combination ey1 + h13 + h17
  have h19 : y2 = u0*x38*x46 + u0*x39*x46 := by linear_combination ey2 + h14 + h18
  have h20 : y3 = 2*u0*x41*x46 + 2*u0*x42*x46 := by linear_combination ey3 + h16 + h16
  have h21 : y4 = u0*x38*x46 + u0*x39*x46 + 2*u0*x41*x46 + 2*u0*x42*x46 := by linear_combination ey4 + h19 + h20
  have h22 : (0:ℝ) < u3 := by linear_combination h6
  have h24 : (0:ℝ) < u2 := by linear_combination h4
  have h26 : (0:ℝ) < u4 := by linear_combination h8
  have h28 : (0:ℝ) < u1 := by linear_combination h2
  have h29 : (0:ℝ) < x38 := rcp_pos ex38 h28
  have h30 : (0:ℝ) < x39 := rcp_pos ex39 h24
  have h31 : (0:ℝ) < x40 := by linear_combination h29 + h30 - ex40
  have h32 : (0:ℝ) < x37 := by linear_combination -ex37
  have h33 : (0:ℝ) < x41 := rcp_pos ex41 h22
  have h34 : (0:ℝ) < x42 := rcp_pos ex42 h26
  have h35 : (0:ℝ) < x43 := by linear_combination h33 + h34 - ex43
  have h36 : (0:ℝ) < x44 := by linear_combination (mul_pos h32 h35) - ex44
  have h37 : (0:ℝ) < x45 := by linear_combination h31 + h36 - ex45
  have h38 : (0:ℝ) < x38 + x39 + 2*x41 + 2*x42 := by linear_combination h37 + h11
  have h39 : (x38 + x39 + 2*x41 + 2*x42)*x46 = 1 := by linear_combination (rcp_rel ex46 h37.ne') + (-x46)*h11
  have h41 : 1 - x38*x46 - x39*x46 - 2*x41*x46 - 2*x42*x46 = 0 := zero_of_mul (pow_pos h38 1).ne' (by linear_combination ((-x38 - x39 - 2*x41 - 2*x42)*(x38 + x39 + 2*x41 + 2*x42)^(0:ℕ)*(((x38 + x39 + 2*x41 + 2*x42)*x46)^(0:ℕ)))*h39)
  have h42 : -u0 + u0*x38*x46 + u0*x39*x46 + 2*u0*x41*x46 + 2*u0*x42*x46 = 0 := by linear_combination (-u0)*h41
  have h43 : y4 = u0 := by linear_combination h21 + h42
  exact h43

/-- end displacement -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((n 12) + ((n 9) + ((n 3) + (n 6)))) + ((n 27) + (n 30))) = (u 0)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 0 32 rfl rfl)]
  exact core3 (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 51) (g.valR s u 54) (g.valR s u 56) (g.valR s u 57) (g.valR s u 61) _ _ _ _ _ (Graph.row wf s u 0 37 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 1 38 (.una .rcp 33) rfl rfl) (Graph.row wf s u 2 39 (.una .rcp 34) rfl rfl) (Graph.row wf s u 3 40 (.bin .add 38 39) rfl rfl) (Graph.row wf s u 4 41 (.una .rcp 35) rfl rfl) (Graph.row wf s u 5 42 (.una .rcp 36) rfl rfl) (Graph.row wf s u 6 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 7 44 (.bin .mul 37 43) rfl rfl) (Graph.row wf s u 8 45 (.bin .add 40 44) rfl rfl) (Graph.row wf s u 9 46 (.una .rcp 45) rfl rfl) (Graph.row wf s u 10 47 (.bin .mul 32 46) rfl rfl) (Graph.row wf s u 11 48 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 49 (.bin .mul 47 48) rfl rfl) (Graph.row wf s u 14 51 (.bin .mul 38 49) rfl rfl) (Graph.row wf s u 17 54 (.bin .mul 39 49) rfl rfl) (Graph.row wf s u 19 56 (.bin .mul 44 47) rfl rfl) (Graph.row wf s u 20 57 (.bin .mul 48 56) rfl rfl) (Graph.row wf s u 24 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 33, 61⟩ rfl) (h.get 4 ⟨.ge, 34, 61⟩ rfl) (h.get 6 ⟨.ge, 35, 61⟩ rfl) (h.get 8 ⟨.ge, 36, 61⟩ rfl) rfl rfl rfl rfl rfl

theorem core4 (u0 u3 u4 x37 x41 x42 x43 x44 x46 x47 x48 x56 x57 x61 y0 y1 y2 y3 y4 y5 y6 : ℝ)
    (ex37 : x37 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex41 : x41 = u3⁻¹)
    (ex42 : x42 = u4⁻¹)
    (ex43 : x43 = (x41 + x42))
    (ex44 : x44 = (x37 * x43))
    (ex47 : x47 = (u0 * x46))
    (ex48 : x48 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex56 : x56 = (x44 * x47))
    (ex57 : x57 = (x48 * x56))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x61 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x61 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x57 + x57))
    (ey1 : y1 = (u3 * u4))
    (ey2 : y2 = (y0 * y1))
    (ey3 : y3 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (x47 * y3))
    (ey5 : y5 = (u3 + u4))
    (ey6 : y6 = (y4 * y5))
    : y2 = y6 := by
  have bd0 : (1:ℝ) ≤ u4 := by linear_combination g8 - ex61
  have bd1 : 0 < (1:ℝ) := by norm_num
  have bd2 : 0 < u4 := lt_of_lt_of_le bd1 bd0
  have bd3 : u4 * x42 = 1 := by rw [ex42]; exact mul_inv_cancel₀ bd2.ne'
  have bd4 : (1:ℝ) ≤ u3 := by linear_combination g6 - ex61
  have bd5 : 0 < u3 := lt_of_lt_of_le bd1 bd4
  have bd6 : u3 * x41 = 1 := by rw [ex41]; exact mul_inv_cancel₀ bd5.ne'
  norm_num at ex37 ex48 ey3
  linear_combination (-1) * ey6 + (-y4) * ey5 + (-u3 - u4) * ey4 + (-u3*x47 - u4*x47) * ey3 + ey2 + (y0) * ey1 + (u3*u4) * ey0 + (2*u3*u4) * ex57 + (2*u3*u4*x56) * ex48 + (u3*u4) * ex56 + (-2*u3 + u3*u4*x44 - 2*u4) * ex47 + (u0*u3*u4*x46) * ex44 + (u0*u3*u4*x43*x46) * ex37 + (2*u0*u3*u4*x46) * ex43 + (2*u0*u3*x46) * bd3 + (2*u0*u4*x46) * bd6

/-- coarse layer compliance -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((n 27) + (n 30)) * ((u 3) * (u 4))) = (((n 0) * (2:ℝ)) * ((u 3) + (u 4)))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 3 35 rfl rfl), ← (Graph.input wf s u 4 36 rfl rfl)]
  exact core4 (g.valR s u 32) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 56) (g.valR s u 57) (g.valR s u 61) _ _ _ (2:ℝ) _ _ _ (Graph.row wf s u 0 37 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 4 41 (.una .rcp 35) rfl rfl) (Graph.row wf s u 5 42 (.una .rcp 36) rfl rfl) (Graph.row wf s u 6 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 7 44 (.bin .mul 37 43) rfl rfl) (Graph.row wf s u 10 47 (.bin .mul 32 46) rfl rfl) (Graph.row wf s u 11 48 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 19 56 (.bin .mul 44 47) rfl rfl) (Graph.row wf s u 20 57 (.bin .mul 48 56) rfl rfl) (Graph.row wf s u 24 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 6 ⟨.ge, 35, 61⟩ rfl) (h.get 8 ⟨.ge, 36, 61⟩ rfl) rfl rfl rfl (by norm_num) rfl rfl rfl

theorem core5 (u0 u1 u2 u3 u4 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x61 y0 y1 y2 y3 y4 y5 y6 y7 y8 : ℝ)
    (ex37 : x37 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = u1⁻¹)
    (ex39 : x39 = u2⁻¹)
    (ex40 : x40 = (x38 + x39))
    (ex41 : x41 = u3⁻¹)
    (ex42 : x42 = u4⁻¹)
    (ex43 : x43 = (x41 + x42))
    (ex44 : x44 = (x37 * x43))
    (ex45 : x45 = (x40 + x44))
    (ex46 : x46 = x45⁻¹)
    (ex47 : x47 = (u0 * x46))
    (ex48 : x48 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex49 : x49 = (x47 * x48))
    (ex50 : x50 = (u0 * x49))
    (ex51 : x51 = (x38 * x49))
    (ex52 : x52 = (x48 * x49))
    (ex53 : x53 = (x51 * x52))
    (ex54 : x54 = (x39 * x49))
    (ex55 : x55 = (x52 * x54))
    (ex56 : x56 = (x44 * x47))
    (ex57 : x57 = (x48 * x56))
    (ex58 : x58 = (x49 * x57))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x61 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x61 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x61 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x61 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x53 + x55))
    (ey1 : y1 = (x53 + y0))
    (ey2 : y2 = (x55 + y1))
    (ey3 : y3 = (x53 + y2))
    (ey4 : y4 = (x55 + y3))
    (ey5 : y5 = (x53 + y4))
    (ey6 : y6 = (x55 + y5))
    (ey7 : y7 = (x58 + y6))
    (ey8 : y8 = (x58 + y7))
    : y8 = x50 := by
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g2 - ex61
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g4 - ex61
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g6 - ex61
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g8 - ex61
  have h10 : x44 = 2*x41 + 2*x42 := by linear_combination ex44 + (x43)*ex37 + (2)*ex43
  have h11 : x45 = x38 + x39 + 2*x41 + 2*x42 := by linear_combination ex45 + ex40 + h10
  have h12 : x49 = 1/2*u0*x46 := by linear_combination ex49 + (x48)*ex47 + (u0*x46)*ex48
  have h13 : x51 = 1/2*u0*x38*x46 := by linear_combination ex51 + (x38)*h12
  have h14 : x52 = 1/4*u0*x46 := by linear_combination ex52 + (x49)*ex48 + (1/2)*h12
  have h15 : x53 = 1/8*u0^(2:ℕ)*x38*x46^(2:ℕ) := by linear_combination ex53 + (x52)*h13 + (1/2*u0*x38*x46)*h14
  have h16 : x54 = 1/2*u0*x39*x46 := by linear_combination ex54 + (x39)*h12
  have h17 : x55 = 1/8*u0^(2:ℕ)*x39*x46^(2:ℕ) := by linear_combination ex55 + (x54)*h14 + (1/4*u0*x46)*h16
  have h18 : x56 = 2*u0*x41*x46 + 2*u0*x42*x46 := by linear_combination ex56 + (x47)*h10 + (2*x41 + 2*x42)*ex47
  have h19 : x57 = u0*x41*x46 + u0*x42*x46 := by linear_combination ex57 + (x56)*ex48 + (1/2)*h18
  have h20 : x58 = 1/2*u0^(2:ℕ)*x41*x46^(2:ℕ) + 1/2*u0^(2:ℕ)*x42*x46^(2:ℕ) := by linear_combination ex58 + (x57)*h12 + (1/2*u0*x46)*h19
  have h21 : y0 = 1/8*u0^(2:ℕ)*x38*x46^(2:ℕ) + 1/8*u0^(2:ℕ)*x39*x46^(2:ℕ) := by linear_combination ey0 + h15 + h17
  have h22 : y1 = 1/4*u0^(2:ℕ)*x38*x46^(2:ℕ) + 1/8*u0^(2:ℕ)*x39*x46^(2:ℕ) := by linear_combination ey1 + h15 + h21
  have h23 : y2 = 1/4*u0^(2:ℕ)*x38*x46^(2:ℕ) + 1/4*u0^(2:ℕ)*x39*x46^(2:ℕ) := by linear_combination ey2 + h17 + h22
  have h24 : y3 = 3/8*u0^(2:ℕ)*x38*x46^(2:ℕ) + 1/4*u0^(2:ℕ)*x39*x46^(2:ℕ) := by linear_combination ey3 + h15 + h23
  have h25 : y4 = 3/8*u0^(2:ℕ)*x38*x46^(2:ℕ) + 3/8*u0^(2:ℕ)*x39*x46^(2:ℕ) := by linear_combination ey4 + h17 + h24
  have h26 : y5 = 1/2*u0^(2:ℕ)*x38*x46^(2:ℕ) + 3/8*u0^(2:ℕ)*x39*x46^(2:ℕ) := by linear_combination ey5 + h15 + h25
  have h27 : y6 = 1/2*u0^(2:ℕ)*x38*x46^(2:ℕ) + 1/2*u0^(2:ℕ)*x39*x46^(2:ℕ) := by linear_combination ey6 + h17 + h26
  have h28 : y7 = 1/2*u0^(2:ℕ)*x38*x46^(2:ℕ) + 1/2*u0^(2:ℕ)*x39*x46^(2:ℕ) + 1/2*u0^(2:ℕ)*x41*x46^(2:ℕ) + 1/2*u0^(2:ℕ)*x42*x46^(2:ℕ) := by linear_combination ey7 + h20 + h27
  have h29 : x50 = 1/2*u0^(2:ℕ)*x46 := by linear_combination ex50 + (u0)*h12
  have h30 : y8 = 1/2*u0^(2:ℕ)*x38*x46^(2:ℕ) + 1/2*u0^(2:ℕ)*x39*x46^(2:ℕ) + u0^(2:ℕ)*x41*x46^(2:ℕ) + u0^(2:ℕ)*x42*x46^(2:ℕ) := by linear_combination ey8 + h20 + h28
  have h31 : (0:ℝ) < u3 := by linear_combination h6
  have h33 : (0:ℝ) < u2 := by linear_combination h4
  have h35 : (0:ℝ) < u4 := by linear_combination h8
  have h37 : (0:ℝ) < u1 := by linear_combination h2
  have h38 : (0:ℝ) < x38 := rcp_pos ex38 h37
  have h39 : (0:ℝ) < x39 := rcp_pos ex39 h33
  have h40 : (0:ℝ) < x40 := by linear_combination h38 + h39 - ex40
  have h41 : (0:ℝ) < x37 := by linear_combination -ex37
  have h42 : (0:ℝ) < x41 := rcp_pos ex41 h31
  have h43 : (0:ℝ) < x42 := rcp_pos ex42 h35
  have h44 : (0:ℝ) < x43 := by linear_combination h42 + h43 - ex43
  have h45 : (0:ℝ) < x44 := by linear_combination (mul_pos h41 h44) - ex44
  have h46 : (0:ℝ) < x45 := by linear_combination h40 + h45 - ex45
  have h47 : (0:ℝ) < x38 + x39 + 2*x41 + 2*x42 := by linear_combination h46 + h11
  have h48 : (x38 + x39 + 2*x41 + 2*x42)*x46 = 1 := by linear_combination (rcp_rel ex46 h46.ne') + (-x46)*h11
  have h50 : x38*x46^(2:ℕ) + x39*x46^(2:ℕ) + 2*x41*x46^(2:ℕ) + 2*x42*x46^(2:ℕ) - x46 = 0 := zero_of_mul (pow_pos h47 2).ne' (by linear_combination ((x38 + x39 + 2*x41 + 2*x42)*(x38 + x39 + 2*x41 + 2*x42)^(0:ℕ)*(((x38 + x39 + 2*x41 + 2*x42)*x46)^(0:ℕ) + ((x38 + x39 + 2*x41 + 2*x42)*x46)^(1:ℕ)) + (-1)*(x38 + x39 + 2*x41 + 2*x42)^(1:ℕ)*(((x38 + x39 + 2*x41 + 2*x42)*x46)^(0:ℕ)))*h48)
  have h51 : 1/2*u0^(2:ℕ)*x38*x46^(2:ℕ) + 1/2*u0^(2:ℕ)*x39*x46^(2:ℕ) + u0^(2:ℕ)*x41*x46^(2:ℕ) + u0^(2:ℕ)*x42*x46^(2:ℕ) - 1/2*u0^(2:ℕ)*x46 = 0 := by linear_combination (1/2*u0^(2:ℕ))*h50
  have h52 : y8 = x50 := by linear_combination h30 - h29 + h51
  exact h52

/-- section energy balance -/
def Fact5 (s u n : Nat → ℝ) : Prop := ((n 31) + ((n 28) + ((n 25) + ((n 22) + ((n 19) + ((n 16) + ((n 13) + ((n 10) + ((n 4) + (n 7)))))))))) = (n 1)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 61) _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 37 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 1 38 (.una .rcp 33) rfl rfl) (Graph.row wf s u 2 39 (.una .rcp 34) rfl rfl) (Graph.row wf s u 3 40 (.bin .add 38 39) rfl rfl) (Graph.row wf s u 4 41 (.una .rcp 35) rfl rfl) (Graph.row wf s u 5 42 (.una .rcp 36) rfl rfl) (Graph.row wf s u 6 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 7 44 (.bin .mul 37 43) rfl rfl) (Graph.row wf s u 8 45 (.bin .add 40 44) rfl rfl) (Graph.row wf s u 9 46 (.una .rcp 45) rfl rfl) (Graph.row wf s u 10 47 (.bin .mul 32 46) rfl rfl) (Graph.row wf s u 11 48 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 49 (.bin .mul 47 48) rfl rfl) (Graph.row wf s u 13 50 (.bin .mul 32 49) rfl rfl) (Graph.row wf s u 14 51 (.bin .mul 38 49) rfl rfl) (Graph.row wf s u 15 52 (.bin .mul 48 49) rfl rfl) (Graph.row wf s u 16 53 (.bin .mul 51 52) rfl rfl) (Graph.row wf s u 17 54 (.bin .mul 39 49) rfl rfl) (Graph.row wf s u 18 55 (.bin .mul 52 54) rfl rfl) (Graph.row wf s u 19 56 (.bin .mul 44 47) rfl rfl) (Graph.row wf s u 20 57 (.bin .mul 48 56) rfl rfl) (Graph.row wf s u 21 58 (.bin .mul 49 57) rfl rfl) (Graph.row wf s u 24 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 33, 61⟩ rfl) (h.get 4 ⟨.ge, 34, 61⟩ rfl) (h.get 6 ⟨.ge, 35, 61⟩ rfl) (h.get 8 ⟨.ge, 36, 61⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core6 (u0 u1 u2 u3 u4 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x60 x61 y0 : ℝ)
    (ex37 : x37 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = u1⁻¹)
    (ex39 : x39 = u2⁻¹)
    (ex40 : x40 = (x38 + x39))
    (ex41 : x41 = u3⁻¹)
    (ex42 : x42 = u4⁻¹)
    (ex43 : x43 = (x41 + x42))
    (ex44 : x44 = (x37 * x43))
    (ex45 : x45 = (x40 + x44))
    (ex46 : x46 = x45⁻¹)
    (ex47 : x47 = (u0 * x46))
    (ex48 : x48 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (ex49 : x49 = (x47 * x48))
    (ex50 : x50 = (u0 * x49))
    (ex60 : x60 = ((-1:ℤ):ℝ)/((1024:ℕ):ℝ))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g1 : u0 ≤ x60 + ((0:ℕ):ℝ)/2^0)
    (g2 : x61 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x61 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x61 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x61 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x50 := by
  have h1 : (0:ℝ) ≤ -1/1024 - u0 := by linear_combination g1 + ex60
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g2 - ex61
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g4 - ex61
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g6 - ex61
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g8 - ex61
  have h12 : x49 = 1/2*u0*x46 := by linear_combination ex49 + (x48)*ex47 + (u0*x46)*ex48
  have h13 : x50 = 1/2*u0^(2:ℕ)*x46 := by linear_combination ex50 + (u0)*h12
  have h14 : (0:ℝ) < -u0 := by linear_combination h1
  have h15 : (0:ℝ) < u1 := by linear_combination h2
  have h16 : (0:ℝ) < x38 := rcp_pos ex38 h15
  have h17 : (0:ℝ) < u2 := by linear_combination h4
  have h18 : (0:ℝ) < x39 := rcp_pos ex39 h17
  have h19 : (0:ℝ) < x40 := by linear_combination h16 + h18 - ex40
  have h20 : (0:ℝ) < x37 := by linear_combination -ex37
  have h21 : (0:ℝ) < u3 := by linear_combination h6
  have h22 : (0:ℝ) < x41 := rcp_pos ex41 h21
  have h23 : (0:ℝ) < u4 := by linear_combination h8
  have h24 : (0:ℝ) < x42 := rcp_pos ex42 h23
  have h25 : (0:ℝ) < x43 := by linear_combination h22 + h24 - ex43
  have h26 : (0:ℝ) < x44 := by linear_combination (mul_pos h20 h25) - ex44
  have h27 : (0:ℝ) < x45 := by linear_combination h19 + h26 - ex45
  have h28 : (0:ℝ) < x46 := rcp_pos ex46 h27
  have h29 : (0:ℝ) ≤ 1/2*u0^(2:ℕ)*x46 := by linear_combination 1/2*(mul_pos (pow_pos h14 2) h28)
  have h30 : y0 ≤ x50 := by linear_combination h29 + ey0 - h13
  exact h30

/-- nonnegative stored energy -/
def Fact6 (s u n : Nat → ℝ) : Prop := (0:ℝ) ≤ (n 1)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  exact core6 (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 60) (g.valR s u 61) (0:ℝ) (Graph.row wf s u 0 37 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 1 38 (.una .rcp 33) rfl rfl) (Graph.row wf s u 2 39 (.una .rcp 34) rfl rfl) (Graph.row wf s u 3 40 (.bin .add 38 39) rfl rfl) (Graph.row wf s u 4 41 (.una .rcp 35) rfl rfl) (Graph.row wf s u 5 42 (.una .rcp 36) rfl rfl) (Graph.row wf s u 6 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 7 44 (.bin .mul 37 43) rfl rfl) (Graph.row wf s u 8 45 (.bin .add 40 44) rfl rfl) (Graph.row wf s u 9 46 (.una .rcp 45) rfl rfl) (Graph.row wf s u 10 47 (.bin .mul 32 46) rfl rfl) (Graph.row wf s u 11 48 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (Graph.row wf s u 12 49 (.bin .mul 47 48) rfl rfl) (Graph.row wf s u 13 50 (.bin .mul 32 49) rfl rfl) (Graph.row wf s u 23 60 (.lit 0xbf50000000000000 (-1) 1024) rfl rfl) (Graph.row wf s u 24 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 1 ⟨.le, 32, 60⟩ rfl) (h.get 2 ⟨.ge, 33, 61⟩ rfl) (h.get 4 ⟨.ge, 34, 61⟩ rfl) (h.get 6 ⟨.ge, 35, 61⟩ rfl) (h.get 8 ⟨.ge, 36, 61⟩ rfl) (by norm_num)

theorem core7 (u0 u1 u2 u3 u4 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x61 U0 U1 U2 U3 U4 X37 X38 X39 X40 X41 X42 X43 X44 X45 X46 X47 : ℝ)
    (ex37 : x37 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = u1⁻¹)
    (ex39 : x39 = u2⁻¹)
    (ex40 : x40 = (x38 + x39))
    (ex41 : x41 = u3⁻¹)
    (ex42 : x42 = u4⁻¹)
    (ex43 : x43 = (x41 + x42))
    (ex44 : x44 = (x37 * x43))
    (ex45 : x45 = (x40 + x44))
    (ex46 : x46 = x45⁻¹)
    (ex47 : x47 = (u0 * x46))
    (ex61 : x61 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x61 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g4 : x61 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g6 : x61 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g8 : x61 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (eU1 : U1 = u1)
    (eU2 : U2 = u2)
    (eU3 : U3 = u3)
    (eU4 : U4 = u4)
    (eX37 : X37 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (eX38 : X38 = U1⁻¹)
    (eX39 : X39 = U2⁻¹)
    (eX40 : X40 = (X38 + X39))
    (eX41 : X41 = U3⁻¹)
    (eX42 : X42 = U4⁻¹)
    (eX43 : X43 = (X41 + X42))
    (eX44 : X44 = (X37 * X43))
    (eX45 : X45 = (X40 + X44))
    (eX46 : X46 = X45⁻¹)
    (eX47 : X47 = (U0 * X46))
    (hl : u0 ≤ U0)
    : x47 ≤ X47 := by
  have h2 : (0:ℝ) ≤ -1 + u1 := by linear_combination g2 - ex61
  have h4 : (0:ℝ) ≤ -1 + u2 := by linear_combination g4 - ex61
  have h6 : (0:ℝ) ≤ -1 + u3 := by linear_combination g6 - ex61
  have h8 : (0:ℝ) ≤ -1 + u4 := by linear_combination g8 - ex61
  have h12 : (0:ℝ) ≤ U0 - u0 := by linear_combination hl
  have h13 : x44 = 2*x41 + 2*x42 := by linear_combination ex44 + (x43)*ex37 + (2)*ex43
  have h14 : x45 = x38 + x39 + 2*x41 + 2*x42 := by linear_combination ex45 + ex40 + h13
  have h15 : U1 = u1 := by linear_combination eU1
  have h16 : X38 = x38 := eX38.trans ((congrArg Inv.inv h15).trans ex38.symm)
  have h17 : U2 = u2 := by linear_combination eU2
  have h18 : X39 = x39 := eX39.trans ((congrArg Inv.inv h17).trans ex39.symm)
  have h19 : X40 = x38 + x39 := by linear_combination eX40 + h16 + h18
  have h20 : U3 = u3 := by linear_combination eU3
  have h21 : X41 = x41 := eX41.trans ((congrArg Inv.inv h20).trans ex41.symm)
  have h22 : U4 = u4 := by linear_combination eU4
  have h23 : X42 = x42 := eX42.trans ((congrArg Inv.inv h22).trans ex42.symm)
  have h24 : X43 = x41 + x42 := by linear_combination eX43 + h21 + h23
  have h25 : X44 = 2*x41 + 2*x42 := by linear_combination eX44 + (X43)*eX37 + (2)*h24
  have h26 : X45 = x38 + x39 + 2*x41 + 2*x42 := by linear_combination eX45 + h19 + h25
  have h27 : X45 = x45 := by linear_combination h26 - h14
  have h28 : X46 = x46 := eX46.trans ((congrArg Inv.inv h27).trans ex46.symm)
  have h29 : X47 = U0*x46 := by linear_combination eX47 + (U0)*h28
  have h31 : (0:ℝ) < u1 := by linear_combination h2
  have h32 : (0:ℝ) < x38 := rcp_pos ex38 h31
  have h33 : (0:ℝ) < u2 := by linear_combination h4
  have h34 : (0:ℝ) < x39 := rcp_pos ex39 h33
  have h35 : (0:ℝ) < x40 := by linear_combination h32 + h34 - ex40
  have h36 : (0:ℝ) < x37 := by linear_combination -ex37
  have h37 : (0:ℝ) < u3 := by linear_combination h6
  have h38 : (0:ℝ) < x41 := rcp_pos ex41 h37
  have h39 : (0:ℝ) < u4 := by linear_combination h8
  have h40 : (0:ℝ) < x42 := rcp_pos ex42 h39
  have h41 : (0:ℝ) < x43 := by linear_combination h38 + h40 - ex43
  have h42 : (0:ℝ) < x44 := by linear_combination (mul_pos h36 h41) - ex44
  have h43 : (0:ℝ) < x45 := by linear_combination h35 + h42 - ex45
  have h45 : (0:ℝ) < x38 + x39 + 2*x41 + 2*x42 := by linear_combination h43 + h14
  have h46 : (x38 + x39 + 2*x41 + 2*x42)*x46 = 1 := by linear_combination (rcp_rel ex46 h43.ne') + (-x46)*h14
  have h47 : (0:ℝ) ≤ U0*x46 - u0*x46 := nonneg_of_mul (pow_pos h45 1) (by linear_combination h12 + (-((U0 - u0)*(x38 + x39 + 2*x41 + 2*x42)^(0:ℕ)*(((x38 + x39 + 2*x41 + 2*x42)*x46)^(0:ℕ))))*h46)
  have h48 : x47 ≤ X47 := by linear_combination h47 + ex47 - h29
  exact h48

/-- end force with extension -/
def Fact7 (s u n s' u' n' : Nat → ℝ) : Prop := (∀ i, s' i = s i) → (∀ i, i ≠ 0 → u' i = u i) → u 0 ≤ u' 0 → (n 0) ≤ (n' 0)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) {s' u' : Nat → ℝ} (h' : g.within (far rooms) s' u') : Fact7 s u (g.stepR u s) s' u' (g.stepR u' s') := by
  unfold Fact7
  intro hs hu le
  exact core7 (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 61) (g.valR s' u' 32) (g.valR s' u' 33) (g.valR s' u' 34) (g.valR s' u' 35) (g.valR s' u' 36) (g.valR s' u' 37) (g.valR s' u' 38) (g.valR s' u' 39) (g.valR s' u' 40) (g.valR s' u' 41) (g.valR s' u' 42) (g.valR s' u' 43) (g.valR s' u' 44) (g.valR s' u' 45) (g.valR s' u' 46) (g.valR s' u' 47) (Graph.row wf s u 0 37 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 1 38 (.una .rcp 33) rfl rfl) (Graph.row wf s u 2 39 (.una .rcp 34) rfl rfl) (Graph.row wf s u 3 40 (.bin .add 38 39) rfl rfl) (Graph.row wf s u 4 41 (.una .rcp 35) rfl rfl) (Graph.row wf s u 5 42 (.una .rcp 36) rfl rfl) (Graph.row wf s u 6 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s u 7 44 (.bin .mul 37 43) rfl rfl) (Graph.row wf s u 8 45 (.bin .add 40 44) rfl rfl) (Graph.row wf s u 9 46 (.una .rcp 45) rfl rfl) (Graph.row wf s u 10 47 (.bin .mul 32 46) rfl rfl) (Graph.row wf s u 24 61 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (h.get 2 ⟨.ge, 33, 61⟩ rfl) (h.get 4 ⟨.ge, 34, 61⟩ rfl) (h.get 6 ⟨.ge, 35, 61⟩ rfl) (h.get 8 ⟨.ge, 36, 61⟩ rfl) ((Graph.input wf s' u' 1 33 rfl rfl).trans ((hu 1 (by decide)).trans (Graph.input wf s u 1 33 rfl rfl).symm)) ((Graph.input wf s' u' 2 34 rfl rfl).trans ((hu 2 (by decide)).trans (Graph.input wf s u 2 34 rfl rfl).symm)) ((Graph.input wf s' u' 3 35 rfl rfl).trans ((hu 3 (by decide)).trans (Graph.input wf s u 3 35 rfl rfl).symm)) ((Graph.input wf s' u' 4 36 rfl rfl).trans ((hu 4 (by decide)).trans (Graph.input wf s u 4 36 rfl rfl).symm)) (Graph.row wf s' u' 0 37 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s' u' 1 38 (.una .rcp 33) rfl rfl) (Graph.row wf s' u' 2 39 (.una .rcp 34) rfl rfl) (Graph.row wf s' u' 3 40 (.bin .add 38 39) rfl rfl) (Graph.row wf s' u' 4 41 (.una .rcp 35) rfl rfl) (Graph.row wf s' u' 5 42 (.una .rcp 36) rfl rfl) (Graph.row wf s' u' 6 43 (.bin .add 41 42) rfl rfl) (Graph.row wf s' u' 7 44 (.bin .mul 37 43) rfl rfl) (Graph.row wf s' u' 8 45 (.bin .add 40 44) rfl rfl) (Graph.row wf s' u' 9 46 (.una .rcp 45) rfl rfl) (Graph.row wf s' u' 10 47 (.bin .mul 32 46) rfl rfl) ((Graph.input wf s u 0 32 rfl rfl).trans_le (le.trans_eq (Graph.input wf s' u' 0 32 rfl rfl).symm))

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s) ∧
    Fact5 s u (g.stepR u s) ∧
    Fact6 s u (g.stepR u s) ∧
    (∀ s' u', g.within (far rooms) s' u' → Fact7 s u (g.stepR u s) s' u' (g.stepR u' s'))

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fun _ _ h' => fact7 h h'⟩

def gPlan : Near.Plan := (.cut [.fwd 37 26] (44) (633825300114114700748351602688) (.cut [.back 44, .back 43, .fwd 45 3, .fwd 49 10] (38) (158456325028528675187087900672) (.cut [.fwd 40 1, .fwd 45 3, .fwd 49 10] (39) (158456325028528675187087900672) (.cut [.fwd 40 1, .fwd 45 3, .fwd 49 10] (44) (158456325028528675187087900672) (.leaf [.back 44, .back 43, .fwd 45 3, .fwd 49 10]) (.leaf [.back 44, .fwd 45 3, .fwd 49 10])) (.cut [.fwd 40 1, .fwd 45 3, .fwd 49 10] (39) (316912650057057350374175801344) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10]) (.cut [.fwd 40 1, .fwd 45 3, .fwd 49 10] (39) (633825300114114700748351602688) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10]) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10])))) (.cut [.fwd 40 1, .fwd 45 3, .fwd 49 10] (38) (316912650057057350374175801344) (.cut [.fwd 40 1, .fwd 45 3, .fwd 49 10] (39) (316912650057057350374175801344) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10]) (.cut [.fwd 40 1, .fwd 45 3, .fwd 49 10] (39) (633825300114114700748351602688) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10]) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10]))) (.cut [.fwd 40 1, .fwd 45 3, .fwd 49 10] (38) (633825300114114700748351602688) (.cut [.fwd 40 1, .fwd 45 3, .fwd 49 10] (39) (633825300114114700748351602688) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10]) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10])) (.cut [.fwd 40 1, .fwd 45 3, .fwd 49 10] (39) (633825300114114700748351602688) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10]) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10]))))) (.cut [.back 44, .fwd 45 3, .fwd 49 10] (44) (2535301200456458802993406410752) (.cut [.back 44, .back 43, .fwd 45 3, .fwd 49 10] (38) (633825300114114700748351602688) (.cut [.fwd 40 1, .fwd 45 3, .fwd 49 10] (39) (633825300114114700748351602688) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10]) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10])) (.leaf [.fwd 40 1, .fwd 45 3, .fwd 49 10])) (.leaf [.back 44, .fwd 45 3, .fwd 49 10])))
def gStep : StepCert := ⟨100, gPlan, [(0, 524289, 70), (1, 699051, 75), (2, 305835, 70), (3, 1020237, 74), (4, 524289, 75), (5, 305835, 70), (6, 1020237, 74), (7, 524289, 75), (8, 305835, 70), (9, 1020237, 74), (10, 524289, 75), (11, 305835, 70), (12, 1020237, 74), (13, 524289, 75), (14, 305835, 70), (15, 1020237, 74), (16, 524289, 75), (17, 305835, 70), (18, 1020237, 74), (19, 524289, 75), (20, 305835, 70), (21, 1020237, 74), (22, 524289, 75), (23, 305835, 70), (24, 1020237, 74), (25, 524289, 75), (26, 524289, 70), (27, 678491, 72), (28, 398459, 73), (29, 524289, 70), (30, 678491, 72), (31, 398459, 73)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(524289, 70), (699051, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (524289, 70), (678491, 72), (398459, 73), (524289, 70), (678491, 72), (398459, 73)], [], 1, [(524289, 70), (699051, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (305835, 70), (1020237, 74), (524289, 75), (524289, 70), (678491, 72), (398459, 73), (524289, 70), (678491, 72), (398459, 73)], []⟩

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
def stepSource : Source := ⟨32, 5, 0, [
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .lit 0x4000000000000000 (2) 1,
    .lit 0x3fe0000000000000 (1) 2,
    .una .rcp 1,
    .una .rcp 2,
    .bin .add 7 8,
    .una .rcp 3,
    .una .rcp 4,
    .bin .add 10 11,
    .bin .mul 5 12,
    .bin .add 9 13,
    .una .rcp 14,
    .bin .mul 0 15,
    .bin .mul 6 16,
    .bin .mul 0 17,
    .bin .mul 7 17,
    .bin .mul 8 17,
    .bin .mul 6 17,
    .bin .mul 19 21,
    .bin .mul 20 21,
    .bin .mul 13 16,
    .bin .mul 6 24,
    .bin .mul 17 25,
    .lit 0xbfb0000000000000 (-1) 16,
    .lit 0xbf50000000000000 (-1) 1024,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x4050000000000000 (64) 1],
  [16, 18, 17, 19, 22, 17, 20, 23, 17, 19, 22, 17, 20, 23, 17, 19, 22, 17, 20, 23, 17, 19, 22, 17, 20, 23, 16, 25, 26, 16, 25, 26], [⟨.ge, 0, 27⟩, ⟨.le, 0, 28⟩, ⟨.ge, 1, 29⟩, ⟨.le, 1, 30⟩, ⟨.ge, 2, 29⟩, ⟨.le, 2, 30⟩, ⟨.ge, 3, 29⟩, ⟨.le, 3, 30⟩, ⟨.ge, 4, 29⟩, ⟨.le, 4, 30⟩]⟩
def stepIds : List Nat := [32, 33, 34, 35, 36, 37, 48, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 54, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
