import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨12, 30, [
    .lit 0x0000000000000000 (0) 1,
    .bin .add 21 42,
    .bin .add 33 43,
    .bin .add 22 42,
    .bin .add 34 45,
    .bin .add 23 42,
    .bin .add 35 47,
    .bin .add 15 42,
    .bin .add 24 49,
    .bin .add 36 50,
    .bin .add 16 42,
    .bin .add 25 52,
    .bin .add 37 53,
    .bin .add 17 42,
    .bin .add 26 55,
    .bin .add 38 56,
    .bin .add 12 42,
    .bin .add 18 58,
    .bin .add 30 59,
    .bin .add 39 60,
    .bin .add 13 42,
    .bin .add 19 62,
    .bin .add 31 63,
    .bin .add 40 64,
    .bin .add 14 42,
    .bin .add 20 66,
    .bin .add 32 67,
    .bin .add 41 68,
    .bin .add 27 42,
    .bin .add 28 42,
    .bin .add 29 42,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1],
  [44, 46, 48, 51, 54, 57, 61, 65, 69, 70, 71, 72], [⟨.ge, 12, 73⟩, ⟨.le, 12, 74⟩, ⟨.ge, 13, 73⟩, ⟨.le, 13, 74⟩, ⟨.ge, 14, 73⟩, ⟨.le, 14, 74⟩, ⟨.ge, 15, 73⟩, ⟨.le, 15, 74⟩, ⟨.ge, 16, 73⟩, ⟨.le, 16, 74⟩, ⟨.ge, 17, 73⟩, ⟨.le, 17, 74⟩, ⟨.ge, 18, 73⟩, ⟨.le, 18, 74⟩, ⟨.ge, 19, 73⟩, ⟨.le, 19, 74⟩, ⟨.ge, 20, 73⟩, ⟨.le, 20, 74⟩, ⟨.ge, 21, 73⟩, ⟨.le, 21, 74⟩, ⟨.ge, 22, 73⟩, ⟨.le, 22, 74⟩, ⟨.ge, 23, 73⟩, ⟨.le, 23, 74⟩, ⟨.ge, 24, 73⟩, ⟨.le, 24, 74⟩, ⟨.ge, 25, 73⟩, ⟨.le, 25, 74⟩, ⟨.ge, 26, 73⟩, ⟨.le, 26, 74⟩, ⟨.ge, 27, 73⟩, ⟨.le, 27, 74⟩, ⟨.ge, 28, 73⟩, ⟨.le, 28, 74⟩, ⟨.ge, 29, 73⟩, ⟨.le, 29, 74⟩, ⟨.ge, 30, 73⟩, ⟨.le, 30, 74⟩, ⟨.ge, 31, 73⟩, ⟨.le, 31, 74⟩, ⟨.ge, 32, 73⟩, ⟨.le, 32, 74⟩, ⟨.ge, 33, 73⟩, ⟨.le, 33, 74⟩, ⟨.ge, 34, 73⟩, ⟨.le, 34, 74⟩, ⟨.ge, 35, 73⟩, ⟨.le, 35, 74⟩, ⟨.ge, 36, 73⟩, ⟨.le, 36, 74⟩, ⟨.ge, 37, 73⟩, ⟨.le, 37, 74⟩, ⟨.ge, 38, 73⟩, ⟨.le, 38, 74⟩, ⟨.ge, 39, 73⟩, ⟨.le, 39, 74⟩, ⟨.ge, 40, 73⟩, ⟨.le, 40, 74⟩, ⟨.ge, 41, 73⟩, ⟨.le, 41, 74⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 270, 313, 76, [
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
    .madw 7 1 96 5,
    .ldF 302 7 0,
    .ldF 301 7 8,
    .ldF 303 7 16,
    .ldF 304 7 24,
    .ldF 305 7 32,
    .ldF 306 7 40,
    .ldF 307 7 48,
    .ldF 308 7 56,
    .ldF 309 7 64,
    .ldF 310 7 72,
    .ldF 311 7 80,
    .ldF 312 7 88,
    .cvta 21 2,
    .madw 23 1 240 21,
    .ldF 49 23 0,
    .ldF 50 23 8,
    .ldF 51 23 16,
    .ldF 52 23 24,
    .ldF 53 23 32,
    .ldF 54 23 40,
    .ldF 55 23 48,
    .ldF 56 23 56,
    .ldF 57 23 64,
    .ldF 58 23 72,
    .ldF 59 23 80,
    .ldF 60 23 88,
    .ldF 61 23 96,
    .ldF 62 23 104,
    .ldF 63 23 112,
    .ldF 64 23 120,
    .ldF 65 23 128,
    .ldF 66 23 136,
    .ldF 67 23 144,
    .ldF 68 23 152,
    .ldF 69 23 160,
    .ldF 70 23 168,
    .ldF 71 23 176,
    .ldF 72 23 184,
    .ldF 73 23 192,
    .ldF 74 23 200,
    .ldF 75 23 208,
    .ldF 76 23 216,
    .ldF 77 23 224,
    .ldF 78 23 232,
    .immF 168 0,
    .bin .add 79 58 168,
    .bin .add 82 70 79,
    .bin .add 85 59 168,
    .bin .add 88 71 85,
    .bin .add 91 60 168,
    .bin .add 94 72 91,
    .bin .add 97 52 168,
    .bin .add 100 61 97,
    .bin .add 103 73 100,
    .bin .add 106 53 168,
    .bin .add 109 62 106,
    .bin .add 112 74 109,
    .bin .add 115 54 168,
    .bin .add 118 63 115,
    .bin .add 121 75 118,
    .bin .add 124 49 168,
    .bin .add 127 55 124,
    .bin .add 130 67 127,
    .bin .add 133 76 130,
    .bin .add 136 50 168,
    .bin .add 139 56 136,
    .bin .add 142 68 139,
    .bin .add 145 77 142,
    .bin .add 148 51 168,
    .bin .add 151 57 148,
    .bin .add 154 69 151,
    .bin .add 157 78 154,
    .bin .add 160 64 168,
    .bin .add 163 65 168,
    .bin .add 166 66 168,
    .immF 286 13844065254536904704,
    .bit .ge 15 49 286,
    .imm32 269 1,
    .and32 16 269 15,
    .immF 288 4620693217682128896,
    .bit .le 19 49 288,
    .and32 20 16 19,
    .bit .ge 23 50 286,
    .and32 24 20 23,
    .bit .le 27 50 288,
    .and32 28 24 27,
    .bit .ge 31 51 286,
    .and32 32 28 31,
    .bit .le 35 51 288,
    .and32 36 32 35,
    .bit .ge 39 52 286,
    .and32 40 36 39,
    .bit .le 43 52 288,
    .and32 44 40 43,
    .bit .ge 47 53 286,
    .and32 48 44 47,
    .bit .le 51 53 288,
    .and32 52 48 51,
    .bit .ge 55 54 286,
    .and32 56 52 55,
    .bit .le 59 54 288,
    .and32 60 56 59,
    .bit .ge 63 55 286,
    .and32 64 60 63,
    .bit .le 67 55 288,
    .and32 68 64 67,
    .bit .ge 71 56 286,
    .and32 72 68 71,
    .bit .le 75 56 288,
    .and32 76 72 75,
    .bit .ge 79 57 286,
    .and32 80 76 79,
    .bit .le 83 57 288,
    .and32 84 80 83,
    .bit .ge 87 58 286,
    .and32 88 84 87,
    .bit .le 91 58 288,
    .and32 92 88 91,
    .bit .ge 95 59 286,
    .and32 96 92 95,
    .bit .le 99 59 288,
    .and32 100 96 99,
    .bit .ge 103 60 286,
    .and32 104 100 103,
    .bit .le 107 60 288,
    .and32 108 104 107,
    .bit .ge 111 61 286,
    .and32 112 108 111,
    .bit .le 115 61 288,
    .and32 116 112 115,
    .bit .ge 119 62 286,
    .and32 120 116 119,
    .bit .le 123 62 288,
    .and32 124 120 123,
    .bit .ge 127 63 286,
    .and32 128 124 127,
    .bit .le 131 63 288,
    .and32 132 128 131,
    .bit .ge 135 64 286,
    .and32 136 132 135,
    .bit .le 139 64 288,
    .and32 140 136 139,
    .bit .ge 143 65 286,
    .and32 144 140 143,
    .bit .le 147 65 288,
    .and32 148 144 147,
    .bit .ge 151 66 286,
    .and32 152 148 151,
    .bit .le 155 66 288,
    .and32 156 152 155,
    .bit .ge 159 67 286,
    .and32 160 156 159,
    .bit .le 163 67 288,
    .and32 164 160 163,
    .bit .ge 167 68 286,
    .and32 168 164 167,
    .bit .le 171 68 288,
    .and32 172 168 171,
    .bit .ge 175 69 286,
    .and32 176 172 175,
    .bit .le 179 69 288,
    .and32 180 176 179,
    .bit .ge 183 70 286,
    .and32 184 180 183,
    .bit .le 187 70 288,
    .and32 188 184 187,
    .bit .ge 191 71 286,
    .and32 192 188 191,
    .bit .le 195 71 288,
    .and32 196 192 195,
    .bit .ge 199 72 286,
    .and32 200 196 199,
    .bit .le 203 72 288,
    .and32 204 200 203,
    .bit .ge 207 73 286,
    .and32 208 204 207,
    .bit .le 211 73 288,
    .and32 212 208 211,
    .bit .ge 215 74 286,
    .and32 216 212 215,
    .bit .le 219 74 288,
    .and32 220 216 219,
    .bit .ge 223 75 286,
    .and32 224 220 223,
    .bit .le 227 75 288,
    .and32 228 224 227,
    .bit .ge 231 76 286,
    .and32 232 228 231,
    .bit .le 235 76 288,
    .and32 236 232 235,
    .bit .ge 239 77 286,
    .and32 240 236 239,
    .bit .le 243 77 288,
    .and32 244 240 243,
    .bit .ge 247 78 286,
    .and32 248 244 247,
    .bit .le 251 78 288,
    .and32 252 248 251,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 269 1,
    .imm32 267 0], .next⟩,
  ⟨some 3, true, [
    .and32 269 269 252,
    .add32 267 267 1,
    .setpR .lt 3 267 8,
    .movF 301 88,
    .movF 302 82,
    .movF 303 94,
    .movF 304 103,
    .movF 305 112,
    .movF 306 121,
    .movF 307 133,
    .movF 308 145,
    .movF 309 157,
    .movF 310 160,
    .movF 311 163,
    .movF 312 166], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 55 3,
    .madw 57 1 96 55,
    .cvta 59 4,
    .madw 61 1 4 59,
    .stF 57 0 302,
    .stF 57 8 301,
    .stF 57 16 303,
    .stF 57 24 304,
    .stF 57 32 305,
    .stF 57 40 306,
    .stF 57 48 307,
    .stF 57 56 308,
    .stF 57 64 309,
    .stF 57 72 310,
    .stF 57 80 311,
    .stF 57 88 312,
    .st32 61 0 269], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 0, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 41, 0, 42, 0, 43, 0, 44, 0, 45, 0, 46, 0, 47, 0, 48, 0, 49, 0, 50, 0, 51, 0, 52, 0, 53, 0, 54, 0, 55, 0, 56, 0, 57, 0, 58, 0, 59, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(88, (.val 46)), (82, (.val 44)), (94, (.val 48)), (103, (.val 51)), (112, (.val 54)), (121, (.val 57)), (133, (.val 61)), (145, (.val 65)), (157, (.val 69)), (160, (.val 70)), (163, (.val 71)), (166, (.val 72))], [(269, (.flg true 0)), (252, (.flg false 1152921504606846975)), (267, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(302, (.val 0)), (301, (.val 1)), (303, (.val 2)), (304, (.val 3)), (305, (.val 4)), (306, (.val 5)), (307, (.val 6)), (308, (.val 7)), (309, (.val 8)), (310, (.val 9)), (311, (.val 10)), (312, (.val 11))], [(1, .env), (269, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (u9 u21 x42 x43 x44 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex43 : x43 = (u9 + x42))
    (ex44 : x44 = (u21 + x43))
    (ey0 : y0 = (x44 - u9))
    : y0 = u21 := by
  have h4 : x43 = u9 := by linear_combination ex43 + ex42
  have h5 : x44 = u21 + u9 := by linear_combination ex44 + h4
  have h6 : y0 = u21 := by linear_combination ey0 + h5
  exact h6

/-- segment 0 channel 0 residual -/
def Fact0 (s u n : Nat → ℝ) : Prop := ((n 0) - (u 9)) = (u 21)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 9 21 rfl rfl), ← (Graph.input wf s u 21 33 rfl rfl)]
  exact core0 (g.valR s u 21) (g.valR s u 33) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 43 (.bin .add 21 42) rfl rfl) (Graph.row wf s u 2 44 (.bin .add 33 43) rfl rfl) rfl

theorem core1 (u9 u21 x42 x43 x44 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex43 : x43 = (u9 + x42))
    (ex44 : x44 = (u21 + x43))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g18 : x73 ≤ u9 + ((0:ℕ):ℝ)/2^0)
    (g42 : x73 ≤ u21 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-16:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x44 := by
  have h0 : (0:ℝ) ≤ 8 + u9 := by linear_combination g18 - ex73
  have h2 : (0:ℝ) ≤ 8 + u21 := by linear_combination g42 - ex73
  have h4 : x43 = u9 := by linear_combination ex43 + ex42
  have h5 : x44 = u21 + u9 := by linear_combination ex44 + h4
  have h6 : (0:ℝ) ≤ 16 + u21 + u9 := by linear_combination h0 + h2
  have h7 : y0 ≤ x44 := by linear_combination h6 + ey0 - h5
  exact h7

/-- segment 0 channel 0 lower bound -/
def Fact1 (s u n : Nat → ℝ) : Prop := (-16:ℝ) ≤ (n 0)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  exact core1 (g.valR s u 21) (g.valR s u 33) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 73) (-16:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 43 (.bin .add 21 42) rfl rfl) (Graph.row wf s u 2 44 (.bin .add 33 43) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 18 ⟨.ge, 21, 73⟩ rfl) (h.get 42 ⟨.ge, 33, 73⟩ rfl) (by norm_num)

theorem core2 (u9 u21 x42 x43 x44 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex43 : x43 = (u9 + x42))
    (ex44 : x44 = (u21 + x43))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g19 : u9 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g43 : u21 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    : x44 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u9 := by linear_combination g19 + ex74
  have h3 : (0:ℝ) ≤ 8 - u21 := by linear_combination g43 + ex74
  have h4 : x43 = u9 := by linear_combination ex43 + ex42
  have h5 : x44 = u21 + u9 := by linear_combination ex44 + h4
  have h6 : (0:ℝ) ≤ 16 - u21 - u9 := by linear_combination h1 + h3
  have h7 : x44 ≤ y0 := by linear_combination h6 + h5 - ey0
  exact h7

/-- segment 0 channel 0 upper bound -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 0) ≤ (16:ℝ)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  exact core2 (g.valR s u 21) (g.valR s u 33) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 74) (16:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 43 (.bin .add 21 42) rfl rfl) (Graph.row wf s u 2 44 (.bin .add 33 43) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 19 ⟨.le, 21, 74⟩ rfl) (h.get 43 ⟨.le, 33, 74⟩ rfl) (by norm_num)

theorem core3 (u10 u22 x42 x45 x46 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = (u10 + x42))
    (ex46 : x46 = (u22 + x45))
    (ey0 : y0 = (x46 - u10))
    : y0 = u22 := by
  have h4 : x45 = u10 := by linear_combination ex45 + ex42
  have h5 : x46 = u10 + u22 := by linear_combination ex46 + h4
  have h6 : y0 = u22 := by linear_combination ey0 + h5
  exact h6

/-- segment 0 channel 1 residual -/
def Fact3 (s u n : Nat → ℝ) : Prop := ((n 1) - (u 10)) = (u 22)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.input wf s u 10 22 rfl rfl), ← (Graph.input wf s u 22 34 rfl rfl)]
  exact core3 (g.valR s u 22) (g.valR s u 34) (g.valR s u 42) (g.valR s u 45) (g.valR s u 46) _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 45 (.bin .add 22 42) rfl rfl) (Graph.row wf s u 4 46 (.bin .add 34 45) rfl rfl) rfl

theorem core4 (u10 u22 x42 x45 x46 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = (u10 + x42))
    (ex46 : x46 = (u22 + x45))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g20 : x73 ≤ u10 + ((0:ℕ):ℝ)/2^0)
    (g44 : x73 ≤ u22 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-16:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x46 := by
  have h0 : (0:ℝ) ≤ 8 + u10 := by linear_combination g20 - ex73
  have h2 : (0:ℝ) ≤ 8 + u22 := by linear_combination g44 - ex73
  have h4 : x45 = u10 := by linear_combination ex45 + ex42
  have h5 : x46 = u10 + u22 := by linear_combination ex46 + h4
  have h6 : (0:ℝ) ≤ 16 + u10 + u22 := by linear_combination h0 + h2
  have h7 : y0 ≤ x46 := by linear_combination h6 + ey0 - h5
  exact h7

/-- segment 0 channel 1 lower bound -/
def Fact4 (s u n : Nat → ℝ) : Prop := (-16:ℝ) ≤ (n 1)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  exact core4 (g.valR s u 22) (g.valR s u 34) (g.valR s u 42) (g.valR s u 45) (g.valR s u 46) (g.valR s u 73) (-16:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 45 (.bin .add 22 42) rfl rfl) (Graph.row wf s u 4 46 (.bin .add 34 45) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 20 ⟨.ge, 22, 73⟩ rfl) (h.get 44 ⟨.ge, 34, 73⟩ rfl) (by norm_num)

theorem core5 (u10 u22 x42 x45 x46 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = (u10 + x42))
    (ex46 : x46 = (u22 + x45))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g21 : u10 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g45 : u22 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    : x46 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u10 := by linear_combination g21 + ex74
  have h3 : (0:ℝ) ≤ 8 - u22 := by linear_combination g45 + ex74
  have h4 : x45 = u10 := by linear_combination ex45 + ex42
  have h5 : x46 = u10 + u22 := by linear_combination ex46 + h4
  have h6 : (0:ℝ) ≤ 16 - u10 - u22 := by linear_combination h1 + h3
  have h7 : x46 ≤ y0 := by linear_combination h6 + h5 - ey0
  exact h7

/-- segment 0 channel 1 upper bound -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 1) ≤ (16:ℝ)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  exact core5 (g.valR s u 22) (g.valR s u 34) (g.valR s u 42) (g.valR s u 45) (g.valR s u 46) (g.valR s u 74) (16:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 45 (.bin .add 22 42) rfl rfl) (Graph.row wf s u 4 46 (.bin .add 34 45) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 21 ⟨.le, 22, 74⟩ rfl) (h.get 45 ⟨.le, 34, 74⟩ rfl) (by norm_num)

theorem core6 (u11 u23 x42 x47 x48 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex47 : x47 = (u11 + x42))
    (ex48 : x48 = (u23 + x47))
    (ey0 : y0 = (x48 - u11))
    : y0 = u23 := by
  have h4 : x47 = u11 := by linear_combination ex47 + ex42
  have h5 : x48 = u11 + u23 := by linear_combination ex48 + h4
  have h6 : y0 = u23 := by linear_combination ey0 + h5
  exact h6

/-- segment 0 channel 2 residual -/
def Fact6 (s u n : Nat → ℝ) : Prop := ((n 2) - (u 11)) = (u 23)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.input wf s u 11 23 rfl rfl), ← (Graph.input wf s u 23 35 rfl rfl)]
  exact core6 (g.valR s u 23) (g.valR s u 35) (g.valR s u 42) (g.valR s u 47) (g.valR s u 48) _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 47 (.bin .add 23 42) rfl rfl) (Graph.row wf s u 6 48 (.bin .add 35 47) rfl rfl) rfl

theorem core7 (u11 u23 x42 x47 x48 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex47 : x47 = (u11 + x42))
    (ex48 : x48 = (u23 + x47))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g22 : x73 ≤ u11 + ((0:ℕ):ℝ)/2^0)
    (g46 : x73 ≤ u23 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-16:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x48 := by
  have h0 : (0:ℝ) ≤ 8 + u11 := by linear_combination g22 - ex73
  have h2 : (0:ℝ) ≤ 8 + u23 := by linear_combination g46 - ex73
  have h4 : x47 = u11 := by linear_combination ex47 + ex42
  have h5 : x48 = u11 + u23 := by linear_combination ex48 + h4
  have h6 : (0:ℝ) ≤ 16 + u11 + u23 := by linear_combination h0 + h2
  have h7 : y0 ≤ x48 := by linear_combination h6 + ey0 - h5
  exact h7

/-- segment 0 channel 2 lower bound -/
def Fact7 (s u n : Nat → ℝ) : Prop := (-16:ℝ) ≤ (n 2)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  exact core7 (g.valR s u 23) (g.valR s u 35) (g.valR s u 42) (g.valR s u 47) (g.valR s u 48) (g.valR s u 73) (-16:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 47 (.bin .add 23 42) rfl rfl) (Graph.row wf s u 6 48 (.bin .add 35 47) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 22 ⟨.ge, 23, 73⟩ rfl) (h.get 46 ⟨.ge, 35, 73⟩ rfl) (by norm_num)

theorem core8 (u11 u23 x42 x47 x48 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex47 : x47 = (u11 + x42))
    (ex48 : x48 = (u23 + x47))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g23 : u11 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g47 : u23 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((16:ℤ):ℝ)/((1:ℕ):ℝ))
    : x48 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u11 := by linear_combination g23 + ex74
  have h3 : (0:ℝ) ≤ 8 - u23 := by linear_combination g47 + ex74
  have h4 : x47 = u11 := by linear_combination ex47 + ex42
  have h5 : x48 = u11 + u23 := by linear_combination ex48 + h4
  have h6 : (0:ℝ) ≤ 16 - u11 - u23 := by linear_combination h1 + h3
  have h7 : x48 ≤ y0 := by linear_combination h6 + h5 - ey0
  exact h7

/-- segment 0 channel 2 upper bound -/
def Fact8 (s u n : Nat → ℝ) : Prop := (n 2) ≤ (16:ℝ)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  exact core8 (g.valR s u 23) (g.valR s u 35) (g.valR s u 42) (g.valR s u 47) (g.valR s u 48) (g.valR s u 74) (16:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 47 (.bin .add 23 42) rfl rfl) (Graph.row wf s u 6 48 (.bin .add 35 47) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 23 ⟨.le, 23, 74⟩ rfl) (h.get 47 ⟨.le, 35, 74⟩ rfl) (by norm_num)

theorem core9 (u3 u12 u24 x42 x49 x50 x51 y0 y1 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = (u3 + x42))
    (ex50 : x50 = (u12 + x49))
    (ex51 : x51 = (u24 + x50))
    (ey0 : y0 = (x51 - u3))
    (ey1 : y1 = (u12 + u24))
    : y0 = y1 := by
  have h6 : x49 = u3 := by linear_combination ex49 + ex42
  have h7 : x50 = u12 + u3 := by linear_combination ex50 + h6
  have h8 : x51 = u12 + u24 + u3 := by linear_combination ex51 + h7
  have h9 : y0 = u12 + u24 := by linear_combination ey0 + h8
  have h10 : y0 = y1 := by linear_combination h9 - ey1
  exact h10

/-- segment 1 channel 0 residual -/
def Fact9 (s u n : Nat → ℝ) : Prop := ((n 3) - (u 3)) = ((u 12) + (u 24))

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.input wf s u 3 15 rfl rfl), ← (Graph.input wf s u 12 24 rfl rfl), ← (Graph.input wf s u 24 36 rfl rfl)]
  exact core9 (g.valR s u 15) (g.valR s u 24) (g.valR s u 36) (g.valR s u 42) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) _ _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 7 49 (.bin .add 15 42) rfl rfl) (Graph.row wf s u 8 50 (.bin .add 24 49) rfl rfl) (Graph.row wf s u 9 51 (.bin .add 36 50) rfl rfl) rfl rfl

theorem core10 (u3 u12 u24 x42 x49 x50 x51 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = (u3 + x42))
    (ex50 : x50 = (u12 + x49))
    (ex51 : x51 = (u24 + x50))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g6 : x73 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g24 : x73 ≤ u12 + ((0:ℕ):ℝ)/2^0)
    (g48 : x73 ≤ u24 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-24:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x51 := by
  have h0 : (0:ℝ) ≤ 8 + u3 := by linear_combination g6 - ex73
  have h2 : (0:ℝ) ≤ 8 + u12 := by linear_combination g24 - ex73
  have h4 : (0:ℝ) ≤ 8 + u24 := by linear_combination g48 - ex73
  have h6 : x49 = u3 := by linear_combination ex49 + ex42
  have h7 : x50 = u12 + u3 := by linear_combination ex50 + h6
  have h8 : x51 = u12 + u24 + u3 := by linear_combination ex51 + h7
  have h9 : (0:ℝ) ≤ 24 + u12 + u24 + u3 := by linear_combination h0 + h2 + h4
  have h10 : y0 ≤ x51 := by linear_combination h9 + ey0 - h8
  exact h10

/-- segment 1 channel 0 lower bound -/
def Fact10 (s u n : Nat → ℝ) : Prop := (-24:ℝ) ≤ (n 3)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  exact core10 (g.valR s u 15) (g.valR s u 24) (g.valR s u 36) (g.valR s u 42) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 73) (-24:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 7 49 (.bin .add 15 42) rfl rfl) (Graph.row wf s u 8 50 (.bin .add 24 49) rfl rfl) (Graph.row wf s u 9 51 (.bin .add 36 50) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 6 ⟨.ge, 15, 73⟩ rfl) (h.get 24 ⟨.ge, 24, 73⟩ rfl) (h.get 48 ⟨.ge, 36, 73⟩ rfl) (by norm_num)

theorem core11 (u3 u12 u24 x42 x49 x50 x51 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex49 : x49 = (u3 + x42))
    (ex50 : x50 = (u12 + x49))
    (ex51 : x51 = (u24 + x50))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g7 : u3 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g25 : u12 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g49 : u24 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((24:ℤ):ℝ)/((1:ℕ):ℝ))
    : x51 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u3 := by linear_combination g7 + ex74
  have h3 : (0:ℝ) ≤ 8 - u12 := by linear_combination g25 + ex74
  have h5 : (0:ℝ) ≤ 8 - u24 := by linear_combination g49 + ex74
  have h6 : x49 = u3 := by linear_combination ex49 + ex42
  have h7 : x50 = u12 + u3 := by linear_combination ex50 + h6
  have h8 : x51 = u12 + u24 + u3 := by linear_combination ex51 + h7
  have h9 : (0:ℝ) ≤ 24 - u12 - u24 - u3 := by linear_combination h1 + h3 + h5
  have h10 : x51 ≤ y0 := by linear_combination h9 + h8 - ey0
  exact h10

/-- segment 1 channel 0 upper bound -/
def Fact11 (s u n : Nat → ℝ) : Prop := (n 3) ≤ (24:ℝ)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  exact core11 (g.valR s u 15) (g.valR s u 24) (g.valR s u 36) (g.valR s u 42) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 74) (24:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 7 49 (.bin .add 15 42) rfl rfl) (Graph.row wf s u 8 50 (.bin .add 24 49) rfl rfl) (Graph.row wf s u 9 51 (.bin .add 36 50) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 7 ⟨.le, 15, 74⟩ rfl) (h.get 25 ⟨.le, 24, 74⟩ rfl) (h.get 49 ⟨.le, 36, 74⟩ rfl) (by norm_num)

theorem core12 (u4 u13 u25 x42 x52 x53 x54 y0 y1 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex52 : x52 = (u4 + x42))
    (ex53 : x53 = (u13 + x52))
    (ex54 : x54 = (u25 + x53))
    (ey0 : y0 = (x54 - u4))
    (ey1 : y1 = (u13 + u25))
    : y0 = y1 := by
  have h6 : x52 = u4 := by linear_combination ex52 + ex42
  have h7 : x53 = u13 + u4 := by linear_combination ex53 + h6
  have h8 : x54 = u13 + u25 + u4 := by linear_combination ex54 + h7
  have h9 : y0 = u13 + u25 := by linear_combination ey0 + h8
  have h10 : y0 = y1 := by linear_combination h9 - ey1
  exact h10

/-- segment 1 channel 1 residual -/
def Fact12 (s u n : Nat → ℝ) : Prop := ((n 4) - (u 4)) = ((u 13) + (u 25))

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.input wf s u 4 16 rfl rfl), ← (Graph.input wf s u 13 25 rfl rfl), ← (Graph.input wf s u 25 37 rfl rfl)]
  exact core12 (g.valR s u 16) (g.valR s u 25) (g.valR s u 37) (g.valR s u 42) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) _ _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 10 52 (.bin .add 16 42) rfl rfl) (Graph.row wf s u 11 53 (.bin .add 25 52) rfl rfl) (Graph.row wf s u 12 54 (.bin .add 37 53) rfl rfl) rfl rfl

theorem core13 (u4 u13 u25 x42 x52 x53 x54 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex52 : x52 = (u4 + x42))
    (ex53 : x53 = (u13 + x52))
    (ex54 : x54 = (u25 + x53))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g8 : x73 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (g26 : x73 ≤ u13 + ((0:ℕ):ℝ)/2^0)
    (g50 : x73 ≤ u25 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-24:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x54 := by
  have h0 : (0:ℝ) ≤ 8 + u4 := by linear_combination g8 - ex73
  have h2 : (0:ℝ) ≤ 8 + u13 := by linear_combination g26 - ex73
  have h4 : (0:ℝ) ≤ 8 + u25 := by linear_combination g50 - ex73
  have h6 : x52 = u4 := by linear_combination ex52 + ex42
  have h7 : x53 = u13 + u4 := by linear_combination ex53 + h6
  have h8 : x54 = u13 + u25 + u4 := by linear_combination ex54 + h7
  have h9 : (0:ℝ) ≤ 24 + u13 + u25 + u4 := by linear_combination h0 + h2 + h4
  have h10 : y0 ≤ x54 := by linear_combination h9 + ey0 - h8
  exact h10

/-- segment 1 channel 1 lower bound -/
def Fact13 (s u n : Nat → ℝ) : Prop := (-24:ℝ) ≤ (n 4)

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  exact core13 (g.valR s u 16) (g.valR s u 25) (g.valR s u 37) (g.valR s u 42) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 73) (-24:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 10 52 (.bin .add 16 42) rfl rfl) (Graph.row wf s u 11 53 (.bin .add 25 52) rfl rfl) (Graph.row wf s u 12 54 (.bin .add 37 53) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 8 ⟨.ge, 16, 73⟩ rfl) (h.get 26 ⟨.ge, 25, 73⟩ rfl) (h.get 50 ⟨.ge, 37, 73⟩ rfl) (by norm_num)

theorem core14 (u4 u13 u25 x42 x52 x53 x54 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex52 : x52 = (u4 + x42))
    (ex53 : x53 = (u13 + x52))
    (ex54 : x54 = (u25 + x53))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g9 : u4 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g27 : u13 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g51 : u25 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((24:ℤ):ℝ)/((1:ℕ):ℝ))
    : x54 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u4 := by linear_combination g9 + ex74
  have h3 : (0:ℝ) ≤ 8 - u13 := by linear_combination g27 + ex74
  have h5 : (0:ℝ) ≤ 8 - u25 := by linear_combination g51 + ex74
  have h6 : x52 = u4 := by linear_combination ex52 + ex42
  have h7 : x53 = u13 + u4 := by linear_combination ex53 + h6
  have h8 : x54 = u13 + u25 + u4 := by linear_combination ex54 + h7
  have h9 : (0:ℝ) ≤ 24 - u13 - u25 - u4 := by linear_combination h1 + h3 + h5
  have h10 : x54 ≤ y0 := by linear_combination h9 + h8 - ey0
  exact h10

/-- segment 1 channel 1 upper bound -/
def Fact14 (s u n : Nat → ℝ) : Prop := (n 4) ≤ (24:ℝ)

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  exact core14 (g.valR s u 16) (g.valR s u 25) (g.valR s u 37) (g.valR s u 42) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 74) (24:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 10 52 (.bin .add 16 42) rfl rfl) (Graph.row wf s u 11 53 (.bin .add 25 52) rfl rfl) (Graph.row wf s u 12 54 (.bin .add 37 53) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 9 ⟨.le, 16, 74⟩ rfl) (h.get 27 ⟨.le, 25, 74⟩ rfl) (h.get 51 ⟨.le, 37, 74⟩ rfl) (by norm_num)

theorem core15 (u5 u14 u26 x42 x55 x56 x57 y0 y1 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55 : x55 = (u5 + x42))
    (ex56 : x56 = (u14 + x55))
    (ex57 : x57 = (u26 + x56))
    (ey0 : y0 = (x57 - u5))
    (ey1 : y1 = (u14 + u26))
    : y0 = y1 := by
  have h6 : x55 = u5 := by linear_combination ex55 + ex42
  have h7 : x56 = u14 + u5 := by linear_combination ex56 + h6
  have h8 : x57 = u14 + u26 + u5 := by linear_combination ex57 + h7
  have h9 : y0 = u14 + u26 := by linear_combination ey0 + h8
  have h10 : y0 = y1 := by linear_combination h9 - ey1
  exact h10

/-- segment 1 channel 2 residual -/
def Fact15 (s u n : Nat → ℝ) : Prop := ((n 5) - (u 5)) = ((u 14) + (u 26))

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  rw [← (Graph.input wf s u 5 17 rfl rfl), ← (Graph.input wf s u 14 26 rfl rfl), ← (Graph.input wf s u 26 38 rfl rfl)]
  exact core15 (g.valR s u 17) (g.valR s u 26) (g.valR s u 38) (g.valR s u 42) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) _ _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 13 55 (.bin .add 17 42) rfl rfl) (Graph.row wf s u 14 56 (.bin .add 26 55) rfl rfl) (Graph.row wf s u 15 57 (.bin .add 38 56) rfl rfl) rfl rfl

theorem core16 (u5 u14 u26 x42 x55 x56 x57 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55 : x55 = (u5 + x42))
    (ex56 : x56 = (u14 + x55))
    (ex57 : x57 = (u26 + x56))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g10 : x73 ≤ u5 + ((0:ℕ):ℝ)/2^0)
    (g28 : x73 ≤ u14 + ((0:ℕ):ℝ)/2^0)
    (g52 : x73 ≤ u26 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-24:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x57 := by
  have h0 : (0:ℝ) ≤ 8 + u5 := by linear_combination g10 - ex73
  have h2 : (0:ℝ) ≤ 8 + u14 := by linear_combination g28 - ex73
  have h4 : (0:ℝ) ≤ 8 + u26 := by linear_combination g52 - ex73
  have h6 : x55 = u5 := by linear_combination ex55 + ex42
  have h7 : x56 = u14 + u5 := by linear_combination ex56 + h6
  have h8 : x57 = u14 + u26 + u5 := by linear_combination ex57 + h7
  have h9 : (0:ℝ) ≤ 24 + u14 + u26 + u5 := by linear_combination h0 + h2 + h4
  have h10 : y0 ≤ x57 := by linear_combination h9 + ey0 - h8
  exact h10

/-- segment 1 channel 2 lower bound -/
def Fact16 (s u n : Nat → ℝ) : Prop := (-24:ℝ) ≤ (n 5)

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  exact core16 (g.valR s u 17) (g.valR s u 26) (g.valR s u 38) (g.valR s u 42) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 73) (-24:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 13 55 (.bin .add 17 42) rfl rfl) (Graph.row wf s u 14 56 (.bin .add 26 55) rfl rfl) (Graph.row wf s u 15 57 (.bin .add 38 56) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 10 ⟨.ge, 17, 73⟩ rfl) (h.get 28 ⟨.ge, 26, 73⟩ rfl) (h.get 52 ⟨.ge, 38, 73⟩ rfl) (by norm_num)

theorem core17 (u5 u14 u26 x42 x55 x56 x57 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex55 : x55 = (u5 + x42))
    (ex56 : x56 = (u14 + x55))
    (ex57 : x57 = (u26 + x56))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g11 : u5 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g29 : u14 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g53 : u26 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((24:ℤ):ℝ)/((1:ℕ):ℝ))
    : x57 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u5 := by linear_combination g11 + ex74
  have h3 : (0:ℝ) ≤ 8 - u14 := by linear_combination g29 + ex74
  have h5 : (0:ℝ) ≤ 8 - u26 := by linear_combination g53 + ex74
  have h6 : x55 = u5 := by linear_combination ex55 + ex42
  have h7 : x56 = u14 + u5 := by linear_combination ex56 + h6
  have h8 : x57 = u14 + u26 + u5 := by linear_combination ex57 + h7
  have h9 : (0:ℝ) ≤ 24 - u14 - u26 - u5 := by linear_combination h1 + h3 + h5
  have h10 : x57 ≤ y0 := by linear_combination h9 + h8 - ey0
  exact h10

/-- segment 1 channel 2 upper bound -/
def Fact17 (s u n : Nat → ℝ) : Prop := (n 5) ≤ (24:ℝ)

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  exact core17 (g.valR s u 17) (g.valR s u 26) (g.valR s u 38) (g.valR s u 42) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 74) (24:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 13 55 (.bin .add 17 42) rfl rfl) (Graph.row wf s u 14 56 (.bin .add 26 55) rfl rfl) (Graph.row wf s u 15 57 (.bin .add 38 56) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 11 ⟨.le, 17, 74⟩ rfl) (h.get 29 ⟨.le, 26, 74⟩ rfl) (h.get 53 ⟨.le, 38, 74⟩ rfl) (by norm_num)

theorem core18 (u0 u6 u18 u27 x42 x58 x59 x60 x61 y0 y1 y2 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex58 : x58 = (u0 + x42))
    (ex59 : x59 = (u6 + x58))
    (ex60 : x60 = (u18 + x59))
    (ex61 : x61 = (u27 + x60))
    (ey0 : y0 = (x61 - u0))
    (ey1 : y1 = (u6 + u18))
    (ey2 : y2 = (u27 + y1))
    : y0 = y2 := by
  have h8 : x58 = u0 := by linear_combination ex58 + ex42
  have h9 : x59 = u0 + u6 := by linear_combination ex59 + h8
  have h10 : x60 = u0 + u18 + u6 := by linear_combination ex60 + h9
  have h11 : x61 = u0 + u18 + u27 + u6 := by linear_combination ex61 + h10
  have h12 : y0 = u18 + u27 + u6 := by linear_combination ey0 + h11
  have h13 : y2 = u18 + u27 + u6 := by linear_combination ey2 + ey1
  have h14 : y0 = y2 := by linear_combination h12 - h13
  exact h14

/-- segment 2 channel 0 residual -/
def Fact18 (s u n : Nat → ℝ) : Prop := ((n 6) - (u 0)) = ((u 27) + ((u 6) + (u 18)))

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.input wf s u 27 39 rfl rfl), ← (Graph.input wf s u 6 18 rfl rfl), ← (Graph.input wf s u 18 30 rfl rfl)]
  exact core18 (g.valR s u 12) (g.valR s u 18) (g.valR s u 30) (g.valR s u 39) (g.valR s u 42) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) _ _ _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 58 (.bin .add 12 42) rfl rfl) (Graph.row wf s u 17 59 (.bin .add 18 58) rfl rfl) (Graph.row wf s u 18 60 (.bin .add 30 59) rfl rfl) (Graph.row wf s u 19 61 (.bin .add 39 60) rfl rfl) rfl rfl rfl

theorem core19 (u0 u6 u18 u27 x42 x58 x59 x60 x61 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex58 : x58 = (u0 + x42))
    (ex59 : x59 = (u6 + x58))
    (ex60 : x60 = (u18 + x59))
    (ex61 : x61 = (u27 + x60))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g0 : x73 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (g12 : x73 ≤ u6 + ((0:ℕ):ℝ)/2^0)
    (g36 : x73 ≤ u18 + ((0:ℕ):ℝ)/2^0)
    (g54 : x73 ≤ u27 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-32:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x61 := by
  have h0 : (0:ℝ) ≤ 8 + u0 := by linear_combination g0 - ex73
  have h2 : (0:ℝ) ≤ 8 + u6 := by linear_combination g12 - ex73
  have h4 : (0:ℝ) ≤ 8 + u18 := by linear_combination g36 - ex73
  have h6 : (0:ℝ) ≤ 8 + u27 := by linear_combination g54 - ex73
  have h8 : x58 = u0 := by linear_combination ex58 + ex42
  have h9 : x59 = u0 + u6 := by linear_combination ex59 + h8
  have h10 : x60 = u0 + u18 + u6 := by linear_combination ex60 + h9
  have h11 : x61 = u0 + u18 + u27 + u6 := by linear_combination ex61 + h10
  have h12 : (0:ℝ) ≤ 32 + u0 + u18 + u27 + u6 := by linear_combination h0 + h2 + h4 + h6
  have h13 : y0 ≤ x61 := by linear_combination h12 + ey0 - h11
  exact h13

/-- segment 2 channel 0 lower bound -/
def Fact19 (s u n : Nat → ℝ) : Prop := (-32:ℝ) ≤ (n 6)

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  exact core19 (g.valR s u 12) (g.valR s u 18) (g.valR s u 30) (g.valR s u 39) (g.valR s u 42) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 73) (-32:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 58 (.bin .add 12 42) rfl rfl) (Graph.row wf s u 17 59 (.bin .add 18 58) rfl rfl) (Graph.row wf s u 18 60 (.bin .add 30 59) rfl rfl) (Graph.row wf s u 19 61 (.bin .add 39 60) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 0 ⟨.ge, 12, 73⟩ rfl) (h.get 12 ⟨.ge, 18, 73⟩ rfl) (h.get 36 ⟨.ge, 30, 73⟩ rfl) (h.get 54 ⟨.ge, 39, 73⟩ rfl) (by norm_num)

theorem core20 (u0 u6 u18 u27 x42 x58 x59 x60 x61 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex58 : x58 = (u0 + x42))
    (ex59 : x59 = (u6 + x58))
    (ex60 : x60 = (u18 + x59))
    (ex61 : x61 = (u27 + x60))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g1 : u0 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g13 : u6 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g37 : u18 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g55 : u27 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((32:ℤ):ℝ)/((1:ℕ):ℝ))
    : x61 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u0 := by linear_combination g1 + ex74
  have h3 : (0:ℝ) ≤ 8 - u6 := by linear_combination g13 + ex74
  have h5 : (0:ℝ) ≤ 8 - u18 := by linear_combination g37 + ex74
  have h7 : (0:ℝ) ≤ 8 - u27 := by linear_combination g55 + ex74
  have h8 : x58 = u0 := by linear_combination ex58 + ex42
  have h9 : x59 = u0 + u6 := by linear_combination ex59 + h8
  have h10 : x60 = u0 + u18 + u6 := by linear_combination ex60 + h9
  have h11 : x61 = u0 + u18 + u27 + u6 := by linear_combination ex61 + h10
  have h12 : (0:ℝ) ≤ 32 - u0 - u18 - u27 - u6 := by linear_combination h1 + h3 + h5 + h7
  have h13 : x61 ≤ y0 := by linear_combination h12 + h11 - ey0
  exact h13

/-- segment 2 channel 0 upper bound -/
def Fact20 (s u n : Nat → ℝ) : Prop := (n 6) ≤ (32:ℝ)

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  exact core20 (g.valR s u 12) (g.valR s u 18) (g.valR s u 30) (g.valR s u 39) (g.valR s u 42) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 74) (32:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 16 58 (.bin .add 12 42) rfl rfl) (Graph.row wf s u 17 59 (.bin .add 18 58) rfl rfl) (Graph.row wf s u 18 60 (.bin .add 30 59) rfl rfl) (Graph.row wf s u 19 61 (.bin .add 39 60) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 1 ⟨.le, 12, 74⟩ rfl) (h.get 13 ⟨.le, 18, 74⟩ rfl) (h.get 37 ⟨.le, 30, 74⟩ rfl) (h.get 55 ⟨.le, 39, 74⟩ rfl) (by norm_num)

theorem core21 (u1 u7 u19 u28 x42 x62 x63 x64 x65 y0 y1 y2 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = (u1 + x42))
    (ex63 : x63 = (u7 + x62))
    (ex64 : x64 = (u19 + x63))
    (ex65 : x65 = (u28 + x64))
    (ey0 : y0 = (x65 - u1))
    (ey1 : y1 = (u7 + u19))
    (ey2 : y2 = (u28 + y1))
    : y0 = y2 := by
  have h8 : x62 = u1 := by linear_combination ex62 + ex42
  have h9 : x63 = u1 + u7 := by linear_combination ex63 + h8
  have h10 : x64 = u1 + u19 + u7 := by linear_combination ex64 + h9
  have h11 : x65 = u1 + u19 + u28 + u7 := by linear_combination ex65 + h10
  have h12 : y0 = u19 + u28 + u7 := by linear_combination ey0 + h11
  have h13 : y2 = u19 + u28 + u7 := by linear_combination ey2 + ey1
  have h14 : y0 = y2 := by linear_combination h12 - h13
  exact h14

/-- segment 2 channel 1 residual -/
def Fact21 (s u n : Nat → ℝ) : Prop := ((n 7) - (u 1)) = ((u 28) + ((u 7) + (u 19)))

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  rw [← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.input wf s u 28 40 rfl rfl), ← (Graph.input wf s u 7 19 rfl rfl), ← (Graph.input wf s u 19 31 rfl rfl)]
  exact core21 (g.valR s u 13) (g.valR s u 19) (g.valR s u 31) (g.valR s u 40) (g.valR s u 42) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) _ _ _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 20 62 (.bin .add 13 42) rfl rfl) (Graph.row wf s u 21 63 (.bin .add 19 62) rfl rfl) (Graph.row wf s u 22 64 (.bin .add 31 63) rfl rfl) (Graph.row wf s u 23 65 (.bin .add 40 64) rfl rfl) rfl rfl rfl

theorem core22 (u1 u7 u19 u28 x42 x62 x63 x64 x65 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = (u1 + x42))
    (ex63 : x63 = (u7 + x62))
    (ex64 : x64 = (u19 + x63))
    (ex65 : x65 = (u28 + x64))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g2 : x73 ≤ u1 + ((0:ℕ):ℝ)/2^0)
    (g14 : x73 ≤ u7 + ((0:ℕ):ℝ)/2^0)
    (g38 : x73 ≤ u19 + ((0:ℕ):ℝ)/2^0)
    (g56 : x73 ≤ u28 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-32:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x65 := by
  have h0 : (0:ℝ) ≤ 8 + u1 := by linear_combination g2 - ex73
  have h2 : (0:ℝ) ≤ 8 + u7 := by linear_combination g14 - ex73
  have h4 : (0:ℝ) ≤ 8 + u19 := by linear_combination g38 - ex73
  have h6 : (0:ℝ) ≤ 8 + u28 := by linear_combination g56 - ex73
  have h8 : x62 = u1 := by linear_combination ex62 + ex42
  have h9 : x63 = u1 + u7 := by linear_combination ex63 + h8
  have h10 : x64 = u1 + u19 + u7 := by linear_combination ex64 + h9
  have h11 : x65 = u1 + u19 + u28 + u7 := by linear_combination ex65 + h10
  have h12 : (0:ℝ) ≤ 32 + u1 + u19 + u28 + u7 := by linear_combination h0 + h2 + h4 + h6
  have h13 : y0 ≤ x65 := by linear_combination h12 + ey0 - h11
  exact h13

/-- segment 2 channel 1 lower bound -/
def Fact22 (s u n : Nat → ℝ) : Prop := (-32:ℝ) ≤ (n 7)

theorem fact22 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact22 s u (g.stepR u s) := by
  unfold Fact22
  exact core22 (g.valR s u 13) (g.valR s u 19) (g.valR s u 31) (g.valR s u 40) (g.valR s u 42) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 73) (-32:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 20 62 (.bin .add 13 42) rfl rfl) (Graph.row wf s u 21 63 (.bin .add 19 62) rfl rfl) (Graph.row wf s u 22 64 (.bin .add 31 63) rfl rfl) (Graph.row wf s u 23 65 (.bin .add 40 64) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 2 ⟨.ge, 13, 73⟩ rfl) (h.get 14 ⟨.ge, 19, 73⟩ rfl) (h.get 38 ⟨.ge, 31, 73⟩ rfl) (h.get 56 ⟨.ge, 40, 73⟩ rfl) (by norm_num)

theorem core23 (u1 u7 u19 u28 x42 x62 x63 x64 x65 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex62 : x62 = (u1 + x42))
    (ex63 : x63 = (u7 + x62))
    (ex64 : x64 = (u19 + x63))
    (ex65 : x65 = (u28 + x64))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g3 : u1 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g15 : u7 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g39 : u19 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g57 : u28 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((32:ℤ):ℝ)/((1:ℕ):ℝ))
    : x65 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u1 := by linear_combination g3 + ex74
  have h3 : (0:ℝ) ≤ 8 - u7 := by linear_combination g15 + ex74
  have h5 : (0:ℝ) ≤ 8 - u19 := by linear_combination g39 + ex74
  have h7 : (0:ℝ) ≤ 8 - u28 := by linear_combination g57 + ex74
  have h8 : x62 = u1 := by linear_combination ex62 + ex42
  have h9 : x63 = u1 + u7 := by linear_combination ex63 + h8
  have h10 : x64 = u1 + u19 + u7 := by linear_combination ex64 + h9
  have h11 : x65 = u1 + u19 + u28 + u7 := by linear_combination ex65 + h10
  have h12 : (0:ℝ) ≤ 32 - u1 - u19 - u28 - u7 := by linear_combination h1 + h3 + h5 + h7
  have h13 : x65 ≤ y0 := by linear_combination h12 + h11 - ey0
  exact h13

/-- segment 2 channel 1 upper bound -/
def Fact23 (s u n : Nat → ℝ) : Prop := (n 7) ≤ (32:ℝ)

theorem fact23 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact23 s u (g.stepR u s) := by
  unfold Fact23
  exact core23 (g.valR s u 13) (g.valR s u 19) (g.valR s u 31) (g.valR s u 40) (g.valR s u 42) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 74) (32:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 20 62 (.bin .add 13 42) rfl rfl) (Graph.row wf s u 21 63 (.bin .add 19 62) rfl rfl) (Graph.row wf s u 22 64 (.bin .add 31 63) rfl rfl) (Graph.row wf s u 23 65 (.bin .add 40 64) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 3 ⟨.le, 13, 74⟩ rfl) (h.get 15 ⟨.le, 19, 74⟩ rfl) (h.get 39 ⟨.le, 31, 74⟩ rfl) (h.get 57 ⟨.le, 40, 74⟩ rfl) (by norm_num)

theorem core24 (u2 u8 u20 u29 x42 x66 x67 x68 x69 y0 y1 y2 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex66 : x66 = (u2 + x42))
    (ex67 : x67 = (u8 + x66))
    (ex68 : x68 = (u20 + x67))
    (ex69 : x69 = (u29 + x68))
    (ey0 : y0 = (x69 - u2))
    (ey1 : y1 = (u8 + u20))
    (ey2 : y2 = (u29 + y1))
    : y0 = y2 := by
  have h8 : x66 = u2 := by linear_combination ex66 + ex42
  have h9 : x67 = u2 + u8 := by linear_combination ex67 + h8
  have h10 : x68 = u2 + u20 + u8 := by linear_combination ex68 + h9
  have h11 : x69 = u2 + u20 + u29 + u8 := by linear_combination ex69 + h10
  have h12 : y0 = u20 + u29 + u8 := by linear_combination ey0 + h11
  have h13 : y2 = u20 + u29 + u8 := by linear_combination ey2 + ey1
  have h14 : y0 = y2 := by linear_combination h12 - h13
  exact h14

/-- segment 2 channel 2 residual -/
def Fact24 (s u n : Nat → ℝ) : Prop := ((n 8) - (u 2)) = ((u 29) + ((u 8) + (u 20)))

theorem fact24 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact24 s u (g.stepR u s) := by
  unfold Fact24
  rw [← (Graph.input wf s u 2 14 rfl rfl), ← (Graph.input wf s u 29 41 rfl rfl), ← (Graph.input wf s u 8 20 rfl rfl), ← (Graph.input wf s u 20 32 rfl rfl)]
  exact core24 (g.valR s u 14) (g.valR s u 20) (g.valR s u 32) (g.valR s u 41) (g.valR s u 42) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) _ _ _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 24 66 (.bin .add 14 42) rfl rfl) (Graph.row wf s u 25 67 (.bin .add 20 66) rfl rfl) (Graph.row wf s u 26 68 (.bin .add 32 67) rfl rfl) (Graph.row wf s u 27 69 (.bin .add 41 68) rfl rfl) rfl rfl rfl

theorem core25 (u2 u8 u20 u29 x42 x66 x67 x68 x69 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex66 : x66 = (u2 + x42))
    (ex67 : x67 = (u8 + x66))
    (ex68 : x68 = (u20 + x67))
    (ex69 : x69 = (u29 + x68))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g4 : x73 ≤ u2 + ((0:ℕ):ℝ)/2^0)
    (g16 : x73 ≤ u8 + ((0:ℕ):ℝ)/2^0)
    (g40 : x73 ≤ u20 + ((0:ℕ):ℝ)/2^0)
    (g58 : x73 ≤ u29 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-32:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x69 := by
  have h0 : (0:ℝ) ≤ 8 + u2 := by linear_combination g4 - ex73
  have h2 : (0:ℝ) ≤ 8 + u8 := by linear_combination g16 - ex73
  have h4 : (0:ℝ) ≤ 8 + u20 := by linear_combination g40 - ex73
  have h6 : (0:ℝ) ≤ 8 + u29 := by linear_combination g58 - ex73
  have h8 : x66 = u2 := by linear_combination ex66 + ex42
  have h9 : x67 = u2 + u8 := by linear_combination ex67 + h8
  have h10 : x68 = u2 + u20 + u8 := by linear_combination ex68 + h9
  have h11 : x69 = u2 + u20 + u29 + u8 := by linear_combination ex69 + h10
  have h12 : (0:ℝ) ≤ 32 + u2 + u20 + u29 + u8 := by linear_combination h0 + h2 + h4 + h6
  have h13 : y0 ≤ x69 := by linear_combination h12 + ey0 - h11
  exact h13

/-- segment 2 channel 2 lower bound -/
def Fact25 (s u n : Nat → ℝ) : Prop := (-32:ℝ) ≤ (n 8)

theorem fact25 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact25 s u (g.stepR u s) := by
  unfold Fact25
  exact core25 (g.valR s u 14) (g.valR s u 20) (g.valR s u 32) (g.valR s u 41) (g.valR s u 42) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 73) (-32:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 24 66 (.bin .add 14 42) rfl rfl) (Graph.row wf s u 25 67 (.bin .add 20 66) rfl rfl) (Graph.row wf s u 26 68 (.bin .add 32 67) rfl rfl) (Graph.row wf s u 27 69 (.bin .add 41 68) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 4 ⟨.ge, 14, 73⟩ rfl) (h.get 16 ⟨.ge, 20, 73⟩ rfl) (h.get 40 ⟨.ge, 32, 73⟩ rfl) (h.get 58 ⟨.ge, 41, 73⟩ rfl) (by norm_num)

theorem core26 (u2 u8 u20 u29 x42 x66 x67 x68 x69 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex66 : x66 = (u2 + x42))
    (ex67 : x67 = (u8 + x66))
    (ex68 : x68 = (u20 + x67))
    (ex69 : x69 = (u29 + x68))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g5 : u2 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g17 : u8 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g41 : u20 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (g59 : u29 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((32:ℤ):ℝ)/((1:ℕ):ℝ))
    : x69 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u2 := by linear_combination g5 + ex74
  have h3 : (0:ℝ) ≤ 8 - u8 := by linear_combination g17 + ex74
  have h5 : (0:ℝ) ≤ 8 - u20 := by linear_combination g41 + ex74
  have h7 : (0:ℝ) ≤ 8 - u29 := by linear_combination g59 + ex74
  have h8 : x66 = u2 := by linear_combination ex66 + ex42
  have h9 : x67 = u2 + u8 := by linear_combination ex67 + h8
  have h10 : x68 = u2 + u20 + u8 := by linear_combination ex68 + h9
  have h11 : x69 = u2 + u20 + u29 + u8 := by linear_combination ex69 + h10
  have h12 : (0:ℝ) ≤ 32 - u2 - u20 - u29 - u8 := by linear_combination h1 + h3 + h5 + h7
  have h13 : x69 ≤ y0 := by linear_combination h12 + h11 - ey0
  exact h13

/-- segment 2 channel 2 upper bound -/
def Fact26 (s u n : Nat → ℝ) : Prop := (n 8) ≤ (32:ℝ)

theorem fact26 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact26 s u (g.stepR u s) := by
  unfold Fact26
  exact core26 (g.valR s u 14) (g.valR s u 20) (g.valR s u 32) (g.valR s u 41) (g.valR s u 42) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 74) (32:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 24 66 (.bin .add 14 42) rfl rfl) (Graph.row wf s u 25 67 (.bin .add 20 66) rfl rfl) (Graph.row wf s u 26 68 (.bin .add 32 67) rfl rfl) (Graph.row wf s u 27 69 (.bin .add 41 68) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 5 ⟨.le, 14, 74⟩ rfl) (h.get 17 ⟨.le, 20, 74⟩ rfl) (h.get 41 ⟨.le, 32, 74⟩ rfl) (h.get 59 ⟨.le, 41, 74⟩ rfl) (by norm_num)

theorem core27 (u15 x42 x70 y0 y1 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (u15 + x42))
    (ey0 : y0 = (x70 - u15))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 = y1 := by
  have h2 : x70 = u15 := by linear_combination ex70 + ex42
  have h3 : y0 = 0 := by linear_combination ey0 + h2
  have h4 : y0 = y1 := by linear_combination h3 - ey1
  exact h4

/-- segment 3 channel 0 residual -/
def Fact27 (s u n : Nat → ℝ) : Prop := ((n 9) - (u 15)) = (0:ℝ)

theorem fact27 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact27 s u (g.stepR u s) := by
  unfold Fact27
  rw [← (Graph.input wf s u 15 27 rfl rfl)]
  exact core27 (g.valR s u 27) (g.valR s u 42) (g.valR s u 70) _ (0:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 28 70 (.bin .add 27 42) rfl rfl) rfl (by norm_num)

theorem core28 (u15 x42 x70 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (u15 + x42))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g30 : x73 ≤ u15 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x70 := by
  have h0 : (0:ℝ) ≤ 8 + u15 := by linear_combination g30 - ex73
  have h2 : x70 = u15 := by linear_combination ex70 + ex42
  have h3 : y0 ≤ x70 := by linear_combination h0 + ey0 - h2
  exact h3

/-- segment 3 channel 0 lower bound -/
def Fact28 (s u n : Nat → ℝ) : Prop := (-8:ℝ) ≤ (n 9)

theorem fact28 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact28 s u (g.stepR u s) := by
  unfold Fact28
  exact core28 (g.valR s u 27) (g.valR s u 42) (g.valR s u 70) (g.valR s u 73) (-8:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 28 70 (.bin .add 27 42) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 30 ⟨.ge, 27, 73⟩ rfl) (by norm_num)

theorem core29 (u15 x42 x70 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex70 : x70 = (u15 + x42))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g31 : u15 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    : x70 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u15 := by linear_combination g31 + ex74
  have h2 : x70 = u15 := by linear_combination ex70 + ex42
  have h3 : x70 ≤ y0 := by linear_combination h1 + h2 - ey0
  exact h3

/-- segment 3 channel 0 upper bound -/
def Fact29 (s u n : Nat → ℝ) : Prop := (n 9) ≤ (8:ℝ)

theorem fact29 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact29 s u (g.stepR u s) := by
  unfold Fact29
  exact core29 (g.valR s u 27) (g.valR s u 42) (g.valR s u 70) (g.valR s u 74) (8:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 28 70 (.bin .add 27 42) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 31 ⟨.le, 27, 74⟩ rfl) (by norm_num)

theorem core30 (u16 x42 x71 y0 y1 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex71 : x71 = (u16 + x42))
    (ey0 : y0 = (x71 - u16))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 = y1 := by
  have h2 : x71 = u16 := by linear_combination ex71 + ex42
  have h3 : y0 = 0 := by linear_combination ey0 + h2
  have h4 : y0 = y1 := by linear_combination h3 - ey1
  exact h4

/-- segment 3 channel 1 residual -/
def Fact30 (s u n : Nat → ℝ) : Prop := ((n 10) - (u 16)) = (0:ℝ)

theorem fact30 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact30 s u (g.stepR u s) := by
  unfold Fact30
  rw [← (Graph.input wf s u 16 28 rfl rfl)]
  exact core30 (g.valR s u 28) (g.valR s u 42) (g.valR s u 71) _ (0:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 29 71 (.bin .add 28 42) rfl rfl) rfl (by norm_num)

theorem core31 (u16 x42 x71 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex71 : x71 = (u16 + x42))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g32 : x73 ≤ u16 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x71 := by
  have h0 : (0:ℝ) ≤ 8 + u16 := by linear_combination g32 - ex73
  have h2 : x71 = u16 := by linear_combination ex71 + ex42
  have h3 : y0 ≤ x71 := by linear_combination h0 + ey0 - h2
  exact h3

/-- segment 3 channel 1 lower bound -/
def Fact31 (s u n : Nat → ℝ) : Prop := (-8:ℝ) ≤ (n 10)

theorem fact31 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact31 s u (g.stepR u s) := by
  unfold Fact31
  exact core31 (g.valR s u 28) (g.valR s u 42) (g.valR s u 71) (g.valR s u 73) (-8:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 29 71 (.bin .add 28 42) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 32 ⟨.ge, 28, 73⟩ rfl) (by norm_num)

theorem core32 (u16 x42 x71 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex71 : x71 = (u16 + x42))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g33 : u16 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    : x71 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u16 := by linear_combination g33 + ex74
  have h2 : x71 = u16 := by linear_combination ex71 + ex42
  have h3 : x71 ≤ y0 := by linear_combination h1 + h2 - ey0
  exact h3

/-- segment 3 channel 1 upper bound -/
def Fact32 (s u n : Nat → ℝ) : Prop := (n 10) ≤ (8:ℝ)

theorem fact32 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact32 s u (g.stepR u s) := by
  unfold Fact32
  exact core32 (g.valR s u 28) (g.valR s u 42) (g.valR s u 71) (g.valR s u 74) (8:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 29 71 (.bin .add 28 42) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 33 ⟨.le, 28, 74⟩ rfl) (by norm_num)

theorem core33 (u17 x42 x72 y0 y1 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex72 : x72 = (u17 + x42))
    (ey0 : y0 = (x72 - u17))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 = y1 := by
  have h2 : x72 = u17 := by linear_combination ex72 + ex42
  have h3 : y0 = 0 := by linear_combination ey0 + h2
  have h4 : y0 = y1 := by linear_combination h3 - ey1
  exact h4

/-- segment 3 channel 2 residual -/
def Fact33 (s u n : Nat → ℝ) : Prop := ((n 11) - (u 17)) = (0:ℝ)

theorem fact33 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact33 s u (g.stepR u s) := by
  unfold Fact33
  rw [← (Graph.input wf s u 17 29 rfl rfl)]
  exact core33 (g.valR s u 29) (g.valR s u 42) (g.valR s u 72) _ (0:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 30 72 (.bin .add 29 42) rfl rfl) rfl (by norm_num)

theorem core34 (u17 x42 x72 x73 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex72 : x72 = (u17 + x42))
    (ex73 : x73 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g34 : x73 ≤ u17 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((-8:ℤ):ℝ)/((1:ℕ):ℝ))
    : y0 ≤ x72 := by
  have h0 : (0:ℝ) ≤ 8 + u17 := by linear_combination g34 - ex73
  have h2 : x72 = u17 := by linear_combination ex72 + ex42
  have h3 : y0 ≤ x72 := by linear_combination h0 + ey0 - h2
  exact h3

/-- segment 3 channel 2 lower bound -/
def Fact34 (s u n : Nat → ℝ) : Prop := (-8:ℝ) ≤ (n 11)

theorem fact34 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact34 s u (g.stepR u s) := by
  unfold Fact34
  exact core34 (g.valR s u 29) (g.valR s u 42) (g.valR s u 72) (g.valR s u 73) (-8:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 30 72 (.bin .add 29 42) rfl rfl) (Graph.row wf s u 31 73 (.lit 0xc020000000000000 (-8) 1) rfl rfl) (h.get 34 ⟨.ge, 29, 73⟩ rfl) (by norm_num)

theorem core35 (u17 x42 x72 x74 y0 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex72 : x72 = (u17 + x42))
    (ex74 : x74 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    (g35 : u17 ≤ x74 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((8:ℤ):ℝ)/((1:ℕ):ℝ))
    : x72 ≤ y0 := by
  have h1 : (0:ℝ) ≤ 8 - u17 := by linear_combination g35 + ex74
  have h2 : x72 = u17 := by linear_combination ex72 + ex42
  have h3 : x72 ≤ y0 := by linear_combination h1 + h2 - ey0
  exact h3

/-- segment 3 channel 2 upper bound -/
def Fact35 (s u n : Nat → ℝ) : Prop := (n 11) ≤ (8:ℝ)

theorem fact35 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact35 s u (g.stepR u s) := by
  unfold Fact35
  exact core35 (g.valR s u 29) (g.valR s u 42) (g.valR s u 72) (g.valR s u 74) (8:ℝ) (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 30 72 (.bin .add 29 42) rfl rfl) (Graph.row wf s u 32 74 (.lit 0x4020000000000000 (8) 1) rfl rfl) (h.get 35 ⟨.le, 29, 74⟩ rfl) (by norm_num)

theorem core36 (u0 u3 u6 u9 u12 u15 u18 u21 u24 u27 x42 x43 x44 x49 x50 x51 x58 x59 x60 x61 x70 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex43 : x43 = (u9 + x42))
    (ex44 : x44 = (u21 + x43))
    (ex49 : x49 = (u3 + x42))
    (ex50 : x50 = (u12 + x49))
    (ex51 : x51 = (u24 + x50))
    (ex58 : x58 = (u0 + x42))
    (ex59 : x59 = (u6 + x58))
    (ex60 : x60 = (u18 + x59))
    (ex61 : x61 = (u27 + x60))
    (ex70 : x70 = (u15 + x42))
    (ey0 : y0 = (x44 + x51))
    (ey1 : y1 = (x61 + y0))
    (ey2 : y2 = (x70 + y1))
    (ey3 : y3 = (u0 + u3))
    (ey4 : y4 = (u6 + y3))
    (ey5 : y5 = (u9 + y4))
    (ey6 : y6 = (u12 + y5))
    (ey7 : y7 = (u15 + y6))
    (ey8 : y8 = (u18 + y7))
    (ey9 : y9 = (u21 + y8))
    (ey10 : y10 = (u24 + y9))
    (ey11 : y11 = (u27 + y10))
    : y2 = y11 := by
  have h20 : x43 = u9 := by linear_combination ex43 + ex42
  have h21 : x44 = u21 + u9 := by linear_combination ex44 + h20
  have h22 : x49 = u3 := by linear_combination ex49 + ex42
  have h23 : x50 = u12 + u3 := by linear_combination ex50 + h22
  have h24 : x51 = u12 + u24 + u3 := by linear_combination ex51 + h23
  have h25 : x58 = u0 := by linear_combination ex58 + ex42
  have h26 : x59 = u0 + u6 := by linear_combination ex59 + h25
  have h27 : x60 = u0 + u18 + u6 := by linear_combination ex60 + h26
  have h28 : x61 = u0 + u18 + u27 + u6 := by linear_combination ex61 + h27
  have h29 : y0 = u12 + u21 + u24 + u3 + u9 := by linear_combination ey0 + h21 + h24
  have h30 : y1 = u0 + u12 + u18 + u21 + u24 + u27 + u3 + u6 + u9 := by linear_combination ey1 + h28 + h29
  have h31 : y4 = u0 + u3 + u6 := by linear_combination ey4 + ey3
  have h32 : y5 = u0 + u3 + u6 + u9 := by linear_combination ey5 + h31
  have h33 : y6 = u0 + u12 + u3 + u6 + u9 := by linear_combination ey6 + h32
  have h34 : y7 = u0 + u12 + u15 + u3 + u6 + u9 := by linear_combination ey7 + h33
  have h35 : y8 = u0 + u12 + u15 + u18 + u3 + u6 + u9 := by linear_combination ey8 + h34
  have h36 : y9 = u0 + u12 + u15 + u18 + u21 + u3 + u6 + u9 := by linear_combination ey9 + h35
  have h37 : y10 = u0 + u12 + u15 + u18 + u21 + u24 + u3 + u6 + u9 := by linear_combination ey10 + h36
  have h38 : x70 = u15 := by linear_combination ex70 + ex42
  have h39 : y2 = u0 + u12 + u15 + u18 + u21 + u24 + u27 + u3 + u6 + u9 := by linear_combination ey2 + h38 + h30
  have h40 : y11 = u0 + u12 + u15 + u18 + u21 + u24 + u27 + u3 + u6 + u9 := by linear_combination ey11 + h37
  have h41 : y2 = y11 := by linear_combination h39 - h40
  exact h41

/-- channel 0 balance -/
def Fact36 (s u n : Nat → ℝ) : Prop := ((n 9) + ((n 6) + ((n 0) + (n 3)))) = ((u 27) + ((u 24) + ((u 21) + ((u 18) + ((u 15) + ((u 12) + ((u 9) + ((u 6) + ((u 0) + (u 3))))))))))

theorem fact36 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact36 s u (g.stepR u s) := by
  unfold Fact36
  rw [← (Graph.input wf s u 27 39 rfl rfl), ← (Graph.input wf s u 24 36 rfl rfl), ← (Graph.input wf s u 21 33 rfl rfl), ← (Graph.input wf s u 18 30 rfl rfl), ← (Graph.input wf s u 15 27 rfl rfl), ← (Graph.input wf s u 12 24 rfl rfl), ← (Graph.input wf s u 9 21 rfl rfl), ← (Graph.input wf s u 6 18 rfl rfl), ← (Graph.input wf s u 0 12 rfl rfl), ← (Graph.input wf s u 3 15 rfl rfl)]
  exact core36 (g.valR s u 12) (g.valR s u 15) (g.valR s u 18) (g.valR s u 21) (g.valR s u 24) (g.valR s u 27) (g.valR s u 30) (g.valR s u 33) (g.valR s u 36) (g.valR s u 39) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 70) _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 1 43 (.bin .add 21 42) rfl rfl) (Graph.row wf s u 2 44 (.bin .add 33 43) rfl rfl) (Graph.row wf s u 7 49 (.bin .add 15 42) rfl rfl) (Graph.row wf s u 8 50 (.bin .add 24 49) rfl rfl) (Graph.row wf s u 9 51 (.bin .add 36 50) rfl rfl) (Graph.row wf s u 16 58 (.bin .add 12 42) rfl rfl) (Graph.row wf s u 17 59 (.bin .add 18 58) rfl rfl) (Graph.row wf s u 18 60 (.bin .add 30 59) rfl rfl) (Graph.row wf s u 19 61 (.bin .add 39 60) rfl rfl) (Graph.row wf s u 28 70 (.bin .add 27 42) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core37 (u1 u4 u7 u10 u13 u16 u19 u22 u25 u28 x42 x45 x46 x52 x53 x54 x62 x63 x64 x65 x71 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = (u10 + x42))
    (ex46 : x46 = (u22 + x45))
    (ex52 : x52 = (u4 + x42))
    (ex53 : x53 = (u13 + x52))
    (ex54 : x54 = (u25 + x53))
    (ex62 : x62 = (u1 + x42))
    (ex63 : x63 = (u7 + x62))
    (ex64 : x64 = (u19 + x63))
    (ex65 : x65 = (u28 + x64))
    (ex71 : x71 = (u16 + x42))
    (ey0 : y0 = (x46 + x54))
    (ey1 : y1 = (x65 + y0))
    (ey2 : y2 = (x71 + y1))
    (ey3 : y3 = (u1 + u4))
    (ey4 : y4 = (u7 + y3))
    (ey5 : y5 = (u10 + y4))
    (ey6 : y6 = (u13 + y5))
    (ey7 : y7 = (u16 + y6))
    (ey8 : y8 = (u19 + y7))
    (ey9 : y9 = (u22 + y8))
    (ey10 : y10 = (u25 + y9))
    (ey11 : y11 = (u28 + y10))
    : y2 = y11 := by
  have h20 : x45 = u10 := by linear_combination ex45 + ex42
  have h21 : x46 = u10 + u22 := by linear_combination ex46 + h20
  have h22 : x52 = u4 := by linear_combination ex52 + ex42
  have h23 : x53 = u13 + u4 := by linear_combination ex53 + h22
  have h24 : x54 = u13 + u25 + u4 := by linear_combination ex54 + h23
  have h25 : x62 = u1 := by linear_combination ex62 + ex42
  have h26 : x63 = u1 + u7 := by linear_combination ex63 + h25
  have h27 : x64 = u1 + u19 + u7 := by linear_combination ex64 + h26
  have h28 : x65 = u1 + u19 + u28 + u7 := by linear_combination ex65 + h27
  have h29 : y0 = u10 + u13 + u22 + u25 + u4 := by linear_combination ey0 + h21 + h24
  have h30 : y1 = u1 + u10 + u13 + u19 + u22 + u25 + u28 + u4 + u7 := by linear_combination ey1 + h28 + h29
  have h31 : y4 = u1 + u4 + u7 := by linear_combination ey4 + ey3
  have h32 : y5 = u1 + u10 + u4 + u7 := by linear_combination ey5 + h31
  have h33 : y6 = u1 + u10 + u13 + u4 + u7 := by linear_combination ey6 + h32
  have h34 : y7 = u1 + u10 + u13 + u16 + u4 + u7 := by linear_combination ey7 + h33
  have h35 : y8 = u1 + u10 + u13 + u16 + u19 + u4 + u7 := by linear_combination ey8 + h34
  have h36 : y9 = u1 + u10 + u13 + u16 + u19 + u22 + u4 + u7 := by linear_combination ey9 + h35
  have h37 : y10 = u1 + u10 + u13 + u16 + u19 + u22 + u25 + u4 + u7 := by linear_combination ey10 + h36
  have h38 : x71 = u16 := by linear_combination ex71 + ex42
  have h39 : y2 = u1 + u10 + u13 + u16 + u19 + u22 + u25 + u28 + u4 + u7 := by linear_combination ey2 + h38 + h30
  have h40 : y11 = u1 + u10 + u13 + u16 + u19 + u22 + u25 + u28 + u4 + u7 := by linear_combination ey11 + h37
  have h41 : y2 = y11 := by linear_combination h39 - h40
  exact h41

/-- channel 1 balance -/
def Fact37 (s u n : Nat → ℝ) : Prop := ((n 10) + ((n 7) + ((n 1) + (n 4)))) = ((u 28) + ((u 25) + ((u 22) + ((u 19) + ((u 16) + ((u 13) + ((u 10) + ((u 7) + ((u 1) + (u 4))))))))))

theorem fact37 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact37 s u (g.stepR u s) := by
  unfold Fact37
  rw [← (Graph.input wf s u 28 40 rfl rfl), ← (Graph.input wf s u 25 37 rfl rfl), ← (Graph.input wf s u 22 34 rfl rfl), ← (Graph.input wf s u 19 31 rfl rfl), ← (Graph.input wf s u 16 28 rfl rfl), ← (Graph.input wf s u 13 25 rfl rfl), ← (Graph.input wf s u 10 22 rfl rfl), ← (Graph.input wf s u 7 19 rfl rfl), ← (Graph.input wf s u 1 13 rfl rfl), ← (Graph.input wf s u 4 16 rfl rfl)]
  exact core37 (g.valR s u 13) (g.valR s u 16) (g.valR s u 19) (g.valR s u 22) (g.valR s u 25) (g.valR s u 28) (g.valR s u 31) (g.valR s u 34) (g.valR s u 37) (g.valR s u 40) (g.valR s u 42) (g.valR s u 45) (g.valR s u 46) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 62) (g.valR s u 63) (g.valR s u 64) (g.valR s u 65) (g.valR s u 71) _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 3 45 (.bin .add 22 42) rfl rfl) (Graph.row wf s u 4 46 (.bin .add 34 45) rfl rfl) (Graph.row wf s u 10 52 (.bin .add 16 42) rfl rfl) (Graph.row wf s u 11 53 (.bin .add 25 52) rfl rfl) (Graph.row wf s u 12 54 (.bin .add 37 53) rfl rfl) (Graph.row wf s u 20 62 (.bin .add 13 42) rfl rfl) (Graph.row wf s u 21 63 (.bin .add 19 62) rfl rfl) (Graph.row wf s u 22 64 (.bin .add 31 63) rfl rfl) (Graph.row wf s u 23 65 (.bin .add 40 64) rfl rfl) (Graph.row wf s u 29 71 (.bin .add 28 42) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core38 (u2 u5 u8 u11 u14 u17 u20 u23 u26 u29 x42 x47 x48 x55 x56 x57 x66 x67 x68 x69 x72 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 : ℝ)
    (ex42 : x42 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex47 : x47 = (u11 + x42))
    (ex48 : x48 = (u23 + x47))
    (ex55 : x55 = (u5 + x42))
    (ex56 : x56 = (u14 + x55))
    (ex57 : x57 = (u26 + x56))
    (ex66 : x66 = (u2 + x42))
    (ex67 : x67 = (u8 + x66))
    (ex68 : x68 = (u20 + x67))
    (ex69 : x69 = (u29 + x68))
    (ex72 : x72 = (u17 + x42))
    (ey0 : y0 = (x48 + x57))
    (ey1 : y1 = (x69 + y0))
    (ey2 : y2 = (x72 + y1))
    (ey3 : y3 = (u2 + u5))
    (ey4 : y4 = (u8 + y3))
    (ey5 : y5 = (u11 + y4))
    (ey6 : y6 = (u14 + y5))
    (ey7 : y7 = (u17 + y6))
    (ey8 : y8 = (u20 + y7))
    (ey9 : y9 = (u23 + y8))
    (ey10 : y10 = (u26 + y9))
    (ey11 : y11 = (u29 + y10))
    : y2 = y11 := by
  have h20 : x47 = u11 := by linear_combination ex47 + ex42
  have h21 : x48 = u11 + u23 := by linear_combination ex48 + h20
  have h22 : x55 = u5 := by linear_combination ex55 + ex42
  have h23 : x56 = u14 + u5 := by linear_combination ex56 + h22
  have h24 : x57 = u14 + u26 + u5 := by linear_combination ex57 + h23
  have h25 : x66 = u2 := by linear_combination ex66 + ex42
  have h26 : x67 = u2 + u8 := by linear_combination ex67 + h25
  have h27 : x68 = u2 + u20 + u8 := by linear_combination ex68 + h26
  have h28 : x69 = u2 + u20 + u29 + u8 := by linear_combination ex69 + h27
  have h29 : y0 = u11 + u14 + u23 + u26 + u5 := by linear_combination ey0 + h21 + h24
  have h30 : y1 = u11 + u14 + u2 + u20 + u23 + u26 + u29 + u5 + u8 := by linear_combination ey1 + h28 + h29
  have h31 : y4 = u2 + u5 + u8 := by linear_combination ey4 + ey3
  have h32 : y5 = u11 + u2 + u5 + u8 := by linear_combination ey5 + h31
  have h33 : y6 = u11 + u14 + u2 + u5 + u8 := by linear_combination ey6 + h32
  have h34 : y7 = u11 + u14 + u17 + u2 + u5 + u8 := by linear_combination ey7 + h33
  have h35 : y8 = u11 + u14 + u17 + u2 + u20 + u5 + u8 := by linear_combination ey8 + h34
  have h36 : y9 = u11 + u14 + u17 + u2 + u20 + u23 + u5 + u8 := by linear_combination ey9 + h35
  have h37 : y10 = u11 + u14 + u17 + u2 + u20 + u23 + u26 + u5 + u8 := by linear_combination ey10 + h36
  have h38 : x72 = u17 := by linear_combination ex72 + ex42
  have h39 : y2 = u11 + u14 + u17 + u2 + u20 + u23 + u26 + u29 + u5 + u8 := by linear_combination ey2 + h38 + h30
  have h40 : y11 = u11 + u14 + u17 + u2 + u20 + u23 + u26 + u29 + u5 + u8 := by linear_combination ey11 + h37
  have h41 : y2 = y11 := by linear_combination h39 - h40
  exact h41

/-- channel 2 balance -/
def Fact38 (s u n : Nat → ℝ) : Prop := ((n 11) + ((n 8) + ((n 2) + (n 5)))) = ((u 29) + ((u 26) + ((u 23) + ((u 20) + ((u 17) + ((u 14) + ((u 11) + ((u 8) + ((u 2) + (u 5))))))))))

theorem fact38 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact38 s u (g.stepR u s) := by
  unfold Fact38
  rw [← (Graph.input wf s u 29 41 rfl rfl), ← (Graph.input wf s u 26 38 rfl rfl), ← (Graph.input wf s u 23 35 rfl rfl), ← (Graph.input wf s u 20 32 rfl rfl), ← (Graph.input wf s u 17 29 rfl rfl), ← (Graph.input wf s u 14 26 rfl rfl), ← (Graph.input wf s u 11 23 rfl rfl), ← (Graph.input wf s u 8 20 rfl rfl), ← (Graph.input wf s u 2 14 rfl rfl), ← (Graph.input wf s u 5 17 rfl rfl)]
  exact core38 (g.valR s u 14) (g.valR s u 17) (g.valR s u 20) (g.valR s u 23) (g.valR s u 26) (g.valR s u 29) (g.valR s u 32) (g.valR s u 35) (g.valR s u 38) (g.valR s u 41) (g.valR s u 42) (g.valR s u 47) (g.valR s u 48) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 66) (g.valR s u 67) (g.valR s u 68) (g.valR s u 69) (g.valR s u 72) _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 42 (.lit 0x0000000000000000 (0) 1) rfl rfl) (Graph.row wf s u 5 47 (.bin .add 23 42) rfl rfl) (Graph.row wf s u 6 48 (.bin .add 35 47) rfl rfl) (Graph.row wf s u 13 55 (.bin .add 17 42) rfl rfl) (Graph.row wf s u 14 56 (.bin .add 26 55) rfl rfl) (Graph.row wf s u 15 57 (.bin .add 38 56) rfl rfl) (Graph.row wf s u 24 66 (.bin .add 14 42) rfl rfl) (Graph.row wf s u 25 67 (.bin .add 20 66) rfl rfl) (Graph.row wf s u 26 68 (.bin .add 32 67) rfl rfl) (Graph.row wf s u 27 69 (.bin .add 41 68) rfl rfl) (Graph.row wf s u 30 72 (.bin .add 29 42) rfl rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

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
    Fact10 s u (g.stepR u s) ∧
    Fact11 s u (g.stepR u s) ∧
    Fact12 s u (g.stepR u s) ∧
    Fact13 s u (g.stepR u s) ∧
    Fact14 s u (g.stepR u s) ∧
    Fact15 s u (g.stepR u s) ∧
    Fact16 s u (g.stepR u s) ∧
    Fact17 s u (g.stepR u s) ∧
    Fact18 s u (g.stepR u s) ∧
    Fact19 s u (g.stepR u s) ∧
    Fact20 s u (g.stepR u s) ∧
    Fact21 s u (g.stepR u s) ∧
    Fact22 s u (g.stepR u s) ∧
    Fact23 s u (g.stepR u s) ∧
    Fact24 s u (g.stepR u s) ∧
    Fact25 s u (g.stepR u s) ∧
    Fact26 s u (g.stepR u s) ∧
    Fact27 s u (g.stepR u s) ∧
    Fact28 s u (g.stepR u s) ∧
    Fact29 s u (g.stepR u s) ∧
    Fact30 s u (g.stepR u s) ∧
    Fact31 s u (g.stepR u s) ∧
    Fact32 s u (g.stepR u s) ∧
    Fact33 s u (g.stepR u s) ∧
    Fact34 s u (g.stepR u s) ∧
    Fact35 s u (g.stepR u s) ∧
    Fact36 s u (g.stepR u s) ∧
    Fact37 s u (g.stepR u s) ∧
    Fact38 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h, fact14 h, fact15 h, fact16 h, fact17 h, fact18 h, fact19 h, fact20 h, fact21 h, fact22 h, fact23 h, fact24 h, fact25 h, fact26 h, fact27 h, fact28 h, fact29 h, fact30 h, fact31 h, fact32 h, fact33 h, fact34 h, fact35 h, fact36 h, fact37 h, fact38 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 42 33])
def gStep : StepCert := ⟨100, gPlan, [(0, 786433, 68), (1, 786433, 68), (2, 786433, 68), (3, 786433, 67), (4, 786433, 67), (5, 786433, 67), (6, 655361, 66), (7, 655361, 66), (8, 655361, 66), (9, 524289, 69), (10, 524289, 69), (11, 524289, 69)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0), (44, 0, 0), (45, 0, 0), (46, 0, 0), (47, 0, 0), (48, 0, 0), (49, 0, 0), (50, 0, 0), (51, 0, 0), (52, 0, 0), (53, 0, 0), (54, 0, 0), (55, 0, 0), (56, 0, 0), (57, 0, 0), (58, 0, 0), (59, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(786433, 68), (786433, 68), (786433, 68), (786433, 67), (786433, 67), (786433, 67), (655361, 66), (655361, 66), (655361, 66), (524289, 69), (524289, 69), (524289, 69)], [], 1, [(786433, 68), (786433, 68), (786433, 68), (786433, 67), (786433, 67), (786433, 67), (655361, 66), (655361, 66), (655361, 66), (524289, 69), (524289, 69), (524289, 69)], []⟩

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
def stepSource : Source := ⟨12, 30, 0, [
    .lit 0x0000000000000000 (0) 1,
    .inp 9,
    .bin .add 0 1,
    .inp 21,
    .bin .add 2 3,
    .inp 10,
    .bin .add 0 5,
    .inp 22,
    .bin .add 6 7,
    .inp 11,
    .bin .add 0 9,
    .inp 23,
    .bin .add 10 11,
    .inp 3,
    .bin .add 0 13,
    .inp 12,
    .bin .add 14 15,
    .inp 24,
    .bin .add 16 17,
    .inp 4,
    .bin .add 0 19,
    .inp 13,
    .bin .add 20 21,
    .inp 25,
    .bin .add 22 23,
    .inp 5,
    .bin .add 0 25,
    .inp 14,
    .bin .add 26 27,
    .inp 26,
    .bin .add 28 29,
    .inp 0,
    .bin .add 0 31,
    .inp 6,
    .bin .add 32 33,
    .inp 18,
    .bin .add 34 35,
    .inp 27,
    .bin .add 36 37,
    .inp 1,
    .bin .add 0 39,
    .inp 7,
    .bin .add 40 41,
    .inp 19,
    .bin .add 42 43,
    .inp 28,
    .bin .add 44 45,
    .inp 2,
    .bin .add 0 47,
    .inp 8,
    .bin .add 48 49,
    .inp 20,
    .bin .add 50 51,
    .inp 29,
    .bin .add 52 53,
    .inp 15,
    .bin .add 0 55,
    .inp 16,
    .bin .add 0 57,
    .inp 17,
    .bin .add 0 59,
    .lit 0xc020000000000000 (-8) 1,
    .lit 0x4020000000000000 (8) 1],
  [4, 8, 12, 18, 24, 30, 38, 46, 54, 56, 58, 60], [⟨.ge, 31, 61⟩, ⟨.le, 31, 62⟩, ⟨.ge, 39, 61⟩, ⟨.le, 39, 62⟩, ⟨.ge, 47, 61⟩, ⟨.le, 47, 62⟩, ⟨.ge, 13, 61⟩, ⟨.le, 13, 62⟩, ⟨.ge, 19, 61⟩, ⟨.le, 19, 62⟩, ⟨.ge, 25, 61⟩, ⟨.le, 25, 62⟩, ⟨.ge, 33, 61⟩, ⟨.le, 33, 62⟩, ⟨.ge, 41, 61⟩, ⟨.le, 41, 62⟩, ⟨.ge, 49, 61⟩, ⟨.le, 49, 62⟩, ⟨.ge, 1, 61⟩, ⟨.le, 1, 62⟩, ⟨.ge, 5, 61⟩, ⟨.le, 5, 62⟩, ⟨.ge, 9, 61⟩, ⟨.le, 9, 62⟩, ⟨.ge, 15, 61⟩, ⟨.le, 15, 62⟩, ⟨.ge, 21, 61⟩, ⟨.le, 21, 62⟩, ⟨.ge, 27, 61⟩, ⟨.le, 27, 62⟩, ⟨.ge, 55, 61⟩, ⟨.le, 55, 62⟩, ⟨.ge, 57, 61⟩, ⟨.le, 57, 62⟩, ⟨.ge, 59, 61⟩, ⟨.le, 59, 62⟩, ⟨.ge, 35, 61⟩, ⟨.le, 35, 62⟩, ⟨.ge, 43, 61⟩, ⟨.le, 43, 62⟩, ⟨.ge, 51, 61⟩, ⟨.le, 51, 62⟩, ⟨.ge, 3, 61⟩, ⟨.le, 3, 62⟩, ⟨.ge, 7, 61⟩, ⟨.le, 7, 62⟩, ⟨.ge, 11, 61⟩, ⟨.le, 11, 62⟩, ⟨.ge, 17, 61⟩, ⟨.le, 17, 62⟩, ⟨.ge, 23, 61⟩, ⟨.le, 23, 62⟩, ⟨.ge, 29, 61⟩, ⟨.le, 29, 62⟩, ⟨.ge, 37, 61⟩, ⟨.le, 37, 62⟩, ⟨.ge, 45, 61⟩, ⟨.le, 45, 62⟩, ⟨.ge, 53, 61⟩, ⟨.le, 53, 62⟩]⟩
def stepIds : List Nat := [42, 21, 43, 33, 44, 22, 45, 34, 46, 23, 47, 35, 48, 15, 49, 24, 50, 36, 51, 16, 52, 25, 53, 37, 54, 17, 55, 26, 56, 38, 57, 12, 58, 18, 59, 30, 60, 39, 61, 13, 62, 19, 63, 31, 64, 40, 65, 14, 66, 20, 67, 32, 68, 41, 69, 27, 70, 28, 71, 29, 72, 73, 74]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
