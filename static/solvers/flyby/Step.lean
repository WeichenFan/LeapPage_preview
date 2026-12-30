import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨6, 6, [
    .bin .sub 0 3,
    .bin .sub 1 4,
    .bin .sub 2 5,
    .bin .mul 12 12,
    .bin .mul 13 13,
    .bin .add 15 16,
    .bin .mul 14 14,
    .bin .add 17 18,
    .bin .mul 9 19,
    .una .rcp 10,
    .bin .mul 20 21,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 22 23,
    .bin .mul 24 24,
    .lit 0x4000000000000000 (2) 1,
    .una .rcp 25,
    .bin .mul 26 27,
    .bin .add 22 26,
    .bin .mul 22 29,
    .una .sqrt 30,
    .bin .mul 7 14,
    .bin .mul 8 13,
    .bin .sub 32 33,
    .bin .mul 31 34,
    .bin .sub 35 12,
    .bin .mul 28 36,
    .bin .sub 23 11,
    .bin .mul 37 38,
    .bin .add 0 39,
    .bin .mul 8 12,
    .bin .mul 6 14,
    .bin .sub 41 42,
    .bin .mul 31 43,
    .bin .sub 44 13,
    .bin .mul 28 45,
    .bin .mul 38 46,
    .bin .add 1 47,
    .bin .mul 6 13,
    .bin .mul 7 12,
    .bin .sub 49 50,
    .bin .mul 31 51,
    .bin .sub 52 14,
    .bin .mul 28 53,
    .bin .mul 38 54,
    .bin .add 2 55,
    .bin .mul 11 37,
    .bin .sub 3 57,
    .bin .mul 11 46,
    .bin .sub 4 59,
    .bin .mul 11 54,
    .bin .sub 5 61,
    .lit 0xc16312d000000000 (-10000000) 1,
    .lit 0x416312d000000000 (10000000) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4341c37937e08000 (10000000000000000) 1,
    .lit 0x45208b2a2c280291 (10000000000000000905969664) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fefffffffffffff (9007199254740991) 9007199254740992,
    .una .sqrt 19,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .bin .mul 6 6,
    .bin .mul 7 7,
    .bin .add 72 73,
    .bin .mul 8 8,
    .bin .add 74 75,
    .bin .sub 76 23,
    .lit 0xbd719799812dea11 (-4951760157141521) 4951760157141521099596496896,
    .lit 0x3d719799812dea11 (4951760157141521) 4951760157141521099596496896,
    .bin .mul 6 12,
    .bin .mul 7 13,
    .bin .add 80 81,
    .bin .mul 8 14,
    .bin .add 82 83,
    .lit 0x3d719799812dea11 (1) 1000000000000,
    .bin .mul 70 85,
    .una .abs 84,
    .bin .sub 86 87],
  [40, 48, 56, 58, 60, 62], [⟨.ge, 0, 63⟩, ⟨.le, 0, 64⟩, ⟨.ge, 1, 63⟩, ⟨.le, 1, 64⟩, ⟨.ge, 2, 63⟩, ⟨.le, 2, 64⟩, ⟨.ge, 3, 63⟩, ⟨.le, 3, 64⟩, ⟨.ge, 4, 63⟩, ⟨.le, 4, 64⟩, ⟨.ge, 5, 63⟩, ⟨.le, 5, 64⟩, ⟨.ge, 6, 65⟩, ⟨.le, 6, 26⟩, ⟨.ge, 7, 65⟩, ⟨.le, 7, 26⟩, ⟨.ge, 8, 65⟩, ⟨.le, 8, 26⟩, ⟨.ge, 9, 23⟩, ⟨.le, 9, 66⟩, ⟨.ge, 10, 23⟩, ⟨.le, 10, 67⟩, ⟨.ge, 11, 68⟩, ⟨.le, 11, 69⟩, ⟨.ge, 70, 71⟩, ⟨.le, 70, 64⟩, ⟨.ge, 77, 78⟩, ⟨.le, 77, 79⟩, ⟨.ge, 88, 68⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 146, 307, 40, [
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
    .madw 7 1 48 5,
    .ldF 301 7 0,
    .ldF 302 7 8,
    .ldF 303 7 16,
    .ldF 304 7 24,
    .ldF 305 7 32,
    .ldF 306 7 40,
    .cvta 15 2,
    .madw 17 1 48 15,
    .ldF 38 17 0,
    .ldF 39 17 8,
    .ldF 40 17 16,
    .ldF 41 17 24,
    .ldF 42 17 32,
    .ldF 43 17 40,
    .una .rcp 44 42,
    .immF 84 4607182418800017408,
    .bin .sub 46 84 43,
    .bin .mul 49 38 38,
    .bin .mul 52 39 39,
    .bin .add 55 49 52,
    .bin .mul 58 40 40,
    .bin .add 61 55 58,
    .bin .sub 64 61 84,
    .immF 76 13835058055282163712,
    .bit .ge 15 38 76,
    .imm32 145 1,
    .and32 16 145 15,
    .immF 78 4611686018427387904,
    .bit .le 19 38 78,
    .and32 20 16 19,
    .bit .ge 23 39 76,
    .and32 24 20 23,
    .bit .le 27 39 78,
    .and32 28 24 27,
    .bit .ge 31 40 76,
    .and32 32 28 31,
    .bit .le 35 40 78,
    .and32 36 32 35,
    .bit .ge 39 41 84,
    .and32 40 36 39,
    .immF 82 4846369599423283200,
    .bit .le 43 41 82,
    .and32 44 40 43,
    .bit .ge 47 42 84,
    .and32 48 44 47,
    .immF 86 4981134201117475473,
    .bit .le 51 42 86,
    .and32 52 48 51,
    .immF 88 0,
    .bit .ge 55 43 88,
    .and32 56 52 55,
    .immF 90 4607182418800017407,
    .bit .le 59 43 90,
    .and32 60 56 59,
    .immF 92 13650858631089744401,
    .bit .ge 63 64 92,
    .and32 64 60 63,
    .immF 94 4427486594234968593,
    .bit .le 67 64 94,
    .and32 68 64 67,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 145 1,
    .imm32 143 0,
    .movF 295 306,
    .movF 296 305,
    .movF 297 304,
    .movF 298 303,
    .movF 299 302,
    .movF 300 301], .next⟩,
  ⟨some 3, true, [
    .and32 74 145 68,
    .bin .sub 95 300 297,
    .bin .sub 98 299 296,
    .bin .sub 101 298 295,
    .bin .mul 104 95 95,
    .bin .mul 107 98 98,
    .bin .add 110 104 107,
    .bin .mul 113 101 101,
    .bin .add 116 110 113,
    .bin .mul 119 41 116,
    .bin .mul 122 119 44,
    .immF 127 4607182418800017408,
    .bin .add 125 122 127,
    .bin .mul 128 125 125,
    .una .rcp 131 128,
    .immF 138 4611686018427387904,
    .bin .mul 133 138 131,
    .bin .add 136 122 138,
    .bin .mul 139 122 136,
    .una .sqrt 142 139,
    .bin .mul 144 39 101,
    .bin .mul 147 40 98,
    .bin .sub 150 144 147,
    .bin .mul 153 142 150,
    .bin .sub 156 153 95,
    .bin .mul 159 133 156,
    .bin .mul 162 159 46,
    .bin .add 301 300 162,
    .bin .mul 168 40 95,
    .bin .mul 171 38 101,
    .bin .sub 174 168 171,
    .bin .mul 177 142 174,
    .bin .sub 180 177 98,
    .bin .mul 183 133 180,
    .bin .mul 186 46 183,
    .bin .add 302 299 186,
    .bin .mul 192 38 98,
    .bin .mul 195 39 95,
    .bin .sub 198 192 195,
    .bin .mul 201 142 198,
    .bin .sub 204 201 101,
    .bin .mul 207 133 204,
    .bin .mul 210 46 207,
    .bin .add 303 298 210,
    .bin .mul 216 43 159,
    .bin .sub 304 297 216,
    .bin .mul 222 43 183,
    .bin .sub 305 296 222,
    .bin .mul 228 43 207,
    .bin .sub 306 295 228,
    .una .sqrt 234 116,
    .bin .mul 236 38 95,
    .bin .mul 239 39 98,
    .bin .add 242 236 239,
    .bin .mul 245 40 101,
    .bin .add 248 242 245,
    .immF 253 4427486594234968593,
    .bin .mul 251 234 253,
    .una .abs 254 248,
    .bin .sub 256 251 254,
    .immF 280 13935002356576944128,
    .bit .ge 77 300 280,
    .and32 78 74 77,
    .immF 286 4711630319722168320,
    .bit .le 81 300 286,
    .and32 82 78 81,
    .bit .ge 85 299 280,
    .and32 86 82 85,
    .bit .le 89 299 286,
    .and32 90 86 89,
    .bit .ge 93 298 280,
    .and32 94 90 93,
    .bit .le 97 298 286,
    .and32 98 94 97,
    .bit .ge 101 297 280,
    .and32 102 98 101,
    .bit .le 105 297 286,
    .and32 106 102 105,
    .bit .ge 109 296 280,
    .and32 110 106 109,
    .bit .le 113 296 286,
    .and32 114 110 113,
    .bit .ge 117 295 280,
    .and32 118 114 117,
    .bit .le 121 295 286,
    .and32 122 118 121,
    .immF 284 4562254508917369340,
    .bit .ge 125 234 284,
    .and32 126 122 125,
    .bit .le 129 234 286,
    .and32 130 126 129,
    .immF 288 0,
    .bit .ge 133 256 288,
    .and32 145 130 133,
    .add32 143 143 1,
    .setpR .lt 3 143 8,
    .movF 295 306,
    .movF 296 305,
    .movF 297 304,
    .movF 298 303,
    .movF 299 302,
    .movF 300 301], .bra 3 3⟩,
  ⟨some 4, false, [
    .cvta 25 3,
    .madw 27 1 48 25,
    .cvta 29 4,
    .madw 31 1 4 29,
    .stF 27 0 301,
    .stF 27 8 302,
    .stF 27 16 303,
    .stF 27 24 304,
    .stF 27 32 305,
    .stF 27 40 306,
    .st32 31 0 145], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[6, 7, 8, 9, 10, 11, 21, 23, 26, 38, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 85],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 0, 0, 6, 7, 8, 9, 10, 11, 21, 0, 38, 72, 73, 74, 75, 76, 77, 0, 12, 0, 0, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 0, 19, 0, 20, 0, 0, 21, 0, 0, 22, 0, 0, 23, 0, 0, 26, 0, 0, 27, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 0, 24, 25, 27, 0, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 70, 80, 81, 82, 83, 84, 0, 86, 87, 88, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 0, 24, 0, 25, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(300, (.val 0)), (297, (.val 3)), (299, (.val 1)), (296, (.val 4)), (298, (.val 2)), (295, (.val 5)), (41, (.val 9)), (44, (.val 21)), (39, (.val 7)), (40, (.val 8)), (46, (.val 38)), (38, (.val 6)), (43, (.val 11))], [(145, (.flg true 0)), (68, (.flg false 218099712)), (143, (.ctr 0)), (8, .TT), (1, .env)], [(3, .xO, 0), (4, .flag, 0)]⟩,
  ⟨[(301, (.val 0)), (302, (.val 1)), (303, (.val 2)), (304, (.val 3)), (305, (.val 4)), (306, (.val 5))], [(1, .env), (145, (.flg true 0))], [(3, .xO, 0), (4, .flag, 0)]⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (136719, 45), (136719, 45), (786433, 71), (786433, 71), (625001, 46)]

theorem core0 (s0 s3 u5 x23 x37 x38 x39 x40 x57 x58 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = (x23 - u5))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s0 + x39))
    (ex57 : x57 = (u5 * x37))
    (ex58 : x58 = (s3 - x57))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u5))
    (ey2 : y2 = (x40 * u5))
    (ey3 : y3 = (x58 * y1))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s0 * u5))
    (ey6 : y6 = (s3 * y1))
    (ey7 : y7 = (y5 + y6))
    : y4 = y7 := by
  have h40 : x38 = 1 - u5 := by linear_combination ex38 + ex23
  have h46 : y1 = 1 - u5 := by linear_combination ey1 + ey0
  have h51 : x40 = s0 + x37*x38 := by linear_combination ex40 + ex39
  have h52 : y2 = s0*u5 + u5*x37*x38 := by linear_combination ey2 + (u5)*h51
  have h53 : x58 = s3 - u5*x37 := by linear_combination ex58 - ex57
  have h54 : y1 = x38 := by linear_combination h46 - h40
  have h55 : y3 = s3*x38 - u5*x37*x38 := by linear_combination ey3 + (y1)*h53 + (s3 - u5*x37)*h54
  have h56 : y4 = s0*u5 + s3*x38 := by linear_combination ey4 + h52 + h55
  have h57 : y6 = s3*x38 := by linear_combination ey6 + (s3)*h54
  have h58 : y7 = s0*u5 + s3*x38 := by linear_combination ey7 + ey5 + h57
  have h59 : y4 = y7 := by linear_combination h56 - h58
  exact h59

/-- momentum x -/
def Fact0 (s u n : Nat → ℝ) : Prop := (((n 0) * (u 5)) + ((n 3) * ((1:ℝ) - (u 5)))) = (((s 0) * (u 5)) + ((s 3) * ((1:ℝ) - (u 5))))

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.input wf s u 5 11 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl)]
  exact core0 (g.valR s u 0) (g.valR s u 3) (g.valR s u 11) (g.valR s u 23) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 57) (g.valR s u 58) (1:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 11 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 26 38 (.bin .sub 23 11) rfl rfl) (Graph.row wf s u 27 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 28 40 (.bin .add 0 39) rfl rfl) (Graph.row wf s u 45 57 (.bin .mul 11 37) rfl rfl) (Graph.row wf s u 46 58 (.bin .sub 3 57) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core1 (s1 s4 u5 x23 x38 x46 x47 x48 x59 x60 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = (x23 - u5))
    (ex47 : x47 = (x38 * x46))
    (ex48 : x48 = (s1 + x47))
    (ex59 : x59 = (u5 * x46))
    (ex60 : x60 = (s4 - x59))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u5))
    (ey2 : y2 = (x48 * u5))
    (ey3 : y3 = (x60 * y1))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s1 * u5))
    (ey6 : y6 = (s4 * y1))
    (ey7 : y7 = (y5 + y6))
    : y4 = y7 := by
  have h22 : x38 = 1 - u5 := by linear_combination ex38 + ex23
  have h46 : y1 = 1 - u5 := by linear_combination ey1 + ey0
  have h51 : x48 = s1 + x38*x46 := by linear_combination ex48 + ex47
  have h52 : y2 = s1*u5 + u5*x38*x46 := by linear_combination ey2 + (u5)*h51
  have h53 : x60 = s4 - u5*x46 := by linear_combination ex60 - ex59
  have h54 : y1 = x38 := by linear_combination h46 - h22
  have h55 : y3 = s4*x38 - u5*x38*x46 := by linear_combination ey3 + (y1)*h53 + (s4 - u5*x46)*h54
  have h56 : y4 = s1*u5 + s4*x38 := by linear_combination ey4 + h52 + h55
  have h57 : y6 = s4*x38 := by linear_combination ey6 + (s4)*h54
  have h58 : y7 = s1*u5 + s4*x38 := by linear_combination ey7 + ey5 + h57
  have h59 : y4 = y7 := by linear_combination h56 - h58
  exact h59

/-- momentum y -/
def Fact1 (s u n : Nat → ℝ) : Prop := (((n 1) * (u 5)) + ((n 4) * ((1:ℝ) - (u 5)))) = (((s 1) * (u 5)) + ((s 4) * ((1:ℝ) - (u 5))))

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.input wf s u 5 11 rfl rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 4 rfl)]
  exact core1 (g.valR s u 1) (g.valR s u 4) (g.valR s u 11) (g.valR s u 23) (g.valR s u 38) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 59) (g.valR s u 60) (1:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 11 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 26 38 (.bin .sub 23 11) rfl rfl) (Graph.row wf s u 35 47 (.bin .mul 38 46) rfl rfl) (Graph.row wf s u 36 48 (.bin .add 1 47) rfl rfl) (Graph.row wf s u 47 59 (.bin .mul 11 46) rfl rfl) (Graph.row wf s u 48 60 (.bin .sub 4 59) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core2 (s2 s5 u5 x23 x38 x54 x55 x56 x61 x62 y0 y1 y2 y3 y4 y5 y6 y7 : ℝ)
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex38 : x38 = (x23 - u5))
    (ex55 : x55 = (x38 * x54))
    (ex56 : x56 = (s2 + x55))
    (ex61 : x61 = (u5 * x54))
    (ex62 : x62 = (s5 - x61))
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u5))
    (ey2 : y2 = (x56 * u5))
    (ey3 : y3 = (x62 * y1))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (s2 * u5))
    (ey6 : y6 = (s5 * y1))
    (ey7 : y7 = (y5 + y6))
    : y4 = y7 := by
  have h22 : x38 = 1 - u5 := by linear_combination ex38 + ex23
  have h46 : y1 = 1 - u5 := by linear_combination ey1 + ey0
  have h51 : x56 = s2 + x38*x54 := by linear_combination ex56 + ex55
  have h52 : y2 = s2*u5 + u5*x38*x54 := by linear_combination ey2 + (u5)*h51
  have h53 : x62 = s5 - u5*x54 := by linear_combination ex62 - ex61
  have h54 : y1 = x38 := by linear_combination h46 - h22
  have h55 : y3 = s5*x38 - u5*x38*x54 := by linear_combination ey3 + (y1)*h53 + (s5 - u5*x54)*h54
  have h56 : y4 = s2*u5 + s5*x38 := by linear_combination ey4 + h52 + h55
  have h57 : y6 = s5*x38 := by linear_combination ey6 + (s5)*h54
  have h58 : y7 = s2*u5 + s5*x38 := by linear_combination ey7 + ey5 + h57
  have h59 : y4 = y7 := by linear_combination h56 - h58
  exact h59

/-- momentum z -/
def Fact2 (s u n : Nat → ℝ) : Prop := (((n 2) * (u 5)) + ((n 5) * ((1:ℝ) - (u 5)))) = (((s 2) * (u 5)) + ((s 5) * ((1:ℝ) - (u 5))))

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.input wf s u 5 11 rfl rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 5 rfl)]
  exact core2 (g.valR s u 2) (g.valR s u 5) (g.valR s u 11) (g.valR s u 23) (g.valR s u 38) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 61) (g.valR s u 62) (1:ℝ) _ _ _ _ _ _ _ (Graph.row wf s u 11 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 26 38 (.bin .sub 23 11) rfl rfl) (Graph.row wf s u 43 55 (.bin .mul 38 54) rfl rfl) (Graph.row wf s u 44 56 (.bin .add 2 55) rfl rfl) (Graph.row wf s u 49 61 (.bin .mul 11 54) rfl rfl) (Graph.row wf s u 50 62 (.bin .sub 5 61) rfl rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl

theorem core3 (s0 s1 s2 s3 s4 s5 u0 u1 u2 u3 u4 u5 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 : ℝ)
    (ex12 : x12 = (s0 - s3))
    (ex13 : x13 = (s1 - s4))
    (ex14 : x14 = (s2 - s5))
    (ex15 : x15 = (x12 * x12))
    (ex16 : x16 = (x13 * x13))
    (ex17 : x17 = (x15 + x16))
    (ex18 : x18 = (x14 * x14))
    (ex19 : x19 = (x17 + x18))
    (ex20 : x20 = (u3 * x19))
    (ex21 : x21 = u4⁻¹)
    (ex22 : x22 = (x20 * x21))
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (x24 * x24))
    (ex26 : x26 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = x25⁻¹)
    (ex28 : x28 = (x26 * x27))
    (ex29 : x29 = (x22 + x26))
    (ex30 : x30 = (x22 * x29))
    (ex31 : x31 = √x30)
    (ex32 : x32 = (u1 * x14))
    (ex33 : x33 = (u2 * x13))
    (ex34 : x34 = (x32 - x33))
    (ex35 : x35 = (x31 * x34))
    (ex36 : x36 = (x35 - x12))
    (ex37 : x37 = (x28 * x36))
    (ex38 : x38 = (x23 - u5))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s0 + x39))
    (ex41 : x41 = (u2 * x12))
    (ex42 : x42 = (u0 * x14))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x31 * x43))
    (ex45 : x45 = (x44 - x13))
    (ex46 : x46 = (x28 * x45))
    (ex47 : x47 = (x38 * x46))
    (ex48 : x48 = (s1 + x47))
    (ex49 : x49 = (u0 * x13))
    (ex50 : x50 = (u1 * x12))
    (ex51 : x51 = (x49 - x50))
    (ex52 : x52 = (x31 * x51))
    (ex53 : x53 = (x52 - x14))
    (ex54 : x54 = (x28 * x53))
    (ex55 : x55 = (x38 * x54))
    (ex56 : x56 = (s2 + x55))
    (ex57 : x57 = (u5 * x37))
    (ex58 : x58 = (s3 - x57))
    (ex59 : x59 = (u5 * x46))
    (ex60 : x60 = (s4 - x59))
    (ex61 : x61 = (u5 * x54))
    (ex62 : x62 = (s5 - x61))
    (g18 : x23 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g20 : x23 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x40 - x58))
    (ey1 : y1 = (x48 - x60))
    (ey2 : y2 = (x56 - x62))
    (ey3 : y3 = (y0 * y0))
    (ey4 : y4 = (y1 * y1))
    (ey5 : y5 = (y3 + y4))
    (ey6 : y6 = (y2 * y2))
    (ey7 : y7 = (y5 + y6))
    (ey8 : y8 = (s0 - s3))
    (ey9 : y9 = (s1 - s4))
    (ey10 : y10 = (s2 - s5))
    (ey11 : y11 = (y8 * y8))
    (ey12 : y12 = (y9 * y9))
    (ey13 : y13 = (y11 + y12))
    (ey14 : y14 = (y10 * y10))
    (ey15 : y15 = (y13 + y14))
    (ey16 : y16 = (u3 * y15))
    (ey17 : y17 = u4⁻¹)
    (ey18 : y18 = (y16 * y17))
    (ey19 : y19 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (y20 * y20))
    (ey22 : y22 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey23 : y23 = (y18 + y22))
    (ey24 : y24 = (u0 * y8))
    (ey25 : y25 = (u1 * y9))
    (ey26 : y26 = (y24 + y25))
    (ey27 : y27 = (u2 * y10))
    (ey28 : y28 = (y26 + y27))
    (ey29 : y29 = (u0 * u0))
    (ey30 : y30 = (u1 * u1))
    (ey31 : y31 = (y29 + y30))
    (ey32 : y32 = (u2 * u2))
    (ey33 : y33 = (y31 + y32))
    (ey34 : y34 = (y20 * y21))
    (ey35 : y35 = (y20 * y34))
    (ey36 : y36 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey37 : y37 = y35⁻¹)
    (ey38 : y38 = (y36 * y37))
    (ey39 : y39 = (y18 * y38))
    (ey40 : y40 = (y23 * y39))
    (ey41 : y41 = (y33 - y19))
    (ey42 : y42 = (y15 * y41))
    (ey43 : y43 = (y28 * y28))
    (ey44 : y44 = (y42 - y43))
    (ey45 : y45 = (y40 * y44))
    (ey46 : y46 = (y15 + y45))
    : y7 = y46 := by
  have h18 : (0:ℝ) ≤ -1 + u3 := by linear_combination g18 - ex23
  have h20 : (0:ℝ) ≤ -1 + u4 := by linear_combination g20 - ex23
  have h33 : x28 = 2*x27 := by linear_combination ex28 + (x27)*ex26
  have h42 : x38 = 1 - u5 := by linear_combination ex38 + ex23
  have h79 : y31 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey31 + ey29 + ey30
  have h80 : y33 = u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey33 + h79 + ey32
  have h87 : y17 = x21 := ey17.trans ((congrArg Inv.inv (rfl : u4 = u4)).trans ex21.symm)
  have h93 : y38 = 4*y37 := by linear_combination ey38 + (y37)*ey36
  have h97 : y41 = -1 + u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey41 + h80 - ey19
  have h103 : x24 = 1 + x22 := by linear_combination ex24 + ex23
  have h104 : x25 = 1 + 2*x22 + x22^(2:ℕ) := by linear_combination ex25 + (x24)*h103 + (1 + x22)*h103
  have h105 : x29 = 2 + x22 := by linear_combination ex29 + ex26
  have h106 : x30 = 2*x22 + x22^(2:ℕ) := by linear_combination ex30 + (x22)*h105
  have h107 : y8 = x12 := by linear_combination ey8 - ex12
  have h108 : y11 = x12^(2:ℕ) := by linear_combination ey11 + (y8)*h107 + (x12)*h107
  have h109 : y11 = x15 := by linear_combination h108 - ex15
  have h110 : y9 = x13 := by linear_combination ey9 - ex13
  have h111 : y12 = x13^(2:ℕ) := by linear_combination ey12 + (y9)*h110 + (x13)*h110
  have h112 : y12 = x16 := by linear_combination h111 - ex16
  have h113 : y13 = x15 + x16 := by linear_combination ey13 + h109 + h112
  have h114 : y13 = x17 := by linear_combination h113 - ex17
  have h115 : y10 = x14 := by linear_combination ey10 - ex14
  have h116 : y14 = x14^(2:ℕ) := by linear_combination ey14 + (y10)*h115 + (x14)*h115
  have h117 : y14 = x18 := by linear_combination h116 - ex18
  have h118 : y15 = x17 + x18 := by linear_combination ey15 + h114 + h117
  have h119 : y15 = x19 := by linear_combination h118 - ex19
  have h120 : y16 = u3*x19 := by linear_combination ey16 + (u3)*h119
  have h121 : y16 = x20 := by linear_combination h120 - ex20
  have h122 : y18 = x20*x21 := by linear_combination ey18 + (y17)*h121 + (x20)*h87
  have h123 : y18 = x22 := by linear_combination h122 - ex22
  have h124 : y20 = 1 + x22 := by linear_combination ey20 + h123 + ey19
  have h125 : y21 = 1 + 2*x22 + x22^(2:ℕ) := by linear_combination ey21 + (y20)*h124 + (1 + x22)*h124
  have h126 : y23 = 2 + x22 := by linear_combination ey23 + h123 + ey22
  have h127 : y34 = 1 + 3*x22 + 3*x22^(2:ℕ) + x22^(3:ℕ) := by linear_combination ey34 + (y21)*h124 + (1 + x22)*h125
  have h128 : y35 = 1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ) := by linear_combination ey35 + (y34)*h124 + (1 + x22)*h127
  have h129 : y39 = 4*x22*y37 := by linear_combination ey39 + (y38)*h123 + (x22)*h93
  have h130 : y40 = 8*x22*y37 + 4*x22^(2:ℕ)*y37 := by linear_combination ey40 + (y39)*h126 + (2 + x22)*h129
  have h133 : s0 = s3 + x12 := by linear_combination -ex12
  have h134 : x34 = u1*x14 - u2*x13 := by linear_combination ex34 + ex32 - ex33
  have h135 : x35 = u1*x14*x31 - u2*x13*x31 := by linear_combination ex35 + (x31)*h134
  have h136 : x36 = u1*x14*x31 - u2*x13*x31 - x12 := by linear_combination ex36 + h135
  have h137 : x37 = 2*u1*x14*x27*x31 - 2*u2*x13*x27*x31 - 2*x12*x27 := by linear_combination ex37 + (x36)*h33 + (2*x27)*h136
  have h138 : x39 = -2*u1*u5*x14*x27*x31 + 2*u1*x14*x27*x31 + 2*u2*u5*x13*x27*x31 - 2*u2*x13*x27*x31 + 2*u5*x12*x27 - 2*x12*x27 := by linear_combination ex39 + (x38)*h137 + (2*u1*x14*x27*x31 - 2*u2*x13*x27*x31 - 2*x12*x27)*h42
  have h139 : x40 = s3 - 2*u1*u5*x14*x27*x31 + 2*u1*x14*x27*x31 + 2*u2*u5*x13*x27*x31 - 2*u2*x13*x27*x31 + 2*u5*x12*x27 + x12 - 2*x12*x27 := by linear_combination ex40 + h133 + h138
  have h140 : x57 = 2*u1*u5*x14*x27*x31 - 2*u2*u5*x13*x27*x31 - 2*u5*x12*x27 := by linear_combination ex57 + (u5)*h137
  have h141 : x58 = s3 - 2*u1*u5*x14*x27*x31 + 2*u2*u5*x13*x27*x31 + 2*u5*x12*x27 := by linear_combination ex58 - h140
  have h142 : y0 = 2*u1*x14*x27*x31 - 2*u2*x13*x27*x31 + x12 - 2*x12*x27 := by linear_combination ey0 + h139 - h141
  have h143 : y3 = -8*u1*u2*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1*x12*x14*x27*x31 - 8*u1*x12*x14*x27^(2:ℕ)*x31 + 4*u1^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u2*x12*x13*x27*x31 + 8*u2*x12*x13*x27^(2:ℕ)*x31 + 4*u2^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + x12^(2:ℕ) - 4*x12^(2:ℕ)*x27 + 4*x12^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey3 + (y0)*h142 + (2*u1*x14*x27*x31 - 2*u2*x13*x27*x31 + x12 - 2*x12*x27)*h142
  have h144 : s1 = s4 + x13 := by linear_combination -ex13
  have h145 : x43 = -u0*x14 + u2*x12 := by linear_combination ex43 + ex41 - ex42
  have h146 : x44 = -u0*x14*x31 + u2*x12*x31 := by linear_combination ex44 + (x31)*h145
  have h147 : x45 = -u0*x14*x31 + u2*x12*x31 - x13 := by linear_combination ex45 + h146
  have h148 : x46 = -2*u0*x14*x27*x31 + 2*u2*x12*x27*x31 - 2*x13*x27 := by linear_combination ex46 + (x45)*h33 + (2*x27)*h147
  have h149 : x47 = 2*u0*u5*x14*x27*x31 - 2*u0*x14*x27*x31 - 2*u2*u5*x12*x27*x31 + 2*u2*x12*x27*x31 + 2*u5*x13*x27 - 2*x13*x27 := by linear_combination ex47 + (x46)*h42 + (1 - u5)*h148
  have h150 : x48 = s4 + 2*u0*u5*x14*x27*x31 - 2*u0*x14*x27*x31 - 2*u2*u5*x12*x27*x31 + 2*u2*x12*x27*x31 + 2*u5*x13*x27 + x13 - 2*x13*x27 := by linear_combination ex48 + h144 + h149
  have h151 : x59 = -2*u0*u5*x14*x27*x31 + 2*u2*u5*x12*x27*x31 - 2*u5*x13*x27 := by linear_combination ex59 + (u5)*h148
  have h152 : x60 = s4 + 2*u0*u5*x14*x27*x31 - 2*u2*u5*x12*x27*x31 + 2*u5*x13*x27 := by linear_combination ex60 - h151
  have h153 : y1 = -2*u0*x14*x27*x31 + 2*u2*x12*x27*x31 + x13 - 2*x13*x27 := by linear_combination ey1 + h150 - h152
  have h154 : y4 = -8*u0*u2*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 4*u0*x13*x14*x27*x31 + 8*u0*x13*x14*x27^(2:ℕ)*x31 + 4*u0^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2*x12*x13*x27*x31 - 8*u2*x12*x13*x27^(2:ℕ)*x31 + 4*u2^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + x13^(2:ℕ) - 4*x13^(2:ℕ)*x27 + 4*x13^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey4 + (y1)*h153 + (-2*u0*x14*x27*x31 + 2*u2*x12*x27*x31 + x13 - 2*x13*x27)*h153
  have h155 : y5 = -8*u0*u2*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 4*u0*x13*x14*x27*x31 + 8*u0*x13*x14*x27^(2:ℕ)*x31 + 4*u0^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1*x12*x14*x27*x31 - 8*u1*x12*x14*x27^(2:ℕ)*x31 + 4*u1^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + x12^(2:ℕ) - 4*x12^(2:ℕ)*x27 + 4*x12^(2:ℕ)*x27^(2:ℕ) + x13^(2:ℕ) - 4*x13^(2:ℕ)*x27 + 4*x13^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey5 + h143 + h154
  have h156 : s2 = s5 + x14 := by linear_combination -ex14
  have h157 : x51 = u0*x13 - u1*x12 := by linear_combination ex51 + ex49 - ex50
  have h158 : x52 = u0*x13*x31 - u1*x12*x31 := by linear_combination ex52 + (x31)*h157
  have h159 : x53 = u0*x13*x31 - u1*x12*x31 - x14 := by linear_combination ex53 + h158
  have h160 : x54 = 2*u0*x13*x27*x31 - 2*u1*x12*x27*x31 - 2*x14*x27 := by linear_combination ex54 + (x53)*h33 + (2*x27)*h159
  have h161 : x55 = -2*u0*u5*x13*x27*x31 + 2*u0*x13*x27*x31 + 2*u1*u5*x12*x27*x31 - 2*u1*x12*x27*x31 + 2*u5*x14*x27 - 2*x14*x27 := by linear_combination ex55 + (x54)*h42 + (1 - u5)*h160
  have h162 : x56 = s5 - 2*u0*u5*x13*x27*x31 + 2*u0*x13*x27*x31 + 2*u1*u5*x12*x27*x31 - 2*u1*x12*x27*x31 + 2*u5*x14*x27 + x14 - 2*x14*x27 := by linear_combination ex56 + h156 + h161
  have h163 : x61 = 2*u0*u5*x13*x27*x31 - 2*u1*u5*x12*x27*x31 - 2*u5*x14*x27 := by linear_combination ex61 + (u5)*h160
  have h164 : x62 = s5 - 2*u0*u5*x13*x27*x31 + 2*u1*u5*x12*x27*x31 + 2*u5*x14*x27 := by linear_combination ex62 - h163
  have h165 : y2 = 2*u0*x13*x27*x31 - 2*u1*x12*x27*x31 + x14 - 2*x14*x27 := by linear_combination ey2 + h162 - h164
  have h166 : y6 = -8*u0*u1*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0*x13*x14*x27*x31 - 8*u0*x13*x14*x27^(2:ℕ)*x31 + 4*u0^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u1*x12*x14*x27*x31 + 8*u1*x12*x14*x27^(2:ℕ)*x31 + 4*u1^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + x14^(2:ℕ) - 4*x14^(2:ℕ)*x27 + 4*x14^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey6 + (y2)*h165 + (2*u0*x13*x27*x31 - 2*u1*x12*x27*x31 + x14 - 2*x14*x27)*h165
  have h167 : y7 = -8*u0*u1*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + x12^(2:ℕ) - 4*x12^(2:ℕ)*x27 + 4*x12^(2:ℕ)*x27^(2:ℕ) + x13^(2:ℕ) - 4*x13^(2:ℕ)*x27 + 4*x13^(2:ℕ)*x27^(2:ℕ) + x14^(2:ℕ) - 4*x14^(2:ℕ)*x27 + 4*x14^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey7 + h155 + h166
  have h168 : y13 = x12^(2:ℕ) + x13^(2:ℕ) := by linear_combination ey13 + h108 + h111
  have h169 : y15 = x12^(2:ℕ) + x13^(2:ℕ) + x14^(2:ℕ) := by linear_combination ey15 + h168 + h116
  have h170 : y42 = u0^(2:ℕ)*x12^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ) + u0^(2:ℕ)*x14^(2:ℕ) + u1^(2:ℕ)*x12^(2:ℕ) + u1^(2:ℕ)*x13^(2:ℕ) + u1^(2:ℕ)*x14^(2:ℕ) + u2^(2:ℕ)*x12^(2:ℕ) + u2^(2:ℕ)*x13^(2:ℕ) + u2^(2:ℕ)*x14^(2:ℕ) - x12^(2:ℕ) - x13^(2:ℕ) - x14^(2:ℕ) := by linear_combination ey42 + (y41)*h169 + (x12^(2:ℕ) + x13^(2:ℕ) + x14^(2:ℕ))*h97
  have h171 : y24 = u0*x12 := by linear_combination ey24 + (u0)*h107
  have h172 : y25 = u1*x13 := by linear_combination ey25 + (u1)*h110
  have h173 : y26 = u0*x12 + u1*x13 := by linear_combination ey26 + h171 + h172
  have h174 : y27 = u2*x14 := by linear_combination ey27 + (u2)*h115
  have h175 : y28 = u0*x12 + u1*x13 + u2*x14 := by linear_combination ey28 + h173 + h174
  have h176 : y43 = 2*u0*u1*x12*x13 + 2*u0*u2*x12*x14 + u0^(2:ℕ)*x12^(2:ℕ) + 2*u1*u2*x13*x14 + u1^(2:ℕ)*x13^(2:ℕ) + u2^(2:ℕ)*x14^(2:ℕ) := by linear_combination ey43 + (y28)*h175 + (u0*x12 + u1*x13 + u2*x14)*h175
  have h177 : y44 = -2*u0*u1*x12*x13 - 2*u0*u2*x12*x14 + u0^(2:ℕ)*x13^(2:ℕ) + u0^(2:ℕ)*x14^(2:ℕ) - 2*u1*u2*x13*x14 + u1^(2:ℕ)*x12^(2:ℕ) + u1^(2:ℕ)*x14^(2:ℕ) + u2^(2:ℕ)*x12^(2:ℕ) + u2^(2:ℕ)*x13^(2:ℕ) - x12^(2:ℕ) - x13^(2:ℕ) - x14^(2:ℕ) := by linear_combination ey44 + h170 - h176
  have h178 : y45 = -16*u0*u1*x12*x13*x22*y37 - 8*u0*u1*x12*x13*x22^(2:ℕ)*y37 - 16*u0*u2*x12*x14*x22*y37 - 8*u0*u2*x12*x14*x22^(2:ℕ)*y37 + 8*u0^(2:ℕ)*x13^(2:ℕ)*x22*y37 + 4*u0^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y37 + 8*u0^(2:ℕ)*x14^(2:ℕ)*x22*y37 + 4*u0^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y37 - 16*u1*u2*x13*x14*x22*y37 - 8*u1*u2*x13*x14*x22^(2:ℕ)*y37 + 8*u1^(2:ℕ)*x12^(2:ℕ)*x22*y37 + 4*u1^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y37 + 8*u1^(2:ℕ)*x14^(2:ℕ)*x22*y37 + 4*u1^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y37 + 8*u2^(2:ℕ)*x12^(2:ℕ)*x22*y37 + 4*u2^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y37 + 8*u2^(2:ℕ)*x13^(2:ℕ)*x22*y37 + 4*u2^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y37 - 8*x12^(2:ℕ)*x22*y37 - 4*x12^(2:ℕ)*x22^(2:ℕ)*y37 - 8*x13^(2:ℕ)*x22*y37 - 4*x13^(2:ℕ)*x22^(2:ℕ)*y37 - 8*x14^(2:ℕ)*x22*y37 - 4*x14^(2:ℕ)*x22^(2:ℕ)*y37 := by linear_combination ey45 + (y44)*h130 + (8*x22*y37 + 4*x22^(2:ℕ)*y37)*h177
  have h179 : y46 = -16*u0*u1*x12*x13*x22*y37 - 8*u0*u1*x12*x13*x22^(2:ℕ)*y37 - 16*u0*u2*x12*x14*x22*y37 - 8*u0*u2*x12*x14*x22^(2:ℕ)*y37 + 8*u0^(2:ℕ)*x13^(2:ℕ)*x22*y37 + 4*u0^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y37 + 8*u0^(2:ℕ)*x14^(2:ℕ)*x22*y37 + 4*u0^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y37 - 16*u1*u2*x13*x14*x22*y37 - 8*u1*u2*x13*x14*x22^(2:ℕ)*y37 + 8*u1^(2:ℕ)*x12^(2:ℕ)*x22*y37 + 4*u1^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y37 + 8*u1^(2:ℕ)*x14^(2:ℕ)*x22*y37 + 4*u1^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y37 + 8*u2^(2:ℕ)*x12^(2:ℕ)*x22*y37 + 4*u2^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y37 + 8*u2^(2:ℕ)*x13^(2:ℕ)*x22*y37 + 4*u2^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y37 + x12^(2:ℕ) - 8*x12^(2:ℕ)*x22*y37 - 4*x12^(2:ℕ)*x22^(2:ℕ)*y37 + x13^(2:ℕ) - 8*x13^(2:ℕ)*x22*y37 - 4*x13^(2:ℕ)*x22^(2:ℕ)*y37 + x14^(2:ℕ) - 8*x14^(2:ℕ)*x22*y37 - 4*x14^(2:ℕ)*x22^(2:ℕ)*y37 := by linear_combination ey46 + h169 + h178
  have h180 : (0:ℝ) < u3 := by linear_combination h18
  have h181 : (0:ℝ) ≤ x15 := by linear_combination (mul_self_nonneg x12) - ex15
  have h184 : (0:ℝ) ≤ x16 := by linear_combination (mul_self_nonneg x13) - ex16
  have h186 : (0:ℝ) ≤ x17 := by linear_combination h181 + h184 - ex17
  have h187 : (0:ℝ) ≤ x18 := by linear_combination (mul_self_nonneg x14) - ex18
  have h189 : (0:ℝ) ≤ x19 := by linear_combination h186 + h187 - ex19
  have h190 : (0:ℝ) ≤ x20 := by linear_combination (mul_nonneg h180.le h189) - ex20
  have h191 : (0:ℝ) < u4 := by linear_combination h20
  have h192 : (0:ℝ) < x21 := rcp_pos ex21 h191
  have h193 : (0:ℝ) ≤ x22 := by linear_combination (mul_nonneg h190 h192.le) - ex22
  have h195 : (0:ℝ) < x26 := by linear_combination -ex26
  have h196 : (0:ℝ) < x29 := by linear_combination h193 + h195 - ex29
  have h197 : (0:ℝ) ≤ x30 := by linear_combination (mul_nonneg h193 h196.le) - ex30
  have h199 : x31^(2:ℕ) = 2*x22 + x22^(2:ℕ) := by linear_combination (sqrt_rel ex31 h197) + h106
  have h200 : (0:ℝ) < x23 := by linear_combination -ex23
  have h201 : (0:ℝ) < x24 := by linear_combination h193 + h200 - ex24
  have h202 : (0:ℝ) < x25 := by linear_combination (mul_pos h201 h201) - ex25
  have h203 : (0:ℝ) < 1 + 2*x22 + x22^(2:ℕ) := by linear_combination h202 + h104
  have h204 : (1 + 2*x22 + x22^(2:ℕ))*x27 = 1 := by linear_combination (rcp_rel ex27 h202.ne') + (-x27)*h104
  have h205 : (0:ℝ) ≤ y11 := by linear_combination (mul_self_nonneg y8) - ey11
  have h206 : (0:ℝ) ≤ y12 := by linear_combination (mul_self_nonneg y9) - ey12
  have h207 : (0:ℝ) ≤ y13 := by linear_combination h205 + h206 - ey13
  have h208 : (0:ℝ) ≤ y14 := by linear_combination (mul_self_nonneg y10) - ey14
  have h209 : (0:ℝ) ≤ y15 := by linear_combination h207 + h208 - ey15
  have h210 : (0:ℝ) ≤ y16 := by linear_combination (mul_nonneg h180.le h209) - ey16
  have h211 : (0:ℝ) < y17 := rcp_pos ey17 h191
  have h212 : (0:ℝ) ≤ y18 := by linear_combination (mul_nonneg h210 h211.le) - ey18
  have h213 : (0:ℝ) < y19 := by linear_combination -ey19
  have h214 : (0:ℝ) < y20 := by linear_combination h212 + h213 - ey20
  have h215 : (0:ℝ) < y21 := by linear_combination (mul_pos h214 h214) - ey21
  have h216 : (0:ℝ) < y34 := by linear_combination (mul_pos h214 h215) - ey34
  have h217 : (0:ℝ) < y35 := by linear_combination (mul_pos h214 h216) - ey35
  have h218 : (0:ℝ) < 1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ) := by linear_combination h217 + h128
  have h219 : (1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ))*y37 = 1 := by linear_combination (rcp_rel ey37 h217.ne') + (-y37)*h128
  have h220 : x22 - 2*x22*x27 + 2*x22*x27^(2:ℕ) + 1/2*x22^(2:ℕ) - 3*x22^(2:ℕ)*x27 + 3*x22^(2:ℕ)*x27^(2:ℕ) - 2*x22^(3:ℕ)*x27 + 2*x22^(3:ℕ)*x27^(2:ℕ) - 1/2*x22^(4:ℕ)*x27 + 1/2*x22^(4:ℕ)*x27^(2:ℕ) - 1/2*x27 + 1/2*x27^(2:ℕ) = 0 := zero_of_mul (pow_pos h203 2).ne' (by linear_combination ((-1/2 - 2*x22 - 3*x22^(2:ℕ) - 2*x22^(3:ℕ) - 1/2*x22^(4:ℕ))*(1 + 2*x22 + x22^(2:ℕ))^(1:ℕ)*(((1 + 2*x22 + x22^(2:ℕ))*x27)^(0:ℕ)) + (1/2 + 2*x22 + 3*x22^(2:ℕ) + 2*x22^(3:ℕ) + 1/2*x22^(4:ℕ))*(1 + 2*x22 + x22^(2:ℕ))^(0:ℕ)*(((1 + 2*x22 + x22^(2:ℕ))*x27)^(0:ℕ) + ((1 + 2*x22 + x22^(2:ℕ))*x27)^(1:ℕ)))*h204)
  have h221 : x22*y37 + 1/2*x22^(2:ℕ)*y37 - 1/2*x27 + 1/2*x27^(2:ℕ) = 0 := zero_of_mul (pow_pos h218 1).ne' (by linear_combination h220 + ((x22 + 1/2*x22^(2:ℕ))*(1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ))^(0:ℕ)*(((1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ))*y37)^(0:ℕ)))*h219)
  have h222 : x22 - x22*x27^(2:ℕ) + 1/2*x22^(2:ℕ) - 9/2*x22^(2:ℕ)*x27^(2:ℕ) - 8*x22^(3:ℕ)*x27^(2:ℕ) - 7*x22^(4:ℕ)*x27^(2:ℕ) - 3*x22^(5:ℕ)*x27^(2:ℕ) - 1/2*x22^(6:ℕ)*x27^(2:ℕ) = 0 := zero_of_mul (pow_pos h203 2).ne' (by linear_combination ((-x22 - 9/2*x22^(2:ℕ) - 8*x22^(3:ℕ) - 7*x22^(4:ℕ) - 3*x22^(5:ℕ) - 1/2*x22^(6:ℕ))*(1 + 2*x22 + x22^(2:ℕ))^(0:ℕ)*(((1 + 2*x22 + x22^(2:ℕ))*x27)^(0:ℕ) + ((1 + 2*x22 + x22^(2:ℕ))*x27)^(1:ℕ)))*h204)
  have h223 : x22 - 2*x22*x27^(2:ℕ)*x31^(2:ℕ) + 1/2*x22^(2:ℕ) - 3*x22^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 2*x22^(3:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 1/2*x22^(4:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 1/2*x27^(2:ℕ)*x31^(2:ℕ) = 0 := by linear_combination h222 + ((-2*x22*x27^(2:ℕ) - 3*x22^(2:ℕ)*x27^(2:ℕ) - 2*x22^(3:ℕ)*x27^(2:ℕ) - 1/2*x22^(4:ℕ)*x27^(2:ℕ) - 1/2*x27^(2:ℕ))*(x31^(0:ℕ)*(2*x22 + x22^(2:ℕ))^(0:ℕ)))*h199
  have h224 : x22*y37 + 1/2*x22^(2:ℕ)*y37 - 1/2*x27^(2:ℕ)*x31^(2:ℕ) = 0 := zero_of_mul (pow_pos h218 1).ne' (by linear_combination h223 + ((x22 + 1/2*x22^(2:ℕ))*(1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ))^(0:ℕ)*(((1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ))*y37)^(0:ℕ)))*h219)
  have h225 : 16*u0*u1*x12*x13*x22*y37 + 8*u0*u1*x12*x13*x22^(2:ℕ)*y37 - 8*u0*u1*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) + 16*u0*u2*x12*x14*x22*y37 + 8*u0*u2*x12*x14*x22^(2:ℕ)*y37 - 8*u0*u2*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0^(2:ℕ)*x13^(2:ℕ)*x22*y37 - 4*u0^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y37 + 4*u0^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0^(2:ℕ)*x14^(2:ℕ)*x22*y37 - 4*u0^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y37 + 4*u0^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 16*u1*u2*x13*x14*x22*y37 + 8*u1*u2*x13*x14*x22^(2:ℕ)*y37 - 8*u1*u2*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1^(2:ℕ)*x12^(2:ℕ)*x22*y37 - 4*u1^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y37 + 4*u1^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1^(2:ℕ)*x14^(2:ℕ)*x22*y37 - 4*u1^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y37 + 4*u1^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u2^(2:ℕ)*x12^(2:ℕ)*x22*y37 - 4*u2^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y37 + 4*u2^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u2^(2:ℕ)*x13^(2:ℕ)*x22*y37 - 4*u2^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y37 + 4*u2^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 8*x12^(2:ℕ)*x22*y37 + 4*x12^(2:ℕ)*x22^(2:ℕ)*y37 - 4*x12^(2:ℕ)*x27 + 4*x12^(2:ℕ)*x27^(2:ℕ) + 8*x13^(2:ℕ)*x22*y37 + 4*x13^(2:ℕ)*x22^(2:ℕ)*y37 - 4*x13^(2:ℕ)*x27 + 4*x13^(2:ℕ)*x27^(2:ℕ) + 8*x14^(2:ℕ)*x22*y37 + 4*x14^(2:ℕ)*x22^(2:ℕ)*y37 - 4*x14^(2:ℕ)*x27 + 4*x14^(2:ℕ)*x27^(2:ℕ) = 0 := by linear_combination (8*x12^(2:ℕ) + 8*x13^(2:ℕ) + 8*x14^(2:ℕ))*h221 + (16*u0*u1*x12*x13 + 16*u0*u2*x12*x14 - 8*u0^(2:ℕ)*x13^(2:ℕ) - 8*u0^(2:ℕ)*x14^(2:ℕ) + 16*u1*u2*x13*x14 - 8*u1^(2:ℕ)*x12^(2:ℕ) - 8*u1^(2:ℕ)*x14^(2:ℕ) - 8*u2^(2:ℕ)*x12^(2:ℕ) - 8*u2^(2:ℕ)*x13^(2:ℕ))*h224
  have h226 : y7 = y46 := by linear_combination h167 - h179 + h225
  exact h226

/-- excess speed -/
def Fact3 (s u n : Nat → ℝ) : Prop := (((((n 0) - (n 3)) * ((n 0) - (n 3))) + (((n 1) - (n 4)) * ((n 1) - (n 4)))) + (((n 2) - (n 5)) * ((n 2) - (n 5)))) = ((((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5)))) + ((((((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹) + (2:ℝ)) * ((((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹) * ((4:ℝ) * (((((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹) + (1:ℝ)) * (((((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹) + (1:ℝ)) * (((((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹) + (1:ℝ)) * ((((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹) + (1:ℝ)))))⁻¹))) * (((((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5)))) * (((((u 0) * (u 0)) + ((u 1) * (u 1))) + ((u 2) * (u 2))) - (1:ℝ))) - (((((u 0) * ((s 0) - (s 3))) + ((u 1) * ((s 1) - (s 4)))) + ((u 2) * ((s 2) - (s 5)))) * ((((u 0) * ((s 0) - (s 3))) + ((u 1) * ((s 1) - (s 4)))) + ((u 2) * ((s 2) - (s 5))))))))

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.input wf s u 0 6 rfl rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.input wf s u 2 8 rfl rfl)]
  exact core3 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (1:ℝ) _ _ (2:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ (4:ℝ) _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 12 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 1 13 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 2 14 (.bin .sub 2 5) rfl rfl) (Graph.row wf s u 3 15 (.bin .mul 12 12) rfl rfl) (Graph.row wf s u 4 16 (.bin .mul 13 13) rfl rfl) (Graph.row wf s u 5 17 (.bin .add 15 16) rfl rfl) (Graph.row wf s u 6 18 (.bin .mul 14 14) rfl rfl) (Graph.row wf s u 7 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 8 20 (.bin .mul 9 19) rfl rfl) (Graph.row wf s u 9 21 (.una .rcp 10) rfl rfl) (Graph.row wf s u 10 22 (.bin .mul 20 21) rfl rfl) (Graph.row wf s u 11 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 12 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 13 25 (.bin .mul 24 24) rfl rfl) (Graph.row wf s u 14 26 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 15 27 (.una .rcp 25) rfl rfl) (Graph.row wf s u 16 28 (.bin .mul 26 27) rfl rfl) (Graph.row wf s u 17 29 (.bin .add 22 26) rfl rfl) (Graph.row wf s u 18 30 (.bin .mul 22 29) rfl rfl) (Graph.row wf s u 19 31 (.una .sqrt 30) rfl rfl) (Graph.row wf s u 20 32 (.bin .mul 7 14) rfl rfl) (Graph.row wf s u 21 33 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 22 34 (.bin .sub 32 33) rfl rfl) (Graph.row wf s u 23 35 (.bin .mul 31 34) rfl rfl) (Graph.row wf s u 24 36 (.bin .sub 35 12) rfl rfl) (Graph.row wf s u 25 37 (.bin .mul 28 36) rfl rfl) (Graph.row wf s u 26 38 (.bin .sub 23 11) rfl rfl) (Graph.row wf s u 27 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 28 40 (.bin .add 0 39) rfl rfl) (Graph.row wf s u 29 41 (.bin .mul 8 12) rfl rfl) (Graph.row wf s u 30 42 (.bin .mul 6 14) rfl rfl) (Graph.row wf s u 31 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 32 44 (.bin .mul 31 43) rfl rfl) (Graph.row wf s u 33 45 (.bin .sub 44 13) rfl rfl) (Graph.row wf s u 34 46 (.bin .mul 28 45) rfl rfl) (Graph.row wf s u 35 47 (.bin .mul 38 46) rfl rfl) (Graph.row wf s u 36 48 (.bin .add 1 47) rfl rfl) (Graph.row wf s u 37 49 (.bin .mul 6 13) rfl rfl) (Graph.row wf s u 38 50 (.bin .mul 7 12) rfl rfl) (Graph.row wf s u 39 51 (.bin .sub 49 50) rfl rfl) (Graph.row wf s u 40 52 (.bin .mul 31 51) rfl rfl) (Graph.row wf s u 41 53 (.bin .sub 52 14) rfl rfl) (Graph.row wf s u 42 54 (.bin .mul 28 53) rfl rfl) (Graph.row wf s u 43 55 (.bin .mul 38 54) rfl rfl) (Graph.row wf s u 44 56 (.bin .add 2 55) rfl rfl) (Graph.row wf s u 45 57 (.bin .mul 11 37) rfl rfl) (Graph.row wf s u 46 58 (.bin .sub 3 57) rfl rfl) (Graph.row wf s u 47 59 (.bin .mul 11 46) rfl rfl) (Graph.row wf s u 48 60 (.bin .sub 4 59) rfl rfl) (Graph.row wf s u 49 61 (.bin .mul 11 54) rfl rfl) (Graph.row wf s u 50 62 (.bin .sub 5 61) rfl rfl) (h.get 18 ⟨.ge, 9, 23⟩ rfl) (h.get 20 ⟨.ge, 10, 23⟩ rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core4 (s0 s1 s2 s3 s4 s5 u0 u1 u2 u3 u4 u5 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 y56 y57 y58 y59 y60 y61 y62 y63 y64 y65 y66 y67 : ℝ)
    (ex12 : x12 = (s0 - s3))
    (ex13 : x13 = (s1 - s4))
    (ex14 : x14 = (s2 - s5))
    (ex15 : x15 = (x12 * x12))
    (ex16 : x16 = (x13 * x13))
    (ex17 : x17 = (x15 + x16))
    (ex18 : x18 = (x14 * x14))
    (ex19 : x19 = (x17 + x18))
    (ex20 : x20 = (u3 * x19))
    (ex21 : x21 = u4⁻¹)
    (ex22 : x22 = (x20 * x21))
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (x22 + x23))
    (ex25 : x25 = (x24 * x24))
    (ex26 : x26 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex27 : x27 = x25⁻¹)
    (ex28 : x28 = (x26 * x27))
    (ex29 : x29 = (x22 + x26))
    (ex30 : x30 = (x22 * x29))
    (ex31 : x31 = √x30)
    (ex32 : x32 = (u1 * x14))
    (ex33 : x33 = (u2 * x13))
    (ex34 : x34 = (x32 - x33))
    (ex35 : x35 = (x31 * x34))
    (ex36 : x36 = (x35 - x12))
    (ex37 : x37 = (x28 * x36))
    (ex38 : x38 = (x23 - u5))
    (ex39 : x39 = (x37 * x38))
    (ex40 : x40 = (s0 + x39))
    (ex41 : x41 = (u2 * x12))
    (ex42 : x42 = (u0 * x14))
    (ex43 : x43 = (x41 - x42))
    (ex44 : x44 = (x31 * x43))
    (ex45 : x45 = (x44 - x13))
    (ex46 : x46 = (x28 * x45))
    (ex47 : x47 = (x38 * x46))
    (ex48 : x48 = (s1 + x47))
    (ex49 : x49 = (u0 * x13))
    (ex50 : x50 = (u1 * x12))
    (ex51 : x51 = (x49 - x50))
    (ex52 : x52 = (x31 * x51))
    (ex53 : x53 = (x52 - x14))
    (ex54 : x54 = (x28 * x53))
    (ex55 : x55 = (x38 * x54))
    (ex56 : x56 = (s2 + x55))
    (ex57 : x57 = (u5 * x37))
    (ex58 : x58 = (s3 - x57))
    (ex59 : x59 = (u5 * x46))
    (ex60 : x60 = (s4 - x59))
    (ex61 : x61 = (u5 * x54))
    (ex62 : x62 = (s5 - x61))
    (g18 : x23 ≤ u3 + ((0:ℕ):ℝ)/2^0)
    (g20 : x23 ≤ u4 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (y0 - u5))
    (ey2 : y2 = (x40 * x40))
    (ey3 : y3 = (x48 * x48))
    (ey4 : y4 = (y2 + y3))
    (ey5 : y5 = (x56 * x56))
    (ey6 : y6 = (y4 + y5))
    (ey7 : y7 = (u5 * y6))
    (ey8 : y8 = (x58 * x58))
    (ey9 : y9 = (x60 * x60))
    (ey10 : y10 = (y8 + y9))
    (ey11 : y11 = (x62 * x62))
    (ey12 : y12 = (y10 + y11))
    (ey13 : y13 = (y1 * y12))
    (ey14 : y14 = (y7 + y13))
    (ey15 : y15 = (s0 - s3))
    (ey16 : y16 = (s1 - s4))
    (ey17 : y17 = (s2 - s5))
    (ey18 : y18 = (y15 * y15))
    (ey19 : y19 = (y16 * y16))
    (ey20 : y20 = (y18 + y19))
    (ey21 : y21 = (y17 * y17))
    (ey22 : y22 = (y20 + y21))
    (ey23 : y23 = (u3 * y22))
    (ey24 : y24 = u4⁻¹)
    (ey25 : y25 = (y23 * y24))
    (ey26 : y26 = (y0 + y25))
    (ey27 : y27 = (y26 * y26))
    (ey28 : y28 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey29 : y29 = (y25 + y28))
    (ey30 : y30 = (u0 * y15))
    (ey31 : y31 = (u1 * y16))
    (ey32 : y32 = (y30 + y31))
    (ey33 : y33 = (u2 * y17))
    (ey34 : y34 = (y32 + y33))
    (ey35 : y35 = (u0 * u0))
    (ey36 : y36 = (u1 * u1))
    (ey37 : y37 = (y35 + y36))
    (ey38 : y38 = (u2 * u2))
    (ey39 : y39 = (y37 + y38))
    (ey40 : y40 = (y26 * y27))
    (ey41 : y41 = (y26 * y40))
    (ey42 : y42 = ((4:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey43 : y43 = y41⁻¹)
    (ey44 : y44 = (y42 * y43))
    (ey45 : y45 = (y25 * y44))
    (ey46 : y46 = (y29 * y45))
    (ey47 : y47 = (y39 - y0))
    (ey48 : y48 = (y22 * y47))
    (ey49 : y49 = (y34 * y34))
    (ey50 : y50 = (y48 - y49))
    (ey51 : y51 = (y46 * y50))
    (ey52 : y52 = (s0 * s0))
    (ey53 : y53 = (s1 * s1))
    (ey54 : y54 = (y52 + y53))
    (ey55 : y55 = (s2 * s2))
    (ey56 : y56 = (y54 + y55))
    (ey57 : y57 = (u5 * y56))
    (ey58 : y58 = (s3 * s3))
    (ey59 : y59 = (s4 * s4))
    (ey60 : y60 = (y58 + y59))
    (ey61 : y61 = (s5 * s5))
    (ey62 : y62 = (y60 + y61))
    (ey63 : y63 = (y1 * y62))
    (ey64 : y64 = (y57 + y63))
    (ey65 : y65 = (u5 * y1))
    (ey66 : y66 = (y51 * y65))
    (ey67 : y67 = (y64 + y66))
    : y14 = y67 := by
  have h18 : (0:ℝ) ≤ -1 + u3 := by linear_combination g18 - ex23
  have h20 : (0:ℝ) ≤ -1 + u4 := by linear_combination g20 - ex23
  have h33 : x28 = 2*x27 := by linear_combination ex28 + (x27)*ex26
  have h42 : x38 = 1 - u5 := by linear_combination ex38 + ex23
  have h78 : y1 = 1 - u5 := by linear_combination ey1 + ey0
  have h85 : y37 = u0^(2:ℕ) + u1^(2:ℕ) := by linear_combination ey37 + ey35 + ey36
  have h86 : y39 = u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey39 + h85 + ey38
  have h93 : y24 = x21 := ey24.trans ((congrArg Inv.inv (rfl : u4 = u4)).trans ex21.symm)
  have h99 : y44 = 4*y43 := by linear_combination ey44 + (y43)*ey42
  have h103 : y47 = -1 + u0^(2:ℕ) + u1^(2:ℕ) + u2^(2:ℕ) := by linear_combination ey47 + h86 - ey0
  have h110 : y60 = s3^(2:ℕ) + s4^(2:ℕ) := by linear_combination ey60 + ey58 + ey59
  have h111 : y62 = s3^(2:ℕ) + s4^(2:ℕ) + s5^(2:ℕ) := by linear_combination ey62 + h110 + ey61
  have h112 : y63 = s3^(2:ℕ) - s3^(2:ℕ)*u5 + s4^(2:ℕ) - s4^(2:ℕ)*u5 + s5^(2:ℕ) - s5^(2:ℕ)*u5 := by linear_combination ey63 + (y62)*h78 + (1 - u5)*h111
  have h114 : y65 = u5 - u5^(2:ℕ) := by linear_combination ey65 + (u5)*h78
  have h118 : x24 = 1 + x22 := by linear_combination ex24 + ex23
  have h119 : x25 = 1 + 2*x22 + x22^(2:ℕ) := by linear_combination ex25 + (x24)*h118 + (1 + x22)*h118
  have h120 : x29 = 2 + x22 := by linear_combination ex29 + ex26
  have h121 : x30 = 2*x22 + x22^(2:ℕ) := by linear_combination ex30 + (x22)*h120
  have h122 : y15 = x12 := by linear_combination ey15 - ex12
  have h123 : y18 = x12^(2:ℕ) := by linear_combination ey18 + (y15)*h122 + (x12)*h122
  have h124 : y18 = x15 := by linear_combination h123 - ex15
  have h125 : y16 = x13 := by linear_combination ey16 - ex13
  have h126 : y19 = x13^(2:ℕ) := by linear_combination ey19 + (y16)*h125 + (x13)*h125
  have h127 : y19 = x16 := by linear_combination h126 - ex16
  have h128 : y20 = x15 + x16 := by linear_combination ey20 + h124 + h127
  have h129 : y20 = x17 := by linear_combination h128 - ex17
  have h130 : y17 = x14 := by linear_combination ey17 - ex14
  have h131 : y21 = x14^(2:ℕ) := by linear_combination ey21 + (y17)*h130 + (x14)*h130
  have h132 : y21 = x18 := by linear_combination h131 - ex18
  have h133 : y22 = x17 + x18 := by linear_combination ey22 + h129 + h132
  have h134 : y22 = x19 := by linear_combination h133 - ex19
  have h135 : y23 = u3*x19 := by linear_combination ey23 + (u3)*h134
  have h136 : y23 = x20 := by linear_combination h135 - ex20
  have h137 : y25 = x20*x21 := by linear_combination ey25 + (y24)*h136 + (x20)*h93
  have h138 : y25 = x22 := by linear_combination h137 - ex22
  have h139 : y26 = 1 + x22 := by linear_combination ey26 + ey0 + h138
  have h140 : y27 = 1 + 2*x22 + x22^(2:ℕ) := by linear_combination ey27 + (y26)*h139 + (1 + x22)*h139
  have h141 : y29 = 2 + x22 := by linear_combination ey29 + h138 + ey28
  have h142 : y40 = 1 + 3*x22 + 3*x22^(2:ℕ) + x22^(3:ℕ) := by linear_combination ey40 + (y27)*h139 + (1 + x22)*h140
  have h143 : y41 = 1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ) := by linear_combination ey41 + (y40)*h139 + (1 + x22)*h142
  have h144 : y45 = 4*x22*y43 := by linear_combination ey45 + (y44)*h138 + (x22)*h99
  have h145 : y46 = 8*x22*y43 + 4*x22^(2:ℕ)*y43 := by linear_combination ey46 + (y45)*h141 + (2 + x22)*h144
  have h149 : s0 = s3 + x12 := by linear_combination -ex12
  have h150 : x34 = u1*x14 - u2*x13 := by linear_combination ex34 + ex32 - ex33
  have h151 : x35 = u1*x14*x31 - u2*x13*x31 := by linear_combination ex35 + (x31)*h150
  have h152 : x36 = u1*x14*x31 - u2*x13*x31 - x12 := by linear_combination ex36 + h151
  have h153 : x37 = 2*u1*x14*x27*x31 - 2*u2*x13*x27*x31 - 2*x12*x27 := by linear_combination ex37 + (x36)*h33 + (2*x27)*h152
  have h154 : x39 = -2*u1*u5*x14*x27*x31 + 2*u1*x14*x27*x31 + 2*u2*u5*x13*x27*x31 - 2*u2*x13*x27*x31 + 2*u5*x12*x27 - 2*x12*x27 := by linear_combination ex39 + (x38)*h153 + (2*u1*x14*x27*x31 - 2*u2*x13*x27*x31 - 2*x12*x27)*h42
  have h155 : x40 = s3 - 2*u1*u5*x14*x27*x31 + 2*u1*x14*x27*x31 + 2*u2*u5*x13*x27*x31 - 2*u2*x13*x27*x31 + 2*u5*x12*x27 + x12 - 2*x12*x27 := by linear_combination ex40 + h149 + h154
  have h156 : y2 = -4*s3*u1*u5*x14*x27*x31 + 4*s3*u1*x14*x27*x31 + 4*s3*u2*u5*x13*x27*x31 - 4*s3*u2*x13*x27*x31 + 4*s3*u5*x12*x27 + 2*s3*x12 - 4*s3*x12*x27 + s3^(2:ℕ) + 16*u1*u2*u5*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 4*u1*u5*x12*x14*x27*x31 + 16*u1*u5*x12*x14*x27^(2:ℕ)*x31 - 8*u1*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31 + 4*u1*x12*x14*x27*x31 - 8*u1*x12*x14*x27^(2:ℕ)*x31 - 8*u1^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2*u5*x12*x13*x27*x31 - 16*u2*u5*x12*x13*x27^(2:ℕ)*x31 + 8*u2*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31 - 4*u2*x12*x13*x27*x31 + 8*u2*x12*x13*x27^(2:ℕ)*x31 - 8*u2^(2:ℕ)*u5*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u5*x12^(2:ℕ)*x27 - 8*u5*x12^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) + x12^(2:ℕ) - 4*x12^(2:ℕ)*x27 + 4*x12^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey2 + (x40)*h155 + (s3 - 2*u1*u5*x14*x27*x31 + 2*u1*x14*x27*x31 + 2*u2*u5*x13*x27*x31 - 2*u2*x13*x27*x31 + 2*u5*x12*x27 + x12 - 2*x12*x27)*h155
  have h157 : s1 = s4 + x13 := by linear_combination -ex13
  have h158 : x43 = -u0*x14 + u2*x12 := by linear_combination ex43 + ex41 - ex42
  have h159 : x44 = -u0*x14*x31 + u2*x12*x31 := by linear_combination ex44 + (x31)*h158
  have h160 : x45 = -u0*x14*x31 + u2*x12*x31 - x13 := by linear_combination ex45 + h159
  have h161 : x46 = -2*u0*x14*x27*x31 + 2*u2*x12*x27*x31 - 2*x13*x27 := by linear_combination ex46 + (x45)*h33 + (2*x27)*h160
  have h162 : x47 = 2*u0*u5*x14*x27*x31 - 2*u0*x14*x27*x31 - 2*u2*u5*x12*x27*x31 + 2*u2*x12*x27*x31 + 2*u5*x13*x27 - 2*x13*x27 := by linear_combination ex47 + (x46)*h42 + (1 - u5)*h161
  have h163 : x48 = s4 + 2*u0*u5*x14*x27*x31 - 2*u0*x14*x27*x31 - 2*u2*u5*x12*x27*x31 + 2*u2*x12*x27*x31 + 2*u5*x13*x27 + x13 - 2*x13*x27 := by linear_combination ex48 + h157 + h162
  have h164 : y3 = 4*s4*u0*u5*x14*x27*x31 - 4*s4*u0*x14*x27*x31 - 4*s4*u2*u5*x12*x27*x31 + 4*s4*u2*x12*x27*x31 + 4*s4*u5*x13*x27 + 2*s4*x13 - 4*s4*x13*x27 + s4^(2:ℕ) + 16*u0*u2*u5*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0*u5*x13*x14*x27*x31 - 16*u0*u5*x13*x14*x27^(2:ℕ)*x31 + 8*u0*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31 - 4*u0*x13*x14*x27*x31 + 8*u0*x13*x14*x27^(2:ℕ)*x31 - 8*u0^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u2*u5*x12*x13*x27*x31 + 16*u2*u5*x12*x13*x27^(2:ℕ)*x31 - 8*u2*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31 + 4*u2*x12*x13*x27*x31 - 8*u2*x12*x13*x27^(2:ℕ)*x31 - 8*u2^(2:ℕ)*u5*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u5*x13^(2:ℕ)*x27 - 8*u5*x13^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) + x13^(2:ℕ) - 4*x13^(2:ℕ)*x27 + 4*x13^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey3 + (x48)*h163 + (s4 + 2*u0*u5*x14*x27*x31 - 2*u0*x14*x27*x31 - 2*u2*u5*x12*x27*x31 + 2*u2*x12*x27*x31 + 2*u5*x13*x27 + x13 - 2*x13*x27)*h163
  have h165 : y4 = -4*s3*u1*u5*x14*x27*x31 + 4*s3*u1*x14*x27*x31 + 4*s3*u2*u5*x13*x27*x31 - 4*s3*u2*x13*x27*x31 + 4*s3*u5*x12*x27 + 2*s3*x12 - 4*s3*x12*x27 + s3^(2:ℕ) + 4*s4*u0*u5*x14*x27*x31 - 4*s4*u0*x14*x27*x31 - 4*s4*u2*u5*x12*x27*x31 + 4*s4*u2*x12*x27*x31 + 4*s4*u5*x13*x27 + 2*s4*x13 - 4*s4*x13*x27 + s4^(2:ℕ) + 16*u0*u2*u5*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0*u5*x13*x14*x27*x31 - 16*u0*u5*x13*x14*x27^(2:ℕ)*x31 + 8*u0*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31 - 4*u0*x13*x14*x27*x31 + 8*u0*x13*x14*x27^(2:ℕ)*x31 - 8*u0^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 16*u1*u2*u5*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 4*u1*u5*x12*x14*x27*x31 + 16*u1*u5*x12*x14*x27^(2:ℕ)*x31 - 8*u1*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31 + 4*u1*x12*x14*x27*x31 - 8*u1*x12*x14*x27^(2:ℕ)*x31 - 8*u1^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u2^(2:ℕ)*u5*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u2^(2:ℕ)*u5*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u5*x12^(2:ℕ)*x27 - 8*u5*x12^(2:ℕ)*x27^(2:ℕ) + 4*u5*x13^(2:ℕ)*x27 - 8*u5*x13^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) + x12^(2:ℕ) - 4*x12^(2:ℕ)*x27 + 4*x12^(2:ℕ)*x27^(2:ℕ) + x13^(2:ℕ) - 4*x13^(2:ℕ)*x27 + 4*x13^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey4 + h156 + h164
  have h166 : s2 = s5 + x14 := by linear_combination -ex14
  have h167 : x51 = u0*x13 - u1*x12 := by linear_combination ex51 + ex49 - ex50
  have h168 : x52 = u0*x13*x31 - u1*x12*x31 := by linear_combination ex52 + (x31)*h167
  have h169 : x53 = u0*x13*x31 - u1*x12*x31 - x14 := by linear_combination ex53 + h168
  have h170 : x54 = 2*u0*x13*x27*x31 - 2*u1*x12*x27*x31 - 2*x14*x27 := by linear_combination ex54 + (x53)*h33 + (2*x27)*h169
  have h171 : x55 = -2*u0*u5*x13*x27*x31 + 2*u0*x13*x27*x31 + 2*u1*u5*x12*x27*x31 - 2*u1*x12*x27*x31 + 2*u5*x14*x27 - 2*x14*x27 := by linear_combination ex55 + (x54)*h42 + (1 - u5)*h170
  have h172 : x56 = s5 - 2*u0*u5*x13*x27*x31 + 2*u0*x13*x27*x31 + 2*u1*u5*x12*x27*x31 - 2*u1*x12*x27*x31 + 2*u5*x14*x27 + x14 - 2*x14*x27 := by linear_combination ex56 + h166 + h171
  have h173 : y5 = -4*s5*u0*u5*x13*x27*x31 + 4*s5*u0*x13*x27*x31 + 4*s5*u1*u5*x12*x27*x31 - 4*s5*u1*x12*x27*x31 + 4*s5*u5*x14*x27 + 2*s5*x14 - 4*s5*x14*x27 + s5^(2:ℕ) + 16*u0*u1*u5*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u1*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u1*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 4*u0*u5*x13*x14*x27*x31 + 16*u0*u5*x13*x14*x27^(2:ℕ)*x31 - 8*u0*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31 + 4*u0*x13*x14*x27*x31 - 8*u0*x13*x14*x27^(2:ℕ)*x31 - 8*u0^(2:ℕ)*u5*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1*u5*x12*x14*x27*x31 - 16*u1*u5*x12*x14*x27^(2:ℕ)*x31 + 8*u1*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31 - 4*u1*x12*x14*x27*x31 + 8*u1*x12*x14*x27^(2:ℕ)*x31 - 8*u1^(2:ℕ)*u5*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u5*x14^(2:ℕ)*x27 - 8*u5*x14^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ) + x14^(2:ℕ) - 4*x14^(2:ℕ)*x27 + 4*x14^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey5 + (x56)*h172 + (s5 - 2*u0*u5*x13*x27*x31 + 2*u0*x13*x27*x31 + 2*u1*u5*x12*x27*x31 - 2*u1*x12*x27*x31 + 2*u5*x14*x27 + x14 - 2*x14*x27)*h172
  have h174 : y6 = -4*s3*u1*u5*x14*x27*x31 + 4*s3*u1*x14*x27*x31 + 4*s3*u2*u5*x13*x27*x31 - 4*s3*u2*x13*x27*x31 + 4*s3*u5*x12*x27 + 2*s3*x12 - 4*s3*x12*x27 + s3^(2:ℕ) + 4*s4*u0*u5*x14*x27*x31 - 4*s4*u0*x14*x27*x31 - 4*s4*u2*u5*x12*x27*x31 + 4*s4*u2*x12*x27*x31 + 4*s4*u5*x13*x27 + 2*s4*x13 - 4*s4*x13*x27 + s4^(2:ℕ) - 4*s5*u0*u5*x13*x27*x31 + 4*s5*u0*x13*x27*x31 + 4*s5*u1*u5*x12*x27*x31 - 4*s5*u1*x12*x27*x31 + 4*s5*u5*x14*x27 + 2*s5*x14 - 4*s5*x14*x27 + s5^(2:ℕ) + 16*u0*u1*u5*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u1*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u1*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) + 16*u0*u2*u5*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0^(2:ℕ)*u5*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 16*u1*u2*u5*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1^(2:ℕ)*u5*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u2^(2:ℕ)*u5*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u2^(2:ℕ)*u5*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u5*x12^(2:ℕ)*x27 - 8*u5*x12^(2:ℕ)*x27^(2:ℕ) + 4*u5*x13^(2:ℕ)*x27 - 8*u5*x13^(2:ℕ)*x27^(2:ℕ) + 4*u5*x14^(2:ℕ)*x27 - 8*u5*x14^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ) + x12^(2:ℕ) - 4*x12^(2:ℕ)*x27 + 4*x12^(2:ℕ)*x27^(2:ℕ) + x13^(2:ℕ) - 4*x13^(2:ℕ)*x27 + 4*x13^(2:ℕ)*x27^(2:ℕ) + x14^(2:ℕ) - 4*x14^(2:ℕ)*x27 + 4*x14^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey6 + h165 + h173
  have h175 : y7 = 4*s3*u1*u5*x14*x27*x31 - 4*s3*u1*u5^(2:ℕ)*x14*x27*x31 - 4*s3*u2*u5*x13*x27*x31 + 4*s3*u2*u5^(2:ℕ)*x13*x27*x31 + 2*s3*u5*x12 - 4*s3*u5*x12*x27 + 4*s3*u5^(2:ℕ)*x12*x27 + s3^(2:ℕ)*u5 - 4*s4*u0*u5*x14*x27*x31 + 4*s4*u0*u5^(2:ℕ)*x14*x27*x31 + 4*s4*u2*u5*x12*x27*x31 - 4*s4*u2*u5^(2:ℕ)*x12*x27*x31 + 2*s4*u5*x13 - 4*s4*u5*x13*x27 + 4*s4*u5^(2:ℕ)*x13*x27 + s4^(2:ℕ)*u5 + 4*s5*u0*u5*x13*x27*x31 - 4*s5*u0*u5^(2:ℕ)*x13*x27*x31 - 4*s5*u1*u5*x12*x27*x31 + 4*s5*u1*u5^(2:ℕ)*x12*x27*x31 + 2*s5*u5*x14 - 4*s5*u5*x14*x27 + 4*s5*u5^(2:ℕ)*x14*x27 + s5^(2:ℕ)*u5 - 8*u0*u1*u5*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) + 16*u0*u1*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u1*u5^(3:ℕ)*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*u5*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 16*u0*u2*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*u5^(3:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5^(3:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5^(3:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*u5*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) + 16*u1*u2*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*u5^(3:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5^(3:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5^(3:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(3:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(3:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + u5*x12^(2:ℕ) - 4*u5*x12^(2:ℕ)*x27 + 4*u5*x12^(2:ℕ)*x27^(2:ℕ) + u5*x13^(2:ℕ) - 4*u5*x13^(2:ℕ)*x27 + 4*u5*x13^(2:ℕ)*x27^(2:ℕ) + u5*x14^(2:ℕ) - 4*u5*x14^(2:ℕ)*x27 + 4*u5*x14^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x12^(2:ℕ)*x27 - 8*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x13^(2:ℕ)*x27 - 8*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x14^(2:ℕ)*x27 - 8*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ) + 4*u5^(3:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) + 4*u5^(3:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) + 4*u5^(3:ℕ)*x14^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey7 + (u5)*h174
  have h176 : x57 = 2*u1*u5*x14*x27*x31 - 2*u2*u5*x13*x27*x31 - 2*u5*x12*x27 := by linear_combination ex57 + (u5)*h153
  have h177 : x58 = s3 - 2*u1*u5*x14*x27*x31 + 2*u2*u5*x13*x27*x31 + 2*u5*x12*x27 := by linear_combination ex58 - h176
  have h178 : y8 = -4*s3*u1*u5*x14*x27*x31 + 4*s3*u2*u5*x13*x27*x31 + 4*s3*u5*x12*x27 + s3^(2:ℕ) - 8*u1*u2*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31 + 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 8*u2*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31 + 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey8 + (x58)*h177 + (s3 - 2*u1*u5*x14*x27*x31 + 2*u2*u5*x13*x27*x31 + 2*u5*x12*x27)*h177
  have h179 : x59 = -2*u0*u5*x14*x27*x31 + 2*u2*u5*x12*x27*x31 - 2*u5*x13*x27 := by linear_combination ex59 + (u5)*h161
  have h180 : x60 = s4 + 2*u0*u5*x14*x27*x31 - 2*u2*u5*x12*x27*x31 + 2*u5*x13*x27 := by linear_combination ex60 - h179
  have h181 : y9 = 4*s4*u0*u5*x14*x27*x31 - 4*s4*u2*u5*x12*x27*x31 + 4*s4*u5*x13*x27 + s4^(2:ℕ) - 8*u0*u2*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 8*u0*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31 + 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u2*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31 + 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey9 + (x60)*h180 + (s4 + 2*u0*u5*x14*x27*x31 - 2*u2*u5*x12*x27*x31 + 2*u5*x13*x27)*h180
  have h182 : y10 = -4*s3*u1*u5*x14*x27*x31 + 4*s3*u2*u5*x13*x27*x31 + 4*s3*u5*x12*x27 + s3^(2:ℕ) + 4*s4*u0*u5*x14*x27*x31 - 4*s4*u2*u5*x12*x27*x31 + 4*s4*u5*x13*x27 + s4^(2:ℕ) - 8*u0*u2*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 8*u0*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31 + 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31 + 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey10 + h178 + h181
  have h183 : x61 = 2*u0*u5*x13*x27*x31 - 2*u1*u5*x12*x27*x31 - 2*u5*x14*x27 := by linear_combination ex61 + (u5)*h170
  have h184 : x62 = s5 - 2*u0*u5*x13*x27*x31 + 2*u1*u5*x12*x27*x31 + 2*u5*x14*x27 := by linear_combination ex62 - h183
  have h185 : y11 = -4*s5*u0*u5*x13*x27*x31 + 4*s5*u1*u5*x12*x27*x31 + 4*s5*u5*x14*x27 + s5^(2:ℕ) - 8*u0*u1*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31 + 4*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 8*u1*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31 + 4*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey11 + (x62)*h184 + (s5 - 2*u0*u5*x13*x27*x31 + 2*u1*u5*x12*x27*x31 + 2*u5*x14*x27)*h184
  have h186 : y12 = -4*s3*u1*u5*x14*x27*x31 + 4*s3*u2*u5*x13*x27*x31 + 4*s3*u5*x12*x27 + s3^(2:ℕ) + 4*s4*u0*u5*x14*x27*x31 - 4*s4*u2*u5*x12*x27*x31 + 4*s4*u5*x13*x27 + s4^(2:ℕ) - 4*s5*u0*u5*x13*x27*x31 + 4*s5*u1*u5*x12*x27*x31 + 4*s5*u5*x14*x27 + s5^(2:ℕ) - 8*u0*u1*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey12 + h182 + h185
  have h187 : y13 = -4*s3*u1*u5*x14*x27*x31 + 4*s3*u1*u5^(2:ℕ)*x14*x27*x31 + 4*s3*u2*u5*x13*x27*x31 - 4*s3*u2*u5^(2:ℕ)*x13*x27*x31 + 4*s3*u5*x12*x27 - 4*s3*u5^(2:ℕ)*x12*x27 + s3^(2:ℕ) - s3^(2:ℕ)*u5 + 4*s4*u0*u5*x14*x27*x31 - 4*s4*u0*u5^(2:ℕ)*x14*x27*x31 - 4*s4*u2*u5*x12*x27*x31 + 4*s4*u2*u5^(2:ℕ)*x12*x27*x31 + 4*s4*u5*x13*x27 - 4*s4*u5^(2:ℕ)*x13*x27 + s4^(2:ℕ) - s4^(2:ℕ)*u5 - 4*s5*u0*u5*x13*x27*x31 + 4*s5*u0*u5^(2:ℕ)*x13*x27*x31 + 4*s5*u1*u5*x12*x27*x31 - 4*s5*u1*u5^(2:ℕ)*x12*x27*x31 + 4*s5*u5*x14*x27 - 4*s5*u5^(2:ℕ)*x14*x27 + s5^(2:ℕ) - s5^(2:ℕ)*u5 - 8*u0*u1*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) + 8*u0*u1*u5^(3:ℕ)*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 8*u0*u2*u5^(3:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u0^(2:ℕ)*u5^(3:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u0^(2:ℕ)*u5^(3:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) + 8*u1*u2*u5^(3:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u1^(2:ℕ)*u5^(3:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u1^(2:ℕ)*u5^(3:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u2^(2:ℕ)*u5^(3:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u2^(2:ℕ)*u5^(3:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ) - 4*u5^(3:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) - 4*u5^(3:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) - 4*u5^(3:ℕ)*x14^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey13 + (y12)*h78 + (1 - u5)*h186
  have h188 : y14 = 2*s3*u5*x12 + s3^(2:ℕ) + 2*s4*u5*x13 + s4^(2:ℕ) + 2*s5*u5*x14 + s5^(2:ℕ) - 8*u0*u1*u5*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) + 8*u0*u1*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0*u2*u5*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 8*u0*u2*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u0^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1*u2*u5*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) + 8*u1*u2*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u1^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 4*u2^(2:ℕ)*u5*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + u5*x12^(2:ℕ) - 4*u5*x12^(2:ℕ)*x27 + 4*u5*x12^(2:ℕ)*x27^(2:ℕ) + u5*x13^(2:ℕ) - 4*u5*x13^(2:ℕ)*x27 + 4*u5*x13^(2:ℕ)*x27^(2:ℕ) + u5*x14^(2:ℕ) - 4*u5*x14^(2:ℕ)*x27 + 4*u5*x14^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x12^(2:ℕ)*x27 - 4*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x13^(2:ℕ)*x27 - 4*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) + 4*u5^(2:ℕ)*x14^(2:ℕ)*x27 - 4*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ) := by linear_combination ey14 + h175 + h187
  have h189 : y52 = 2*s3*x12 + s3^(2:ℕ) + x12^(2:ℕ) := by linear_combination ey52 + (s0)*h149 + (s3 + x12)*h149
  have h190 : y53 = 2*s4*x13 + s4^(2:ℕ) + x13^(2:ℕ) := by linear_combination ey53 + (s1)*h157 + (s4 + x13)*h157
  have h191 : y54 = 2*s3*x12 + s3^(2:ℕ) + 2*s4*x13 + s4^(2:ℕ) + x12^(2:ℕ) + x13^(2:ℕ) := by linear_combination ey54 + h189 + h190
  have h192 : y55 = 2*s5*x14 + s5^(2:ℕ) + x14^(2:ℕ) := by linear_combination ey55 + (s2)*h166 + (s5 + x14)*h166
  have h193 : y56 = 2*s3*x12 + s3^(2:ℕ) + 2*s4*x13 + s4^(2:ℕ) + 2*s5*x14 + s5^(2:ℕ) + x12^(2:ℕ) + x13^(2:ℕ) + x14^(2:ℕ) := by linear_combination ey56 + h191 + h192
  have h194 : y57 = 2*s3*u5*x12 + s3^(2:ℕ)*u5 + 2*s4*u5*x13 + s4^(2:ℕ)*u5 + 2*s5*u5*x14 + s5^(2:ℕ)*u5 + u5*x12^(2:ℕ) + u5*x13^(2:ℕ) + u5*x14^(2:ℕ) := by linear_combination ey57 + (u5)*h193
  have h195 : y64 = 2*s3*u5*x12 + s3^(2:ℕ) + 2*s4*u5*x13 + s4^(2:ℕ) + 2*s5*u5*x14 + s5^(2:ℕ) + u5*x12^(2:ℕ) + u5*x13^(2:ℕ) + u5*x14^(2:ℕ) := by linear_combination ey64 + h194 + h112
  have h196 : y20 = x12^(2:ℕ) + x13^(2:ℕ) := by linear_combination ey20 + h123 + h126
  have h197 : y22 = x12^(2:ℕ) + x13^(2:ℕ) + x14^(2:ℕ) := by linear_combination ey22 + h196 + h131
  have h198 : y48 = u0^(2:ℕ)*x12^(2:ℕ) + u0^(2:ℕ)*x13^(2:ℕ) + u0^(2:ℕ)*x14^(2:ℕ) + u1^(2:ℕ)*x12^(2:ℕ) + u1^(2:ℕ)*x13^(2:ℕ) + u1^(2:ℕ)*x14^(2:ℕ) + u2^(2:ℕ)*x12^(2:ℕ) + u2^(2:ℕ)*x13^(2:ℕ) + u2^(2:ℕ)*x14^(2:ℕ) - x12^(2:ℕ) - x13^(2:ℕ) - x14^(2:ℕ) := by linear_combination ey48 + (y47)*h197 + (x12^(2:ℕ) + x13^(2:ℕ) + x14^(2:ℕ))*h103
  have h199 : y30 = u0*x12 := by linear_combination ey30 + (u0)*h122
  have h200 : y31 = u1*x13 := by linear_combination ey31 + (u1)*h125
  have h201 : y32 = u0*x12 + u1*x13 := by linear_combination ey32 + h199 + h200
  have h202 : y33 = u2*x14 := by linear_combination ey33 + (u2)*h130
  have h203 : y34 = u0*x12 + u1*x13 + u2*x14 := by linear_combination ey34 + h201 + h202
  have h204 : y49 = 2*u0*u1*x12*x13 + 2*u0*u2*x12*x14 + u0^(2:ℕ)*x12^(2:ℕ) + 2*u1*u2*x13*x14 + u1^(2:ℕ)*x13^(2:ℕ) + u2^(2:ℕ)*x14^(2:ℕ) := by linear_combination ey49 + (y34)*h203 + (u0*x12 + u1*x13 + u2*x14)*h203
  have h205 : y50 = -2*u0*u1*x12*x13 - 2*u0*u2*x12*x14 + u0^(2:ℕ)*x13^(2:ℕ) + u0^(2:ℕ)*x14^(2:ℕ) - 2*u1*u2*x13*x14 + u1^(2:ℕ)*x12^(2:ℕ) + u1^(2:ℕ)*x14^(2:ℕ) + u2^(2:ℕ)*x12^(2:ℕ) + u2^(2:ℕ)*x13^(2:ℕ) - x12^(2:ℕ) - x13^(2:ℕ) - x14^(2:ℕ) := by linear_combination ey50 + h198 - h204
  have h206 : y51 = -16*u0*u1*x12*x13*x22*y43 - 8*u0*u1*x12*x13*x22^(2:ℕ)*y43 - 16*u0*u2*x12*x14*x22*y43 - 8*u0*u2*x12*x14*x22^(2:ℕ)*y43 + 8*u0^(2:ℕ)*x13^(2:ℕ)*x22*y43 + 4*u0^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u0^(2:ℕ)*x14^(2:ℕ)*x22*y43 + 4*u0^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 - 16*u1*u2*x13*x14*x22*y43 - 8*u1*u2*x13*x14*x22^(2:ℕ)*y43 + 8*u1^(2:ℕ)*x12^(2:ℕ)*x22*y43 + 4*u1^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u1^(2:ℕ)*x14^(2:ℕ)*x22*y43 + 4*u1^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u2^(2:ℕ)*x12^(2:ℕ)*x22*y43 + 4*u2^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u2^(2:ℕ)*x13^(2:ℕ)*x22*y43 + 4*u2^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 8*x12^(2:ℕ)*x22*y43 - 4*x12^(2:ℕ)*x22^(2:ℕ)*y43 - 8*x13^(2:ℕ)*x22*y43 - 4*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 8*x14^(2:ℕ)*x22*y43 - 4*x14^(2:ℕ)*x22^(2:ℕ)*y43 := by linear_combination ey51 + (y50)*h145 + (8*x22*y43 + 4*x22^(2:ℕ)*y43)*h205
  have h207 : y66 = -16*u0*u1*u5*x12*x13*x22*y43 - 8*u0*u1*u5*x12*x13*x22^(2:ℕ)*y43 + 16*u0*u1*u5^(2:ℕ)*x12*x13*x22*y43 + 8*u0*u1*u5^(2:ℕ)*x12*x13*x22^(2:ℕ)*y43 - 16*u0*u2*u5*x12*x14*x22*y43 - 8*u0*u2*u5*x12*x14*x22^(2:ℕ)*y43 + 16*u0*u2*u5^(2:ℕ)*x12*x14*x22*y43 + 8*u0*u2*u5^(2:ℕ)*x12*x14*x22^(2:ℕ)*y43 + 8*u0^(2:ℕ)*u5*x13^(2:ℕ)*x22*y43 + 4*u0^(2:ℕ)*u5*x13^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u0^(2:ℕ)*u5*x14^(2:ℕ)*x22*y43 + 4*u0^(2:ℕ)*u5*x14^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22*y43 - 4*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22*y43 - 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 - 16*u1*u2*u5*x13*x14*x22*y43 - 8*u1*u2*u5*x13*x14*x22^(2:ℕ)*y43 + 16*u1*u2*u5^(2:ℕ)*x13*x14*x22*y43 + 8*u1*u2*u5^(2:ℕ)*x13*x14*x22^(2:ℕ)*y43 + 8*u1^(2:ℕ)*u5*x12^(2:ℕ)*x22*y43 + 4*u1^(2:ℕ)*u5*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u1^(2:ℕ)*u5*x14^(2:ℕ)*x22*y43 + 4*u1^(2:ℕ)*u5*x14^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22*y43 - 4*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22*y43 - 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u2^(2:ℕ)*u5*x12^(2:ℕ)*x22*y43 + 4*u2^(2:ℕ)*u5*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u2^(2:ℕ)*u5*x13^(2:ℕ)*x22*y43 + 4*u2^(2:ℕ)*u5*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22*y43 - 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22*y43 - 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u5*x12^(2:ℕ)*x22*y43 - 4*u5*x12^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u5*x13^(2:ℕ)*x22*y43 - 4*u5*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u5*x14^(2:ℕ)*x22*y43 - 4*u5*x14^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u5^(2:ℕ)*x12^(2:ℕ)*x22*y43 + 4*u5^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u5^(2:ℕ)*x13^(2:ℕ)*x22*y43 + 4*u5^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u5^(2:ℕ)*x14^(2:ℕ)*x22*y43 + 4*u5^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 := by linear_combination ey66 + (y65)*h206 + (-16*u0*u1*x12*x13*x22*y43 - 8*u0*u1*x12*x13*x22^(2:ℕ)*y43 - 16*u0*u2*x12*x14*x22*y43 - 8*u0*u2*x12*x14*x22^(2:ℕ)*y43 + 8*u0^(2:ℕ)*x13^(2:ℕ)*x22*y43 + 4*u0^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u0^(2:ℕ)*x14^(2:ℕ)*x22*y43 + 4*u0^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 - 16*u1*u2*x13*x14*x22*y43 - 8*u1*u2*x13*x14*x22^(2:ℕ)*y43 + 8*u1^(2:ℕ)*x12^(2:ℕ)*x22*y43 + 4*u1^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u1^(2:ℕ)*x14^(2:ℕ)*x22*y43 + 4*u1^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u2^(2:ℕ)*x12^(2:ℕ)*x22*y43 + 4*u2^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u2^(2:ℕ)*x13^(2:ℕ)*x22*y43 + 4*u2^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 8*x12^(2:ℕ)*x22*y43 - 4*x12^(2:ℕ)*x22^(2:ℕ)*y43 - 8*x13^(2:ℕ)*x22*y43 - 4*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 8*x14^(2:ℕ)*x22*y43 - 4*x14^(2:ℕ)*x22^(2:ℕ)*y43)*h114
  have h208 : y67 = 2*s3*u5*x12 + s3^(2:ℕ) + 2*s4*u5*x13 + s4^(2:ℕ) + 2*s5*u5*x14 + s5^(2:ℕ) - 16*u0*u1*u5*x12*x13*x22*y43 - 8*u0*u1*u5*x12*x13*x22^(2:ℕ)*y43 + 16*u0*u1*u5^(2:ℕ)*x12*x13*x22*y43 + 8*u0*u1*u5^(2:ℕ)*x12*x13*x22^(2:ℕ)*y43 - 16*u0*u2*u5*x12*x14*x22*y43 - 8*u0*u2*u5*x12*x14*x22^(2:ℕ)*y43 + 16*u0*u2*u5^(2:ℕ)*x12*x14*x22*y43 + 8*u0*u2*u5^(2:ℕ)*x12*x14*x22^(2:ℕ)*y43 + 8*u0^(2:ℕ)*u5*x13^(2:ℕ)*x22*y43 + 4*u0^(2:ℕ)*u5*x13^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u0^(2:ℕ)*u5*x14^(2:ℕ)*x22*y43 + 4*u0^(2:ℕ)*u5*x14^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22*y43 - 4*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22*y43 - 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 - 16*u1*u2*u5*x13*x14*x22*y43 - 8*u1*u2*u5*x13*x14*x22^(2:ℕ)*y43 + 16*u1*u2*u5^(2:ℕ)*x13*x14*x22*y43 + 8*u1*u2*u5^(2:ℕ)*x13*x14*x22^(2:ℕ)*y43 + 8*u1^(2:ℕ)*u5*x12^(2:ℕ)*x22*y43 + 4*u1^(2:ℕ)*u5*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u1^(2:ℕ)*u5*x14^(2:ℕ)*x22*y43 + 4*u1^(2:ℕ)*u5*x14^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22*y43 - 4*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22*y43 - 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u2^(2:ℕ)*u5*x12^(2:ℕ)*x22*y43 + 4*u2^(2:ℕ)*u5*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u2^(2:ℕ)*u5*x13^(2:ℕ)*x22*y43 + 4*u2^(2:ℕ)*u5*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22*y43 - 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 - 8*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22*y43 - 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 + u5*x12^(2:ℕ) - 8*u5*x12^(2:ℕ)*x22*y43 - 4*u5*x12^(2:ℕ)*x22^(2:ℕ)*y43 + u5*x13^(2:ℕ) - 8*u5*x13^(2:ℕ)*x22*y43 - 4*u5*x13^(2:ℕ)*x22^(2:ℕ)*y43 + u5*x14^(2:ℕ) - 8*u5*x14^(2:ℕ)*x22*y43 - 4*u5*x14^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u5^(2:ℕ)*x12^(2:ℕ)*x22*y43 + 4*u5^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u5^(2:ℕ)*x13^(2:ℕ)*x22*y43 + 4*u5^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 + 8*u5^(2:ℕ)*x14^(2:ℕ)*x22*y43 + 4*u5^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 := by linear_combination ey67 + h195 + h207
  have h209 : (0:ℝ) < u3 := by linear_combination h18
  have h210 : (0:ℝ) ≤ x15 := by linear_combination (mul_self_nonneg x12) - ex15
  have h213 : (0:ℝ) ≤ x16 := by linear_combination (mul_self_nonneg x13) - ex16
  have h215 : (0:ℝ) ≤ x17 := by linear_combination h210 + h213 - ex17
  have h216 : (0:ℝ) ≤ x18 := by linear_combination (mul_self_nonneg x14) - ex18
  have h218 : (0:ℝ) ≤ x19 := by linear_combination h215 + h216 - ex19
  have h219 : (0:ℝ) ≤ x20 := by linear_combination (mul_nonneg h209.le h218) - ex20
  have h220 : (0:ℝ) < u4 := by linear_combination h20
  have h221 : (0:ℝ) < x21 := rcp_pos ex21 h220
  have h222 : (0:ℝ) ≤ x22 := by linear_combination (mul_nonneg h219 h221.le) - ex22
  have h224 : (0:ℝ) < x26 := by linear_combination -ex26
  have h225 : (0:ℝ) < x29 := by linear_combination h222 + h224 - ex29
  have h226 : (0:ℝ) ≤ x30 := by linear_combination (mul_nonneg h222 h225.le) - ex30
  have h228 : x31^(2:ℕ) = 2*x22 + x22^(2:ℕ) := by linear_combination (sqrt_rel ex31 h226) + h121
  have h229 : (0:ℝ) < x23 := by linear_combination -ex23
  have h230 : (0:ℝ) < x24 := by linear_combination h222 + h229 - ex24
  have h231 : (0:ℝ) < x25 := by linear_combination (mul_pos h230 h230) - ex25
  have h232 : (0:ℝ) < 1 + 2*x22 + x22^(2:ℕ) := by linear_combination h231 + h119
  have h233 : (1 + 2*x22 + x22^(2:ℕ))*x27 = 1 := by linear_combination (rcp_rel ex27 h231.ne') + (-x27)*h119
  have h234 : (0:ℝ) < y0 := by linear_combination -ey0
  have h235 : (0:ℝ) ≤ y18 := by linear_combination (mul_self_nonneg y15) - ey18
  have h236 : (0:ℝ) ≤ y19 := by linear_combination (mul_self_nonneg y16) - ey19
  have h237 : (0:ℝ) ≤ y20 := by linear_combination h235 + h236 - ey20
  have h238 : (0:ℝ) ≤ y21 := by linear_combination (mul_self_nonneg y17) - ey21
  have h239 : (0:ℝ) ≤ y22 := by linear_combination h237 + h238 - ey22
  have h240 : (0:ℝ) ≤ y23 := by linear_combination (mul_nonneg h209.le h239) - ey23
  have h241 : (0:ℝ) < y24 := rcp_pos ey24 h220
  have h242 : (0:ℝ) ≤ y25 := by linear_combination (mul_nonneg h240 h241.le) - ey25
  have h243 : (0:ℝ) < y26 := by linear_combination h234 + h242 - ey26
  have h244 : (0:ℝ) < y27 := by linear_combination (mul_pos h243 h243) - ey27
  have h245 : (0:ℝ) < y40 := by linear_combination (mul_pos h243 h244) - ey40
  have h246 : (0:ℝ) < y41 := by linear_combination (mul_pos h243 h245) - ey41
  have h247 : (0:ℝ) < 1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ) := by linear_combination h246 + h143
  have h248 : (1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ))*y43 = 1 := by linear_combination (rcp_rel ey43 h246.ne') + (-y43)*h143
  have h249 : x22 - 2*x22*x27 + 2*x22*x27^(2:ℕ) + 1/2*x22^(2:ℕ) - 3*x22^(2:ℕ)*x27 + 3*x22^(2:ℕ)*x27^(2:ℕ) - 2*x22^(3:ℕ)*x27 + 2*x22^(3:ℕ)*x27^(2:ℕ) - 1/2*x22^(4:ℕ)*x27 + 1/2*x22^(4:ℕ)*x27^(2:ℕ) - 1/2*x27 + 1/2*x27^(2:ℕ) = 0 := zero_of_mul (pow_pos h232 2).ne' (by linear_combination ((-1/2 - 2*x22 - 3*x22^(2:ℕ) - 2*x22^(3:ℕ) - 1/2*x22^(4:ℕ))*(1 + 2*x22 + x22^(2:ℕ))^(1:ℕ)*(((1 + 2*x22 + x22^(2:ℕ))*x27)^(0:ℕ)) + (1/2 + 2*x22 + 3*x22^(2:ℕ) + 2*x22^(3:ℕ) + 1/2*x22^(4:ℕ))*(1 + 2*x22 + x22^(2:ℕ))^(0:ℕ)*(((1 + 2*x22 + x22^(2:ℕ))*x27)^(0:ℕ) + ((1 + 2*x22 + x22^(2:ℕ))*x27)^(1:ℕ)))*h233)
  have h250 : x22*y43 + 1/2*x22^(2:ℕ)*y43 - 1/2*x27 + 1/2*x27^(2:ℕ) = 0 := zero_of_mul (pow_pos h247 1).ne' (by linear_combination h249 + ((x22 + 1/2*x22^(2:ℕ))*(1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ))^(0:ℕ)*(((1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ))*y43)^(0:ℕ)))*h248)
  have h251 : x22 - x22*x27^(2:ℕ) + 1/2*x22^(2:ℕ) - 9/2*x22^(2:ℕ)*x27^(2:ℕ) - 8*x22^(3:ℕ)*x27^(2:ℕ) - 7*x22^(4:ℕ)*x27^(2:ℕ) - 3*x22^(5:ℕ)*x27^(2:ℕ) - 1/2*x22^(6:ℕ)*x27^(2:ℕ) = 0 := zero_of_mul (pow_pos h232 2).ne' (by linear_combination ((-x22 - 9/2*x22^(2:ℕ) - 8*x22^(3:ℕ) - 7*x22^(4:ℕ) - 3*x22^(5:ℕ) - 1/2*x22^(6:ℕ))*(1 + 2*x22 + x22^(2:ℕ))^(0:ℕ)*(((1 + 2*x22 + x22^(2:ℕ))*x27)^(0:ℕ) + ((1 + 2*x22 + x22^(2:ℕ))*x27)^(1:ℕ)))*h233)
  have h252 : x22 - 2*x22*x27^(2:ℕ)*x31^(2:ℕ) + 1/2*x22^(2:ℕ) - 3*x22^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 2*x22^(3:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 1/2*x22^(4:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 1/2*x27^(2:ℕ)*x31^(2:ℕ) = 0 := by linear_combination h251 + ((-2*x22*x27^(2:ℕ) - 3*x22^(2:ℕ)*x27^(2:ℕ) - 2*x22^(3:ℕ)*x27^(2:ℕ) - 1/2*x22^(4:ℕ)*x27^(2:ℕ) - 1/2*x27^(2:ℕ))*(x31^(0:ℕ)*(2*x22 + x22^(2:ℕ))^(0:ℕ)))*h228
  have h253 : x22*y43 + 1/2*x22^(2:ℕ)*y43 - 1/2*x27^(2:ℕ)*x31^(2:ℕ) = 0 := zero_of_mul (pow_pos h247 1).ne' (by linear_combination h252 + ((x22 + 1/2*x22^(2:ℕ))*(1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ))^(0:ℕ)*(((1 + 4*x22 + 6*x22^(2:ℕ) + 4*x22^(3:ℕ) + x22^(4:ℕ))*y43)^(0:ℕ)))*h248)
  have h254 : 16*u0*u1*u5*x12*x13*x22*y43 + 8*u0*u1*u5*x12*x13*x22^(2:ℕ)*y43 - 8*u0*u1*u5*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) - 16*u0*u1*u5^(2:ℕ)*x12*x13*x22*y43 - 8*u0*u1*u5^(2:ℕ)*x12*x13*x22^(2:ℕ)*y43 + 8*u0*u1*u5^(2:ℕ)*x12*x13*x27^(2:ℕ)*x31^(2:ℕ) + 16*u0*u2*u5*x12*x14*x22*y43 + 8*u0*u2*u5*x12*x14*x22^(2:ℕ)*y43 - 8*u0*u2*u5*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 16*u0*u2*u5^(2:ℕ)*x12*x14*x22*y43 - 8*u0*u2*u5^(2:ℕ)*x12*x14*x22^(2:ℕ)*y43 + 8*u0*u2*u5^(2:ℕ)*x12*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0^(2:ℕ)*u5*x13^(2:ℕ)*x22*y43 - 4*u0^(2:ℕ)*u5*x13^(2:ℕ)*x22^(2:ℕ)*y43 + 4*u0^(2:ℕ)*u5*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u0^(2:ℕ)*u5*x14^(2:ℕ)*x22*y43 - 4*u0^(2:ℕ)*u5*x14^(2:ℕ)*x22^(2:ℕ)*y43 + 4*u0^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 8*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22*y43 + 4*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 4*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 8*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22*y43 + 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 - 4*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 16*u1*u2*u5*x13*x14*x22*y43 + 8*u1*u2*u5*x13*x14*x22^(2:ℕ)*y43 - 8*u1*u2*u5*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 16*u1*u2*u5^(2:ℕ)*x13*x14*x22*y43 - 8*u1*u2*u5^(2:ℕ)*x13*x14*x22^(2:ℕ)*y43 + 8*u1*u2*u5^(2:ℕ)*x13*x14*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1^(2:ℕ)*u5*x12^(2:ℕ)*x22*y43 - 4*u1^(2:ℕ)*u5*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 4*u1^(2:ℕ)*u5*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u1^(2:ℕ)*u5*x14^(2:ℕ)*x22*y43 - 4*u1^(2:ℕ)*u5*x14^(2:ℕ)*x22^(2:ℕ)*y43 + 4*u1^(2:ℕ)*u5*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 8*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22*y43 + 4*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 - 4*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 8*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22*y43 + 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 - 4*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u2^(2:ℕ)*u5*x12^(2:ℕ)*x22*y43 - 4*u2^(2:ℕ)*u5*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 4*u2^(2:ℕ)*u5*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) - 8*u2^(2:ℕ)*u5*x13^(2:ℕ)*x22*y43 - 4*u2^(2:ℕ)*u5*x13^(2:ℕ)*x22^(2:ℕ)*y43 + 4*u2^(2:ℕ)*u5*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 8*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22*y43 + 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 - 4*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 8*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22*y43 + 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 4*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ)*x31^(2:ℕ) + 8*u5*x12^(2:ℕ)*x22*y43 + 4*u5*x12^(2:ℕ)*x22^(2:ℕ)*y43 - 4*u5*x12^(2:ℕ)*x27 + 4*u5*x12^(2:ℕ)*x27^(2:ℕ) + 8*u5*x13^(2:ℕ)*x22*y43 + 4*u5*x13^(2:ℕ)*x22^(2:ℕ)*y43 - 4*u5*x13^(2:ℕ)*x27 + 4*u5*x13^(2:ℕ)*x27^(2:ℕ) + 8*u5*x14^(2:ℕ)*x22*y43 + 4*u5*x14^(2:ℕ)*x22^(2:ℕ)*y43 - 4*u5*x14^(2:ℕ)*x27 + 4*u5*x14^(2:ℕ)*x27^(2:ℕ) - 8*u5^(2:ℕ)*x12^(2:ℕ)*x22*y43 - 4*u5^(2:ℕ)*x12^(2:ℕ)*x22^(2:ℕ)*y43 + 4*u5^(2:ℕ)*x12^(2:ℕ)*x27 - 4*u5^(2:ℕ)*x12^(2:ℕ)*x27^(2:ℕ) - 8*u5^(2:ℕ)*x13^(2:ℕ)*x22*y43 - 4*u5^(2:ℕ)*x13^(2:ℕ)*x22^(2:ℕ)*y43 + 4*u5^(2:ℕ)*x13^(2:ℕ)*x27 - 4*u5^(2:ℕ)*x13^(2:ℕ)*x27^(2:ℕ) - 8*u5^(2:ℕ)*x14^(2:ℕ)*x22*y43 - 4*u5^(2:ℕ)*x14^(2:ℕ)*x22^(2:ℕ)*y43 + 4*u5^(2:ℕ)*x14^(2:ℕ)*x27 - 4*u5^(2:ℕ)*x14^(2:ℕ)*x27^(2:ℕ) = 0 := by linear_combination (8*u5*x12^(2:ℕ) + 8*u5*x13^(2:ℕ) + 8*u5*x14^(2:ℕ) - 8*u5^(2:ℕ)*x12^(2:ℕ) - 8*u5^(2:ℕ)*x13^(2:ℕ) - 8*u5^(2:ℕ)*x14^(2:ℕ))*h250 + (16*u0*u1*u5*x12*x13 - 16*u0*u1*u5^(2:ℕ)*x12*x13 + 16*u0*u2*u5*x12*x14 - 16*u0*u2*u5^(2:ℕ)*x12*x14 - 8*u0^(2:ℕ)*u5*x13^(2:ℕ) - 8*u0^(2:ℕ)*u5*x14^(2:ℕ) + 8*u0^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ) + 8*u0^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ) + 16*u1*u2*u5*x13*x14 - 16*u1*u2*u5^(2:ℕ)*x13*x14 - 8*u1^(2:ℕ)*u5*x12^(2:ℕ) - 8*u1^(2:ℕ)*u5*x14^(2:ℕ) + 8*u1^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ) + 8*u1^(2:ℕ)*u5^(2:ℕ)*x14^(2:ℕ) - 8*u2^(2:ℕ)*u5*x12^(2:ℕ) - 8*u2^(2:ℕ)*u5*x13^(2:ℕ) + 8*u2^(2:ℕ)*u5^(2:ℕ)*x12^(2:ℕ) + 8*u2^(2:ℕ)*u5^(2:ℕ)*x13^(2:ℕ))*h253
  have h255 : y14 = y67 := by linear_combination h188 - h208 + h254
  exact h255

/-- energy -/
def Fact4 (s u n : Nat → ℝ) : Prop := (((u 5) * ((((n 0) * (n 0)) + ((n 1) * (n 1))) + ((n 2) * (n 2)))) + (((1:ℝ) - (u 5)) * ((((n 3) * (n 3)) + ((n 4) * (n 4))) + ((n 5) * (n 5))))) = ((((u 5) * ((((s 0) * (s 0)) + ((s 1) * (s 1))) + ((s 2) * (s 2)))) + (((1:ℝ) - (u 5)) * ((((s 3) * (s 3)) + ((s 4) * (s 4))) + ((s 5) * (s 5))))) + (((((((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹) + (2:ℝ)) * ((((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹) * ((4:ℝ) * (((1:ℝ) + (((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹)) * (((1:ℝ) + (((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹)) * (((1:ℝ) + (((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹)) * ((1:ℝ) + (((u 3) * (((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5))))) * (u 4)⁻¹)))))⁻¹))) * (((((((s 0) - (s 3)) * ((s 0) - (s 3))) + (((s 1) - (s 4)) * ((s 1) - (s 4)))) + (((s 2) - (s 5)) * ((s 2) - (s 5)))) * (((((u 0) * (u 0)) + ((u 1) * (u 1))) + ((u 2) * (u 2))) - (1:ℝ))) - (((((u 0) * ((s 0) - (s 3))) + ((u 1) * ((s 1) - (s 4)))) + ((u 2) * ((s 2) - (s 5)))) * ((((u 0) * ((s 0) - (s 3))) + ((u 1) * ((s 1) - (s 4)))) + ((u 2) * ((s 2) - (s 5))))))) * ((u 5) * ((1:ℝ) - (u 5)))))

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.input wf s u 5 11 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.input wf s u 3 9 rfl rfl), ← (Graph.input wf s u 4 10 rfl rfl), ← (Graph.input wf s u 0 6 rfl rfl), ← (Graph.input wf s u 1 7 rfl rfl), ← (Graph.input wf s u 2 8 rfl rfl)]
  exact core4 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 19) (g.valR s u 20) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 52) (g.valR s u 53) (g.valR s u 54) (g.valR s u 55) (g.valR s u 56) (g.valR s u 57) (g.valR s u 58) (g.valR s u 59) (g.valR s u 60) (g.valR s u 61) (g.valR s u 62) (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ (4:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 12 (.bin .sub 0 3) rfl rfl) (Graph.row wf s u 1 13 (.bin .sub 1 4) rfl rfl) (Graph.row wf s u 2 14 (.bin .sub 2 5) rfl rfl) (Graph.row wf s u 3 15 (.bin .mul 12 12) rfl rfl) (Graph.row wf s u 4 16 (.bin .mul 13 13) rfl rfl) (Graph.row wf s u 5 17 (.bin .add 15 16) rfl rfl) (Graph.row wf s u 6 18 (.bin .mul 14 14) rfl rfl) (Graph.row wf s u 7 19 (.bin .add 17 18) rfl rfl) (Graph.row wf s u 8 20 (.bin .mul 9 19) rfl rfl) (Graph.row wf s u 9 21 (.una .rcp 10) rfl rfl) (Graph.row wf s u 10 22 (.bin .mul 20 21) rfl rfl) (Graph.row wf s u 11 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 12 24 (.bin .add 22 23) rfl rfl) (Graph.row wf s u 13 25 (.bin .mul 24 24) rfl rfl) (Graph.row wf s u 14 26 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 15 27 (.una .rcp 25) rfl rfl) (Graph.row wf s u 16 28 (.bin .mul 26 27) rfl rfl) (Graph.row wf s u 17 29 (.bin .add 22 26) rfl rfl) (Graph.row wf s u 18 30 (.bin .mul 22 29) rfl rfl) (Graph.row wf s u 19 31 (.una .sqrt 30) rfl rfl) (Graph.row wf s u 20 32 (.bin .mul 7 14) rfl rfl) (Graph.row wf s u 21 33 (.bin .mul 8 13) rfl rfl) (Graph.row wf s u 22 34 (.bin .sub 32 33) rfl rfl) (Graph.row wf s u 23 35 (.bin .mul 31 34) rfl rfl) (Graph.row wf s u 24 36 (.bin .sub 35 12) rfl rfl) (Graph.row wf s u 25 37 (.bin .mul 28 36) rfl rfl) (Graph.row wf s u 26 38 (.bin .sub 23 11) rfl rfl) (Graph.row wf s u 27 39 (.bin .mul 37 38) rfl rfl) (Graph.row wf s u 28 40 (.bin .add 0 39) rfl rfl) (Graph.row wf s u 29 41 (.bin .mul 8 12) rfl rfl) (Graph.row wf s u 30 42 (.bin .mul 6 14) rfl rfl) (Graph.row wf s u 31 43 (.bin .sub 41 42) rfl rfl) (Graph.row wf s u 32 44 (.bin .mul 31 43) rfl rfl) (Graph.row wf s u 33 45 (.bin .sub 44 13) rfl rfl) (Graph.row wf s u 34 46 (.bin .mul 28 45) rfl rfl) (Graph.row wf s u 35 47 (.bin .mul 38 46) rfl rfl) (Graph.row wf s u 36 48 (.bin .add 1 47) rfl rfl) (Graph.row wf s u 37 49 (.bin .mul 6 13) rfl rfl) (Graph.row wf s u 38 50 (.bin .mul 7 12) rfl rfl) (Graph.row wf s u 39 51 (.bin .sub 49 50) rfl rfl) (Graph.row wf s u 40 52 (.bin .mul 31 51) rfl rfl) (Graph.row wf s u 41 53 (.bin .sub 52 14) rfl rfl) (Graph.row wf s u 42 54 (.bin .mul 28 53) rfl rfl) (Graph.row wf s u 43 55 (.bin .mul 38 54) rfl rfl) (Graph.row wf s u 44 56 (.bin .add 2 55) rfl rfl) (Graph.row wf s u 45 57 (.bin .mul 11 37) rfl rfl) (Graph.row wf s u 46 58 (.bin .sub 3 57) rfl rfl) (Graph.row wf s u 47 59 (.bin .mul 11 46) rfl rfl) (Graph.row wf s u 48 60 (.bin .sub 4 59) rfl rfl) (Graph.row wf s u 49 61 (.bin .mul 11 54) rfl rfl) (Graph.row wf s u 50 62 (.bin .sub 5 61) rfl rfl) (h.get 18 ⟨.ge, 9, 23⟩ rfl) (h.get 20 ⟨.ge, 10, 23⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

def Facts (s u : Nat → ℝ) : Prop :=
    Fact0 s u (g.stepR u s) ∧
    Fact1 s u (g.stepR u s) ∧
    Fact2 s u (g.stepR u s) ∧
    Fact3 s u (g.stepR u s) ∧
    Fact4 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h⟩

def gPlan : Near.Plan := (.cut [.fwd 12 77, .test 24, .test 25, .test 26, .test 27, .test 28, .back 88, .back 87, .back 84, .back 77, .back 76, .back 75, .back 74, .back 73, .back 72, .back 70, .back 19, .back 18, .back 17, .back 16, .back 15, .fwd 15 6, .fwd 22 1, .fwd 24 2, .fwd 27 11, .fwd 39 24, .fwd 70 1, .fwd 77 1, .fwd 80 5, .fwd 86 3] (22) (14474011154664524427946373126085988481658748083205070504932198000989141204992) (.cut [.fwd 24 2, .fwd 27 5, .fwd 35 3, .fwd 39 2, .fwd 44 5, .fwd 52 11] (22) (3450873173395281893717377931138512726225554486085193277581262111899648) (.cut [.back 22, .fwd 22 1, .fwd 24 2, .fwd 27 5, .fwd 35 3, .fwd 39 2, .fwd 44 5, .fwd 52 11] (22) (26959946667150639794667015087019630673637144422540572481103610249216) (.cut [.back 22, .fwd 22 1, .fwd 24 2, .fwd 27 5, .fwd 35 3, .fwd 39 2, .fwd 44 5, .fwd 52 11] (22) (3369993333393829974333376885877453834204643052817571560137951281152) (.cut [.back 22, .fwd 22 1, .fwd 24 2, .fwd 27 5, .fwd 35 3, .fwd 39 2, .fwd 44 5, .fwd 52 11] (22) (842498333348457493583344221469363458551160763204392890034487820288) (.cut [.back 22, .fwd 22 1, .fwd 24 2, .fwd 27 5, .fwd 35 3, .fwd 39 2, .fwd 44 5, .fwd 52 11] (22) (421249166674228746791672110734681729275580381602196445017243910144) (.leaf [.back 22, .fwd 22 1, .fwd 24 2, .fwd 27 5, .fwd 35 3, .fwd 39 2, .fwd 44 5, .fwd 52 11]) (.leaf [.back 22, .fwd 24 2, .fwd 27 5, .fwd 37 1, .fwd 39 2, .fwd 46 3, .fwd 54 9])) (.leaf [.back 22, .fwd 24 2, .fwd 27 5, .fwd 37 1, .fwd 39 2, .fwd 46 3, .fwd 54 9])) (.cut [.back 22, .fwd 24 2, .fwd 27 5, .fwd 37 1, .fwd 39 2, .fwd 46 3, .fwd 54 9] (22) (6739986666787659948666753771754907668409286105635143120275902562304) (.leaf [.back 22, .fwd 22 1, .fwd 24 2, .fwd 27 5, .fwd 35 3, .fwd 39 2, .fwd 44 5, .fwd 52 11]) (.leaf [.back 22, .fwd 24 2, .fwd 27 5, .fwd 37 1, .fwd 39 2, .fwd 46 3, .fwd 54 9]))) (.cut [.back 22, .fwd 24 2, .fwd 27 5, .fwd 37 1, .fwd 39 2, .fwd 46 3, .fwd 54 9] (22) (215679573337205118357336120696157045389097155380324579848828881993728) (.leaf [.back 22, .fwd 22 1, .fwd 24 2, .fwd 27 5, .fwd 35 3, .fwd 39 2, .fwd 44 5, .fwd 52 11]) (.leaf [.back 22, .fwd 24 2, .fwd 27 5, .fwd 37 1, .fwd 39 2, .fwd 46 3, .fwd 54 9]))) (.cut [.back 22, .fwd 24 2, .fwd 27 5, .fwd 37 1, .fwd 39 2, .fwd 46 3, .fwd 54 9] (22) (883423532389192164791648750371459257913741948437809479060803100646309888) (.leaf [.fwd 24 2, .fwd 27 5, .fwd 35 3, .fwd 39 2, .fwd 44 5, .fwd 52 11]) (.leaf [.back 22, .fwd 24 2, .fwd 27 5, .fwd 37 1, .fwd 39 2, .fwd 46 3, .fwd 54 9]))) (.cut [.fwd 24 2, .fwd 27 5, .fwd 37 1, .fwd 39 2, .fwd 46 3, .fwd 54 9] (22) (60708402882054033466233184588234965832575213720379360039119137804340758912662765568) (.leaf [.back 22, .fwd 24 2, .fwd 27 5, .fwd 35 3, .fwd 39 2, .fwd 44 5, .fwd 52 11]) (.leaf [.back 22, .back 20, .fwd 24 2, .fwd 27 5, .fwd 37 1, .fwd 39 2, .fwd 46 3, .fwd 54 9, .fwd 70 1, .fwd 86 1])))
def gStep : StepCert := ⟨220, gPlan, [(0, 69059, 38), (1, 69059, 38), (2, 69059, 38), (3, 269013, 40), (4, 269013, 40), (5, 269013, 40)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 136719, 45), (25, 136719, 45), (26, 786433, 71), (27, 786433, 71), (28, 625001, 46)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (136719, 45), (136719, 45), (786433, 71), (786433, 71), (625001, 46)], [(69059, 38), (69059, 38), (69059, 38), (269013, 40), (269013, 40), (269013, 40)], [], 1, [(69059, 38), (69059, 38), (69059, 38), (269013, 40), (269013, 40), (269013, 40)], []⟩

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
def stepSource : Source := ⟨6, 6, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .inp 0,
    .inp 1,
    .inp 2,
    .inp 3,
    .inp 4,
    .inp 5,
    .bin .sub 0 3,
    .bin .sub 1 4,
    .bin .sub 2 5,
    .bin .mul 12 12,
    .bin .mul 13 13,
    .bin .add 15 16,
    .bin .mul 14 14,
    .bin .add 17 18,
    .bin .mul 9 19,
    .una .rcp 10,
    .bin .mul 20 21,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 22 23,
    .bin .mul 24 24,
    .lit 0x4000000000000000 (2) 1,
    .una .rcp 25,
    .bin .mul 26 27,
    .bin .add 22 26,
    .bin .mul 22 29,
    .una .sqrt 30,
    .bin .mul 7 14,
    .bin .mul 8 13,
    .bin .sub 32 33,
    .bin .mul 8 12,
    .bin .mul 6 14,
    .bin .sub 35 36,
    .bin .mul 6 13,
    .bin .mul 7 12,
    .bin .sub 38 39,
    .bin .mul 31 34,
    .bin .sub 41 12,
    .bin .mul 28 42,
    .bin .mul 31 37,
    .bin .sub 44 13,
    .bin .mul 28 45,
    .bin .mul 31 40,
    .bin .sub 47 14,
    .bin .mul 28 48,
    .bin .sub 23 11,
    .bin .mul 43 50,
    .bin .add 0 51,
    .bin .mul 46 50,
    .bin .add 1 53,
    .bin .mul 49 50,
    .bin .add 2 55,
    .bin .mul 11 43,
    .bin .sub 3 57,
    .bin .mul 11 46,
    .bin .sub 4 59,
    .bin .mul 11 49,
    .bin .sub 5 61,
    .bin .mul 6 12,
    .bin .mul 7 13,
    .bin .add 63 64,
    .bin .mul 8 14,
    .bin .add 65 66,
    .bin .mul 6 6,
    .bin .mul 7 7,
    .bin .add 68 69,
    .bin .mul 8 8,
    .bin .add 70 71,
    .bin .sub 72 23,
    .una .sqrt 19,
    .lit 0x3d719799812dea11 (1) 1000000000000,
    .bin .mul 74 75,
    .una .abs 67,
    .bin .sub 76 77,
    .lit 0xc16312d000000000 (-10000000) 1,
    .lit 0x416312d000000000 (10000000) 1,
    .lit 0xc000000000000000 (-2) 1,
    .lit 0x4341c37937e08000 (10000000000000000) 1,
    .lit 0x45208b2a2c280291 (10000000000000000905969664) 1,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3fefffffffffffff (9007199254740991) 9007199254740992,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0xbd719799812dea11 (-4951760157141521) 4951760157141521099596496896,
    .lit 0x3d719799812dea11 (4951760157141521) 4951760157141521099596496896],
  [52, 54, 56, 58, 60, 62], [⟨.ge, 0, 79⟩, ⟨.le, 0, 80⟩, ⟨.ge, 1, 79⟩, ⟨.le, 1, 80⟩, ⟨.ge, 2, 79⟩, ⟨.le, 2, 80⟩, ⟨.ge, 3, 79⟩, ⟨.le, 3, 80⟩, ⟨.ge, 4, 79⟩, ⟨.le, 4, 80⟩, ⟨.ge, 5, 79⟩, ⟨.le, 5, 80⟩, ⟨.ge, 6, 81⟩, ⟨.le, 6, 26⟩, ⟨.ge, 7, 81⟩, ⟨.le, 7, 26⟩, ⟨.ge, 8, 81⟩, ⟨.le, 8, 26⟩, ⟨.ge, 9, 23⟩, ⟨.le, 9, 82⟩, ⟨.ge, 10, 23⟩, ⟨.le, 10, 83⟩, ⟨.ge, 11, 84⟩, ⟨.le, 11, 85⟩, ⟨.ge, 74, 86⟩, ⟨.le, 74, 80⟩, ⟨.ge, 73, 87⟩, ⟨.le, 73, 88⟩, ⟨.ge, 78, 84⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 41, 42, 43, 49, 50, 51, 35, 36, 37, 44, 45, 46, 52, 53, 54, 38, 39, 40, 47, 48, 55, 56, 57, 58, 59, 60, 61, 62, 80, 81, 82, 83, 84, 72, 73, 74, 75, 76, 77, 70, 85, 86, 87, 88, 63, 64, 65, 66, 67, 68, 69, 71, 78, 79]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
