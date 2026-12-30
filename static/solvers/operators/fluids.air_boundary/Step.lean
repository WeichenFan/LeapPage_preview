import LeapLib.Compiler.KernelIRRefinement
import LeapLib.Compiler.LawProof
open LeapLib.Law LeapLib.Law.Ptx
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

/-- The law. -/
def g : Graph := ⟨21, 2, [
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 0 23,
    .bin .add 1 24,
    .bin .add 2 25,
    .bin .add 3 26,
    .bin .add 4 27,
    .bin .add 5 28,
    .bin .add 6 29,
    .bin .add 7 30,
    .bin .add 8 31,
    .bin .add 9 32,
    .bin .add 10 33,
    .bin .add 11 34,
    .bin .add 12 35,
    .bin .add 13 36,
    .bin .add 14 37,
    .bin .add 15 38,
    .bin .add 16 39,
    .bin .add 17 40,
    .bin .add 18 41,
    .bin .mul 22 42,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 21 44,
    .una .rcp 45,
    .bin .add 0 43,
    .bin .sub 45 23,
    .bin .mul 1 48,
    .bin .add 47 49,
    .bin .mul 46 50,
    .bin .add 0 51,
    .lit 0xc7efffffe0000000 (-340282346638528859811704183484516925440) 1,
    .lit 0x47efffffe0000000 (340282346638528859811704183484516925440) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 51, 52], [⟨.ge, 0, 53⟩, ⟨.le, 0, 54⟩, ⟨.ge, 1, 53⟩, ⟨.le, 1, 54⟩, ⟨.ge, 2, 53⟩, ⟨.le, 2, 54⟩, ⟨.ge, 3, 53⟩, ⟨.le, 3, 54⟩, ⟨.ge, 4, 53⟩, ⟨.le, 4, 54⟩, ⟨.ge, 5, 53⟩, ⟨.le, 5, 54⟩, ⟨.ge, 6, 53⟩, ⟨.le, 6, 54⟩, ⟨.ge, 7, 53⟩, ⟨.le, 7, 54⟩, ⟨.ge, 8, 53⟩, ⟨.le, 8, 54⟩, ⟨.ge, 9, 53⟩, ⟨.le, 9, 54⟩, ⟨.ge, 10, 53⟩, ⟨.le, 10, 54⟩, ⟨.ge, 11, 53⟩, ⟨.le, 11, 54⟩, ⟨.ge, 12, 53⟩, ⟨.le, 12, 54⟩, ⟨.ge, 13, 53⟩, ⟨.le, 13, 54⟩, ⟨.ge, 14, 53⟩, ⟨.le, 14, 54⟩, ⟨.ge, 15, 53⟩, ⟨.le, 15, 54⟩, ⟨.ge, 16, 53⟩, ⟨.le, 16, 54⟩, ⟨.ge, 17, 53⟩, ⟨.le, 17, 54⟩, ⟨.ge, 18, 53⟩, ⟨.le, 18, 54⟩, ⟨.ge, 21, 55⟩, ⟨.le, 21, 23⟩, ⟨.ge, 22, 53⟩, ⟨.le, 22, 54⟩]⟩

/-- The kernel in the PTX text. -/
def K : Kernel := ⟨0, 4, 195, 239, 68, [
  ⟨none, false, [
    .param32 9 0,
    .param32 8 1,
    .param64 1 2,
    .param64 2 3,
    .special 10 .ctaid,
    .special 11 .ntid,
    .special 12 .tid,
    .mad32 1 10 11 12,
    .setpR .ge 1 1 9], .bra 1 5⟩,
  ⟨none, false, [
    .cvta 5 1,
    .madw 7 1 168 5,
    .ldF 26 7 0,
    .ldF 27 7 8,
    .ldF 28 7 16,
    .ldF 29 7 24,
    .ldF 30 7 32,
    .ldF 31 7 40,
    .ldF 32 7 48,
    .ldF 33 7 56,
    .ldF 34 7 64,
    .ldF 35 7 72,
    .ldF 36 7 80,
    .ldF 37 7 88,
    .ldF 38 7 96,
    .ldF 39 7 104,
    .ldF 40 7 112,
    .ldF 41 7 120,
    .ldF 42 7 128,
    .ldF 43 7 136,
    .ldF 44 7 144,
    .ldF 237 7 152,
    .ldF 238 7 160,
    .cvta 30 2,
    .madw 32 1 16 30,
    .ldF 47 32 0,
    .ldF 48 32 8,
    .immF 211 4607182418800017408,
    .bin .add 49 26 211,
    .bin .add 52 27 49,
    .bin .add 55 28 52,
    .bin .add 58 29 55,
    .bin .add 61 30 58,
    .bin .add 64 31 61,
    .bin .add 67 32 64,
    .bin .add 70 33 67,
    .bin .add 73 34 70,
    .bin .add 76 35 73,
    .bin .add 79 36 76,
    .bin .add 82 37 79,
    .bin .add 85 38 82,
    .bin .add 88 39 85,
    .bin .add 91 40 88,
    .bin .add 94 41 91,
    .bin .add 97 42 94,
    .bin .add 100 43 97,
    .bin .add 103 44 100,
    .bin .mul 106 48 103,
    .immF 111 4611686018427387904,
    .bin .mul 109 47 111,
    .una .rcp 112 109,
    .bin .add 114 26 106,
    .bin .sub 117 109 211,
    .bin .mul 120 27 117,
    .bin .add 123 114 120,
    .bin .mul 126 112 123,
    .bin .add 129 26 126,
    .immF 213 14407015207421345792,
    .bit .ge 15 26 213,
    .imm32 194 1,
    .and32 16 194 15,
    .immF 215 5183643170566569984,
    .bit .le 19 26 215,
    .and32 20 16 19,
    .bit .ge 23 27 213,
    .and32 24 20 23,
    .bit .le 27 27 215,
    .and32 28 24 27,
    .bit .ge 31 28 213,
    .and32 32 28 31,
    .bit .le 35 28 215,
    .and32 36 32 35,
    .bit .ge 39 29 213,
    .and32 40 36 39,
    .bit .le 43 29 215,
    .and32 44 40 43,
    .bit .ge 47 30 213,
    .and32 48 44 47,
    .bit .le 51 30 215,
    .and32 52 48 51,
    .bit .ge 55 31 213,
    .and32 56 52 55,
    .bit .le 59 31 215,
    .and32 60 56 59,
    .bit .ge 63 32 213,
    .and32 64 60 63,
    .bit .le 67 32 215,
    .and32 68 64 67,
    .bit .ge 71 33 213,
    .and32 72 68 71,
    .bit .le 75 33 215,
    .and32 76 72 75,
    .bit .ge 79 34 213,
    .and32 80 76 79,
    .bit .le 83 34 215,
    .and32 84 80 83,
    .bit .ge 87 35 213,
    .and32 88 84 87,
    .bit .le 91 35 215,
    .and32 92 88 91,
    .bit .ge 95 36 213,
    .and32 96 92 95,
    .bit .le 99 36 215,
    .and32 100 96 99,
    .bit .ge 103 37 213,
    .and32 104 100 103,
    .bit .le 107 37 215,
    .and32 108 104 107,
    .bit .ge 111 38 213,
    .and32 112 108 111,
    .bit .le 115 38 215,
    .and32 116 112 115,
    .bit .ge 119 39 213,
    .and32 120 116 119,
    .bit .le 123 39 215,
    .and32 124 120 123,
    .bit .ge 127 40 213,
    .and32 128 124 127,
    .bit .le 131 40 215,
    .and32 132 128 131,
    .bit .ge 135 41 213,
    .and32 136 132 135,
    .bit .le 139 41 215,
    .and32 140 136 139,
    .bit .ge 143 42 213,
    .and32 144 140 143,
    .bit .le 147 42 215,
    .and32 148 144 147,
    .bit .ge 151 43 213,
    .and32 152 148 151,
    .bit .le 155 43 215,
    .and32 156 152 155,
    .bit .ge 159 44 213,
    .and32 160 156 159,
    .bit .le 163 44 215,
    .and32 164 160 163,
    .immF 209 4602678819172646912,
    .bit .ge 167 47 209,
    .and32 168 164 167,
    .bit .le 171 47 211,
    .and32 172 168 171,
    .bit .ge 175 48 213,
    .and32 176 172 175,
    .bit .le 179 48 215,
    .and32 180 176 179,
    .setpK .lt 2 8 1], .bra 2 4⟩,
  ⟨none, false, [
    .imm32 194 1,
    .imm32 192 0], .next⟩,
  ⟨some 3, true, [
    .and32 194 194 180,
    .add32 192 192 1,
    .setpR .lt 3 192 8,
    .movF 237 126,
    .movF 238 129], .bra 3 3⟩,
  ⟨some 4, false, [
    .param64 67 5,
    .param64 66 4,
    .cvta 36 66,
    .madw 38 1 168 36,
    .cvta 40 67,
    .madw 42 1 4 40,
    .stF 38 0 26,
    .stF 38 8 27,
    .stF 38 16 28,
    .stF 38 24 29,
    .stF 38 32 30,
    .stF 38 40 31,
    .stF 38 48 32,
    .stF 38 56 33,
    .stF 38 64 34,
    .stF 38 72 35,
    .stF 38 80 36,
    .stF 38 88 37,
    .stF 38 96 38,
    .stF 38 104 39,
    .stF 38 112 40,
    .stF 38 120 41,
    .stF 38 128 42,
    .stF 38 136 43,
    .stF 38 144 44,
    .stF 38 152 237,
    .stF 38 160 238,
    .st32 42 0 194], .next⟩,
  ⟨some 5, false, [
    ], .ret⟩]⟩

def c : Cert := ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55],
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 0, 21, 22, 0, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 0, 45, 46, 47, 48, 49, 50, 51, 52, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 14, 0, 15, 0, 16, 0, 17, 0, 18, 0, 19, 0, 20, 0, 21, 0, 22, 0, 23, 0, 24, 0, 25, 0, 26, 0, 27, 0, 28, 0, 29, 0, 30, 0, 31, 0, 32, 0, 33, 0, 34, 0, 35, 0, 36, 0, 37, 0, 0, 38, 0, 39, 0, 40, 0, 41, 0, 0],
  [0, 0],
  [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  []],
  ⟨[(126, (.val 51)), (129, (.val 52)), (26, (.val 0)), (27, (.val 1)), (28, (.val 2)), (29, (.val 3)), (30, (.val 4)), (31, (.val 5)), (32, (.val 6)), (33, (.val 7)), (34, (.val 8)), (35, (.val 9)), (36, (.val 10)), (37, (.val 11)), (38, (.val 12)), (39, (.val 13)), (40, (.val 14)), (41, (.val 15)), (42, (.val 16)), (43, (.val 17)), (44, (.val 18))], [(194, (.flg true 0)), (180, (.flg false 4398046511103)), (192, (.ctr 0)), (8, .TT), (1, .env)], []⟩,
  ⟨[(26, (.val 0)), (27, (.val 1)), (28, (.val 2)), (29, (.val 3)), (30, (.val 4)), (31, (.val 5)), (32, (.val 6)), (33, (.val 7)), (34, (.val 8)), (35, (.val 9)), (36, (.val 10)), (37, (.val 11)), (38, (.val 12)), (39, (.val 13)), (40, (.val 14)), (41, (.val 15)), (42, (.val 16)), (43, (.val 17)), (44, (.val 18)), (237, (.val 19)), (238, (.val 20))], [(1, .env), (194, (.flg true 0))], []⟩⟩

theorem wf : g.wf = true := by decide +kernel
def rooms : List (Nat × Nat) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem core0 (s0 n0 : ℝ)
    (en0 : n0 = s0)
    : n0 = s0 := by
  have h2 : n0 = s0 := by linear_combination en0
  exact h2

/-- fluid population 0 is unchanged -/
def Fact0 (s u n : Nat → ℝ) : Prop := (n 0) = (s 0)

theorem fact0 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact0 s u (g.stepR u s) := by
  unfold Fact0
  rw [← (Graph.state wf s u 0 rfl)]
  exact core0 (g.valR s u 0) _ rfl

theorem core1 (s1 n1 : ℝ)
    (en1 : n1 = s1)
    : n1 = s1 := by
  have h2 : n1 = s1 := by linear_combination en1
  exact h2

/-- fluid population 1 is unchanged -/
def Fact1 (s u n : Nat → ℝ) : Prop := (n 1) = (s 1)

theorem fact1 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact1 s u (g.stepR u s) := by
  unfold Fact1
  rw [← (Graph.state wf s u 1 rfl)]
  exact core1 (g.valR s u 1) _ rfl

theorem core2 (s2 n2 : ℝ)
    (en2 : n2 = s2)
    : n2 = s2 := by
  have h2 : n2 = s2 := by linear_combination en2
  exact h2

/-- fluid population 2 is unchanged -/
def Fact2 (s u n : Nat → ℝ) : Prop := (n 2) = (s 2)

theorem fact2 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact2 s u (g.stepR u s) := by
  unfold Fact2
  rw [← (Graph.state wf s u 2 rfl)]
  exact core2 (g.valR s u 2) _ rfl

theorem core3 (s3 n3 : ℝ)
    (en3 : n3 = s3)
    : n3 = s3 := by
  have h2 : n3 = s3 := by linear_combination en3
  exact h2

/-- fluid population 3 is unchanged -/
def Fact3 (s u n : Nat → ℝ) : Prop := (n 3) = (s 3)

theorem fact3 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact3 s u (g.stepR u s) := by
  unfold Fact3
  rw [← (Graph.state wf s u 3 rfl)]
  exact core3 (g.valR s u 3) _ rfl

theorem core4 (s4 n4 : ℝ)
    (en4 : n4 = s4)
    : n4 = s4 := by
  have h2 : n4 = s4 := by linear_combination en4
  exact h2

/-- fluid population 4 is unchanged -/
def Fact4 (s u n : Nat → ℝ) : Prop := (n 4) = (s 4)

theorem fact4 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact4 s u (g.stepR u s) := by
  unfold Fact4
  rw [← (Graph.state wf s u 4 rfl)]
  exact core4 (g.valR s u 4) _ rfl

theorem core5 (s5 n5 : ℝ)
    (en5 : n5 = s5)
    : n5 = s5 := by
  have h2 : n5 = s5 := by linear_combination en5
  exact h2

/-- fluid population 5 is unchanged -/
def Fact5 (s u n : Nat → ℝ) : Prop := (n 5) = (s 5)

theorem fact5 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact5 s u (g.stepR u s) := by
  unfold Fact5
  rw [← (Graph.state wf s u 5 rfl)]
  exact core5 (g.valR s u 5) _ rfl

theorem core6 (s6 n6 : ℝ)
    (en6 : n6 = s6)
    : n6 = s6 := by
  have h2 : n6 = s6 := by linear_combination en6
  exact h2

/-- fluid population 6 is unchanged -/
def Fact6 (s u n : Nat → ℝ) : Prop := (n 6) = (s 6)

theorem fact6 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact6 s u (g.stepR u s) := by
  unfold Fact6
  rw [← (Graph.state wf s u 6 rfl)]
  exact core6 (g.valR s u 6) _ rfl

theorem core7 (s7 n7 : ℝ)
    (en7 : n7 = s7)
    : n7 = s7 := by
  have h2 : n7 = s7 := by linear_combination en7
  exact h2

/-- fluid population 7 is unchanged -/
def Fact7 (s u n : Nat → ℝ) : Prop := (n 7) = (s 7)

theorem fact7 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact7 s u (g.stepR u s) := by
  unfold Fact7
  rw [← (Graph.state wf s u 7 rfl)]
  exact core7 (g.valR s u 7) _ rfl

theorem core8 (s8 n8 : ℝ)
    (en8 : n8 = s8)
    : n8 = s8 := by
  have h2 : n8 = s8 := by linear_combination en8
  exact h2

/-- fluid population 8 is unchanged -/
def Fact8 (s u n : Nat → ℝ) : Prop := (n 8) = (s 8)

theorem fact8 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact8 s u (g.stepR u s) := by
  unfold Fact8
  rw [← (Graph.state wf s u 8 rfl)]
  exact core8 (g.valR s u 8) _ rfl

theorem core9 (s9 n9 : ℝ)
    (en9 : n9 = s9)
    : n9 = s9 := by
  have h2 : n9 = s9 := by linear_combination en9
  exact h2

/-- fluid population 9 is unchanged -/
def Fact9 (s u n : Nat → ℝ) : Prop := (n 9) = (s 9)

theorem fact9 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact9 s u (g.stepR u s) := by
  unfold Fact9
  rw [← (Graph.state wf s u 9 rfl)]
  exact core9 (g.valR s u 9) _ rfl

theorem core10 (s10 n10 : ℝ)
    (en10 : n10 = s10)
    : n10 = s10 := by
  have h2 : n10 = s10 := by linear_combination en10
  exact h2

/-- fluid population 10 is unchanged -/
def Fact10 (s u n : Nat → ℝ) : Prop := (n 10) = (s 10)

theorem fact10 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact10 s u (g.stepR u s) := by
  unfold Fact10
  rw [← (Graph.state wf s u 10 rfl)]
  exact core10 (g.valR s u 10) _ rfl

theorem core11 (s11 n11 : ℝ)
    (en11 : n11 = s11)
    : n11 = s11 := by
  have h2 : n11 = s11 := by linear_combination en11
  exact h2

/-- fluid population 11 is unchanged -/
def Fact11 (s u n : Nat → ℝ) : Prop := (n 11) = (s 11)

theorem fact11 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact11 s u (g.stepR u s) := by
  unfold Fact11
  rw [← (Graph.state wf s u 11 rfl)]
  exact core11 (g.valR s u 11) _ rfl

theorem core12 (s12 n12 : ℝ)
    (en12 : n12 = s12)
    : n12 = s12 := by
  have h2 : n12 = s12 := by linear_combination en12
  exact h2

/-- fluid population 12 is unchanged -/
def Fact12 (s u n : Nat → ℝ) : Prop := (n 12) = (s 12)

theorem fact12 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact12 s u (g.stepR u s) := by
  unfold Fact12
  rw [← (Graph.state wf s u 12 rfl)]
  exact core12 (g.valR s u 12) _ rfl

theorem core13 (s13 n13 : ℝ)
    (en13 : n13 = s13)
    : n13 = s13 := by
  have h2 : n13 = s13 := by linear_combination en13
  exact h2

/-- fluid population 13 is unchanged -/
def Fact13 (s u n : Nat → ℝ) : Prop := (n 13) = (s 13)

theorem fact13 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact13 s u (g.stepR u s) := by
  unfold Fact13
  rw [← (Graph.state wf s u 13 rfl)]
  exact core13 (g.valR s u 13) _ rfl

theorem core14 (s14 n14 : ℝ)
    (en14 : n14 = s14)
    : n14 = s14 := by
  have h2 : n14 = s14 := by linear_combination en14
  exact h2

/-- fluid population 14 is unchanged -/
def Fact14 (s u n : Nat → ℝ) : Prop := (n 14) = (s 14)

theorem fact14 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact14 s u (g.stepR u s) := by
  unfold Fact14
  rw [← (Graph.state wf s u 14 rfl)]
  exact core14 (g.valR s u 14) _ rfl

theorem core15 (s15 n15 : ℝ)
    (en15 : n15 = s15)
    : n15 = s15 := by
  have h2 : n15 = s15 := by linear_combination en15
  exact h2

/-- fluid population 15 is unchanged -/
def Fact15 (s u n : Nat → ℝ) : Prop := (n 15) = (s 15)

theorem fact15 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact15 s u (g.stepR u s) := by
  unfold Fact15
  rw [← (Graph.state wf s u 15 rfl)]
  exact core15 (g.valR s u 15) _ rfl

theorem core16 (s16 n16 : ℝ)
    (en16 : n16 = s16)
    : n16 = s16 := by
  have h2 : n16 = s16 := by linear_combination en16
  exact h2

/-- fluid population 16 is unchanged -/
def Fact16 (s u n : Nat → ℝ) : Prop := (n 16) = (s 16)

theorem fact16 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact16 s u (g.stepR u s) := by
  unfold Fact16
  rw [← (Graph.state wf s u 16 rfl)]
  exact core16 (g.valR s u 16) _ rfl

theorem core17 (s17 n17 : ℝ)
    (en17 : n17 = s17)
    : n17 = s17 := by
  have h2 : n17 = s17 := by linear_combination en17
  exact h2

/-- fluid population 17 is unchanged -/
def Fact17 (s u n : Nat → ℝ) : Prop := (n 17) = (s 17)

theorem fact17 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact17 s u (g.stepR u s) := by
  unfold Fact17
  rw [← (Graph.state wf s u 17 rfl)]
  exact core17 (g.valR s u 17) _ rfl

theorem core18 (s18 n18 : ℝ)
    (en18 : n18 = s18)
    : n18 = s18 := by
  have h2 : n18 = s18 := by linear_combination en18
  exact h2

/-- fluid population 18 is unchanged -/
def Fact18 (s u n : Nat → ℝ) : Prop := (n 18) = (s 18)

theorem fact18 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact18 s u (g.stepR u s) := by
  unfold Fact18
  rw [← (Graph.state wf s u 18 rfl)]
  exact core18 (g.valR s u 18) _ rfl

theorem core19 (u0 x55 y0 y1 y2 : ℝ)
    (ex55 : x55 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g38 : x55 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (u0 * y1))
    : y0 ≤ y2 := by
  have h0 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g38 - ex55
  have h2 : y2 = 2*u0 := by linear_combination ey2 + (u0)*ey1
  have h3 : (0:ℝ) ≤ -1 + 2*u0 := by linear_combination 2*h0
  have h4 : y0 ≤ y2 := by linear_combination h3 + ey0 - h2
  exact h4

/-- reciprocal argument is at least one -/
def Fact19 (s u n : Nat → ℝ) : Prop := (1:ℝ) ≤ ((u 0) * (2:ℝ))

theorem fact19 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact19 s u (g.stepR u s) := by
  unfold Fact19
  rw [← (Graph.input wf s u 0 21 rfl rfl)]
  exact core19 (g.valR s u 21) (g.valR s u 55) (1:ℝ) (2:ℝ) _ (Graph.row wf s u 32 55 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 38 ⟨.ge, 21, 55⟩ rfl) (by norm_num) (by norm_num) rfl

theorem core20 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 u0 u1 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x55 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 : ℝ)
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (s0 + x23))
    (ex25 : x25 = (s1 + x24))
    (ex26 : x26 = (s2 + x25))
    (ex27 : x27 = (s3 + x26))
    (ex28 : x28 = (s4 + x27))
    (ex29 : x29 = (s5 + x28))
    (ex30 : x30 = (s6 + x29))
    (ex31 : x31 = (s7 + x30))
    (ex32 : x32 = (s8 + x31))
    (ex33 : x33 = (s9 + x32))
    (ex34 : x34 = (s10 + x33))
    (ex35 : x35 = (s11 + x34))
    (ex36 : x36 = (s12 + x35))
    (ex37 : x37 = (s13 + x36))
    (ex38 : x38 = (s14 + x37))
    (ex39 : x39 = (s15 + x38))
    (ex40 : x40 = (s16 + x39))
    (ex41 : x41 = (s17 + x40))
    (ex42 : x42 = (s18 + x41))
    (ex43 : x43 = (u1 * x42))
    (ex44 : x44 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = (u0 * x44))
    (ex46 : x46 = x45⁻¹)
    (ex47 : x47 = (s0 + x43))
    (ex48 : x48 = (x45 - x23))
    (ex49 : x49 = (s1 * x48))
    (ex50 : x50 = (x47 + x49))
    (ex51 : x51 = (x46 * x50))
    (ex55 : x55 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g38 : x55 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (x51 - s1))
    (ey1 : y1 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (s0 + y1))
    (ey3 : y3 = (s1 + y2))
    (ey4 : y4 = (s2 + y3))
    (ey5 : y5 = (s3 + y4))
    (ey6 : y6 = (s4 + y5))
    (ey7 : y7 = (s5 + y6))
    (ey8 : y8 = (s6 + y7))
    (ey9 : y9 = (s7 + y8))
    (ey10 : y10 = (s8 + y9))
    (ey11 : y11 = (s9 + y10))
    (ey12 : y12 = (s10 + y11))
    (ey13 : y13 = (s11 + y12))
    (ey14 : y14 = (s12 + y13))
    (ey15 : y15 = (s13 + y14))
    (ey16 : y16 = (s14 + y15))
    (ey17 : y17 = (s15 + y16))
    (ey18 : y18 = (s16 + y17))
    (ey19 : y19 = (s17 + y18))
    (ey20 : y20 = (s18 + y19))
    (ey21 : y21 = (u1 * y20))
    (ey22 : y22 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey23 : y23 = (u0 * y22))
    (ey24 : y24 = y23⁻¹)
    (ey25 : y25 = (s0 + y21))
    (ey26 : y26 = (y25 - s1))
    (ey27 : y27 = (y24 * y26))
    : y0 = y27 := by
  have h38 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g38 - ex55
  have h42 : x45 = 2*u0 := by linear_combination ex45 + (u0)*ex44
  have h43 : x48 = -1 + 2*u0 := by linear_combination ex48 + h42 - ex23
  have h44 : x49 = -s1 + 2*s1*u0 := by linear_combination ex49 + (s1)*h43
  have h45 : x24 = 1 + s0 := by linear_combination ex24 + ex23
  have h46 : x25 = 1 + s0 + s1 := by linear_combination ex25 + h45
  have h47 : x26 = 1 + s0 + s1 + s2 := by linear_combination ex26 + h46
  have h48 : x27 = 1 + s0 + s1 + s2 + s3 := by linear_combination ex27 + h47
  have h49 : x28 = 1 + s0 + s1 + s2 + s3 + s4 := by linear_combination ex28 + h48
  have h50 : x29 = 1 + s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ex29 + h49
  have h51 : x30 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ex30 + h50
  have h52 : x31 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ex31 + h51
  have h53 : x32 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 := by linear_combination ex32 + h52
  have h54 : x33 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex33 + h53
  have h55 : x34 = 1 + s0 + s1 + s10 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex34 + h54
  have h56 : x35 = 1 + s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex35 + h55
  have h57 : x36 = 1 + s0 + s1 + s10 + s11 + s12 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex36 + h56
  have h58 : x37 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex37 + h57
  have h59 : x38 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex38 + h58
  have h60 : x39 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex39 + h59
  have h61 : x40 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex40 + h60
  have h62 : x41 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex41 + h61
  have h63 : x42 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s18 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex42 + h62
  have h64 : x43 = s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex43 + (u1)*h63
  have h65 : x47 = s0 + s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex47 + h64
  have h66 : x50 = s0 + s0*u1 - s1 + 2*s1*u0 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex50 + h65 + h44
  have h67 : x51 = s0*u1*x46 + s0*x46 + 2*s1*u0*x46 + s1*u1*x46 - s1*x46 + s10*u1*x46 + s11*u1*x46 + s12*u1*x46 + s13*u1*x46 + s14*u1*x46 + s15*u1*x46 + s16*u1*x46 + s17*u1*x46 + s18*u1*x46 + s2*u1*x46 + s3*u1*x46 + s4*u1*x46 + s5*u1*x46 + s6*u1*x46 + s7*u1*x46 + s8*u1*x46 + s9*u1*x46 + u1*x46 := by linear_combination ex51 + (x46)*h66
  have h68 : y2 = 1 + s0 := by linear_combination ey2 + ey1
  have h69 : y3 = 1 + s0 + s1 := by linear_combination ey3 + h68
  have h70 : y4 = 1 + s0 + s1 + s2 := by linear_combination ey4 + h69
  have h71 : y5 = 1 + s0 + s1 + s2 + s3 := by linear_combination ey5 + h70
  have h72 : y6 = 1 + s0 + s1 + s2 + s3 + s4 := by linear_combination ey6 + h71
  have h73 : y7 = 1 + s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ey7 + h72
  have h74 : y8 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ey8 + h73
  have h75 : y9 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ey9 + h74
  have h76 : y10 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 := by linear_combination ey10 + h75
  have h77 : y11 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey11 + h76
  have h78 : y12 = 1 + s0 + s1 + s10 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey12 + h77
  have h79 : y13 = 1 + s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey13 + h78
  have h80 : y14 = 1 + s0 + s1 + s10 + s11 + s12 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey14 + h79
  have h81 : y15 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey15 + h80
  have h82 : y16 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey16 + h81
  have h83 : y17 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey17 + h82
  have h84 : y18 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey18 + h83
  have h85 : y19 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey19 + h84
  have h86 : y20 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s18 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey20 + h85
  have h87 : y21 = s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ey21 + (u1)*h86
  have h88 : y25 = s0 + s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ey25 + h87
  have h89 : y26 = s0 + s0*u1 - s1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ey26 + h88
  have h90 : y0 = s0*u1*x46 + s0*x46 - s1 + 2*s1*u0*x46 + s1*u1*x46 - s1*x46 + s10*u1*x46 + s11*u1*x46 + s12*u1*x46 + s13*u1*x46 + s14*u1*x46 + s15*u1*x46 + s16*u1*x46 + s17*u1*x46 + s18*u1*x46 + s2*u1*x46 + s3*u1*x46 + s4*u1*x46 + s5*u1*x46 + s6*u1*x46 + s7*u1*x46 + s8*u1*x46 + s9*u1*x46 + u1*x46 := by linear_combination ey0 + h67
  have h91 : y23 = 2*u0 := by linear_combination ey23 + (u0)*ey22
  have h92 : y23 = x45 := by linear_combination h91 - h42
  have h93 : y24 = x46 := ey24.trans ((congrArg Inv.inv h92).trans ex46.symm)
  have h94 : y27 = s0*u1*x46 + s0*x46 + s1*u1*x46 - s1*x46 + s10*u1*x46 + s11*u1*x46 + s12*u1*x46 + s13*u1*x46 + s14*u1*x46 + s15*u1*x46 + s16*u1*x46 + s17*u1*x46 + s18*u1*x46 + s2*u1*x46 + s3*u1*x46 + s4*u1*x46 + s5*u1*x46 + s6*u1*x46 + s7*u1*x46 + s8*u1*x46 + s9*u1*x46 + u1*x46 := by linear_combination ey27 + (y26)*h93 + (x46)*h89
  have h95 : (0:ℝ) < u0 := by linear_combination h38
  have h96 : (0:ℝ) < x44 := by linear_combination -ex44
  have h97 : (0:ℝ) < x45 := by linear_combination (mul_pos h95 h96) - ex45
  have h98 : (0:ℝ) < 2*u0 := by linear_combination h97 + h42
  have h99 : (2*u0)*x46 = 1 := by linear_combination (rcp_rel ex46 h97.ne') + (-x46)*h42
  have h100 : 1 - 2*u0*x46 = 0 := zero_of_mul (pow_pos h98 1).ne' (by linear_combination ((-2*u0)*(2*u0)^(0:ℕ)*(((2*u0)*x46)^(0:ℕ)))*h99)
  have h101 : -s1 + 2*s1*u0*x46 = 0 := by linear_combination (-s1)*h100
  have h102 : y0 = y27 := by linear_combination h90 - h94 + h101
  exact h102

/-- solid return relative to incoming population -/
def Fact20 (s u n : Nat → ℝ) : Prop := ((n 19) - (s 1)) = (((u 0) * (2:ℝ))⁻¹ * (((s 0) + ((u 1) * ((s 18) + ((s 17) + ((s 16) + ((s 15) + ((s 14) + ((s 13) + ((s 12) + ((s 11) + ((s 10) + ((s 9) + ((s 8) + ((s 7) + ((s 6) + ((s 5) + ((s 4) + ((s 3) + ((s 2) + ((s 1) + ((s 0) + (1:ℝ)))))))))))))))))))))) - (s 1)))

theorem fact20 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact20 s u (g.stepR u s) := by
  unfold Fact20
  rw [← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 0 21 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 1 22 rfl rfl), ← (Graph.state wf s u 18 rfl), ← (Graph.state wf s u 17 rfl), ← (Graph.state wf s u 16 rfl), ← (Graph.state wf s u 15 rfl), ← (Graph.state wf s u 14 rfl), ← (Graph.state wf s u 13 rfl), ← (Graph.state wf s u 12 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl)]
  exact core20 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 55) _ (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ (Graph.row wf s u 0 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 24 (.bin .add 0 23) rfl rfl) (Graph.row wf s u 2 25 (.bin .add 1 24) rfl rfl) (Graph.row wf s u 3 26 (.bin .add 2 25) rfl rfl) (Graph.row wf s u 4 27 (.bin .add 3 26) rfl rfl) (Graph.row wf s u 5 28 (.bin .add 4 27) rfl rfl) (Graph.row wf s u 6 29 (.bin .add 5 28) rfl rfl) (Graph.row wf s u 7 30 (.bin .add 6 29) rfl rfl) (Graph.row wf s u 8 31 (.bin .add 7 30) rfl rfl) (Graph.row wf s u 9 32 (.bin .add 8 31) rfl rfl) (Graph.row wf s u 10 33 (.bin .add 9 32) rfl rfl) (Graph.row wf s u 11 34 (.bin .add 10 33) rfl rfl) (Graph.row wf s u 12 35 (.bin .add 11 34) rfl rfl) (Graph.row wf s u 13 36 (.bin .add 12 35) rfl rfl) (Graph.row wf s u 14 37 (.bin .add 13 36) rfl rfl) (Graph.row wf s u 15 38 (.bin .add 14 37) rfl rfl) (Graph.row wf s u 16 39 (.bin .add 15 38) rfl rfl) (Graph.row wf s u 17 40 (.bin .add 16 39) rfl rfl) (Graph.row wf s u 18 41 (.bin .add 17 40) rfl rfl) (Graph.row wf s u 19 42 (.bin .add 18 41) rfl rfl) (Graph.row wf s u 20 43 (.bin .mul 22 42) rfl rfl) (Graph.row wf s u 21 44 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 22 45 (.bin .mul 21 44) rfl rfl) (Graph.row wf s u 23 46 (.una .rcp 45) rfl rfl) (Graph.row wf s u 24 47 (.bin .add 0 43) rfl rfl) (Graph.row wf s u 25 48 (.bin .sub 45 23) rfl rfl) (Graph.row wf s u 26 49 (.bin .mul 1 48) rfl rfl) (Graph.row wf s u 27 50 (.bin .add 47 49) rfl rfl) (Graph.row wf s u 28 51 (.bin .mul 46 50) rfl rfl) (Graph.row wf s u 32 55 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 38 ⟨.ge, 21, 55⟩ rfl) rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl

theorem core21 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 u0 u1 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x55 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 : ℝ)
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (s0 + x23))
    (ex25 : x25 = (s1 + x24))
    (ex26 : x26 = (s2 + x25))
    (ex27 : x27 = (s3 + x26))
    (ex28 : x28 = (s4 + x27))
    (ex29 : x29 = (s5 + x28))
    (ex30 : x30 = (s6 + x29))
    (ex31 : x31 = (s7 + x30))
    (ex32 : x32 = (s8 + x31))
    (ex33 : x33 = (s9 + x32))
    (ex34 : x34 = (s10 + x33))
    (ex35 : x35 = (s11 + x34))
    (ex36 : x36 = (s12 + x35))
    (ex37 : x37 = (s13 + x36))
    (ex38 : x38 = (s14 + x37))
    (ex39 : x39 = (s15 + x38))
    (ex40 : x40 = (s16 + x39))
    (ex41 : x41 = (s17 + x40))
    (ex42 : x42 = (s18 + x41))
    (ex43 : x43 = (u1 * x42))
    (ex44 : x44 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = (u0 * x44))
    (ex46 : x46 = x45⁻¹)
    (ex47 : x47 = (s0 + x43))
    (ex48 : x48 = (x45 - x23))
    (ex49 : x49 = (s1 * x48))
    (ex50 : x50 = (x47 + x49))
    (ex51 : x51 = (x46 * x50))
    (ex55 : x55 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g38 : x55 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (u0 * y0))
    (ey2 : y2 = (x51 * y1))
    (ey3 : y3 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey4 : y4 = (s0 + y3))
    (ey5 : y5 = (s1 + y4))
    (ey6 : y6 = (s2 + y5))
    (ey7 : y7 = (s3 + y6))
    (ey8 : y8 = (s4 + y7))
    (ey9 : y9 = (s5 + y8))
    (ey10 : y10 = (s6 + y9))
    (ey11 : y11 = (s7 + y10))
    (ey12 : y12 = (s8 + y11))
    (ey13 : y13 = (s9 + y12))
    (ey14 : y14 = (s10 + y13))
    (ey15 : y15 = (s11 + y14))
    (ey16 : y16 = (s12 + y15))
    (ey17 : y17 = (s13 + y16))
    (ey18 : y18 = (s14 + y17))
    (ey19 : y19 = (s15 + y18))
    (ey20 : y20 = (s16 + y19))
    (ey21 : y21 = (s17 + y20))
    (ey22 : y22 = (s18 + y21))
    (ey23 : y23 = (u1 * y22))
    (ey24 : y24 = (s0 + y23))
    (ey25 : y25 = (y1 - y3))
    (ey26 : y26 = (s1 * y25))
    (ey27 : y27 = (y24 + y26))
    : y2 = y27 := by
  have bd0 : (1/2:ℝ) ≤ u0 := by linear_combination g38 - ex55
  have bd1 : (2:ℝ) ≤ x44 := by rw [ex44]; norm_num
  have bd2 : 0 ≤ (2:ℝ) := by norm_num
  have bd3 : 0 ≤ (1/2:ℝ) := by norm_num
  have bd4 : 0 ≤ u0 := bd3.trans bd0
  have bd5 : (1:ℝ) = (1/2:ℝ) * (2:ℝ) := by norm_num
  have bd6 : (1:ℝ) ≤ x45 := bd5.trans_le ((mul_le_mul bd0 bd1 bd2 bd4).trans_eq ex45.symm)
  have bd7 : 0 < (1:ℝ) := by norm_num
  have bd8 : 0 < x45 := lt_of_lt_of_le bd7 bd6
  have bd9 : x45 * x46 = 1 := by rw [ex46]; exact mul_inv_cancel₀ bd8.ne'
  have bd10 : x45 = 2*u0 := by norm_num [ex45, ex44] <;> ring
  have bd11 : (2*u0) * x46 = 1 := by rw [← bd10, ex46]; exact mul_inv_cancel₀ bd8.ne'
  norm_num at ex23 ey0 ey3
  linear_combination (-1) * ey27 + (-1) * ey26 + (-s1) * ey25 + (s1 - u1) * ey3 + (-1) * ey24 + (-1) * ey23 + (-u1) * ey22 + (-u1) * ey21 + (-u1) * ey20 + (-u1) * ey19 + (-u1) * ey18 + (-u1) * ey17 + (-u1) * ey16 + (-u1) * ey15 + (-u1) * ey14 + (-u1) * ey13 + (-u1) * ey12 + (-u1) * ey11 + (-u1) * ey10 + (-u1) * ey9 + (-u1) * ey8 + (-u1) * ey7 + (-u1) * ey6 + (-u1) * ey5 + (-u1) * ey4 + ey2 + (-s1 + x51) * ey1 + (-s1*u0 + u0*x51) * ey0 + (2*u0) * ex51 + (2*u0*x46) * ex50 + (2*u0*x46) * ex49 + (2*s1*u0*x46) * ex48 + (-2*s1*u0*x46 + 2*u0*u1*x46) * ex23 + (2*s1*u0) * bd9 + (2*u0*x46) * ex47 + (2*u0*x46) * ex43 + (2*u0*u1*x46) * ex42 + (2*u0*u1*x46) * ex41 + (2*u0*u1*x46) * ex40 + (2*u0*u1*x46) * ex39 + (2*u0*u1*x46) * ex38 + (2*u0*u1*x46) * ex37 + (2*u0*u1*x46) * ex36 + (2*u0*u1*x46) * ex35 + (2*u0*u1*x46) * ex34 + (2*u0*u1*x46) * ex33 + (2*u0*u1*x46) * ex32 + (2*u0*u1*x46) * ex31 + (2*u0*u1*x46) * ex30 + (2*u0*u1*x46) * ex29 + (2*u0*u1*x46) * ex28 + (2*u0*u1*x46) * ex27 + (2*u0*u1*x46) * ex26 + (2*u0*u1*x46) * ex25 + (2*u0*u1*x46) * ex24 + (s0 + s0*u1 - s1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1) * bd11

/-- link residual -/
def Fact21 (s u n : Nat → ℝ) : Prop := ((n 19) * ((u 0) * (2:ℝ))) = (((s 0) + ((u 1) * ((s 18) + ((s 17) + ((s 16) + ((s 15) + ((s 14) + ((s 13) + ((s 12) + ((s 11) + ((s 10) + ((s 9) + ((s 8) + ((s 7) + ((s 6) + ((s 5) + ((s 4) + ((s 3) + ((s 2) + ((s 1) + ((s 0) + (1:ℝ)))))))))))))))))))))) + ((s 1) * (((u 0) * (2:ℝ)) - (1:ℝ))))

theorem fact21 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact21 s u (g.stepR u s) := by
  unfold Fact21
  rw [← (Graph.input wf s u 0 21 rfl rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 1 22 rfl rfl), ← (Graph.state wf s u 18 rfl), ← (Graph.state wf s u 17 rfl), ← (Graph.state wf s u 16 rfl), ← (Graph.state wf s u 15 rfl), ← (Graph.state wf s u 14 rfl), ← (Graph.state wf s u 13 rfl), ← (Graph.state wf s u 12 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 1 rfl)]
  exact core21 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 55) (2:ℝ) _ _ (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Graph.row wf s u 0 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 24 (.bin .add 0 23) rfl rfl) (Graph.row wf s u 2 25 (.bin .add 1 24) rfl rfl) (Graph.row wf s u 3 26 (.bin .add 2 25) rfl rfl) (Graph.row wf s u 4 27 (.bin .add 3 26) rfl rfl) (Graph.row wf s u 5 28 (.bin .add 4 27) rfl rfl) (Graph.row wf s u 6 29 (.bin .add 5 28) rfl rfl) (Graph.row wf s u 7 30 (.bin .add 6 29) rfl rfl) (Graph.row wf s u 8 31 (.bin .add 7 30) rfl rfl) (Graph.row wf s u 9 32 (.bin .add 8 31) rfl rfl) (Graph.row wf s u 10 33 (.bin .add 9 32) rfl rfl) (Graph.row wf s u 11 34 (.bin .add 10 33) rfl rfl) (Graph.row wf s u 12 35 (.bin .add 11 34) rfl rfl) (Graph.row wf s u 13 36 (.bin .add 12 35) rfl rfl) (Graph.row wf s u 14 37 (.bin .add 13 36) rfl rfl) (Graph.row wf s u 15 38 (.bin .add 14 37) rfl rfl) (Graph.row wf s u 16 39 (.bin .add 15 38) rfl rfl) (Graph.row wf s u 17 40 (.bin .add 16 39) rfl rfl) (Graph.row wf s u 18 41 (.bin .add 17 40) rfl rfl) (Graph.row wf s u 19 42 (.bin .add 18 41) rfl rfl) (Graph.row wf s u 20 43 (.bin .mul 22 42) rfl rfl) (Graph.row wf s u 21 44 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 22 45 (.bin .mul 21 44) rfl rfl) (Graph.row wf s u 23 46 (.una .rcp 45) rfl rfl) (Graph.row wf s u 24 47 (.bin .add 0 43) rfl rfl) (Graph.row wf s u 25 48 (.bin .sub 45 23) rfl rfl) (Graph.row wf s u 26 49 (.bin .mul 1 48) rfl rfl) (Graph.row wf s u 27 50 (.bin .add 47 49) rfl rfl) (Graph.row wf s u 28 51 (.bin .mul 46 50) rfl rfl) (Graph.row wf s u 32 55 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 38 ⟨.ge, 21, 55⟩ rfl) (by norm_num) rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem core22 (s0 x51 x52 y0 : ℝ)
    (ex52 : x52 = (s0 + x51))
    (ey0 : y0 = (x52 - x51))
    : y0 = s0 := by
  exact by linear_combination ey0 + ex52

/-- transfer balance -/
def Fact22 (s u n : Nat → ℝ) : Prop := ((n 20) - (n 19)) = (s 0)

theorem fact22 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact22 s u (g.stepR u s) := by
  unfold Fact22
  rw [← (Graph.state wf s u 0 rfl)]
  exact core22 (g.valR s u 0) (g.valR s u 51) (g.valR s u 52) _ (Graph.row wf s u 29 52 (.bin .add 0 51) rfl rfl) rfl

theorem core23 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 u0 u1 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x55 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 : ℝ)
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (s0 + x23))
    (ex25 : x25 = (s1 + x24))
    (ex26 : x26 = (s2 + x25))
    (ex27 : x27 = (s3 + x26))
    (ex28 : x28 = (s4 + x27))
    (ex29 : x29 = (s5 + x28))
    (ex30 : x30 = (s6 + x29))
    (ex31 : x31 = (s7 + x30))
    (ex32 : x32 = (s8 + x31))
    (ex33 : x33 = (s9 + x32))
    (ex34 : x34 = (s10 + x33))
    (ex35 : x35 = (s11 + x34))
    (ex36 : x36 = (s12 + x35))
    (ex37 : x37 = (s13 + x36))
    (ex38 : x38 = (s14 + x37))
    (ex39 : x39 = (s15 + x38))
    (ex40 : x40 = (s16 + x39))
    (ex41 : x41 = (s17 + x40))
    (ex42 : x42 = (s18 + x41))
    (ex43 : x43 = (u1 * x42))
    (ex44 : x44 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = (u0 * x44))
    (ex46 : x46 = x45⁻¹)
    (ex47 : x47 = (s0 + x43))
    (ex48 : x48 = (x45 - x23))
    (ex49 : x49 = (s1 * x48))
    (ex50 : x50 = (x47 + x49))
    (ex51 : x51 = (x46 * x50))
    (ex55 : x55 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g38 : x55 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey1 : y1 = (s0 + y0))
    (ey2 : y2 = (s1 + y1))
    (ey3 : y3 = (s2 + y2))
    (ey4 : y4 = (s3 + y3))
    (ey5 : y5 = (s4 + y4))
    (ey6 : y6 = (s5 + y5))
    (ey7 : y7 = (s6 + y6))
    (ey8 : y8 = (s7 + y7))
    (ey9 : y9 = (s8 + y8))
    (ey10 : y10 = (s9 + y9))
    (ey11 : y11 = (s10 + y10))
    (ey12 : y12 = (s11 + y11))
    (ey13 : y13 = (s12 + y12))
    (ey14 : y14 = (s13 + y13))
    (ey15 : y15 = (s14 + y14))
    (ey16 : y16 = (s15 + y15))
    (ey17 : y17 = (s16 + y16))
    (ey18 : y18 = (s17 + y17))
    (ey19 : y19 = (s18 + y18))
    (ey20 : y20 = (u1 * y19))
    (ey21 : y21 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey22 : y22 = (u0 * y21))
    (ey23 : y23 = y22⁻¹)
    (ey24 : y24 = (y20 * y23))
    (ey25 : y25 = (x51 - y24))
    (ey26 : y26 = (s0 - s1))
    (ey27 : y27 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey28 : y28 = (max y26 y27))
    (ey29 : y29 = (s1 + y28))
    : y25 ≤ y29 := by
  rcases lt_or_ge y26 y27 with c0 | c0
  · have h38 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g38 - ex55
    have h42 : (0:ℝ) < -s0 + s1 := by linear_combination c0 - ey26 + ey27
    have h43 : x45 = 2*u0 := by linear_combination ex45 + (u0)*ex44
    have h44 : x24 = 1 + s0 := by linear_combination ex24 + ex23
    have h45 : x25 = 1 + s0 + s1 := by linear_combination ex25 + h44
    have h46 : x26 = 1 + s0 + s1 + s2 := by linear_combination ex26 + h45
    have h47 : x27 = 1 + s0 + s1 + s2 + s3 := by linear_combination ex27 + h46
    have h48 : x28 = 1 + s0 + s1 + s2 + s3 + s4 := by linear_combination ex28 + h47
    have h49 : x29 = 1 + s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ex29 + h48
    have h50 : x30 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ex30 + h49
    have h51 : x31 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ex31 + h50
    have h52 : x32 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 := by linear_combination ex32 + h51
    have h53 : x33 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex33 + h52
    have h54 : x34 = 1 + s0 + s1 + s10 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex34 + h53
    have h55 : x35 = 1 + s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex35 + h54
    have h56 : x36 = 1 + s0 + s1 + s10 + s11 + s12 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex36 + h55
    have h57 : x37 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex37 + h56
    have h58 : x38 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex38 + h57
    have h59 : x39 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex39 + h58
    have h60 : x40 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex40 + h59
    have h61 : x41 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex41 + h60
    have h62 : x42 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s18 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex42 + h61
    have h63 : x43 = s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex43 + (u1)*h62
    have h64 : x47 = s0 + s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex47 + h63
    have h65 : x48 = -1 + 2*u0 := by linear_combination ex48 + h43 - ex23
    have h66 : x49 = -s1 + 2*s1*u0 := by linear_combination ex49 + (s1)*h65
    have h67 : x50 = s0 + s0*u1 - s1 + 2*s1*u0 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex50 + h64 + h66
    have h68 : x51 = s0*u1*x46 + s0*x46 + 2*s1*u0*x46 + s1*u1*x46 - s1*x46 + s10*u1*x46 + s11*u1*x46 + s12*u1*x46 + s13*u1*x46 + s14*u1*x46 + s15*u1*x46 + s16*u1*x46 + s17*u1*x46 + s18*u1*x46 + s2*u1*x46 + s3*u1*x46 + s4*u1*x46 + s5*u1*x46 + s6*u1*x46 + s7*u1*x46 + s8*u1*x46 + s9*u1*x46 + u1*x46 := by linear_combination ex51 + (x46)*h67
    have h69 : y1 = 1 + s0 := by linear_combination ey1 + ey0
    have h70 : y2 = 1 + s0 + s1 := by linear_combination ey2 + h69
    have h71 : y3 = 1 + s0 + s1 + s2 := by linear_combination ey3 + h70
    have h72 : y4 = 1 + s0 + s1 + s2 + s3 := by linear_combination ey4 + h71
    have h73 : y5 = 1 + s0 + s1 + s2 + s3 + s4 := by linear_combination ey5 + h72
    have h74 : y6 = 1 + s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ey6 + h73
    have h75 : y7 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ey7 + h74
    have h76 : y8 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ey8 + h75
    have h77 : y9 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 := by linear_combination ey9 + h76
    have h78 : y10 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey10 + h77
    have h79 : y11 = 1 + s0 + s1 + s10 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey11 + h78
    have h80 : y12 = 1 + s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey12 + h79
    have h81 : y13 = 1 + s0 + s1 + s10 + s11 + s12 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey13 + h80
    have h82 : y14 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey14 + h81
    have h83 : y15 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey15 + h82
    have h84 : y16 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey16 + h83
    have h85 : y17 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey17 + h84
    have h86 : y18 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey18 + h85
    have h87 : y19 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s18 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey19 + h86
    have h88 : y20 = s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ey20 + (u1)*h87
    have h89 : y22 = 2*u0 := by linear_combination ey22 + (u0)*ey21
    have h90 : y22 = x45 := by linear_combination h89 - h43
    have h91 : y23 = x46 := ey23.trans ((congrArg Inv.inv h90).trans ex46.symm)
    have h92 : y24 = s0*u1*x46 + s1*u1*x46 + s10*u1*x46 + s11*u1*x46 + s12*u1*x46 + s13*u1*x46 + s14*u1*x46 + s15*u1*x46 + s16*u1*x46 + s17*u1*x46 + s18*u1*x46 + s2*u1*x46 + s3*u1*x46 + s4*u1*x46 + s5*u1*x46 + s6*u1*x46 + s7*u1*x46 + s8*u1*x46 + s9*u1*x46 + u1*x46 := by linear_combination ey24 + (y23)*h88 + (s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1)*h91
    have h93 : y25 = s0*x46 + 2*s1*u0*x46 - s1*x46 := by linear_combination ey25 + h68 - h92
    have h94 : y28 = 0 := by linear_combination (max_no ey28 c0.le) + ey27
    have h95 : y29 = s1 := by linear_combination ey29 + h94
    have h96 : (0:ℝ) < u0 := by linear_combination h38
    have h97 : (0:ℝ) < x44 := by linear_combination -ex44
    have h98 : (0:ℝ) < x45 := by linear_combination (mul_pos h96 h97) - ex45
    have h99 : (0:ℝ) < 2*u0 := by linear_combination h98 + h43
    have h100 : (2*u0)*x46 = 1 := by linear_combination (rcp_rel ex46 h98.ne') + (-x46)*h43
    have h101 : (0:ℝ) ≤ -s0*x46 + s1 - 2*s1*u0*x46 + s1*x46 := nonneg_of_mul (pow_pos h99 1) (by linear_combination h42.le + (-((-s0 + s1 - 2*s1*u0)*(2*u0)^(0:ℕ)*(((2*u0)*x46)^(0:ℕ))))*h100)
    have h102 : y25 ≤ y29 := by linear_combination h101 + h93 - h95
    exact h102
  · have h38 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g38 - ex55
    have h42 : (0:ℝ) ≤ s0 - s1 := by linear_combination c0 - ey27 + ey26
    have h43 : x45 = 2*u0 := by linear_combination ex45 + (u0)*ex44
    have h44 : x24 = 1 + s0 := by linear_combination ex24 + ex23
    have h45 : x25 = 1 + s0 + s1 := by linear_combination ex25 + h44
    have h46 : x26 = 1 + s0 + s1 + s2 := by linear_combination ex26 + h45
    have h47 : x27 = 1 + s0 + s1 + s2 + s3 := by linear_combination ex27 + h46
    have h48 : x28 = 1 + s0 + s1 + s2 + s3 + s4 := by linear_combination ex28 + h47
    have h49 : x29 = 1 + s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ex29 + h48
    have h50 : x30 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ex30 + h49
    have h51 : x31 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ex31 + h50
    have h52 : x32 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 := by linear_combination ex32 + h51
    have h53 : x33 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex33 + h52
    have h54 : x34 = 1 + s0 + s1 + s10 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex34 + h53
    have h55 : x35 = 1 + s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex35 + h54
    have h56 : x36 = 1 + s0 + s1 + s10 + s11 + s12 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex36 + h55
    have h57 : x37 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex37 + h56
    have h58 : x38 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex38 + h57
    have h59 : x39 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex39 + h58
    have h60 : x40 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex40 + h59
    have h61 : x41 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex41 + h60
    have h62 : x42 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s18 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex42 + h61
    have h63 : x43 = s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex43 + (u1)*h62
    have h64 : x47 = s0 + s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex47 + h63
    have h65 : x48 = -1 + 2*u0 := by linear_combination ex48 + h43 - ex23
    have h66 : x49 = -s1 + 2*s1*u0 := by linear_combination ex49 + (s1)*h65
    have h67 : x50 = s0 + s0*u1 - s1 + 2*s1*u0 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex50 + h64 + h66
    have h68 : x51 = s0*u1*x46 + s0*x46 + 2*s1*u0*x46 + s1*u1*x46 - s1*x46 + s10*u1*x46 + s11*u1*x46 + s12*u1*x46 + s13*u1*x46 + s14*u1*x46 + s15*u1*x46 + s16*u1*x46 + s17*u1*x46 + s18*u1*x46 + s2*u1*x46 + s3*u1*x46 + s4*u1*x46 + s5*u1*x46 + s6*u1*x46 + s7*u1*x46 + s8*u1*x46 + s9*u1*x46 + u1*x46 := by linear_combination ex51 + (x46)*h67
    have h69 : y1 = 1 + s0 := by linear_combination ey1 + ey0
    have h70 : y2 = 1 + s0 + s1 := by linear_combination ey2 + h69
    have h71 : y3 = 1 + s0 + s1 + s2 := by linear_combination ey3 + h70
    have h72 : y4 = 1 + s0 + s1 + s2 + s3 := by linear_combination ey4 + h71
    have h73 : y5 = 1 + s0 + s1 + s2 + s3 + s4 := by linear_combination ey5 + h72
    have h74 : y6 = 1 + s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ey6 + h73
    have h75 : y7 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ey7 + h74
    have h76 : y8 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ey8 + h75
    have h77 : y9 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 := by linear_combination ey9 + h76
    have h78 : y10 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey10 + h77
    have h79 : y11 = 1 + s0 + s1 + s10 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey11 + h78
    have h80 : y12 = 1 + s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey12 + h79
    have h81 : y13 = 1 + s0 + s1 + s10 + s11 + s12 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey13 + h80
    have h82 : y14 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey14 + h81
    have h83 : y15 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey15 + h82
    have h84 : y16 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey16 + h83
    have h85 : y17 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey17 + h84
    have h86 : y18 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey18 + h85
    have h87 : y19 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s18 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey19 + h86
    have h88 : y20 = s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ey20 + (u1)*h87
    have h89 : y22 = 2*u0 := by linear_combination ey22 + (u0)*ey21
    have h90 : y22 = x45 := by linear_combination h89 - h43
    have h91 : y23 = x46 := ey23.trans ((congrArg Inv.inv h90).trans ex46.symm)
    have h92 : y24 = s0*u1*x46 + s1*u1*x46 + s10*u1*x46 + s11*u1*x46 + s12*u1*x46 + s13*u1*x46 + s14*u1*x46 + s15*u1*x46 + s16*u1*x46 + s17*u1*x46 + s18*u1*x46 + s2*u1*x46 + s3*u1*x46 + s4*u1*x46 + s5*u1*x46 + s6*u1*x46 + s7*u1*x46 + s8*u1*x46 + s9*u1*x46 + u1*x46 := by linear_combination ey24 + (y23)*h88 + (s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1)*h91
    have h93 : y25 = s0*x46 + 2*s1*u0*x46 - s1*x46 := by linear_combination ey25 + h68 - h92
    have h94 : y28 = s0 - s1 := by linear_combination (max_yes ey28 c0) + ey26
    have h95 : y29 = s0 := by linear_combination ey29 + h94
    have h96 : (0:ℝ) < u0 := by linear_combination h38
    have h97 : (0:ℝ) < x44 := by linear_combination -ex44
    have h98 : (0:ℝ) < x45 := by linear_combination (mul_pos h96 h97) - ex45
    have h99 : (0:ℝ) < 2*u0 := by linear_combination h98 + h43
    have h100 : (2*u0)*x46 = 1 := by linear_combination (rcp_rel ex46 h98.ne') + (-x46)*h43
    have h101 : (0:ℝ) ≤ 2*s0 - 2*s1 := by linear_combination 2*h42
    have h102 : (0:ℝ) ≤ -s0 + 2*s0*u0 + s1 - 2*s1*u0 := by linear_combination (mul_nonneg h38 h101)
    have h103 : (0:ℝ) ≤ s0 - s0*x46 - 2*s1*u0*x46 + s1*x46 := nonneg_of_mul (pow_pos h99 1) (by linear_combination h102 + (-((-s0 + s1 - 2*s1*u0)*(2*u0)^(0:ℕ)*(((2*u0)*x46)^(0:ℕ))))*h100)
    have h104 : y25 ≤ y29 := by linear_combination h103 + h93 - h95
    exact h104

/-- corrected return is below the local maximum -/
def Fact23 (s u n : Nat → ℝ) : Prop := ((n 19) - (((u 1) * ((s 18) + ((s 17) + ((s 16) + ((s 15) + ((s 14) + ((s 13) + ((s 12) + ((s 11) + ((s 10) + ((s 9) + ((s 8) + ((s 7) + ((s 6) + ((s 5) + ((s 4) + ((s 3) + ((s 2) + ((s 1) + ((s 0) + (1:ℝ))))))))))))))))))))) * ((u 0) * (2:ℝ))⁻¹)) ≤ ((s 1) + (max ((s 0) - (s 1)) (0:ℝ)))

theorem fact23 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact23 s u (g.stepR u s) := by
  unfold Fact23
  rw [← (Graph.input wf s u 1 22 rfl rfl), ← (Graph.state wf s u 18 rfl), ← (Graph.state wf s u 17 rfl), ← (Graph.state wf s u 16 rfl), ← (Graph.state wf s u 15 rfl), ← (Graph.state wf s u 14 rfl), ← (Graph.state wf s u 13 rfl), ← (Graph.state wf s u 12 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.state wf s u 0 rfl), ← (Graph.input wf s u 0 21 rfl rfl)]
  exact core23 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 55) (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ _ (0:ℝ) _ _ (Graph.row wf s u 0 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 24 (.bin .add 0 23) rfl rfl) (Graph.row wf s u 2 25 (.bin .add 1 24) rfl rfl) (Graph.row wf s u 3 26 (.bin .add 2 25) rfl rfl) (Graph.row wf s u 4 27 (.bin .add 3 26) rfl rfl) (Graph.row wf s u 5 28 (.bin .add 4 27) rfl rfl) (Graph.row wf s u 6 29 (.bin .add 5 28) rfl rfl) (Graph.row wf s u 7 30 (.bin .add 6 29) rfl rfl) (Graph.row wf s u 8 31 (.bin .add 7 30) rfl rfl) (Graph.row wf s u 9 32 (.bin .add 8 31) rfl rfl) (Graph.row wf s u 10 33 (.bin .add 9 32) rfl rfl) (Graph.row wf s u 11 34 (.bin .add 10 33) rfl rfl) (Graph.row wf s u 12 35 (.bin .add 11 34) rfl rfl) (Graph.row wf s u 13 36 (.bin .add 12 35) rfl rfl) (Graph.row wf s u 14 37 (.bin .add 13 36) rfl rfl) (Graph.row wf s u 15 38 (.bin .add 14 37) rfl rfl) (Graph.row wf s u 16 39 (.bin .add 15 38) rfl rfl) (Graph.row wf s u 17 40 (.bin .add 16 39) rfl rfl) (Graph.row wf s u 18 41 (.bin .add 17 40) rfl rfl) (Graph.row wf s u 19 42 (.bin .add 18 41) rfl rfl) (Graph.row wf s u 20 43 (.bin .mul 22 42) rfl rfl) (Graph.row wf s u 21 44 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 22 45 (.bin .mul 21 44) rfl rfl) (Graph.row wf s u 23 46 (.una .rcp 45) rfl rfl) (Graph.row wf s u 24 47 (.bin .add 0 43) rfl rfl) (Graph.row wf s u 25 48 (.bin .sub 45 23) rfl rfl) (Graph.row wf s u 26 49 (.bin .mul 1 48) rfl rfl) (Graph.row wf s u 27 50 (.bin .add 47 49) rfl rfl) (Graph.row wf s u 28 51 (.bin .mul 46 50) rfl rfl) (Graph.row wf s u 32 55 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 38 ⟨.ge, 21, 55⟩ rfl) (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl rfl (by norm_num) rfl rfl

theorem core24 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 u0 u1 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x55 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 : ℝ)
    (ex23 : x23 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex24 : x24 = (s0 + x23))
    (ex25 : x25 = (s1 + x24))
    (ex26 : x26 = (s2 + x25))
    (ex27 : x27 = (s3 + x26))
    (ex28 : x28 = (s4 + x27))
    (ex29 : x29 = (s5 + x28))
    (ex30 : x30 = (s6 + x29))
    (ex31 : x31 = (s7 + x30))
    (ex32 : x32 = (s8 + x31))
    (ex33 : x33 = (s9 + x32))
    (ex34 : x34 = (s10 + x33))
    (ex35 : x35 = (s11 + x34))
    (ex36 : x36 = (s12 + x35))
    (ex37 : x37 = (s13 + x36))
    (ex38 : x38 = (s14 + x37))
    (ex39 : x39 = (s15 + x38))
    (ex40 : x40 = (s16 + x39))
    (ex41 : x41 = (s17 + x40))
    (ex42 : x42 = (s18 + x41))
    (ex43 : x43 = (u1 * x42))
    (ex44 : x44 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ex45 : x45 = (u0 * x44))
    (ex46 : x46 = x45⁻¹)
    (ex47 : x47 = (s0 + x43))
    (ex48 : x48 = (x45 - x23))
    (ex49 : x49 = (s1 * x48))
    (ex50 : x50 = (x47 + x49))
    (ex51 : x51 = (x46 * x50))
    (ex55 : x55 = ((1:ℤ):ℝ)/((2:ℕ):ℝ))
    (g38 : x55 ≤ u0 + ((0:ℕ):ℝ)/2^0)
    (ey0 : y0 = (s0 - s1))
    (ey1 : y1 = ((0:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey2 : y2 = (max y0 y1))
    (ey3 : y3 = (s0 - y2))
    (ey4 : y4 = ((1:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey5 : y5 = (s0 + y4))
    (ey6 : y6 = (s1 + y5))
    (ey7 : y7 = (s2 + y6))
    (ey8 : y8 = (s3 + y7))
    (ey9 : y9 = (s4 + y8))
    (ey10 : y10 = (s5 + y9))
    (ey11 : y11 = (s6 + y10))
    (ey12 : y12 = (s7 + y11))
    (ey13 : y13 = (s8 + y12))
    (ey14 : y14 = (s9 + y13))
    (ey15 : y15 = (s10 + y14))
    (ey16 : y16 = (s11 + y15))
    (ey17 : y17 = (s12 + y16))
    (ey18 : y18 = (s13 + y17))
    (ey19 : y19 = (s14 + y18))
    (ey20 : y20 = (s15 + y19))
    (ey21 : y21 = (s16 + y20))
    (ey22 : y22 = (s17 + y21))
    (ey23 : y23 = (s18 + y22))
    (ey24 : y24 = (u1 * y23))
    (ey25 : y25 = ((2:ℤ):ℝ)/((1:ℕ):ℝ))
    (ey26 : y26 = (u0 * y25))
    (ey27 : y27 = y26⁻¹)
    (ey28 : y28 = (y24 * y27))
    (ey29 : y29 = (x51 - y28))
    : y3 ≤ y29 := by
  rcases lt_or_ge y0 y1 with c0 | c0
  · have h38 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g38 - ex55
    have h42 : (0:ℝ) < -s0 + s1 := by linear_combination c0 - ey0 + ey1
    have h43 : y2 = 0 := by linear_combination (max_no ey2 c0.le) + ey1
    have h44 : y3 = s0 := by linear_combination ey3 - h43
    have h45 : x45 = 2*u0 := by linear_combination ex45 + (u0)*ex44
    have h46 : x24 = 1 + s0 := by linear_combination ex24 + ex23
    have h47 : x25 = 1 + s0 + s1 := by linear_combination ex25 + h46
    have h48 : x26 = 1 + s0 + s1 + s2 := by linear_combination ex26 + h47
    have h49 : x27 = 1 + s0 + s1 + s2 + s3 := by linear_combination ex27 + h48
    have h50 : x28 = 1 + s0 + s1 + s2 + s3 + s4 := by linear_combination ex28 + h49
    have h51 : x29 = 1 + s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ex29 + h50
    have h52 : x30 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ex30 + h51
    have h53 : x31 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ex31 + h52
    have h54 : x32 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 := by linear_combination ex32 + h53
    have h55 : x33 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex33 + h54
    have h56 : x34 = 1 + s0 + s1 + s10 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex34 + h55
    have h57 : x35 = 1 + s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex35 + h56
    have h58 : x36 = 1 + s0 + s1 + s10 + s11 + s12 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex36 + h57
    have h59 : x37 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex37 + h58
    have h60 : x38 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex38 + h59
    have h61 : x39 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex39 + h60
    have h62 : x40 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex40 + h61
    have h63 : x41 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex41 + h62
    have h64 : x42 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s18 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex42 + h63
    have h65 : x43 = s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex43 + (u1)*h64
    have h66 : x47 = s0 + s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex47 + h65
    have h67 : x48 = -1 + 2*u0 := by linear_combination ex48 + h45 - ex23
    have h68 : x49 = -s1 + 2*s1*u0 := by linear_combination ex49 + (s1)*h67
    have h69 : x50 = s0 + s0*u1 - s1 + 2*s1*u0 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex50 + h66 + h68
    have h70 : x51 = s0*u1*x46 + s0*x46 + 2*s1*u0*x46 + s1*u1*x46 - s1*x46 + s10*u1*x46 + s11*u1*x46 + s12*u1*x46 + s13*u1*x46 + s14*u1*x46 + s15*u1*x46 + s16*u1*x46 + s17*u1*x46 + s18*u1*x46 + s2*u1*x46 + s3*u1*x46 + s4*u1*x46 + s5*u1*x46 + s6*u1*x46 + s7*u1*x46 + s8*u1*x46 + s9*u1*x46 + u1*x46 := by linear_combination ex51 + (x46)*h69
    have h71 : y5 = 1 + s0 := by linear_combination ey5 + ey4
    have h72 : y6 = 1 + s0 + s1 := by linear_combination ey6 + h71
    have h73 : y7 = 1 + s0 + s1 + s2 := by linear_combination ey7 + h72
    have h74 : y8 = 1 + s0 + s1 + s2 + s3 := by linear_combination ey8 + h73
    have h75 : y9 = 1 + s0 + s1 + s2 + s3 + s4 := by linear_combination ey9 + h74
    have h76 : y10 = 1 + s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ey10 + h75
    have h77 : y11 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ey11 + h76
    have h78 : y12 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ey12 + h77
    have h79 : y13 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 := by linear_combination ey13 + h78
    have h80 : y14 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey14 + h79
    have h81 : y15 = 1 + s0 + s1 + s10 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey15 + h80
    have h82 : y16 = 1 + s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey16 + h81
    have h83 : y17 = 1 + s0 + s1 + s10 + s11 + s12 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey17 + h82
    have h84 : y18 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey18 + h83
    have h85 : y19 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey19 + h84
    have h86 : y20 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey20 + h85
    have h87 : y21 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey21 + h86
    have h88 : y22 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey22 + h87
    have h89 : y23 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s18 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey23 + h88
    have h90 : y24 = s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ey24 + (u1)*h89
    have h91 : y26 = 2*u0 := by linear_combination ey26 + (u0)*ey25
    have h92 : y26 = x45 := by linear_combination h91 - h45
    have h93 : y27 = x46 := ey27.trans ((congrArg Inv.inv h92).trans ex46.symm)
    have h94 : y28 = s0*u1*x46 + s1*u1*x46 + s10*u1*x46 + s11*u1*x46 + s12*u1*x46 + s13*u1*x46 + s14*u1*x46 + s15*u1*x46 + s16*u1*x46 + s17*u1*x46 + s18*u1*x46 + s2*u1*x46 + s3*u1*x46 + s4*u1*x46 + s5*u1*x46 + s6*u1*x46 + s7*u1*x46 + s8*u1*x46 + s9*u1*x46 + u1*x46 := by linear_combination ey28 + (y27)*h90 + (s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1)*h93
    have h95 : y29 = s0*x46 + 2*s1*u0*x46 - s1*x46 := by linear_combination ey29 + h70 - h94
    have h96 : (0:ℝ) < u0 := by linear_combination h38
    have h97 : (0:ℝ) < x44 := by linear_combination -ex44
    have h98 : (0:ℝ) < x45 := by linear_combination (mul_pos h96 h97) - ex45
    have h99 : (0:ℝ) < 2*u0 := by linear_combination h98 + h45
    have h100 : (2*u0)*x46 = 1 := by linear_combination (rcp_rel ex46 h98.ne') + (-x46)*h45
    have h101 : (0:ℝ) ≤ -2*s0 + 2*s1 := by linear_combination 2*h42
    have h102 : (0:ℝ) ≤ s0 - 2*s0*u0 - s1 + 2*s1*u0 := by linear_combination (mul_nonneg h38 h101)
    have h103 : (0:ℝ) ≤ -s0 + s0*x46 + 2*s1*u0*x46 - s1*x46 := nonneg_of_mul (pow_pos h99 1) (by linear_combination h102 + (-((s0 - s1 + 2*s1*u0)*(2*u0)^(0:ℕ)*(((2*u0)*x46)^(0:ℕ))))*h100)
    have h104 : y3 ≤ y29 := by linear_combination h103 + h44 - h95
    exact h104
  · have h38 : (0:ℝ) ≤ -1/2 + u0 := by linear_combination g38 - ex55
    have h42 : (0:ℝ) ≤ s0 - s1 := by linear_combination c0 - ey1 + ey0
    have h43 : y2 = s0 - s1 := by linear_combination (max_yes ey2 c0) + ey0
    have h44 : y3 = s1 := by linear_combination ey3 - h43
    have h45 : x45 = 2*u0 := by linear_combination ex45 + (u0)*ex44
    have h46 : x24 = 1 + s0 := by linear_combination ex24 + ex23
    have h47 : x25 = 1 + s0 + s1 := by linear_combination ex25 + h46
    have h48 : x26 = 1 + s0 + s1 + s2 := by linear_combination ex26 + h47
    have h49 : x27 = 1 + s0 + s1 + s2 + s3 := by linear_combination ex27 + h48
    have h50 : x28 = 1 + s0 + s1 + s2 + s3 + s4 := by linear_combination ex28 + h49
    have h51 : x29 = 1 + s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ex29 + h50
    have h52 : x30 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ex30 + h51
    have h53 : x31 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ex31 + h52
    have h54 : x32 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 := by linear_combination ex32 + h53
    have h55 : x33 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex33 + h54
    have h56 : x34 = 1 + s0 + s1 + s10 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex34 + h55
    have h57 : x35 = 1 + s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex35 + h56
    have h58 : x36 = 1 + s0 + s1 + s10 + s11 + s12 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex36 + h57
    have h59 : x37 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex37 + h58
    have h60 : x38 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex38 + h59
    have h61 : x39 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex39 + h60
    have h62 : x40 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex40 + h61
    have h63 : x41 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex41 + h62
    have h64 : x42 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s18 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ex42 + h63
    have h65 : x43 = s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex43 + (u1)*h64
    have h66 : x47 = s0 + s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex47 + h65
    have h67 : x48 = -1 + 2*u0 := by linear_combination ex48 + h45 - ex23
    have h68 : x49 = -s1 + 2*s1*u0 := by linear_combination ex49 + (s1)*h67
    have h69 : x50 = s0 + s0*u1 - s1 + 2*s1*u0 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ex50 + h66 + h68
    have h70 : x51 = s0*u1*x46 + s0*x46 + 2*s1*u0*x46 + s1*u1*x46 - s1*x46 + s10*u1*x46 + s11*u1*x46 + s12*u1*x46 + s13*u1*x46 + s14*u1*x46 + s15*u1*x46 + s16*u1*x46 + s17*u1*x46 + s18*u1*x46 + s2*u1*x46 + s3*u1*x46 + s4*u1*x46 + s5*u1*x46 + s6*u1*x46 + s7*u1*x46 + s8*u1*x46 + s9*u1*x46 + u1*x46 := by linear_combination ex51 + (x46)*h69
    have h71 : y5 = 1 + s0 := by linear_combination ey5 + ey4
    have h72 : y6 = 1 + s0 + s1 := by linear_combination ey6 + h71
    have h73 : y7 = 1 + s0 + s1 + s2 := by linear_combination ey7 + h72
    have h74 : y8 = 1 + s0 + s1 + s2 + s3 := by linear_combination ey8 + h73
    have h75 : y9 = 1 + s0 + s1 + s2 + s3 + s4 := by linear_combination ey9 + h74
    have h76 : y10 = 1 + s0 + s1 + s2 + s3 + s4 + s5 := by linear_combination ey10 + h75
    have h77 : y11 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 := by linear_combination ey11 + h76
    have h78 : y12 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by linear_combination ey12 + h77
    have h79 : y13 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 := by linear_combination ey13 + h78
    have h80 : y14 = 1 + s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey14 + h79
    have h81 : y15 = 1 + s0 + s1 + s10 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey15 + h80
    have h82 : y16 = 1 + s0 + s1 + s10 + s11 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey16 + h81
    have h83 : y17 = 1 + s0 + s1 + s10 + s11 + s12 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey17 + h82
    have h84 : y18 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey18 + h83
    have h85 : y19 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey19 + h84
    have h86 : y20 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey20 + h85
    have h87 : y21 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey21 + h86
    have h88 : y22 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey22 + h87
    have h89 : y23 = 1 + s0 + s1 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 + s18 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by linear_combination ey23 + h88
    have h90 : y24 = s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1 := by linear_combination ey24 + (u1)*h89
    have h91 : y26 = 2*u0 := by linear_combination ey26 + (u0)*ey25
    have h92 : y26 = x45 := by linear_combination h91 - h45
    have h93 : y27 = x46 := ey27.trans ((congrArg Inv.inv h92).trans ex46.symm)
    have h94 : y28 = s0*u1*x46 + s1*u1*x46 + s10*u1*x46 + s11*u1*x46 + s12*u1*x46 + s13*u1*x46 + s14*u1*x46 + s15*u1*x46 + s16*u1*x46 + s17*u1*x46 + s18*u1*x46 + s2*u1*x46 + s3*u1*x46 + s4*u1*x46 + s5*u1*x46 + s6*u1*x46 + s7*u1*x46 + s8*u1*x46 + s9*u1*x46 + u1*x46 := by linear_combination ey28 + (y27)*h90 + (s0*u1 + s1*u1 + s10*u1 + s11*u1 + s12*u1 + s13*u1 + s14*u1 + s15*u1 + s16*u1 + s17*u1 + s18*u1 + s2*u1 + s3*u1 + s4*u1 + s5*u1 + s6*u1 + s7*u1 + s8*u1 + s9*u1 + u1)*h93
    have h95 : y29 = s0*x46 + 2*s1*u0*x46 - s1*x46 := by linear_combination ey29 + h70 - h94
    have h96 : (0:ℝ) < u0 := by linear_combination h38
    have h97 : (0:ℝ) < x44 := by linear_combination -ex44
    have h98 : (0:ℝ) < x45 := by linear_combination (mul_pos h96 h97) - ex45
    have h99 : (0:ℝ) < 2*u0 := by linear_combination h98 + h45
    have h100 : (2*u0)*x46 = 1 := by linear_combination (rcp_rel ex46 h98.ne') + (-x46)*h45
    have h101 : (0:ℝ) ≤ s0*x46 - s1 + 2*s1*u0*x46 - s1*x46 := nonneg_of_mul (pow_pos h99 1) (by linear_combination h42 + (-((s0 - s1 + 2*s1*u0)*(2*u0)^(0:ℕ)*(((2*u0)*x46)^(0:ℕ))))*h100)
    have h102 : y3 ≤ y29 := by linear_combination h101 + h44 - h95
    exact h102

/-- corrected return is above the local minimum -/
def Fact24 (s u n : Nat → ℝ) : Prop := ((s 0) - (max ((s 0) - (s 1)) (0:ℝ))) ≤ ((n 19) - (((u 1) * ((s 18) + ((s 17) + ((s 16) + ((s 15) + ((s 14) + ((s 13) + ((s 12) + ((s 11) + ((s 10) + ((s 9) + ((s 8) + ((s 7) + ((s 6) + ((s 5) + ((s 4) + ((s 3) + ((s 2) + ((s 1) + ((s 0) + (1:ℝ))))))))))))))))))))) * ((u 0) * (2:ℝ))⁻¹))

theorem fact24 {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Fact24 s u (g.stepR u s) := by
  unfold Fact24
  rw [← (Graph.state wf s u 0 rfl), ← (Graph.state wf s u 1 rfl), ← (Graph.input wf s u 1 22 rfl rfl), ← (Graph.state wf s u 18 rfl), ← (Graph.state wf s u 17 rfl), ← (Graph.state wf s u 16 rfl), ← (Graph.state wf s u 15 rfl), ← (Graph.state wf s u 14 rfl), ← (Graph.state wf s u 13 rfl), ← (Graph.state wf s u 12 rfl), ← (Graph.state wf s u 11 rfl), ← (Graph.state wf s u 10 rfl), ← (Graph.state wf s u 9 rfl), ← (Graph.state wf s u 8 rfl), ← (Graph.state wf s u 7 rfl), ← (Graph.state wf s u 6 rfl), ← (Graph.state wf s u 5 rfl), ← (Graph.state wf s u 4 rfl), ← (Graph.state wf s u 3 rfl), ← (Graph.state wf s u 2 rfl), ← (Graph.input wf s u 0 21 rfl rfl)]
  exact core24 (g.valR s u 0) (g.valR s u 1) (g.valR s u 2) (g.valR s u 3) (g.valR s u 4) (g.valR s u 5) (g.valR s u 6) (g.valR s u 7) (g.valR s u 8) (g.valR s u 9) (g.valR s u 10) (g.valR s u 11) (g.valR s u 12) (g.valR s u 13) (g.valR s u 14) (g.valR s u 15) (g.valR s u 16) (g.valR s u 17) (g.valR s u 18) (g.valR s u 21) (g.valR s u 22) (g.valR s u 23) (g.valR s u 24) (g.valR s u 25) (g.valR s u 26) (g.valR s u 27) (g.valR s u 28) (g.valR s u 29) (g.valR s u 30) (g.valR s u 31) (g.valR s u 32) (g.valR s u 33) (g.valR s u 34) (g.valR s u 35) (g.valR s u 36) (g.valR s u 37) (g.valR s u 38) (g.valR s u 39) (g.valR s u 40) (g.valR s u 41) (g.valR s u 42) (g.valR s u 43) (g.valR s u 44) (g.valR s u 45) (g.valR s u 46) (g.valR s u 47) (g.valR s u 48) (g.valR s u 49) (g.valR s u 50) (g.valR s u 51) (g.valR s u 55) _ (0:ℝ) _ _ (1:ℝ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (2:ℝ) _ _ _ _ (Graph.row wf s u 0 23 (.lit 0x3ff0000000000000 (1) 1) rfl rfl) (Graph.row wf s u 1 24 (.bin .add 0 23) rfl rfl) (Graph.row wf s u 2 25 (.bin .add 1 24) rfl rfl) (Graph.row wf s u 3 26 (.bin .add 2 25) rfl rfl) (Graph.row wf s u 4 27 (.bin .add 3 26) rfl rfl) (Graph.row wf s u 5 28 (.bin .add 4 27) rfl rfl) (Graph.row wf s u 6 29 (.bin .add 5 28) rfl rfl) (Graph.row wf s u 7 30 (.bin .add 6 29) rfl rfl) (Graph.row wf s u 8 31 (.bin .add 7 30) rfl rfl) (Graph.row wf s u 9 32 (.bin .add 8 31) rfl rfl) (Graph.row wf s u 10 33 (.bin .add 9 32) rfl rfl) (Graph.row wf s u 11 34 (.bin .add 10 33) rfl rfl) (Graph.row wf s u 12 35 (.bin .add 11 34) rfl rfl) (Graph.row wf s u 13 36 (.bin .add 12 35) rfl rfl) (Graph.row wf s u 14 37 (.bin .add 13 36) rfl rfl) (Graph.row wf s u 15 38 (.bin .add 14 37) rfl rfl) (Graph.row wf s u 16 39 (.bin .add 15 38) rfl rfl) (Graph.row wf s u 17 40 (.bin .add 16 39) rfl rfl) (Graph.row wf s u 18 41 (.bin .add 17 40) rfl rfl) (Graph.row wf s u 19 42 (.bin .add 18 41) rfl rfl) (Graph.row wf s u 20 43 (.bin .mul 22 42) rfl rfl) (Graph.row wf s u 21 44 (.lit 0x4000000000000000 (2) 1) rfl rfl) (Graph.row wf s u 22 45 (.bin .mul 21 44) rfl rfl) (Graph.row wf s u 23 46 (.una .rcp 45) rfl rfl) (Graph.row wf s u 24 47 (.bin .add 0 43) rfl rfl) (Graph.row wf s u 25 48 (.bin .sub 45 23) rfl rfl) (Graph.row wf s u 26 49 (.bin .mul 1 48) rfl rfl) (Graph.row wf s u 27 50 (.bin .add 47 49) rfl rfl) (Graph.row wf s u 28 51 (.bin .mul 46 50) rfl rfl) (Graph.row wf s u 32 55 (.lit 0x3fe0000000000000 (1) 2) rfl rfl) (h.get 38 ⟨.ge, 21, 55⟩ rfl) rfl (by norm_num) rfl rfl (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by norm_num) rfl rfl rfl rfl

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
    Fact24 s u (g.stepR u s)

theorem facts {s u : Nat → ℝ} (h : g.within (far rooms) s u) : Facts s u := by
  unfold Facts
  exact ⟨fact0 h, fact1 h, fact2 h, fact3 h, fact4 h, fact5 h, fact6 h, fact7 h, fact8 h, fact9 h, fact10 h, fact11 h, fact12 h, fact13 h, fact14 h, fact15 h, fact16 h, fact17 h, fact18 h, fact19 h, fact20 h, fact21 h, fact22 h, fact23 h, fact24 h⟩

def gPlan : Near.Plan := (.leaf [.fwd 23 33])
def gStep : StepCert := ⟨100, gPlan, [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 3908073323637864350118051808573707449333997680879752175452946432, 0), (20, 4152327906365230872000430046609564164917372535934736686418755584, 0)], [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 0, 0), (11, 0, 0), (12, 0, 0), (13, 0, 0), (14, 0, 0), (15, 0, 0), (16, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (20, 0, 0), (21, 0, 0), (22, 0, 0), (23, 0, 0), (24, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (28, 0, 0), (29, 0, 0), (30, 0, 0), (31, 0, 0), (32, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (36, 0, 0), (37, 0, 0), (38, 0, 0), (39, 0, 0), (40, 0, 0), (41, 0, 0)], [], true⟩

def bounds : Bounds := ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3908073323637864350118051808573707449333997680879752175452946432, 0), (4152327906365230872000430046609564164917372535934736686418755584, 0)], [], 1, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3908073323637864350118051808573707449333997680879752175452946432, 0), (4152327906365230872000430046609564164917372535934736686418755584, 0)], []⟩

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
def stepSource : Source := ⟨21, 2, 0, [
    .state 0,
    .state 1,
    .state 2,
    .state 3,
    .state 4,
    .state 5,
    .state 6,
    .state 7,
    .state 8,
    .state 9,
    .state 10,
    .state 11,
    .state 12,
    .state 13,
    .state 14,
    .state 15,
    .state 16,
    .state 17,
    .state 18,
    .inp 0,
    .inp 1,
    .lit 0x3ff0000000000000 (1) 1,
    .bin .add 0 21,
    .bin .add 1 22,
    .bin .add 2 23,
    .bin .add 3 24,
    .bin .add 4 25,
    .bin .add 5 26,
    .bin .add 6 27,
    .bin .add 7 28,
    .bin .add 8 29,
    .bin .add 9 30,
    .bin .add 10 31,
    .bin .add 11 32,
    .bin .add 12 33,
    .bin .add 13 34,
    .bin .add 14 35,
    .bin .add 15 36,
    .bin .add 16 37,
    .bin .add 17 38,
    .bin .add 18 39,
    .bin .mul 20 40,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 19 42,
    .una .rcp 43,
    .bin .add 0 41,
    .bin .sub 43 21,
    .bin .mul 1 46,
    .bin .add 45 47,
    .bin .mul 44 48,
    .bin .add 0 49,
    .lit 0xc7efffffe0000000 (-340282346638528859811704183484516925440) 1,
    .lit 0x47efffffe0000000 (340282346638528859811704183484516925440) 1,
    .lit 0x3fe0000000000000 (1) 2],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 49, 50], [⟨.ge, 0, 51⟩, ⟨.le, 0, 52⟩, ⟨.ge, 1, 51⟩, ⟨.le, 1, 52⟩, ⟨.ge, 2, 51⟩, ⟨.le, 2, 52⟩, ⟨.ge, 3, 51⟩, ⟨.le, 3, 52⟩, ⟨.ge, 4, 51⟩, ⟨.le, 4, 52⟩, ⟨.ge, 5, 51⟩, ⟨.le, 5, 52⟩, ⟨.ge, 6, 51⟩, ⟨.le, 6, 52⟩, ⟨.ge, 7, 51⟩, ⟨.le, 7, 52⟩, ⟨.ge, 8, 51⟩, ⟨.le, 8, 52⟩, ⟨.ge, 9, 51⟩, ⟨.le, 9, 52⟩, ⟨.ge, 10, 51⟩, ⟨.le, 10, 52⟩, ⟨.ge, 11, 51⟩, ⟨.le, 11, 52⟩, ⟨.ge, 12, 51⟩, ⟨.le, 12, 52⟩, ⟨.ge, 13, 51⟩, ⟨.le, 13, 52⟩, ⟨.ge, 14, 51⟩, ⟨.le, 14, 52⟩, ⟨.ge, 15, 51⟩, ⟨.le, 15, 52⟩, ⟨.ge, 16, 51⟩, ⟨.le, 16, 52⟩, ⟨.ge, 17, 51⟩, ⟨.le, 17, 52⟩, ⟨.ge, 18, 51⟩, ⟨.le, 18, 52⟩, ⟨.ge, 19, 53⟩, ⟨.le, 19, 21⟩, ⟨.ge, 20, 51⟩, ⟨.le, 20, 52⟩]⟩
def stepIds : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]
theorem refines : Corresponds stepSource g :=
  LeapLib.Law.KernelIR.sound stepSource g stepIds (by decide +kernel)
#print axioms refines
