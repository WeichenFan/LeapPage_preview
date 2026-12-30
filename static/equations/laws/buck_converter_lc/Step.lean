import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract buck_converter_lc, SHA-256 4019909ff7545bed63591b2ead795440f3a2fa6524df53833ff4ba5706b1a840. `s j` are the states, `u k` the inputs:
(s 0) i_L
(s 1) v_out
(s 2) overcurrent
(s 3) I_in_avg
(s 4) P_copper
(s 5) invalid
(u 0) L_f
(u 1) R_L
(u 2) C_f
(u 3) I_peak
(u 4) dt
(u 5) V_in
(u 6) duty
(u 7) I_load
-/

/-- v_sw -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((u 6) * (u 5))
/-- v_ind -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((c0 s u) - ((u 1) * (s 0))) - (s 1))
/-- i_new -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 4) * ((c1 s u) / (u 0))))
/-- v_new -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 4) * (((c2 s u) - (u 7)) / (u 2))))
/-- next.i_L -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.v_out -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.I_in_avg -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((u 6) * (c4 s u))
/-- next.P_copper -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((u 1) * ((s 0) ^ 2))
/-- next.overcurrent -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (sel ((u 3) < (abs (c4 s u))) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-500:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (500:ℝ)) ∧ ((-100:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (500:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/10000000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (50:ℝ)) ∧ ((1/100000000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (10:ℝ)) ∧ ((1:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (450:ℝ)) ∧ ((1/100000000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/100:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1000:ℝ)) ∧ ((0:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1:ℝ)) ∧ ((-400:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (400:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 5)) ∧ ((s 5) ≤ (0:ℝ)) ∧ (((((u 1) * (u 2)) * (u 4)) + ((u 4) ^ 2)) ≤ ((u 0) * (u 2)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c4 s u), (c5 s u), (c8 s u), (c6 s u), (c7 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨6, 8, [
    .bin .mul 11 12,
    .bin .mul 0 7,
    .bin .sub 14 15,
    .bin .sub 16 1,
    .una .rcp 6,
    .bin .mul 17 18,
    .bin .mul 10 19,
    .bin .add 0 20,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x407f400000000000 (500) 1,
    .lit 0xc07f400000000000 (-500) 1,
    .bin .sub 24 0,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 25 26 22 26,
    .bin .sub 22 27,
    .bin .sub 0 23,
    .ite .gt 29 26 26 28,
    .lit 0xc059000000000000 (-100) 1,
    .bin .sub 31 1,
    .ite .gt 32 26 22 26,
    .bin .sub 22 33,
    .bin .sub 1 23,
    .ite .gt 35 26 26 34,
    .ite .gt 30 26 36 26,
    .una .neg 2,
    .ite .gt 38 26 22 26,
    .bin .sub 22 39,
    .bin .sub 2 22,
    .ite .gt 41 26 26 40,
    .ite .gt 37 26 42 26,
    .lit 0x3e7ad7f29abcaf48 (1) 10000000,
    .bin .sub 44 6,
    .ite .gt 45 26 22 26,
    .bin .sub 22 46,
    .bin .sub 6 22,
    .ite .gt 48 26 26 47,
    .ite .gt 43 26 49 26,
    .una .neg 7,
    .ite .gt 51 26 22 26,
    .bin .sub 22 52,
    .lit 0x4049000000000000 (50) 1,
    .bin .sub 7 54,
    .ite .gt 55 26 26 53,
    .ite .gt 50 26 56 26,
    .lit 0x3e45798ee2308c3a (1) 100000000,
    .bin .sub 58 8,
    .ite .gt 59 26 22 26,
    .bin .sub 22 60,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 8 62,
    .ite .gt 63 26 26 61,
    .ite .gt 57 26 64 26,
    .bin .sub 22 9,
    .ite .gt 66 26 22 26,
    .bin .sub 22 67,
    .lit 0x407c200000000000 (450) 1,
    .bin .sub 9 69,
    .ite .gt 70 26 26 68,
    .ite .gt 65 26 71 26,
    .bin .sub 58 10,
    .ite .gt 73 26 22 26,
    .bin .sub 22 74,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 10 76,
    .ite .gt 77 26 26 75,
    .ite .gt 72 26 78 26,
    .una .neg 11,
    .ite .gt 80 26 22 26,
    .bin .sub 22 81,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 11 83,
    .ite .gt 84 26 26 82,
    .ite .gt 79 26 85 26,
    .una .neg 12,
    .ite .gt 87 26 22 26,
    .bin .sub 22 88,
    .bin .sub 12 22,
    .ite .gt 90 26 26 89,
    .ite .gt 86 26 91 26,
    .lit 0x4079000000000000 (400) 1,
    .lit 0xc079000000000000 (-400) 1,
    .bin .sub 94 13,
    .ite .gt 95 26 22 26,
    .bin .sub 22 96,
    .bin .sub 13 93,
    .ite .gt 98 26 26 97,
    .ite .gt 92 26 99 26,
    .bin .mul 7 8,
    .bin .mul 10 101,
    .bin .mul 10 10,
    .bin .add 102 103,
    .bin .mul 6 8,
    .bin .sub 104 105,
    .ite .gt 106 26 26 100,
    .una .abs 0,
    .una .abs 1,
    .bin .add 108 109,
    .una .abs 2,
    .bin .add 110 111,
    .una .abs 5,
    .bin .add 112 113,
    .una .abs 6,
    .bin .add 114 115,
    .una .abs 7,
    .bin .add 116 117,
    .una .abs 8,
    .bin .add 118 119,
    .una .abs 9,
    .bin .add 120 121,
    .una .abs 10,
    .bin .add 122 123,
    .una .abs 11,
    .bin .add 124 125,
    .una .abs 12,
    .bin .add 126 127,
    .una .abs 13,
    .bin .add 128 129,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 131 130,
    .ite .gt 132 26 22 26,
    .una .neg 5,
    .ite .gt 134 26 26 133,
    .ite .gt 5 26 26 135,
    .ite .gt 136 26 107 26,
    .ite .gt 137 26 21 0,
    .bin .sub 21 13,
    .una .rcp 8,
    .bin .mul 139 140,
    .bin .mul 10 141,
    .bin .add 1 142,
    .ite .gt 137 26 143 1,
    .una .abs 21,
    .bin .sub 145 9,
    .ite .gt 146 26 22 2,
    .ite .gt 137 26 147 2,
    .bin .mul 12 21,
    .ite .gt 137 26 149 3,
    .bin .mul 0 0,
    .bin .mul 7 151,
    .ite .gt 137 26 152 4,
    .ite .gt 137 26 26 22,
    .lit 0x3e7ad7f29abcaf48 (944473296573929) 9444732965739290427392,
    .lit 0x3e45798ee2308c3a (3022314549036573) 302231454903657293676544,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488],
  [138, 144, 148, 150, 153, 154], [⟨.ge, 0, 24⟩, ⟨.le, 0, 23⟩, ⟨.ge, 1, 31⟩, ⟨.le, 1, 23⟩, ⟨.ge, 2, 26⟩, ⟨.le, 2, 22⟩, ⟨.ge, 5, 26⟩, ⟨.le, 5, 26⟩, ⟨.ge, 6, 155⟩, ⟨.le, 6, 22⟩, ⟨.ge, 7, 26⟩, ⟨.le, 7, 54⟩, ⟨.ge, 8, 156⟩, ⟨.le, 8, 62⟩, ⟨.ge, 9, 22⟩, ⟨.le, 9, 69⟩, ⟨.ge, 10, 156⟩, ⟨.le, 10, 157⟩, ⟨.ge, 11, 26⟩, ⟨.le, 11, 83⟩, ⟨.ge, 12, 26⟩, ⟨.le, 12, 22⟩, ⟨.ge, 13, 94⟩, ⟨.le, 13, 93⟩]⟩

def B0 : List Node := [.bin .mul 11 12, .bin .mul 0 7, .bin .sub 14 15, .bin .sub 16 1, .una .rcp 6, .bin .mul 17 18, .bin .mul 10 19, .bin .add 0 20, .lit 0x3ff0000000000000 (1) 1, .lit 0x407f400000000000 (500) 1, .lit 0xc07f400000000000 (-500) 1, .bin .sub 24 0, .lit 0x0000000000000000 (0) 1, .ite .gt 25 26 22 26, .bin .sub 22 27, .bin .sub 0 23, .ite .gt 29 26 26 28, .lit 0xc059000000000000 (-100) 1, .bin .sub 31 1, .ite .gt 32 26 22 26, .bin .sub 22 33, .bin .sub 1 23, .ite .gt 35 26 26 34, .ite .gt 30 26 36 26, .una .neg 2]
def B1 : List Node := [.ite .gt 38 26 22 26, .bin .sub 22 39, .bin .sub 2 22, .ite .gt 41 26 26 40, .ite .gt 37 26 42 26, .lit 0x3e7ad7f29abcaf48 (1) 10000000, .bin .sub 44 6, .ite .gt 45 26 22 26, .bin .sub 22 46, .bin .sub 6 22, .ite .gt 48 26 26 47, .ite .gt 43 26 49 26, .una .neg 7, .ite .gt 51 26 22 26, .bin .sub 22 52, .lit 0x4049000000000000 (50) 1, .bin .sub 7 54, .ite .gt 55 26 26 53, .ite .gt 50 26 56 26, .lit 0x3e45798ee2308c3a (1) 100000000, .bin .sub 58 8, .ite .gt 59 26 22 26, .bin .sub 22 60, .lit 0x4024000000000000 (10) 1, .bin .sub 8 62]
def B2 : List Node := [.ite .gt 63 26 26 61, .ite .gt 57 26 64 26, .bin .sub 22 9, .ite .gt 66 26 22 26, .bin .sub 22 67, .lit 0x407c200000000000 (450) 1, .bin .sub 9 69, .ite .gt 70 26 26 68, .ite .gt 65 26 71 26, .bin .sub 58 10, .ite .gt 73 26 22 26, .bin .sub 22 74, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 10 76, .ite .gt 77 26 26 75, .ite .gt 72 26 78 26, .una .neg 11, .ite .gt 80 26 22 26, .bin .sub 22 81, .lit 0x408f400000000000 (1000) 1, .bin .sub 11 83, .ite .gt 84 26 26 82, .ite .gt 79 26 85 26, .una .neg 12, .ite .gt 87 26 22 26]
def B3 : List Node := [.bin .sub 22 88, .bin .sub 12 22, .ite .gt 90 26 26 89, .ite .gt 86 26 91 26, .lit 0x4079000000000000 (400) 1, .lit 0xc079000000000000 (-400) 1, .bin .sub 94 13, .ite .gt 95 26 22 26, .bin .sub 22 96, .bin .sub 13 93, .ite .gt 98 26 26 97, .ite .gt 92 26 99 26, .bin .mul 7 8, .bin .mul 10 101, .bin .mul 10 10, .bin .add 102 103, .bin .mul 6 8, .bin .sub 104 105, .ite .gt 106 26 26 100, .una .abs 0, .una .abs 1, .bin .add 108 109, .una .abs 2, .bin .add 110 111, .una .abs 5]
def B4 : List Node := [.bin .add 112 113, .una .abs 6, .bin .add 114 115, .una .abs 7, .bin .add 116 117, .una .abs 8, .bin .add 118 119, .una .abs 9, .bin .add 120 121, .una .abs 10, .bin .add 122 123, .una .abs 11, .bin .add 124 125, .una .abs 12, .bin .add 126 127, .una .abs 13, .bin .add 128 129, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 131 130, .ite .gt 132 26 22 26, .una .neg 5, .ite .gt 134 26 26 133, .ite .gt 5 26 26 135, .ite .gt 136 26 107 26, .ite .gt 137 26 21 0]
def B5 : List Node := [.bin .sub 21 13, .una .rcp 8, .bin .mul 139 140, .bin .mul 10 141, .bin .add 1 142, .ite .gt 137 26 143 1, .una .abs 21, .bin .sub 145 9, .ite .gt 146 26 22 2, .ite .gt 137 26 147 2, .bin .mul 12 21, .ite .gt 137 26 149 3, .bin .mul 0 0, .bin .mul 7 151, .ite .gt 137 26 152 4, .ite .gt 137 26 26 22, .lit 0x3e7ad7f29abcaf48 (944473296573929) 9444732965739290427392, .lit 0x3e45798ee2308c3a (3022314549036573) 302231454903657293676544, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488]
def T5 : List Node := B5
def T4 : List Node := B4 ++ T5
def T3 : List Node := B3 ++ T4
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 6, f k = s k
  input : ∀ k < 8, f (6 + k) = u k
  rows : Rows f T0 14
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 14 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 14 ∧ Rows f T1 39 := rows_append B0 T1 14 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 39 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 39 ∧ Rows f T2 64 := rows_append B1 T2 39 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 64 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 64 ∧ Rows f T3 89 := rows_append B2 T3 64 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 89 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 89 ∧ Rows f T4 114 := rows_append B3 T4 89 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 114 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 114 ∧ Rows f T5 139 := rows_append B4 T5 114 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 139 := (k4 E).2
theorem S0 (E : Eqs s u f) : f 14 = f 11 * f 12 ∧ f 15 = f 0 * f 7 ∧ f 16 = f 14 - f 15 ∧ f 17 = f 16 - f 1 ∧ f 18 = (f 6)⁻¹ ∧ f 19 = f 17 * f 18 ∧ f 20 = f 10 * f 19 ∧ f 21 = f 0 + f 20 ∧ f 22 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 24 = (((-500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 25 = f 24 - f 0 ∧ f 26 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 27 = sel (f 26 < f 25) (f 22) (f 26) ∧ f 28 = f 22 - f 27 ∧ f 29 = f 0 - f 23 ∧ f 30 = sel (f 26 < f 29) (f 26) (f 28) ∧ f 31 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 32 = f 31 - f 1 ∧ f 33 = sel (f 26 < f 32) (f 22) (f 26) ∧ f 34 = f 22 - f 33 ∧ f 35 = f 1 - f 23 ∧ f 36 = sel (f 26 < f 35) (f 26) (f 34) ∧ f 37 = sel (f 26 < f 30) (f 36) (f 26) ∧ f 38 = -f 2 ∧ True := (k0 E).1
theorem r14 (E : Eqs s u f) : f 14 = f 11 * f 12 := (S0 E).1
theorem r15 (E : Eqs s u f) : f 15 = f 0 * f 7 := (S0 E).2.1
theorem r16 (E : Eqs s u f) : f 16 = f 14 - f 15 := (S0 E).2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 16 - f 1 := (S0 E).2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = (f 6)⁻¹ := (S0 E).2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = f 17 * f 18 := (S0 E).2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 10 * f 19 := (S0 E).2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 0 + f 20 := (S0 E).2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = (((-500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 24 - f 0 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = sel (f 26 < f 25) (f 22) (f 26) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 22 - f 27 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 0 - f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 26 < f 29) (f 26) (f 28) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = (((-100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 31 - f 1 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = sel (f 26 < f 32) (f 22) (f 26) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 22 - f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 1 - f 23 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = sel (f 26 < f 35) (f 26) (f 34) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = sel (f 26 < f 30) (f 36) (f 26) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = -f 2 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 39 = sel (f 26 < f 38) (f 22) (f 26) ∧ f 40 = f 22 - f 39 ∧ f 41 = f 2 - f 22 ∧ f 42 = sel (f 26 < f 41) (f 26) (f 40) ∧ f 43 = sel (f 26 < f 37) (f 42) (f 26) ∧ f 44 = (((1) : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) ∧ f 45 = f 44 - f 6 ∧ f 46 = sel (f 26 < f 45) (f 22) (f 26) ∧ f 47 = f 22 - f 46 ∧ f 48 = f 6 - f 22 ∧ f 49 = sel (f 26 < f 48) (f 26) (f 47) ∧ f 50 = sel (f 26 < f 43) (f 49) (f 26) ∧ f 51 = -f 7 ∧ f 52 = sel (f 26 < f 51) (f 22) (f 26) ∧ f 53 = f 22 - f 52 ∧ f 54 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 55 = f 7 - f 54 ∧ f 56 = sel (f 26 < f 55) (f 26) (f 53) ∧ f 57 = sel (f 26 < f 50) (f 56) (f 26) ∧ f 58 = (((1) : ℤ) : ℝ) / ((100000000 : ℕ) : ℝ) ∧ f 59 = f 58 - f 8 ∧ f 60 = sel (f 26 < f 59) (f 22) (f 26) ∧ f 61 = f 22 - f 60 ∧ f 62 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 63 = f 8 - f 62 ∧ True := (k1 E).1
theorem r39 (E : Eqs s u f) : f 39 = sel (f 26 < f 38) (f 22) (f 26) := (S1 E).1
theorem r40 (E : Eqs s u f) : f 40 = f 22 - f 39 := (S1 E).2.1
theorem r41 (E : Eqs s u f) : f 41 = f 2 - f 22 := (S1 E).2.2.1
theorem r42 (E : Eqs s u f) : f 42 = sel (f 26 < f 41) (f 26) (f 40) := (S1 E).2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = sel (f 26 < f 37) (f 42) (f 26) := (S1 E).2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = (((1) : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 44 - f 6 := (S1 E).2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = sel (f 26 < f 45) (f 22) (f 26) := (S1 E).2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = f 22 - f 46 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 6 - f 22 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 26 < f 48) (f 26) (f 47) := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 26 < f 43) (f 49) (f 26) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = -f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = sel (f 26 < f 51) (f 22) (f 26) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 22 - f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (((50) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 7 - f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 26 < f 55) (f 26) (f 53) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = sel (f 26 < f 50) (f 56) (f 26) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (((1) : ℤ) : ℝ) / ((100000000 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 58 - f 8 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = sel (f 26 < f 59) (f 22) (f 26) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = f 22 - f 60 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 8 - f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 64 = sel (f 26 < f 63) (f 26) (f 61) ∧ f 65 = sel (f 26 < f 57) (f 64) (f 26) ∧ f 66 = f 22 - f 9 ∧ f 67 = sel (f 26 < f 66) (f 22) (f 26) ∧ f 68 = f 22 - f 67 ∧ f 69 = (((450) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 70 = f 9 - f 69 ∧ f 71 = sel (f 26 < f 70) (f 26) (f 68) ∧ f 72 = sel (f 26 < f 65) (f 71) (f 26) ∧ f 73 = f 58 - f 10 ∧ f 74 = sel (f 26 < f 73) (f 22) (f 26) ∧ f 75 = f 22 - f 74 ∧ f 76 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 77 = f 10 - f 76 ∧ f 78 = sel (f 26 < f 77) (f 26) (f 75) ∧ f 79 = sel (f 26 < f 72) (f 78) (f 26) ∧ f 80 = -f 11 ∧ f 81 = sel (f 26 < f 80) (f 22) (f 26) ∧ f 82 = f 22 - f 81 ∧ f 83 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 84 = f 11 - f 83 ∧ f 85 = sel (f 26 < f 84) (f 26) (f 82) ∧ f 86 = sel (f 26 < f 79) (f 85) (f 26) ∧ f 87 = -f 12 ∧ f 88 = sel (f 26 < f 87) (f 22) (f 26) ∧ True := (k2 E).1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 26 < f 63) (f 26) (f 61) := (S2 E).1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 26 < f 57) (f 64) (f 26) := (S2 E).2.1
theorem r66 (E : Eqs s u f) : f 66 = f 22 - f 9 := (S2 E).2.2.1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 26 < f 66) (f 22) (f 26) := (S2 E).2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 22 - f 67 := (S2 E).2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = (((450) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 9 - f 69 := (S2 E).2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 26 < f 70) (f 26) (f 68) := (S2 E).2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = sel (f 26 < f 65) (f 71) (f 26) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = f 58 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 26 < f 73) (f 22) (f 26) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 22 - f 74 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 10 - f 76 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = sel (f 26 < f 77) (f 26) (f 75) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 26 < f 72) (f 78) (f 26) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = -f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 26 < f 80) (f 22) (f 26) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 22 - f 81 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 11 - f 83 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 26 < f 84) (f 26) (f 82) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 26 < f 79) (f 85) (f 26) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = -f 12 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = sel (f 26 < f 87) (f 22) (f 26) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 89 = f 22 - f 88 ∧ f 90 = f 12 - f 22 ∧ f 91 = sel (f 26 < f 90) (f 26) (f 89) ∧ f 92 = sel (f 26 < f 86) (f 91) (f 26) ∧ f 93 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 94 = (((-400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 95 = f 94 - f 13 ∧ f 96 = sel (f 26 < f 95) (f 22) (f 26) ∧ f 97 = f 22 - f 96 ∧ f 98 = f 13 - f 93 ∧ f 99 = sel (f 26 < f 98) (f 26) (f 97) ∧ f 100 = sel (f 26 < f 92) (f 99) (f 26) ∧ f 101 = f 7 * f 8 ∧ f 102 = f 10 * f 101 ∧ f 103 = f 10 * f 10 ∧ f 104 = f 102 + f 103 ∧ f 105 = f 6 * f 8 ∧ f 106 = f 104 - f 105 ∧ f 107 = sel (f 26 < f 106) (f 26) (f 100) ∧ f 108 = |f 0| ∧ f 109 = |f 1| ∧ f 110 = f 108 + f 109 ∧ f 111 = |f 2| ∧ f 112 = f 110 + f 111 ∧ f 113 = |f 5| ∧ True := (k3 E).1
theorem r89 (E : Eqs s u f) : f 89 = f 22 - f 88 := (S3 E).1
theorem r90 (E : Eqs s u f) : f 90 = f 12 - f 22 := (S3 E).2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 26 < f 90) (f 26) (f 89) := (S3 E).2.2.1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 26 < f 86) (f 91) (f 26) := (S3 E).2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = (((400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = (((-400) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 94 - f 13 := (S3 E).2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 26 < f 95) (f 22) (f 26) := (S3 E).2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = f 22 - f 96 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 13 - f 93 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 26 < f 98) (f 26) (f 97) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 26 < f 92) (f 99) (f 26) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 7 * f 8 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = f 10 * f 101 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 10 * f 10 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = f 102 + f 103 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 6 * f 8 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 104 - f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 26 < f 106) (f 26) (f 100) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = |f 0| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = |f 1| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 108 + f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = |f 2| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = f 110 + f 111 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = |f 5| := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 114 = f 112 + f 113 ∧ f 115 = |f 6| ∧ f 116 = f 114 + f 115 ∧ f 117 = |f 7| ∧ f 118 = f 116 + f 117 ∧ f 119 = |f 8| ∧ f 120 = f 118 + f 119 ∧ f 121 = |f 9| ∧ f 122 = f 120 + f 121 ∧ f 123 = |f 10| ∧ f 124 = f 122 + f 123 ∧ f 125 = |f 11| ∧ f 126 = f 124 + f 125 ∧ f 127 = |f 12| ∧ f 128 = f 126 + f 127 ∧ f 129 = |f 13| ∧ f 130 = f 128 + f 129 ∧ f 131 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 132 = f 131 - f 130 ∧ f 133 = sel (f 26 < f 132) (f 22) (f 26) ∧ f 134 = -f 5 ∧ f 135 = sel (f 26 < f 134) (f 26) (f 133) ∧ f 136 = sel (f 26 < f 5) (f 26) (f 135) ∧ f 137 = sel (f 26 < f 136) (f 107) (f 26) ∧ f 138 = sel (f 26 < f 137) (f 21) (f 0) ∧ True := (k4 E).1
theorem r114 (E : Eqs s u f) : f 114 = f 112 + f 113 := (S4 E).1
theorem r115 (E : Eqs s u f) : f 115 = |f 6| := (S4 E).2.1
theorem r116 (E : Eqs s u f) : f 116 = f 114 + f 115 := (S4 E).2.2.1
theorem r117 (E : Eqs s u f) : f 117 = |f 7| := (S4 E).2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = f 116 + f 117 := (S4 E).2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = |f 8| := (S4 E).2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = f 118 + f 119 := (S4 E).2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = |f 9| := (S4 E).2.2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = f 120 + f 121 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = |f 10| := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = f 122 + f 123 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = |f 11| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = f 124 + f 125 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = |f 12| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = f 126 + f 127 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = |f 13| := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 128 + f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 131 - f 130 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 26 < f 132) (f 22) (f 26) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = -f 5 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 26 < f 134) (f 26) (f 133) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 26 < f 5) (f 26) (f 135) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = sel (f 26 < f 136) (f 107) (f 26) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 26 < f 137) (f 21) (f 0) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 139 = f 21 - f 13 ∧ f 140 = (f 8)⁻¹ ∧ f 141 = f 139 * f 140 ∧ f 142 = f 10 * f 141 ∧ f 143 = f 1 + f 142 ∧ f 144 = sel (f 26 < f 137) (f 143) (f 1) ∧ f 145 = |f 21| ∧ f 146 = f 145 - f 9 ∧ f 147 = sel (f 26 < f 146) (f 22) (f 2) ∧ f 148 = sel (f 26 < f 137) (f 147) (f 2) ∧ f 149 = f 12 * f 21 ∧ f 150 = sel (f 26 < f 137) (f 149) (f 3) ∧ f 151 = f 0 * f 0 ∧ f 152 = f 7 * f 151 ∧ f 153 = sel (f 26 < f 137) (f 152) (f 4) ∧ f 154 = sel (f 26 < f 137) (f 26) (f 22) ∧ f 155 = (((944473296573929) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) ∧ f 156 = (((3022314549036573) : ℤ) : ℝ) / ((302231454903657293676544 : ℕ) : ℝ) ∧ f 157 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ True := a5 E
theorem r139 (E : Eqs s u f) : f 139 = f 21 - f 13 := (S5 E).1
theorem r140 (E : Eqs s u f) : f 140 = (f 8)⁻¹ := (S5 E).2.1
theorem r141 (E : Eqs s u f) : f 141 = f 139 * f 140 := (S5 E).2.2.1
theorem r142 (E : Eqs s u f) : f 142 = f 10 * f 141 := (S5 E).2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 1 + f 142 := (S5 E).2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 26 < f 137) (f 143) (f 1) := (S5 E).2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = |f 21| := (S5 E).2.2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 145 - f 9 := (S5 E).2.2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = sel (f 26 < f 146) (f 22) (f 2) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 26 < f 137) (f 147) (f 2) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 12 * f 21 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 26 < f 137) (f 149) (f 3) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 0 * f 0 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 7 * f 151 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = sel (f 26 < f 137) (f 152) (f 4) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 26 < f 137) (f 26) (f 22) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = (((944473296573929) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = (((3022314549036573) : ℤ) : ℝ) / ((302231454903657293676544 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 0) := E.input 0 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 1) := E.input 1 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 2) := E.input 2 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 3) := E.input 3 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 4) := E.input 4 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 5) := E.input 5 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 6) := E.input 6 (by decide)
theorem l13 (E : Eqs s u f) : f 13 = (u 7) := E.input 7 (by decide)
theorem n22 (E : Eqs s u f) : f 22 = (1:ℝ) := lit_of (r22 E) (by norm_num)
theorem n23 (E : Eqs s u f) : f 23 = (500:ℝ) := lit_of (r23 E) (by norm_num)
theorem n24 (E : Eqs s u f) : f 24 = (-500:ℝ) := lit_of (r24 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (0:ℝ) := lit_of (r26 E) (by norm_num)
theorem n31 (E : Eqs s u f) : f 31 = (-100:ℝ) := lit_of (r31 E) (by norm_num)
theorem n44 (E : Eqs s u f) : f 44 = (1/10000000:ℝ) := lit_of (r44 E) (by norm_num)
theorem n54 (E : Eqs s u f) : f 54 = (50:ℝ) := lit_of (r54 E) (by norm_num)
theorem n58 (E : Eqs s u f) : f 58 = (1/100000000:ℝ) := lit_of (r58 E) (by norm_num)
theorem n62 (E : Eqs s u f) : f 62 = (10:ℝ) := lit_of (r62 E) (by norm_num)
theorem n69 (E : Eqs s u f) : f 69 = (450:ℝ) := lit_of (r69 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (1/100:ℝ) := lit_of (r76 E) (by norm_num)
theorem n83 (E : Eqs s u f) : f 83 = (1000:ℝ) := lit_of (r83 E) (by norm_num)
theorem n93 (E : Eqs s u f) : f 93 = (400:ℝ) := lit_of (r93 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (-400:ℝ) := lit_of (r94 E) (by norm_num)
theorem n131 (E : Eqs s u f) : f 131 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r131 E) (by norm_num)
theorem n155 (E : Eqs s u f) : f 155 = (944473296573929/9444732965739290427392:ℝ) := lit_of (r155 E) (by norm_num)
theorem n156 (E : Eqs s u f) : f 156 = (3022314549036573/302231454903657293676544:ℝ) := lit_of (r156 E) (by norm_num)
theorem n157 (E : Eqs s u f) : f 157 = (5764607523034235/576460752303423488:ℝ) := lit_of (r157 E) (by norm_num)
def P27 (f : ℕ → ℝ) : Prop := (f 26 < f 25)
theorem b27 (E : Eqs s u f) : Says (f 27) (P27 f) := says_if (r27 E) (n22 E) (n26 E) Iff.rfl
def P28 (f : ℕ → ℝ) : Prop := ¬P27 f
theorem b28 (E : Eqs s u f) : Says (f 28) (P28 f) := says_not (r28 E) (n22 E) (b27 E)
def P30 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 29) ∧ P28 f
theorem b30 (E : Eqs s u f) : Says (f 30) (P30 f) := says_and_not (r30 E) Iff.rfl (n26 E) (b28 E)
def P33 (f : ℕ → ℝ) : Prop := (f 26 < f 32)
theorem b33 (E : Eqs s u f) : Says (f 33) (P33 f) := says_if (r33 E) (n22 E) (n26 E) Iff.rfl
def P34 (f : ℕ → ℝ) : Prop := ¬P33 f
theorem b34 (E : Eqs s u f) : Says (f 34) (P34 f) := says_not (r34 E) (n22 E) (b33 E)
def P36 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 35) ∧ P34 f
theorem b36 (E : Eqs s u f) : Says (f 36) (P36 f) := says_and_not (r36 E) Iff.rfl (n26 E) (b34 E)
def P37 (f : ℕ → ℝ) : Prop := P30 f ∧ P36 f
theorem b37 (E : Eqs s u f) : Says (f 37) (P37 f) := says_and (r37 E) ((gt_zero (n26 E) rfl).trans (says_pos (b30 E))) (b36 E) (n26 E)
def P39 (f : ℕ → ℝ) : Prop := (f 26 < f 38)
theorem b39 (E : Eqs s u f) : Says (f 39) (P39 f) := says_if (r39 E) (n22 E) (n26 E) Iff.rfl
def P40 (f : ℕ → ℝ) : Prop := ¬P39 f
theorem b40 (E : Eqs s u f) : Says (f 40) (P40 f) := says_not (r40 E) (n22 E) (b39 E)
def P42 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 41) ∧ P40 f
theorem b42 (E : Eqs s u f) : Says (f 42) (P42 f) := says_and_not (r42 E) Iff.rfl (n26 E) (b40 E)
def P43 (f : ℕ → ℝ) : Prop := P37 f ∧ P42 f
theorem b43 (E : Eqs s u f) : Says (f 43) (P43 f) := says_and (r43 E) ((gt_zero (n26 E) rfl).trans (says_pos (b37 E))) (b42 E) (n26 E)
def P46 (f : ℕ → ℝ) : Prop := (f 26 < f 45)
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_if (r46 E) (n22 E) (n26 E) Iff.rfl
def P47 (f : ℕ → ℝ) : Prop := ¬P46 f
theorem b47 (E : Eqs s u f) : Says (f 47) (P47 f) := says_not (r47 E) (n22 E) (b46 E)
def P49 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 48) ∧ P47 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and_not (r49 E) Iff.rfl (n26 E) (b47 E)
def P50 (f : ℕ → ℝ) : Prop := P43 f ∧ P49 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_and (r50 E) ((gt_zero (n26 E) rfl).trans (says_pos (b43 E))) (b49 E) (n26 E)
def P52 (f : ℕ → ℝ) : Prop := (f 26 < f 51)
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_if (r52 E) (n22 E) (n26 E) Iff.rfl
def P53 (f : ℕ → ℝ) : Prop := ¬P52 f
theorem b53 (E : Eqs s u f) : Says (f 53) (P53 f) := says_not (r53 E) (n22 E) (b52 E)
def P56 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 55) ∧ P53 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and_not (r56 E) Iff.rfl (n26 E) (b53 E)
def P57 (f : ℕ → ℝ) : Prop := P50 f ∧ P56 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_and (r57 E) ((gt_zero (n26 E) rfl).trans (says_pos (b50 E))) (b56 E) (n26 E)
def P60 (f : ℕ → ℝ) : Prop := (f 26 < f 59)
theorem b60 (E : Eqs s u f) : Says (f 60) (P60 f) := says_if (r60 E) (n22 E) (n26 E) Iff.rfl
def P61 (f : ℕ → ℝ) : Prop := ¬P60 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_not (r61 E) (n22 E) (b60 E)
def P64 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 63) ∧ P61 f
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_and_not (r64 E) Iff.rfl (n26 E) (b61 E)
def P65 (f : ℕ → ℝ) : Prop := P57 f ∧ P64 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and (r65 E) ((gt_zero (n26 E) rfl).trans (says_pos (b57 E))) (b64 E) (n26 E)
def P67 (f : ℕ → ℝ) : Prop := (f 26 < f 66)
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_if (r67 E) (n22 E) (n26 E) Iff.rfl
def P68 (f : ℕ → ℝ) : Prop := ¬P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_not (r68 E) (n22 E) (b67 E)
def P71 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 70) ∧ P68 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and_not (r71 E) Iff.rfl (n26 E) (b68 E)
def P72 (f : ℕ → ℝ) : Prop := P65 f ∧ P71 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_and (r72 E) ((gt_zero (n26 E) rfl).trans (says_pos (b65 E))) (b71 E) (n26 E)
def P74 (f : ℕ → ℝ) : Prop := (f 26 < f 73)
theorem b74 (E : Eqs s u f) : Says (f 74) (P74 f) := says_if (r74 E) (n22 E) (n26 E) Iff.rfl
def P75 (f : ℕ → ℝ) : Prop := ¬P74 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_not (r75 E) (n22 E) (b74 E)
def P78 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 77) ∧ P75 f
theorem b78 (E : Eqs s u f) : Says (f 78) (P78 f) := says_and_not (r78 E) Iff.rfl (n26 E) (b75 E)
def P79 (f : ℕ → ℝ) : Prop := P72 f ∧ P78 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and (r79 E) ((gt_zero (n26 E) rfl).trans (says_pos (b72 E))) (b78 E) (n26 E)
def P81 (f : ℕ → ℝ) : Prop := (f 26 < f 80)
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_if (r81 E) (n22 E) (n26 E) Iff.rfl
def P82 (f : ℕ → ℝ) : Prop := ¬P81 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_not (r82 E) (n22 E) (b81 E)
def P85 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 84) ∧ P82 f
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_and_not (r85 E) Iff.rfl (n26 E) (b82 E)
def P86 (f : ℕ → ℝ) : Prop := P79 f ∧ P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and (r86 E) ((gt_zero (n26 E) rfl).trans (says_pos (b79 E))) (b85 E) (n26 E)
def P88 (f : ℕ → ℝ) : Prop := (f 26 < f 87)
theorem b88 (E : Eqs s u f) : Says (f 88) (P88 f) := says_if (r88 E) (n22 E) (n26 E) Iff.rfl
def P89 (f : ℕ → ℝ) : Prop := ¬P88 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_not (r89 E) (n22 E) (b88 E)
def P91 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 90) ∧ P89 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_and_not (r91 E) Iff.rfl (n26 E) (b89 E)
def P92 (f : ℕ → ℝ) : Prop := P86 f ∧ P91 f
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_and (r92 E) ((gt_zero (n26 E) rfl).trans (says_pos (b86 E))) (b91 E) (n26 E)
def P96 (f : ℕ → ℝ) : Prop := (f 26 < f 95)
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_if (r96 E) (n22 E) (n26 E) Iff.rfl
def P97 (f : ℕ → ℝ) : Prop := ¬P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_not (r97 E) (n22 E) (b96 E)
def P99 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 98) ∧ P97 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and_not (r99 E) Iff.rfl (n26 E) (b97 E)
def P100 (f : ℕ → ℝ) : Prop := P92 f ∧ P99 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_and (r100 E) ((gt_zero (n26 E) rfl).trans (says_pos (b92 E))) (b99 E) (n26 E)
def P107 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 106) ∧ P100 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_and_not (r107 E) Iff.rfl (n26 E) (b100 E)
def P133 (f : ℕ → ℝ) : Prop := (f 26 < f 132)
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_if (r133 E) (n22 E) (n26 E) Iff.rfl
def P135 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 134) ∧ P133 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and_not (r135 E) Iff.rfl (n26 E) (b133 E)
def P136 (f : ℕ → ℝ) : Prop := ¬(f 26 < f 5) ∧ P135 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_and_not (r136 E) Iff.rfl (n26 E) (b135 E)
def P137 (f : ℕ → ℝ) : Prop := P136 f ∧ P107 f
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_and (r137 E) ((gt_zero (n26 E) rfl).trans (says_pos (b136 E))) (b107 E) (n26 E)
def P154 (f : ℕ → ℝ) : Prop := ¬P137 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_unless (r154 E) (n26 E) (n22 E) ((gt_zero (n26 E) rfl).trans (says_pos (b137 E)))
theorem g0 (E : Eqs s u f) : ¬(f 26 < f 25) ↔ ((-500:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r25 E) (n24 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 26 < f 29) ↔ ((s 0) ≤ (500:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r29 E) (l0 E) (n23 E))))
theorem g2 (E : Eqs s u f) : ¬(f 26 < f 32) ↔ ((-100:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r32 E) (n31 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 26 < f 35) ↔ ((s 1) ≤ (500:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r35 E) (l1 E) (n23 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g4 (E : Eqs s u f) : ¬(f 26 < f 38) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff ((neg_of (r38 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 26 < f 41) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r41 E) (l2 E) (n22 E))))
theorem g6 (E : Eqs s u f) : ¬(f 26 < f 45) ↔ ((1/10000000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r45 E) (n44 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 26 < f 48) ↔ ((u 0) ≤ (1:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r48 E) (l6 E) (n22 E))))
theorem g8 (E : Eqs s u f) : ¬(f 26 < f 51) ↔ ((0:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff ((neg_of (r51 E) (l7 E)).trans (e0 (u 1)))))
theorem g9 (E : Eqs s u f) : ¬(f 26 < f 55) ↔ ((u 1) ≤ (50:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r55 E) (l7 E) (n54 E))))
theorem g10 (E : Eqs s u f) : ¬(f 26 < f 59) ↔ ((1/100000000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r59 E) (n58 E) (l8 E))))
theorem g11 (E : Eqs s u f) : ¬(f 26 < f 63) ↔ ((u 2) ≤ (10:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r63 E) (l8 E) (n62 E))))
theorem g12 (E : Eqs s u f) : ¬(f 26 < f 66) ↔ ((1:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r66 E) (n22 E) (l9 E))))
theorem g13 (E : Eqs s u f) : ¬(f 26 < f 70) ↔ ((u 3) ≤ (450:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r70 E) (l9 E) (n69 E))))
theorem g14 (E : Eqs s u f) : ¬(f 26 < f 73) ↔ ((1/100000000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r73 E) (n58 E) (l10 E))))
theorem g15 (E : Eqs s u f) : ¬(f 26 < f 77) ↔ ((u 4) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r77 E) (l10 E) (n76 E))))
theorem g16 (E : Eqs s u f) : ¬(f 26 < f 80) ↔ ((0:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff ((neg_of (r80 E) (l11 E)).trans (e0 (u 5)))))
theorem g17 (E : Eqs s u f) : ¬(f 26 < f 84) ↔ ((u 5) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r84 E) (l11 E) (n83 E))))
theorem g18 (E : Eqs s u f) : ¬(f 26 < f 87) ↔ ((0:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff ((neg_of (r87 E) (l12 E)).trans (e0 (u 6)))))
theorem g19 (E : Eqs s u f) : ¬(f 26 < f 90) ↔ ((u 6) ≤ (1:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r90 E) (l12 E) (n22 E))))
theorem g20 (E : Eqs s u f) : ¬(f 26 < f 95) ↔ ((-400:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r95 E) (n94 E) (l13 E))))
theorem g21 (E : Eqs s u f) : ¬(f 26 < f 98) ↔ ((u 7) ≤ (400:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff (sub_of (r98 E) (l13 E) (n93 E))))
theorem g22 (E : Eqs s u f) : ¬(f 26 < f 134) ↔ ((0:ℝ) ≤ (s 5)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff ((neg_of (r134 E) (l5 E)).trans (e0 (s 5)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g23 (E : Eqs s u f) : ¬(f 26 < f 5) ↔ ((s 5) ≤ (0:ℝ)) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff ((l5 E).trans (e1 (s 5)))))
theorem e2 (x0 x1 x2 x3 : ℝ) : (((x0 * (x1 * x2)) + (x0 * x0)) - (x3 * x2)) = ((((x1 * x2) * x0) + (x0 ^ 2)) - (x3 * x2)) := by field_identity
theorem g24 (E : Eqs s u f) : ¬(f 26 < f 106) ↔ (((((u 1) * (u 2)) * (u 4)) + ((u 4) ^ 2)) ≤ ((u 0) * (u 2))) := ((not_congr (gt_zero (n26 E) rfl)).trans (le_iff ((sub_of (r106 E) (add_of (r104 E) (mul_of (r102 E) (l10 E) (mul_of (r101 E) (l7 E) (l8 E))) (mul_of (r103 E) (l10 E) (l10 E))) (mul_of (r105 E) (l6 E) (l8 E))).trans (e2 (u 4) (u 1) (u 2) (u 0)))))
theorem m108 (E : Eqs s u f) (h : Valid s u) : f 108 ≤ (500:ℝ) := abs_le_of (r108 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m109 (E : Eqs s u f) (h : Valid s u) : f 109 ≤ (500:ℝ) := abs_le_of (r109 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m110 (E : Eqs s u f) (h : Valid s u) : f 110 ≤ (1000:ℝ) := add_bound (r110 E) (m108 E h) (m109 E h) (by norm_num)
theorem m111 (E : Eqs s u f) (h : Valid s u) : f 111 ≤ (1:ℝ) := abs_le_of (r111 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m112 (E : Eqs s u f) (h : Valid s u) : f 112 ≤ (1001:ℝ) := add_bound (r112 E) (m110 E h) (m111 E h) (by norm_num)
theorem m113 (E : Eqs s u f) (h : Valid s u) : f 113 ≤ (0:ℝ) := abs_le_of (r113 E) (l5 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m114 (E : Eqs s u f) (h : Valid s u) : f 114 ≤ (1001:ℝ) := add_bound (r114 E) (m112 E h) (m113 E h) (by norm_num)
theorem m115 (E : Eqs s u f) (h : Valid s u) : f 115 ≤ (1:ℝ) := abs_le_of (r115 E) (l6 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m116 (E : Eqs s u f) (h : Valid s u) : f 116 ≤ (1002:ℝ) := add_bound (r116 E) (m114 E h) (m115 E h) (by norm_num)
theorem m117 (E : Eqs s u f) (h : Valid s u) : f 117 ≤ (50:ℝ) := abs_le_of (r117 E) (l7 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m118 (E : Eqs s u f) (h : Valid s u) : f 118 ≤ (1052:ℝ) := add_bound (r118 E) (m116 E h) (m117 E h) (by norm_num)
theorem m119 (E : Eqs s u f) (h : Valid s u) : f 119 ≤ (10:ℝ) := abs_le_of (r119 E) (l8 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m120 (E : Eqs s u f) (h : Valid s u) : f 120 ≤ (1062:ℝ) := add_bound (r120 E) (m118 E h) (m119 E h) (by norm_num)
theorem m121 (E : Eqs s u f) (h : Valid s u) : f 121 ≤ (450:ℝ) := abs_le_of (r121 E) (l9 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m122 (E : Eqs s u f) (h : Valid s u) : f 122 ≤ (1512:ℝ) := add_bound (r122 E) (m120 E h) (m121 E h) (by norm_num)
theorem m123 (E : Eqs s u f) (h : Valid s u) : f 123 ≤ (1/100:ℝ) := abs_le_of (r123 E) (l10 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m124 (E : Eqs s u f) (h : Valid s u) : f 124 ≤ (151201/100:ℝ) := add_bound (r124 E) (m122 E h) (m123 E h) (by norm_num)
theorem m125 (E : Eqs s u f) (h : Valid s u) : f 125 ≤ (1000:ℝ) := abs_le_of (r125 E) (l11 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m126 (E : Eqs s u f) (h : Valid s u) : f 126 ≤ (251201/100:ℝ) := add_bound (r126 E) (m124 E h) (m125 E h) (by norm_num)
theorem m127 (E : Eqs s u f) (h : Valid s u) : f 127 ≤ (1:ℝ) := abs_le_of (r127 E) (l12 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m128 (E : Eqs s u f) (h : Valid s u) : f 128 ≤ (251301/100:ℝ) := add_bound (r128 E) (m126 E h) (m127 E h) (by norm_num)
theorem m129 (E : Eqs s u f) (h : Valid s u) : f 129 ≤ (400:ℝ) := abs_le_of (r129 E) (l13 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m130 (E : Eqs s u f) (h : Valid s u) : f 130 ≤ (291301/100:ℝ) := add_bound (r130 E) (m128 E h) (m129 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P137 f) : Valid s u := by
  have q0 := q.1
  have q1 := q.2
  have q2 := q0.1
  have q3 := q0.2
  have q4 := q3.1
  have q5 := q3.2
  have q6 := q1.1
  have q7 := q1.2
  have q8 := q7.1
  have q9 := q7.2
  have q10 := q8.1
  have q11 := q8.2
  have q12 := q10.1
  have q13 := q10.2
  have q14 := q12.1
  have q15 := q12.2
  have q16 := q14.1
  have q17 := q14.2
  have q18 := q16.1
  have q19 := q16.2
  have q20 := q18.1
  have q21 := q18.2
  have q22 := q20.1
  have q23 := q20.2
  have q24 := q22.1
  have q25 := q22.2
  have q26 := q24.1
  have q27 := q24.2
  have q28 := q26.1
  have q29 := q26.2
  have q30 := q27.1
  have q31 := q27.2
  have q32 := q25.1
  have q33 := q25.2
  have q34 := q23.1
  have q35 := q23.2
  have q36 := q21.1
  have q37 := q21.2
  have q38 := q19.1
  have q39 := q19.2
  have q40 := q17.1
  have q41 := q17.2
  have q42 := q15.1
  have q43 := q15.2
  have q44 := q13.1
  have q45 := q13.2
  have q46 := q11.1
  have q47 := q11.2
  have q48 := q9.1
  have q49 := q9.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q29) (And.intro ((g1 E).1 q28) (And.intro ((g2 E).1 q31) (And.intro ((g3 E).1 q30) (And.intro ((g4 E).1 q33) (And.intro ((g5 E).1 q32) (And.intro ((g6 E).1 q35) ((g7 E).1 q34)))))))) (And.intro (And.intro ((g8 E).1 q37) (And.intro ((g9 E).1 q36) (And.intro ((g10 E).1 q39) (And.intro ((g11 E).1 q38) (And.intro ((g12 E).1 q41) (And.intro ((g13 E).1 q40) (And.intro ((g14 E).1 q43) ((g15 E).1 q42)))))))) (And.intro ((g16 E).1 q45) (And.intro ((g17 E).1 q44) (And.intro ((g18 E).1 q47) (And.intro ((g19 E).1 q46) (And.intro ((g20 E).1 q49) ((g21 E).1 q48)))))))) (And.intro ((g22 E).1 q4) (And.intro ((g23 E).1 q2) ((g24 E).1 q6))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P137 f := by
  have v30 : P30 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v36 : P36 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v37 : P37 f := And.intro v30 v36
  have v42 : P42 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v43 : P43 f := And.intro v37 v42
  have v49 : P49 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v50 : P50 f := And.intro v43 v49
  have v56 : P56 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v57 : P57 f := And.intro v50 v56
  have v64 : P64 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v65 : P65 f := And.intro v57 v64
  have v71 : P71 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v72 : P72 f := And.intro v65 v71
  have v78 : P78 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v79 : P79 f := And.intro v72 v78
  have v85 : P85 f := And.intro ((g17 E).2 h.1.2.2.2.1) ((g16 E).2 h.1.2.2.1)
  have v86 : P86 f := And.intro v79 v85
  have v91 : P91 f := And.intro ((g19 E).2 h.1.2.2.2.2.2.1) ((g18 E).2 h.1.2.2.2.2.1)
  have v92 : P92 f := And.intro v86 v91
  have v99 : P99 f := And.intro ((g21 E).2 h.1.2.2.2.2.2.2.2) ((g20 E).2 h.1.2.2.2.2.2.2.1)
  have v100 : P100 f := And.intro v92 v99
  have v107 : P107 f := And.intro ((g24 E).2 h.2.2.2) v100
  have v135 : P135 f := And.intro ((g22 E).2 h.2.1) ((gt_zero (n26 E) rfl).2 (fits (r132 E) (n131 E) (m130 E h) (by norm_num)))
  have v136 : P136 f := And.intro ((g23 E).2 h.2.2.1) v135
  have v137 : P137 f := And.intro v136 v107
  exact v137
theorem valid (E : Eqs s u f) : f 26 < f 137 ↔ Valid s u :=
  ((gt_zero (n26 E) rfl).trans (says_pos (b137 E))).trans ⟨back E, forth E⟩
theorem e3 (x0 x1 : ℝ) : (x0 * x1) = (x1 * x0) := by field_identity
theorem t14 (E : Eqs s u f) : f 14 = (c0 s u) := ((mul_of (r14 E) (l11 E) (l12 E)).trans (e3 (u 5) (u 6)))
theorem e4 (x0 x1 x2 x3 : ℝ) : ((x0 - (x1 * x2)) - x3) = ((x0 - (x2 * x1)) - x3) := by field_identity
theorem t17 (E : Eqs s u f) : f 17 = (c1 s u) := ((sub_of (r17 E) (sub_of (r16 E) (t14 E) (mul_of (r15 E) (l0 E) (l7 E))) (l1 E)).trans (e4 (c0 s u) (s 0) (u 1) (s 1)))
theorem e5 (x0 x1 x2 x3 : ℝ) : (x0 + (x1 * (x2 * (x3⁻¹)))) = (x0 + (x1 * (x2 / x3))) := by field_identity
theorem t21 (E : Eqs s u f) : f 21 = (c2 s u) := ((add_of (r21 E) (l0 E) (mul_of (r20 E) (l10 E) (mul_of (r19 E) (t17 E) (rcp_of (r18 E) (l6 E))))).trans (e5 (s 0) (u 4) (c1 s u) (u 0)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 138 = (c4 s u) := (pick_yes (r138 E) (valid E) h).trans (t21 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 138 = (s 0) := (pick_no (r138 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 5 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e6 (x0 x1 x2 x3 x4 : ℝ) : (x0 + (x1 * ((x2 - x3) * (x4⁻¹)))) = (x0 + (x1 * ((x2 - x3) / x4))) := by field_identity
theorem t143 (E : Eqs s u f) : f 143 = (c3 s u) := ((add_of (r143 E) (l1 E) (mul_of (r142 E) (l10 E) (mul_of (r141 E) (sub_of (r139 E) (t21 E) (l13 E)) (rcp_of (r140 E) (l8 E))))).trans (e6 (s 1) (u 4) (c2 s u) (u 7) (u 2)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 144 = (c5 s u) := (pick_yes (r144 E) (valid E) h).trans (t143 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 144 = (s 1) := (pick_no (r144 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 5 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t145 (E : Eqs s u f) : f 145 = (abs (c4 s u)) := (abs_of (r145 E) (t21 E))
theorem t147 (E : Eqs s u f) : f 147 = (c8 s u) := (ite_of (r147 E) ((gt_zero (n26 E) rfl).trans (lt_iff (sub_of (r146 E) (t145 E) (l9 E)))) (n22 E) (l2 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 148 = (c8 s u) := (pick_yes (r148 E) (valid E) h).trans (t147 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 148 = (s 2) := (pick_no (r148 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 5 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t149 (E : Eqs s u f) : f 149 = (c6 s u) := (mul_of (r149 E) (l12 E) (t21 E))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 150 = (c6 s u) := (pick_yes (r150 E) (valid E) h).trans (t149 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 150 = (s 3) := (pick_no (r150 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 5 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e7 (x0 x1 : ℝ) : (x0 * (x1 * x1)) = (x0 * (x1 ^ 2)) := by field_identity
theorem t152 (E : Eqs s u f) : f 152 = (c7 s u) := ((mul_of (r152 E) (l7 E) (mul_of (r151 E) (l0 E) (l0 E))).trans (e7 (u 1) (s 0)))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 153 = (c7 s u) := (pick_yes (r153 E) (valid E) h).trans (t152 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 153 = (s 4) := (pick_no (r153 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 5 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 154 = (0:ℝ) := (pick_yes (r154 E) (valid E) h).trans (n26 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 154 = (1:ℝ) := (pick_no (r154 E) (valid E) h).trans (n22 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 5 then 1 else s 5 := (w5 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 362521262396457536829791222735769774771862224896 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 1047438126043485205679005767618452729559498752 k = true → prog.defR s u k := closed_sound (C := 1047438126043485205679005767618452729559498752) (K := []) (N := [6, 8]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l6 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000:ℝ)) h.1.1.2.2.2.2.2.2.1))) (And.intro (ne_of (l8 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000000:ℝ)) h.1.2.1.2.2.1))) trivial)) trivial
theorem V0 (h : Valid s u) : prog.defR s u 21 := dV h 21 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 124) (c := .gt) (a := 137) (b := 26) (x := 21) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 137 (by decide +kernel) (by decide +kernel)) (dU s u 26 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 143 := dV h 143 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 130) (c := .gt) (a := 137) (b := 26) (x := 143) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 137 (by decide +kernel) (by decide +kernel)) (dU s u 26 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 147 := dV h 147 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 134) (c := .gt) (a := 137) (b := 26) (x := 147) (y := 2) wf (by decide +kernel) (by decide +kernel) (dU s u 137 (by decide +kernel) (by decide +kernel)) (dU s u 26 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 149 := dV h 149 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 136) (c := .gt) (a := 137) (b := 26) (x := 149) (y := 3) wf (by decide +kernel) (by decide +kernel) (dU s u 137 (by decide +kernel) (by decide +kernel)) (dU s u 26 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := (dU s u 153 (by decide +kernel) (by decide +kernel))
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := (dU s u 154 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 6 8 5 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 5 then 1 else s j) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 6) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 6 8 5 Valid next := judged

#print axioms verdict
