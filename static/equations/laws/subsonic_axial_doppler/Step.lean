import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract subsonic_axial_doppler, SHA-256 e427fb02c7d60fb81cfecf62e06efdd98ae56e939a0f71db603105d62b70f36b. `s j` are the states, `u k` the inputs:
(s 0) wavelength
(s 1) received_rate
(s 2) invalid
(u 0) sound_speed
(u 1) source_rate
(u 2) source_speed
(u 3) receiver_speed
-/

/-- next.wavelength -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 0) - (u 2)) / (u 1))
/-- next.received_rate -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((u 1) * ((u 0) + (u 3))) / ((u 0) - (u 2)))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((300:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (360:ℝ)) ∧ ((100:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (1000:ℝ)) ∧ ((-60:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (60:ℝ)) ∧ ((-60:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (60:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (0:ℝ))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c0 s u), (c1 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨3, 4, [
    .bin .sub 3 5,
    .una .rcp 4,
    .bin .mul 7 8,
    .lit 0x4072c00000000000 (300) 1,
    .bin .sub 10 3,
    .lit 0x0000000000000000 (0) 1,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 11 12 13 12,
    .bin .sub 13 14,
    .lit 0x4076800000000000 (360) 1,
    .bin .sub 3 16,
    .ite .gt 17 12 12 15,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 19 4,
    .ite .gt 20 12 12 18,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 4 22,
    .ite .gt 23 12 12 21,
    .lit 0x404e000000000000 (60) 1,
    .lit 0xc04e000000000000 (-60) 1,
    .bin .sub 26 5,
    .ite .gt 27 12 12 24,
    .bin .sub 5 25,
    .ite .gt 29 12 12 28,
    .bin .sub 26 6,
    .ite .gt 31 12 12 30,
    .bin .sub 6 25,
    .ite .gt 33 12 12 32,
    .una .abs 2,
    .una .abs 3,
    .bin .add 35 36,
    .una .abs 4,
    .bin .add 37 38,
    .una .abs 5,
    .bin .add 39 40,
    .una .abs 6,
    .bin .add 41 42,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 44 43,
    .ite .gt 45 12 13 12,
    .una .neg 2,
    .ite .gt 47 12 12 46,
    .ite .gt 2 12 12 48,
    .ite .gt 49 12 34 12,
    .ite .gt 50 12 9 0,
    .bin .add 3 6,
    .bin .mul 4 52,
    .una .rcp 7,
    .bin .mul 53 54,
    .ite .gt 50 12 55 1,
    .ite .gt 50 12 12 13],
  [51, 56, 57], [⟨.ge, 2, 12⟩, ⟨.le, 2, 12⟩, ⟨.ge, 3, 10⟩, ⟨.le, 3, 16⟩, ⟨.ge, 4, 19⟩, ⟨.le, 4, 22⟩, ⟨.ge, 5, 26⟩, ⟨.le, 5, 25⟩, ⟨.ge, 6, 26⟩, ⟨.le, 6, 25⟩]⟩

def B0 : List Node := [.bin .sub 3 5, .una .rcp 4, .bin .mul 7 8, .lit 0x4072c00000000000 (300) 1, .bin .sub 10 3, .lit 0x0000000000000000 (0) 1, .lit 0x3ff0000000000000 (1) 1, .ite .gt 11 12 13 12, .bin .sub 13 14, .lit 0x4076800000000000 (360) 1, .bin .sub 3 16, .ite .gt 17 12 12 15, .lit 0x4059000000000000 (100) 1, .bin .sub 19 4, .ite .gt 20 12 12 18, .lit 0x408f400000000000 (1000) 1, .bin .sub 4 22, .ite .gt 23 12 12 21, .lit 0x404e000000000000 (60) 1, .lit 0xc04e000000000000 (-60) 1, .bin .sub 26 5, .ite .gt 27 12 12 24, .bin .sub 5 25, .ite .gt 29 12 12 28, .bin .sub 26 6]
def B1 : List Node := [.ite .gt 31 12 12 30, .bin .sub 6 25, .ite .gt 33 12 12 32, .una .abs 2, .una .abs 3, .bin .add 35 36, .una .abs 4, .bin .add 37 38, .una .abs 5, .bin .add 39 40, .una .abs 6, .bin .add 41 42, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 44 43, .ite .gt 45 12 13 12, .una .neg 2, .ite .gt 47 12 12 46, .ite .gt 2 12 12 48, .ite .gt 49 12 34 12, .ite .gt 50 12 9 0, .bin .add 3 6, .bin .mul 4 52, .una .rcp 7, .bin .mul 53 54, .ite .gt 50 12 55 1]
def B2 : List Node := [.ite .gt 50 12 12 13]
def T2 : List Node := B2
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 3, f k = s k
  input : ∀ k < 4, f (3 + k) = u k
  rows : Rows f T0 7
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 7 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 7 ∧ Rows f T1 32 := rows_append B0 T1 7 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 32 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 32 ∧ Rows f T2 57 := rows_append B1 T2 32 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 57 := (k1 E).2
theorem S0 (E : Eqs s u f) : f 7 = f 3 - f 5 ∧ f 8 = (f 4)⁻¹ ∧ f 9 = f 7 * f 8 ∧ f 10 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 11 = f 10 - f 3 ∧ f 12 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 13 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 14 = sel (f 12 < f 11) (f 13) (f 12) ∧ f 15 = f 13 - f 14 ∧ f 16 = (((360) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 17 = f 3 - f 16 ∧ f 18 = sel (f 12 < f 17) (f 12) (f 15) ∧ f 19 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 20 = f 19 - f 4 ∧ f 21 = sel (f 12 < f 20) (f 12) (f 18) ∧ f 22 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 23 = f 4 - f 22 ∧ f 24 = sel (f 12 < f 23) (f 12) (f 21) ∧ f 25 = (((60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 26 = (((-60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 27 = f 26 - f 5 ∧ f 28 = sel (f 12 < f 27) (f 12) (f 24) ∧ f 29 = f 5 - f 25 ∧ f 30 = sel (f 12 < f 29) (f 12) (f 28) ∧ f 31 = f 26 - f 6 ∧ True := (k0 E).1
theorem r7 (E : Eqs s u f) : f 7 = f 3 - f 5 := (S0 E).1
theorem r8 (E : Eqs s u f) : f 8 = (f 4)⁻¹ := (S0 E).2.1
theorem r9 (E : Eqs s u f) : f 9 = f 7 * f 8 := (S0 E).2.2.1
theorem r10 (E : Eqs s u f) : f 10 = (((300) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.1
theorem r11 (E : Eqs s u f) : f 11 = f 10 - f 3 := (S0 E).2.2.2.2.1
theorem r12 (E : Eqs s u f) : f 12 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.1
theorem r13 (E : Eqs s u f) : f 13 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.1
theorem r14 (E : Eqs s u f) : f 14 = sel (f 12 < f 11) (f 13) (f 12) := (S0 E).2.2.2.2.2.2.2.1
theorem r15 (E : Eqs s u f) : f 15 = f 13 - f 14 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r16 (E : Eqs s u f) : f 16 = (((360) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r17 (E : Eqs s u f) : f 17 = f 3 - f 16 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r18 (E : Eqs s u f) : f 18 = sel (f 12 < f 17) (f 12) (f 15) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r19 (E : Eqs s u f) : f 19 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 19 - f 4 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = sel (f 12 < f 20) (f 12) (f 18) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 4 - f 22 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = sel (f 12 < f 23) (f 12) (f 21) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (((60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = (((-60) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 26 - f 5 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = sel (f 12 < f 27) (f 12) (f 24) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 5 - f 25 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = sel (f 12 < f 29) (f 12) (f 28) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 26 - f 6 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 32 = sel (f 12 < f 31) (f 12) (f 30) ∧ f 33 = f 6 - f 25 ∧ f 34 = sel (f 12 < f 33) (f 12) (f 32) ∧ f 35 = |f 2| ∧ f 36 = |f 3| ∧ f 37 = f 35 + f 36 ∧ f 38 = |f 4| ∧ f 39 = f 37 + f 38 ∧ f 40 = |f 5| ∧ f 41 = f 39 + f 40 ∧ f 42 = |f 6| ∧ f 43 = f 41 + f 42 ∧ f 44 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 45 = f 44 - f 43 ∧ f 46 = sel (f 12 < f 45) (f 13) (f 12) ∧ f 47 = -f 2 ∧ f 48 = sel (f 12 < f 47) (f 12) (f 46) ∧ f 49 = sel (f 12 < f 2) (f 12) (f 48) ∧ f 50 = sel (f 12 < f 49) (f 34) (f 12) ∧ f 51 = sel (f 12 < f 50) (f 9) (f 0) ∧ f 52 = f 3 + f 6 ∧ f 53 = f 4 * f 52 ∧ f 54 = (f 7)⁻¹ ∧ f 55 = f 53 * f 54 ∧ f 56 = sel (f 12 < f 50) (f 55) (f 1) ∧ True := (k1 E).1
theorem r32 (E : Eqs s u f) : f 32 = sel (f 12 < f 31) (f 12) (f 30) := (S1 E).1
theorem r33 (E : Eqs s u f) : f 33 = f 6 - f 25 := (S1 E).2.1
theorem r34 (E : Eqs s u f) : f 34 = sel (f 12 < f 33) (f 12) (f 32) := (S1 E).2.2.1
theorem r35 (E : Eqs s u f) : f 35 = |f 2| := (S1 E).2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = |f 3| := (S1 E).2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 35 + f 36 := (S1 E).2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = |f 4| := (S1 E).2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 37 + f 38 := (S1 E).2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = |f 5| := (S1 E).2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 39 + f 40 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = |f 6| := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = f 41 + f 42 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r45 (E : Eqs s u f) : f 45 = f 44 - f 43 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = sel (f 12 < f 45) (f 13) (f 12) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = sel (f 12 < f 47) (f 12) (f 46) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 12 < f 2) (f 12) (f 48) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = sel (f 12 < f 49) (f 34) (f 12) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 12 < f 50) (f 9) (f 0) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 3 + f 6 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 4 * f 52 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = (f 7)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 53 * f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 12 < f 50) (f 55) (f 1) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 57 = sel (f 12 < f 50) (f 12) (f 13) ∧ True := a2 E
theorem r57 (E : Eqs s u f) : f 57 = sel (f 12 < f 50) (f 12) (f 13) := (S2 E).1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (u 0) := E.input 0 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (u 1) := E.input 1 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (u 2) := E.input 2 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (u 3) := E.input 3 (by decide)
theorem n10 (E : Eqs s u f) : f 10 = (300:ℝ) := lit_of (r10 E) (by norm_num)
theorem n12 (E : Eqs s u f) : f 12 = (0:ℝ) := lit_of (r12 E) (by norm_num)
theorem n13 (E : Eqs s u f) : f 13 = (1:ℝ) := lit_of (r13 E) (by norm_num)
theorem n16 (E : Eqs s u f) : f 16 = (360:ℝ) := lit_of (r16 E) (by norm_num)
theorem n19 (E : Eqs s u f) : f 19 = (100:ℝ) := lit_of (r19 E) (by norm_num)
theorem n22 (E : Eqs s u f) : f 22 = (1000:ℝ) := lit_of (r22 E) (by norm_num)
theorem n25 (E : Eqs s u f) : f 25 = (60:ℝ) := lit_of (r25 E) (by norm_num)
theorem n26 (E : Eqs s u f) : f 26 = (-60:ℝ) := lit_of (r26 E) (by norm_num)
theorem n44 (E : Eqs s u f) : f 44 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r44 E) (by norm_num)
def P14 (f : ℕ → ℝ) : Prop := (f 12 < f 11)
theorem b14 (E : Eqs s u f) : Says (f 14) (P14 f) := says_if (r14 E) (n13 E) (n12 E) Iff.rfl
def P15 (f : ℕ → ℝ) : Prop := ¬P14 f
theorem b15 (E : Eqs s u f) : Says (f 15) (P15 f) := says_not (r15 E) (n13 E) (b14 E)
def P18 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 17) ∧ P15 f
theorem b18 (E : Eqs s u f) : Says (f 18) (P18 f) := says_and_not (r18 E) Iff.rfl (n12 E) (b15 E)
def P21 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 20) ∧ P18 f
theorem b21 (E : Eqs s u f) : Says (f 21) (P21 f) := says_and_not (r21 E) Iff.rfl (n12 E) (b18 E)
def P24 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 23) ∧ P21 f
theorem b24 (E : Eqs s u f) : Says (f 24) (P24 f) := says_and_not (r24 E) Iff.rfl (n12 E) (b21 E)
def P28 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 27) ∧ P24 f
theorem b28 (E : Eqs s u f) : Says (f 28) (P28 f) := says_and_not (r28 E) Iff.rfl (n12 E) (b24 E)
def P30 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 29) ∧ P28 f
theorem b30 (E : Eqs s u f) : Says (f 30) (P30 f) := says_and_not (r30 E) Iff.rfl (n12 E) (b28 E)
def P32 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 31) ∧ P30 f
theorem b32 (E : Eqs s u f) : Says (f 32) (P32 f) := says_and_not (r32 E) Iff.rfl (n12 E) (b30 E)
def P34 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 33) ∧ P32 f
theorem b34 (E : Eqs s u f) : Says (f 34) (P34 f) := says_and_not (r34 E) Iff.rfl (n12 E) (b32 E)
def P46 (f : ℕ → ℝ) : Prop := (f 12 < f 45)
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_if (r46 E) (n13 E) (n12 E) Iff.rfl
def P48 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 47) ∧ P46 f
theorem b48 (E : Eqs s u f) : Says (f 48) (P48 f) := says_and_not (r48 E) Iff.rfl (n12 E) (b46 E)
def P49 (f : ℕ → ℝ) : Prop := ¬(f 12 < f 2) ∧ P48 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and_not (r49 E) Iff.rfl (n12 E) (b48 E)
def P50 (f : ℕ → ℝ) : Prop := P49 f ∧ P34 f
theorem b50 (E : Eqs s u f) : Says (f 50) (P50 f) := says_and (r50 E) ((gt_zero (n12 E) rfl).trans (says_pos (b49 E))) (b34 E) (n12 E)
def P57 (f : ℕ → ℝ) : Prop := ¬P50 f
theorem b57 (E : Eqs s u f) : Says (f 57) (P57 f) := says_unless (r57 E) (n12 E) (n13 E) ((gt_zero (n12 E) rfl).trans (says_pos (b50 E)))
theorem g0 (E : Eqs s u f) : ¬(f 12 < f 11) ↔ ((300:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r11 E) (n10 E) (l3 E))))
theorem g1 (E : Eqs s u f) : ¬(f 12 < f 17) ↔ ((u 0) ≤ (360:ℝ)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r17 E) (l3 E) (n16 E))))
theorem g2 (E : Eqs s u f) : ¬(f 12 < f 20) ↔ ((100:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r20 E) (n19 E) (l4 E))))
theorem g3 (E : Eqs s u f) : ¬(f 12 < f 23) ↔ ((u 1) ≤ (1000:ℝ)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r23 E) (l4 E) (n22 E))))
theorem g4 (E : Eqs s u f) : ¬(f 12 < f 27) ↔ ((-60:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r27 E) (n26 E) (l5 E))))
theorem g5 (E : Eqs s u f) : ¬(f 12 < f 29) ↔ ((u 2) ≤ (60:ℝ)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r29 E) (l5 E) (n25 E))))
theorem g6 (E : Eqs s u f) : ¬(f 12 < f 31) ↔ ((-60:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r31 E) (n26 E) (l6 E))))
theorem g7 (E : Eqs s u f) : ¬(f 12 < f 33) ↔ ((u 3) ≤ (60:ℝ)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff (sub_of (r33 E) (l6 E) (n25 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g8 (E : Eqs s u f) : ¬(f 12 < f 47) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff ((neg_of (r47 E) (l2 E)).trans (e0 (s 2)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g9 (E : Eqs s u f) : ¬(f 12 < f 2) ↔ ((s 2) ≤ (0:ℝ)) := ((not_congr (gt_zero (n12 E) rfl)).trans (le_iff ((l2 E).trans (e1 (s 2)))))
theorem m35 (E : Eqs s u f) (h : Valid s u) : f 35 ≤ (0:ℝ) := abs_le_of (r35 E) (l2 E) h.2.1 h.2.2 (by norm_num) (by norm_num)
theorem m36 (E : Eqs s u f) (h : Valid s u) : f 36 ≤ (360:ℝ) := abs_le_of (r36 E) (l3 E) h.1.1 h.1.2.1 (by norm_num) (by norm_num)
theorem m37 (E : Eqs s u f) (h : Valid s u) : f 37 ≤ (360:ℝ) := add_bound (r37 E) (m35 E h) (m36 E h) (by norm_num)
theorem m38 (E : Eqs s u f) (h : Valid s u) : f 38 ≤ (1000:ℝ) := abs_le_of (r38 E) (l4 E) h.1.2.2.1 h.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m39 (E : Eqs s u f) (h : Valid s u) : f 39 ≤ (1360:ℝ) := add_bound (r39 E) (m37 E h) (m38 E h) (by norm_num)
theorem m40 (E : Eqs s u f) (h : Valid s u) : f 40 ≤ (60:ℝ) := abs_le_of (r40 E) (l5 E) h.1.2.2.2.2.1 h.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m41 (E : Eqs s u f) (h : Valid s u) : f 41 ≤ (1420:ℝ) := add_bound (r41 E) (m39 E h) (m40 E h) (by norm_num)
theorem m42 (E : Eqs s u f) (h : Valid s u) : f 42 ≤ (60:ℝ) := abs_le_of (r42 E) (l6 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m43 (E : Eqs s u f) (h : Valid s u) : f 43 ≤ (1480:ℝ) := add_bound (r43 E) (m41 E h) (m42 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P50 f) : Valid s u := by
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
  have q10 := q9.1
  have q11 := q9.2
  have q12 := q11.1
  have q13 := q11.2
  have q14 := q13.1
  have q15 := q13.2
  have q16 := q15.1
  have q17 := q15.2
  have q18 := q17.1
  have q19 := q17.2
  exact (And.intro (And.intro ((g0 E).1 q19) (And.intro ((g1 E).1 q18) (And.intro ((g2 E).1 q16) (And.intro ((g3 E).1 q14) (And.intro ((g4 E).1 q12) (And.intro ((g5 E).1 q10) (And.intro ((g6 E).1 q8) ((g7 E).1 q6)))))))) (And.intro ((g8 E).1 q4) ((g9 E).1 q2)))
theorem forth (E : Eqs s u f) (h : Valid s u) : P50 f := by
  have v18 : P18 f := And.intro ((g1 E).2 h.1.2.1) ((g0 E).2 h.1.1)
  have v21 : P21 f := And.intro ((g2 E).2 h.1.2.2.1) v18
  have v24 : P24 f := And.intro ((g3 E).2 h.1.2.2.2.1) v21
  have v28 : P28 f := And.intro ((g4 E).2 h.1.2.2.2.2.1) v24
  have v30 : P30 f := And.intro ((g5 E).2 h.1.2.2.2.2.2.1) v28
  have v32 : P32 f := And.intro ((g6 E).2 h.1.2.2.2.2.2.2.1) v30
  have v34 : P34 f := And.intro ((g7 E).2 h.1.2.2.2.2.2.2.2) v32
  have v48 : P48 f := And.intro ((g8 E).2 h.2.1) ((gt_zero (n12 E) rfl).2 (fits (r45 E) (n44 E) (m43 E h) (by norm_num)))
  have v49 : P49 f := And.intro ((g9 E).2 h.2.2) v48
  have v50 : P50 f := And.intro v49 v34
  exact v50
theorem valid (E : Eqs s u f) : f 12 < f 50 ↔ Valid s u :=
  ((gt_zero (n12 E) rfl).trans (says_pos (b50 E))).trans ⟨back E, forth E⟩
noncomputable def p7 (s u : ℕ → ℝ) : ℝ := ((u 0) - (u 2))
theorem t7 (E : Eqs s u f) : f 7 = (p7 s u) := (sub_of (r7 E) (l3 E) (l5 E))
theorem e2 (x0 x1 x2 : ℝ) : ((x0 - x1) * (x2⁻¹)) = ((x0 - x1) / x2) := by field_identity
theorem t9 (E : Eqs s u f) : f 9 = (c0 s u) := ((mul_of (r9 E) (t7 E) (rcp_of (r8 E) (l4 E))).trans (e2 (u 0) (u 2) (u 1)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 51 = (c0 s u) := (pick_yes (r51 E) (valid E) h).trans (t9 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 51 = (s 0) := (pick_no (r51 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 2 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e3 (x0 x1 x2 x3 : ℝ) : ((x0 * (x1 + x2)) * ((x1 - x3)⁻¹)) = ((x0 * (x1 + x2)) / (x1 - x3)) := by field_identity
theorem t55 (E : Eqs s u f) : f 55 = (c1 s u) := ((mul_of (r55 E) (mul_of (r53 E) (l4 E) (add_of (r52 E) (l3 E) (l6 E))) (rcp_of (r54 E) (t7 E))).trans (e3 (u 1) (u 0) (u 3) (u 2)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 56 = (c1 s u) := (pick_yes (r56 E) (valid E) h).trans (t55 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 56 = (s 1) := (pick_no (r56 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 2 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 57 = (0:ℝ) := (pick_yes (r57 E) (valid E) h).trans (n12 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 57 = (1:ℝ) := (pick_no (r57 E) (valid E) h).trans (n13 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 2 then 1 else s 2 := (w2 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 159877786771651712 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem e4 (x0 x1 : ℝ) (h0 : (300:ℝ) ≤ x0) (h1 : x0 ≤ (360:ℝ)) (h2 : (-60:ℝ) ≤ x1) (h3 : x1 ≤ (60:ℝ)) : (0:ℝ) < (x0 - x1) := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3), sq_nonneg (x0 * x0), sq_nonneg (x0 * x1), sq_nonneg (x1 * x1), sq_nonneg (x0 - x1)]
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 67553994410558336 k = true → prog.defR s u k := closed_sound (C := 67553994410558336) (K := []) (N := [4, 7]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l4 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100:ℝ)) h.1.2.2.1))) (And.intro (ne_of (t7 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (p7 s u) from (e4 (u 0) (u 2) h.1.1 h.1.2.1 h.1.2.2.2.2.1 h.1.2.2.2.2.2.1)))) trivial)) trivial
theorem V0 (h : Valid s u) : prog.defR s u 9 := dV h 9 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 44) (c := .gt) (a := 50) (b := 12) (x := 9) (y := 0) wf (by decide +kernel) (by decide +kernel) (dU s u 50 (by decide +kernel) (by decide +kernel)) (dU s u 12 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 55 := dV h 55 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 49) (c := .gt) (a := 50) (b := 12) (x := 55) (y := 1) wf (by decide +kernel) (by decide +kernel) (dU s u 50 (by decide +kernel) (by decide +kernel)) (dU s u 12 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := (dU s u 57 (by decide +kernel) (by decide +kernel))
theorem judged : prog.Meets 3 4 2 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 3) (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 2 then 1 else s j) (n := 3) (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 3) (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 3 4 2 Valid next := judged

#print axioms verdict
