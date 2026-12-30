import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract zipper_slider_closure, SHA-256 bb74a9b890eff18e2bc4d972772f7fea747c24b9cf6baa8e8179a8e6d3e42bb6. `s j` are the states, `u k` the inputs:
(s 0) s_zip
(s 1) v_zip
(s 2) zip_closed
(s 3) F_throat_loss
(s 4) F_resist
(s 5) P_diss
(s 6) invalid
(u 0) m_slider
(u 1) W_strand
(u 2) sin_phi
(u 3) mu_throat
(u 4) k_wedge
(u 5) c_tooth
(u 6) L_zip
(u 7) dt
(u 8) F_tab
(u 9) T_fabric
-/

/-- F_grav -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := ((((u 0) * (196133/20000:ℝ)) + ((2:ℝ) * (u 1))) * (u 2))
/-- F_th -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((2:ℝ) * (u 3)) * (((u 1) * (max (0:ℝ) (u 2))) + ((u 4) * (u 9))))
/-- r_v -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((((u 8) - (c0 s u)) - (c1 s u)) - ((u 5) * (s 1))) / ((u 0) + ((u 7) * (u 5))))
/-- v_next -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 7) * (c2 s u)))
/-- r_s -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.s_zip -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 7) * (c4 s u)))
/-- next.v_zip -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 7) * (c2 s u)))
/-- next.F_throat_loss -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (c1 s u)
/-- next.F_resist -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (((c0 s u) + (c1 s u)) + ((u 5) * (c3 s u)))
/-- next.P_diss -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (((c1 s u) + ((u 5) * (c3 s u))) * (c3 s u))
/-- next.zip_closed -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (sel (((u 6) - (1/200:ℝ)) ≤ (c5 s u)) (1:ℝ) (s 2))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (3/5:ℝ)) ∧ ((0:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (1/2:ℝ)) ∧ ((0:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (1:ℝ)) ∧ ((1/200:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1/2:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/20:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (10:ℝ)) ∧ ((-1:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1:ℝ)) ∧ ((1/20:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (4/5:ℝ)) ∧ ((1/2:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (3:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((1/5:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (100:ℝ)) ∧ ((1/10:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (3/5:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (1/50:ℝ)) ∧ ((0:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (80:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (30:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (0:ℝ)) ∧ (((-(u 7)) * (c2 s u)) ≤ (s 1)) ∧ (((u 7) * (c2 s u)) ≤ ((1/2:ℝ) - (s 1))) ∧ (((u 7) * (c4 s u)) ≤ ((u 6) - (s 0)))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c5 s u), (c6 s u), (c10 s u), (c7 s u), (c8 s u), (c9 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨7, 10, [
    .lit 0x40239d013a92a305 (196133) 20000,
    .bin .mul 7 17,
    .lit 0x4000000000000000 (2) 1,
    .bin .mul 8 19,
    .bin .add 18 20,
    .bin .mul 9 21,
    .bin .sub 15 22,
    .bin .mul 10 19,
    .lit 0x0000000000000000 (0) 1,
    .bin .max 9 25,
    .bin .mul 8 26,
    .bin .mul 11 16,
    .bin .add 27 28,
    .bin .mul 24 29,
    .bin .sub 23 30,
    .bin .mul 1 12,
    .bin .sub 31 32,
    .bin .mul 12 14,
    .bin .add 7 34,
    .una .rcp 35,
    .bin .mul 33 36,
    .bin .mul 14 37,
    .bin .add 1 38,
    .bin .mul 14 39,
    .bin .add 0 40,
    .lit 0x3f747ae147ae147b (1) 200,
    .lit 0x3ff0000000000000 (1) 1,
    .una .neg 0,
    .ite .gt 44 25 43 25,
    .bin .sub 43 45,
    .lit 0x3fe3333333333333 (3) 5,
    .bin .sub 0 47,
    .ite .gt 48 25 25 46,
    .una .neg 1,
    .ite .gt 50 25 43 25,
    .bin .sub 43 51,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 1 53,
    .ite .gt 54 25 25 52,
    .ite .gt 49 25 55 25,
    .una .neg 2,
    .ite .gt 57 25 43 25,
    .bin .sub 43 58,
    .bin .sub 2 43,
    .ite .gt 60 25 25 59,
    .ite .gt 56 25 61 25,
    .bin .sub 42 7,
    .ite .gt 63 25 43 25,
    .bin .sub 43 64,
    .bin .sub 7 53,
    .ite .gt 66 25 25 65,
    .ite .gt 62 25 67 25,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 69 8,
    .ite .gt 70 25 43 25,
    .bin .sub 43 71,
    .lit 0x4024000000000000 (10) 1,
    .bin .sub 8 73,
    .ite .gt 74 25 25 72,
    .ite .gt 68 25 75 25,
    .lit 0xbff0000000000000 (-1) 1,
    .bin .sub 77 9,
    .ite .gt 78 25 43 25,
    .bin .sub 43 79,
    .bin .sub 9 43,
    .ite .gt 81 25 25 80,
    .ite .gt 76 25 82 25,
    .bin .sub 69 10,
    .ite .gt 84 25 43 25,
    .bin .sub 43 85,
    .lit 0x3fe999999999999a (4) 5,
    .bin .sub 10 87,
    .ite .gt 88 25 25 86,
    .ite .gt 83 25 89 25,
    .bin .sub 53 11,
    .ite .gt 91 25 43 25,
    .bin .sub 43 92,
    .lit 0x4008000000000000 (3) 1,
    .bin .sub 11 94,
    .ite .gt 95 25 25 93,
    .ite .gt 90 25 96 25,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 98 12,
    .ite .gt 99 25 43 25,
    .bin .sub 43 100,
    .lit 0x4059000000000000 (100) 1,
    .bin .sub 12 102,
    .ite .gt 103 25 25 101,
    .ite .gt 97 25 104 25,
    .lit 0x3fb999999999999a (1) 10,
    .bin .sub 106 13,
    .ite .gt 107 25 43 25,
    .bin .sub 43 108,
    .bin .sub 13 47,
    .ite .gt 110 25 25 109,
    .ite .gt 105 25 111 25,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 113 14,
    .ite .gt 114 25 43 25,
    .bin .sub 43 115,
    .lit 0x3f947ae147ae147b (1) 50,
    .bin .sub 14 117,
    .ite .gt 118 25 25 116,
    .ite .gt 112 25 119 25,
    .una .neg 15,
    .ite .gt 121 25 43 25,
    .bin .sub 43 122,
    .lit 0x4054000000000000 (80) 1,
    .bin .sub 15 124,
    .ite .gt 125 25 25 123,
    .ite .gt 120 25 126 25,
    .una .neg 16,
    .ite .gt 128 25 43 25,
    .bin .sub 43 129,
    .lit 0x403e000000000000 (30) 1,
    .bin .sub 16 131,
    .ite .gt 132 25 25 130,
    .ite .gt 127 25 133 25,
    .una .neg 14,
    .bin .mul 37 135,
    .bin .sub 136 1,
    .ite .gt 137 25 43 25,
    .bin .sub 43 138,
    .ite .gt 134 25 139 25,
    .bin .sub 53 1,
    .bin .sub 38 141,
    .ite .gt 142 25 43 25,
    .bin .sub 43 143,
    .ite .gt 140 25 144 25,
    .bin .sub 13 0,
    .bin .sub 40 146,
    .ite .gt 147 25 43 25,
    .bin .sub 43 148,
    .ite .gt 145 25 149 25,
    .una .abs 0,
    .una .abs 1,
    .bin .add 151 152,
    .una .abs 2,
    .bin .add 153 154,
    .una .abs 6,
    .bin .add 155 156,
    .una .abs 7,
    .bin .add 157 158,
    .una .abs 8,
    .bin .add 159 160,
    .una .abs 9,
    .bin .add 161 162,
    .una .abs 10,
    .bin .add 163 164,
    .una .abs 11,
    .bin .add 165 166,
    .una .abs 12,
    .bin .add 167 168,
    .una .abs 13,
    .bin .add 169 170,
    .una .abs 14,
    .bin .add 171 172,
    .una .abs 15,
    .bin .add 173 174,
    .una .abs 16,
    .bin .add 175 176,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 178 177,
    .ite .gt 179 25 43 25,
    .una .neg 6,
    .ite .gt 181 25 25 180,
    .ite .gt 6 25 25 182,
    .ite .gt 183 25 150 25,
    .ite .gt 184 25 41 0,
    .ite .gt 184 25 39 1,
    .bin .sub 13 42,
    .bin .sub 187 41,
    .ite .gt 188 25 2 43,
    .ite .gt 184 25 189 2,
    .ite .gt 184 25 30 3,
    .bin .add 22 30,
    .bin .mul 12 39,
    .bin .add 192 193,
    .ite .gt 184 25 194 4,
    .bin .add 30 193,
    .bin .mul 39 196,
    .ite .gt 184 25 197 5,
    .ite .gt 184 25 25 43,
    .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3fe999999999999a (3602879701896397) 4503599627370496,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3fb999999999999a (3602879701896397) 36028797018963968,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744],
  [185, 186, 190, 191, 195, 198, 199], [⟨.ge, 0, 25⟩, ⟨.le, 0, 200⟩, ⟨.ge, 1, 25⟩, ⟨.le, 1, 53⟩, ⟨.ge, 2, 25⟩, ⟨.le, 2, 43⟩, ⟨.ge, 6, 25⟩, ⟨.le, 6, 25⟩, ⟨.ge, 7, 201⟩, ⟨.le, 7, 53⟩, ⟨.ge, 8, 202⟩, ⟨.le, 8, 73⟩, ⟨.ge, 9, 77⟩, ⟨.le, 9, 43⟩, ⟨.ge, 10, 202⟩, ⟨.le, 10, 203⟩, ⟨.ge, 11, 53⟩, ⟨.le, 11, 94⟩, ⟨.ge, 12, 204⟩, ⟨.le, 12, 102⟩, ⟨.ge, 13, 205⟩, ⟨.le, 13, 200⟩, ⟨.ge, 14, 206⟩, ⟨.le, 14, 207⟩, ⟨.ge, 15, 25⟩, ⟨.le, 15, 124⟩, ⟨.ge, 16, 25⟩, ⟨.le, 16, 131⟩]⟩

def B0 : List Node := [.lit 0x40239d013a92a305 (196133) 20000, .bin .mul 7 17, .lit 0x4000000000000000 (2) 1, .bin .mul 8 19, .bin .add 18 20, .bin .mul 9 21, .bin .sub 15 22, .bin .mul 10 19, .lit 0x0000000000000000 (0) 1, .bin .max 9 25, .bin .mul 8 26, .bin .mul 11 16, .bin .add 27 28, .bin .mul 24 29, .bin .sub 23 30, .bin .mul 1 12, .bin .sub 31 32, .bin .mul 12 14, .bin .add 7 34, .una .rcp 35, .bin .mul 33 36, .bin .mul 14 37, .bin .add 1 38, .bin .mul 14 39, .bin .add 0 40]
def B1 : List Node := [.lit 0x3f747ae147ae147b (1) 200, .lit 0x3ff0000000000000 (1) 1, .una .neg 0, .ite .gt 44 25 43 25, .bin .sub 43 45, .lit 0x3fe3333333333333 (3) 5, .bin .sub 0 47, .ite .gt 48 25 25 46, .una .neg 1, .ite .gt 50 25 43 25, .bin .sub 43 51, .lit 0x3fe0000000000000 (1) 2, .bin .sub 1 53, .ite .gt 54 25 25 52, .ite .gt 49 25 55 25, .una .neg 2, .ite .gt 57 25 43 25, .bin .sub 43 58, .bin .sub 2 43, .ite .gt 60 25 25 59, .ite .gt 56 25 61 25, .bin .sub 42 7, .ite .gt 63 25 43 25, .bin .sub 43 64, .bin .sub 7 53]
def B2 : List Node := [.ite .gt 66 25 25 65, .ite .gt 62 25 67 25, .lit 0x3fa999999999999a (1) 20, .bin .sub 69 8, .ite .gt 70 25 43 25, .bin .sub 43 71, .lit 0x4024000000000000 (10) 1, .bin .sub 8 73, .ite .gt 74 25 25 72, .ite .gt 68 25 75 25, .lit 0xbff0000000000000 (-1) 1, .bin .sub 77 9, .ite .gt 78 25 43 25, .bin .sub 43 79, .bin .sub 9 43, .ite .gt 81 25 25 80, .ite .gt 76 25 82 25, .bin .sub 69 10, .ite .gt 84 25 43 25, .bin .sub 43 85, .lit 0x3fe999999999999a (4) 5, .bin .sub 10 87, .ite .gt 88 25 25 86, .ite .gt 83 25 89 25, .bin .sub 53 11]
def B3 : List Node := [.ite .gt 91 25 43 25, .bin .sub 43 92, .lit 0x4008000000000000 (3) 1, .bin .sub 11 94, .ite .gt 95 25 25 93, .ite .gt 90 25 96 25, .lit 0x3fc999999999999a (1) 5, .bin .sub 98 12, .ite .gt 99 25 43 25, .bin .sub 43 100, .lit 0x4059000000000000 (100) 1, .bin .sub 12 102, .ite .gt 103 25 25 101, .ite .gt 97 25 104 25, .lit 0x3fb999999999999a (1) 10, .bin .sub 106 13, .ite .gt 107 25 43 25, .bin .sub 43 108, .bin .sub 13 47, .ite .gt 110 25 25 109, .ite .gt 105 25 111 25, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 113 14, .ite .gt 114 25 43 25, .bin .sub 43 115]
def B4 : List Node := [.lit 0x3f947ae147ae147b (1) 50, .bin .sub 14 117, .ite .gt 118 25 25 116, .ite .gt 112 25 119 25, .una .neg 15, .ite .gt 121 25 43 25, .bin .sub 43 122, .lit 0x4054000000000000 (80) 1, .bin .sub 15 124, .ite .gt 125 25 25 123, .ite .gt 120 25 126 25, .una .neg 16, .ite .gt 128 25 43 25, .bin .sub 43 129, .lit 0x403e000000000000 (30) 1, .bin .sub 16 131, .ite .gt 132 25 25 130, .ite .gt 127 25 133 25, .una .neg 14, .bin .mul 37 135, .bin .sub 136 1, .ite .gt 137 25 43 25, .bin .sub 43 138, .ite .gt 134 25 139 25, .bin .sub 53 1]
def B5 : List Node := [.bin .sub 38 141, .ite .gt 142 25 43 25, .bin .sub 43 143, .ite .gt 140 25 144 25, .bin .sub 13 0, .bin .sub 40 146, .ite .gt 147 25 43 25, .bin .sub 43 148, .ite .gt 145 25 149 25, .una .abs 0, .una .abs 1, .bin .add 151 152, .una .abs 2, .bin .add 153 154, .una .abs 6, .bin .add 155 156, .una .abs 7, .bin .add 157 158, .una .abs 8, .bin .add 159 160, .una .abs 9, .bin .add 161 162, .una .abs 10, .bin .add 163 164, .una .abs 11]
def B6 : List Node := [.bin .add 165 166, .una .abs 12, .bin .add 167 168, .una .abs 13, .bin .add 169 170, .una .abs 14, .bin .add 171 172, .una .abs 15, .bin .add 173 174, .una .abs 16, .bin .add 175 176, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 178 177, .ite .gt 179 25 43 25, .una .neg 6, .ite .gt 181 25 25 180, .ite .gt 6 25 25 182, .ite .gt 183 25 150 25, .ite .gt 184 25 41 0, .ite .gt 184 25 39 1, .bin .sub 13 42, .bin .sub 187 41, .ite .gt 188 25 2 43, .ite .gt 184 25 189 2, .ite .gt 184 25 30 3]
def B7 : List Node := [.bin .add 22 30, .bin .mul 12 39, .bin .add 192 193, .ite .gt 184 25 194 4, .bin .add 30 193, .bin .mul 39 196, .ite .gt 184 25 197 5, .ite .gt 184 25 25 43, .lit 0x3fe3333333333333 (5404319552844595) 9007199254740992, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3fe999999999999a (3602879701896397) 4503599627370496, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3fb999999999999a (3602879701896397) 36028797018963968, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3f947ae147ae147b (5764607523034235) 288230376151711744]
def T7 : List Node := B7
def T6 : List Node := B6 ++ T7
def T5 : List Node := B5 ++ T6
def T4 : List Node := B4 ++ T5
def T3 : List Node := B3 ++ T4
def T2 : List Node := B2 ++ T3
def T1 : List Node := B1 ++ T2
def T0 : List Node := B0 ++ T1
theorem wf : prog.wf = true := by decide +kernel
theorem split : prog.nodes = T0 := by decide +kernel
structure Eqs (s u f : ℕ → ℝ) : Prop where
  state : ∀ k < 7, f k = s k
  input : ∀ k < 10, f (7 + k) = u k
  rows : Rows f T0 17
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 17 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 17 ∧ Rows f T1 42 := rows_append B0 T1 17 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 42 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 42 ∧ Rows f T2 67 := rows_append B1 T2 42 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 67 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 67 ∧ Rows f T3 92 := rows_append B2 T3 67 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 92 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 92 ∧ Rows f T4 117 := rows_append B3 T4 92 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 117 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 117 ∧ Rows f T5 142 := rows_append B4 T5 117 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 142 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 142 ∧ Rows f T6 167 := rows_append B5 T6 142 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 167 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 167 ∧ Rows f T7 192 := rows_append B6 T7 167 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 192 := (k6 E).2
theorem S0 (E : Eqs s u f) : f 17 = (((196133) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) ∧ f 18 = f 7 * f 17 ∧ f 19 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 20 = f 8 * f 19 ∧ f 21 = f 18 + f 20 ∧ f 22 = f 9 * f 21 ∧ f 23 = f 15 - f 22 ∧ f 24 = f 10 * f 19 ∧ f 25 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 26 = max (f 9) (f 25) ∧ f 27 = f 8 * f 26 ∧ f 28 = f 11 * f 16 ∧ f 29 = f 27 + f 28 ∧ f 30 = f 24 * f 29 ∧ f 31 = f 23 - f 30 ∧ f 32 = f 1 * f 12 ∧ f 33 = f 31 - f 32 ∧ f 34 = f 12 * f 14 ∧ f 35 = f 7 + f 34 ∧ f 36 = (f 35)⁻¹ ∧ f 37 = f 33 * f 36 ∧ f 38 = f 14 * f 37 ∧ f 39 = f 1 + f 38 ∧ f 40 = f 14 * f 39 ∧ f 41 = f 0 + f 40 ∧ True := (k0 E).1
theorem r17 (E : Eqs s u f) : f 17 = (((196133) : ℤ) : ℝ) / ((20000 : ℕ) : ℝ) := (S0 E).1
theorem r18 (E : Eqs s u f) : f 18 = f 7 * f 17 := (S0 E).2.1
theorem r19 (E : Eqs s u f) : f 19 = (((2) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.1
theorem r20 (E : Eqs s u f) : f 20 = f 8 * f 19 := (S0 E).2.2.2.1
theorem r21 (E : Eqs s u f) : f 21 = f 18 + f 20 := (S0 E).2.2.2.2.1
theorem r22 (E : Eqs s u f) : f 22 = f 9 * f 21 := (S0 E).2.2.2.2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 15 - f 22 := (S0 E).2.2.2.2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = f 10 * f 19 := (S0 E).2.2.2.2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = max (f 9) (f 25) := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = f 8 * f 26 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = f 11 * f 16 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 27 + f 28 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 24 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 23 - f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 1 * f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 31 - f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 12 * f 14 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 7 + f 34 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = (f 35)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = f 33 * f 36 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 14 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = f 1 + f 38 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 14 * f 39 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 0 + f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 42 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 43 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 44 = -f 0 ∧ f 45 = sel (f 25 < f 44) (f 43) (f 25) ∧ f 46 = f 43 - f 45 ∧ f 47 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 48 = f 0 - f 47 ∧ f 49 = sel (f 25 < f 48) (f 25) (f 46) ∧ f 50 = -f 1 ∧ f 51 = sel (f 25 < f 50) (f 43) (f 25) ∧ f 52 = f 43 - f 51 ∧ f 53 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 54 = f 1 - f 53 ∧ f 55 = sel (f 25 < f 54) (f 25) (f 52) ∧ f 56 = sel (f 25 < f 49) (f 55) (f 25) ∧ f 57 = -f 2 ∧ f 58 = sel (f 25 < f 57) (f 43) (f 25) ∧ f 59 = f 43 - f 58 ∧ f 60 = f 2 - f 43 ∧ f 61 = sel (f 25 < f 60) (f 25) (f 59) ∧ f 62 = sel (f 25 < f 56) (f 61) (f 25) ∧ f 63 = f 42 - f 7 ∧ f 64 = sel (f 25 < f 63) (f 43) (f 25) ∧ f 65 = f 43 - f 64 ∧ f 66 = f 7 - f 53 ∧ True := (k1 E).1
theorem r42 (E : Eqs s u f) : f 42 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S1 E).1
theorem r43 (E : Eqs s u f) : f 43 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.1
theorem r44 (E : Eqs s u f) : f 44 = -f 0 := (S1 E).2.2.1
theorem r45 (E : Eqs s u f) : f 45 = sel (f 25 < f 44) (f 43) (f 25) := (S1 E).2.2.2.1
theorem r46 (E : Eqs s u f) : f 46 = f 43 - f 45 := (S1 E).2.2.2.2.1
theorem r47 (E : Eqs s u f) : f 47 = (((3) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 0 - f 47 := (S1 E).2.2.2.2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = sel (f 25 < f 48) (f 25) (f 46) := (S1 E).2.2.2.2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = -f 1 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = sel (f 25 < f 50) (f 43) (f 25) := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = f 43 - f 51 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 1 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = sel (f 25 < f 54) (f 25) (f 52) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = sel (f 25 < f 49) (f 55) (f 25) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = -f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = sel (f 25 < f 57) (f 43) (f 25) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = f 43 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 2 - f 43 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = sel (f 25 < f 60) (f 25) (f 59) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 25 < f 56) (f 61) (f 25) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 42 - f 7 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 25 < f 63) (f 43) (f 25) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = f 43 - f 64 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = f 7 - f 53 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 67 = sel (f 25 < f 66) (f 25) (f 65) ∧ f 68 = sel (f 25 < f 62) (f 67) (f 25) ∧ f 69 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 70 = f 69 - f 8 ∧ f 71 = sel (f 25 < f 70) (f 43) (f 25) ∧ f 72 = f 43 - f 71 ∧ f 73 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 74 = f 8 - f 73 ∧ f 75 = sel (f 25 < f 74) (f 25) (f 72) ∧ f 76 = sel (f 25 < f 68) (f 75) (f 25) ∧ f 77 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 78 = f 77 - f 9 ∧ f 79 = sel (f 25 < f 78) (f 43) (f 25) ∧ f 80 = f 43 - f 79 ∧ f 81 = f 9 - f 43 ∧ f 82 = sel (f 25 < f 81) (f 25) (f 80) ∧ f 83 = sel (f 25 < f 76) (f 82) (f 25) ∧ f 84 = f 69 - f 10 ∧ f 85 = sel (f 25 < f 84) (f 43) (f 25) ∧ f 86 = f 43 - f 85 ∧ f 87 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 88 = f 10 - f 87 ∧ f 89 = sel (f 25 < f 88) (f 25) (f 86) ∧ f 90 = sel (f 25 < f 83) (f 89) (f 25) ∧ f 91 = f 53 - f 11 ∧ True := (k2 E).1
theorem r67 (E : Eqs s u f) : f 67 = sel (f 25 < f 66) (f 25) (f 65) := (S2 E).1
theorem r68 (E : Eqs s u f) : f 68 = sel (f 25 < f 62) (f 67) (f 25) := (S2 E).2.1
theorem r69 (E : Eqs s u f) : f 69 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r70 (E : Eqs s u f) : f 70 = f 69 - f 8 := (S2 E).2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 25 < f 70) (f 43) (f 25) := (S2 E).2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 43 - f 71 := (S2 E).2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 8 - f 73 := (S2 E).2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 25 < f 74) (f 25) (f 72) := (S2 E).2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = sel (f 25 < f 68) (f 75) (f 25) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = (((-1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 77 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 25 < f 78) (f 43) (f 25) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 43 - f 79 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 9 - f 43 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = sel (f 25 < f 81) (f 25) (f 80) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = sel (f 25 < f 76) (f 82) (f 25) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = f 69 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = sel (f 25 < f 84) (f 43) (f 25) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = f 43 - f 85 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((4) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 10 - f 87 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 25 < f 88) (f 25) (f 86) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = sel (f 25 < f 83) (f 89) (f 25) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 53 - f 11 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 92 = sel (f 25 < f 91) (f 43) (f 25) ∧ f 93 = f 43 - f 92 ∧ f 94 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 95 = f 11 - f 94 ∧ f 96 = sel (f 25 < f 95) (f 25) (f 93) ∧ f 97 = sel (f 25 < f 90) (f 96) (f 25) ∧ f 98 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 99 = f 98 - f 12 ∧ f 100 = sel (f 25 < f 99) (f 43) (f 25) ∧ f 101 = f 43 - f 100 ∧ f 102 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 103 = f 12 - f 102 ∧ f 104 = sel (f 25 < f 103) (f 25) (f 101) ∧ f 105 = sel (f 25 < f 97) (f 104) (f 25) ∧ f 106 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) ∧ f 107 = f 106 - f 13 ∧ f 108 = sel (f 25 < f 107) (f 43) (f 25) ∧ f 109 = f 43 - f 108 ∧ f 110 = f 13 - f 47 ∧ f 111 = sel (f 25 < f 110) (f 25) (f 109) ∧ f 112 = sel (f 25 < f 105) (f 111) (f 25) ∧ f 113 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 114 = f 113 - f 14 ∧ f 115 = sel (f 25 < f 114) (f 43) (f 25) ∧ f 116 = f 43 - f 115 ∧ True := (k3 E).1
theorem r92 (E : Eqs s u f) : f 92 = sel (f 25 < f 91) (f 43) (f 25) := (S3 E).1
theorem r93 (E : Eqs s u f) : f 93 = f 43 - f 92 := (S3 E).2.1
theorem r94 (E : Eqs s u f) : f 94 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.1
theorem r95 (E : Eqs s u f) : f 95 = f 11 - f 94 := (S3 E).2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = sel (f 25 < f 95) (f 25) (f 93) := (S3 E).2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 25 < f 90) (f 96) (f 25) := (S3 E).2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = f 98 - f 12 := (S3 E).2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = sel (f 25 < f 99) (f 43) (f 25) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 43 - f 100 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = (((100) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 12 - f 102 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 25 < f 103) (f 25) (f 101) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = sel (f 25 < f 97) (f 104) (f 25) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = (((1) : ℤ) : ℝ) / ((10 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 106 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 25 < f 107) (f 43) (f 25) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = f 43 - f 108 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 13 - f 47 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 25 < f 110) (f 25) (f 109) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 25 < f 105) (f 111) (f 25) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = f 113 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = sel (f 25 < f 114) (f 43) (f 25) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 43 - f 115 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 117 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) ∧ f 118 = f 14 - f 117 ∧ f 119 = sel (f 25 < f 118) (f 25) (f 116) ∧ f 120 = sel (f 25 < f 112) (f 119) (f 25) ∧ f 121 = -f 15 ∧ f 122 = sel (f 25 < f 121) (f 43) (f 25) ∧ f 123 = f 43 - f 122 ∧ f 124 = (((80) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 125 = f 15 - f 124 ∧ f 126 = sel (f 25 < f 125) (f 25) (f 123) ∧ f 127 = sel (f 25 < f 120) (f 126) (f 25) ∧ f 128 = -f 16 ∧ f 129 = sel (f 25 < f 128) (f 43) (f 25) ∧ f 130 = f 43 - f 129 ∧ f 131 = (((30) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 132 = f 16 - f 131 ∧ f 133 = sel (f 25 < f 132) (f 25) (f 130) ∧ f 134 = sel (f 25 < f 127) (f 133) (f 25) ∧ f 135 = -f 14 ∧ f 136 = f 37 * f 135 ∧ f 137 = f 136 - f 1 ∧ f 138 = sel (f 25 < f 137) (f 43) (f 25) ∧ f 139 = f 43 - f 138 ∧ f 140 = sel (f 25 < f 134) (f 139) (f 25) ∧ f 141 = f 53 - f 1 ∧ True := (k4 E).1
theorem r117 (E : Eqs s u f) : f 117 = (((1) : ℤ) : ℝ) / ((50 : ℕ) : ℝ) := (S4 E).1
theorem r118 (E : Eqs s u f) : f 118 = f 14 - f 117 := (S4 E).2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 25 < f 118) (f 25) (f 116) := (S4 E).2.2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 25 < f 112) (f 119) (f 25) := (S4 E).2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = -f 15 := (S4 E).2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 25 < f 121) (f 43) (f 25) := (S4 E).2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 43 - f 122 := (S4 E).2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = (((80) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 15 - f 124 := (S4 E).2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 25 < f 125) (f 25) (f 123) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = sel (f 25 < f 120) (f 126) (f 25) := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = -f 16 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = sel (f 25 < f 128) (f 43) (f 25) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 43 - f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = (((30) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = f 16 - f 131 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = sel (f 25 < f 132) (f 25) (f 130) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 25 < f 127) (f 133) (f 25) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = -f 14 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 37 * f 135 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 136 - f 1 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 25 < f 137) (f 43) (f 25) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 43 - f 138 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 25 < f 134) (f 139) (f 25) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 53 - f 1 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 142 = f 38 - f 141 ∧ f 143 = sel (f 25 < f 142) (f 43) (f 25) ∧ f 144 = f 43 - f 143 ∧ f 145 = sel (f 25 < f 140) (f 144) (f 25) ∧ f 146 = f 13 - f 0 ∧ f 147 = f 40 - f 146 ∧ f 148 = sel (f 25 < f 147) (f 43) (f 25) ∧ f 149 = f 43 - f 148 ∧ f 150 = sel (f 25 < f 145) (f 149) (f 25) ∧ f 151 = |f 0| ∧ f 152 = |f 1| ∧ f 153 = f 151 + f 152 ∧ f 154 = |f 2| ∧ f 155 = f 153 + f 154 ∧ f 156 = |f 6| ∧ f 157 = f 155 + f 156 ∧ f 158 = |f 7| ∧ f 159 = f 157 + f 158 ∧ f 160 = |f 8| ∧ f 161 = f 159 + f 160 ∧ f 162 = |f 9| ∧ f 163 = f 161 + f 162 ∧ f 164 = |f 10| ∧ f 165 = f 163 + f 164 ∧ f 166 = |f 11| ∧ True := (k5 E).1
theorem r142 (E : Eqs s u f) : f 142 = f 38 - f 141 := (S5 E).1
theorem r143 (E : Eqs s u f) : f 143 = sel (f 25 < f 142) (f 43) (f 25) := (S5 E).2.1
theorem r144 (E : Eqs s u f) : f 144 = f 43 - f 143 := (S5 E).2.2.1
theorem r145 (E : Eqs s u f) : f 145 = sel (f 25 < f 140) (f 144) (f 25) := (S5 E).2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = f 13 - f 0 := (S5 E).2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 40 - f 146 := (S5 E).2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 25 < f 147) (f 43) (f 25) := (S5 E).2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 43 - f 148 := (S5 E).2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 25 < f 145) (f 149) (f 25) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = |f 0| := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = |f 1| := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 151 + f 152 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = |f 2| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 153 + f 154 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = |f 6| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 155 + f 156 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = |f 7| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 157 + f 158 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = |f 8| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = f 159 + f 160 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = |f 9| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 161 + f 162 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = |f 10| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = f 163 + f 164 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = |f 11| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 167 = f 165 + f 166 ∧ f 168 = |f 12| ∧ f 169 = f 167 + f 168 ∧ f 170 = |f 13| ∧ f 171 = f 169 + f 170 ∧ f 172 = |f 14| ∧ f 173 = f 171 + f 172 ∧ f 174 = |f 15| ∧ f 175 = f 173 + f 174 ∧ f 176 = |f 16| ∧ f 177 = f 175 + f 176 ∧ f 178 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 179 = f 178 - f 177 ∧ f 180 = sel (f 25 < f 179) (f 43) (f 25) ∧ f 181 = -f 6 ∧ f 182 = sel (f 25 < f 181) (f 25) (f 180) ∧ f 183 = sel (f 25 < f 6) (f 25) (f 182) ∧ f 184 = sel (f 25 < f 183) (f 150) (f 25) ∧ f 185 = sel (f 25 < f 184) (f 41) (f 0) ∧ f 186 = sel (f 25 < f 184) (f 39) (f 1) ∧ f 187 = f 13 - f 42 ∧ f 188 = f 187 - f 41 ∧ f 189 = sel (f 25 < f 188) (f 2) (f 43) ∧ f 190 = sel (f 25 < f 184) (f 189) (f 2) ∧ f 191 = sel (f 25 < f 184) (f 30) (f 3) ∧ True := (k6 E).1
theorem r167 (E : Eqs s u f) : f 167 = f 165 + f 166 := (S6 E).1
theorem r168 (E : Eqs s u f) : f 168 = |f 12| := (S6 E).2.1
theorem r169 (E : Eqs s u f) : f 169 = f 167 + f 168 := (S6 E).2.2.1
theorem r170 (E : Eqs s u f) : f 170 = |f 13| := (S6 E).2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = f 169 + f 170 := (S6 E).2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = |f 14| := (S6 E).2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 171 + f 172 := (S6 E).2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = |f 15| := (S6 E).2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 173 + f 174 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = |f 16| := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 175 + f 176 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 178 - f 177 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = sel (f 25 < f 179) (f 43) (f 25) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = -f 6 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = sel (f 25 < f 181) (f 25) (f 180) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = sel (f 25 < f 6) (f 25) (f 182) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = sel (f 25 < f 183) (f 150) (f 25) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = sel (f 25 < f 184) (f 41) (f 0) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = sel (f 25 < f 184) (f 39) (f 1) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 13 - f 42 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = f 187 - f 41 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = sel (f 25 < f 188) (f 2) (f 43) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = sel (f 25 < f 184) (f 189) (f 2) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = sel (f 25 < f 184) (f 30) (f 3) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 192 = f 22 + f 30 ∧ f 193 = f 12 * f 39 ∧ f 194 = f 192 + f 193 ∧ f 195 = sel (f 25 < f 184) (f 194) (f 4) ∧ f 196 = f 30 + f 193 ∧ f 197 = f 39 * f 196 ∧ f 198 = sel (f 25 < f 184) (f 197) (f 5) ∧ f 199 = sel (f 25 < f 184) (f 25) (f 43) ∧ f 200 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) ∧ f 201 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 202 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 203 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) ∧ f 204 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 205 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) ∧ f 206 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 207 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ True := a7 E
theorem r192 (E : Eqs s u f) : f 192 = f 22 + f 30 := (S7 E).1
theorem r193 (E : Eqs s u f) : f 193 = f 12 * f 39 := (S7 E).2.1
theorem r194 (E : Eqs s u f) : f 194 = f 192 + f 193 := (S7 E).2.2.1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 25 < f 184) (f 194) (f 4) := (S7 E).2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 30 + f 193 := (S7 E).2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = f 39 * f 196 := (S7 E).2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = sel (f 25 < f 184) (f 197) (f 5) := (S7 E).2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = sel (f 25 < f 184) (f 25) (f 43) := (S7 E).2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = (((5404319552844595) : ℤ) : ℝ) / ((9007199254740992 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = (((3602879701896397) : ℤ) : ℝ) / ((4503599627370496 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = (((3602879701896397) : ℤ) : ℝ) / ((36028797018963968 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = (((5764607523034235) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (s 6) := E.state 6 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (u 0) := E.input 0 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 1) := E.input 1 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 2) := E.input 2 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 3) := E.input 3 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 4) := E.input 4 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 5) := E.input 5 (by decide)
theorem l13 (E : Eqs s u f) : f 13 = (u 6) := E.input 6 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (u 7) := E.input 7 (by decide)
theorem l15 (E : Eqs s u f) : f 15 = (u 8) := E.input 8 (by decide)
theorem l16 (E : Eqs s u f) : f 16 = (u 9) := E.input 9 (by decide)
theorem n17 (E : Eqs s u f) : f 17 = (196133/20000:ℝ) := lit_of (r17 E) (by norm_num)
theorem n19 (E : Eqs s u f) : f 19 = (2:ℝ) := lit_of (r19 E) (by norm_num)
theorem n25 (E : Eqs s u f) : f 25 = (0:ℝ) := lit_of (r25 E) (by norm_num)
theorem n42 (E : Eqs s u f) : f 42 = (1/200:ℝ) := lit_of (r42 E) (by norm_num)
theorem n43 (E : Eqs s u f) : f 43 = (1:ℝ) := lit_of (r43 E) (by norm_num)
theorem n47 (E : Eqs s u f) : f 47 = (3/5:ℝ) := lit_of (r47 E) (by norm_num)
theorem n53 (E : Eqs s u f) : f 53 = (1/2:ℝ) := lit_of (r53 E) (by norm_num)
theorem n69 (E : Eqs s u f) : f 69 = (1/20:ℝ) := lit_of (r69 E) (by norm_num)
theorem n73 (E : Eqs s u f) : f 73 = (10:ℝ) := lit_of (r73 E) (by norm_num)
theorem n77 (E : Eqs s u f) : f 77 = (-1:ℝ) := lit_of (r77 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (4/5:ℝ) := lit_of (r87 E) (by norm_num)
theorem n94 (E : Eqs s u f) : f 94 = (3:ℝ) := lit_of (r94 E) (by norm_num)
theorem n98 (E : Eqs s u f) : f 98 = (1/5:ℝ) := lit_of (r98 E) (by norm_num)
theorem n102 (E : Eqs s u f) : f 102 = (100:ℝ) := lit_of (r102 E) (by norm_num)
theorem n106 (E : Eqs s u f) : f 106 = (1/10:ℝ) := lit_of (r106 E) (by norm_num)
theorem n113 (E : Eqs s u f) : f 113 = (1/100000:ℝ) := lit_of (r113 E) (by norm_num)
theorem n117 (E : Eqs s u f) : f 117 = (1/50:ℝ) := lit_of (r117 E) (by norm_num)
theorem n124 (E : Eqs s u f) : f 124 = (80:ℝ) := lit_of (r124 E) (by norm_num)
theorem n131 (E : Eqs s u f) : f 131 = (30:ℝ) := lit_of (r131 E) (by norm_num)
theorem n178 (E : Eqs s u f) : f 178 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r178 E) (by norm_num)
theorem n200 (E : Eqs s u f) : f 200 = (5404319552844595/9007199254740992:ℝ) := lit_of (r200 E) (by norm_num)
theorem n201 (E : Eqs s u f) : f 201 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r201 E) (by norm_num)
theorem n202 (E : Eqs s u f) : f 202 = (3602879701896397/72057594037927936:ℝ) := lit_of (r202 E) (by norm_num)
theorem n203 (E : Eqs s u f) : f 203 = (3602879701896397/4503599627370496:ℝ) := lit_of (r203 E) (by norm_num)
theorem n204 (E : Eqs s u f) : f 204 = (3602879701896397/18014398509481984:ℝ) := lit_of (r204 E) (by norm_num)
theorem n205 (E : Eqs s u f) : f 205 = (3602879701896397/36028797018963968:ℝ) := lit_of (r205 E) (by norm_num)
theorem n206 (E : Eqs s u f) : f 206 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r206 E) (by norm_num)
theorem n207 (E : Eqs s u f) : f 207 = (5764607523034235/288230376151711744:ℝ) := lit_of (r207 E) (by norm_num)
def P45 (f : ℕ → ℝ) : Prop := (f 25 < f 44)
theorem b45 (E : Eqs s u f) : Says (f 45) (P45 f) := says_if (r45 E) (n43 E) (n25 E) Iff.rfl
def P46 (f : ℕ → ℝ) : Prop := ¬P45 f
theorem b46 (E : Eqs s u f) : Says (f 46) (P46 f) := says_not (r46 E) (n43 E) (b45 E)
def P49 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 48) ∧ P46 f
theorem b49 (E : Eqs s u f) : Says (f 49) (P49 f) := says_and_not (r49 E) Iff.rfl (n25 E) (b46 E)
def P51 (f : ℕ → ℝ) : Prop := (f 25 < f 50)
theorem b51 (E : Eqs s u f) : Says (f 51) (P51 f) := says_if (r51 E) (n43 E) (n25 E) Iff.rfl
def P52 (f : ℕ → ℝ) : Prop := ¬P51 f
theorem b52 (E : Eqs s u f) : Says (f 52) (P52 f) := says_not (r52 E) (n43 E) (b51 E)
def P55 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 54) ∧ P52 f
theorem b55 (E : Eqs s u f) : Says (f 55) (P55 f) := says_and_not (r55 E) Iff.rfl (n25 E) (b52 E)
def P56 (f : ℕ → ℝ) : Prop := P49 f ∧ P55 f
theorem b56 (E : Eqs s u f) : Says (f 56) (P56 f) := says_and (r56 E) ((gt_zero (n25 E) rfl).trans (says_pos (b49 E))) (b55 E) (n25 E)
def P58 (f : ℕ → ℝ) : Prop := (f 25 < f 57)
theorem b58 (E : Eqs s u f) : Says (f 58) (P58 f) := says_if (r58 E) (n43 E) (n25 E) Iff.rfl
def P59 (f : ℕ → ℝ) : Prop := ¬P58 f
theorem b59 (E : Eqs s u f) : Says (f 59) (P59 f) := says_not (r59 E) (n43 E) (b58 E)
def P61 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 60) ∧ P59 f
theorem b61 (E : Eqs s u f) : Says (f 61) (P61 f) := says_and_not (r61 E) Iff.rfl (n25 E) (b59 E)
def P62 (f : ℕ → ℝ) : Prop := P56 f ∧ P61 f
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_and (r62 E) ((gt_zero (n25 E) rfl).trans (says_pos (b56 E))) (b61 E) (n25 E)
def P64 (f : ℕ → ℝ) : Prop := (f 25 < f 63)
theorem b64 (E : Eqs s u f) : Says (f 64) (P64 f) := says_if (r64 E) (n43 E) (n25 E) Iff.rfl
def P65 (f : ℕ → ℝ) : Prop := ¬P64 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_not (r65 E) (n43 E) (b64 E)
def P67 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 66) ∧ P65 f
theorem b67 (E : Eqs s u f) : Says (f 67) (P67 f) := says_and_not (r67 E) Iff.rfl (n25 E) (b65 E)
def P68 (f : ℕ → ℝ) : Prop := P62 f ∧ P67 f
theorem b68 (E : Eqs s u f) : Says (f 68) (P68 f) := says_and (r68 E) ((gt_zero (n25 E) rfl).trans (says_pos (b62 E))) (b67 E) (n25 E)
def P71 (f : ℕ → ℝ) : Prop := (f 25 < f 70)
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_if (r71 E) (n43 E) (n25 E) Iff.rfl
def P72 (f : ℕ → ℝ) : Prop := ¬P71 f
theorem b72 (E : Eqs s u f) : Says (f 72) (P72 f) := says_not (r72 E) (n43 E) (b71 E)
def P75 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 74) ∧ P72 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and_not (r75 E) Iff.rfl (n25 E) (b72 E)
def P76 (f : ℕ → ℝ) : Prop := P68 f ∧ P75 f
theorem b76 (E : Eqs s u f) : Says (f 76) (P76 f) := says_and (r76 E) ((gt_zero (n25 E) rfl).trans (says_pos (b68 E))) (b75 E) (n25 E)
def P79 (f : ℕ → ℝ) : Prop := (f 25 < f 78)
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_if (r79 E) (n43 E) (n25 E) Iff.rfl
def P80 (f : ℕ → ℝ) : Prop := ¬P79 f
theorem b80 (E : Eqs s u f) : Says (f 80) (P80 f) := says_not (r80 E) (n43 E) (b79 E)
def P82 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 81) ∧ P80 f
theorem b82 (E : Eqs s u f) : Says (f 82) (P82 f) := says_and_not (r82 E) Iff.rfl (n25 E) (b80 E)
def P83 (f : ℕ → ℝ) : Prop := P76 f ∧ P82 f
theorem b83 (E : Eqs s u f) : Says (f 83) (P83 f) := says_and (r83 E) ((gt_zero (n25 E) rfl).trans (says_pos (b76 E))) (b82 E) (n25 E)
def P85 (f : ℕ → ℝ) : Prop := (f 25 < f 84)
theorem b85 (E : Eqs s u f) : Says (f 85) (P85 f) := says_if (r85 E) (n43 E) (n25 E) Iff.rfl
def P86 (f : ℕ → ℝ) : Prop := ¬P85 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_not (r86 E) (n43 E) (b85 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 88) ∧ P86 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n25 E) (b86 E)
def P90 (f : ℕ → ℝ) : Prop := P83 f ∧ P89 f
theorem b90 (E : Eqs s u f) : Says (f 90) (P90 f) := says_and (r90 E) ((gt_zero (n25 E) rfl).trans (says_pos (b83 E))) (b89 E) (n25 E)
def P92 (f : ℕ → ℝ) : Prop := (f 25 < f 91)
theorem b92 (E : Eqs s u f) : Says (f 92) (P92 f) := says_if (r92 E) (n43 E) (n25 E) Iff.rfl
def P93 (f : ℕ → ℝ) : Prop := ¬P92 f
theorem b93 (E : Eqs s u f) : Says (f 93) (P93 f) := says_not (r93 E) (n43 E) (b92 E)
def P96 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 95) ∧ P93 f
theorem b96 (E : Eqs s u f) : Says (f 96) (P96 f) := says_and_not (r96 E) Iff.rfl (n25 E) (b93 E)
def P97 (f : ℕ → ℝ) : Prop := P90 f ∧ P96 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and (r97 E) ((gt_zero (n25 E) rfl).trans (says_pos (b90 E))) (b96 E) (n25 E)
def P100 (f : ℕ → ℝ) : Prop := (f 25 < f 99)
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_if (r100 E) (n43 E) (n25 E) Iff.rfl
def P101 (f : ℕ → ℝ) : Prop := ¬P100 f
theorem b101 (E : Eqs s u f) : Says (f 101) (P101 f) := says_not (r101 E) (n43 E) (b100 E)
def P104 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 103) ∧ P101 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and_not (r104 E) Iff.rfl (n25 E) (b101 E)
def P105 (f : ℕ → ℝ) : Prop := P97 f ∧ P104 f
theorem b105 (E : Eqs s u f) : Says (f 105) (P105 f) := says_and (r105 E) ((gt_zero (n25 E) rfl).trans (says_pos (b97 E))) (b104 E) (n25 E)
def P108 (f : ℕ → ℝ) : Prop := (f 25 < f 107)
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_if (r108 E) (n43 E) (n25 E) Iff.rfl
def P109 (f : ℕ → ℝ) : Prop := ¬P108 f
theorem b109 (E : Eqs s u f) : Says (f 109) (P109 f) := says_not (r109 E) (n43 E) (b108 E)
def P111 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 110) ∧ P109 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and_not (r111 E) Iff.rfl (n25 E) (b109 E)
def P112 (f : ℕ → ℝ) : Prop := P105 f ∧ P111 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and (r112 E) ((gt_zero (n25 E) rfl).trans (says_pos (b105 E))) (b111 E) (n25 E)
def P115 (f : ℕ → ℝ) : Prop := (f 25 < f 114)
theorem b115 (E : Eqs s u f) : Says (f 115) (P115 f) := says_if (r115 E) (n43 E) (n25 E) Iff.rfl
def P116 (f : ℕ → ℝ) : Prop := ¬P115 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_not (r116 E) (n43 E) (b115 E)
def P119 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 118) ∧ P116 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and_not (r119 E) Iff.rfl (n25 E) (b116 E)
def P120 (f : ℕ → ℝ) : Prop := P112 f ∧ P119 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and (r120 E) ((gt_zero (n25 E) rfl).trans (says_pos (b112 E))) (b119 E) (n25 E)
def P122 (f : ℕ → ℝ) : Prop := (f 25 < f 121)
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_if (r122 E) (n43 E) (n25 E) Iff.rfl
def P123 (f : ℕ → ℝ) : Prop := ¬P122 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_not (r123 E) (n43 E) (b122 E)
def P126 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 125) ∧ P123 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and_not (r126 E) Iff.rfl (n25 E) (b123 E)
def P127 (f : ℕ → ℝ) : Prop := P120 f ∧ P126 f
theorem b127 (E : Eqs s u f) : Says (f 127) (P127 f) := says_and (r127 E) ((gt_zero (n25 E) rfl).trans (says_pos (b120 E))) (b126 E) (n25 E)
def P129 (f : ℕ → ℝ) : Prop := (f 25 < f 128)
theorem b129 (E : Eqs s u f) : Says (f 129) (P129 f) := says_if (r129 E) (n43 E) (n25 E) Iff.rfl
def P130 (f : ℕ → ℝ) : Prop := ¬P129 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_not (r130 E) (n43 E) (b129 E)
def P133 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 132) ∧ P130 f
theorem b133 (E : Eqs s u f) : Says (f 133) (P133 f) := says_and_not (r133 E) Iff.rfl (n25 E) (b130 E)
def P134 (f : ℕ → ℝ) : Prop := P127 f ∧ P133 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_and (r134 E) ((gt_zero (n25 E) rfl).trans (says_pos (b127 E))) (b133 E) (n25 E)
def P138 (f : ℕ → ℝ) : Prop := (f 25 < f 137)
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_if (r138 E) (n43 E) (n25 E) Iff.rfl
def P139 (f : ℕ → ℝ) : Prop := ¬P138 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_not (r139 E) (n43 E) (b138 E)
def P140 (f : ℕ → ℝ) : Prop := P134 f ∧ P139 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_and (r140 E) ((gt_zero (n25 E) rfl).trans (says_pos (b134 E))) (b139 E) (n25 E)
def P143 (f : ℕ → ℝ) : Prop := (f 25 < f 142)
theorem b143 (E : Eqs s u f) : Says (f 143) (P143 f) := says_if (r143 E) (n43 E) (n25 E) Iff.rfl
def P144 (f : ℕ → ℝ) : Prop := ¬P143 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_not (r144 E) (n43 E) (b143 E)
def P145 (f : ℕ → ℝ) : Prop := P140 f ∧ P144 f
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_and (r145 E) ((gt_zero (n25 E) rfl).trans (says_pos (b140 E))) (b144 E) (n25 E)
def P148 (f : ℕ → ℝ) : Prop := (f 25 < f 147)
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_if (r148 E) (n43 E) (n25 E) Iff.rfl
def P149 (f : ℕ → ℝ) : Prop := ¬P148 f
theorem b149 (E : Eqs s u f) : Says (f 149) (P149 f) := says_not (r149 E) (n43 E) (b148 E)
def P150 (f : ℕ → ℝ) : Prop := P145 f ∧ P149 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and (r150 E) ((gt_zero (n25 E) rfl).trans (says_pos (b145 E))) (b149 E) (n25 E)
def P180 (f : ℕ → ℝ) : Prop := (f 25 < f 179)
theorem b180 (E : Eqs s u f) : Says (f 180) (P180 f) := says_if (r180 E) (n43 E) (n25 E) Iff.rfl
def P182 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 181) ∧ P180 f
theorem b182 (E : Eqs s u f) : Says (f 182) (P182 f) := says_and_not (r182 E) Iff.rfl (n25 E) (b180 E)
def P183 (f : ℕ → ℝ) : Prop := ¬(f 25 < f 6) ∧ P182 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_and_not (r183 E) Iff.rfl (n25 E) (b182 E)
def P184 (f : ℕ → ℝ) : Prop := P183 f ∧ P150 f
theorem b184 (E : Eqs s u f) : Says (f 184) (P184 f) := says_and (r184 E) ((gt_zero (n25 E) rfl).trans (says_pos (b183 E))) (b150 E) (n25 E)
def P199 (f : ℕ → ℝ) : Prop := ¬P184 f
theorem b199 (E : Eqs s u f) : Says (f 199) (P199 f) := says_unless (r199 E) (n25 E) (n43 E) ((gt_zero (n25 E) rfl).trans (says_pos (b184 E)))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g0 (E : Eqs s u f) : ¬(f 25 < f 44) ↔ ((0:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff ((neg_of (r44 E) (l0 E)).trans (e0 (s 0)))))
theorem g1 (E : Eqs s u f) : ¬(f 25 < f 48) ↔ ((s 0) ≤ (3/5:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r48 E) (l0 E) (n47 E))))
theorem g2 (E : Eqs s u f) : ¬(f 25 < f 50) ↔ ((0:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff ((neg_of (r50 E) (l1 E)).trans (e0 (s 1)))))
theorem g3 (E : Eqs s u f) : ¬(f 25 < f 54) ↔ ((s 1) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r54 E) (l1 E) (n53 E))))
theorem g4 (E : Eqs s u f) : ¬(f 25 < f 57) ↔ ((0:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff ((neg_of (r57 E) (l2 E)).trans (e0 (s 2)))))
theorem g5 (E : Eqs s u f) : ¬(f 25 < f 60) ↔ ((s 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r60 E) (l2 E) (n43 E))))
theorem g6 (E : Eqs s u f) : ¬(f 25 < f 63) ↔ ((1/200:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r63 E) (n42 E) (l7 E))))
theorem g7 (E : Eqs s u f) : ¬(f 25 < f 66) ↔ ((u 0) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r66 E) (l7 E) (n53 E))))
theorem g8 (E : Eqs s u f) : ¬(f 25 < f 70) ↔ ((1/20:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r70 E) (n69 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 25 < f 74) ↔ ((u 1) ≤ (10:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r74 E) (l8 E) (n73 E))))
theorem g10 (E : Eqs s u f) : ¬(f 25 < f 78) ↔ ((-1:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r78 E) (n77 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 25 < f 81) ↔ ((u 2) ≤ (1:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r81 E) (l9 E) (n43 E))))
theorem g12 (E : Eqs s u f) : ¬(f 25 < f 84) ↔ ((1/20:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r84 E) (n69 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 25 < f 88) ↔ ((u 3) ≤ (4/5:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r88 E) (l10 E) (n87 E))))
theorem g14 (E : Eqs s u f) : ¬(f 25 < f 91) ↔ ((1/2:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r91 E) (n53 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 25 < f 95) ↔ ((u 4) ≤ (3:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r95 E) (l11 E) (n94 E))))
theorem g16 (E : Eqs s u f) : ¬(f 25 < f 99) ↔ ((1/5:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r99 E) (n98 E) (l12 E))))
theorem g17 (E : Eqs s u f) : ¬(f 25 < f 103) ↔ ((u 5) ≤ (100:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r103 E) (l12 E) (n102 E))))
theorem g18 (E : Eqs s u f) : ¬(f 25 < f 107) ↔ ((1/10:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r107 E) (n106 E) (l13 E))))
theorem g19 (E : Eqs s u f) : ¬(f 25 < f 110) ↔ ((u 6) ≤ (3/5:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r110 E) (l13 E) (n47 E))))
theorem g20 (E : Eqs s u f) : ¬(f 25 < f 114) ↔ ((1/100000:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r114 E) (n113 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 25 < f 118) ↔ ((u 7) ≤ (1/50:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r118 E) (l14 E) (n117 E))))
theorem g22 (E : Eqs s u f) : ¬(f 25 < f 121) ↔ ((0:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff ((neg_of (r121 E) (l15 E)).trans (e0 (u 8)))))
theorem g23 (E : Eqs s u f) : ¬(f 25 < f 125) ↔ ((u 8) ≤ (80:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r125 E) (l15 E) (n124 E))))
theorem g24 (E : Eqs s u f) : ¬(f 25 < f 128) ↔ ((0:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff ((neg_of (r128 E) (l16 E)).trans (e0 (u 9)))))
theorem g25 (E : Eqs s u f) : ¬(f 25 < f 132) ↔ ((u 9) ≤ (30:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r132 E) (l16 E) (n131 E))))
theorem g26 (E : Eqs s u f) : ¬(f 25 < f 181) ↔ ((0:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff ((neg_of (r181 E) (l6 E)).trans (e0 (s 6)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g27 (E : Eqs s u f) : ¬(f 25 < f 6) ↔ ((s 6) ≤ (0:ℝ)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff ((l6 E).trans (e1 (s 6)))))
theorem e2 (x0 x1 x2 : ℝ) : (x0 * ((x1 * (196133/20000:ℝ)) + (x2 * (2:ℝ)))) = (((x1 * (196133/20000:ℝ)) + ((2:ℝ) * x2)) * x0) := by field_identity
theorem t22 (E : Eqs s u f) : f 22 = (c0 s u) := ((mul_of (r22 E) (l9 E) (add_of (r21 E) (mul_of (r18 E) (l7 E) (n17 E)) (mul_of (r20 E) (l8 E) (n19 E)))).trans (e2 (u 2) (u 0) (u 1)))
theorem t26 (E : Eqs s u f) : f 26 = (max (0:ℝ) (u 2)) := ((max_of (r26 E) (l9 E) (n25 E)).trans (max_comm _ _))
theorem e3 (x0 x1 x2 x3 x4 : ℝ) : ((x0 * (2:ℝ)) * ((x1 * x2) + (x3 * x4))) = (((2:ℝ) * x0) * ((x1 * x2) + (x3 * x4))) := by field_identity
theorem t30 (E : Eqs s u f) : f 30 = (c1 s u) := ((mul_of (r30 E) (mul_of (r24 E) (l10 E) (n19 E)) (add_of (r29 E) (mul_of (r27 E) (l8 E) (t26 E)) (mul_of (r28 E) (l11 E) (l16 E)))).trans (e3 (u 3) (u 1) (max (0:ℝ) (u 2)) (u 4) (u 9)))
theorem e4 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : ((((x0 - x1) - x2) - (x3 * x4)) * ((x5 + (x4 * x6))⁻¹)) = ((((x0 - x1) - x2) - (x4 * x3)) / (x5 + (x6 * x4))) := by field_identity
theorem t37 (E : Eqs s u f) : f 37 = (c2 s u) := ((mul_of (r37 E) (sub_of (r33 E) (sub_of (r31 E) (sub_of (r23 E) (l15 E) (t22 E)) (t30 E)) (mul_of (r32 E) (l1 E) (l12 E))) (rcp_of (r36 E) (add_of (r35 E) (l7 E) (mul_of (r34 E) (l12 E) (l14 E))))).trans (e4 (u 8) (c0 s u) (c1 s u) (s 1) (u 5) (u 0) (u 7)))
theorem e5 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - x2) = (((-x1) * x0) - x2) := by field_identity
theorem g28 (E : Eqs s u f) : ¬(f 25 < f 137) ↔ (((-(u 7)) * (c2 s u)) ≤ (s 1)) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff ((sub_of (r137 E) (mul_of (r136 E) (t37 E) (neg_of (r135 E) (l14 E))) (l1 E)).trans (e5 (c2 s u) (u 7) (s 1)))))
noncomputable def p38 (s u : ℕ → ℝ) : ℝ := ((u 7) * (c2 s u))
theorem t38 (E : Eqs s u f) : f 38 = (p38 s u) := (mul_of (r38 E) (l14 E) (t37 E))
theorem g29 (E : Eqs s u f) : ¬(f 25 < f 142) ↔ (((u 7) * (c2 s u)) ≤ ((1/2:ℝ) - (s 1))) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r142 E) (t38 E) (sub_of (r141 E) (n53 E) (l1 E)))))
theorem t39 (E : Eqs s u f) : f 39 = (c3 s u) := (add_of (r39 E) (l1 E) (t38 E))
noncomputable def p40 (s u : ℕ → ℝ) : ℝ := ((u 7) * (c3 s u))
theorem t40 (E : Eqs s u f) : f 40 = (p40 s u) := (mul_of (r40 E) (l14 E) (t39 E))
theorem g30 (E : Eqs s u f) : ¬(f 25 < f 147) ↔ (((u 7) * (c4 s u)) ≤ ((u 6) - (s 0))) := ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r147 E) (t40 E) (sub_of (r146 E) (l13 E) (l0 E)))))
theorem m151 (E : Eqs s u f) (h : Valid s u) : f 151 ≤ (3/5:ℝ) := abs_le_of (r151 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m152 (E : Eqs s u f) (h : Valid s u) : f 152 ≤ (1/2:ℝ) := abs_le_of (r152 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m153 (E : Eqs s u f) (h : Valid s u) : f 153 ≤ (11/10:ℝ) := add_bound (r153 E) (m151 E h) (m152 E h) (by norm_num)
theorem m154 (E : Eqs s u f) (h : Valid s u) : f 154 ≤ (1:ℝ) := abs_le_of (r154 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m155 (E : Eqs s u f) (h : Valid s u) : f 155 ≤ (21/10:ℝ) := add_bound (r155 E) (m153 E h) (m154 E h) (by norm_num)
theorem m156 (E : Eqs s u f) (h : Valid s u) : f 156 ≤ (0:ℝ) := abs_le_of (r156 E) (l6 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m157 (E : Eqs s u f) (h : Valid s u) : f 157 ≤ (21/10:ℝ) := add_bound (r157 E) (m155 E h) (m156 E h) (by norm_num)
theorem m158 (E : Eqs s u f) (h : Valid s u) : f 158 ≤ (1/2:ℝ) := abs_le_of (r158 E) (l7 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m159 (E : Eqs s u f) (h : Valid s u) : f 159 ≤ (13/5:ℝ) := add_bound (r159 E) (m157 E h) (m158 E h) (by norm_num)
theorem m160 (E : Eqs s u f) (h : Valid s u) : f 160 ≤ (10:ℝ) := abs_le_of (r160 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m161 (E : Eqs s u f) (h : Valid s u) : f 161 ≤ (63/5:ℝ) := add_bound (r161 E) (m159 E h) (m160 E h) (by norm_num)
theorem m162 (E : Eqs s u f) (h : Valid s u) : f 162 ≤ (1:ℝ) := abs_le_of (r162 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m163 (E : Eqs s u f) (h : Valid s u) : f 163 ≤ (68/5:ℝ) := add_bound (r163 E) (m161 E h) (m162 E h) (by norm_num)
theorem m164 (E : Eqs s u f) (h : Valid s u) : f 164 ≤ (4/5:ℝ) := abs_le_of (r164 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m165 (E : Eqs s u f) (h : Valid s u) : f 165 ≤ (72/5:ℝ) := add_bound (r165 E) (m163 E h) (m164 E h) (by norm_num)
theorem m166 (E : Eqs s u f) (h : Valid s u) : f 166 ≤ (3:ℝ) := abs_le_of (r166 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m167 (E : Eqs s u f) (h : Valid s u) : f 167 ≤ (87/5:ℝ) := add_bound (r167 E) (m165 E h) (m166 E h) (by norm_num)
theorem m168 (E : Eqs s u f) (h : Valid s u) : f 168 ≤ (100:ℝ) := abs_le_of (r168 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m169 (E : Eqs s u f) (h : Valid s u) : f 169 ≤ (587/5:ℝ) := add_bound (r169 E) (m167 E h) (m168 E h) (by norm_num)
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (3/5:ℝ) := abs_le_of (r170 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (118:ℝ) := add_bound (r171 E) (m169 E h) (m170 E h) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (1/50:ℝ) := abs_le_of (r172 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (5901/50:ℝ) := add_bound (r173 E) (m171 E h) (m172 E h) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (80:ℝ) := abs_le_of (r174 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (9901/50:ℝ) := add_bound (r175 E) (m173 E h) (m174 E h) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (30:ℝ) := abs_le_of (r176 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2 (by norm_num) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (11401/50:ℝ) := add_bound (r177 E) (m175 E h) (m176 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P184 f) : Valid s u := by
  have q0 := q.1
  have q1 := q.2
  have q2 := q0.1
  have q3 := q0.2
  have q4 := q3.1
  have q5 := q3.2
  have q6 := q1.1
  have q7 := q1.2
  have q8 := q6.1
  have q9 := q6.2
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
  have q30 := q28.1
  have q31 := q28.2
  have q32 := q30.1
  have q33 := q30.2
  have q34 := q32.1
  have q35 := q32.2
  have q36 := q34.1
  have q37 := q34.2
  have q38 := q35.1
  have q39 := q35.2
  have q40 := q33.1
  have q41 := q33.2
  have q42 := q31.1
  have q43 := q31.2
  have q44 := q29.1
  have q45 := q29.2
  have q46 := q27.1
  have q47 := q27.2
  have q48 := q25.1
  have q49 := q25.2
  have q50 := q23.1
  have q51 := q23.2
  have q52 := q21.1
  have q53 := q21.2
  have q54 := q19.1
  have q55 := q19.2
  have q56 := q17.1
  have q57 := q17.2
  have q58 := q15.1
  have q59 := q15.2
  have q60 := q13.1
  have q61 := q13.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q37) (And.intro ((g1 E).1 q36) (And.intro ((g2 E).1 q39) (And.intro ((g3 E).1 q38) (And.intro ((g4 E).1 q41) (And.intro ((g5 E).1 q40) (And.intro ((g6 E).1 q43) ((g7 E).1 q42)))))))) (And.intro (And.intro ((g8 E).1 q45) (And.intro ((g9 E).1 q44) (And.intro ((g10 E).1 q47) (And.intro ((g11 E).1 q46) (And.intro ((g12 E).1 q49) (And.intro ((g13 E).1 q48) (And.intro ((g14 E).1 q51) ((g15 E).1 q50)))))))) (And.intro (And.intro ((g16 E).1 q53) (And.intro ((g17 E).1 q52) (And.intro ((g18 E).1 q55) (And.intro ((g19 E).1 q54) (And.intro ((g20 E).1 q57) (And.intro ((g21 E).1 q56) (And.intro ((g22 E).1 q59) ((g23 E).1 q58)))))))) (And.intro ((g24 E).1 q61) ((g25 E).1 q60))))) (And.intro ((g26 E).1 q4) (And.intro ((g27 E).1 q2) (And.intro ((g28 E).1 q11) (And.intro ((g29 E).1 q9) ((g30 E).1 q7))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P184 f := by
  have v49 : P49 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v55 : P55 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) ((g2 E).2 h.1.1.2.2.1)
  have v56 : P56 f := And.intro v49 v55
  have v61 : P61 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) ((g4 E).2 h.1.1.2.2.2.2.1)
  have v62 : P62 f := And.intro v56 v61
  have v67 : P67 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) ((g6 E).2 h.1.1.2.2.2.2.2.2.1)
  have v68 : P68 f := And.intro v62 v67
  have v75 : P75 f := And.intro ((g9 E).2 h.1.2.1.2.1) ((g8 E).2 h.1.2.1.1)
  have v76 : P76 f := And.intro v68 v75
  have v82 : P82 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) ((g10 E).2 h.1.2.1.2.2.1)
  have v83 : P83 f := And.intro v76 v82
  have v89 : P89 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) ((g12 E).2 h.1.2.1.2.2.2.2.1)
  have v90 : P90 f := And.intro v83 v89
  have v96 : P96 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1)
  have v97 : P97 f := And.intro v90 v96
  have v104 : P104 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) ((g16 E).2 h.1.2.2.1.1)
  have v105 : P105 f := And.intro v97 v104
  have v111 : P111 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) ((g18 E).2 h.1.2.2.1.2.2.1)
  have v112 : P112 f := And.intro v105 v111
  have v119 : P119 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) ((g20 E).2 h.1.2.2.1.2.2.2.2.1)
  have v120 : P120 f := And.intro v112 v119
  have v126 : P126 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1)
  have v127 : P127 f := And.intro v120 v126
  have v133 : P133 f := And.intro ((g25 E).2 h.1.2.2.2.2) ((g24 E).2 h.1.2.2.2.1)
  have v134 : P134 f := And.intro v127 v133
  have v140 : P140 f := And.intro v134 ((g28 E).2 h.2.2.2.1)
  have v145 : P145 f := And.intro v140 ((g29 E).2 h.2.2.2.2.1)
  have v150 : P150 f := And.intro v145 ((g30 E).2 h.2.2.2.2.2)
  have v182 : P182 f := And.intro ((g26 E).2 h.2.1) ((gt_zero (n25 E) rfl).2 (fits (r179 E) (n178 E) (m177 E h) (by norm_num)))
  have v183 : P183 f := And.intro ((g27 E).2 h.2.2.1) v182
  have v184 : P184 f := And.intro v183 v150
  exact v184
theorem valid (E : Eqs s u f) : f 25 < f 184 ↔ Valid s u :=
  ((gt_zero (n25 E) rfl).trans (says_pos (b184 E))).trans ⟨back E, forth E⟩
theorem t41 (E : Eqs s u f) : f 41 = (c5 s u) := (add_of (r41 E) (l0 E) (t40 E))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 185 = (c5 s u) := (pick_yes (r185 E) (valid E) h).trans (t41 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 185 = (s 0) := (pick_no (r185 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 6 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 186 = (c6 s u) := (pick_yes (r186 E) (valid E) h).trans (t39 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 186 = (s 1) := (pick_no (r186 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 6 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t189 (E : Eqs s u f) : f 189 = (c10 s u) := (unless_of (r189 E) ((not_congr (gt_zero (n25 E) rfl)).trans (le_iff (sub_of (r188 E) (sub_of (r187 E) (l13 E) (n42 E)) (t41 E)))) (l2 E) (n43 E))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 190 = (c10 s u) := (pick_yes (r190 E) (valid E) h).trans (t189 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 190 = (s 2) := (pick_no (r190 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 6 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 191 = (c7 s u) := (pick_yes (r191 E) (valid E) h).trans (t30 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 191 = (s 3) := (pick_no (r191 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 6 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p193 (s u : ℕ → ℝ) : ℝ := ((u 5) * (c3 s u))
theorem t193 (E : Eqs s u f) : f 193 = (p193 s u) := (mul_of (r193 E) (l12 E) (t39 E))
theorem t194 (E : Eqs s u f) : f 194 = (c8 s u) := (add_of (r194 E) (add_of (r192 E) (t22 E) (t30 E)) (t193 E))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 195 = (c8 s u) := (pick_yes (r195 E) (valid E) h).trans (t194 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 195 = (s 4) := (pick_no (r195 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 6 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e6 (x0 x1 x2 : ℝ) : (x0 * (x1 + (x2 * x0))) = ((x1 + (x2 * x0)) * x0) := by field_identity
theorem t197 (E : Eqs s u f) : f 197 = (c9 s u) := ((mul_of (r197 E) (t39 E) (add_of (r196 E) (t30 E) (t193 E))).trans (e6 (c3 s u) (c1 s u) (u 5)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 198 = (c9 s u) := (pick_yes (r198 E) (valid E) h).trans (t197 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 198 = (s 5) := (pick_no (r198 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 6 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 199 = (0:ℝ) := (pick_yes (r199 E) (valid E) h).trans (n25 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 199 = (1:ℝ) := (pick_no (r199 E) (valid E) h).trans (n43 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 6 then 1 else s 6 := (w6 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 409775699067135788869542073756342399543009829743672653256720384 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 346613711450883278428057497212748329914151939716590591672320 k = true → prog.defR s u k := closed_sound (C := 346613711450883278428057497212748329914151939716590591672320) (K := []) (N := [35]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r35 (eqs s u)) (l7 (eqs s u)) (mul_of (r34 (eqs s u)) (l12 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/200:ℝ)) h.1.1.2.2.2.2.2.2.1) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) h.1.2.2.1.1) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.2.1.2.2.2.2.1))))) trivial) trivial
theorem d140 (s u : ℕ → ℝ) : prog.defR s u 140 := (defR_ite (k := 123) (c := .gt) (a := 134) (b := 25) (x := 139) (y := 25) wf (by decide +kernel) (by decide +kernel) (dU s u 134 (by decide +kernel) (by decide +kernel)) (dU s u 25 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1350240431942283823022670442298327233855488) (K := []) (N := [35]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r35 (eqs s u)) (l7 (eqs s u)) (mul_of (r34 (eqs s u)) (l12 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/200:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n25 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n25 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n25 (eqs s u)) rfl).trans (says_pos (b134 (eqs s u)))).1 t0).1.1.2.2)))))) trivial) trivial 139 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 25 (by decide +kernel) (by decide +kernel))))
theorem d145 (s u : ℕ → ℝ) : prog.defR s u 145 := (defR_ite (k := 128) (c := .gt) (a := 140) (b := 25) (x := 144) (y := 25) wf (by decide +kernel) (by decide +kernel) (d140 s u) (dU s u 25 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 41813897247244918390379471770232222927159296) (K := []) (N := [35]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r35 (eqs s u)) (l7 (eqs s u)) (mul_of (r34 (eqs s u)) (l12 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/200:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n25 (eqs s u)) rfl).trans (says_pos (b140 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n25 (eqs s u)) rfl).trans (says_pos (b140 (eqs s u)))).1 t0).1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n25 (eqs s u)) rfl).trans (says_pos (b140 (eqs s u)))).1 t0).1.1.1.2.2)))))) trivial) trivial 144 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 25 (by decide +kernel) (by decide +kernel))))
theorem d150 (s u : ℕ → ℝ) : prog.defR s u 150 := (defR_ite (k := 133) (c := .gt) (a := 145) (b := 25) (x := 149) (y := 25) wf (by decide +kernel) (by decide +kernel) (d145 s u) (dU s u 25 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 1338044711911837388492143096358912685474971648) (K := []) (N := [35]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (add_of (r35 (eqs s u)) (l7 (eqs s u)) (mul_of (r34 (eqs s u)) (l12 (eqs s u)) (l14 (eqs s u)))) (LT.lt.ne' (add_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/200:ℝ)) ((g6 (eqs s u)).1 (((gt_zero (n25 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).1.1.1.1.1.1.1.1.1.1.1.2.2)) (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/5:ℝ)) ((g16 (eqs s u)).1 (((gt_zero (n25 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).1.1.1.1.1.1.2.2)) (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) ((g20 (eqs s u)).1 (((gt_zero (n25 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).1.1.1.1.2.2)))))) trivial) trivial 149 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 25 (by decide +kernel) (by decide +kernel))))
theorem d184 (s u : ℕ → ℝ) : prog.defR s u 184 := (defR_ite (k := 167) (c := .gt) (a := 183) (b := 25) (x := 150) (y := 25) wf (by decide +kernel) (by decide +kernel) (dU s u 183 (by decide +kernel) (by decide +kernel)) (dU s u 25 (by decide +kernel) (by decide +kernel)) (fun t0 => (d150 s u)) (fun t0 => (dU s u 25 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 41 := dV h 41 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 168) (c := .gt) (a := 184) (b := 25) (x := 41) (y := 0) wf (by decide +kernel) (by decide +kernel) (d184 s u) (dU s u 25 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 39 := dV h 39 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 169) (c := .gt) (a := 184) (b := 25) (x := 39) (y := 1) wf (by decide +kernel) (by decide +kernel) (d184 s u) (dU s u 25 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 189 := dV h 189 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 173) (c := .gt) (a := 184) (b := 25) (x := 189) (y := 2) wf (by decide +kernel) (by decide +kernel) (d184 s u) (dU s u 25 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 30 := dV h 30 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 174) (c := .gt) (a := 184) (b := 25) (x := 30) (y := 3) wf (by decide +kernel) (by decide +kernel) (d184 s u) (dU s u 25 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 194 := dV h 194 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 178) (c := .gt) (a := 184) (b := 25) (x := 194) (y := 4) wf (by decide +kernel) (by decide +kernel) (d184 s u) (dU s u 25 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 197 := dV h 197 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 181) (c := .gt) (a := 184) (b := 25) (x := 197) (y := 5) wf (by decide +kernel) (by decide +kernel) (d184 s u) (dU s u 25 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 25 := dV h 25 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 182) (c := .gt) (a := 184) (b := 25) (x := 25) (y := 43) wf (by decide +kernel) (by decide +kernel) (d184 s u) (dU s u 25 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 43 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 7 10 6 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 6 then 1 else s j) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 7) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 7 10 6 Valid next := judged

#print axioms verdict
