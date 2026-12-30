import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract lead_screw_backlash, SHA-256 11ab7748bb889780ba74a65e8b3c4477a505c506cf122da0628b6927e8edc802. `s j` are the states, `u k` the inputs:
(s 0) theta
(s 1) omega
(s 2) x
(s 3) v
(s 4) F_nut
(s 5) tau_thread
(s 6) play
(s 7) invalid
(u 0) J_s
(u 1) m_c
(u 2) p
(u 3) r_m
(u 4) mu_t
(u 5) b
(u 6) k_c
(u 7) b_s
(u 8) c_c
(u 9) dt
(u 10) tau_m
(u 11) F_ext
-/

/-- err -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (((u 2) * (s 0)) - (s 2))
/-- defl -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (sel ((u 5) < (c0 s u)) ((c0 s u) - (u 5)) (sel ((c0 s u) < (-(u 5))) ((c0 s u) + (u 5)) (0:ℝ)))
/-- Fn -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := ((u 6) * (c1 s u))
/-- tau_th -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (sel ((0:ℝ) < ((c2 s u) * (s 1))) ((((c2 s u) * (u 3)) * ((u 2) + ((u 4) * (u 3)))) / ((u 3) - ((u 4) * (u 2)))) (sel (((c2 s u) * (s 1)) < (0:ℝ)) ((((c2 s u) * (u 3)) * ((u 2) - ((u 4) * (u 3)))) / ((u 3) + ((u 4) * (u 2)))) ((c2 s u) * (u 2))))
/-- tau_net -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((u 10) - (c3 s u)) - ((u 7) * (s 1)))
/-- F_car -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((c2 s u) - ((u 8) * (s 3))) + (u 11))
/-- next.omega -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := ((s 1) + (((u 9) * (c4 s u)) / (u 0)))
/-- next.theta -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 9) * (c6 s u)))
/-- next.v -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := ((s 3) + (((u 9) * (c5 s u)) / (u 1)))
/-- next.x -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 9) * (c8 s u)))
/-- next.F_nut -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (c2 s u)
/-- next.tau_thread -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (c3 s u)
/-- next.play -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (min (max (((u 2) * (c7 s u)) - (c9 s u)) (-(u 5))) (u 5))
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-10000:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (10000:ℝ)) ∧ ((-500:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (500:ℝ)) ∧ ((-10:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (10:ℝ)) ∧ ((-10:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (10:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((1/1000000:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (1:ℝ)) ∧ ((1/20:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (500:ℝ)) ∧ ((1/100000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (1/250:ℝ)) ∧ ((1/250:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (1/5:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (1/2:ℝ)) ∧ ((0:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (1/200:ℝ)) ∧ ((1000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (100000000:ℝ)) ∧ ((0:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (10:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (5000:ℝ)) ∧ ((1/1000000:ℝ) ≤ (u 9)) ∧ ((u 9) ≤ (1/100:ℝ)) ∧ ((-200:ℝ) ≤ (u 10)) ∧ ((u 10) ≤ (200:ℝ)) ∧ ((-10000:ℝ) ≤ (u 11)) ∧ ((u 11) ≤ (10000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (0:ℝ)) ∧ (((u 4) * (u 2)) ≤ ((1/4:ℝ) * (u 3))) ∧ (((((u 9) ^ 2) * (u 6)) * (((1:ℝ) / (u 1)) + ((((u 2) * (u 3)) * ((u 2) + ((u 4) * (u 3)))) / ((u 0) * ((u 3) - ((u 4) * (u 2))))))) ≤ (1/4:ℝ)) ∧ (((u 9) * (u 7)) ≤ (u 0)) ∧ (((u 9) * (u 8)) ≤ (u 1))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c7 s u), (c6 s u), (c9 s u), (c8 s u), (c10 s u), (c11 s u), (c12 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨8, 12, [
    .lit 0x0000000000000000 (0) 1,
    .bin .mul 0 10,
    .bin .sub 21 2,
    .bin .sub 22 13,
    .una .neg 13,
    .bin .sub 24 22,
    .bin .add 13 22,
    .ite .gt 25 20 26 20,
    .ite .gt 23 20 23 27,
    .bin .mul 14 28,
    .bin .mul 1 29,
    .bin .mul 11 29,
    .bin .mul 11 12,
    .bin .add 10 32,
    .bin .mul 31 33,
    .bin .mul 10 12,
    .bin .sub 11 35,
    .una .rcp 36,
    .bin .mul 34 37,
    .una .neg 30,
    .bin .sub 10 32,
    .bin .mul 31 40,
    .bin .add 11 35,
    .una .rcp 42,
    .bin .mul 41 43,
    .bin .mul 10 29,
    .ite .gt 39 20 44 45,
    .ite .gt 30 20 38 46,
    .bin .sub 18 47,
    .bin .mul 1 15,
    .bin .sub 48 49,
    .bin .mul 17 50,
    .una .rcp 8,
    .bin .mul 51 52,
    .bin .add 1 53,
    .bin .mul 17 54,
    .bin .add 0 55,
    .una .rcp 9,
    .lit 0x40c3880000000000 (10000) 1,
    .lit 0xc0c3880000000000 (-10000) 1,
    .bin .sub 59 0,
    .lit 0x3ff0000000000000 (1) 1,
    .ite .gt 60 20 61 20,
    .bin .sub 61 62,
    .bin .sub 0 58,
    .ite .gt 64 20 20 63,
    .lit 0x407f400000000000 (500) 1,
    .lit 0xc07f400000000000 (-500) 1,
    .bin .sub 67 1,
    .ite .gt 68 20 20 65,
    .bin .sub 1 66,
    .ite .gt 70 20 20 69,
    .lit 0x4024000000000000 (10) 1,
    .lit 0xc024000000000000 (-10) 1,
    .bin .sub 73 2,
    .ite .gt 74 20 20 71,
    .bin .sub 2 72,
    .ite .gt 76 20 20 75,
    .bin .sub 73 3,
    .ite .gt 78 20 20 77,
    .bin .sub 3 72,
    .ite .gt 80 20 20 79,
    .lit 0x3eb0c6f7a0b5ed8d (1) 1000000,
    .bin .sub 82 8,
    .ite .gt 83 20 20 81,
    .bin .sub 8 61,
    .ite .gt 85 20 20 84,
    .lit 0x3fa999999999999a (1) 20,
    .bin .sub 87 9,
    .ite .gt 88 20 20 86,
    .bin .sub 9 66,
    .ite .gt 90 20 20 89,
    .lit 0x3ee4f8b588e368f1 (1) 100000,
    .bin .sub 92 10,
    .ite .gt 93 20 20 91,
    .lit 0x3f70624dd2f1a9fc (1) 250,
    .bin .sub 10 95,
    .ite .gt 96 20 20 94,
    .bin .sub 95 11,
    .ite .gt 98 20 20 97,
    .lit 0x3fc999999999999a (1) 5,
    .bin .sub 11 100,
    .ite .gt 101 20 20 99,
    .una .neg 12,
    .ite .gt 103 20 20 102,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .sub 12 105,
    .ite .gt 106 20 20 104,
    .ite .gt 24 20 20 107,
    .lit 0x3f747ae147ae147b (1) 200,
    .bin .sub 13 109,
    .ite .gt 110 20 20 108,
    .lit 0x408f400000000000 (1000) 1,
    .bin .sub 112 14,
    .ite .gt 113 20 20 111,
    .lit 0x4197d78400000000 (100000000) 1,
    .bin .sub 14 115,
    .ite .gt 116 20 20 114,
    .una .neg 15,
    .ite .gt 118 20 20 117,
    .bin .sub 15 72,
    .ite .gt 120 20 20 119,
    .una .neg 16,
    .ite .gt 122 20 20 121,
    .lit 0x40b3880000000000 (5000) 1,
    .bin .sub 16 124,
    .ite .gt 125 20 20 123,
    .bin .sub 82 17,
    .ite .gt 127 20 20 126,
    .lit 0x3f847ae147ae147b (1) 100,
    .bin .sub 17 129,
    .ite .gt 130 20 20 128,
    .lit 0x4069000000000000 (200) 1,
    .lit 0xc069000000000000 (-200) 1,
    .bin .sub 133 18,
    .ite .gt 134 20 20 131,
    .bin .sub 18 132,
    .ite .gt 136 20 20 135,
    .bin .sub 59 19,
    .ite .gt 138 20 20 137,
    .bin .sub 19 58,
    .ite .gt 140 20 20 139,
    .lit 0x3fd0000000000000 (1) 4,
    .bin .mul 11 142,
    .bin .sub 35 143,
    .ite .gt 144 20 20 141,
    .bin .mul 17 17,
    .bin .mul 14 146,
    .bin .mul 10 11,
    .bin .mul 33 148,
    .bin .mul 8 36,
    .una .rcp 150,
    .bin .mul 149 151,
    .bin .add 57 152,
    .bin .mul 147 153,
    .bin .sub 154 142,
    .ite .gt 155 20 61 20,
    .bin .sub 61 156,
    .ite .gt 145 20 157 20,
    .bin .mul 15 17,
    .bin .sub 159 8,
    .ite .gt 160 20 20 158,
    .bin .mul 16 17,
    .bin .sub 162 9,
    .ite .gt 163 20 20 161,
    .una .abs 0,
    .una .abs 1,
    .bin .add 165 166,
    .una .abs 2,
    .bin .add 167 168,
    .una .abs 3,
    .bin .add 169 170,
    .una .abs 7,
    .bin .add 171 172,
    .una .abs 8,
    .bin .add 173 174,
    .una .abs 9,
    .bin .add 175 176,
    .una .abs 10,
    .bin .add 177 178,
    .una .abs 11,
    .bin .add 179 180,
    .una .abs 12,
    .bin .add 181 182,
    .una .abs 13,
    .bin .add 183 184,
    .una .abs 14,
    .bin .add 185 186,
    .una .abs 15,
    .bin .add 187 188,
    .una .abs 16,
    .bin .add 189 190,
    .una .abs 17,
    .bin .add 191 192,
    .una .abs 18,
    .bin .add 193 194,
    .una .abs 19,
    .bin .add 195 196,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 198 197,
    .ite .gt 199 20 61 20,
    .una .neg 7,
    .ite .gt 201 20 20 200,
    .ite .gt 7 20 20 202,
    .ite .gt 203 20 164 20,
    .ite .gt 204 20 56 0,
    .ite .gt 204 20 54 1,
    .bin .mul 3 16,
    .bin .sub 29 207,
    .bin .add 19 208,
    .bin .mul 17 209,
    .bin .mul 57 210,
    .bin .add 3 211,
    .bin .mul 17 212,
    .bin .add 2 213,
    .ite .gt 204 20 214 2,
    .ite .gt 204 20 212 3,
    .ite .gt 204 20 29 4,
    .ite .gt 204 20 47 5,
    .bin .mul 10 56,
    .bin .sub 219 214,
    .bin .sub 220 24,
    .ite .gt 221 20 220 24,
    .bin .sub 222 13,
    .ite .gt 223 20 13 222,
    .ite .gt 204 20 224 6,
    .ite .gt 204 20 20 61,
    .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696,
    .lit 0x3fa999999999999a (3602879701896397) 72057594037927936,
    .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712,
    .lit 0x3f70624dd2f1a9fc (1152921504606847) 288230376151711744,
    .lit 0x3fc999999999999a (3602879701896397) 18014398509481984,
    .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976,
    .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488],
  [205, 206, 215, 216, 217, 218, 225, 226], [⟨.ge, 0, 59⟩, ⟨.le, 0, 58⟩, ⟨.ge, 1, 67⟩, ⟨.le, 1, 66⟩, ⟨.ge, 2, 73⟩, ⟨.le, 2, 72⟩, ⟨.ge, 3, 73⟩, ⟨.le, 3, 72⟩, ⟨.ge, 7, 20⟩, ⟨.le, 7, 20⟩, ⟨.ge, 8, 227⟩, ⟨.le, 8, 61⟩, ⟨.ge, 9, 228⟩, ⟨.le, 9, 66⟩, ⟨.ge, 10, 229⟩, ⟨.le, 10, 230⟩, ⟨.ge, 11, 230⟩, ⟨.le, 11, 231⟩, ⟨.ge, 12, 20⟩, ⟨.le, 12, 105⟩, ⟨.ge, 13, 20⟩, ⟨.le, 13, 232⟩, ⟨.ge, 14, 112⟩, ⟨.le, 14, 115⟩, ⟨.ge, 15, 20⟩, ⟨.le, 15, 72⟩, ⟨.ge, 16, 20⟩, ⟨.le, 16, 124⟩, ⟨.ge, 17, 227⟩, ⟨.le, 17, 233⟩, ⟨.ge, 18, 133⟩, ⟨.le, 18, 132⟩, ⟨.ge, 19, 59⟩, ⟨.le, 19, 58⟩]⟩

def B0 : List Node := [.lit 0x0000000000000000 (0) 1, .bin .mul 0 10, .bin .sub 21 2, .bin .sub 22 13, .una .neg 13, .bin .sub 24 22, .bin .add 13 22, .ite .gt 25 20 26 20, .ite .gt 23 20 23 27, .bin .mul 14 28, .bin .mul 1 29, .bin .mul 11 29, .bin .mul 11 12, .bin .add 10 32, .bin .mul 31 33, .bin .mul 10 12, .bin .sub 11 35, .una .rcp 36, .bin .mul 34 37, .una .neg 30, .bin .sub 10 32, .bin .mul 31 40, .bin .add 11 35, .una .rcp 42, .bin .mul 41 43]
def B1 : List Node := [.bin .mul 10 29, .ite .gt 39 20 44 45, .ite .gt 30 20 38 46, .bin .sub 18 47, .bin .mul 1 15, .bin .sub 48 49, .bin .mul 17 50, .una .rcp 8, .bin .mul 51 52, .bin .add 1 53, .bin .mul 17 54, .bin .add 0 55, .una .rcp 9, .lit 0x40c3880000000000 (10000) 1, .lit 0xc0c3880000000000 (-10000) 1, .bin .sub 59 0, .lit 0x3ff0000000000000 (1) 1, .ite .gt 60 20 61 20, .bin .sub 61 62, .bin .sub 0 58, .ite .gt 64 20 20 63, .lit 0x407f400000000000 (500) 1, .lit 0xc07f400000000000 (-500) 1, .bin .sub 67 1, .ite .gt 68 20 20 65]
def B2 : List Node := [.bin .sub 1 66, .ite .gt 70 20 20 69, .lit 0x4024000000000000 (10) 1, .lit 0xc024000000000000 (-10) 1, .bin .sub 73 2, .ite .gt 74 20 20 71, .bin .sub 2 72, .ite .gt 76 20 20 75, .bin .sub 73 3, .ite .gt 78 20 20 77, .bin .sub 3 72, .ite .gt 80 20 20 79, .lit 0x3eb0c6f7a0b5ed8d (1) 1000000, .bin .sub 82 8, .ite .gt 83 20 20 81, .bin .sub 8 61, .ite .gt 85 20 20 84, .lit 0x3fa999999999999a (1) 20, .bin .sub 87 9, .ite .gt 88 20 20 86, .bin .sub 9 66, .ite .gt 90 20 20 89, .lit 0x3ee4f8b588e368f1 (1) 100000, .bin .sub 92 10, .ite .gt 93 20 20 91]
def B3 : List Node := [.lit 0x3f70624dd2f1a9fc (1) 250, .bin .sub 10 95, .ite .gt 96 20 20 94, .bin .sub 95 11, .ite .gt 98 20 20 97, .lit 0x3fc999999999999a (1) 5, .bin .sub 11 100, .ite .gt 101 20 20 99, .una .neg 12, .ite .gt 103 20 20 102, .lit 0x3fe0000000000000 (1) 2, .bin .sub 12 105, .ite .gt 106 20 20 104, .ite .gt 24 20 20 107, .lit 0x3f747ae147ae147b (1) 200, .bin .sub 13 109, .ite .gt 110 20 20 108, .lit 0x408f400000000000 (1000) 1, .bin .sub 112 14, .ite .gt 113 20 20 111, .lit 0x4197d78400000000 (100000000) 1, .bin .sub 14 115, .ite .gt 116 20 20 114, .una .neg 15, .ite .gt 118 20 20 117]
def B4 : List Node := [.bin .sub 15 72, .ite .gt 120 20 20 119, .una .neg 16, .ite .gt 122 20 20 121, .lit 0x40b3880000000000 (5000) 1, .bin .sub 16 124, .ite .gt 125 20 20 123, .bin .sub 82 17, .ite .gt 127 20 20 126, .lit 0x3f847ae147ae147b (1) 100, .bin .sub 17 129, .ite .gt 130 20 20 128, .lit 0x4069000000000000 (200) 1, .lit 0xc069000000000000 (-200) 1, .bin .sub 133 18, .ite .gt 134 20 20 131, .bin .sub 18 132, .ite .gt 136 20 20 135, .bin .sub 59 19, .ite .gt 138 20 20 137, .bin .sub 19 58, .ite .gt 140 20 20 139, .lit 0x3fd0000000000000 (1) 4, .bin .mul 11 142, .bin .sub 35 143]
def B5 : List Node := [.ite .gt 144 20 20 141, .bin .mul 17 17, .bin .mul 14 146, .bin .mul 10 11, .bin .mul 33 148, .bin .mul 8 36, .una .rcp 150, .bin .mul 149 151, .bin .add 57 152, .bin .mul 147 153, .bin .sub 154 142, .ite .gt 155 20 61 20, .bin .sub 61 156, .ite .gt 145 20 157 20, .bin .mul 15 17, .bin .sub 159 8, .ite .gt 160 20 20 158, .bin .mul 16 17, .bin .sub 162 9, .ite .gt 163 20 20 161, .una .abs 0, .una .abs 1, .bin .add 165 166, .una .abs 2, .bin .add 167 168]
def B6 : List Node := [.una .abs 3, .bin .add 169 170, .una .abs 7, .bin .add 171 172, .una .abs 8, .bin .add 173 174, .una .abs 9, .bin .add 175 176, .una .abs 10, .bin .add 177 178, .una .abs 11, .bin .add 179 180, .una .abs 12, .bin .add 181 182, .una .abs 13, .bin .add 183 184, .una .abs 14, .bin .add 185 186, .una .abs 15, .bin .add 187 188, .una .abs 16, .bin .add 189 190, .una .abs 17, .bin .add 191 192, .una .abs 18]
def B7 : List Node := [.bin .add 193 194, .una .abs 19, .bin .add 195 196, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 198 197, .ite .gt 199 20 61 20, .una .neg 7, .ite .gt 201 20 20 200, .ite .gt 7 20 20 202, .ite .gt 203 20 164 20, .ite .gt 204 20 56 0, .ite .gt 204 20 54 1, .bin .mul 3 16, .bin .sub 29 207, .bin .add 19 208, .bin .mul 17 209, .bin .mul 57 210, .bin .add 3 211, .bin .mul 17 212, .bin .add 2 213, .ite .gt 204 20 214 2, .ite .gt 204 20 212 3, .ite .gt 204 20 29 4, .ite .gt 204 20 47 5, .bin .mul 10 56]
def B8 : List Node := [.bin .sub 219 214, .bin .sub 220 24, .ite .gt 221 20 220 24, .bin .sub 222 13, .ite .gt 223 20 13 222, .ite .gt 204 20 224 6, .ite .gt 204 20 20 61, .lit 0x3eb0c6f7a0b5ed8d (4722366482869645) 4722366482869645213696, .lit 0x3fa999999999999a (3602879701896397) 72057594037927936, .lit 0x3ee4f8b588e368f1 (5902958103587057) 590295810358705651712, .lit 0x3f70624dd2f1a9fc (1152921504606847) 288230376151711744, .lit 0x3fc999999999999a (3602879701896397) 18014398509481984, .lit 0x3f747ae147ae147b (5764607523034235) 1152921504606846976, .lit 0x3f847ae147ae147b (5764607523034235) 576460752303423488]
def T8 : List Node := B8
def T7 : List Node := B7 ++ T8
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
  state : ∀ k < 8, f k = s k
  input : ∀ k < 12, f (8 + k) = u k
  rows : Rows f T0 20
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 20 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 20 ∧ Rows f T1 45 := rows_append B0 T1 20 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 45 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 45 ∧ Rows f T2 70 := rows_append B1 T2 45 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 70 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 70 ∧ Rows f T3 95 := rows_append B2 T3 70 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 95 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 95 ∧ Rows f T4 120 := rows_append B3 T4 95 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 120 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 120 ∧ Rows f T5 145 := rows_append B4 T5 120 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 145 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 145 ∧ Rows f T6 170 := rows_append B5 T6 145 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 170 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 170 ∧ Rows f T7 195 := rows_append B6 T7 170 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 195 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 195 ∧ Rows f T8 220 := rows_append B7 T8 195 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 220 := (k7 E).2
theorem S0 (E : Eqs s u f) : f 20 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 21 = f 0 * f 10 ∧ f 22 = f 21 - f 2 ∧ f 23 = f 22 - f 13 ∧ f 24 = -f 13 ∧ f 25 = f 24 - f 22 ∧ f 26 = f 13 + f 22 ∧ f 27 = sel (f 20 < f 25) (f 26) (f 20) ∧ f 28 = sel (f 20 < f 23) (f 23) (f 27) ∧ f 29 = f 14 * f 28 ∧ f 30 = f 1 * f 29 ∧ f 31 = f 11 * f 29 ∧ f 32 = f 11 * f 12 ∧ f 33 = f 10 + f 32 ∧ f 34 = f 31 * f 33 ∧ f 35 = f 10 * f 12 ∧ f 36 = f 11 - f 35 ∧ f 37 = (f 36)⁻¹ ∧ f 38 = f 34 * f 37 ∧ f 39 = -f 30 ∧ f 40 = f 10 - f 32 ∧ f 41 = f 31 * f 40 ∧ f 42 = f 11 + f 35 ∧ f 43 = (f 42)⁻¹ ∧ f 44 = f 41 * f 43 ∧ True := (k0 E).1
theorem r20 (E : Eqs s u f) : f 20 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).1
theorem r21 (E : Eqs s u f) : f 21 = f 0 * f 10 := (S0 E).2.1
theorem r22 (E : Eqs s u f) : f 22 = f 21 - f 2 := (S0 E).2.2.1
theorem r23 (E : Eqs s u f) : f 23 = f 22 - f 13 := (S0 E).2.2.2.1
theorem r24 (E : Eqs s u f) : f 24 = -f 13 := (S0 E).2.2.2.2.1
theorem r25 (E : Eqs s u f) : f 25 = f 24 - f 22 := (S0 E).2.2.2.2.2.1
theorem r26 (E : Eqs s u f) : f 26 = f 13 + f 22 := (S0 E).2.2.2.2.2.2.1
theorem r27 (E : Eqs s u f) : f 27 = sel (f 20 < f 25) (f 26) (f 20) := (S0 E).2.2.2.2.2.2.2.1
theorem r28 (E : Eqs s u f) : f 28 = sel (f 20 < f 23) (f 23) (f 27) := (S0 E).2.2.2.2.2.2.2.2.1
theorem r29 (E : Eqs s u f) : f 29 = f 14 * f 28 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r30 (E : Eqs s u f) : f 30 = f 1 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r31 (E : Eqs s u f) : f 31 = f 11 * f 29 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r32 (E : Eqs s u f) : f 32 = f 11 * f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r33 (E : Eqs s u f) : f 33 = f 10 + f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r34 (E : Eqs s u f) : f 34 = f 31 * f 33 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r35 (E : Eqs s u f) : f 35 = f 10 * f 12 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r36 (E : Eqs s u f) : f 36 = f 11 - f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r37 (E : Eqs s u f) : f 37 = (f 36)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r38 (E : Eqs s u f) : f 38 = f 34 * f 37 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r39 (E : Eqs s u f) : f 39 = -f 30 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r40 (E : Eqs s u f) : f 40 = f 10 - f 32 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r41 (E : Eqs s u f) : f 41 = f 31 * f 40 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r42 (E : Eqs s u f) : f 42 = f 11 + f 35 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r43 (E : Eqs s u f) : f 43 = (f 42)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r44 (E : Eqs s u f) : f 44 = f 41 * f 43 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 45 = f 10 * f 29 ∧ f 46 = sel (f 20 < f 39) (f 44) (f 45) ∧ f 47 = sel (f 20 < f 30) (f 38) (f 46) ∧ f 48 = f 18 - f 47 ∧ f 49 = f 1 * f 15 ∧ f 50 = f 48 - f 49 ∧ f 51 = f 17 * f 50 ∧ f 52 = (f 8)⁻¹ ∧ f 53 = f 51 * f 52 ∧ f 54 = f 1 + f 53 ∧ f 55 = f 17 * f 54 ∧ f 56 = f 0 + f 55 ∧ f 57 = (f 9)⁻¹ ∧ f 58 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 59 = (((-10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 60 = f 59 - f 0 ∧ f 61 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 62 = sel (f 20 < f 60) (f 61) (f 20) ∧ f 63 = f 61 - f 62 ∧ f 64 = f 0 - f 58 ∧ f 65 = sel (f 20 < f 64) (f 20) (f 63) ∧ f 66 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 67 = (((-500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 68 = f 67 - f 1 ∧ f 69 = sel (f 20 < f 68) (f 20) (f 65) ∧ True := (k1 E).1
theorem r45 (E : Eqs s u f) : f 45 = f 10 * f 29 := (S1 E).1
theorem r46 (E : Eqs s u f) : f 46 = sel (f 20 < f 39) (f 44) (f 45) := (S1 E).2.1
theorem r47 (E : Eqs s u f) : f 47 = sel (f 20 < f 30) (f 38) (f 46) := (S1 E).2.2.1
theorem r48 (E : Eqs s u f) : f 48 = f 18 - f 47 := (S1 E).2.2.2.1
theorem r49 (E : Eqs s u f) : f 49 = f 1 * f 15 := (S1 E).2.2.2.2.1
theorem r50 (E : Eqs s u f) : f 50 = f 48 - f 49 := (S1 E).2.2.2.2.2.1
theorem r51 (E : Eqs s u f) : f 51 = f 17 * f 50 := (S1 E).2.2.2.2.2.2.1
theorem r52 (E : Eqs s u f) : f 52 = (f 8)⁻¹ := (S1 E).2.2.2.2.2.2.2.1
theorem r53 (E : Eqs s u f) : f 53 = f 51 * f 52 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r54 (E : Eqs s u f) : f 54 = f 1 + f 53 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r55 (E : Eqs s u f) : f 55 = f 17 * f 54 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r56 (E : Eqs s u f) : f 56 = f 0 + f 55 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r57 (E : Eqs s u f) : f 57 = (f 9)⁻¹ := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r58 (E : Eqs s u f) : f 58 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r59 (E : Eqs s u f) : f 59 = (((-10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r60 (E : Eqs s u f) : f 60 = f 59 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r61 (E : Eqs s u f) : f 61 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r62 (E : Eqs s u f) : f 62 = sel (f 20 < f 60) (f 61) (f 20) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = f 61 - f 62 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = f 0 - f 58 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = sel (f 20 < f 64) (f 20) (f 63) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = (((500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = (((-500) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 67 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = sel (f 20 < f 68) (f 20) (f 65) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 70 = f 1 - f 66 ∧ f 71 = sel (f 20 < f 70) (f 20) (f 69) ∧ f 72 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 73 = (((-10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 74 = f 73 - f 2 ∧ f 75 = sel (f 20 < f 74) (f 20) (f 71) ∧ f 76 = f 2 - f 72 ∧ f 77 = sel (f 20 < f 76) (f 20) (f 75) ∧ f 78 = f 73 - f 3 ∧ f 79 = sel (f 20 < f 78) (f 20) (f 77) ∧ f 80 = f 3 - f 72 ∧ f 81 = sel (f 20 < f 80) (f 20) (f 79) ∧ f 82 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) ∧ f 83 = f 82 - f 8 ∧ f 84 = sel (f 20 < f 83) (f 20) (f 81) ∧ f 85 = f 8 - f 61 ∧ f 86 = sel (f 20 < f 85) (f 20) (f 84) ∧ f 87 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) ∧ f 88 = f 87 - f 9 ∧ f 89 = sel (f 20 < f 88) (f 20) (f 86) ∧ f 90 = f 9 - f 66 ∧ f 91 = sel (f 20 < f 90) (f 20) (f 89) ∧ f 92 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) ∧ f 93 = f 92 - f 10 ∧ f 94 = sel (f 20 < f 93) (f 20) (f 91) ∧ True := (k2 E).1
theorem r70 (E : Eqs s u f) : f 70 = f 1 - f 66 := (S2 E).1
theorem r71 (E : Eqs s u f) : f 71 = sel (f 20 < f 70) (f 20) (f 69) := (S2 E).2.1
theorem r72 (E : Eqs s u f) : f 72 = (((10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.1
theorem r73 (E : Eqs s u f) : f 73 = (((-10) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S2 E).2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = f 73 - f 2 := (S2 E).2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = sel (f 20 < f 74) (f 20) (f 71) := (S2 E).2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = f 2 - f 72 := (S2 E).2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = sel (f 20 < f 76) (f 20) (f 75) := (S2 E).2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = f 73 - f 3 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = sel (f 20 < f 78) (f 20) (f 77) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = f 3 - f 72 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = sel (f 20 < f 80) (f 20) (f 79) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = (((1) : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 82 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r84 (E : Eqs s u f) : f 84 = sel (f 20 < f 83) (f 20) (f 81) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r85 (E : Eqs s u f) : f 85 = f 8 - f 61 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 20 < f 85) (f 20) (f 84) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r87 (E : Eqs s u f) : f 87 = (((1) : ℤ) : ℝ) / ((20 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 87 - f 9 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = sel (f 20 < f 88) (f 20) (f 86) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 9 - f 66 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = sel (f 20 < f 90) (f 20) (f 89) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = (((1) : ℤ) : ℝ) / ((100000 : ℕ) : ℝ) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 92 - f 10 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = sel (f 20 < f 93) (f 20) (f 91) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 95 = (((1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) ∧ f 96 = f 10 - f 95 ∧ f 97 = sel (f 20 < f 96) (f 20) (f 94) ∧ f 98 = f 95 - f 11 ∧ f 99 = sel (f 20 < f 98) (f 20) (f 97) ∧ f 100 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) ∧ f 101 = f 11 - f 100 ∧ f 102 = sel (f 20 < f 101) (f 20) (f 99) ∧ f 103 = -f 12 ∧ f 104 = sel (f 20 < f 103) (f 20) (f 102) ∧ f 105 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 106 = f 12 - f 105 ∧ f 107 = sel (f 20 < f 106) (f 20) (f 104) ∧ f 108 = sel (f 20 < f 24) (f 20) (f 107) ∧ f 109 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) ∧ f 110 = f 13 - f 109 ∧ f 111 = sel (f 20 < f 110) (f 20) (f 108) ∧ f 112 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 113 = f 112 - f 14 ∧ f 114 = sel (f 20 < f 113) (f 20) (f 111) ∧ f 115 = (((100000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 116 = f 14 - f 115 ∧ f 117 = sel (f 20 < f 116) (f 20) (f 114) ∧ f 118 = -f 15 ∧ f 119 = sel (f 20 < f 118) (f 20) (f 117) ∧ True := (k3 E).1
theorem r95 (E : Eqs s u f) : f 95 = (((1) : ℤ) : ℝ) / ((250 : ℕ) : ℝ) := (S3 E).1
theorem r96 (E : Eqs s u f) : f 96 = f 10 - f 95 := (S3 E).2.1
theorem r97 (E : Eqs s u f) : f 97 = sel (f 20 < f 96) (f 20) (f 94) := (S3 E).2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 95 - f 11 := (S3 E).2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 20 < f 98) (f 20) (f 97) := (S3 E).2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = (((1) : ℤ) : ℝ) / ((5 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 11 - f 100 := (S3 E).2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 20 < f 101) (f 20) (f 99) := (S3 E).2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = -f 12 := (S3 E).2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 20 < f 103) (f 20) (f 102) := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = f 12 - f 105 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = sel (f 20 < f 106) (f 20) (f 104) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 20 < f 24) (f 20) (f 107) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r109 (E : Eqs s u f) : f 109 = (((1) : ℤ) : ℝ) / ((200 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r110 (E : Eqs s u f) : f 110 = f 13 - f 109 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r111 (E : Eqs s u f) : f 111 = sel (f 20 < f 110) (f 20) (f 108) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r112 (E : Eqs s u f) : f 112 = (((1000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 112 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 20 < f 113) (f 20) (f 111) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = (((100000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = f 14 - f 115 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = sel (f 20 < f 116) (f 20) (f 114) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = -f 15 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = sel (f 20 < f 118) (f 20) (f 117) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 120 = f 15 - f 72 ∧ f 121 = sel (f 20 < f 120) (f 20) (f 119) ∧ f 122 = -f 16 ∧ f 123 = sel (f 20 < f 122) (f 20) (f 121) ∧ f 124 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 125 = f 16 - f 124 ∧ f 126 = sel (f 20 < f 125) (f 20) (f 123) ∧ f 127 = f 82 - f 17 ∧ f 128 = sel (f 20 < f 127) (f 20) (f 126) ∧ f 129 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) ∧ f 130 = f 17 - f 129 ∧ f 131 = sel (f 20 < f 130) (f 20) (f 128) ∧ f 132 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 133 = (((-200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 134 = f 133 - f 18 ∧ f 135 = sel (f 20 < f 134) (f 20) (f 131) ∧ f 136 = f 18 - f 132 ∧ f 137 = sel (f 20 < f 136) (f 20) (f 135) ∧ f 138 = f 59 - f 19 ∧ f 139 = sel (f 20 < f 138) (f 20) (f 137) ∧ f 140 = f 19 - f 58 ∧ f 141 = sel (f 20 < f 140) (f 20) (f 139) ∧ f 142 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) ∧ f 143 = f 11 * f 142 ∧ f 144 = f 35 - f 143 ∧ True := (k4 E).1
theorem r120 (E : Eqs s u f) : f 120 = f 15 - f 72 := (S4 E).1
theorem r121 (E : Eqs s u f) : f 121 = sel (f 20 < f 120) (f 20) (f 119) := (S4 E).2.1
theorem r122 (E : Eqs s u f) : f 122 = -f 16 := (S4 E).2.2.1
theorem r123 (E : Eqs s u f) : f 123 = sel (f 20 < f 122) (f 20) (f 121) := (S4 E).2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 16 - f 124 := (S4 E).2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 20 < f 125) (f 20) (f 123) := (S4 E).2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 82 - f 17 := (S4 E).2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 20 < f 127) (f 20) (f 126) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = (((1) : ℤ) : ℝ) / ((100 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = f 17 - f 129 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = sel (f 20 < f 130) (f 20) (f 128) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = (((200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = (((-200) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r134 (E : Eqs s u f) : f 134 = f 133 - f 18 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r135 (E : Eqs s u f) : f 135 = sel (f 20 < f 134) (f 20) (f 131) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r136 (E : Eqs s u f) : f 136 = f 18 - f 132 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r137 (E : Eqs s u f) : f 137 = sel (f 20 < f 136) (f 20) (f 135) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = f 59 - f 19 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = sel (f 20 < f 138) (f 20) (f 137) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = f 19 - f 58 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = sel (f 20 < f 140) (f 20) (f 139) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = (((1) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 11 * f 142 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = f 35 - f 143 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 145 = sel (f 20 < f 144) (f 20) (f 141) ∧ f 146 = f 17 * f 17 ∧ f 147 = f 14 * f 146 ∧ f 148 = f 10 * f 11 ∧ f 149 = f 33 * f 148 ∧ f 150 = f 8 * f 36 ∧ f 151 = (f 150)⁻¹ ∧ f 152 = f 149 * f 151 ∧ f 153 = f 57 + f 152 ∧ f 154 = f 147 * f 153 ∧ f 155 = f 154 - f 142 ∧ f 156 = sel (f 20 < f 155) (f 61) (f 20) ∧ f 157 = f 61 - f 156 ∧ f 158 = sel (f 20 < f 145) (f 157) (f 20) ∧ f 159 = f 15 * f 17 ∧ f 160 = f 159 - f 8 ∧ f 161 = sel (f 20 < f 160) (f 20) (f 158) ∧ f 162 = f 16 * f 17 ∧ f 163 = f 162 - f 9 ∧ f 164 = sel (f 20 < f 163) (f 20) (f 161) ∧ f 165 = |f 0| ∧ f 166 = |f 1| ∧ f 167 = f 165 + f 166 ∧ f 168 = |f 2| ∧ f 169 = f 167 + f 168 ∧ True := (k5 E).1
theorem r145 (E : Eqs s u f) : f 145 = sel (f 20 < f 144) (f 20) (f 141) := (S5 E).1
theorem r146 (E : Eqs s u f) : f 146 = f 17 * f 17 := (S5 E).2.1
theorem r147 (E : Eqs s u f) : f 147 = f 14 * f 146 := (S5 E).2.2.1
theorem r148 (E : Eqs s u f) : f 148 = f 10 * f 11 := (S5 E).2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 33 * f 148 := (S5 E).2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = f 8 * f 36 := (S5 E).2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = (f 150)⁻¹ := (S5 E).2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = f 149 * f 151 := (S5 E).2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 57 + f 152 := (S5 E).2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = f 147 * f 153 := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 154 - f 142 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = sel (f 20 < f 155) (f 61) (f 20) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 61 - f 156 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 20 < f 145) (f 157) (f 20) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r159 (E : Eqs s u f) : f 159 = f 15 * f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r160 (E : Eqs s u f) : f 160 = f 159 - f 8 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r161 (E : Eqs s u f) : f 161 = sel (f 20 < f 160) (f 20) (f 158) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r162 (E : Eqs s u f) : f 162 = f 16 * f 17 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 162 - f 9 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 20 < f 163) (f 20) (f 161) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = |f 0| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = |f 1| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = f 165 + f 166 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = |f 2| := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = f 167 + f 168 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 170 = |f 3| ∧ f 171 = f 169 + f 170 ∧ f 172 = |f 7| ∧ f 173 = f 171 + f 172 ∧ f 174 = |f 8| ∧ f 175 = f 173 + f 174 ∧ f 176 = |f 9| ∧ f 177 = f 175 + f 176 ∧ f 178 = |f 10| ∧ f 179 = f 177 + f 178 ∧ f 180 = |f 11| ∧ f 181 = f 179 + f 180 ∧ f 182 = |f 12| ∧ f 183 = f 181 + f 182 ∧ f 184 = |f 13| ∧ f 185 = f 183 + f 184 ∧ f 186 = |f 14| ∧ f 187 = f 185 + f 186 ∧ f 188 = |f 15| ∧ f 189 = f 187 + f 188 ∧ f 190 = |f 16| ∧ f 191 = f 189 + f 190 ∧ f 192 = |f 17| ∧ f 193 = f 191 + f 192 ∧ f 194 = |f 18| ∧ True := (k6 E).1
theorem r170 (E : Eqs s u f) : f 170 = |f 3| := (S6 E).1
theorem r171 (E : Eqs s u f) : f 171 = f 169 + f 170 := (S6 E).2.1
theorem r172 (E : Eqs s u f) : f 172 = |f 7| := (S6 E).2.2.1
theorem r173 (E : Eqs s u f) : f 173 = f 171 + f 172 := (S6 E).2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = |f 8| := (S6 E).2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 173 + f 174 := (S6 E).2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = |f 9| := (S6 E).2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = f 175 + f 176 := (S6 E).2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = |f 10| := (S6 E).2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = f 177 + f 178 := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = |f 11| := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = f 179 + f 180 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = |f 12| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = f 181 + f 182 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r184 (E : Eqs s u f) : f 184 = |f 13| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r185 (E : Eqs s u f) : f 185 = f 183 + f 184 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r186 (E : Eqs s u f) : f 186 = |f 14| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 185 + f 186 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = |f 15| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 187 + f 188 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = |f 16| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 189 + f 190 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = |f 17| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = f 191 + f 192 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = |f 18| := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 195 = f 193 + f 194 ∧ f 196 = |f 19| ∧ f 197 = f 195 + f 196 ∧ f 198 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 199 = f 198 - f 197 ∧ f 200 = sel (f 20 < f 199) (f 61) (f 20) ∧ f 201 = -f 7 ∧ f 202 = sel (f 20 < f 201) (f 20) (f 200) ∧ f 203 = sel (f 20 < f 7) (f 20) (f 202) ∧ f 204 = sel (f 20 < f 203) (f 164) (f 20) ∧ f 205 = sel (f 20 < f 204) (f 56) (f 0) ∧ f 206 = sel (f 20 < f 204) (f 54) (f 1) ∧ f 207 = f 3 * f 16 ∧ f 208 = f 29 - f 207 ∧ f 209 = f 19 + f 208 ∧ f 210 = f 17 * f 209 ∧ f 211 = f 57 * f 210 ∧ f 212 = f 3 + f 211 ∧ f 213 = f 17 * f 212 ∧ f 214 = f 2 + f 213 ∧ f 215 = sel (f 20 < f 204) (f 214) (f 2) ∧ f 216 = sel (f 20 < f 204) (f 212) (f 3) ∧ f 217 = sel (f 20 < f 204) (f 29) (f 4) ∧ f 218 = sel (f 20 < f 204) (f 47) (f 5) ∧ f 219 = f 10 * f 56 ∧ True := (k7 E).1
theorem r195 (E : Eqs s u f) : f 195 = f 193 + f 194 := (S7 E).1
theorem r196 (E : Eqs s u f) : f 196 = |f 19| := (S7 E).2.1
theorem r197 (E : Eqs s u f) : f 197 = f 195 + f 196 := (S7 E).2.2.1
theorem r198 (E : Eqs s u f) : f 198 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S7 E).2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 198 - f 197 := (S7 E).2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = sel (f 20 < f 199) (f 61) (f 20) := (S7 E).2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = -f 7 := (S7 E).2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 20 < f 201) (f 20) (f 200) := (S7 E).2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = sel (f 20 < f 7) (f 20) (f 202) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 20 < f 203) (f 164) (f 20) := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = sel (f 20 < f 204) (f 56) (f 0) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = sel (f 20 < f 204) (f 54) (f 1) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = f 3 * f 16 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 29 - f 207 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r209 (E : Eqs s u f) : f 209 = f 19 + f 208 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r210 (E : Eqs s u f) : f 210 = f 17 * f 209 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r211 (E : Eqs s u f) : f 211 = f 57 * f 210 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r212 (E : Eqs s u f) : f 212 = f 3 + f 211 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = f 17 * f 212 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 2 + f 213 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = sel (f 20 < f 204) (f 214) (f 2) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = sel (f 20 < f 204) (f 212) (f 3) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = sel (f 20 < f 204) (f 29) (f 4) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = sel (f 20 < f 204) (f 47) (f 5) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = f 10 * f 56 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 220 = f 219 - f 214 ∧ f 221 = f 220 - f 24 ∧ f 222 = sel (f 20 < f 221) (f 220) (f 24) ∧ f 223 = f 222 - f 13 ∧ f 224 = sel (f 20 < f 223) (f 13) (f 222) ∧ f 225 = sel (f 20 < f 204) (f 224) (f 6) ∧ f 226 = sel (f 20 < f 204) (f 20) (f 61) ∧ f 227 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) ∧ f 228 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) ∧ f 229 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) ∧ f 230 = (((1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) ∧ f 231 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) ∧ f 232 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 233 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) ∧ True := a8 E
theorem r220 (E : Eqs s u f) : f 220 = f 219 - f 214 := (S8 E).1
theorem r221 (E : Eqs s u f) : f 221 = f 220 - f 24 := (S8 E).2.1
theorem r222 (E : Eqs s u f) : f 222 = sel (f 20 < f 221) (f 220) (f 24) := (S8 E).2.2.1
theorem r223 (E : Eqs s u f) : f 223 = f 222 - f 13 := (S8 E).2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = sel (f 20 < f 223) (f 13) (f 222) := (S8 E).2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = sel (f 20 < f 204) (f 224) (f 6) := (S8 E).2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = sel (f 20 < f 204) (f 20) (f 61) := (S8 E).2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = (((4722366482869645) : ℤ) : ℝ) / ((4722366482869645213696 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = (((3602879701896397) : ℤ) : ℝ) / ((72057594037927936 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = (((5902958103587057) : ℤ) : ℝ) / ((590295810358705651712 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = (((1152921504606847) : ℤ) : ℝ) / ((288230376151711744 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = (((3602879701896397) : ℤ) : ℝ) / ((18014398509481984 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = (((5764607523034235) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = (((5764607523034235) : ℤ) : ℝ) / ((576460752303423488 : ℕ) : ℝ) := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (s 6) := E.state 6 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (s 7) := E.state 7 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (u 0) := E.input 0 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (u 1) := E.input 1 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (u 2) := E.input 2 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (u 3) := E.input 3 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (u 4) := E.input 4 (by decide)
theorem l13 (E : Eqs s u f) : f 13 = (u 5) := E.input 5 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (u 6) := E.input 6 (by decide)
theorem l15 (E : Eqs s u f) : f 15 = (u 7) := E.input 7 (by decide)
theorem l16 (E : Eqs s u f) : f 16 = (u 8) := E.input 8 (by decide)
theorem l17 (E : Eqs s u f) : f 17 = (u 9) := E.input 9 (by decide)
theorem l18 (E : Eqs s u f) : f 18 = (u 10) := E.input 10 (by decide)
theorem l19 (E : Eqs s u f) : f 19 = (u 11) := E.input 11 (by decide)
theorem n20 (E : Eqs s u f) : f 20 = (0:ℝ) := lit_of (r20 E) (by norm_num)
theorem n58 (E : Eqs s u f) : f 58 = (10000:ℝ) := lit_of (r58 E) (by norm_num)
theorem n59 (E : Eqs s u f) : f 59 = (-10000:ℝ) := lit_of (r59 E) (by norm_num)
theorem n61 (E : Eqs s u f) : f 61 = (1:ℝ) := lit_of (r61 E) (by norm_num)
theorem n66 (E : Eqs s u f) : f 66 = (500:ℝ) := lit_of (r66 E) (by norm_num)
theorem n67 (E : Eqs s u f) : f 67 = (-500:ℝ) := lit_of (r67 E) (by norm_num)
theorem n72 (E : Eqs s u f) : f 72 = (10:ℝ) := lit_of (r72 E) (by norm_num)
theorem n73 (E : Eqs s u f) : f 73 = (-10:ℝ) := lit_of (r73 E) (by norm_num)
theorem n82 (E : Eqs s u f) : f 82 = (1/1000000:ℝ) := lit_of (r82 E) (by norm_num)
theorem n87 (E : Eqs s u f) : f 87 = (1/20:ℝ) := lit_of (r87 E) (by norm_num)
theorem n92 (E : Eqs s u f) : f 92 = (1/100000:ℝ) := lit_of (r92 E) (by norm_num)
theorem n95 (E : Eqs s u f) : f 95 = (1/250:ℝ) := lit_of (r95 E) (by norm_num)
theorem n100 (E : Eqs s u f) : f 100 = (1/5:ℝ) := lit_of (r100 E) (by norm_num)
theorem n105 (E : Eqs s u f) : f 105 = (1/2:ℝ) := lit_of (r105 E) (by norm_num)
theorem n109 (E : Eqs s u f) : f 109 = (1/200:ℝ) := lit_of (r109 E) (by norm_num)
theorem n112 (E : Eqs s u f) : f 112 = (1000:ℝ) := lit_of (r112 E) (by norm_num)
theorem n115 (E : Eqs s u f) : f 115 = (100000000:ℝ) := lit_of (r115 E) (by norm_num)
theorem n124 (E : Eqs s u f) : f 124 = (5000:ℝ) := lit_of (r124 E) (by norm_num)
theorem n129 (E : Eqs s u f) : f 129 = (1/100:ℝ) := lit_of (r129 E) (by norm_num)
theorem n132 (E : Eqs s u f) : f 132 = (200:ℝ) := lit_of (r132 E) (by norm_num)
theorem n133 (E : Eqs s u f) : f 133 = (-200:ℝ) := lit_of (r133 E) (by norm_num)
theorem n142 (E : Eqs s u f) : f 142 = (1/4:ℝ) := lit_of (r142 E) (by norm_num)
theorem n198 (E : Eqs s u f) : f 198 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r198 E) (by norm_num)
theorem n227 (E : Eqs s u f) : f 227 = (4722366482869645/4722366482869645213696:ℝ) := lit_of (r227 E) (by norm_num)
theorem n228 (E : Eqs s u f) : f 228 = (3602879701896397/72057594037927936:ℝ) := lit_of (r228 E) (by norm_num)
theorem n229 (E : Eqs s u f) : f 229 = (5902958103587057/590295810358705651712:ℝ) := lit_of (r229 E) (by norm_num)
theorem n230 (E : Eqs s u f) : f 230 = (1152921504606847/288230376151711744:ℝ) := lit_of (r230 E) (by norm_num)
theorem n231 (E : Eqs s u f) : f 231 = (3602879701896397/18014398509481984:ℝ) := lit_of (r231 E) (by norm_num)
theorem n232 (E : Eqs s u f) : f 232 = (5764607523034235/1152921504606846976:ℝ) := lit_of (r232 E) (by norm_num)
theorem n233 (E : Eqs s u f) : f 233 = (5764607523034235/576460752303423488:ℝ) := lit_of (r233 E) (by norm_num)
def P62 (f : ℕ → ℝ) : Prop := (f 20 < f 60)
theorem b62 (E : Eqs s u f) : Says (f 62) (P62 f) := says_if (r62 E) (n61 E) (n20 E) Iff.rfl
def P63 (f : ℕ → ℝ) : Prop := ¬P62 f
theorem b63 (E : Eqs s u f) : Says (f 63) (P63 f) := says_not (r63 E) (n61 E) (b62 E)
def P65 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 64) ∧ P63 f
theorem b65 (E : Eqs s u f) : Says (f 65) (P65 f) := says_and_not (r65 E) Iff.rfl (n20 E) (b63 E)
def P69 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 68) ∧ P65 f
theorem b69 (E : Eqs s u f) : Says (f 69) (P69 f) := says_and_not (r69 E) Iff.rfl (n20 E) (b65 E)
def P71 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 70) ∧ P69 f
theorem b71 (E : Eqs s u f) : Says (f 71) (P71 f) := says_and_not (r71 E) Iff.rfl (n20 E) (b69 E)
def P75 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 74) ∧ P71 f
theorem b75 (E : Eqs s u f) : Says (f 75) (P75 f) := says_and_not (r75 E) Iff.rfl (n20 E) (b71 E)
def P77 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 76) ∧ P75 f
theorem b77 (E : Eqs s u f) : Says (f 77) (P77 f) := says_and_not (r77 E) Iff.rfl (n20 E) (b75 E)
def P79 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 78) ∧ P77 f
theorem b79 (E : Eqs s u f) : Says (f 79) (P79 f) := says_and_not (r79 E) Iff.rfl (n20 E) (b77 E)
def P81 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 80) ∧ P79 f
theorem b81 (E : Eqs s u f) : Says (f 81) (P81 f) := says_and_not (r81 E) Iff.rfl (n20 E) (b79 E)
def P84 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 83) ∧ P81 f
theorem b84 (E : Eqs s u f) : Says (f 84) (P84 f) := says_and_not (r84 E) Iff.rfl (n20 E) (b81 E)
def P86 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 85) ∧ P84 f
theorem b86 (E : Eqs s u f) : Says (f 86) (P86 f) := says_and_not (r86 E) Iff.rfl (n20 E) (b84 E)
def P89 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 88) ∧ P86 f
theorem b89 (E : Eqs s u f) : Says (f 89) (P89 f) := says_and_not (r89 E) Iff.rfl (n20 E) (b86 E)
def P91 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 90) ∧ P89 f
theorem b91 (E : Eqs s u f) : Says (f 91) (P91 f) := says_and_not (r91 E) Iff.rfl (n20 E) (b89 E)
def P94 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 93) ∧ P91 f
theorem b94 (E : Eqs s u f) : Says (f 94) (P94 f) := says_and_not (r94 E) Iff.rfl (n20 E) (b91 E)
def P97 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 96) ∧ P94 f
theorem b97 (E : Eqs s u f) : Says (f 97) (P97 f) := says_and_not (r97 E) Iff.rfl (n20 E) (b94 E)
def P99 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 98) ∧ P97 f
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_and_not (r99 E) Iff.rfl (n20 E) (b97 E)
def P102 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 101) ∧ P99 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and_not (r102 E) Iff.rfl (n20 E) (b99 E)
def P104 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 103) ∧ P102 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and_not (r104 E) Iff.rfl (n20 E) (b102 E)
def P107 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 106) ∧ P104 f
theorem b107 (E : Eqs s u f) : Says (f 107) (P107 f) := says_and_not (r107 E) Iff.rfl (n20 E) (b104 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 24) ∧ P107 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n20 E) (b107 E)
def P111 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 110) ∧ P108 f
theorem b111 (E : Eqs s u f) : Says (f 111) (P111 f) := says_and_not (r111 E) Iff.rfl (n20 E) (b108 E)
def P114 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 113) ∧ P111 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and_not (r114 E) Iff.rfl (n20 E) (b111 E)
def P117 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 116) ∧ P114 f
theorem b117 (E : Eqs s u f) : Says (f 117) (P117 f) := says_and_not (r117 E) Iff.rfl (n20 E) (b114 E)
def P119 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 118) ∧ P117 f
theorem b119 (E : Eqs s u f) : Says (f 119) (P119 f) := says_and_not (r119 E) Iff.rfl (n20 E) (b117 E)
def P121 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 120) ∧ P119 f
theorem b121 (E : Eqs s u f) : Says (f 121) (P121 f) := says_and_not (r121 E) Iff.rfl (n20 E) (b119 E)
def P123 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 122) ∧ P121 f
theorem b123 (E : Eqs s u f) : Says (f 123) (P123 f) := says_and_not (r123 E) Iff.rfl (n20 E) (b121 E)
def P126 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 125) ∧ P123 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and_not (r126 E) Iff.rfl (n20 E) (b123 E)
def P128 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 127) ∧ P126 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_and_not (r128 E) Iff.rfl (n20 E) (b126 E)
def P131 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 130) ∧ P128 f
theorem b131 (E : Eqs s u f) : Says (f 131) (P131 f) := says_and_not (r131 E) Iff.rfl (n20 E) (b128 E)
def P135 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 134) ∧ P131 f
theorem b135 (E : Eqs s u f) : Says (f 135) (P135 f) := says_and_not (r135 E) Iff.rfl (n20 E) (b131 E)
def P137 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 136) ∧ P135 f
theorem b137 (E : Eqs s u f) : Says (f 137) (P137 f) := says_and_not (r137 E) Iff.rfl (n20 E) (b135 E)
def P139 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 138) ∧ P137 f
theorem b139 (E : Eqs s u f) : Says (f 139) (P139 f) := says_and_not (r139 E) Iff.rfl (n20 E) (b137 E)
def P141 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 140) ∧ P139 f
theorem b141 (E : Eqs s u f) : Says (f 141) (P141 f) := says_and_not (r141 E) Iff.rfl (n20 E) (b139 E)
def P145 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 144) ∧ P141 f
theorem b145 (E : Eqs s u f) : Says (f 145) (P145 f) := says_and_not (r145 E) Iff.rfl (n20 E) (b141 E)
def P156 (f : ℕ → ℝ) : Prop := (f 20 < f 155)
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_if (r156 E) (n61 E) (n20 E) Iff.rfl
def P157 (f : ℕ → ℝ) : Prop := ¬P156 f
theorem b157 (E : Eqs s u f) : Says (f 157) (P157 f) := says_not (r157 E) (n61 E) (b156 E)
def P158 (f : ℕ → ℝ) : Prop := P145 f ∧ P157 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_and (r158 E) ((gt_zero (n20 E) rfl).trans (says_pos (b145 E))) (b157 E) (n20 E)
def P161 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 160) ∧ P158 f
theorem b161 (E : Eqs s u f) : Says (f 161) (P161 f) := says_and_not (r161 E) Iff.rfl (n20 E) (b158 E)
def P164 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 163) ∧ P161 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and_not (r164 E) Iff.rfl (n20 E) (b161 E)
def P200 (f : ℕ → ℝ) : Prop := (f 20 < f 199)
theorem b200 (E : Eqs s u f) : Says (f 200) (P200 f) := says_if (r200 E) (n61 E) (n20 E) Iff.rfl
def P202 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 201) ∧ P200 f
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_and_not (r202 E) Iff.rfl (n20 E) (b200 E)
def P203 (f : ℕ → ℝ) : Prop := ¬(f 20 < f 7) ∧ P202 f
theorem b203 (E : Eqs s u f) : Says (f 203) (P203 f) := says_and_not (r203 E) Iff.rfl (n20 E) (b202 E)
def P204 (f : ℕ → ℝ) : Prop := P203 f ∧ P164 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_and (r204 E) ((gt_zero (n20 E) rfl).trans (says_pos (b203 E))) (b164 E) (n20 E)
def P226 (f : ℕ → ℝ) : Prop := ¬P204 f
theorem b226 (E : Eqs s u f) : Says (f 226) (P226 f) := says_unless (r226 E) (n20 E) (n61 E) ((gt_zero (n20 E) rfl).trans (says_pos (b204 E)))
theorem g0 (E : Eqs s u f) : ¬(f 20 < f 60) ↔ ((-10000:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r60 E) (n59 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 20 < f 64) ↔ ((s 0) ≤ (10000:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r64 E) (l0 E) (n58 E))))
theorem g2 (E : Eqs s u f) : ¬(f 20 < f 68) ↔ ((-500:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r68 E) (n67 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 20 < f 70) ↔ ((s 1) ≤ (500:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r70 E) (l1 E) (n66 E))))
theorem g4 (E : Eqs s u f) : ¬(f 20 < f 74) ↔ ((-10:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r74 E) (n73 E) (l2 E))))
theorem g5 (E : Eqs s u f) : ¬(f 20 < f 76) ↔ ((s 2) ≤ (10:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r76 E) (l2 E) (n72 E))))
theorem g6 (E : Eqs s u f) : ¬(f 20 < f 78) ↔ ((-10:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r78 E) (n73 E) (l3 E))))
theorem g7 (E : Eqs s u f) : ¬(f 20 < f 80) ↔ ((s 3) ≤ (10:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r80 E) (l3 E) (n72 E))))
theorem g8 (E : Eqs s u f) : ¬(f 20 < f 83) ↔ ((1/1000000:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r83 E) (n82 E) (l8 E))))
theorem g9 (E : Eqs s u f) : ¬(f 20 < f 85) ↔ ((u 0) ≤ (1:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r85 E) (l8 E) (n61 E))))
theorem g10 (E : Eqs s u f) : ¬(f 20 < f 88) ↔ ((1/20:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r88 E) (n87 E) (l9 E))))
theorem g11 (E : Eqs s u f) : ¬(f 20 < f 90) ↔ ((u 1) ≤ (500:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r90 E) (l9 E) (n66 E))))
theorem g12 (E : Eqs s u f) : ¬(f 20 < f 93) ↔ ((1/100000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r93 E) (n92 E) (l10 E))))
theorem g13 (E : Eqs s u f) : ¬(f 20 < f 96) ↔ ((u 2) ≤ (1/250:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r96 E) (l10 E) (n95 E))))
theorem g14 (E : Eqs s u f) : ¬(f 20 < f 98) ↔ ((1/250:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r98 E) (n95 E) (l11 E))))
theorem g15 (E : Eqs s u f) : ¬(f 20 < f 101) ↔ ((u 3) ≤ (1/5:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r101 E) (l11 E) (n100 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g16 (E : Eqs s u f) : ¬(f 20 < f 103) ↔ ((0:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((neg_of (r103 E) (l12 E)).trans (e0 (u 4)))))
theorem g17 (E : Eqs s u f) : ¬(f 20 < f 106) ↔ ((u 4) ≤ (1/2:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r106 E) (l12 E) (n105 E))))
noncomputable def p24 (s u : ℕ → ℝ) : ℝ := (-(u 5))
theorem t24 (E : Eqs s u f) : f 24 = (p24 s u) := (neg_of (r24 E) (l13 E))
theorem g18 (E : Eqs s u f) : ¬(f 20 < f 24) ↔ ((0:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((t24 E).trans (e0 (u 5)))))
theorem g19 (E : Eqs s u f) : ¬(f 20 < f 110) ↔ ((u 5) ≤ (1/200:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r110 E) (l13 E) (n109 E))))
theorem g20 (E : Eqs s u f) : ¬(f 20 < f 113) ↔ ((1000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r113 E) (n112 E) (l14 E))))
theorem g21 (E : Eqs s u f) : ¬(f 20 < f 116) ↔ ((u 6) ≤ (100000000:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r116 E) (l14 E) (n115 E))))
theorem g22 (E : Eqs s u f) : ¬(f 20 < f 118) ↔ ((0:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((neg_of (r118 E) (l15 E)).trans (e0 (u 7)))))
theorem g23 (E : Eqs s u f) : ¬(f 20 < f 120) ↔ ((u 7) ≤ (10:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r120 E) (l15 E) (n72 E))))
theorem g24 (E : Eqs s u f) : ¬(f 20 < f 122) ↔ ((0:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((neg_of (r122 E) (l16 E)).trans (e0 (u 8)))))
theorem g25 (E : Eqs s u f) : ¬(f 20 < f 125) ↔ ((u 8) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r125 E) (l16 E) (n124 E))))
theorem g26 (E : Eqs s u f) : ¬(f 20 < f 127) ↔ ((1/1000000:ℝ) ≤ (u 9)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r127 E) (n82 E) (l17 E))))
theorem g27 (E : Eqs s u f) : ¬(f 20 < f 130) ↔ ((u 9) ≤ (1/100:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r130 E) (l17 E) (n129 E))))
theorem g28 (E : Eqs s u f) : ¬(f 20 < f 134) ↔ ((-200:ℝ) ≤ (u 10)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r134 E) (n133 E) (l18 E))))
theorem g29 (E : Eqs s u f) : ¬(f 20 < f 136) ↔ ((u 10) ≤ (200:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r136 E) (l18 E) (n132 E))))
theorem g30 (E : Eqs s u f) : ¬(f 20 < f 138) ↔ ((-10000:ℝ) ≤ (u 11)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r138 E) (n59 E) (l19 E))))
theorem g31 (E : Eqs s u f) : ¬(f 20 < f 140) ↔ ((u 11) ≤ (10000:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff (sub_of (r140 E) (l19 E) (n58 E))))
theorem g32 (E : Eqs s u f) : ¬(f 20 < f 201) ↔ ((0:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((neg_of (r201 E) (l7 E)).trans (e0 (s 7)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g33 (E : Eqs s u f) : ¬(f 20 < f 7) ↔ ((s 7) ≤ (0:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((l7 E).trans (e1 (s 7)))))
noncomputable def p35 (s u : ℕ → ℝ) : ℝ := ((u 2) * (u 4))
theorem t35 (E : Eqs s u f) : f 35 = (p35 s u) := (mul_of (r35 E) (l10 E) (l12 E))
theorem e2 (x0 x1 x2 : ℝ) : ((x0 * x1) - (x2 * (1/4:ℝ))) = ((x1 * x0) - ((1/4:ℝ) * x2)) := by field_identity
theorem g34 (E : Eqs s u f) : ¬(f 20 < f 144) ↔ (((u 4) * (u 2)) ≤ ((1/4:ℝ) * (u 3))) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((sub_of (r144 E) (t35 E) (mul_of (r143 E) (l11 E) (n142 E))).trans (e2 (u 2) (u 4) (u 3)))))
noncomputable def p57 (s u : ℕ → ℝ) : ℝ := ((u 1)⁻¹)
theorem t57 (E : Eqs s u f) : f 57 = (p57 s u) := (rcp_of (r57 E) (l9 E))
noncomputable def p32 (s u : ℕ → ℝ) : ℝ := ((u 3) * (u 4))
theorem t32 (E : Eqs s u f) : f 32 = (p32 s u) := (mul_of (r32 E) (l11 E) (l12 E))
noncomputable def p33 (s u : ℕ → ℝ) : ℝ := ((u 2) + (p32 s u))
theorem t33 (E : Eqs s u f) : f 33 = (p33 s u) := (add_of (r33 E) (l10 E) (t32 E))
noncomputable def p36 (s u : ℕ → ℝ) : ℝ := ((u 3) - (p35 s u))
theorem t36 (E : Eqs s u f) : f 36 = (p36 s u) := (sub_of (r36 E) (l11 E) (t35 E))
theorem e3 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : (((x0 * (x1 * x1)) * ((x2⁻¹) + (((x3 + (x4 * x5)) * (x3 * x4)) * ((x6 * (x4 - (x3 * x5)))⁻¹)))) - (1/4:ℝ)) = ((((x1 ^ 2) * x0) * (((1:ℝ) / x2) + (((x3 * x4) * (x3 + (x5 * x4))) / (x6 * (x4 - (x5 * x3)))))) - (1/4:ℝ)) := by field_identity
theorem g35 (E : Eqs s u f) : ¬(f 20 < f 155) ↔ (((((u 9) ^ 2) * (u 6)) * (((1:ℝ) / (u 1)) + ((((u 2) * (u 3)) * ((u 2) + ((u 4) * (u 3)))) / ((u 0) * ((u 3) - ((u 4) * (u 2))))))) ≤ (1/4:ℝ)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((sub_of (r155 E) (mul_of (r154 E) (mul_of (r147 E) (l14 E) (mul_of (r146 E) (l17 E) (l17 E))) (add_of (r153 E) (t57 E) (mul_of (r152 E) (mul_of (r149 E) (t33 E) (mul_of (r148 E) (l10 E) (l11 E))) (rcp_of (r151 E) (mul_of (r150 E) (l8 E) (t36 E)))))) (n142 E)).trans (e3 (u 6) (u 9) (u 1) (u 2) (u 3) (u 4) (u 0)))))
theorem e4 (x0 x1 x2 : ℝ) : ((x0 * x1) - x2) = ((x1 * x0) - x2) := by field_identity
theorem g36 (E : Eqs s u f) : ¬(f 20 < f 160) ↔ (((u 9) * (u 7)) ≤ (u 0)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((sub_of (r160 E) (mul_of (r159 E) (l15 E) (l17 E)) (l8 E)).trans (e4 (u 7) (u 9) (u 0)))))
theorem g37 (E : Eqs s u f) : ¬(f 20 < f 163) ↔ (((u 9) * (u 8)) ≤ (u 1)) := ((not_congr (gt_zero (n20 E) rfl)).trans (le_iff ((sub_of (r163 E) (mul_of (r162 E) (l16 E) (l17 E)) (l9 E)).trans (e4 (u 8) (u 9) (u 1)))))
theorem m165 (E : Eqs s u f) (h : Valid s u) : f 165 ≤ (10000:ℝ) := abs_le_of (r165 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m166 (E : Eqs s u f) (h : Valid s u) : f 166 ≤ (500:ℝ) := abs_le_of (r166 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m167 (E : Eqs s u f) (h : Valid s u) : f 167 ≤ (10500:ℝ) := add_bound (r167 E) (m165 E h) (m166 E h) (by norm_num)
theorem m168 (E : Eqs s u f) (h : Valid s u) : f 168 ≤ (10:ℝ) := abs_le_of (r168 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m169 (E : Eqs s u f) (h : Valid s u) : f 169 ≤ (10510:ℝ) := add_bound (r169 E) (m167 E h) (m168 E h) (by norm_num)
theorem m170 (E : Eqs s u f) (h : Valid s u) : f 170 ≤ (10:ℝ) := abs_le_of (r170 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m171 (E : Eqs s u f) (h : Valid s u) : f 171 ≤ (10520:ℝ) := add_bound (r171 E) (m169 E h) (m170 E h) (by norm_num)
theorem m172 (E : Eqs s u f) (h : Valid s u) : f 172 ≤ (0:ℝ) := abs_le_of (r172 E) (l7 E) h.2.1 h.2.2.1 (by norm_num) (by norm_num)
theorem m173 (E : Eqs s u f) (h : Valid s u) : f 173 ≤ (10520:ℝ) := add_bound (r173 E) (m171 E h) (m172 E h) (by norm_num)
theorem m174 (E : Eqs s u f) (h : Valid s u) : f 174 ≤ (1:ℝ) := abs_le_of (r174 E) (l8 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m175 (E : Eqs s u f) (h : Valid s u) : f 175 ≤ (10521:ℝ) := add_bound (r175 E) (m173 E h) (m174 E h) (by norm_num)
theorem m176 (E : Eqs s u f) (h : Valid s u) : f 176 ≤ (500:ℝ) := abs_le_of (r176 E) (l9 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m177 (E : Eqs s u f) (h : Valid s u) : f 177 ≤ (11021:ℝ) := add_bound (r177 E) (m175 E h) (m176 E h) (by norm_num)
theorem m178 (E : Eqs s u f) (h : Valid s u) : f 178 ≤ (1/250:ℝ) := abs_le_of (r178 E) (l10 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m179 (E : Eqs s u f) (h : Valid s u) : f 179 ≤ (2755251/250:ℝ) := add_bound (r179 E) (m177 E h) (m178 E h) (by norm_num)
theorem m180 (E : Eqs s u f) (h : Valid s u) : f 180 ≤ (1/5:ℝ) := abs_le_of (r180 E) (l11 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m181 (E : Eqs s u f) (h : Valid s u) : f 181 ≤ (2755301/250:ℝ) := add_bound (r181 E) (m179 E h) (m180 E h) (by norm_num)
theorem m182 (E : Eqs s u f) (h : Valid s u) : f 182 ≤ (1/2:ℝ) := abs_le_of (r182 E) (l12 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m183 (E : Eqs s u f) (h : Valid s u) : f 183 ≤ (1377713/125:ℝ) := add_bound (r183 E) (m181 E h) (m182 E h) (by norm_num)
theorem m184 (E : Eqs s u f) (h : Valid s u) : f 184 ≤ (1/200:ℝ) := abs_le_of (r184 E) (l13 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m185 (E : Eqs s u f) (h : Valid s u) : f 185 ≤ (11021709/1000:ℝ) := add_bound (r185 E) (m183 E h) (m184 E h) (by norm_num)
theorem m186 (E : Eqs s u f) (h : Valid s u) : f 186 ≤ (100000000:ℝ) := abs_le_of (r186 E) (l14 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m187 (E : Eqs s u f) (h : Valid s u) : f 187 ≤ (100011021709/1000:ℝ) := add_bound (r187 E) (m185 E h) (m186 E h) (by norm_num)
theorem m188 (E : Eqs s u f) (h : Valid s u) : f 188 ≤ (10:ℝ) := abs_le_of (r188 E) (l15 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m189 (E : Eqs s u f) (h : Valid s u) : f 189 ≤ (100011031709/1000:ℝ) := add_bound (r189 E) (m187 E h) (m188 E h) (by norm_num)
theorem m190 (E : Eqs s u f) (h : Valid s u) : f 190 ≤ (5000:ℝ) := abs_le_of (r190 E) (l16 E) h.1.2.2.2.1 h.1.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m191 (E : Eqs s u f) (h : Valid s u) : f 191 ≤ (100016031709/1000:ℝ) := add_bound (r191 E) (m189 E h) (m190 E h) (by norm_num)
theorem m192 (E : Eqs s u f) (h : Valid s u) : f 192 ≤ (1/100:ℝ) := abs_le_of (r192 E) (l17 E) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m193 (E : Eqs s u f) (h : Valid s u) : f 193 ≤ (100016031719/1000:ℝ) := add_bound (r193 E) (m191 E h) (m192 E h) (by norm_num)
theorem m194 (E : Eqs s u f) (h : Valid s u) : f 194 ≤ (200:ℝ) := abs_le_of (r194 E) (l18 E) h.1.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m195 (E : Eqs s u f) (h : Valid s u) : f 195 ≤ (100016231719/1000:ℝ) := add_bound (r195 E) (m193 E h) (m194 E h) (by norm_num)
theorem m196 (E : Eqs s u f) (h : Valid s u) : f 196 ≤ (10000:ℝ) := abs_le_of (r196 E) (l19 E) h.1.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m197 (E : Eqs s u f) (h : Valid s u) : f 197 ≤ (100026231719/1000:ℝ) := add_bound (r197 E) (m195 E h) (m196 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P204 f) : Valid s u := by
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
  have q12 := q10.1
  have q13 := q10.2
  have q14 := q13.1
  have q15 := q13.2
  have q16 := q15.1
  have q17 := q15.2
  have q18 := q17.1
  have q19 := q17.2
  have q20 := q19.1
  have q21 := q19.2
  have q22 := q21.1
  have q23 := q21.2
  have q24 := q23.1
  have q25 := q23.2
  have q26 := q25.1
  have q27 := q25.2
  have q28 := q27.1
  have q29 := q27.2
  have q30 := q29.1
  have q31 := q29.2
  have q32 := q31.1
  have q33 := q31.2
  have q34 := q33.1
  have q35 := q33.2
  have q36 := q35.1
  have q37 := q35.2
  have q38 := q37.1
  have q39 := q37.2
  have q40 := q39.1
  have q41 := q39.2
  have q42 := q41.1
  have q43 := q41.2
  have q44 := q43.1
  have q45 := q43.2
  have q46 := q45.1
  have q47 := q45.2
  have q48 := q47.1
  have q49 := q47.2
  have q50 := q49.1
  have q51 := q49.2
  have q52 := q51.1
  have q53 := q51.2
  have q54 := q53.1
  have q55 := q53.2
  have q56 := q55.1
  have q57 := q55.2
  have q58 := q57.1
  have q59 := q57.2
  have q60 := q59.1
  have q61 := q59.2
  have q62 := q61.1
  have q63 := q61.2
  have q64 := q63.1
  have q65 := q63.2
  have q66 := q65.1
  have q67 := q65.2
  have q68 := q67.1
  have q69 := q67.2
  have q70 := q69.1
  have q71 := q69.2
  have q72 := q71.1
  have q73 := q71.2
  have q74 := q73.1
  have q75 := q73.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q75) (And.intro ((g1 E).1 q74) (And.intro ((g2 E).1 q72) (And.intro ((g3 E).1 q70) (And.intro ((g4 E).1 q68) (And.intro ((g5 E).1 q66) (And.intro ((g6 E).1 q64) ((g7 E).1 q62)))))))) (And.intro (And.intro ((g8 E).1 q60) (And.intro ((g9 E).1 q58) (And.intro ((g10 E).1 q56) (And.intro ((g11 E).1 q54) (And.intro ((g12 E).1 q52) (And.intro ((g13 E).1 q50) (And.intro ((g14 E).1 q48) ((g15 E).1 q46)))))))) (And.intro (And.intro ((g16 E).1 q44) (And.intro ((g17 E).1 q42) (And.intro ((g18 E).1 q40) (And.intro ((g19 E).1 q38) (And.intro ((g20 E).1 q36) (And.intro ((g21 E).1 q34) (And.intro ((g22 E).1 q32) ((g23 E).1 q30)))))))) (And.intro ((g24 E).1 q28) (And.intro ((g25 E).1 q26) (And.intro ((g26 E).1 q24) (And.intro ((g27 E).1 q22) (And.intro ((g28 E).1 q20) (And.intro ((g29 E).1 q18) (And.intro ((g30 E).1 q16) ((g31 E).1 q14))))))))))) (And.intro ((g32 E).1 q4) (And.intro ((g33 E).1 q2) (And.intro ((g34 E).1 q12) (And.intro ((g35 E).1 q11) (And.intro ((g36 E).1 q8) ((g37 E).1 q6)))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P204 f := by
  have v65 : P65 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v69 : P69 f := And.intro ((g2 E).2 h.1.1.2.2.1) v65
  have v71 : P71 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v69
  have v75 : P75 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v71
  have v77 : P77 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v75
  have v79 : P79 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v77
  have v81 : P81 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v79
  have v84 : P84 f := And.intro ((g8 E).2 h.1.2.1.1) v81
  have v86 : P86 f := And.intro ((g9 E).2 h.1.2.1.2.1) v84
  have v89 : P89 f := And.intro ((g10 E).2 h.1.2.1.2.2.1) v86
  have v91 : P91 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) v89
  have v94 : P94 f := And.intro ((g12 E).2 h.1.2.1.2.2.2.2.1) v91
  have v97 : P97 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) v94
  have v99 : P99 f := And.intro ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1) v97
  have v102 : P102 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) v99
  have v104 : P104 f := And.intro ((g16 E).2 h.1.2.2.1.1) v102
  have v107 : P107 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) v104
  have v108 : P108 f := And.intro ((g18 E).2 h.1.2.2.1.2.2.1) v107
  have v111 : P111 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) v108
  have v114 : P114 f := And.intro ((g20 E).2 h.1.2.2.1.2.2.2.2.1) v111
  have v117 : P117 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) v114
  have v119 : P119 f := And.intro ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1) v117
  have v121 : P121 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) v119
  have v123 : P123 f := And.intro ((g24 E).2 h.1.2.2.2.1) v121
  have v126 : P126 f := And.intro ((g25 E).2 h.1.2.2.2.2.1) v123
  have v128 : P128 f := And.intro ((g26 E).2 h.1.2.2.2.2.2.1) v126
  have v131 : P131 f := And.intro ((g27 E).2 h.1.2.2.2.2.2.2.1) v128
  have v135 : P135 f := And.intro ((g28 E).2 h.1.2.2.2.2.2.2.2.1) v131
  have v137 : P137 f := And.intro ((g29 E).2 h.1.2.2.2.2.2.2.2.2.1) v135
  have v139 : P139 f := And.intro ((g30 E).2 h.1.2.2.2.2.2.2.2.2.2.1) v137
  have v141 : P141 f := And.intro ((g31 E).2 h.1.2.2.2.2.2.2.2.2.2.2) v139
  have v145 : P145 f := And.intro ((g34 E).2 h.2.2.2.1) v141
  have v158 : P158 f := And.intro v145 ((g35 E).2 h.2.2.2.2.1)
  have v161 : P161 f := And.intro ((g36 E).2 h.2.2.2.2.2.1) v158
  have v164 : P164 f := And.intro ((g37 E).2 h.2.2.2.2.2.2) v161
  have v202 : P202 f := And.intro ((g32 E).2 h.2.1) ((gt_zero (n20 E) rfl).2 (fits (r199 E) (n198 E) (m197 E h) (by norm_num)))
  have v203 : P203 f := And.intro ((g33 E).2 h.2.2.1) v202
  have v204 : P204 f := And.intro v203 v164
  exact v204
theorem valid (E : Eqs s u f) : f 20 < f 204 ↔ Valid s u :=
  ((gt_zero (n20 E) rfl).trans (says_pos (b204 E))).trans ⟨back E, forth E⟩
theorem t22 (E : Eqs s u f) : f 22 = (c0 s u) := ((sub_of (r22 E) (mul_of (r21 E) (l0 E) (l10 E)) (l2 E)).trans (e4 (s 0) (u 2) (s 2)))
noncomputable def p23 (s u : ℕ → ℝ) : ℝ := ((c0 s u) - (u 5))
theorem t23 (E : Eqs s u f) : f 23 = (p23 s u) := (sub_of (r23 E) (t22 E) (l13 E))
theorem e5 (x0 x1 : ℝ) : (x0 + x1) = (x1 + x0) := by field_identity
theorem t27 (E : Eqs s u f) : f 27 = (sel ((c0 s u) < (-(u 5))) ((c0 s u) + (u 5)) (0:ℝ)) := (ite_of (r27 E) ((gt_zero (n20 E) rfl).trans (lt_iff (sub_of (r25 E) (t24 E) (t22 E)))) ((add_of (r26 E) (l13 E) (t22 E)).trans (e5 (u 5) (c0 s u))) (n20 E))
theorem t28 (E : Eqs s u f) : f 28 = (c1 s u) := (ite_of (r28 E) ((gt_zero (n20 E) rfl).trans (lt_iff (t23 E))) (t23 E) (t27 E))
theorem t29 (E : Eqs s u f) : f 29 = (c2 s u) := (mul_of (r29 E) (l14 E) (t28 E))
noncomputable def p30 (s u : ℕ → ℝ) : ℝ := ((s 1) * (c2 s u))
theorem t30 (E : Eqs s u f) : f 30 = (p30 s u) := (mul_of (r30 E) (l1 E) (t29 E))
theorem e6 (x0 x1 : ℝ) : (x0 * x1) = ((x1 * x0) - (0:ℝ)) := by field_identity
noncomputable def p31 (s u : ℕ → ℝ) : ℝ := ((u 3) * (c2 s u))
theorem t31 (E : Eqs s u f) : f 31 = (p31 s u) := (mul_of (r31 E) (l11 E) (t29 E))
theorem e7 (x0 x1 x2 x3 : ℝ) : (((x0 * x1) * (x2 + (x0 * x3))) * ((x0 - (x2 * x3))⁻¹)) = (((x1 * x0) * (x2 + (x3 * x0))) / (x0 - (x3 * x2))) := by field_identity
theorem e8 (x0 x1 : ℝ) : (-(x0 * x1)) = ((0:ℝ) - (x1 * x0)) := by field_identity
theorem e9 (x0 x1 x2 x3 : ℝ) : (((x0 * x1) * (x2 - (x0 * x3))) * ((x0 + (x2 * x3))⁻¹)) = (((x1 * x0) * (x2 - (x3 * x0))) / (x0 + (x3 * x2))) := by field_identity
theorem e10 (x0 x1 : ℝ) : (x0 * x1) = (x1 * x0) := by field_identity
theorem t46 (E : Eqs s u f) : f 46 = (sel (((c2 s u) * (s 1)) < (0:ℝ)) ((((c2 s u) * (u 3)) * ((u 2) - ((u 4) * (u 3)))) / ((u 3) + ((u 4) * (u 2)))) ((c2 s u) * (u 2))) := (ite_of (r46 E) ((gt_zero (n20 E) rfl).trans (lt_iff ((neg_of (r39 E) (t30 E)).trans (e8 (s 1) (c2 s u))))) ((mul_of (r44 E) (mul_of (r41 E) (t31 E) (sub_of (r40 E) (l10 E) (t32 E))) (rcp_of (r43 E) (add_of (r42 E) (l11 E) (t35 E)))).trans (e9 (u 3) (c2 s u) (u 2) (u 4))) ((mul_of (r45 E) (l10 E) (t29 E)).trans (e10 (u 2) (c2 s u))))
theorem t47 (E : Eqs s u f) : f 47 = (c3 s u) := (ite_of (r47 E) ((gt_zero (n20 E) rfl).trans (lt_iff ((t30 E).trans (e6 (s 1) (c2 s u))))) ((mul_of (r38 E) (mul_of (r34 E) (t31 E) (t33 E)) (rcp_of (r37 E) (t36 E))).trans (e7 (u 3) (c2 s u) (u 2) (u 4))) (t46 E))
theorem e11 (x0 x1 x2 x3 : ℝ) : ((x0 - x1) - (x2 * x3)) = ((x0 - x1) - (x3 * x2)) := by field_identity
theorem t50 (E : Eqs s u f) : f 50 = (c4 s u) := ((sub_of (r50 E) (sub_of (r48 E) (l18 E) (t47 E)) (mul_of (r49 E) (l1 E) (l15 E))).trans (e11 (u 10) (c3 s u) (s 1) (u 7)))
theorem e12 (x0 x1 x2 x3 : ℝ) : (x0 + ((x1 * x2) * (x3⁻¹))) = (x0 + ((x1 * x2) / x3)) := by field_identity
theorem t54 (E : Eqs s u f) : f 54 = (c6 s u) := ((add_of (r54 E) (l1 E) (mul_of (r53 E) (mul_of (r51 E) (l17 E) (t50 E)) (rcp_of (r52 E) (l8 E)))).trans (e12 (s 1) (u 9) (c4 s u) (u 0)))
theorem t56 (E : Eqs s u f) : f 56 = (c7 s u) := (add_of (r56 E) (l0 E) (mul_of (r55 E) (l17 E) (t54 E)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 205 = (c7 s u) := (pick_yes (r205 E) (valid E) h).trans (t56 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 205 = (s 0) := (pick_no (r205 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 7 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 206 = (c6 s u) := (pick_yes (r206 E) (valid E) h).trans (t54 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 206 = (s 1) := (pick_no (r206 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 7 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e13 (x0 x1 x2 x3 : ℝ) : (x0 + (x1 - (x2 * x3))) = ((x1 - (x3 * x2)) + x0) := by field_identity
theorem t209 (E : Eqs s u f) : f 209 = (c5 s u) := ((add_of (r209 E) (l19 E) (sub_of (r208 E) (t29 E) (mul_of (r207 E) (l3 E) (l16 E)))).trans (e13 (u 11) (c2 s u) (s 3) (u 8)))
theorem e14 (x0 x1 x2 x3 : ℝ) : (x0 + ((x1⁻¹) * (x2 * x3))) = (x0 + ((x2 * x3) / x1)) := by field_identity
theorem t212 (E : Eqs s u f) : f 212 = (c8 s u) := ((add_of (r212 E) (l3 E) (mul_of (r211 E) (t57 E) (mul_of (r210 E) (l17 E) (t209 E)))).trans (e14 (s 3) (u 1) (u 9) (c5 s u)))
theorem t214 (E : Eqs s u f) : f 214 = (c9 s u) := (add_of (r214 E) (l2 E) (mul_of (r213 E) (l17 E) (t212 E)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 215 = (c9 s u) := (pick_yes (r215 E) (valid E) h).trans (t214 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 215 = (s 2) := (pick_no (r215 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 7 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 216 = (c8 s u) := (pick_yes (r216 E) (valid E) h).trans (t212 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 216 = (s 3) := (pick_no (r216 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 7 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 217 = (c10 s u) := (pick_yes (r217 E) (valid E) h).trans (t29 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 217 = (s 4) := (pick_no (r217 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 7 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 218 = (c11 s u) := (pick_yes (r218 E) (valid E) h).trans (t47 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 218 = (s 5) := (pick_no (r218 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 7 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p220 (s u : ℕ → ℝ) : ℝ := (((u 2) * (c7 s u)) - (c9 s u))
theorem t220 (E : Eqs s u f) : f 220 = (p220 s u) := (sub_of (r220 E) (mul_of (r219 E) (l10 E) (t56 E)) (t214 E))
theorem t222 (E : Eqs s u f) : f 222 = (max (((u 2) * (c7 s u)) - (c9 s u)) (-(u 5))) := ((max_sel (r222 E) (n20 E) (sub_of (r221 E) (t220 E) (t24 E)) (t220 E) (t24 E)))
theorem t224 (E : Eqs s u f) : f 224 = (c12 s u) := ((min_sel (r224 E) (n20 E) (sub_of (r223 E) (t222 E) (l13 E)) (l13 E) (t222 E)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 225 = (c12 s u) := (pick_yes (r225 E) (valid E) h).trans (t224 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 225 = (s 6) := (pick_no (r225 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 7 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 226 = (0:ℝ) := (pick_yes (r226 E) (valid E) h).trans (n20 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 226 = (1:ℝ) := (pick_no (r226 E) (valid E) h).trans (n61 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 7 then 1 else s 7 := (w7 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 27391308924857103716759825851855319244839131163452904979790977119027200 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem e15 (x0 x1 x2 : ℝ) (h0 : (x2 * x1) ≤ ((1/4:ℝ) * x0)) (h1 : (1/100000:ℝ) ≤ x1) (h2 : x1 ≤ (1/250:ℝ)) (h3 : (1/250:ℝ) ≤ x0) (h4 : x0 ≤ (1/5:ℝ)) (h5 : (0:ℝ) ≤ x2) (h6 : x2 ≤ (1/2:ℝ)) : (0:ℝ) < (x0 - (x1 * x2)) := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h5), sq_nonneg (x0 * x0), sq_nonneg (x0 * x1), sq_nonneg (x0 * x2), sq_nonneg (x1 * x1), sq_nonneg (x1 * x2), sq_nonneg (x2 * x2), sq_nonneg (x0 - x1), sq_nonneg (x0 - x2), sq_nonneg (x1 - x2)]
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 53129845458717435538344375595263913436069452787594110660693120253952 k = true → prog.defR s u k := closed_sound (C := 53129845458717435538344375595263913436069452787594110660693120253952) (K := []) (N := [8, 9, 36, 42]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l8 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000000:ℝ)) h.1.2.1.1))) (And.intro (ne_of (l9 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) h.1.2.1.2.2.1))) (And.intro (ne_of (t36 (eqs s u)) (LT.lt.ne' (show (0:ℝ) < (p36 s u) from (show (0:ℝ) < ((u 3) - (p35 s u)) from (e15 (u 3) (u 2) (u 4) h.2.2.2.1 h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 h.1.2.2.1.1 h.1.2.2.1.2.1))))) (And.intro (ne_of (add_of (r42 (eqs s u)) (l11 (eqs s u)) (t35 (eqs s u))) (LT.lt.ne' (add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/250:ℝ)) h.1.2.1.2.2.2.2.2.2.1) (show (0:ℝ) ≤ (p35 s u) from (mul_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/100000:ℝ)) h.1.2.1.2.2.2.2.1)) (le_trans (le_refl (0:ℝ)) h.1.2.2.1.1)))))) trivial)))) trivial
theorem e16 (x0 x1 x2 : ℝ) (h0 : (x2 * x1) ≤ ((1/4:ℝ) * x0)) (h1 : x2 ≤ (1/2:ℝ)) (h2 : (0:ℝ) ≤ x2) (h3 : x0 ≤ (1/5:ℝ)) (h4 : (1/250:ℝ) ≤ x0) (h5 : x1 ≤ (1/250:ℝ)) (h6 : (1/100000:ℝ) ≤ x1) : (0:ℝ) < (x0 - (x1 * x2)) := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h0), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h5), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h5), sq_nonneg (x0 * x0), sq_nonneg (x0 * x1), sq_nonneg (x0 * x2), sq_nonneg (x1 * x1), sq_nonneg (x1 * x2), sq_nonneg (x2 * x2), sq_nonneg (x0 - x1), sq_nonneg (x0 - x2), sq_nonneg (x1 - x2)]
theorem d158 (s u : ℕ → ℝ) : prog.defR s u 158 := (defR_ite (k := 138) (c := .gt) (a := 145) (b := 20) (x := 157) (y := 20) wf (by decide +kernel) (by decide +kernel) (dU s u 145 (by decide +kernel) (by decide +kernel)) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 365291781538231239714140449237998281871590424576) (K := []) (N := [9, 150]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l9 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/20:ℝ)) ((g10 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))) (And.intro (ne_of (mul_of (r150 (eqs s u)) (l8 (eqs s u)) (t36 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/1000000:ℝ)) ((g8 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) (show (0:ℝ) < (p36 s u) from (show (0:ℝ) < ((u 3) - (p35 s u)) from (e16 (u 3) (u 2) (u 4) ((g34 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).1) ((g17 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((g16 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((g15 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((g14 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((g13 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((g12 (eqs s u)).1 (((gt_zero (n20 (eqs s u)) rfl).trans (says_pos (b145 (eqs s u)))).1 t0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))))) trivial)) trivial 157 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 20 (by decide +kernel) (by decide +kernel))))
theorem d161 (s u : ℕ → ℝ) : prog.defR s u 161 := (defR_ite (k := 141) (c := .gt) (a := 160) (b := 20) (x := 20) (y := 158) wf (by decide +kernel) (by decide +kernel) (dU s u 160 (by decide +kernel) (by decide +kernel)) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 20 (by decide +kernel) (by decide +kernel))) (fun t0 => (d158 s u)))
theorem d164 (s u : ℕ → ℝ) : prog.defR s u 164 := (defR_ite (k := 144) (c := .gt) (a := 163) (b := 20) (x := 20) (y := 161) wf (by decide +kernel) (by decide +kernel) (dU s u 163 (by decide +kernel) (by decide +kernel)) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 20 (by decide +kernel) (by decide +kernel))) (fun t0 => (d161 s u)))
theorem d204 (s u : ℕ → ℝ) : prog.defR s u 204 := (defR_ite (k := 184) (c := .gt) (a := 203) (b := 20) (x := 164) (y := 20) wf (by decide +kernel) (by decide +kernel) (dU s u 203 (by decide +kernel) (by decide +kernel)) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t0 => (d164 s u)) (fun t0 => (dU s u 20 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 56 := dV h 56 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 185) (c := .gt) (a := 204) (b := 20) (x := 56) (y := 0) wf (by decide +kernel) (by decide +kernel) (d204 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 54 := dV h 54 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 186) (c := .gt) (a := 204) (b := 20) (x := 54) (y := 1) wf (by decide +kernel) (by decide +kernel) (d204 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 214 := dV h 214 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 195) (c := .gt) (a := 204) (b := 20) (x := 214) (y := 2) wf (by decide +kernel) (by decide +kernel) (d204 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 212 := dV h 212 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 196) (c := .gt) (a := 204) (b := 20) (x := 212) (y := 3) wf (by decide +kernel) (by decide +kernel) (d204 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 29 := dV h 29 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 197) (c := .gt) (a := 204) (b := 20) (x := 29) (y := 4) wf (by decide +kernel) (by decide +kernel) (d204 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 47 := dV h 47 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 198) (c := .gt) (a := 204) (b := 20) (x := 47) (y := 5) wf (by decide +kernel) (by decide +kernel) (d204 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 224 := dV h 224 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 205) (c := .gt) (a := 204) (b := 20) (x := 224) (y := 6) wf (by decide +kernel) (by decide +kernel) (d204 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 20 := dV h 20 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 206) (c := .gt) (a := 204) (b := 20) (x := 20) (y := 61) wf (by decide +kernel) (by decide +kernel) (d204 s u) (dU s u 20 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 61 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 8 12 7 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 7 then 1 else s j) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 8) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 8 12 7 Valid next := judged

#print axioms verdict
