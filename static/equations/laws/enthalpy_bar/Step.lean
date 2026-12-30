import LeapLib.Compiler.LawJudge

set_option maxRecDepth 100000

namespace LeapLib.Law.Judged

/-! Contract enthalpy_bar, SHA-256 92948c30f3ae996cce2672a35f8a91e85da988216cc3eb78b8a28c67af4ce8a2. `s j` are the states, `u k` the inputs:
(s 0) H[0]
(s 1) H[1]
(s 2) H[2]
(s 3) H[3]
(s 4) H[4]
(s 5) H[5]
(s 6) H[6]
(s 7) H[7]
(s 8) H[8]
(s 9) H[9]
(s 10) H[10]
(s 11) H[11]
(s 12) H[12]
(s 13) H[13]
(s 14) H[14]
(s 15) H[15]
(s 16) T[0]
(s 17) T[1]
(s 18) T[2]
(s 19) T[3]
(s 20) T[4]
(s 21) T[5]
(s 22) T[6]
(s 23) T[7]
(s 24) T[8]
(s 25) T[9]
(s 26) T[10]
(s 27) T[11]
(s 28) T[12]
(s 29) T[13]
(s 30) T[14]
(s 31) T[15]
(s 32) liquid[0]
(s 33) liquid[1]
(s 34) liquid[2]
(s 35) liquid[3]
(s 36) liquid[4]
(s 37) liquid[5]
(s 38) liquid[6]
(s 39) liquid[7]
(s 40) liquid[8]
(s 41) liquid[9]
(s 42) liquid[10]
(s 43) liquid[11]
(s 44) liquid[12]
(s 45) liquid[13]
(s 46) liquid[14]
(s 47) liquid[15]
(s 48) qw
(s 49) invalid
(u 0) Tm
(u 1) L
(u 2) cs
(u 3) cl
(u 4) ks
(u 5) kl
(u 6) dx
(u 7) dt
(u 8) Tw
-/

/-- w -/
noncomputable def c0 (s u : ℕ → ℝ) : ℝ := (sel ((u 8) < (u 0)) ((u 4) * ((u 8) - (u 0))) ((u 5) * ((u 8) - (u 0))))
/-- q[0] -/
noncomputable def c1 (s u : ℕ → ℝ) : ℝ := (((c0 s u) - (sel ((s 0) < (0:ℝ)) ((u 4) * ((s 0) / (u 2))) (sel ((u 1) < (s 0)) ((u 5) * (((s 0) - (u 1)) / (u 3))) (0:ℝ)))) / ((u 6) / (2:ℝ)))
/-- q[1] -/
noncomputable def c2 (s u : ℕ → ℝ) : ℝ := (((sel ((s 0) < (0:ℝ)) ((u 4) * ((s 0) / (u 2))) (sel ((u 1) < (s 0)) ((u 5) * (((s 0) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 1) < (0:ℝ)) ((u 4) * ((s 1) / (u 2))) (sel ((u 1) < (s 1)) ((u 5) * (((s 1) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[2] -/
noncomputable def c3 (s u : ℕ → ℝ) : ℝ := (((sel ((s 1) < (0:ℝ)) ((u 4) * ((s 1) / (u 2))) (sel ((u 1) < (s 1)) ((u 5) * (((s 1) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 2) < (0:ℝ)) ((u 4) * ((s 2) / (u 2))) (sel ((u 1) < (s 2)) ((u 5) * (((s 2) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[3] -/
noncomputable def c4 (s u : ℕ → ℝ) : ℝ := (((sel ((s 2) < (0:ℝ)) ((u 4) * ((s 2) / (u 2))) (sel ((u 1) < (s 2)) ((u 5) * (((s 2) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 3) < (0:ℝ)) ((u 4) * ((s 3) / (u 2))) (sel ((u 1) < (s 3)) ((u 5) * (((s 3) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[4] -/
noncomputable def c5 (s u : ℕ → ℝ) : ℝ := (((sel ((s 3) < (0:ℝ)) ((u 4) * ((s 3) / (u 2))) (sel ((u 1) < (s 3)) ((u 5) * (((s 3) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 4) < (0:ℝ)) ((u 4) * ((s 4) / (u 2))) (sel ((u 1) < (s 4)) ((u 5) * (((s 4) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[5] -/
noncomputable def c6 (s u : ℕ → ℝ) : ℝ := (((sel ((s 4) < (0:ℝ)) ((u 4) * ((s 4) / (u 2))) (sel ((u 1) < (s 4)) ((u 5) * (((s 4) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 5) < (0:ℝ)) ((u 4) * ((s 5) / (u 2))) (sel ((u 1) < (s 5)) ((u 5) * (((s 5) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[6] -/
noncomputable def c7 (s u : ℕ → ℝ) : ℝ := (((sel ((s 5) < (0:ℝ)) ((u 4) * ((s 5) / (u 2))) (sel ((u 1) < (s 5)) ((u 5) * (((s 5) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 6) < (0:ℝ)) ((u 4) * ((s 6) / (u 2))) (sel ((u 1) < (s 6)) ((u 5) * (((s 6) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[7] -/
noncomputable def c8 (s u : ℕ → ℝ) : ℝ := (((sel ((s 6) < (0:ℝ)) ((u 4) * ((s 6) / (u 2))) (sel ((u 1) < (s 6)) ((u 5) * (((s 6) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 7) < (0:ℝ)) ((u 4) * ((s 7) / (u 2))) (sel ((u 1) < (s 7)) ((u 5) * (((s 7) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[8] -/
noncomputable def c9 (s u : ℕ → ℝ) : ℝ := (((sel ((s 7) < (0:ℝ)) ((u 4) * ((s 7) / (u 2))) (sel ((u 1) < (s 7)) ((u 5) * (((s 7) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 8) < (0:ℝ)) ((u 4) * ((s 8) / (u 2))) (sel ((u 1) < (s 8)) ((u 5) * (((s 8) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[9] -/
noncomputable def c10 (s u : ℕ → ℝ) : ℝ := (((sel ((s 8) < (0:ℝ)) ((u 4) * ((s 8) / (u 2))) (sel ((u 1) < (s 8)) ((u 5) * (((s 8) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 9) < (0:ℝ)) ((u 4) * ((s 9) / (u 2))) (sel ((u 1) < (s 9)) ((u 5) * (((s 9) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[10] -/
noncomputable def c11 (s u : ℕ → ℝ) : ℝ := (((sel ((s 9) < (0:ℝ)) ((u 4) * ((s 9) / (u 2))) (sel ((u 1) < (s 9)) ((u 5) * (((s 9) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 10) < (0:ℝ)) ((u 4) * ((s 10) / (u 2))) (sel ((u 1) < (s 10)) ((u 5) * (((s 10) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[11] -/
noncomputable def c12 (s u : ℕ → ℝ) : ℝ := (((sel ((s 10) < (0:ℝ)) ((u 4) * ((s 10) / (u 2))) (sel ((u 1) < (s 10)) ((u 5) * (((s 10) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 11) < (0:ℝ)) ((u 4) * ((s 11) / (u 2))) (sel ((u 1) < (s 11)) ((u 5) * (((s 11) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[12] -/
noncomputable def c13 (s u : ℕ → ℝ) : ℝ := (((sel ((s 11) < (0:ℝ)) ((u 4) * ((s 11) / (u 2))) (sel ((u 1) < (s 11)) ((u 5) * (((s 11) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 12) < (0:ℝ)) ((u 4) * ((s 12) / (u 2))) (sel ((u 1) < (s 12)) ((u 5) * (((s 12) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[13] -/
noncomputable def c14 (s u : ℕ → ℝ) : ℝ := (((sel ((s 12) < (0:ℝ)) ((u 4) * ((s 12) / (u 2))) (sel ((u 1) < (s 12)) ((u 5) * (((s 12) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 13) < (0:ℝ)) ((u 4) * ((s 13) / (u 2))) (sel ((u 1) < (s 13)) ((u 5) * (((s 13) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[14] -/
noncomputable def c15 (s u : ℕ → ℝ) : ℝ := (((sel ((s 13) < (0:ℝ)) ((u 4) * ((s 13) / (u 2))) (sel ((u 1) < (s 13)) ((u 5) * (((s 13) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 14) < (0:ℝ)) ((u 4) * ((s 14) / (u 2))) (sel ((u 1) < (s 14)) ((u 5) * (((s 14) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[15] -/
noncomputable def c16 (s u : ℕ → ℝ) : ℝ := (((sel ((s 14) < (0:ℝ)) ((u 4) * ((s 14) / (u 2))) (sel ((u 1) < (s 14)) ((u 5) * (((s 14) - (u 1)) / (u 3))) (0:ℝ))) - (sel ((s 15) < (0:ℝ)) ((u 4) * ((s 15) / (u 2))) (sel ((u 1) < (s 15)) ((u 5) * (((s 15) - (u 1)) / (u 3))) (0:ℝ)))) / (u 6))
/-- q[16] -/
noncomputable def c17 (s u : ℕ → ℝ) : ℝ := (0:ℝ)
/-- next.H[0] -/
noncomputable def c18 (s u : ℕ → ℝ) : ℝ := ((s 0) + ((u 7) * (((c1 s u) - (c2 s u)) / (u 6))))
/-- next.H[1] -/
noncomputable def c19 (s u : ℕ → ℝ) : ℝ := ((s 1) + ((u 7) * (((c2 s u) - (c3 s u)) / (u 6))))
/-- next.H[2] -/
noncomputable def c20 (s u : ℕ → ℝ) : ℝ := ((s 2) + ((u 7) * (((c3 s u) - (c4 s u)) / (u 6))))
/-- next.H[3] -/
noncomputable def c21 (s u : ℕ → ℝ) : ℝ := ((s 3) + ((u 7) * (((c4 s u) - (c5 s u)) / (u 6))))
/-- next.H[4] -/
noncomputable def c22 (s u : ℕ → ℝ) : ℝ := ((s 4) + ((u 7) * (((c5 s u) - (c6 s u)) / (u 6))))
/-- next.H[5] -/
noncomputable def c23 (s u : ℕ → ℝ) : ℝ := ((s 5) + ((u 7) * (((c6 s u) - (c7 s u)) / (u 6))))
/-- next.H[6] -/
noncomputable def c24 (s u : ℕ → ℝ) : ℝ := ((s 6) + ((u 7) * (((c7 s u) - (c8 s u)) / (u 6))))
/-- next.H[7] -/
noncomputable def c25 (s u : ℕ → ℝ) : ℝ := ((s 7) + ((u 7) * (((c8 s u) - (c9 s u)) / (u 6))))
/-- next.H[8] -/
noncomputable def c26 (s u : ℕ → ℝ) : ℝ := ((s 8) + ((u 7) * (((c9 s u) - (c10 s u)) / (u 6))))
/-- next.H[9] -/
noncomputable def c27 (s u : ℕ → ℝ) : ℝ := ((s 9) + ((u 7) * (((c10 s u) - (c11 s u)) / (u 6))))
/-- next.H[10] -/
noncomputable def c28 (s u : ℕ → ℝ) : ℝ := ((s 10) + ((u 7) * (((c11 s u) - (c12 s u)) / (u 6))))
/-- next.H[11] -/
noncomputable def c29 (s u : ℕ → ℝ) : ℝ := ((s 11) + ((u 7) * (((c12 s u) - (c13 s u)) / (u 6))))
/-- next.H[12] -/
noncomputable def c30 (s u : ℕ → ℝ) : ℝ := ((s 12) + ((u 7) * (((c13 s u) - (c14 s u)) / (u 6))))
/-- next.H[13] -/
noncomputable def c31 (s u : ℕ → ℝ) : ℝ := ((s 13) + ((u 7) * (((c14 s u) - (c15 s u)) / (u 6))))
/-- next.H[14] -/
noncomputable def c32 (s u : ℕ → ℝ) : ℝ := ((s 14) + ((u 7) * (((c15 s u) - (c16 s u)) / (u 6))))
/-- next.H[15] -/
noncomputable def c33 (s u : ℕ → ℝ) : ℝ := ((s 15) + ((u 7) * (((c16 s u) - (c17 s u)) / (u 6))))
/-- next.T[0] -/
noncomputable def c34 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c18 s u) < (0:ℝ)) ((c18 s u) / (u 2)) (sel ((u 1) < (c18 s u)) (((c18 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[1] -/
noncomputable def c35 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c19 s u) < (0:ℝ)) ((c19 s u) / (u 2)) (sel ((u 1) < (c19 s u)) (((c19 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[2] -/
noncomputable def c36 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c20 s u) < (0:ℝ)) ((c20 s u) / (u 2)) (sel ((u 1) < (c20 s u)) (((c20 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[3] -/
noncomputable def c37 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c21 s u) < (0:ℝ)) ((c21 s u) / (u 2)) (sel ((u 1) < (c21 s u)) (((c21 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[4] -/
noncomputable def c38 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c22 s u) < (0:ℝ)) ((c22 s u) / (u 2)) (sel ((u 1) < (c22 s u)) (((c22 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[5] -/
noncomputable def c39 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c23 s u) < (0:ℝ)) ((c23 s u) / (u 2)) (sel ((u 1) < (c23 s u)) (((c23 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[6] -/
noncomputable def c40 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c24 s u) < (0:ℝ)) ((c24 s u) / (u 2)) (sel ((u 1) < (c24 s u)) (((c24 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[7] -/
noncomputable def c41 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c25 s u) < (0:ℝ)) ((c25 s u) / (u 2)) (sel ((u 1) < (c25 s u)) (((c25 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[8] -/
noncomputable def c42 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c26 s u) < (0:ℝ)) ((c26 s u) / (u 2)) (sel ((u 1) < (c26 s u)) (((c26 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[9] -/
noncomputable def c43 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c27 s u) < (0:ℝ)) ((c27 s u) / (u 2)) (sel ((u 1) < (c27 s u)) (((c27 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[10] -/
noncomputable def c44 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c28 s u) < (0:ℝ)) ((c28 s u) / (u 2)) (sel ((u 1) < (c28 s u)) (((c28 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[11] -/
noncomputable def c45 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c29 s u) < (0:ℝ)) ((c29 s u) / (u 2)) (sel ((u 1) < (c29 s u)) (((c29 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[12] -/
noncomputable def c46 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c30 s u) < (0:ℝ)) ((c30 s u) / (u 2)) (sel ((u 1) < (c30 s u)) (((c30 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[13] -/
noncomputable def c47 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c31 s u) < (0:ℝ)) ((c31 s u) / (u 2)) (sel ((u 1) < (c31 s u)) (((c31 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[14] -/
noncomputable def c48 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c32 s u) < (0:ℝ)) ((c32 s u) / (u 2)) (sel ((u 1) < (c32 s u)) (((c32 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.T[15] -/
noncomputable def c49 (s u : ℕ → ℝ) : ℝ := ((u 0) + (sel ((c33 s u) < (0:ℝ)) ((c33 s u) / (u 2)) (sel ((u 1) < (c33 s u)) (((c33 s u) - (u 1)) / (u 3)) (0:ℝ))))
/-- next.liquid[0] -/
noncomputable def c50 (s u : ℕ → ℝ) : ℝ := (min (max ((c18 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[1] -/
noncomputable def c51 (s u : ℕ → ℝ) : ℝ := (min (max ((c19 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[2] -/
noncomputable def c52 (s u : ℕ → ℝ) : ℝ := (min (max ((c20 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[3] -/
noncomputable def c53 (s u : ℕ → ℝ) : ℝ := (min (max ((c21 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[4] -/
noncomputable def c54 (s u : ℕ → ℝ) : ℝ := (min (max ((c22 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[5] -/
noncomputable def c55 (s u : ℕ → ℝ) : ℝ := (min (max ((c23 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[6] -/
noncomputable def c56 (s u : ℕ → ℝ) : ℝ := (min (max ((c24 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[7] -/
noncomputable def c57 (s u : ℕ → ℝ) : ℝ := (min (max ((c25 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[8] -/
noncomputable def c58 (s u : ℕ → ℝ) : ℝ := (min (max ((c26 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[9] -/
noncomputable def c59 (s u : ℕ → ℝ) : ℝ := (min (max ((c27 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[10] -/
noncomputable def c60 (s u : ℕ → ℝ) : ℝ := (min (max ((c28 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[11] -/
noncomputable def c61 (s u : ℕ → ℝ) : ℝ := (min (max ((c29 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[12] -/
noncomputable def c62 (s u : ℕ → ℝ) : ℝ := (min (max ((c30 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[13] -/
noncomputable def c63 (s u : ℕ → ℝ) : ℝ := (min (max ((c31 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[14] -/
noncomputable def c64 (s u : ℕ → ℝ) : ℝ := (min (max ((c32 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.liquid[15] -/
noncomputable def c65 (s u : ℕ → ℝ) : ℝ := (min (max ((c33 s u) / (u 1)) (0:ℝ)) (1:ℝ))
/-- next.qw -/
noncomputable def c66 (s u : ℕ → ℝ) : ℝ := (c1 s u)
def Ranges0 (s u : ℕ → ℝ) : Prop := ((-100000000000:ℝ) ≤ (s 0)) ∧ ((s 0) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 1)) ∧ ((s 1) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 2)) ∧ ((s 2) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 3)) ∧ ((s 3) ≤ (100000000000:ℝ))
def Ranges1 (s u : ℕ → ℝ) : Prop := ((-100000000000:ℝ) ≤ (s 4)) ∧ ((s 4) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 5)) ∧ ((s 5) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 6)) ∧ ((s 6) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 7)) ∧ ((s 7) ≤ (100000000000:ℝ))
def Ranges2 (s u : ℕ → ℝ) : Prop := ((-100000000000:ℝ) ≤ (s 8)) ∧ ((s 8) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 9)) ∧ ((s 9) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 10)) ∧ ((s 10) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 11)) ∧ ((s 11) ≤ (100000000000:ℝ))
def Ranges3 (s u : ℕ → ℝ) : Prop := ((-100000000000:ℝ) ≤ (s 12)) ∧ ((s 12) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 13)) ∧ ((s 13) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 14)) ∧ ((s 14) ≤ (100000000000:ℝ)) ∧ ((-100000000000:ℝ) ≤ (s 15)) ∧ ((s 15) ≤ (100000000000:ℝ))
def Ranges4 (s u : ℕ → ℝ) : Prop := ((1:ℝ) ≤ (u 0)) ∧ ((u 0) ≤ (5000:ℝ)) ∧ ((100000:ℝ) ≤ (u 1)) ∧ ((u 1) ≤ (50000000000:ℝ)) ∧ ((10000:ℝ) ≤ (u 2)) ∧ ((u 2) ≤ (100000000:ℝ)) ∧ ((10000:ℝ) ≤ (u 3)) ∧ ((u 3) ≤ (100000000:ℝ))
def Ranges5 (s u : ℕ → ℝ) : Prop := ((1/1000:ℝ) ≤ (u 4)) ∧ ((u 4) ≤ (5000:ℝ)) ∧ ((1/1000:ℝ) ≤ (u 5)) ∧ ((u 5) ≤ (5000:ℝ)) ∧ ((1/10000000:ℝ) ≤ (u 6)) ∧ ((u 6) ≤ (1:ℝ)) ∧ ((1/1000000000000:ℝ) ≤ (u 7)) ∧ ((u 7) ≤ (100000:ℝ))
def Ranges6 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (u 8)) ∧ ((u 8) ≤ (10000:ℝ))
/-- ranges of a valid step -/
def Ranges (s u : ℕ → ℝ) : Prop := Ranges0 s u ∧ Ranges1 s u ∧ Ranges2 s u ∧ Ranges3 s u ∧ Ranges4 s u ∧ Ranges5 s u ∧ Ranges6 s u
def Requires0 (s u : ℕ → ℝ) : Prop := ((0:ℝ) ≤ (s 49)) ∧ ((s 49) ≤ (0:ℝ)) ∧ ((((3:ℝ) * (u 7)) * (max ((u 4) / (u 2)) ((u 5) / (u 3)))) ≤ ((u 6) ^ 2)) ∧ (((-(u 2)) * (u 0)) ≤ (s 0)) ∧ (((-(u 2)) * (u 0)) ≤ (s 1)) ∧ (((-(u 2)) * (u 0)) ≤ (s 2)) ∧ (((-(u 2)) * (u 0)) ≤ (s 3)) ∧ (((-(u 2)) * (u 0)) ≤ (s 4))
def Requires1 (s u : ℕ → ℝ) : Prop := (((-(u 2)) * (u 0)) ≤ (s 5)) ∧ (((-(u 2)) * (u 0)) ≤ (s 6)) ∧ (((-(u 2)) * (u 0)) ≤ (s 7)) ∧ (((-(u 2)) * (u 0)) ≤ (s 8)) ∧ (((-(u 2)) * (u 0)) ≤ (s 9)) ∧ (((-(u 2)) * (u 0)) ≤ (s 10)) ∧ (((-(u 2)) * (u 0)) ≤ (s 11)) ∧ (((-(u 2)) * (u 0)) ≤ (s 12))
def Requires2 (s u : ℕ → ℝ) : Prop := (((-(u 2)) * (u 0)) ≤ (s 13)) ∧ (((-(u 2)) * (u 0)) ≤ (s 14)) ∧ (((-(u 2)) * (u 0)) ≤ (s 15))
/-- requires of a valid step -/
def Requires (s u : ℕ → ℝ) : Prop := Requires0 s u ∧ Requires1 s u ∧ Requires2 s u
def Valid (s u : ℕ → ℝ) : Prop := Ranges s u ∧ Requires s u
/-- the state after a valid step -/
noncomputable def next (s u : ℕ → ℝ) (j : ℕ) : ℝ := [(c18 s u), (c19 s u), (c20 s u), (c21 s u), (c22 s u), (c23 s u), (c24 s u), (c25 s u), (c26 s u), (c27 s u), (c28 s u), (c29 s u), (c30 s u), (c31 s u), (c32 s u), (c33 s u), (c34 s u), (c35 s u), (c36 s u), (c37 s u), (c38 s u), (c39 s u), (c40 s u), (c41 s u), (c42 s u), (c43 s u), (c44 s u), (c45 s u), (c46 s u), (c47 s u), (c48 s u), (c49 s u), (c50 s u), (c51 s u), (c52 s u), (c53 s u), (c54 s u), (c55 s u), (c56 s u), (c57 s u), (c58 s u), (c59 s u), (c60 s u), (c61 s u), (c62 s u), (c63 s u), (c64 s u), (c65 s u), (c66 s u), (0:ℝ)].getD j 0

def prog : Graph := ⟨50, 9, [
    .bin .sub 50 58,
    .bin .sub 58 50,
    .bin .mul 54 60,
    .bin .mul 55 60,
    .lit 0x0000000000000000 (0) 1,
    .ite .gt 59 63 61 62,
    .una .neg 0,
    .una .rcp 52,
    .bin .mul 0 66,
    .bin .mul 54 67,
    .bin .sub 0 51,
    .una .rcp 53,
    .bin .mul 69 70,
    .bin .mul 55 71,
    .ite .gt 69 63 72 63,
    .ite .gt 65 63 68 73,
    .bin .sub 64 74,
    .lit 0x3fe0000000000000 (1) 2,
    .bin .mul 56 76,
    .una .rcp 77,
    .bin .mul 75 78,
    .una .neg 1,
    .bin .mul 1 66,
    .bin .mul 54 81,
    .bin .sub 1 51,
    .bin .mul 70 83,
    .bin .mul 55 84,
    .ite .gt 83 63 85 63,
    .ite .gt 80 63 82 86,
    .bin .sub 74 87,
    .una .rcp 56,
    .bin .mul 88 89,
    .bin .sub 79 90,
    .bin .mul 89 91,
    .bin .mul 57 92,
    .bin .add 0 93,
    .lit 0x3ff0000000000000 (1) 1,
    .lit 0x42374876e8000000 (100000000000) 1,
    .lit 0xc2374876e8000000 (-100000000000) 1,
    .bin .sub 97 0,
    .ite .gt 98 63 95 63,
    .bin .sub 95 99,
    .bin .sub 0 96,
    .ite .gt 101 63 63 100,
    .bin .sub 97 1,
    .ite .gt 103 63 63 102,
    .bin .sub 1 96,
    .ite .gt 105 63 63 104,
    .bin .sub 97 2,
    .ite .gt 107 63 63 106,
    .bin .sub 2 96,
    .ite .gt 109 63 63 108,
    .bin .sub 97 3,
    .ite .gt 111 63 63 110,
    .bin .sub 3 96,
    .ite .gt 113 63 63 112,
    .bin .sub 97 4,
    .ite .gt 115 63 63 114,
    .bin .sub 4 96,
    .ite .gt 117 63 63 116,
    .bin .sub 97 5,
    .ite .gt 119 63 63 118,
    .bin .sub 5 96,
    .ite .gt 121 63 63 120,
    .bin .sub 97 6,
    .ite .gt 123 63 63 122,
    .bin .sub 6 96,
    .ite .gt 125 63 63 124,
    .bin .sub 97 7,
    .ite .gt 127 63 63 126,
    .bin .sub 7 96,
    .ite .gt 129 63 63 128,
    .bin .sub 97 8,
    .ite .gt 131 63 63 130,
    .bin .sub 8 96,
    .ite .gt 133 63 63 132,
    .bin .sub 97 9,
    .ite .gt 135 63 63 134,
    .bin .sub 9 96,
    .ite .gt 137 63 63 136,
    .bin .sub 97 10,
    .ite .gt 139 63 63 138,
    .bin .sub 10 96,
    .ite .gt 141 63 63 140,
    .bin .sub 97 11,
    .ite .gt 143 63 63 142,
    .bin .sub 11 96,
    .ite .gt 145 63 63 144,
    .bin .sub 97 12,
    .ite .gt 147 63 63 146,
    .bin .sub 12 96,
    .ite .gt 149 63 63 148,
    .bin .sub 97 13,
    .ite .gt 151 63 63 150,
    .bin .sub 13 96,
    .ite .gt 153 63 63 152,
    .bin .sub 97 14,
    .ite .gt 155 63 63 154,
    .bin .sub 14 96,
    .ite .gt 157 63 63 156,
    .bin .sub 97 15,
    .ite .gt 159 63 63 158,
    .bin .sub 15 96,
    .ite .gt 161 63 63 160,
    .bin .sub 95 50,
    .ite .gt 163 63 63 162,
    .lit 0x40b3880000000000 (5000) 1,
    .bin .sub 50 165,
    .ite .gt 166 63 63 164,
    .lit 0x40f86a0000000000 (100000) 1,
    .bin .sub 168 51,
    .ite .gt 169 63 63 167,
    .lit 0x42274876e8000000 (50000000000) 1,
    .bin .sub 51 171,
    .ite .gt 172 63 63 170,
    .lit 0x40c3880000000000 (10000) 1,
    .bin .sub 174 52,
    .ite .gt 175 63 63 173,
    .lit 0x4197d78400000000 (100000000) 1,
    .bin .sub 52 177,
    .ite .gt 178 63 63 176,
    .bin .sub 174 53,
    .ite .gt 180 63 63 179,
    .bin .sub 53 177,
    .ite .gt 182 63 63 181,
    .lit 0x3f50624dd2f1a9fc (1) 1000,
    .bin .sub 184 54,
    .ite .gt 185 63 63 183,
    .bin .sub 54 165,
    .ite .gt 187 63 63 186,
    .bin .sub 184 55,
    .ite .gt 189 63 63 188,
    .bin .sub 55 165,
    .ite .gt 191 63 63 190,
    .lit 0x3e7ad7f29abcaf48 (1) 10000000,
    .bin .sub 193 56,
    .ite .gt 194 63 63 192,
    .bin .sub 56 95,
    .ite .gt 196 63 63 195,
    .lit 0x3d719799812dea11 (1) 1000000000000,
    .bin .sub 198 57,
    .ite .gt 199 63 63 197,
    .bin .sub 57 168,
    .ite .gt 201 63 63 200,
    .una .neg 58,
    .ite .gt 203 63 63 202,
    .bin .sub 58 174,
    .ite .gt 205 63 63 204,
    .lit 0x4008000000000000 (3) 1,
    .bin .mul 57 207,
    .bin .mul 54 66,
    .bin .mul 55 70,
    .bin .sub 209 210,
    .ite .gt 211 63 209 210,
    .bin .mul 208 212,
    .bin .mul 56 56,
    .bin .sub 213 214,
    .ite .gt 215 63 95 63,
    .bin .sub 95 216,
    .ite .gt 206 63 217 63,
    .una .neg 52,
    .bin .mul 50 219,
    .bin .sub 220 0,
    .ite .gt 221 63 63 218,
    .bin .sub 220 1,
    .ite .gt 223 63 63 222,
    .bin .sub 220 2,
    .ite .gt 225 63 63 224,
    .bin .sub 220 3,
    .ite .gt 227 63 63 226,
    .bin .sub 220 4,
    .ite .gt 229 63 63 228,
    .bin .sub 220 5,
    .ite .gt 231 63 63 230,
    .bin .sub 220 6,
    .ite .gt 233 63 63 232,
    .bin .sub 220 7,
    .ite .gt 235 63 63 234,
    .bin .sub 220 8,
    .ite .gt 237 63 63 236,
    .bin .sub 220 9,
    .ite .gt 239 63 63 238,
    .bin .sub 220 10,
    .ite .gt 241 63 63 240,
    .bin .sub 220 11,
    .ite .gt 243 63 63 242,
    .bin .sub 220 12,
    .ite .gt 245 63 63 244,
    .bin .sub 220 13,
    .ite .gt 247 63 63 246,
    .bin .sub 220 14,
    .ite .gt 249 63 63 248,
    .bin .sub 220 15,
    .ite .gt 251 63 63 250,
    .una .abs 0,
    .una .abs 1,
    .bin .add 253 254,
    .una .abs 2,
    .bin .add 255 256,
    .una .abs 3,
    .bin .add 257 258,
    .una .abs 4,
    .bin .add 259 260,
    .una .abs 5,
    .bin .add 261 262,
    .una .abs 6,
    .bin .add 263 264,
    .una .abs 7,
    .bin .add 265 266,
    .una .abs 8,
    .bin .add 267 268,
    .una .abs 9,
    .bin .add 269 270,
    .una .abs 10,
    .bin .add 271 272,
    .una .abs 11,
    .bin .add 273 274,
    .una .abs 12,
    .bin .add 275 276,
    .una .abs 13,
    .bin .add 277 278,
    .una .abs 14,
    .bin .add 279 280,
    .una .abs 15,
    .bin .add 281 282,
    .una .abs 49,
    .bin .add 283 284,
    .una .abs 50,
    .bin .add 285 286,
    .una .abs 51,
    .bin .add 287 288,
    .una .abs 52,
    .bin .add 289 290,
    .una .abs 53,
    .bin .add 291 292,
    .una .abs 54,
    .bin .add 293 294,
    .una .abs 55,
    .bin .add 295 296,
    .una .abs 56,
    .bin .add 297 298,
    .una .abs 57,
    .bin .add 299 300,
    .una .abs 58,
    .bin .add 301 302,
    .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1,
    .bin .sub 304 303,
    .ite .gt 305 63 95 63,
    .una .neg 49,
    .ite .gt 307 63 63 306,
    .ite .gt 49 63 63 308,
    .ite .gt 309 63 252 63,
    .ite .gt 310 63 94 0,
    .una .neg 2,
    .bin .mul 2 66,
    .bin .mul 54 313,
    .bin .sub 2 51,
    .bin .mul 70 315,
    .bin .mul 55 316,
    .ite .gt 315 63 317 63,
    .ite .gt 312 63 314 318,
    .bin .sub 87 319,
    .bin .mul 89 320,
    .bin .sub 90 321,
    .bin .mul 89 322,
    .bin .mul 57 323,
    .bin .add 1 324,
    .ite .gt 310 63 325 1,
    .una .neg 3,
    .bin .mul 3 66,
    .bin .mul 54 328,
    .bin .sub 3 51,
    .bin .mul 70 330,
    .bin .mul 55 331,
    .ite .gt 330 63 332 63,
    .ite .gt 327 63 329 333,
    .bin .sub 319 334,
    .bin .mul 89 335,
    .bin .sub 321 336,
    .bin .mul 89 337,
    .bin .mul 57 338,
    .bin .add 2 339,
    .ite .gt 310 63 340 2,
    .una .neg 4,
    .bin .mul 4 66,
    .bin .mul 54 343,
    .bin .sub 4 51,
    .bin .mul 70 345,
    .bin .mul 55 346,
    .ite .gt 345 63 347 63,
    .ite .gt 342 63 344 348,
    .bin .sub 334 349,
    .bin .mul 89 350,
    .bin .sub 336 351,
    .bin .mul 89 352,
    .bin .mul 57 353,
    .bin .add 3 354,
    .ite .gt 310 63 355 3,
    .una .neg 5,
    .bin .mul 5 66,
    .bin .mul 54 358,
    .bin .sub 5 51,
    .bin .mul 70 360,
    .bin .mul 55 361,
    .ite .gt 360 63 362 63,
    .ite .gt 357 63 359 363,
    .bin .sub 349 364,
    .bin .mul 89 365,
    .bin .sub 351 366,
    .bin .mul 89 367,
    .bin .mul 57 368,
    .bin .add 4 369,
    .ite .gt 310 63 370 4,
    .una .neg 6,
    .bin .mul 6 66,
    .bin .mul 54 373,
    .bin .sub 6 51,
    .bin .mul 70 375,
    .bin .mul 55 376,
    .ite .gt 375 63 377 63,
    .ite .gt 372 63 374 378,
    .bin .sub 364 379,
    .bin .mul 89 380,
    .bin .sub 366 381,
    .bin .mul 89 382,
    .bin .mul 57 383,
    .bin .add 5 384,
    .ite .gt 310 63 385 5,
    .una .neg 7,
    .bin .mul 7 66,
    .bin .mul 54 388,
    .bin .sub 7 51,
    .bin .mul 70 390,
    .bin .mul 55 391,
    .ite .gt 390 63 392 63,
    .ite .gt 387 63 389 393,
    .bin .sub 379 394,
    .bin .mul 89 395,
    .bin .sub 381 396,
    .bin .mul 89 397,
    .bin .mul 57 398,
    .bin .add 6 399,
    .ite .gt 310 63 400 6,
    .una .neg 8,
    .bin .mul 8 66,
    .bin .mul 54 403,
    .bin .sub 8 51,
    .bin .mul 70 405,
    .bin .mul 55 406,
    .ite .gt 405 63 407 63,
    .ite .gt 402 63 404 408,
    .bin .sub 394 409,
    .bin .mul 89 410,
    .bin .sub 396 411,
    .bin .mul 89 412,
    .bin .mul 57 413,
    .bin .add 7 414,
    .ite .gt 310 63 415 7,
    .una .neg 9,
    .bin .mul 9 66,
    .bin .mul 54 418,
    .bin .sub 9 51,
    .bin .mul 70 420,
    .bin .mul 55 421,
    .ite .gt 420 63 422 63,
    .ite .gt 417 63 419 423,
    .bin .sub 409 424,
    .bin .mul 89 425,
    .bin .sub 411 426,
    .bin .mul 89 427,
    .bin .mul 57 428,
    .bin .add 8 429,
    .ite .gt 310 63 430 8,
    .una .neg 10,
    .bin .mul 10 66,
    .bin .mul 54 433,
    .bin .sub 10 51,
    .bin .mul 70 435,
    .bin .mul 55 436,
    .ite .gt 435 63 437 63,
    .ite .gt 432 63 434 438,
    .bin .sub 424 439,
    .bin .mul 89 440,
    .bin .sub 426 441,
    .bin .mul 89 442,
    .bin .mul 57 443,
    .bin .add 9 444,
    .ite .gt 310 63 445 9,
    .una .neg 11,
    .bin .mul 11 66,
    .bin .mul 54 448,
    .bin .sub 11 51,
    .bin .mul 70 450,
    .bin .mul 55 451,
    .ite .gt 450 63 452 63,
    .ite .gt 447 63 449 453,
    .bin .sub 439 454,
    .bin .mul 89 455,
    .bin .sub 441 456,
    .bin .mul 89 457,
    .bin .mul 57 458,
    .bin .add 10 459,
    .ite .gt 310 63 460 10,
    .una .neg 12,
    .bin .mul 12 66,
    .bin .mul 54 463,
    .bin .sub 12 51,
    .bin .mul 70 465,
    .bin .mul 55 466,
    .ite .gt 465 63 467 63,
    .ite .gt 462 63 464 468,
    .bin .sub 454 469,
    .bin .mul 89 470,
    .bin .sub 456 471,
    .bin .mul 89 472,
    .bin .mul 57 473,
    .bin .add 11 474,
    .ite .gt 310 63 475 11,
    .una .neg 13,
    .bin .mul 13 66,
    .bin .mul 54 478,
    .bin .sub 13 51,
    .bin .mul 70 480,
    .bin .mul 55 481,
    .ite .gt 480 63 482 63,
    .ite .gt 477 63 479 483,
    .bin .sub 469 484,
    .bin .mul 89 485,
    .bin .sub 471 486,
    .bin .mul 89 487,
    .bin .mul 57 488,
    .bin .add 12 489,
    .ite .gt 310 63 490 12,
    .una .neg 14,
    .bin .mul 14 66,
    .bin .mul 54 493,
    .bin .sub 14 51,
    .bin .mul 70 495,
    .bin .mul 55 496,
    .ite .gt 495 63 497 63,
    .ite .gt 492 63 494 498,
    .bin .sub 484 499,
    .bin .mul 89 500,
    .bin .sub 486 501,
    .bin .mul 89 502,
    .bin .mul 57 503,
    .bin .add 13 504,
    .ite .gt 310 63 505 13,
    .una .neg 15,
    .bin .mul 15 66,
    .bin .mul 54 508,
    .bin .sub 15 51,
    .bin .mul 70 510,
    .bin .mul 55 511,
    .ite .gt 510 63 512 63,
    .ite .gt 507 63 509 513,
    .bin .sub 499 514,
    .bin .mul 89 515,
    .bin .sub 501 516,
    .bin .mul 89 517,
    .bin .mul 57 518,
    .bin .add 14 519,
    .ite .gt 310 63 520 14,
    .bin .mul 89 516,
    .bin .mul 57 522,
    .bin .add 15 523,
    .ite .gt 310 63 524 15,
    .una .neg 94,
    .bin .mul 66 94,
    .bin .sub 94 51,
    .bin .mul 70 528,
    .ite .gt 528 63 529 63,
    .ite .gt 526 63 527 530,
    .bin .add 50 531,
    .ite .gt 310 63 532 16,
    .una .neg 325,
    .bin .mul 66 325,
    .bin .sub 325 51,
    .bin .mul 70 536,
    .ite .gt 536 63 537 63,
    .ite .gt 534 63 535 538,
    .bin .add 50 539,
    .ite .gt 310 63 540 17,
    .una .neg 340,
    .bin .mul 66 340,
    .bin .sub 340 51,
    .bin .mul 70 544,
    .ite .gt 544 63 545 63,
    .ite .gt 542 63 543 546,
    .bin .add 50 547,
    .ite .gt 310 63 548 18,
    .una .neg 355,
    .bin .mul 66 355,
    .bin .sub 355 51,
    .bin .mul 70 552,
    .ite .gt 552 63 553 63,
    .ite .gt 550 63 551 554,
    .bin .add 50 555,
    .ite .gt 310 63 556 19,
    .una .neg 370,
    .bin .mul 66 370,
    .bin .sub 370 51,
    .bin .mul 70 560,
    .ite .gt 560 63 561 63,
    .ite .gt 558 63 559 562,
    .bin .add 50 563,
    .ite .gt 310 63 564 20,
    .una .neg 385,
    .bin .mul 66 385,
    .bin .sub 385 51,
    .bin .mul 70 568,
    .ite .gt 568 63 569 63,
    .ite .gt 566 63 567 570,
    .bin .add 50 571,
    .ite .gt 310 63 572 21,
    .una .neg 400,
    .bin .mul 66 400,
    .bin .sub 400 51,
    .bin .mul 70 576,
    .ite .gt 576 63 577 63,
    .ite .gt 574 63 575 578,
    .bin .add 50 579,
    .ite .gt 310 63 580 22,
    .una .neg 415,
    .bin .mul 66 415,
    .bin .sub 415 51,
    .bin .mul 70 584,
    .ite .gt 584 63 585 63,
    .ite .gt 582 63 583 586,
    .bin .add 50 587,
    .ite .gt 310 63 588 23,
    .una .neg 430,
    .bin .mul 66 430,
    .bin .sub 430 51,
    .bin .mul 70 592,
    .ite .gt 592 63 593 63,
    .ite .gt 590 63 591 594,
    .bin .add 50 595,
    .ite .gt 310 63 596 24,
    .una .neg 445,
    .bin .mul 66 445,
    .bin .sub 445 51,
    .bin .mul 70 600,
    .ite .gt 600 63 601 63,
    .ite .gt 598 63 599 602,
    .bin .add 50 603,
    .ite .gt 310 63 604 25,
    .una .neg 460,
    .bin .mul 66 460,
    .bin .sub 460 51,
    .bin .mul 70 608,
    .ite .gt 608 63 609 63,
    .ite .gt 606 63 607 610,
    .bin .add 50 611,
    .ite .gt 310 63 612 26,
    .una .neg 475,
    .bin .mul 66 475,
    .bin .sub 475 51,
    .bin .mul 70 616,
    .ite .gt 616 63 617 63,
    .ite .gt 614 63 615 618,
    .bin .add 50 619,
    .ite .gt 310 63 620 27,
    .una .neg 490,
    .bin .mul 66 490,
    .bin .sub 490 51,
    .bin .mul 70 624,
    .ite .gt 624 63 625 63,
    .ite .gt 622 63 623 626,
    .bin .add 50 627,
    .ite .gt 310 63 628 28,
    .una .neg 505,
    .bin .mul 66 505,
    .bin .sub 505 51,
    .bin .mul 70 632,
    .ite .gt 632 63 633 63,
    .ite .gt 630 63 631 634,
    .bin .add 50 635,
    .ite .gt 310 63 636 29,
    .una .neg 520,
    .bin .mul 66 520,
    .bin .sub 520 51,
    .bin .mul 70 640,
    .ite .gt 640 63 641 63,
    .ite .gt 638 63 639 642,
    .bin .add 50 643,
    .ite .gt 310 63 644 30,
    .una .neg 524,
    .bin .mul 66 524,
    .bin .sub 524 51,
    .bin .mul 70 648,
    .ite .gt 648 63 649 63,
    .ite .gt 646 63 647 650,
    .bin .add 50 651,
    .ite .gt 310 63 652 31,
    .una .rcp 51,
    .bin .mul 94 654,
    .bin .max 655 63,
    .bin .sub 656 95,
    .ite .gt 657 63 95 656,
    .ite .gt 310 63 658 32,
    .bin .mul 325 654,
    .bin .max 660 63,
    .bin .sub 661 95,
    .ite .gt 662 63 95 661,
    .ite .gt 310 63 663 33,
    .bin .mul 340 654,
    .bin .max 665 63,
    .bin .sub 666 95,
    .ite .gt 667 63 95 666,
    .ite .gt 310 63 668 34,
    .bin .mul 355 654,
    .bin .max 670 63,
    .bin .sub 671 95,
    .ite .gt 672 63 95 671,
    .ite .gt 310 63 673 35,
    .bin .mul 370 654,
    .bin .max 675 63,
    .bin .sub 676 95,
    .ite .gt 677 63 95 676,
    .ite .gt 310 63 678 36,
    .bin .mul 385 654,
    .bin .max 680 63,
    .bin .sub 681 95,
    .ite .gt 682 63 95 681,
    .ite .gt 310 63 683 37,
    .bin .mul 400 654,
    .bin .max 685 63,
    .bin .sub 686 95,
    .ite .gt 687 63 95 686,
    .ite .gt 310 63 688 38,
    .bin .mul 415 654,
    .bin .max 690 63,
    .bin .sub 691 95,
    .ite .gt 692 63 95 691,
    .ite .gt 310 63 693 39,
    .bin .mul 430 654,
    .bin .max 695 63,
    .bin .sub 696 95,
    .ite .gt 697 63 95 696,
    .ite .gt 310 63 698 40,
    .bin .mul 445 654,
    .bin .max 700 63,
    .bin .sub 701 95,
    .ite .gt 702 63 95 701,
    .ite .gt 310 63 703 41,
    .bin .mul 460 654,
    .bin .max 705 63,
    .bin .sub 706 95,
    .ite .gt 707 63 95 706,
    .ite .gt 310 63 708 42,
    .bin .mul 475 654,
    .bin .max 710 63,
    .bin .sub 711 95,
    .ite .gt 712 63 95 711,
    .ite .gt 310 63 713 43,
    .bin .mul 490 654,
    .bin .max 715 63,
    .bin .sub 716 95,
    .ite .gt 717 63 95 716,
    .ite .gt 310 63 718 44,
    .bin .mul 505 654,
    .bin .max 720 63,
    .bin .sub 721 95,
    .ite .gt 722 63 95 721,
    .ite .gt 310 63 723 45,
    .bin .mul 520 654,
    .bin .max 725 63,
    .bin .sub 726 95,
    .ite .gt 727 63 95 726,
    .ite .gt 310 63 728 46,
    .bin .mul 524 654,
    .bin .max 730 63,
    .bin .sub 731 95,
    .ite .gt 732 63 95 731,
    .ite .gt 310 63 733 47,
    .ite .gt 310 63 79 48,
    .ite .gt 310 63 63 95,
    .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976,
    .lit 0x3e7ad7f29abcaf48 (944473296573929) 9444732965739290427392,
    .lit 0x3d719799812dea11 (4951760157141521) 4951760157141521099596496896],
  [311, 326, 341, 356, 371, 386, 401, 416, 431, 446, 461, 476, 491, 506, 521, 525, 533, 541, 549, 557, 565, 573, 581, 589, 597, 605, 613, 621, 629, 637, 645, 653, 659, 664, 669, 674, 679, 684, 689, 694, 699, 704, 709, 714, 719, 724, 729, 734, 735, 736], [⟨.ge, 0, 97⟩, ⟨.le, 0, 96⟩, ⟨.ge, 1, 97⟩, ⟨.le, 1, 96⟩, ⟨.ge, 2, 97⟩, ⟨.le, 2, 96⟩, ⟨.ge, 3, 97⟩, ⟨.le, 3, 96⟩, ⟨.ge, 4, 97⟩, ⟨.le, 4, 96⟩, ⟨.ge, 5, 97⟩, ⟨.le, 5, 96⟩, ⟨.ge, 6, 97⟩, ⟨.le, 6, 96⟩, ⟨.ge, 7, 97⟩, ⟨.le, 7, 96⟩, ⟨.ge, 8, 97⟩, ⟨.le, 8, 96⟩, ⟨.ge, 9, 97⟩, ⟨.le, 9, 96⟩, ⟨.ge, 10, 97⟩, ⟨.le, 10, 96⟩, ⟨.ge, 11, 97⟩, ⟨.le, 11, 96⟩, ⟨.ge, 12, 97⟩, ⟨.le, 12, 96⟩, ⟨.ge, 13, 97⟩, ⟨.le, 13, 96⟩, ⟨.ge, 14, 97⟩, ⟨.le, 14, 96⟩, ⟨.ge, 15, 97⟩, ⟨.le, 15, 96⟩, ⟨.ge, 49, 63⟩, ⟨.le, 49, 63⟩, ⟨.ge, 50, 95⟩, ⟨.le, 50, 165⟩, ⟨.ge, 51, 168⟩, ⟨.le, 51, 171⟩, ⟨.ge, 52, 174⟩, ⟨.le, 52, 177⟩, ⟨.ge, 53, 174⟩, ⟨.le, 53, 177⟩, ⟨.ge, 54, 737⟩, ⟨.le, 54, 165⟩, ⟨.ge, 55, 737⟩, ⟨.le, 55, 165⟩, ⟨.ge, 56, 738⟩, ⟨.le, 56, 95⟩, ⟨.ge, 57, 739⟩, ⟨.le, 57, 168⟩, ⟨.ge, 58, 63⟩, ⟨.le, 58, 174⟩]⟩

def B0 : List Node := [.bin .sub 50 58, .bin .sub 58 50, .bin .mul 54 60, .bin .mul 55 60, .lit 0x0000000000000000 (0) 1, .ite .gt 59 63 61 62, .una .neg 0, .una .rcp 52, .bin .mul 0 66, .bin .mul 54 67, .bin .sub 0 51, .una .rcp 53, .bin .mul 69 70, .bin .mul 55 71, .ite .gt 69 63 72 63, .ite .gt 65 63 68 73, .bin .sub 64 74, .lit 0x3fe0000000000000 (1) 2, .bin .mul 56 76, .una .rcp 77, .bin .mul 75 78, .una .neg 1, .bin .mul 1 66, .bin .mul 54 81, .bin .sub 1 51]
def B1 : List Node := [.bin .mul 70 83, .bin .mul 55 84, .ite .gt 83 63 85 63, .ite .gt 80 63 82 86, .bin .sub 74 87, .una .rcp 56, .bin .mul 88 89, .bin .sub 79 90, .bin .mul 89 91, .bin .mul 57 92, .bin .add 0 93, .lit 0x3ff0000000000000 (1) 1, .lit 0x42374876e8000000 (100000000000) 1, .lit 0xc2374876e8000000 (-100000000000) 1, .bin .sub 97 0, .ite .gt 98 63 95 63, .bin .sub 95 99, .bin .sub 0 96, .ite .gt 101 63 63 100, .bin .sub 97 1, .ite .gt 103 63 63 102, .bin .sub 1 96, .ite .gt 105 63 63 104, .bin .sub 97 2, .ite .gt 107 63 63 106]
def B2 : List Node := [.bin .sub 2 96, .ite .gt 109 63 63 108, .bin .sub 97 3, .ite .gt 111 63 63 110, .bin .sub 3 96, .ite .gt 113 63 63 112, .bin .sub 97 4, .ite .gt 115 63 63 114, .bin .sub 4 96, .ite .gt 117 63 63 116, .bin .sub 97 5, .ite .gt 119 63 63 118, .bin .sub 5 96, .ite .gt 121 63 63 120, .bin .sub 97 6, .ite .gt 123 63 63 122, .bin .sub 6 96, .ite .gt 125 63 63 124, .bin .sub 97 7, .ite .gt 127 63 63 126, .bin .sub 7 96, .ite .gt 129 63 63 128, .bin .sub 97 8, .ite .gt 131 63 63 130, .bin .sub 8 96]
def B3 : List Node := [.ite .gt 133 63 63 132, .bin .sub 97 9, .ite .gt 135 63 63 134, .bin .sub 9 96, .ite .gt 137 63 63 136, .bin .sub 97 10, .ite .gt 139 63 63 138, .bin .sub 10 96, .ite .gt 141 63 63 140, .bin .sub 97 11, .ite .gt 143 63 63 142, .bin .sub 11 96, .ite .gt 145 63 63 144, .bin .sub 97 12, .ite .gt 147 63 63 146, .bin .sub 12 96, .ite .gt 149 63 63 148, .bin .sub 97 13, .ite .gt 151 63 63 150, .bin .sub 13 96, .ite .gt 153 63 63 152, .bin .sub 97 14, .ite .gt 155 63 63 154, .bin .sub 14 96, .ite .gt 157 63 63 156]
def B4 : List Node := [.bin .sub 97 15, .ite .gt 159 63 63 158, .bin .sub 15 96, .ite .gt 161 63 63 160, .bin .sub 95 50, .ite .gt 163 63 63 162, .lit 0x40b3880000000000 (5000) 1, .bin .sub 50 165, .ite .gt 166 63 63 164, .lit 0x40f86a0000000000 (100000) 1, .bin .sub 168 51, .ite .gt 169 63 63 167, .lit 0x42274876e8000000 (50000000000) 1, .bin .sub 51 171, .ite .gt 172 63 63 170, .lit 0x40c3880000000000 (10000) 1, .bin .sub 174 52, .ite .gt 175 63 63 173, .lit 0x4197d78400000000 (100000000) 1, .bin .sub 52 177, .ite .gt 178 63 63 176, .bin .sub 174 53, .ite .gt 180 63 63 179, .bin .sub 53 177, .ite .gt 182 63 63 181]
def B5 : List Node := [.lit 0x3f50624dd2f1a9fc (1) 1000, .bin .sub 184 54, .ite .gt 185 63 63 183, .bin .sub 54 165, .ite .gt 187 63 63 186, .bin .sub 184 55, .ite .gt 189 63 63 188, .bin .sub 55 165, .ite .gt 191 63 63 190, .lit 0x3e7ad7f29abcaf48 (1) 10000000, .bin .sub 193 56, .ite .gt 194 63 63 192, .bin .sub 56 95, .ite .gt 196 63 63 195, .lit 0x3d719799812dea11 (1) 1000000000000, .bin .sub 198 57, .ite .gt 199 63 63 197, .bin .sub 57 168, .ite .gt 201 63 63 200, .una .neg 58, .ite .gt 203 63 63 202, .bin .sub 58 174, .ite .gt 205 63 63 204, .lit 0x4008000000000000 (3) 1, .bin .mul 57 207]
def B6 : List Node := [.bin .mul 54 66, .bin .mul 55 70, .bin .sub 209 210, .ite .gt 211 63 209 210, .bin .mul 208 212, .bin .mul 56 56, .bin .sub 213 214, .ite .gt 215 63 95 63, .bin .sub 95 216, .ite .gt 206 63 217 63, .una .neg 52, .bin .mul 50 219, .bin .sub 220 0, .ite .gt 221 63 63 218, .bin .sub 220 1, .ite .gt 223 63 63 222, .bin .sub 220 2, .ite .gt 225 63 63 224, .bin .sub 220 3, .ite .gt 227 63 63 226, .bin .sub 220 4, .ite .gt 229 63 63 228, .bin .sub 220 5, .ite .gt 231 63 63 230, .bin .sub 220 6]
def B7 : List Node := [.ite .gt 233 63 63 232, .bin .sub 220 7, .ite .gt 235 63 63 234, .bin .sub 220 8, .ite .gt 237 63 63 236, .bin .sub 220 9, .ite .gt 239 63 63 238, .bin .sub 220 10, .ite .gt 241 63 63 240, .bin .sub 220 11, .ite .gt 243 63 63 242, .bin .sub 220 12, .ite .gt 245 63 63 244, .bin .sub 220 13, .ite .gt 247 63 63 246, .bin .sub 220 14, .ite .gt 249 63 63 248, .bin .sub 220 15, .ite .gt 251 63 63 250, .una .abs 0, .una .abs 1, .bin .add 253 254, .una .abs 2, .bin .add 255 256, .una .abs 3]
def B8 : List Node := [.bin .add 257 258, .una .abs 4, .bin .add 259 260, .una .abs 5, .bin .add 261 262, .una .abs 6, .bin .add 263 264, .una .abs 7, .bin .add 265 266, .una .abs 8, .bin .add 267 268, .una .abs 9, .bin .add 269 270, .una .abs 10, .bin .add 271 272, .una .abs 11, .bin .add 273 274, .una .abs 12, .bin .add 275 276, .una .abs 13, .bin .add 277 278, .una .abs 14, .bin .add 279 280, .una .abs 15, .bin .add 281 282]
def B9 : List Node := [.una .abs 49, .bin .add 283 284, .una .abs 50, .bin .add 285 286, .una .abs 51, .bin .add 287 288, .una .abs 52, .bin .add 289 290, .una .abs 53, .bin .add 291 292, .una .abs 54, .bin .add 293 294, .una .abs 55, .bin .add 295 296, .una .abs 56, .bin .add 297 298, .una .abs 57, .bin .add 299 300, .una .abs 58, .bin .add 301 302, .lit 0x7e37e43c8800759c (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 1, .bin .sub 304 303, .ite .gt 305 63 95 63, .una .neg 49, .ite .gt 307 63 63 306]
def B10 : List Node := [.ite .gt 49 63 63 308, .ite .gt 309 63 252 63, .ite .gt 310 63 94 0, .una .neg 2, .bin .mul 2 66, .bin .mul 54 313, .bin .sub 2 51, .bin .mul 70 315, .bin .mul 55 316, .ite .gt 315 63 317 63, .ite .gt 312 63 314 318, .bin .sub 87 319, .bin .mul 89 320, .bin .sub 90 321, .bin .mul 89 322, .bin .mul 57 323, .bin .add 1 324, .ite .gt 310 63 325 1, .una .neg 3, .bin .mul 3 66, .bin .mul 54 328, .bin .sub 3 51, .bin .mul 70 330, .bin .mul 55 331, .ite .gt 330 63 332 63]
def B11 : List Node := [.ite .gt 327 63 329 333, .bin .sub 319 334, .bin .mul 89 335, .bin .sub 321 336, .bin .mul 89 337, .bin .mul 57 338, .bin .add 2 339, .ite .gt 310 63 340 2, .una .neg 4, .bin .mul 4 66, .bin .mul 54 343, .bin .sub 4 51, .bin .mul 70 345, .bin .mul 55 346, .ite .gt 345 63 347 63, .ite .gt 342 63 344 348, .bin .sub 334 349, .bin .mul 89 350, .bin .sub 336 351, .bin .mul 89 352, .bin .mul 57 353, .bin .add 3 354, .ite .gt 310 63 355 3, .una .neg 5, .bin .mul 5 66]
def B12 : List Node := [.bin .mul 54 358, .bin .sub 5 51, .bin .mul 70 360, .bin .mul 55 361, .ite .gt 360 63 362 63, .ite .gt 357 63 359 363, .bin .sub 349 364, .bin .mul 89 365, .bin .sub 351 366, .bin .mul 89 367, .bin .mul 57 368, .bin .add 4 369, .ite .gt 310 63 370 4, .una .neg 6, .bin .mul 6 66, .bin .mul 54 373, .bin .sub 6 51, .bin .mul 70 375, .bin .mul 55 376, .ite .gt 375 63 377 63, .ite .gt 372 63 374 378, .bin .sub 364 379, .bin .mul 89 380, .bin .sub 366 381, .bin .mul 89 382]
def B13 : List Node := [.bin .mul 57 383, .bin .add 5 384, .ite .gt 310 63 385 5, .una .neg 7, .bin .mul 7 66, .bin .mul 54 388, .bin .sub 7 51, .bin .mul 70 390, .bin .mul 55 391, .ite .gt 390 63 392 63, .ite .gt 387 63 389 393, .bin .sub 379 394, .bin .mul 89 395, .bin .sub 381 396, .bin .mul 89 397, .bin .mul 57 398, .bin .add 6 399, .ite .gt 310 63 400 6, .una .neg 8, .bin .mul 8 66, .bin .mul 54 403, .bin .sub 8 51, .bin .mul 70 405, .bin .mul 55 406, .ite .gt 405 63 407 63]
def B14 : List Node := [.ite .gt 402 63 404 408, .bin .sub 394 409, .bin .mul 89 410, .bin .sub 396 411, .bin .mul 89 412, .bin .mul 57 413, .bin .add 7 414, .ite .gt 310 63 415 7, .una .neg 9, .bin .mul 9 66, .bin .mul 54 418, .bin .sub 9 51, .bin .mul 70 420, .bin .mul 55 421, .ite .gt 420 63 422 63, .ite .gt 417 63 419 423, .bin .sub 409 424, .bin .mul 89 425, .bin .sub 411 426, .bin .mul 89 427, .bin .mul 57 428, .bin .add 8 429, .ite .gt 310 63 430 8, .una .neg 10, .bin .mul 10 66]
def B15 : List Node := [.bin .mul 54 433, .bin .sub 10 51, .bin .mul 70 435, .bin .mul 55 436, .ite .gt 435 63 437 63, .ite .gt 432 63 434 438, .bin .sub 424 439, .bin .mul 89 440, .bin .sub 426 441, .bin .mul 89 442, .bin .mul 57 443, .bin .add 9 444, .ite .gt 310 63 445 9, .una .neg 11, .bin .mul 11 66, .bin .mul 54 448, .bin .sub 11 51, .bin .mul 70 450, .bin .mul 55 451, .ite .gt 450 63 452 63, .ite .gt 447 63 449 453, .bin .sub 439 454, .bin .mul 89 455, .bin .sub 441 456, .bin .mul 89 457]
def B16 : List Node := [.bin .mul 57 458, .bin .add 10 459, .ite .gt 310 63 460 10, .una .neg 12, .bin .mul 12 66, .bin .mul 54 463, .bin .sub 12 51, .bin .mul 70 465, .bin .mul 55 466, .ite .gt 465 63 467 63, .ite .gt 462 63 464 468, .bin .sub 454 469, .bin .mul 89 470, .bin .sub 456 471, .bin .mul 89 472, .bin .mul 57 473, .bin .add 11 474, .ite .gt 310 63 475 11, .una .neg 13, .bin .mul 13 66, .bin .mul 54 478, .bin .sub 13 51, .bin .mul 70 480, .bin .mul 55 481, .ite .gt 480 63 482 63]
def B17 : List Node := [.ite .gt 477 63 479 483, .bin .sub 469 484, .bin .mul 89 485, .bin .sub 471 486, .bin .mul 89 487, .bin .mul 57 488, .bin .add 12 489, .ite .gt 310 63 490 12, .una .neg 14, .bin .mul 14 66, .bin .mul 54 493, .bin .sub 14 51, .bin .mul 70 495, .bin .mul 55 496, .ite .gt 495 63 497 63, .ite .gt 492 63 494 498, .bin .sub 484 499, .bin .mul 89 500, .bin .sub 486 501, .bin .mul 89 502, .bin .mul 57 503, .bin .add 13 504, .ite .gt 310 63 505 13, .una .neg 15, .bin .mul 15 66]
def B18 : List Node := [.bin .mul 54 508, .bin .sub 15 51, .bin .mul 70 510, .bin .mul 55 511, .ite .gt 510 63 512 63, .ite .gt 507 63 509 513, .bin .sub 499 514, .bin .mul 89 515, .bin .sub 501 516, .bin .mul 89 517, .bin .mul 57 518, .bin .add 14 519, .ite .gt 310 63 520 14, .bin .mul 89 516, .bin .mul 57 522, .bin .add 15 523, .ite .gt 310 63 524 15, .una .neg 94, .bin .mul 66 94, .bin .sub 94 51, .bin .mul 70 528, .ite .gt 528 63 529 63, .ite .gt 526 63 527 530, .bin .add 50 531, .ite .gt 310 63 532 16]
def B19 : List Node := [.una .neg 325, .bin .mul 66 325, .bin .sub 325 51, .bin .mul 70 536, .ite .gt 536 63 537 63, .ite .gt 534 63 535 538, .bin .add 50 539, .ite .gt 310 63 540 17, .una .neg 340, .bin .mul 66 340, .bin .sub 340 51, .bin .mul 70 544, .ite .gt 544 63 545 63, .ite .gt 542 63 543 546, .bin .add 50 547, .ite .gt 310 63 548 18, .una .neg 355, .bin .mul 66 355, .bin .sub 355 51, .bin .mul 70 552, .ite .gt 552 63 553 63, .ite .gt 550 63 551 554, .bin .add 50 555, .ite .gt 310 63 556 19, .una .neg 370]
def B20 : List Node := [.bin .mul 66 370, .bin .sub 370 51, .bin .mul 70 560, .ite .gt 560 63 561 63, .ite .gt 558 63 559 562, .bin .add 50 563, .ite .gt 310 63 564 20, .una .neg 385, .bin .mul 66 385, .bin .sub 385 51, .bin .mul 70 568, .ite .gt 568 63 569 63, .ite .gt 566 63 567 570, .bin .add 50 571, .ite .gt 310 63 572 21, .una .neg 400, .bin .mul 66 400, .bin .sub 400 51, .bin .mul 70 576, .ite .gt 576 63 577 63, .ite .gt 574 63 575 578, .bin .add 50 579, .ite .gt 310 63 580 22, .una .neg 415, .bin .mul 66 415]
def B21 : List Node := [.bin .sub 415 51, .bin .mul 70 584, .ite .gt 584 63 585 63, .ite .gt 582 63 583 586, .bin .add 50 587, .ite .gt 310 63 588 23, .una .neg 430, .bin .mul 66 430, .bin .sub 430 51, .bin .mul 70 592, .ite .gt 592 63 593 63, .ite .gt 590 63 591 594, .bin .add 50 595, .ite .gt 310 63 596 24, .una .neg 445, .bin .mul 66 445, .bin .sub 445 51, .bin .mul 70 600, .ite .gt 600 63 601 63, .ite .gt 598 63 599 602, .bin .add 50 603, .ite .gt 310 63 604 25, .una .neg 460, .bin .mul 66 460, .bin .sub 460 51]
def B22 : List Node := [.bin .mul 70 608, .ite .gt 608 63 609 63, .ite .gt 606 63 607 610, .bin .add 50 611, .ite .gt 310 63 612 26, .una .neg 475, .bin .mul 66 475, .bin .sub 475 51, .bin .mul 70 616, .ite .gt 616 63 617 63, .ite .gt 614 63 615 618, .bin .add 50 619, .ite .gt 310 63 620 27, .una .neg 490, .bin .mul 66 490, .bin .sub 490 51, .bin .mul 70 624, .ite .gt 624 63 625 63, .ite .gt 622 63 623 626, .bin .add 50 627, .ite .gt 310 63 628 28, .una .neg 505, .bin .mul 66 505, .bin .sub 505 51, .bin .mul 70 632]
def B23 : List Node := [.ite .gt 632 63 633 63, .ite .gt 630 63 631 634, .bin .add 50 635, .ite .gt 310 63 636 29, .una .neg 520, .bin .mul 66 520, .bin .sub 520 51, .bin .mul 70 640, .ite .gt 640 63 641 63, .ite .gt 638 63 639 642, .bin .add 50 643, .ite .gt 310 63 644 30, .una .neg 524, .bin .mul 66 524, .bin .sub 524 51, .bin .mul 70 648, .ite .gt 648 63 649 63, .ite .gt 646 63 647 650, .bin .add 50 651, .ite .gt 310 63 652 31, .una .rcp 51, .bin .mul 94 654, .bin .max 655 63, .bin .sub 656 95, .ite .gt 657 63 95 656]
def B24 : List Node := [.ite .gt 310 63 658 32, .bin .mul 325 654, .bin .max 660 63, .bin .sub 661 95, .ite .gt 662 63 95 661, .ite .gt 310 63 663 33, .bin .mul 340 654, .bin .max 665 63, .bin .sub 666 95, .ite .gt 667 63 95 666, .ite .gt 310 63 668 34, .bin .mul 355 654, .bin .max 670 63, .bin .sub 671 95, .ite .gt 672 63 95 671, .ite .gt 310 63 673 35, .bin .mul 370 654, .bin .max 675 63, .bin .sub 676 95, .ite .gt 677 63 95 676, .ite .gt 310 63 678 36, .bin .mul 385 654, .bin .max 680 63, .bin .sub 681 95, .ite .gt 682 63 95 681]
def B25 : List Node := [.ite .gt 310 63 683 37, .bin .mul 400 654, .bin .max 685 63, .bin .sub 686 95, .ite .gt 687 63 95 686, .ite .gt 310 63 688 38, .bin .mul 415 654, .bin .max 690 63, .bin .sub 691 95, .ite .gt 692 63 95 691, .ite .gt 310 63 693 39, .bin .mul 430 654, .bin .max 695 63, .bin .sub 696 95, .ite .gt 697 63 95 696, .ite .gt 310 63 698 40, .bin .mul 445 654, .bin .max 700 63, .bin .sub 701 95, .ite .gt 702 63 95 701, .ite .gt 310 63 703 41, .bin .mul 460 654, .bin .max 705 63, .bin .sub 706 95, .ite .gt 707 63 95 706]
def B26 : List Node := [.ite .gt 310 63 708 42, .bin .mul 475 654, .bin .max 710 63, .bin .sub 711 95, .ite .gt 712 63 95 711, .ite .gt 310 63 713 43, .bin .mul 490 654, .bin .max 715 63, .bin .sub 716 95, .ite .gt 717 63 95 716, .ite .gt 310 63 718 44, .bin .mul 505 654, .bin .max 720 63, .bin .sub 721 95, .ite .gt 722 63 95 721, .ite .gt 310 63 723 45, .bin .mul 520 654, .bin .max 725 63, .bin .sub 726 95, .ite .gt 727 63 95 726, .ite .gt 310 63 728 46, .bin .mul 524 654, .bin .max 730 63, .bin .sub 731 95, .ite .gt 732 63 95 731]
def B27 : List Node := [.ite .gt 310 63 733 47, .ite .gt 310 63 79 48, .ite .gt 310 63 63 95, .lit 0x3f50624dd2f1a9fc (1152921504606847) 1152921504606846976, .lit 0x3e7ad7f29abcaf48 (944473296573929) 9444732965739290427392, .lit 0x3d719799812dea11 (4951760157141521) 4951760157141521099596496896]
def T27 : List Node := B27
def T26 : List Node := B26 ++ T27
def T25 : List Node := B25 ++ T26
def T24 : List Node := B24 ++ T25
def T23 : List Node := B23 ++ T24
def T22 : List Node := B22 ++ T23
def T21 : List Node := B21 ++ T22
def T20 : List Node := B20 ++ T21
def T19 : List Node := B19 ++ T20
def T18 : List Node := B18 ++ T19
def T17 : List Node := B17 ++ T18
def T16 : List Node := B16 ++ T17
def T15 : List Node := B15 ++ T16
def T14 : List Node := B14 ++ T15
def T13 : List Node := B13 ++ T14
def T12 : List Node := B12 ++ T13
def T11 : List Node := B11 ++ T12
def T10 : List Node := B10 ++ T11
def T9 : List Node := B9 ++ T10
def T8 : List Node := B8 ++ T9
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
  state : ∀ k < 50, f k = s k
  input : ∀ k < 9, f (50 + k) = u k
  rows : Rows f T0 59
theorem eqs (s u : ℕ → ℝ) : Eqs s u (prog.valR s u) :=
  ⟨fun _ h => Graph.valR_state wf s u h, fun _ h => Graph.valR_inp wf s u h, split ▸ rows_all wf s u⟩
variable {s u f : ℕ → ℝ}
theorem a0 (E : Eqs s u f) : Rows f T0 59 := E.rows
theorem k0 (E : Eqs s u f) : Rows f B0 59 ∧ Rows f T1 84 := rows_append B0 T1 59 (a0 E)
theorem a1 (E : Eqs s u f) : Rows f T1 84 := (k0 E).2
theorem k1 (E : Eqs s u f) : Rows f B1 84 ∧ Rows f T2 109 := rows_append B1 T2 84 (a1 E)
theorem a2 (E : Eqs s u f) : Rows f T2 109 := (k1 E).2
theorem k2 (E : Eqs s u f) : Rows f B2 109 ∧ Rows f T3 134 := rows_append B2 T3 109 (a2 E)
theorem a3 (E : Eqs s u f) : Rows f T3 134 := (k2 E).2
theorem k3 (E : Eqs s u f) : Rows f B3 134 ∧ Rows f T4 159 := rows_append B3 T4 134 (a3 E)
theorem a4 (E : Eqs s u f) : Rows f T4 159 := (k3 E).2
theorem k4 (E : Eqs s u f) : Rows f B4 159 ∧ Rows f T5 184 := rows_append B4 T5 159 (a4 E)
theorem a5 (E : Eqs s u f) : Rows f T5 184 := (k4 E).2
theorem k5 (E : Eqs s u f) : Rows f B5 184 ∧ Rows f T6 209 := rows_append B5 T6 184 (a5 E)
theorem a6 (E : Eqs s u f) : Rows f T6 209 := (k5 E).2
theorem k6 (E : Eqs s u f) : Rows f B6 209 ∧ Rows f T7 234 := rows_append B6 T7 209 (a6 E)
theorem a7 (E : Eqs s u f) : Rows f T7 234 := (k6 E).2
theorem k7 (E : Eqs s u f) : Rows f B7 234 ∧ Rows f T8 259 := rows_append B7 T8 234 (a7 E)
theorem a8 (E : Eqs s u f) : Rows f T8 259 := (k7 E).2
theorem k8 (E : Eqs s u f) : Rows f B8 259 ∧ Rows f T9 284 := rows_append B8 T9 259 (a8 E)
theorem a9 (E : Eqs s u f) : Rows f T9 284 := (k8 E).2
theorem k9 (E : Eqs s u f) : Rows f B9 284 ∧ Rows f T10 309 := rows_append B9 T10 284 (a9 E)
theorem a10 (E : Eqs s u f) : Rows f T10 309 := (k9 E).2
theorem k10 (E : Eqs s u f) : Rows f B10 309 ∧ Rows f T11 334 := rows_append B10 T11 309 (a10 E)
theorem a11 (E : Eqs s u f) : Rows f T11 334 := (k10 E).2
theorem k11 (E : Eqs s u f) : Rows f B11 334 ∧ Rows f T12 359 := rows_append B11 T12 334 (a11 E)
theorem a12 (E : Eqs s u f) : Rows f T12 359 := (k11 E).2
theorem k12 (E : Eqs s u f) : Rows f B12 359 ∧ Rows f T13 384 := rows_append B12 T13 359 (a12 E)
theorem a13 (E : Eqs s u f) : Rows f T13 384 := (k12 E).2
theorem k13 (E : Eqs s u f) : Rows f B13 384 ∧ Rows f T14 409 := rows_append B13 T14 384 (a13 E)
theorem a14 (E : Eqs s u f) : Rows f T14 409 := (k13 E).2
theorem k14 (E : Eqs s u f) : Rows f B14 409 ∧ Rows f T15 434 := rows_append B14 T15 409 (a14 E)
theorem a15 (E : Eqs s u f) : Rows f T15 434 := (k14 E).2
theorem k15 (E : Eqs s u f) : Rows f B15 434 ∧ Rows f T16 459 := rows_append B15 T16 434 (a15 E)
theorem a16 (E : Eqs s u f) : Rows f T16 459 := (k15 E).2
theorem k16 (E : Eqs s u f) : Rows f B16 459 ∧ Rows f T17 484 := rows_append B16 T17 459 (a16 E)
theorem a17 (E : Eqs s u f) : Rows f T17 484 := (k16 E).2
theorem k17 (E : Eqs s u f) : Rows f B17 484 ∧ Rows f T18 509 := rows_append B17 T18 484 (a17 E)
theorem a18 (E : Eqs s u f) : Rows f T18 509 := (k17 E).2
theorem k18 (E : Eqs s u f) : Rows f B18 509 ∧ Rows f T19 534 := rows_append B18 T19 509 (a18 E)
theorem a19 (E : Eqs s u f) : Rows f T19 534 := (k18 E).2
theorem k19 (E : Eqs s u f) : Rows f B19 534 ∧ Rows f T20 559 := rows_append B19 T20 534 (a19 E)
theorem a20 (E : Eqs s u f) : Rows f T20 559 := (k19 E).2
theorem k20 (E : Eqs s u f) : Rows f B20 559 ∧ Rows f T21 584 := rows_append B20 T21 559 (a20 E)
theorem a21 (E : Eqs s u f) : Rows f T21 584 := (k20 E).2
theorem k21 (E : Eqs s u f) : Rows f B21 584 ∧ Rows f T22 609 := rows_append B21 T22 584 (a21 E)
theorem a22 (E : Eqs s u f) : Rows f T22 609 := (k21 E).2
theorem k22 (E : Eqs s u f) : Rows f B22 609 ∧ Rows f T23 634 := rows_append B22 T23 609 (a22 E)
theorem a23 (E : Eqs s u f) : Rows f T23 634 := (k22 E).2
theorem k23 (E : Eqs s u f) : Rows f B23 634 ∧ Rows f T24 659 := rows_append B23 T24 634 (a23 E)
theorem a24 (E : Eqs s u f) : Rows f T24 659 := (k23 E).2
theorem k24 (E : Eqs s u f) : Rows f B24 659 ∧ Rows f T25 684 := rows_append B24 T25 659 (a24 E)
theorem a25 (E : Eqs s u f) : Rows f T25 684 := (k24 E).2
theorem k25 (E : Eqs s u f) : Rows f B25 684 ∧ Rows f T26 709 := rows_append B25 T26 684 (a25 E)
theorem a26 (E : Eqs s u f) : Rows f T26 709 := (k25 E).2
theorem k26 (E : Eqs s u f) : Rows f B26 709 ∧ Rows f T27 734 := rows_append B26 T27 709 (a26 E)
theorem a27 (E : Eqs s u f) : Rows f T27 734 := (k26 E).2
theorem S0 (E : Eqs s u f) : f 59 = f 50 - f 58 ∧ f 60 = f 58 - f 50 ∧ f 61 = f 54 * f 60 ∧ f 62 = f 55 * f 60 ∧ f 63 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 64 = sel (f 63 < f 59) (f 61) (f 62) ∧ f 65 = -f 0 ∧ f 66 = (f 52)⁻¹ ∧ f 67 = f 0 * f 66 ∧ f 68 = f 54 * f 67 ∧ f 69 = f 0 - f 51 ∧ f 70 = (f 53)⁻¹ ∧ f 71 = f 69 * f 70 ∧ f 72 = f 55 * f 71 ∧ f 73 = sel (f 63 < f 69) (f 72) (f 63) ∧ f 74 = sel (f 63 < f 65) (f 68) (f 73) ∧ f 75 = f 64 - f 74 ∧ f 76 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ∧ f 77 = f 56 * f 76 ∧ f 78 = (f 77)⁻¹ ∧ f 79 = f 75 * f 78 ∧ f 80 = -f 1 ∧ f 81 = f 1 * f 66 ∧ f 82 = f 54 * f 81 ∧ f 83 = f 1 - f 51 ∧ True := (k0 E).1
theorem r59 (E : Eqs s u f) : f 59 = f 50 - f 58 := (S0 E).1
theorem r60 (E : Eqs s u f) : f 60 = f 58 - f 50 := (S0 E).2.1
theorem r61 (E : Eqs s u f) : f 61 = f 54 * f 60 := (S0 E).2.2.1
theorem r62 (E : Eqs s u f) : f 62 = f 55 * f 60 := (S0 E).2.2.2.1
theorem r63 (E : Eqs s u f) : f 63 = (((0) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S0 E).2.2.2.2.1
theorem r64 (E : Eqs s u f) : f 64 = sel (f 63 < f 59) (f 61) (f 62) := (S0 E).2.2.2.2.2.1
theorem r65 (E : Eqs s u f) : f 65 = -f 0 := (S0 E).2.2.2.2.2.2.1
theorem r66 (E : Eqs s u f) : f 66 = (f 52)⁻¹ := (S0 E).2.2.2.2.2.2.2.1
theorem r67 (E : Eqs s u f) : f 67 = f 0 * f 66 := (S0 E).2.2.2.2.2.2.2.2.1
theorem r68 (E : Eqs s u f) : f 68 = f 54 * f 67 := (S0 E).2.2.2.2.2.2.2.2.2.1
theorem r69 (E : Eqs s u f) : f 69 = f 0 - f 51 := (S0 E).2.2.2.2.2.2.2.2.2.2.1
theorem r70 (E : Eqs s u f) : f 70 = (f 53)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r71 (E : Eqs s u f) : f 71 = f 69 * f 70 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r72 (E : Eqs s u f) : f 72 = f 55 * f 71 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r73 (E : Eqs s u f) : f 73 = sel (f 63 < f 69) (f 72) (f 63) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r74 (E : Eqs s u f) : f 74 = sel (f 63 < f 65) (f 68) (f 73) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r75 (E : Eqs s u f) : f 75 = f 64 - f 74 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r76 (E : Eqs s u f) : f 76 = (((1) : ℤ) : ℝ) / ((2 : ℕ) : ℝ) := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r77 (E : Eqs s u f) : f 77 = f 56 * f 76 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r78 (E : Eqs s u f) : f 78 = (f 77)⁻¹ := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r79 (E : Eqs s u f) : f 79 = f 75 * f 78 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r80 (E : Eqs s u f) : f 80 = -f 1 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r81 (E : Eqs s u f) : f 81 = f 1 * f 66 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r82 (E : Eqs s u f) : f 82 = f 54 * f 81 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r83 (E : Eqs s u f) : f 83 = f 1 - f 51 := (S0 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S1 (E : Eqs s u f) : f 84 = f 70 * f 83 ∧ f 85 = f 55 * f 84 ∧ f 86 = sel (f 63 < f 83) (f 85) (f 63) ∧ f 87 = sel (f 63 < f 80) (f 82) (f 86) ∧ f 88 = f 74 - f 87 ∧ f 89 = (f 56)⁻¹ ∧ f 90 = f 88 * f 89 ∧ f 91 = f 79 - f 90 ∧ f 92 = f 89 * f 91 ∧ f 93 = f 57 * f 92 ∧ f 94 = f 0 + f 93 ∧ f 95 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 96 = (((100000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 97 = (((-100000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 98 = f 97 - f 0 ∧ f 99 = sel (f 63 < f 98) (f 95) (f 63) ∧ f 100 = f 95 - f 99 ∧ f 101 = f 0 - f 96 ∧ f 102 = sel (f 63 < f 101) (f 63) (f 100) ∧ f 103 = f 97 - f 1 ∧ f 104 = sel (f 63 < f 103) (f 63) (f 102) ∧ f 105 = f 1 - f 96 ∧ f 106 = sel (f 63 < f 105) (f 63) (f 104) ∧ f 107 = f 97 - f 2 ∧ f 108 = sel (f 63 < f 107) (f 63) (f 106) ∧ True := (k1 E).1
theorem r84 (E : Eqs s u f) : f 84 = f 70 * f 83 := (S1 E).1
theorem r85 (E : Eqs s u f) : f 85 = f 55 * f 84 := (S1 E).2.1
theorem r86 (E : Eqs s u f) : f 86 = sel (f 63 < f 83) (f 85) (f 63) := (S1 E).2.2.1
theorem r87 (E : Eqs s u f) : f 87 = sel (f 63 < f 80) (f 82) (f 86) := (S1 E).2.2.2.1
theorem r88 (E : Eqs s u f) : f 88 = f 74 - f 87 := (S1 E).2.2.2.2.1
theorem r89 (E : Eqs s u f) : f 89 = (f 56)⁻¹ := (S1 E).2.2.2.2.2.1
theorem r90 (E : Eqs s u f) : f 90 = f 88 * f 89 := (S1 E).2.2.2.2.2.2.1
theorem r91 (E : Eqs s u f) : f 91 = f 79 - f 90 := (S1 E).2.2.2.2.2.2.2.1
theorem r92 (E : Eqs s u f) : f 92 = f 89 * f 91 := (S1 E).2.2.2.2.2.2.2.2.1
theorem r93 (E : Eqs s u f) : f 93 = f 57 * f 92 := (S1 E).2.2.2.2.2.2.2.2.2.1
theorem r94 (E : Eqs s u f) : f 94 = f 0 + f 93 := (S1 E).2.2.2.2.2.2.2.2.2.2.1
theorem r95 (E : Eqs s u f) : f 95 = (((1) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r96 (E : Eqs s u f) : f 96 = (((100000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r97 (E : Eqs s u f) : f 97 = (((-100000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r98 (E : Eqs s u f) : f 98 = f 97 - f 0 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r99 (E : Eqs s u f) : f 99 = sel (f 63 < f 98) (f 95) (f 63) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r100 (E : Eqs s u f) : f 100 = f 95 - f 99 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r101 (E : Eqs s u f) : f 101 = f 0 - f 96 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r102 (E : Eqs s u f) : f 102 = sel (f 63 < f 101) (f 63) (f 100) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r103 (E : Eqs s u f) : f 103 = f 97 - f 1 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r104 (E : Eqs s u f) : f 104 = sel (f 63 < f 103) (f 63) (f 102) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r105 (E : Eqs s u f) : f 105 = f 1 - f 96 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r106 (E : Eqs s u f) : f 106 = sel (f 63 < f 105) (f 63) (f 104) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r107 (E : Eqs s u f) : f 107 = f 97 - f 2 := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r108 (E : Eqs s u f) : f 108 = sel (f 63 < f 107) (f 63) (f 106) := (S1 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S2 (E : Eqs s u f) : f 109 = f 2 - f 96 ∧ f 110 = sel (f 63 < f 109) (f 63) (f 108) ∧ f 111 = f 97 - f 3 ∧ f 112 = sel (f 63 < f 111) (f 63) (f 110) ∧ f 113 = f 3 - f 96 ∧ f 114 = sel (f 63 < f 113) (f 63) (f 112) ∧ f 115 = f 97 - f 4 ∧ f 116 = sel (f 63 < f 115) (f 63) (f 114) ∧ f 117 = f 4 - f 96 ∧ f 118 = sel (f 63 < f 117) (f 63) (f 116) ∧ f 119 = f 97 - f 5 ∧ f 120 = sel (f 63 < f 119) (f 63) (f 118) ∧ f 121 = f 5 - f 96 ∧ f 122 = sel (f 63 < f 121) (f 63) (f 120) ∧ f 123 = f 97 - f 6 ∧ f 124 = sel (f 63 < f 123) (f 63) (f 122) ∧ f 125 = f 6 - f 96 ∧ f 126 = sel (f 63 < f 125) (f 63) (f 124) ∧ f 127 = f 97 - f 7 ∧ f 128 = sel (f 63 < f 127) (f 63) (f 126) ∧ f 129 = f 7 - f 96 ∧ f 130 = sel (f 63 < f 129) (f 63) (f 128) ∧ f 131 = f 97 - f 8 ∧ f 132 = sel (f 63 < f 131) (f 63) (f 130) ∧ f 133 = f 8 - f 96 ∧ True := (k2 E).1
theorem r109 (E : Eqs s u f) : f 109 = f 2 - f 96 := (S2 E).1
theorem r110 (E : Eqs s u f) : f 110 = sel (f 63 < f 109) (f 63) (f 108) := (S2 E).2.1
theorem r111 (E : Eqs s u f) : f 111 = f 97 - f 3 := (S2 E).2.2.1
theorem r112 (E : Eqs s u f) : f 112 = sel (f 63 < f 111) (f 63) (f 110) := (S2 E).2.2.2.1
theorem r113 (E : Eqs s u f) : f 113 = f 3 - f 96 := (S2 E).2.2.2.2.1
theorem r114 (E : Eqs s u f) : f 114 = sel (f 63 < f 113) (f 63) (f 112) := (S2 E).2.2.2.2.2.1
theorem r115 (E : Eqs s u f) : f 115 = f 97 - f 4 := (S2 E).2.2.2.2.2.2.1
theorem r116 (E : Eqs s u f) : f 116 = sel (f 63 < f 115) (f 63) (f 114) := (S2 E).2.2.2.2.2.2.2.1
theorem r117 (E : Eqs s u f) : f 117 = f 4 - f 96 := (S2 E).2.2.2.2.2.2.2.2.1
theorem r118 (E : Eqs s u f) : f 118 = sel (f 63 < f 117) (f 63) (f 116) := (S2 E).2.2.2.2.2.2.2.2.2.1
theorem r119 (E : Eqs s u f) : f 119 = f 97 - f 5 := (S2 E).2.2.2.2.2.2.2.2.2.2.1
theorem r120 (E : Eqs s u f) : f 120 = sel (f 63 < f 119) (f 63) (f 118) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r121 (E : Eqs s u f) : f 121 = f 5 - f 96 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r122 (E : Eqs s u f) : f 122 = sel (f 63 < f 121) (f 63) (f 120) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r123 (E : Eqs s u f) : f 123 = f 97 - f 6 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r124 (E : Eqs s u f) : f 124 = sel (f 63 < f 123) (f 63) (f 122) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r125 (E : Eqs s u f) : f 125 = f 6 - f 96 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r126 (E : Eqs s u f) : f 126 = sel (f 63 < f 125) (f 63) (f 124) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r127 (E : Eqs s u f) : f 127 = f 97 - f 7 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r128 (E : Eqs s u f) : f 128 = sel (f 63 < f 127) (f 63) (f 126) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r129 (E : Eqs s u f) : f 129 = f 7 - f 96 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r130 (E : Eqs s u f) : f 130 = sel (f 63 < f 129) (f 63) (f 128) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r131 (E : Eqs s u f) : f 131 = f 97 - f 8 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r132 (E : Eqs s u f) : f 132 = sel (f 63 < f 131) (f 63) (f 130) := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r133 (E : Eqs s u f) : f 133 = f 8 - f 96 := (S2 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S3 (E : Eqs s u f) : f 134 = sel (f 63 < f 133) (f 63) (f 132) ∧ f 135 = f 97 - f 9 ∧ f 136 = sel (f 63 < f 135) (f 63) (f 134) ∧ f 137 = f 9 - f 96 ∧ f 138 = sel (f 63 < f 137) (f 63) (f 136) ∧ f 139 = f 97 - f 10 ∧ f 140 = sel (f 63 < f 139) (f 63) (f 138) ∧ f 141 = f 10 - f 96 ∧ f 142 = sel (f 63 < f 141) (f 63) (f 140) ∧ f 143 = f 97 - f 11 ∧ f 144 = sel (f 63 < f 143) (f 63) (f 142) ∧ f 145 = f 11 - f 96 ∧ f 146 = sel (f 63 < f 145) (f 63) (f 144) ∧ f 147 = f 97 - f 12 ∧ f 148 = sel (f 63 < f 147) (f 63) (f 146) ∧ f 149 = f 12 - f 96 ∧ f 150 = sel (f 63 < f 149) (f 63) (f 148) ∧ f 151 = f 97 - f 13 ∧ f 152 = sel (f 63 < f 151) (f 63) (f 150) ∧ f 153 = f 13 - f 96 ∧ f 154 = sel (f 63 < f 153) (f 63) (f 152) ∧ f 155 = f 97 - f 14 ∧ f 156 = sel (f 63 < f 155) (f 63) (f 154) ∧ f 157 = f 14 - f 96 ∧ f 158 = sel (f 63 < f 157) (f 63) (f 156) ∧ True := (k3 E).1
theorem r134 (E : Eqs s u f) : f 134 = sel (f 63 < f 133) (f 63) (f 132) := (S3 E).1
theorem r135 (E : Eqs s u f) : f 135 = f 97 - f 9 := (S3 E).2.1
theorem r136 (E : Eqs s u f) : f 136 = sel (f 63 < f 135) (f 63) (f 134) := (S3 E).2.2.1
theorem r137 (E : Eqs s u f) : f 137 = f 9 - f 96 := (S3 E).2.2.2.1
theorem r138 (E : Eqs s u f) : f 138 = sel (f 63 < f 137) (f 63) (f 136) := (S3 E).2.2.2.2.1
theorem r139 (E : Eqs s u f) : f 139 = f 97 - f 10 := (S3 E).2.2.2.2.2.1
theorem r140 (E : Eqs s u f) : f 140 = sel (f 63 < f 139) (f 63) (f 138) := (S3 E).2.2.2.2.2.2.1
theorem r141 (E : Eqs s u f) : f 141 = f 10 - f 96 := (S3 E).2.2.2.2.2.2.2.1
theorem r142 (E : Eqs s u f) : f 142 = sel (f 63 < f 141) (f 63) (f 140) := (S3 E).2.2.2.2.2.2.2.2.1
theorem r143 (E : Eqs s u f) : f 143 = f 97 - f 11 := (S3 E).2.2.2.2.2.2.2.2.2.1
theorem r144 (E : Eqs s u f) : f 144 = sel (f 63 < f 143) (f 63) (f 142) := (S3 E).2.2.2.2.2.2.2.2.2.2.1
theorem r145 (E : Eqs s u f) : f 145 = f 11 - f 96 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r146 (E : Eqs s u f) : f 146 = sel (f 63 < f 145) (f 63) (f 144) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r147 (E : Eqs s u f) : f 147 = f 97 - f 12 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r148 (E : Eqs s u f) : f 148 = sel (f 63 < f 147) (f 63) (f 146) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r149 (E : Eqs s u f) : f 149 = f 12 - f 96 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r150 (E : Eqs s u f) : f 150 = sel (f 63 < f 149) (f 63) (f 148) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r151 (E : Eqs s u f) : f 151 = f 97 - f 13 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r152 (E : Eqs s u f) : f 152 = sel (f 63 < f 151) (f 63) (f 150) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r153 (E : Eqs s u f) : f 153 = f 13 - f 96 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r154 (E : Eqs s u f) : f 154 = sel (f 63 < f 153) (f 63) (f 152) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r155 (E : Eqs s u f) : f 155 = f 97 - f 14 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r156 (E : Eqs s u f) : f 156 = sel (f 63 < f 155) (f 63) (f 154) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r157 (E : Eqs s u f) : f 157 = f 14 - f 96 := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r158 (E : Eqs s u f) : f 158 = sel (f 63 < f 157) (f 63) (f 156) := (S3 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S4 (E : Eqs s u f) : f 159 = f 97 - f 15 ∧ f 160 = sel (f 63 < f 159) (f 63) (f 158) ∧ f 161 = f 15 - f 96 ∧ f 162 = sel (f 63 < f 161) (f 63) (f 160) ∧ f 163 = f 95 - f 50 ∧ f 164 = sel (f 63 < f 163) (f 63) (f 162) ∧ f 165 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 166 = f 50 - f 165 ∧ f 167 = sel (f 63 < f 166) (f 63) (f 164) ∧ f 168 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 169 = f 168 - f 51 ∧ f 170 = sel (f 63 < f 169) (f 63) (f 167) ∧ f 171 = (((50000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 172 = f 51 - f 171 ∧ f 173 = sel (f 63 < f 172) (f 63) (f 170) ∧ f 174 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 175 = f 174 - f 52 ∧ f 176 = sel (f 63 < f 175) (f 63) (f 173) ∧ f 177 = (((100000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 178 = f 52 - f 177 ∧ f 179 = sel (f 63 < f 178) (f 63) (f 176) ∧ f 180 = f 174 - f 53 ∧ f 181 = sel (f 63 < f 180) (f 63) (f 179) ∧ f 182 = f 53 - f 177 ∧ f 183 = sel (f 63 < f 182) (f 63) (f 181) ∧ True := (k4 E).1
theorem r159 (E : Eqs s u f) : f 159 = f 97 - f 15 := (S4 E).1
theorem r160 (E : Eqs s u f) : f 160 = sel (f 63 < f 159) (f 63) (f 158) := (S4 E).2.1
theorem r161 (E : Eqs s u f) : f 161 = f 15 - f 96 := (S4 E).2.2.1
theorem r162 (E : Eqs s u f) : f 162 = sel (f 63 < f 161) (f 63) (f 160) := (S4 E).2.2.2.1
theorem r163 (E : Eqs s u f) : f 163 = f 95 - f 50 := (S4 E).2.2.2.2.1
theorem r164 (E : Eqs s u f) : f 164 = sel (f 63 < f 163) (f 63) (f 162) := (S4 E).2.2.2.2.2.1
theorem r165 (E : Eqs s u f) : f 165 = (((5000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.1
theorem r166 (E : Eqs s u f) : f 166 = f 50 - f 165 := (S4 E).2.2.2.2.2.2.2.1
theorem r167 (E : Eqs s u f) : f 167 = sel (f 63 < f 166) (f 63) (f 164) := (S4 E).2.2.2.2.2.2.2.2.1
theorem r168 (E : Eqs s u f) : f 168 = (((100000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.1
theorem r169 (E : Eqs s u f) : f 169 = f 168 - f 51 := (S4 E).2.2.2.2.2.2.2.2.2.2.1
theorem r170 (E : Eqs s u f) : f 170 = sel (f 63 < f 169) (f 63) (f 167) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r171 (E : Eqs s u f) : f 171 = (((50000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r172 (E : Eqs s u f) : f 172 = f 51 - f 171 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r173 (E : Eqs s u f) : f 173 = sel (f 63 < f 172) (f 63) (f 170) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r174 (E : Eqs s u f) : f 174 = (((10000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r175 (E : Eqs s u f) : f 175 = f 174 - f 52 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r176 (E : Eqs s u f) : f 176 = sel (f 63 < f 175) (f 63) (f 173) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r177 (E : Eqs s u f) : f 177 = (((100000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r178 (E : Eqs s u f) : f 178 = f 52 - f 177 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r179 (E : Eqs s u f) : f 179 = sel (f 63 < f 178) (f 63) (f 176) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r180 (E : Eqs s u f) : f 180 = f 174 - f 53 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r181 (E : Eqs s u f) : f 181 = sel (f 63 < f 180) (f 63) (f 179) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r182 (E : Eqs s u f) : f 182 = f 53 - f 177 := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r183 (E : Eqs s u f) : f 183 = sel (f 63 < f 182) (f 63) (f 181) := (S4 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S5 (E : Eqs s u f) : f 184 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) ∧ f 185 = f 184 - f 54 ∧ f 186 = sel (f 63 < f 185) (f 63) (f 183) ∧ f 187 = f 54 - f 165 ∧ f 188 = sel (f 63 < f 187) (f 63) (f 186) ∧ f 189 = f 184 - f 55 ∧ f 190 = sel (f 63 < f 189) (f 63) (f 188) ∧ f 191 = f 55 - f 165 ∧ f 192 = sel (f 63 < f 191) (f 63) (f 190) ∧ f 193 = (((1) : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) ∧ f 194 = f 193 - f 56 ∧ f 195 = sel (f 63 < f 194) (f 63) (f 192) ∧ f 196 = f 56 - f 95 ∧ f 197 = sel (f 63 < f 196) (f 63) (f 195) ∧ f 198 = (((1) : ℤ) : ℝ) / ((1000000000000 : ℕ) : ℝ) ∧ f 199 = f 198 - f 57 ∧ f 200 = sel (f 63 < f 199) (f 63) (f 197) ∧ f 201 = f 57 - f 168 ∧ f 202 = sel (f 63 < f 201) (f 63) (f 200) ∧ f 203 = -f 58 ∧ f 204 = sel (f 63 < f 203) (f 63) (f 202) ∧ f 205 = f 58 - f 174 ∧ f 206 = sel (f 63 < f 205) (f 63) (f 204) ∧ f 207 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 208 = f 57 * f 207 ∧ True := (k5 E).1
theorem r184 (E : Eqs s u f) : f 184 = (((1) : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := (S5 E).1
theorem r185 (E : Eqs s u f) : f 185 = f 184 - f 54 := (S5 E).2.1
theorem r186 (E : Eqs s u f) : f 186 = sel (f 63 < f 185) (f 63) (f 183) := (S5 E).2.2.1
theorem r187 (E : Eqs s u f) : f 187 = f 54 - f 165 := (S5 E).2.2.2.1
theorem r188 (E : Eqs s u f) : f 188 = sel (f 63 < f 187) (f 63) (f 186) := (S5 E).2.2.2.2.1
theorem r189 (E : Eqs s u f) : f 189 = f 184 - f 55 := (S5 E).2.2.2.2.2.1
theorem r190 (E : Eqs s u f) : f 190 = sel (f 63 < f 189) (f 63) (f 188) := (S5 E).2.2.2.2.2.2.1
theorem r191 (E : Eqs s u f) : f 191 = f 55 - f 165 := (S5 E).2.2.2.2.2.2.2.1
theorem r192 (E : Eqs s u f) : f 192 = sel (f 63 < f 191) (f 63) (f 190) := (S5 E).2.2.2.2.2.2.2.2.1
theorem r193 (E : Eqs s u f) : f 193 = (((1) : ℤ) : ℝ) / ((10000000 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.1
theorem r194 (E : Eqs s u f) : f 194 = f 193 - f 56 := (S5 E).2.2.2.2.2.2.2.2.2.2.1
theorem r195 (E : Eqs s u f) : f 195 = sel (f 63 < f 194) (f 63) (f 192) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r196 (E : Eqs s u f) : f 196 = f 56 - f 95 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r197 (E : Eqs s u f) : f 197 = sel (f 63 < f 196) (f 63) (f 195) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r198 (E : Eqs s u f) : f 198 = (((1) : ℤ) : ℝ) / ((1000000000000 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r199 (E : Eqs s u f) : f 199 = f 198 - f 57 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r200 (E : Eqs s u f) : f 200 = sel (f 63 < f 199) (f 63) (f 197) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r201 (E : Eqs s u f) : f 201 = f 57 - f 168 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r202 (E : Eqs s u f) : f 202 = sel (f 63 < f 201) (f 63) (f 200) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r203 (E : Eqs s u f) : f 203 = -f 58 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r204 (E : Eqs s u f) : f 204 = sel (f 63 < f 203) (f 63) (f 202) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r205 (E : Eqs s u f) : f 205 = f 58 - f 174 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r206 (E : Eqs s u f) : f 206 = sel (f 63 < f 205) (f 63) (f 204) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r207 (E : Eqs s u f) : f 207 = (((3) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r208 (E : Eqs s u f) : f 208 = f 57 * f 207 := (S5 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S6 (E : Eqs s u f) : f 209 = f 54 * f 66 ∧ f 210 = f 55 * f 70 ∧ f 211 = f 209 - f 210 ∧ f 212 = sel (f 63 < f 211) (f 209) (f 210) ∧ f 213 = f 208 * f 212 ∧ f 214 = f 56 * f 56 ∧ f 215 = f 213 - f 214 ∧ f 216 = sel (f 63 < f 215) (f 95) (f 63) ∧ f 217 = f 95 - f 216 ∧ f 218 = sel (f 63 < f 206) (f 217) (f 63) ∧ f 219 = -f 52 ∧ f 220 = f 50 * f 219 ∧ f 221 = f 220 - f 0 ∧ f 222 = sel (f 63 < f 221) (f 63) (f 218) ∧ f 223 = f 220 - f 1 ∧ f 224 = sel (f 63 < f 223) (f 63) (f 222) ∧ f 225 = f 220 - f 2 ∧ f 226 = sel (f 63 < f 225) (f 63) (f 224) ∧ f 227 = f 220 - f 3 ∧ f 228 = sel (f 63 < f 227) (f 63) (f 226) ∧ f 229 = f 220 - f 4 ∧ f 230 = sel (f 63 < f 229) (f 63) (f 228) ∧ f 231 = f 220 - f 5 ∧ f 232 = sel (f 63 < f 231) (f 63) (f 230) ∧ f 233 = f 220 - f 6 ∧ True := (k6 E).1
theorem r209 (E : Eqs s u f) : f 209 = f 54 * f 66 := (S6 E).1
theorem r210 (E : Eqs s u f) : f 210 = f 55 * f 70 := (S6 E).2.1
theorem r211 (E : Eqs s u f) : f 211 = f 209 - f 210 := (S6 E).2.2.1
theorem r212 (E : Eqs s u f) : f 212 = sel (f 63 < f 211) (f 209) (f 210) := (S6 E).2.2.2.1
theorem r213 (E : Eqs s u f) : f 213 = f 208 * f 212 := (S6 E).2.2.2.2.1
theorem r214 (E : Eqs s u f) : f 214 = f 56 * f 56 := (S6 E).2.2.2.2.2.1
theorem r215 (E : Eqs s u f) : f 215 = f 213 - f 214 := (S6 E).2.2.2.2.2.2.1
theorem r216 (E : Eqs s u f) : f 216 = sel (f 63 < f 215) (f 95) (f 63) := (S6 E).2.2.2.2.2.2.2.1
theorem r217 (E : Eqs s u f) : f 217 = f 95 - f 216 := (S6 E).2.2.2.2.2.2.2.2.1
theorem r218 (E : Eqs s u f) : f 218 = sel (f 63 < f 206) (f 217) (f 63) := (S6 E).2.2.2.2.2.2.2.2.2.1
theorem r219 (E : Eqs s u f) : f 219 = -f 52 := (S6 E).2.2.2.2.2.2.2.2.2.2.1
theorem r220 (E : Eqs s u f) : f 220 = f 50 * f 219 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r221 (E : Eqs s u f) : f 221 = f 220 - f 0 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r222 (E : Eqs s u f) : f 222 = sel (f 63 < f 221) (f 63) (f 218) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r223 (E : Eqs s u f) : f 223 = f 220 - f 1 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r224 (E : Eqs s u f) : f 224 = sel (f 63 < f 223) (f 63) (f 222) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r225 (E : Eqs s u f) : f 225 = f 220 - f 2 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r226 (E : Eqs s u f) : f 226 = sel (f 63 < f 225) (f 63) (f 224) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r227 (E : Eqs s u f) : f 227 = f 220 - f 3 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r228 (E : Eqs s u f) : f 228 = sel (f 63 < f 227) (f 63) (f 226) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r229 (E : Eqs s u f) : f 229 = f 220 - f 4 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r230 (E : Eqs s u f) : f 230 = sel (f 63 < f 229) (f 63) (f 228) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r231 (E : Eqs s u f) : f 231 = f 220 - f 5 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r232 (E : Eqs s u f) : f 232 = sel (f 63 < f 231) (f 63) (f 230) := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r233 (E : Eqs s u f) : f 233 = f 220 - f 6 := (S6 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S7 (E : Eqs s u f) : f 234 = sel (f 63 < f 233) (f 63) (f 232) ∧ f 235 = f 220 - f 7 ∧ f 236 = sel (f 63 < f 235) (f 63) (f 234) ∧ f 237 = f 220 - f 8 ∧ f 238 = sel (f 63 < f 237) (f 63) (f 236) ∧ f 239 = f 220 - f 9 ∧ f 240 = sel (f 63 < f 239) (f 63) (f 238) ∧ f 241 = f 220 - f 10 ∧ f 242 = sel (f 63 < f 241) (f 63) (f 240) ∧ f 243 = f 220 - f 11 ∧ f 244 = sel (f 63 < f 243) (f 63) (f 242) ∧ f 245 = f 220 - f 12 ∧ f 246 = sel (f 63 < f 245) (f 63) (f 244) ∧ f 247 = f 220 - f 13 ∧ f 248 = sel (f 63 < f 247) (f 63) (f 246) ∧ f 249 = f 220 - f 14 ∧ f 250 = sel (f 63 < f 249) (f 63) (f 248) ∧ f 251 = f 220 - f 15 ∧ f 252 = sel (f 63 < f 251) (f 63) (f 250) ∧ f 253 = |f 0| ∧ f 254 = |f 1| ∧ f 255 = f 253 + f 254 ∧ f 256 = |f 2| ∧ f 257 = f 255 + f 256 ∧ f 258 = |f 3| ∧ True := (k7 E).1
theorem r234 (E : Eqs s u f) : f 234 = sel (f 63 < f 233) (f 63) (f 232) := (S7 E).1
theorem r235 (E : Eqs s u f) : f 235 = f 220 - f 7 := (S7 E).2.1
theorem r236 (E : Eqs s u f) : f 236 = sel (f 63 < f 235) (f 63) (f 234) := (S7 E).2.2.1
theorem r237 (E : Eqs s u f) : f 237 = f 220 - f 8 := (S7 E).2.2.2.1
theorem r238 (E : Eqs s u f) : f 238 = sel (f 63 < f 237) (f 63) (f 236) := (S7 E).2.2.2.2.1
theorem r239 (E : Eqs s u f) : f 239 = f 220 - f 9 := (S7 E).2.2.2.2.2.1
theorem r240 (E : Eqs s u f) : f 240 = sel (f 63 < f 239) (f 63) (f 238) := (S7 E).2.2.2.2.2.2.1
theorem r241 (E : Eqs s u f) : f 241 = f 220 - f 10 := (S7 E).2.2.2.2.2.2.2.1
theorem r242 (E : Eqs s u f) : f 242 = sel (f 63 < f 241) (f 63) (f 240) := (S7 E).2.2.2.2.2.2.2.2.1
theorem r243 (E : Eqs s u f) : f 243 = f 220 - f 11 := (S7 E).2.2.2.2.2.2.2.2.2.1
theorem r244 (E : Eqs s u f) : f 244 = sel (f 63 < f 243) (f 63) (f 242) := (S7 E).2.2.2.2.2.2.2.2.2.2.1
theorem r245 (E : Eqs s u f) : f 245 = f 220 - f 12 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r246 (E : Eqs s u f) : f 246 = sel (f 63 < f 245) (f 63) (f 244) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r247 (E : Eqs s u f) : f 247 = f 220 - f 13 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r248 (E : Eqs s u f) : f 248 = sel (f 63 < f 247) (f 63) (f 246) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r249 (E : Eqs s u f) : f 249 = f 220 - f 14 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r250 (E : Eqs s u f) : f 250 = sel (f 63 < f 249) (f 63) (f 248) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r251 (E : Eqs s u f) : f 251 = f 220 - f 15 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r252 (E : Eqs s u f) : f 252 = sel (f 63 < f 251) (f 63) (f 250) := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r253 (E : Eqs s u f) : f 253 = |f 0| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r254 (E : Eqs s u f) : f 254 = |f 1| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r255 (E : Eqs s u f) : f 255 = f 253 + f 254 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r256 (E : Eqs s u f) : f 256 = |f 2| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r257 (E : Eqs s u f) : f 257 = f 255 + f 256 := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r258 (E : Eqs s u f) : f 258 = |f 3| := (S7 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S8 (E : Eqs s u f) : f 259 = f 257 + f 258 ∧ f 260 = |f 4| ∧ f 261 = f 259 + f 260 ∧ f 262 = |f 5| ∧ f 263 = f 261 + f 262 ∧ f 264 = |f 6| ∧ f 265 = f 263 + f 264 ∧ f 266 = |f 7| ∧ f 267 = f 265 + f 266 ∧ f 268 = |f 8| ∧ f 269 = f 267 + f 268 ∧ f 270 = |f 9| ∧ f 271 = f 269 + f 270 ∧ f 272 = |f 10| ∧ f 273 = f 271 + f 272 ∧ f 274 = |f 11| ∧ f 275 = f 273 + f 274 ∧ f 276 = |f 12| ∧ f 277 = f 275 + f 276 ∧ f 278 = |f 13| ∧ f 279 = f 277 + f 278 ∧ f 280 = |f 14| ∧ f 281 = f 279 + f 280 ∧ f 282 = |f 15| ∧ f 283 = f 281 + f 282 ∧ True := (k8 E).1
theorem r259 (E : Eqs s u f) : f 259 = f 257 + f 258 := (S8 E).1
theorem r260 (E : Eqs s u f) : f 260 = |f 4| := (S8 E).2.1
theorem r261 (E : Eqs s u f) : f 261 = f 259 + f 260 := (S8 E).2.2.1
theorem r262 (E : Eqs s u f) : f 262 = |f 5| := (S8 E).2.2.2.1
theorem r263 (E : Eqs s u f) : f 263 = f 261 + f 262 := (S8 E).2.2.2.2.1
theorem r264 (E : Eqs s u f) : f 264 = |f 6| := (S8 E).2.2.2.2.2.1
theorem r265 (E : Eqs s u f) : f 265 = f 263 + f 264 := (S8 E).2.2.2.2.2.2.1
theorem r266 (E : Eqs s u f) : f 266 = |f 7| := (S8 E).2.2.2.2.2.2.2.1
theorem r267 (E : Eqs s u f) : f 267 = f 265 + f 266 := (S8 E).2.2.2.2.2.2.2.2.1
theorem r268 (E : Eqs s u f) : f 268 = |f 8| := (S8 E).2.2.2.2.2.2.2.2.2.1
theorem r269 (E : Eqs s u f) : f 269 = f 267 + f 268 := (S8 E).2.2.2.2.2.2.2.2.2.2.1
theorem r270 (E : Eqs s u f) : f 270 = |f 9| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r271 (E : Eqs s u f) : f 271 = f 269 + f 270 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r272 (E : Eqs s u f) : f 272 = |f 10| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r273 (E : Eqs s u f) : f 273 = f 271 + f 272 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r274 (E : Eqs s u f) : f 274 = |f 11| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r275 (E : Eqs s u f) : f 275 = f 273 + f 274 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r276 (E : Eqs s u f) : f 276 = |f 12| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r277 (E : Eqs s u f) : f 277 = f 275 + f 276 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r278 (E : Eqs s u f) : f 278 = |f 13| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r279 (E : Eqs s u f) : f 279 = f 277 + f 278 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r280 (E : Eqs s u f) : f 280 = |f 14| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r281 (E : Eqs s u f) : f 281 = f 279 + f 280 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r282 (E : Eqs s u f) : f 282 = |f 15| := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r283 (E : Eqs s u f) : f 283 = f 281 + f 282 := (S8 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S9 (E : Eqs s u f) : f 284 = |f 49| ∧ f 285 = f 283 + f 284 ∧ f 286 = |f 50| ∧ f 287 = f 285 + f 286 ∧ f 288 = |f 51| ∧ f 289 = f 287 + f 288 ∧ f 290 = |f 52| ∧ f 291 = f 289 + f 290 ∧ f 292 = |f 53| ∧ f 293 = f 291 + f 292 ∧ f 294 = |f 54| ∧ f 295 = f 293 + f 294 ∧ f 296 = |f 55| ∧ f 297 = f 295 + f 296 ∧ f 298 = |f 56| ∧ f 299 = f 297 + f 298 ∧ f 300 = |f 57| ∧ f 301 = f 299 + f 300 ∧ f 302 = |f 58| ∧ f 303 = f 301 + f 302 ∧ f 304 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) ∧ f 305 = f 304 - f 303 ∧ f 306 = sel (f 63 < f 305) (f 95) (f 63) ∧ f 307 = -f 49 ∧ f 308 = sel (f 63 < f 307) (f 63) (f 306) ∧ True := (k9 E).1
theorem r284 (E : Eqs s u f) : f 284 = |f 49| := (S9 E).1
theorem r285 (E : Eqs s u f) : f 285 = f 283 + f 284 := (S9 E).2.1
theorem r286 (E : Eqs s u f) : f 286 = |f 50| := (S9 E).2.2.1
theorem r287 (E : Eqs s u f) : f 287 = f 285 + f 286 := (S9 E).2.2.2.1
theorem r288 (E : Eqs s u f) : f 288 = |f 51| := (S9 E).2.2.2.2.1
theorem r289 (E : Eqs s u f) : f 289 = f 287 + f 288 := (S9 E).2.2.2.2.2.1
theorem r290 (E : Eqs s u f) : f 290 = |f 52| := (S9 E).2.2.2.2.2.2.1
theorem r291 (E : Eqs s u f) : f 291 = f 289 + f 290 := (S9 E).2.2.2.2.2.2.2.1
theorem r292 (E : Eqs s u f) : f 292 = |f 53| := (S9 E).2.2.2.2.2.2.2.2.1
theorem r293 (E : Eqs s u f) : f 293 = f 291 + f 292 := (S9 E).2.2.2.2.2.2.2.2.2.1
theorem r294 (E : Eqs s u f) : f 294 = |f 54| := (S9 E).2.2.2.2.2.2.2.2.2.2.1
theorem r295 (E : Eqs s u f) : f 295 = f 293 + f 294 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r296 (E : Eqs s u f) : f 296 = |f 55| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r297 (E : Eqs s u f) : f 297 = f 295 + f 296 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r298 (E : Eqs s u f) : f 298 = |f 56| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r299 (E : Eqs s u f) : f 299 = f 297 + f 298 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r300 (E : Eqs s u f) : f 300 = |f 57| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r301 (E : Eqs s u f) : f 301 = f 299 + f 300 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r302 (E : Eqs s u f) : f 302 = |f 58| := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r303 (E : Eqs s u f) : f 303 = f 301 + f 302 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r304 (E : Eqs s u f) : f 304 = (((1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℤ) : ℝ) / ((1 : ℕ) : ℝ) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r305 (E : Eqs s u f) : f 305 = f 304 - f 303 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r306 (E : Eqs s u f) : f 306 = sel (f 63 < f 305) (f 95) (f 63) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r307 (E : Eqs s u f) : f 307 = -f 49 := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r308 (E : Eqs s u f) : f 308 = sel (f 63 < f 307) (f 63) (f 306) := (S9 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S10 (E : Eqs s u f) : f 309 = sel (f 63 < f 49) (f 63) (f 308) ∧ f 310 = sel (f 63 < f 309) (f 252) (f 63) ∧ f 311 = sel (f 63 < f 310) (f 94) (f 0) ∧ f 312 = -f 2 ∧ f 313 = f 2 * f 66 ∧ f 314 = f 54 * f 313 ∧ f 315 = f 2 - f 51 ∧ f 316 = f 70 * f 315 ∧ f 317 = f 55 * f 316 ∧ f 318 = sel (f 63 < f 315) (f 317) (f 63) ∧ f 319 = sel (f 63 < f 312) (f 314) (f 318) ∧ f 320 = f 87 - f 319 ∧ f 321 = f 89 * f 320 ∧ f 322 = f 90 - f 321 ∧ f 323 = f 89 * f 322 ∧ f 324 = f 57 * f 323 ∧ f 325 = f 1 + f 324 ∧ f 326 = sel (f 63 < f 310) (f 325) (f 1) ∧ f 327 = -f 3 ∧ f 328 = f 3 * f 66 ∧ f 329 = f 54 * f 328 ∧ f 330 = f 3 - f 51 ∧ f 331 = f 70 * f 330 ∧ f 332 = f 55 * f 331 ∧ f 333 = sel (f 63 < f 330) (f 332) (f 63) ∧ True := (k10 E).1
theorem r309 (E : Eqs s u f) : f 309 = sel (f 63 < f 49) (f 63) (f 308) := (S10 E).1
theorem r310 (E : Eqs s u f) : f 310 = sel (f 63 < f 309) (f 252) (f 63) := (S10 E).2.1
theorem r311 (E : Eqs s u f) : f 311 = sel (f 63 < f 310) (f 94) (f 0) := (S10 E).2.2.1
theorem r312 (E : Eqs s u f) : f 312 = -f 2 := (S10 E).2.2.2.1
theorem r313 (E : Eqs s u f) : f 313 = f 2 * f 66 := (S10 E).2.2.2.2.1
theorem r314 (E : Eqs s u f) : f 314 = f 54 * f 313 := (S10 E).2.2.2.2.2.1
theorem r315 (E : Eqs s u f) : f 315 = f 2 - f 51 := (S10 E).2.2.2.2.2.2.1
theorem r316 (E : Eqs s u f) : f 316 = f 70 * f 315 := (S10 E).2.2.2.2.2.2.2.1
theorem r317 (E : Eqs s u f) : f 317 = f 55 * f 316 := (S10 E).2.2.2.2.2.2.2.2.1
theorem r318 (E : Eqs s u f) : f 318 = sel (f 63 < f 315) (f 317) (f 63) := (S10 E).2.2.2.2.2.2.2.2.2.1
theorem r319 (E : Eqs s u f) : f 319 = sel (f 63 < f 312) (f 314) (f 318) := (S10 E).2.2.2.2.2.2.2.2.2.2.1
theorem r320 (E : Eqs s u f) : f 320 = f 87 - f 319 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r321 (E : Eqs s u f) : f 321 = f 89 * f 320 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r322 (E : Eqs s u f) : f 322 = f 90 - f 321 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r323 (E : Eqs s u f) : f 323 = f 89 * f 322 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r324 (E : Eqs s u f) : f 324 = f 57 * f 323 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r325 (E : Eqs s u f) : f 325 = f 1 + f 324 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r326 (E : Eqs s u f) : f 326 = sel (f 63 < f 310) (f 325) (f 1) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r327 (E : Eqs s u f) : f 327 = -f 3 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r328 (E : Eqs s u f) : f 328 = f 3 * f 66 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r329 (E : Eqs s u f) : f 329 = f 54 * f 328 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r330 (E : Eqs s u f) : f 330 = f 3 - f 51 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r331 (E : Eqs s u f) : f 331 = f 70 * f 330 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r332 (E : Eqs s u f) : f 332 = f 55 * f 331 := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r333 (E : Eqs s u f) : f 333 = sel (f 63 < f 330) (f 332) (f 63) := (S10 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S11 (E : Eqs s u f) : f 334 = sel (f 63 < f 327) (f 329) (f 333) ∧ f 335 = f 319 - f 334 ∧ f 336 = f 89 * f 335 ∧ f 337 = f 321 - f 336 ∧ f 338 = f 89 * f 337 ∧ f 339 = f 57 * f 338 ∧ f 340 = f 2 + f 339 ∧ f 341 = sel (f 63 < f 310) (f 340) (f 2) ∧ f 342 = -f 4 ∧ f 343 = f 4 * f 66 ∧ f 344 = f 54 * f 343 ∧ f 345 = f 4 - f 51 ∧ f 346 = f 70 * f 345 ∧ f 347 = f 55 * f 346 ∧ f 348 = sel (f 63 < f 345) (f 347) (f 63) ∧ f 349 = sel (f 63 < f 342) (f 344) (f 348) ∧ f 350 = f 334 - f 349 ∧ f 351 = f 89 * f 350 ∧ f 352 = f 336 - f 351 ∧ f 353 = f 89 * f 352 ∧ f 354 = f 57 * f 353 ∧ f 355 = f 3 + f 354 ∧ f 356 = sel (f 63 < f 310) (f 355) (f 3) ∧ f 357 = -f 5 ∧ f 358 = f 5 * f 66 ∧ True := (k11 E).1
theorem r334 (E : Eqs s u f) : f 334 = sel (f 63 < f 327) (f 329) (f 333) := (S11 E).1
theorem r335 (E : Eqs s u f) : f 335 = f 319 - f 334 := (S11 E).2.1
theorem r336 (E : Eqs s u f) : f 336 = f 89 * f 335 := (S11 E).2.2.1
theorem r337 (E : Eqs s u f) : f 337 = f 321 - f 336 := (S11 E).2.2.2.1
theorem r338 (E : Eqs s u f) : f 338 = f 89 * f 337 := (S11 E).2.2.2.2.1
theorem r339 (E : Eqs s u f) : f 339 = f 57 * f 338 := (S11 E).2.2.2.2.2.1
theorem r340 (E : Eqs s u f) : f 340 = f 2 + f 339 := (S11 E).2.2.2.2.2.2.1
theorem r341 (E : Eqs s u f) : f 341 = sel (f 63 < f 310) (f 340) (f 2) := (S11 E).2.2.2.2.2.2.2.1
theorem r342 (E : Eqs s u f) : f 342 = -f 4 := (S11 E).2.2.2.2.2.2.2.2.1
theorem r343 (E : Eqs s u f) : f 343 = f 4 * f 66 := (S11 E).2.2.2.2.2.2.2.2.2.1
theorem r344 (E : Eqs s u f) : f 344 = f 54 * f 343 := (S11 E).2.2.2.2.2.2.2.2.2.2.1
theorem r345 (E : Eqs s u f) : f 345 = f 4 - f 51 := (S11 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r346 (E : Eqs s u f) : f 346 = f 70 * f 345 := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r347 (E : Eqs s u f) : f 347 = f 55 * f 346 := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r348 (E : Eqs s u f) : f 348 = sel (f 63 < f 345) (f 347) (f 63) := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r349 (E : Eqs s u f) : f 349 = sel (f 63 < f 342) (f 344) (f 348) := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r350 (E : Eqs s u f) : f 350 = f 334 - f 349 := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r351 (E : Eqs s u f) : f 351 = f 89 * f 350 := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r352 (E : Eqs s u f) : f 352 = f 336 - f 351 := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r353 (E : Eqs s u f) : f 353 = f 89 * f 352 := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r354 (E : Eqs s u f) : f 354 = f 57 * f 353 := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r355 (E : Eqs s u f) : f 355 = f 3 + f 354 := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r356 (E : Eqs s u f) : f 356 = sel (f 63 < f 310) (f 355) (f 3) := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r357 (E : Eqs s u f) : f 357 = -f 5 := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r358 (E : Eqs s u f) : f 358 = f 5 * f 66 := (S11 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S12 (E : Eqs s u f) : f 359 = f 54 * f 358 ∧ f 360 = f 5 - f 51 ∧ f 361 = f 70 * f 360 ∧ f 362 = f 55 * f 361 ∧ f 363 = sel (f 63 < f 360) (f 362) (f 63) ∧ f 364 = sel (f 63 < f 357) (f 359) (f 363) ∧ f 365 = f 349 - f 364 ∧ f 366 = f 89 * f 365 ∧ f 367 = f 351 - f 366 ∧ f 368 = f 89 * f 367 ∧ f 369 = f 57 * f 368 ∧ f 370 = f 4 + f 369 ∧ f 371 = sel (f 63 < f 310) (f 370) (f 4) ∧ f 372 = -f 6 ∧ f 373 = f 6 * f 66 ∧ f 374 = f 54 * f 373 ∧ f 375 = f 6 - f 51 ∧ f 376 = f 70 * f 375 ∧ f 377 = f 55 * f 376 ∧ f 378 = sel (f 63 < f 375) (f 377) (f 63) ∧ f 379 = sel (f 63 < f 372) (f 374) (f 378) ∧ f 380 = f 364 - f 379 ∧ f 381 = f 89 * f 380 ∧ f 382 = f 366 - f 381 ∧ f 383 = f 89 * f 382 ∧ True := (k12 E).1
theorem r359 (E : Eqs s u f) : f 359 = f 54 * f 358 := (S12 E).1
theorem r360 (E : Eqs s u f) : f 360 = f 5 - f 51 := (S12 E).2.1
theorem r361 (E : Eqs s u f) : f 361 = f 70 * f 360 := (S12 E).2.2.1
theorem r362 (E : Eqs s u f) : f 362 = f 55 * f 361 := (S12 E).2.2.2.1
theorem r363 (E : Eqs s u f) : f 363 = sel (f 63 < f 360) (f 362) (f 63) := (S12 E).2.2.2.2.1
theorem r364 (E : Eqs s u f) : f 364 = sel (f 63 < f 357) (f 359) (f 363) := (S12 E).2.2.2.2.2.1
theorem r365 (E : Eqs s u f) : f 365 = f 349 - f 364 := (S12 E).2.2.2.2.2.2.1
theorem r366 (E : Eqs s u f) : f 366 = f 89 * f 365 := (S12 E).2.2.2.2.2.2.2.1
theorem r367 (E : Eqs s u f) : f 367 = f 351 - f 366 := (S12 E).2.2.2.2.2.2.2.2.1
theorem r368 (E : Eqs s u f) : f 368 = f 89 * f 367 := (S12 E).2.2.2.2.2.2.2.2.2.1
theorem r369 (E : Eqs s u f) : f 369 = f 57 * f 368 := (S12 E).2.2.2.2.2.2.2.2.2.2.1
theorem r370 (E : Eqs s u f) : f 370 = f 4 + f 369 := (S12 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r371 (E : Eqs s u f) : f 371 = sel (f 63 < f 310) (f 370) (f 4) := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r372 (E : Eqs s u f) : f 372 = -f 6 := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r373 (E : Eqs s u f) : f 373 = f 6 * f 66 := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r374 (E : Eqs s u f) : f 374 = f 54 * f 373 := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r375 (E : Eqs s u f) : f 375 = f 6 - f 51 := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r376 (E : Eqs s u f) : f 376 = f 70 * f 375 := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r377 (E : Eqs s u f) : f 377 = f 55 * f 376 := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r378 (E : Eqs s u f) : f 378 = sel (f 63 < f 375) (f 377) (f 63) := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r379 (E : Eqs s u f) : f 379 = sel (f 63 < f 372) (f 374) (f 378) := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r380 (E : Eqs s u f) : f 380 = f 364 - f 379 := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r381 (E : Eqs s u f) : f 381 = f 89 * f 380 := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r382 (E : Eqs s u f) : f 382 = f 366 - f 381 := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r383 (E : Eqs s u f) : f 383 = f 89 * f 382 := (S12 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S13 (E : Eqs s u f) : f 384 = f 57 * f 383 ∧ f 385 = f 5 + f 384 ∧ f 386 = sel (f 63 < f 310) (f 385) (f 5) ∧ f 387 = -f 7 ∧ f 388 = f 7 * f 66 ∧ f 389 = f 54 * f 388 ∧ f 390 = f 7 - f 51 ∧ f 391 = f 70 * f 390 ∧ f 392 = f 55 * f 391 ∧ f 393 = sel (f 63 < f 390) (f 392) (f 63) ∧ f 394 = sel (f 63 < f 387) (f 389) (f 393) ∧ f 395 = f 379 - f 394 ∧ f 396 = f 89 * f 395 ∧ f 397 = f 381 - f 396 ∧ f 398 = f 89 * f 397 ∧ f 399 = f 57 * f 398 ∧ f 400 = f 6 + f 399 ∧ f 401 = sel (f 63 < f 310) (f 400) (f 6) ∧ f 402 = -f 8 ∧ f 403 = f 8 * f 66 ∧ f 404 = f 54 * f 403 ∧ f 405 = f 8 - f 51 ∧ f 406 = f 70 * f 405 ∧ f 407 = f 55 * f 406 ∧ f 408 = sel (f 63 < f 405) (f 407) (f 63) ∧ True := (k13 E).1
theorem r384 (E : Eqs s u f) : f 384 = f 57 * f 383 := (S13 E).1
theorem r385 (E : Eqs s u f) : f 385 = f 5 + f 384 := (S13 E).2.1
theorem r386 (E : Eqs s u f) : f 386 = sel (f 63 < f 310) (f 385) (f 5) := (S13 E).2.2.1
theorem r387 (E : Eqs s u f) : f 387 = -f 7 := (S13 E).2.2.2.1
theorem r388 (E : Eqs s u f) : f 388 = f 7 * f 66 := (S13 E).2.2.2.2.1
theorem r389 (E : Eqs s u f) : f 389 = f 54 * f 388 := (S13 E).2.2.2.2.2.1
theorem r390 (E : Eqs s u f) : f 390 = f 7 - f 51 := (S13 E).2.2.2.2.2.2.1
theorem r391 (E : Eqs s u f) : f 391 = f 70 * f 390 := (S13 E).2.2.2.2.2.2.2.1
theorem r392 (E : Eqs s u f) : f 392 = f 55 * f 391 := (S13 E).2.2.2.2.2.2.2.2.1
theorem r393 (E : Eqs s u f) : f 393 = sel (f 63 < f 390) (f 392) (f 63) := (S13 E).2.2.2.2.2.2.2.2.2.1
theorem r394 (E : Eqs s u f) : f 394 = sel (f 63 < f 387) (f 389) (f 393) := (S13 E).2.2.2.2.2.2.2.2.2.2.1
theorem r395 (E : Eqs s u f) : f 395 = f 379 - f 394 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r396 (E : Eqs s u f) : f 396 = f 89 * f 395 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r397 (E : Eqs s u f) : f 397 = f 381 - f 396 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r398 (E : Eqs s u f) : f 398 = f 89 * f 397 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r399 (E : Eqs s u f) : f 399 = f 57 * f 398 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r400 (E : Eqs s u f) : f 400 = f 6 + f 399 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r401 (E : Eqs s u f) : f 401 = sel (f 63 < f 310) (f 400) (f 6) := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r402 (E : Eqs s u f) : f 402 = -f 8 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r403 (E : Eqs s u f) : f 403 = f 8 * f 66 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r404 (E : Eqs s u f) : f 404 = f 54 * f 403 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r405 (E : Eqs s u f) : f 405 = f 8 - f 51 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r406 (E : Eqs s u f) : f 406 = f 70 * f 405 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r407 (E : Eqs s u f) : f 407 = f 55 * f 406 := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r408 (E : Eqs s u f) : f 408 = sel (f 63 < f 405) (f 407) (f 63) := (S13 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S14 (E : Eqs s u f) : f 409 = sel (f 63 < f 402) (f 404) (f 408) ∧ f 410 = f 394 - f 409 ∧ f 411 = f 89 * f 410 ∧ f 412 = f 396 - f 411 ∧ f 413 = f 89 * f 412 ∧ f 414 = f 57 * f 413 ∧ f 415 = f 7 + f 414 ∧ f 416 = sel (f 63 < f 310) (f 415) (f 7) ∧ f 417 = -f 9 ∧ f 418 = f 9 * f 66 ∧ f 419 = f 54 * f 418 ∧ f 420 = f 9 - f 51 ∧ f 421 = f 70 * f 420 ∧ f 422 = f 55 * f 421 ∧ f 423 = sel (f 63 < f 420) (f 422) (f 63) ∧ f 424 = sel (f 63 < f 417) (f 419) (f 423) ∧ f 425 = f 409 - f 424 ∧ f 426 = f 89 * f 425 ∧ f 427 = f 411 - f 426 ∧ f 428 = f 89 * f 427 ∧ f 429 = f 57 * f 428 ∧ f 430 = f 8 + f 429 ∧ f 431 = sel (f 63 < f 310) (f 430) (f 8) ∧ f 432 = -f 10 ∧ f 433 = f 10 * f 66 ∧ True := (k14 E).1
theorem r409 (E : Eqs s u f) : f 409 = sel (f 63 < f 402) (f 404) (f 408) := (S14 E).1
theorem r410 (E : Eqs s u f) : f 410 = f 394 - f 409 := (S14 E).2.1
theorem r411 (E : Eqs s u f) : f 411 = f 89 * f 410 := (S14 E).2.2.1
theorem r412 (E : Eqs s u f) : f 412 = f 396 - f 411 := (S14 E).2.2.2.1
theorem r413 (E : Eqs s u f) : f 413 = f 89 * f 412 := (S14 E).2.2.2.2.1
theorem r414 (E : Eqs s u f) : f 414 = f 57 * f 413 := (S14 E).2.2.2.2.2.1
theorem r415 (E : Eqs s u f) : f 415 = f 7 + f 414 := (S14 E).2.2.2.2.2.2.1
theorem r416 (E : Eqs s u f) : f 416 = sel (f 63 < f 310) (f 415) (f 7) := (S14 E).2.2.2.2.2.2.2.1
theorem r417 (E : Eqs s u f) : f 417 = -f 9 := (S14 E).2.2.2.2.2.2.2.2.1
theorem r418 (E : Eqs s u f) : f 418 = f 9 * f 66 := (S14 E).2.2.2.2.2.2.2.2.2.1
theorem r419 (E : Eqs s u f) : f 419 = f 54 * f 418 := (S14 E).2.2.2.2.2.2.2.2.2.2.1
theorem r420 (E : Eqs s u f) : f 420 = f 9 - f 51 := (S14 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r421 (E : Eqs s u f) : f 421 = f 70 * f 420 := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r422 (E : Eqs s u f) : f 422 = f 55 * f 421 := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r423 (E : Eqs s u f) : f 423 = sel (f 63 < f 420) (f 422) (f 63) := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r424 (E : Eqs s u f) : f 424 = sel (f 63 < f 417) (f 419) (f 423) := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r425 (E : Eqs s u f) : f 425 = f 409 - f 424 := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r426 (E : Eqs s u f) : f 426 = f 89 * f 425 := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r427 (E : Eqs s u f) : f 427 = f 411 - f 426 := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r428 (E : Eqs s u f) : f 428 = f 89 * f 427 := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r429 (E : Eqs s u f) : f 429 = f 57 * f 428 := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r430 (E : Eqs s u f) : f 430 = f 8 + f 429 := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r431 (E : Eqs s u f) : f 431 = sel (f 63 < f 310) (f 430) (f 8) := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r432 (E : Eqs s u f) : f 432 = -f 10 := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r433 (E : Eqs s u f) : f 433 = f 10 * f 66 := (S14 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S15 (E : Eqs s u f) : f 434 = f 54 * f 433 ∧ f 435 = f 10 - f 51 ∧ f 436 = f 70 * f 435 ∧ f 437 = f 55 * f 436 ∧ f 438 = sel (f 63 < f 435) (f 437) (f 63) ∧ f 439 = sel (f 63 < f 432) (f 434) (f 438) ∧ f 440 = f 424 - f 439 ∧ f 441 = f 89 * f 440 ∧ f 442 = f 426 - f 441 ∧ f 443 = f 89 * f 442 ∧ f 444 = f 57 * f 443 ∧ f 445 = f 9 + f 444 ∧ f 446 = sel (f 63 < f 310) (f 445) (f 9) ∧ f 447 = -f 11 ∧ f 448 = f 11 * f 66 ∧ f 449 = f 54 * f 448 ∧ f 450 = f 11 - f 51 ∧ f 451 = f 70 * f 450 ∧ f 452 = f 55 * f 451 ∧ f 453 = sel (f 63 < f 450) (f 452) (f 63) ∧ f 454 = sel (f 63 < f 447) (f 449) (f 453) ∧ f 455 = f 439 - f 454 ∧ f 456 = f 89 * f 455 ∧ f 457 = f 441 - f 456 ∧ f 458 = f 89 * f 457 ∧ True := (k15 E).1
theorem r434 (E : Eqs s u f) : f 434 = f 54 * f 433 := (S15 E).1
theorem r435 (E : Eqs s u f) : f 435 = f 10 - f 51 := (S15 E).2.1
theorem r436 (E : Eqs s u f) : f 436 = f 70 * f 435 := (S15 E).2.2.1
theorem r437 (E : Eqs s u f) : f 437 = f 55 * f 436 := (S15 E).2.2.2.1
theorem r438 (E : Eqs s u f) : f 438 = sel (f 63 < f 435) (f 437) (f 63) := (S15 E).2.2.2.2.1
theorem r439 (E : Eqs s u f) : f 439 = sel (f 63 < f 432) (f 434) (f 438) := (S15 E).2.2.2.2.2.1
theorem r440 (E : Eqs s u f) : f 440 = f 424 - f 439 := (S15 E).2.2.2.2.2.2.1
theorem r441 (E : Eqs s u f) : f 441 = f 89 * f 440 := (S15 E).2.2.2.2.2.2.2.1
theorem r442 (E : Eqs s u f) : f 442 = f 426 - f 441 := (S15 E).2.2.2.2.2.2.2.2.1
theorem r443 (E : Eqs s u f) : f 443 = f 89 * f 442 := (S15 E).2.2.2.2.2.2.2.2.2.1
theorem r444 (E : Eqs s u f) : f 444 = f 57 * f 443 := (S15 E).2.2.2.2.2.2.2.2.2.2.1
theorem r445 (E : Eqs s u f) : f 445 = f 9 + f 444 := (S15 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r446 (E : Eqs s u f) : f 446 = sel (f 63 < f 310) (f 445) (f 9) := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r447 (E : Eqs s u f) : f 447 = -f 11 := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r448 (E : Eqs s u f) : f 448 = f 11 * f 66 := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r449 (E : Eqs s u f) : f 449 = f 54 * f 448 := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r450 (E : Eqs s u f) : f 450 = f 11 - f 51 := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r451 (E : Eqs s u f) : f 451 = f 70 * f 450 := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r452 (E : Eqs s u f) : f 452 = f 55 * f 451 := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r453 (E : Eqs s u f) : f 453 = sel (f 63 < f 450) (f 452) (f 63) := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r454 (E : Eqs s u f) : f 454 = sel (f 63 < f 447) (f 449) (f 453) := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r455 (E : Eqs s u f) : f 455 = f 439 - f 454 := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r456 (E : Eqs s u f) : f 456 = f 89 * f 455 := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r457 (E : Eqs s u f) : f 457 = f 441 - f 456 := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r458 (E : Eqs s u f) : f 458 = f 89 * f 457 := (S15 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S16 (E : Eqs s u f) : f 459 = f 57 * f 458 ∧ f 460 = f 10 + f 459 ∧ f 461 = sel (f 63 < f 310) (f 460) (f 10) ∧ f 462 = -f 12 ∧ f 463 = f 12 * f 66 ∧ f 464 = f 54 * f 463 ∧ f 465 = f 12 - f 51 ∧ f 466 = f 70 * f 465 ∧ f 467 = f 55 * f 466 ∧ f 468 = sel (f 63 < f 465) (f 467) (f 63) ∧ f 469 = sel (f 63 < f 462) (f 464) (f 468) ∧ f 470 = f 454 - f 469 ∧ f 471 = f 89 * f 470 ∧ f 472 = f 456 - f 471 ∧ f 473 = f 89 * f 472 ∧ f 474 = f 57 * f 473 ∧ f 475 = f 11 + f 474 ∧ f 476 = sel (f 63 < f 310) (f 475) (f 11) ∧ f 477 = -f 13 ∧ f 478 = f 13 * f 66 ∧ f 479 = f 54 * f 478 ∧ f 480 = f 13 - f 51 ∧ f 481 = f 70 * f 480 ∧ f 482 = f 55 * f 481 ∧ f 483 = sel (f 63 < f 480) (f 482) (f 63) ∧ True := (k16 E).1
theorem r459 (E : Eqs s u f) : f 459 = f 57 * f 458 := (S16 E).1
theorem r460 (E : Eqs s u f) : f 460 = f 10 + f 459 := (S16 E).2.1
theorem r461 (E : Eqs s u f) : f 461 = sel (f 63 < f 310) (f 460) (f 10) := (S16 E).2.2.1
theorem r462 (E : Eqs s u f) : f 462 = -f 12 := (S16 E).2.2.2.1
theorem r463 (E : Eqs s u f) : f 463 = f 12 * f 66 := (S16 E).2.2.2.2.1
theorem r464 (E : Eqs s u f) : f 464 = f 54 * f 463 := (S16 E).2.2.2.2.2.1
theorem r465 (E : Eqs s u f) : f 465 = f 12 - f 51 := (S16 E).2.2.2.2.2.2.1
theorem r466 (E : Eqs s u f) : f 466 = f 70 * f 465 := (S16 E).2.2.2.2.2.2.2.1
theorem r467 (E : Eqs s u f) : f 467 = f 55 * f 466 := (S16 E).2.2.2.2.2.2.2.2.1
theorem r468 (E : Eqs s u f) : f 468 = sel (f 63 < f 465) (f 467) (f 63) := (S16 E).2.2.2.2.2.2.2.2.2.1
theorem r469 (E : Eqs s u f) : f 469 = sel (f 63 < f 462) (f 464) (f 468) := (S16 E).2.2.2.2.2.2.2.2.2.2.1
theorem r470 (E : Eqs s u f) : f 470 = f 454 - f 469 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r471 (E : Eqs s u f) : f 471 = f 89 * f 470 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r472 (E : Eqs s u f) : f 472 = f 456 - f 471 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r473 (E : Eqs s u f) : f 473 = f 89 * f 472 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r474 (E : Eqs s u f) : f 474 = f 57 * f 473 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r475 (E : Eqs s u f) : f 475 = f 11 + f 474 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r476 (E : Eqs s u f) : f 476 = sel (f 63 < f 310) (f 475) (f 11) := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r477 (E : Eqs s u f) : f 477 = -f 13 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r478 (E : Eqs s u f) : f 478 = f 13 * f 66 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r479 (E : Eqs s u f) : f 479 = f 54 * f 478 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r480 (E : Eqs s u f) : f 480 = f 13 - f 51 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r481 (E : Eqs s u f) : f 481 = f 70 * f 480 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r482 (E : Eqs s u f) : f 482 = f 55 * f 481 := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r483 (E : Eqs s u f) : f 483 = sel (f 63 < f 480) (f 482) (f 63) := (S16 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S17 (E : Eqs s u f) : f 484 = sel (f 63 < f 477) (f 479) (f 483) ∧ f 485 = f 469 - f 484 ∧ f 486 = f 89 * f 485 ∧ f 487 = f 471 - f 486 ∧ f 488 = f 89 * f 487 ∧ f 489 = f 57 * f 488 ∧ f 490 = f 12 + f 489 ∧ f 491 = sel (f 63 < f 310) (f 490) (f 12) ∧ f 492 = -f 14 ∧ f 493 = f 14 * f 66 ∧ f 494 = f 54 * f 493 ∧ f 495 = f 14 - f 51 ∧ f 496 = f 70 * f 495 ∧ f 497 = f 55 * f 496 ∧ f 498 = sel (f 63 < f 495) (f 497) (f 63) ∧ f 499 = sel (f 63 < f 492) (f 494) (f 498) ∧ f 500 = f 484 - f 499 ∧ f 501 = f 89 * f 500 ∧ f 502 = f 486 - f 501 ∧ f 503 = f 89 * f 502 ∧ f 504 = f 57 * f 503 ∧ f 505 = f 13 + f 504 ∧ f 506 = sel (f 63 < f 310) (f 505) (f 13) ∧ f 507 = -f 15 ∧ f 508 = f 15 * f 66 ∧ True := (k17 E).1
theorem r484 (E : Eqs s u f) : f 484 = sel (f 63 < f 477) (f 479) (f 483) := (S17 E).1
theorem r485 (E : Eqs s u f) : f 485 = f 469 - f 484 := (S17 E).2.1
theorem r486 (E : Eqs s u f) : f 486 = f 89 * f 485 := (S17 E).2.2.1
theorem r487 (E : Eqs s u f) : f 487 = f 471 - f 486 := (S17 E).2.2.2.1
theorem r488 (E : Eqs s u f) : f 488 = f 89 * f 487 := (S17 E).2.2.2.2.1
theorem r489 (E : Eqs s u f) : f 489 = f 57 * f 488 := (S17 E).2.2.2.2.2.1
theorem r490 (E : Eqs s u f) : f 490 = f 12 + f 489 := (S17 E).2.2.2.2.2.2.1
theorem r491 (E : Eqs s u f) : f 491 = sel (f 63 < f 310) (f 490) (f 12) := (S17 E).2.2.2.2.2.2.2.1
theorem r492 (E : Eqs s u f) : f 492 = -f 14 := (S17 E).2.2.2.2.2.2.2.2.1
theorem r493 (E : Eqs s u f) : f 493 = f 14 * f 66 := (S17 E).2.2.2.2.2.2.2.2.2.1
theorem r494 (E : Eqs s u f) : f 494 = f 54 * f 493 := (S17 E).2.2.2.2.2.2.2.2.2.2.1
theorem r495 (E : Eqs s u f) : f 495 = f 14 - f 51 := (S17 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r496 (E : Eqs s u f) : f 496 = f 70 * f 495 := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r497 (E : Eqs s u f) : f 497 = f 55 * f 496 := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r498 (E : Eqs s u f) : f 498 = sel (f 63 < f 495) (f 497) (f 63) := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r499 (E : Eqs s u f) : f 499 = sel (f 63 < f 492) (f 494) (f 498) := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r500 (E : Eqs s u f) : f 500 = f 484 - f 499 := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r501 (E : Eqs s u f) : f 501 = f 89 * f 500 := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r502 (E : Eqs s u f) : f 502 = f 486 - f 501 := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r503 (E : Eqs s u f) : f 503 = f 89 * f 502 := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r504 (E : Eqs s u f) : f 504 = f 57 * f 503 := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r505 (E : Eqs s u f) : f 505 = f 13 + f 504 := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r506 (E : Eqs s u f) : f 506 = sel (f 63 < f 310) (f 505) (f 13) := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r507 (E : Eqs s u f) : f 507 = -f 15 := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r508 (E : Eqs s u f) : f 508 = f 15 * f 66 := (S17 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S18 (E : Eqs s u f) : f 509 = f 54 * f 508 ∧ f 510 = f 15 - f 51 ∧ f 511 = f 70 * f 510 ∧ f 512 = f 55 * f 511 ∧ f 513 = sel (f 63 < f 510) (f 512) (f 63) ∧ f 514 = sel (f 63 < f 507) (f 509) (f 513) ∧ f 515 = f 499 - f 514 ∧ f 516 = f 89 * f 515 ∧ f 517 = f 501 - f 516 ∧ f 518 = f 89 * f 517 ∧ f 519 = f 57 * f 518 ∧ f 520 = f 14 + f 519 ∧ f 521 = sel (f 63 < f 310) (f 520) (f 14) ∧ f 522 = f 89 * f 516 ∧ f 523 = f 57 * f 522 ∧ f 524 = f 15 + f 523 ∧ f 525 = sel (f 63 < f 310) (f 524) (f 15) ∧ f 526 = -f 94 ∧ f 527 = f 66 * f 94 ∧ f 528 = f 94 - f 51 ∧ f 529 = f 70 * f 528 ∧ f 530 = sel (f 63 < f 528) (f 529) (f 63) ∧ f 531 = sel (f 63 < f 526) (f 527) (f 530) ∧ f 532 = f 50 + f 531 ∧ f 533 = sel (f 63 < f 310) (f 532) (f 16) ∧ True := (k18 E).1
theorem r509 (E : Eqs s u f) : f 509 = f 54 * f 508 := (S18 E).1
theorem r510 (E : Eqs s u f) : f 510 = f 15 - f 51 := (S18 E).2.1
theorem r511 (E : Eqs s u f) : f 511 = f 70 * f 510 := (S18 E).2.2.1
theorem r512 (E : Eqs s u f) : f 512 = f 55 * f 511 := (S18 E).2.2.2.1
theorem r513 (E : Eqs s u f) : f 513 = sel (f 63 < f 510) (f 512) (f 63) := (S18 E).2.2.2.2.1
theorem r514 (E : Eqs s u f) : f 514 = sel (f 63 < f 507) (f 509) (f 513) := (S18 E).2.2.2.2.2.1
theorem r515 (E : Eqs s u f) : f 515 = f 499 - f 514 := (S18 E).2.2.2.2.2.2.1
theorem r516 (E : Eqs s u f) : f 516 = f 89 * f 515 := (S18 E).2.2.2.2.2.2.2.1
theorem r517 (E : Eqs s u f) : f 517 = f 501 - f 516 := (S18 E).2.2.2.2.2.2.2.2.1
theorem r518 (E : Eqs s u f) : f 518 = f 89 * f 517 := (S18 E).2.2.2.2.2.2.2.2.2.1
theorem r519 (E : Eqs s u f) : f 519 = f 57 * f 518 := (S18 E).2.2.2.2.2.2.2.2.2.2.1
theorem r520 (E : Eqs s u f) : f 520 = f 14 + f 519 := (S18 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r521 (E : Eqs s u f) : f 521 = sel (f 63 < f 310) (f 520) (f 14) := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r522 (E : Eqs s u f) : f 522 = f 89 * f 516 := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r523 (E : Eqs s u f) : f 523 = f 57 * f 522 := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r524 (E : Eqs s u f) : f 524 = f 15 + f 523 := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r525 (E : Eqs s u f) : f 525 = sel (f 63 < f 310) (f 524) (f 15) := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r526 (E : Eqs s u f) : f 526 = -f 94 := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r527 (E : Eqs s u f) : f 527 = f 66 * f 94 := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r528 (E : Eqs s u f) : f 528 = f 94 - f 51 := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r529 (E : Eqs s u f) : f 529 = f 70 * f 528 := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r530 (E : Eqs s u f) : f 530 = sel (f 63 < f 528) (f 529) (f 63) := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r531 (E : Eqs s u f) : f 531 = sel (f 63 < f 526) (f 527) (f 530) := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r532 (E : Eqs s u f) : f 532 = f 50 + f 531 := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r533 (E : Eqs s u f) : f 533 = sel (f 63 < f 310) (f 532) (f 16) := (S18 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S19 (E : Eqs s u f) : f 534 = -f 325 ∧ f 535 = f 66 * f 325 ∧ f 536 = f 325 - f 51 ∧ f 537 = f 70 * f 536 ∧ f 538 = sel (f 63 < f 536) (f 537) (f 63) ∧ f 539 = sel (f 63 < f 534) (f 535) (f 538) ∧ f 540 = f 50 + f 539 ∧ f 541 = sel (f 63 < f 310) (f 540) (f 17) ∧ f 542 = -f 340 ∧ f 543 = f 66 * f 340 ∧ f 544 = f 340 - f 51 ∧ f 545 = f 70 * f 544 ∧ f 546 = sel (f 63 < f 544) (f 545) (f 63) ∧ f 547 = sel (f 63 < f 542) (f 543) (f 546) ∧ f 548 = f 50 + f 547 ∧ f 549 = sel (f 63 < f 310) (f 548) (f 18) ∧ f 550 = -f 355 ∧ f 551 = f 66 * f 355 ∧ f 552 = f 355 - f 51 ∧ f 553 = f 70 * f 552 ∧ f 554 = sel (f 63 < f 552) (f 553) (f 63) ∧ f 555 = sel (f 63 < f 550) (f 551) (f 554) ∧ f 556 = f 50 + f 555 ∧ f 557 = sel (f 63 < f 310) (f 556) (f 19) ∧ f 558 = -f 370 ∧ True := (k19 E).1
theorem r534 (E : Eqs s u f) : f 534 = -f 325 := (S19 E).1
theorem r535 (E : Eqs s u f) : f 535 = f 66 * f 325 := (S19 E).2.1
theorem r536 (E : Eqs s u f) : f 536 = f 325 - f 51 := (S19 E).2.2.1
theorem r537 (E : Eqs s u f) : f 537 = f 70 * f 536 := (S19 E).2.2.2.1
theorem r538 (E : Eqs s u f) : f 538 = sel (f 63 < f 536) (f 537) (f 63) := (S19 E).2.2.2.2.1
theorem r539 (E : Eqs s u f) : f 539 = sel (f 63 < f 534) (f 535) (f 538) := (S19 E).2.2.2.2.2.1
theorem r540 (E : Eqs s u f) : f 540 = f 50 + f 539 := (S19 E).2.2.2.2.2.2.1
theorem r541 (E : Eqs s u f) : f 541 = sel (f 63 < f 310) (f 540) (f 17) := (S19 E).2.2.2.2.2.2.2.1
theorem r542 (E : Eqs s u f) : f 542 = -f 340 := (S19 E).2.2.2.2.2.2.2.2.1
theorem r543 (E : Eqs s u f) : f 543 = f 66 * f 340 := (S19 E).2.2.2.2.2.2.2.2.2.1
theorem r544 (E : Eqs s u f) : f 544 = f 340 - f 51 := (S19 E).2.2.2.2.2.2.2.2.2.2.1
theorem r545 (E : Eqs s u f) : f 545 = f 70 * f 544 := (S19 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r546 (E : Eqs s u f) : f 546 = sel (f 63 < f 544) (f 545) (f 63) := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r547 (E : Eqs s u f) : f 547 = sel (f 63 < f 542) (f 543) (f 546) := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r548 (E : Eqs s u f) : f 548 = f 50 + f 547 := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r549 (E : Eqs s u f) : f 549 = sel (f 63 < f 310) (f 548) (f 18) := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r550 (E : Eqs s u f) : f 550 = -f 355 := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r551 (E : Eqs s u f) : f 551 = f 66 * f 355 := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r552 (E : Eqs s u f) : f 552 = f 355 - f 51 := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r553 (E : Eqs s u f) : f 553 = f 70 * f 552 := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r554 (E : Eqs s u f) : f 554 = sel (f 63 < f 552) (f 553) (f 63) := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r555 (E : Eqs s u f) : f 555 = sel (f 63 < f 550) (f 551) (f 554) := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r556 (E : Eqs s u f) : f 556 = f 50 + f 555 := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r557 (E : Eqs s u f) : f 557 = sel (f 63 < f 310) (f 556) (f 19) := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r558 (E : Eqs s u f) : f 558 = -f 370 := (S19 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S20 (E : Eqs s u f) : f 559 = f 66 * f 370 ∧ f 560 = f 370 - f 51 ∧ f 561 = f 70 * f 560 ∧ f 562 = sel (f 63 < f 560) (f 561) (f 63) ∧ f 563 = sel (f 63 < f 558) (f 559) (f 562) ∧ f 564 = f 50 + f 563 ∧ f 565 = sel (f 63 < f 310) (f 564) (f 20) ∧ f 566 = -f 385 ∧ f 567 = f 66 * f 385 ∧ f 568 = f 385 - f 51 ∧ f 569 = f 70 * f 568 ∧ f 570 = sel (f 63 < f 568) (f 569) (f 63) ∧ f 571 = sel (f 63 < f 566) (f 567) (f 570) ∧ f 572 = f 50 + f 571 ∧ f 573 = sel (f 63 < f 310) (f 572) (f 21) ∧ f 574 = -f 400 ∧ f 575 = f 66 * f 400 ∧ f 576 = f 400 - f 51 ∧ f 577 = f 70 * f 576 ∧ f 578 = sel (f 63 < f 576) (f 577) (f 63) ∧ f 579 = sel (f 63 < f 574) (f 575) (f 578) ∧ f 580 = f 50 + f 579 ∧ f 581 = sel (f 63 < f 310) (f 580) (f 22) ∧ f 582 = -f 415 ∧ f 583 = f 66 * f 415 ∧ True := (k20 E).1
theorem r559 (E : Eqs s u f) : f 559 = f 66 * f 370 := (S20 E).1
theorem r560 (E : Eqs s u f) : f 560 = f 370 - f 51 := (S20 E).2.1
theorem r561 (E : Eqs s u f) : f 561 = f 70 * f 560 := (S20 E).2.2.1
theorem r562 (E : Eqs s u f) : f 562 = sel (f 63 < f 560) (f 561) (f 63) := (S20 E).2.2.2.1
theorem r563 (E : Eqs s u f) : f 563 = sel (f 63 < f 558) (f 559) (f 562) := (S20 E).2.2.2.2.1
theorem r564 (E : Eqs s u f) : f 564 = f 50 + f 563 := (S20 E).2.2.2.2.2.1
theorem r565 (E : Eqs s u f) : f 565 = sel (f 63 < f 310) (f 564) (f 20) := (S20 E).2.2.2.2.2.2.1
theorem r566 (E : Eqs s u f) : f 566 = -f 385 := (S20 E).2.2.2.2.2.2.2.1
theorem r567 (E : Eqs s u f) : f 567 = f 66 * f 385 := (S20 E).2.2.2.2.2.2.2.2.1
theorem r568 (E : Eqs s u f) : f 568 = f 385 - f 51 := (S20 E).2.2.2.2.2.2.2.2.2.1
theorem r569 (E : Eqs s u f) : f 569 = f 70 * f 568 := (S20 E).2.2.2.2.2.2.2.2.2.2.1
theorem r570 (E : Eqs s u f) : f 570 = sel (f 63 < f 568) (f 569) (f 63) := (S20 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r571 (E : Eqs s u f) : f 571 = sel (f 63 < f 566) (f 567) (f 570) := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r572 (E : Eqs s u f) : f 572 = f 50 + f 571 := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r573 (E : Eqs s u f) : f 573 = sel (f 63 < f 310) (f 572) (f 21) := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r574 (E : Eqs s u f) : f 574 = -f 400 := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r575 (E : Eqs s u f) : f 575 = f 66 * f 400 := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r576 (E : Eqs s u f) : f 576 = f 400 - f 51 := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r577 (E : Eqs s u f) : f 577 = f 70 * f 576 := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r578 (E : Eqs s u f) : f 578 = sel (f 63 < f 576) (f 577) (f 63) := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r579 (E : Eqs s u f) : f 579 = sel (f 63 < f 574) (f 575) (f 578) := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r580 (E : Eqs s u f) : f 580 = f 50 + f 579 := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r581 (E : Eqs s u f) : f 581 = sel (f 63 < f 310) (f 580) (f 22) := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r582 (E : Eqs s u f) : f 582 = -f 415 := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r583 (E : Eqs s u f) : f 583 = f 66 * f 415 := (S20 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S21 (E : Eqs s u f) : f 584 = f 415 - f 51 ∧ f 585 = f 70 * f 584 ∧ f 586 = sel (f 63 < f 584) (f 585) (f 63) ∧ f 587 = sel (f 63 < f 582) (f 583) (f 586) ∧ f 588 = f 50 + f 587 ∧ f 589 = sel (f 63 < f 310) (f 588) (f 23) ∧ f 590 = -f 430 ∧ f 591 = f 66 * f 430 ∧ f 592 = f 430 - f 51 ∧ f 593 = f 70 * f 592 ∧ f 594 = sel (f 63 < f 592) (f 593) (f 63) ∧ f 595 = sel (f 63 < f 590) (f 591) (f 594) ∧ f 596 = f 50 + f 595 ∧ f 597 = sel (f 63 < f 310) (f 596) (f 24) ∧ f 598 = -f 445 ∧ f 599 = f 66 * f 445 ∧ f 600 = f 445 - f 51 ∧ f 601 = f 70 * f 600 ∧ f 602 = sel (f 63 < f 600) (f 601) (f 63) ∧ f 603 = sel (f 63 < f 598) (f 599) (f 602) ∧ f 604 = f 50 + f 603 ∧ f 605 = sel (f 63 < f 310) (f 604) (f 25) ∧ f 606 = -f 460 ∧ f 607 = f 66 * f 460 ∧ f 608 = f 460 - f 51 ∧ True := (k21 E).1
theorem r584 (E : Eqs s u f) : f 584 = f 415 - f 51 := (S21 E).1
theorem r585 (E : Eqs s u f) : f 585 = f 70 * f 584 := (S21 E).2.1
theorem r586 (E : Eqs s u f) : f 586 = sel (f 63 < f 584) (f 585) (f 63) := (S21 E).2.2.1
theorem r587 (E : Eqs s u f) : f 587 = sel (f 63 < f 582) (f 583) (f 586) := (S21 E).2.2.2.1
theorem r588 (E : Eqs s u f) : f 588 = f 50 + f 587 := (S21 E).2.2.2.2.1
theorem r589 (E : Eqs s u f) : f 589 = sel (f 63 < f 310) (f 588) (f 23) := (S21 E).2.2.2.2.2.1
theorem r590 (E : Eqs s u f) : f 590 = -f 430 := (S21 E).2.2.2.2.2.2.1
theorem r591 (E : Eqs s u f) : f 591 = f 66 * f 430 := (S21 E).2.2.2.2.2.2.2.1
theorem r592 (E : Eqs s u f) : f 592 = f 430 - f 51 := (S21 E).2.2.2.2.2.2.2.2.1
theorem r593 (E : Eqs s u f) : f 593 = f 70 * f 592 := (S21 E).2.2.2.2.2.2.2.2.2.1
theorem r594 (E : Eqs s u f) : f 594 = sel (f 63 < f 592) (f 593) (f 63) := (S21 E).2.2.2.2.2.2.2.2.2.2.1
theorem r595 (E : Eqs s u f) : f 595 = sel (f 63 < f 590) (f 591) (f 594) := (S21 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r596 (E : Eqs s u f) : f 596 = f 50 + f 595 := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r597 (E : Eqs s u f) : f 597 = sel (f 63 < f 310) (f 596) (f 24) := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r598 (E : Eqs s u f) : f 598 = -f 445 := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r599 (E : Eqs s u f) : f 599 = f 66 * f 445 := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r600 (E : Eqs s u f) : f 600 = f 445 - f 51 := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r601 (E : Eqs s u f) : f 601 = f 70 * f 600 := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r602 (E : Eqs s u f) : f 602 = sel (f 63 < f 600) (f 601) (f 63) := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r603 (E : Eqs s u f) : f 603 = sel (f 63 < f 598) (f 599) (f 602) := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r604 (E : Eqs s u f) : f 604 = f 50 + f 603 := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r605 (E : Eqs s u f) : f 605 = sel (f 63 < f 310) (f 604) (f 25) := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r606 (E : Eqs s u f) : f 606 = -f 460 := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r607 (E : Eqs s u f) : f 607 = f 66 * f 460 := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r608 (E : Eqs s u f) : f 608 = f 460 - f 51 := (S21 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S22 (E : Eqs s u f) : f 609 = f 70 * f 608 ∧ f 610 = sel (f 63 < f 608) (f 609) (f 63) ∧ f 611 = sel (f 63 < f 606) (f 607) (f 610) ∧ f 612 = f 50 + f 611 ∧ f 613 = sel (f 63 < f 310) (f 612) (f 26) ∧ f 614 = -f 475 ∧ f 615 = f 66 * f 475 ∧ f 616 = f 475 - f 51 ∧ f 617 = f 70 * f 616 ∧ f 618 = sel (f 63 < f 616) (f 617) (f 63) ∧ f 619 = sel (f 63 < f 614) (f 615) (f 618) ∧ f 620 = f 50 + f 619 ∧ f 621 = sel (f 63 < f 310) (f 620) (f 27) ∧ f 622 = -f 490 ∧ f 623 = f 66 * f 490 ∧ f 624 = f 490 - f 51 ∧ f 625 = f 70 * f 624 ∧ f 626 = sel (f 63 < f 624) (f 625) (f 63) ∧ f 627 = sel (f 63 < f 622) (f 623) (f 626) ∧ f 628 = f 50 + f 627 ∧ f 629 = sel (f 63 < f 310) (f 628) (f 28) ∧ f 630 = -f 505 ∧ f 631 = f 66 * f 505 ∧ f 632 = f 505 - f 51 ∧ f 633 = f 70 * f 632 ∧ True := (k22 E).1
theorem r609 (E : Eqs s u f) : f 609 = f 70 * f 608 := (S22 E).1
theorem r610 (E : Eqs s u f) : f 610 = sel (f 63 < f 608) (f 609) (f 63) := (S22 E).2.1
theorem r611 (E : Eqs s u f) : f 611 = sel (f 63 < f 606) (f 607) (f 610) := (S22 E).2.2.1
theorem r612 (E : Eqs s u f) : f 612 = f 50 + f 611 := (S22 E).2.2.2.1
theorem r613 (E : Eqs s u f) : f 613 = sel (f 63 < f 310) (f 612) (f 26) := (S22 E).2.2.2.2.1
theorem r614 (E : Eqs s u f) : f 614 = -f 475 := (S22 E).2.2.2.2.2.1
theorem r615 (E : Eqs s u f) : f 615 = f 66 * f 475 := (S22 E).2.2.2.2.2.2.1
theorem r616 (E : Eqs s u f) : f 616 = f 475 - f 51 := (S22 E).2.2.2.2.2.2.2.1
theorem r617 (E : Eqs s u f) : f 617 = f 70 * f 616 := (S22 E).2.2.2.2.2.2.2.2.1
theorem r618 (E : Eqs s u f) : f 618 = sel (f 63 < f 616) (f 617) (f 63) := (S22 E).2.2.2.2.2.2.2.2.2.1
theorem r619 (E : Eqs s u f) : f 619 = sel (f 63 < f 614) (f 615) (f 618) := (S22 E).2.2.2.2.2.2.2.2.2.2.1
theorem r620 (E : Eqs s u f) : f 620 = f 50 + f 619 := (S22 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r621 (E : Eqs s u f) : f 621 = sel (f 63 < f 310) (f 620) (f 27) := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r622 (E : Eqs s u f) : f 622 = -f 490 := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r623 (E : Eqs s u f) : f 623 = f 66 * f 490 := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r624 (E : Eqs s u f) : f 624 = f 490 - f 51 := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r625 (E : Eqs s u f) : f 625 = f 70 * f 624 := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r626 (E : Eqs s u f) : f 626 = sel (f 63 < f 624) (f 625) (f 63) := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r627 (E : Eqs s u f) : f 627 = sel (f 63 < f 622) (f 623) (f 626) := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r628 (E : Eqs s u f) : f 628 = f 50 + f 627 := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r629 (E : Eqs s u f) : f 629 = sel (f 63 < f 310) (f 628) (f 28) := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r630 (E : Eqs s u f) : f 630 = -f 505 := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r631 (E : Eqs s u f) : f 631 = f 66 * f 505 := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r632 (E : Eqs s u f) : f 632 = f 505 - f 51 := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r633 (E : Eqs s u f) : f 633 = f 70 * f 632 := (S22 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S23 (E : Eqs s u f) : f 634 = sel (f 63 < f 632) (f 633) (f 63) ∧ f 635 = sel (f 63 < f 630) (f 631) (f 634) ∧ f 636 = f 50 + f 635 ∧ f 637 = sel (f 63 < f 310) (f 636) (f 29) ∧ f 638 = -f 520 ∧ f 639 = f 66 * f 520 ∧ f 640 = f 520 - f 51 ∧ f 641 = f 70 * f 640 ∧ f 642 = sel (f 63 < f 640) (f 641) (f 63) ∧ f 643 = sel (f 63 < f 638) (f 639) (f 642) ∧ f 644 = f 50 + f 643 ∧ f 645 = sel (f 63 < f 310) (f 644) (f 30) ∧ f 646 = -f 524 ∧ f 647 = f 66 * f 524 ∧ f 648 = f 524 - f 51 ∧ f 649 = f 70 * f 648 ∧ f 650 = sel (f 63 < f 648) (f 649) (f 63) ∧ f 651 = sel (f 63 < f 646) (f 647) (f 650) ∧ f 652 = f 50 + f 651 ∧ f 653 = sel (f 63 < f 310) (f 652) (f 31) ∧ f 654 = (f 51)⁻¹ ∧ f 655 = f 94 * f 654 ∧ f 656 = max (f 655) (f 63) ∧ f 657 = f 656 - f 95 ∧ f 658 = sel (f 63 < f 657) (f 95) (f 656) ∧ True := (k23 E).1
theorem r634 (E : Eqs s u f) : f 634 = sel (f 63 < f 632) (f 633) (f 63) := (S23 E).1
theorem r635 (E : Eqs s u f) : f 635 = sel (f 63 < f 630) (f 631) (f 634) := (S23 E).2.1
theorem r636 (E : Eqs s u f) : f 636 = f 50 + f 635 := (S23 E).2.2.1
theorem r637 (E : Eqs s u f) : f 637 = sel (f 63 < f 310) (f 636) (f 29) := (S23 E).2.2.2.1
theorem r638 (E : Eqs s u f) : f 638 = -f 520 := (S23 E).2.2.2.2.1
theorem r639 (E : Eqs s u f) : f 639 = f 66 * f 520 := (S23 E).2.2.2.2.2.1
theorem r640 (E : Eqs s u f) : f 640 = f 520 - f 51 := (S23 E).2.2.2.2.2.2.1
theorem r641 (E : Eqs s u f) : f 641 = f 70 * f 640 := (S23 E).2.2.2.2.2.2.2.1
theorem r642 (E : Eqs s u f) : f 642 = sel (f 63 < f 640) (f 641) (f 63) := (S23 E).2.2.2.2.2.2.2.2.1
theorem r643 (E : Eqs s u f) : f 643 = sel (f 63 < f 638) (f 639) (f 642) := (S23 E).2.2.2.2.2.2.2.2.2.1
theorem r644 (E : Eqs s u f) : f 644 = f 50 + f 643 := (S23 E).2.2.2.2.2.2.2.2.2.2.1
theorem r645 (E : Eqs s u f) : f 645 = sel (f 63 < f 310) (f 644) (f 30) := (S23 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r646 (E : Eqs s u f) : f 646 = -f 524 := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r647 (E : Eqs s u f) : f 647 = f 66 * f 524 := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r648 (E : Eqs s u f) : f 648 = f 524 - f 51 := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r649 (E : Eqs s u f) : f 649 = f 70 * f 648 := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r650 (E : Eqs s u f) : f 650 = sel (f 63 < f 648) (f 649) (f 63) := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r651 (E : Eqs s u f) : f 651 = sel (f 63 < f 646) (f 647) (f 650) := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r652 (E : Eqs s u f) : f 652 = f 50 + f 651 := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r653 (E : Eqs s u f) : f 653 = sel (f 63 < f 310) (f 652) (f 31) := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r654 (E : Eqs s u f) : f 654 = (f 51)⁻¹ := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r655 (E : Eqs s u f) : f 655 = f 94 * f 654 := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r656 (E : Eqs s u f) : f 656 = max (f 655) (f 63) := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r657 (E : Eqs s u f) : f 657 = f 656 - f 95 := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r658 (E : Eqs s u f) : f 658 = sel (f 63 < f 657) (f 95) (f 656) := (S23 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S24 (E : Eqs s u f) : f 659 = sel (f 63 < f 310) (f 658) (f 32) ∧ f 660 = f 325 * f 654 ∧ f 661 = max (f 660) (f 63) ∧ f 662 = f 661 - f 95 ∧ f 663 = sel (f 63 < f 662) (f 95) (f 661) ∧ f 664 = sel (f 63 < f 310) (f 663) (f 33) ∧ f 665 = f 340 * f 654 ∧ f 666 = max (f 665) (f 63) ∧ f 667 = f 666 - f 95 ∧ f 668 = sel (f 63 < f 667) (f 95) (f 666) ∧ f 669 = sel (f 63 < f 310) (f 668) (f 34) ∧ f 670 = f 355 * f 654 ∧ f 671 = max (f 670) (f 63) ∧ f 672 = f 671 - f 95 ∧ f 673 = sel (f 63 < f 672) (f 95) (f 671) ∧ f 674 = sel (f 63 < f 310) (f 673) (f 35) ∧ f 675 = f 370 * f 654 ∧ f 676 = max (f 675) (f 63) ∧ f 677 = f 676 - f 95 ∧ f 678 = sel (f 63 < f 677) (f 95) (f 676) ∧ f 679 = sel (f 63 < f 310) (f 678) (f 36) ∧ f 680 = f 385 * f 654 ∧ f 681 = max (f 680) (f 63) ∧ f 682 = f 681 - f 95 ∧ f 683 = sel (f 63 < f 682) (f 95) (f 681) ∧ True := (k24 E).1
theorem r659 (E : Eqs s u f) : f 659 = sel (f 63 < f 310) (f 658) (f 32) := (S24 E).1
theorem r660 (E : Eqs s u f) : f 660 = f 325 * f 654 := (S24 E).2.1
theorem r661 (E : Eqs s u f) : f 661 = max (f 660) (f 63) := (S24 E).2.2.1
theorem r662 (E : Eqs s u f) : f 662 = f 661 - f 95 := (S24 E).2.2.2.1
theorem r663 (E : Eqs s u f) : f 663 = sel (f 63 < f 662) (f 95) (f 661) := (S24 E).2.2.2.2.1
theorem r664 (E : Eqs s u f) : f 664 = sel (f 63 < f 310) (f 663) (f 33) := (S24 E).2.2.2.2.2.1
theorem r665 (E : Eqs s u f) : f 665 = f 340 * f 654 := (S24 E).2.2.2.2.2.2.1
theorem r666 (E : Eqs s u f) : f 666 = max (f 665) (f 63) := (S24 E).2.2.2.2.2.2.2.1
theorem r667 (E : Eqs s u f) : f 667 = f 666 - f 95 := (S24 E).2.2.2.2.2.2.2.2.1
theorem r668 (E : Eqs s u f) : f 668 = sel (f 63 < f 667) (f 95) (f 666) := (S24 E).2.2.2.2.2.2.2.2.2.1
theorem r669 (E : Eqs s u f) : f 669 = sel (f 63 < f 310) (f 668) (f 34) := (S24 E).2.2.2.2.2.2.2.2.2.2.1
theorem r670 (E : Eqs s u f) : f 670 = f 355 * f 654 := (S24 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r671 (E : Eqs s u f) : f 671 = max (f 670) (f 63) := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r672 (E : Eqs s u f) : f 672 = f 671 - f 95 := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r673 (E : Eqs s u f) : f 673 = sel (f 63 < f 672) (f 95) (f 671) := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r674 (E : Eqs s u f) : f 674 = sel (f 63 < f 310) (f 673) (f 35) := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r675 (E : Eqs s u f) : f 675 = f 370 * f 654 := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r676 (E : Eqs s u f) : f 676 = max (f 675) (f 63) := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r677 (E : Eqs s u f) : f 677 = f 676 - f 95 := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r678 (E : Eqs s u f) : f 678 = sel (f 63 < f 677) (f 95) (f 676) := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r679 (E : Eqs s u f) : f 679 = sel (f 63 < f 310) (f 678) (f 36) := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r680 (E : Eqs s u f) : f 680 = f 385 * f 654 := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r681 (E : Eqs s u f) : f 681 = max (f 680) (f 63) := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r682 (E : Eqs s u f) : f 682 = f 681 - f 95 := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r683 (E : Eqs s u f) : f 683 = sel (f 63 < f 682) (f 95) (f 681) := (S24 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S25 (E : Eqs s u f) : f 684 = sel (f 63 < f 310) (f 683) (f 37) ∧ f 685 = f 400 * f 654 ∧ f 686 = max (f 685) (f 63) ∧ f 687 = f 686 - f 95 ∧ f 688 = sel (f 63 < f 687) (f 95) (f 686) ∧ f 689 = sel (f 63 < f 310) (f 688) (f 38) ∧ f 690 = f 415 * f 654 ∧ f 691 = max (f 690) (f 63) ∧ f 692 = f 691 - f 95 ∧ f 693 = sel (f 63 < f 692) (f 95) (f 691) ∧ f 694 = sel (f 63 < f 310) (f 693) (f 39) ∧ f 695 = f 430 * f 654 ∧ f 696 = max (f 695) (f 63) ∧ f 697 = f 696 - f 95 ∧ f 698 = sel (f 63 < f 697) (f 95) (f 696) ∧ f 699 = sel (f 63 < f 310) (f 698) (f 40) ∧ f 700 = f 445 * f 654 ∧ f 701 = max (f 700) (f 63) ∧ f 702 = f 701 - f 95 ∧ f 703 = sel (f 63 < f 702) (f 95) (f 701) ∧ f 704 = sel (f 63 < f 310) (f 703) (f 41) ∧ f 705 = f 460 * f 654 ∧ f 706 = max (f 705) (f 63) ∧ f 707 = f 706 - f 95 ∧ f 708 = sel (f 63 < f 707) (f 95) (f 706) ∧ True := (k25 E).1
theorem r684 (E : Eqs s u f) : f 684 = sel (f 63 < f 310) (f 683) (f 37) := (S25 E).1
theorem r685 (E : Eqs s u f) : f 685 = f 400 * f 654 := (S25 E).2.1
theorem r686 (E : Eqs s u f) : f 686 = max (f 685) (f 63) := (S25 E).2.2.1
theorem r687 (E : Eqs s u f) : f 687 = f 686 - f 95 := (S25 E).2.2.2.1
theorem r688 (E : Eqs s u f) : f 688 = sel (f 63 < f 687) (f 95) (f 686) := (S25 E).2.2.2.2.1
theorem r689 (E : Eqs s u f) : f 689 = sel (f 63 < f 310) (f 688) (f 38) := (S25 E).2.2.2.2.2.1
theorem r690 (E : Eqs s u f) : f 690 = f 415 * f 654 := (S25 E).2.2.2.2.2.2.1
theorem r691 (E : Eqs s u f) : f 691 = max (f 690) (f 63) := (S25 E).2.2.2.2.2.2.2.1
theorem r692 (E : Eqs s u f) : f 692 = f 691 - f 95 := (S25 E).2.2.2.2.2.2.2.2.1
theorem r693 (E : Eqs s u f) : f 693 = sel (f 63 < f 692) (f 95) (f 691) := (S25 E).2.2.2.2.2.2.2.2.2.1
theorem r694 (E : Eqs s u f) : f 694 = sel (f 63 < f 310) (f 693) (f 39) := (S25 E).2.2.2.2.2.2.2.2.2.2.1
theorem r695 (E : Eqs s u f) : f 695 = f 430 * f 654 := (S25 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r696 (E : Eqs s u f) : f 696 = max (f 695) (f 63) := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r697 (E : Eqs s u f) : f 697 = f 696 - f 95 := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r698 (E : Eqs s u f) : f 698 = sel (f 63 < f 697) (f 95) (f 696) := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r699 (E : Eqs s u f) : f 699 = sel (f 63 < f 310) (f 698) (f 40) := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r700 (E : Eqs s u f) : f 700 = f 445 * f 654 := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r701 (E : Eqs s u f) : f 701 = max (f 700) (f 63) := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r702 (E : Eqs s u f) : f 702 = f 701 - f 95 := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r703 (E : Eqs s u f) : f 703 = sel (f 63 < f 702) (f 95) (f 701) := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r704 (E : Eqs s u f) : f 704 = sel (f 63 < f 310) (f 703) (f 41) := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r705 (E : Eqs s u f) : f 705 = f 460 * f 654 := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r706 (E : Eqs s u f) : f 706 = max (f 705) (f 63) := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r707 (E : Eqs s u f) : f 707 = f 706 - f 95 := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r708 (E : Eqs s u f) : f 708 = sel (f 63 < f 707) (f 95) (f 706) := (S25 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S26 (E : Eqs s u f) : f 709 = sel (f 63 < f 310) (f 708) (f 42) ∧ f 710 = f 475 * f 654 ∧ f 711 = max (f 710) (f 63) ∧ f 712 = f 711 - f 95 ∧ f 713 = sel (f 63 < f 712) (f 95) (f 711) ∧ f 714 = sel (f 63 < f 310) (f 713) (f 43) ∧ f 715 = f 490 * f 654 ∧ f 716 = max (f 715) (f 63) ∧ f 717 = f 716 - f 95 ∧ f 718 = sel (f 63 < f 717) (f 95) (f 716) ∧ f 719 = sel (f 63 < f 310) (f 718) (f 44) ∧ f 720 = f 505 * f 654 ∧ f 721 = max (f 720) (f 63) ∧ f 722 = f 721 - f 95 ∧ f 723 = sel (f 63 < f 722) (f 95) (f 721) ∧ f 724 = sel (f 63 < f 310) (f 723) (f 45) ∧ f 725 = f 520 * f 654 ∧ f 726 = max (f 725) (f 63) ∧ f 727 = f 726 - f 95 ∧ f 728 = sel (f 63 < f 727) (f 95) (f 726) ∧ f 729 = sel (f 63 < f 310) (f 728) (f 46) ∧ f 730 = f 524 * f 654 ∧ f 731 = max (f 730) (f 63) ∧ f 732 = f 731 - f 95 ∧ f 733 = sel (f 63 < f 732) (f 95) (f 731) ∧ True := (k26 E).1
theorem r709 (E : Eqs s u f) : f 709 = sel (f 63 < f 310) (f 708) (f 42) := (S26 E).1
theorem r710 (E : Eqs s u f) : f 710 = f 475 * f 654 := (S26 E).2.1
theorem r711 (E : Eqs s u f) : f 711 = max (f 710) (f 63) := (S26 E).2.2.1
theorem r712 (E : Eqs s u f) : f 712 = f 711 - f 95 := (S26 E).2.2.2.1
theorem r713 (E : Eqs s u f) : f 713 = sel (f 63 < f 712) (f 95) (f 711) := (S26 E).2.2.2.2.1
theorem r714 (E : Eqs s u f) : f 714 = sel (f 63 < f 310) (f 713) (f 43) := (S26 E).2.2.2.2.2.1
theorem r715 (E : Eqs s u f) : f 715 = f 490 * f 654 := (S26 E).2.2.2.2.2.2.1
theorem r716 (E : Eqs s u f) : f 716 = max (f 715) (f 63) := (S26 E).2.2.2.2.2.2.2.1
theorem r717 (E : Eqs s u f) : f 717 = f 716 - f 95 := (S26 E).2.2.2.2.2.2.2.2.1
theorem r718 (E : Eqs s u f) : f 718 = sel (f 63 < f 717) (f 95) (f 716) := (S26 E).2.2.2.2.2.2.2.2.2.1
theorem r719 (E : Eqs s u f) : f 719 = sel (f 63 < f 310) (f 718) (f 44) := (S26 E).2.2.2.2.2.2.2.2.2.2.1
theorem r720 (E : Eqs s u f) : f 720 = f 505 * f 654 := (S26 E).2.2.2.2.2.2.2.2.2.2.2.1
theorem r721 (E : Eqs s u f) : f 721 = max (f 720) (f 63) := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r722 (E : Eqs s u f) : f 722 = f 721 - f 95 := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r723 (E : Eqs s u f) : f 723 = sel (f 63 < f 722) (f 95) (f 721) := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r724 (E : Eqs s u f) : f 724 = sel (f 63 < f 310) (f 723) (f 45) := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r725 (E : Eqs s u f) : f 725 = f 520 * f 654 := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r726 (E : Eqs s u f) : f 726 = max (f 725) (f 63) := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r727 (E : Eqs s u f) : f 727 = f 726 - f 95 := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r728 (E : Eqs s u f) : f 728 = sel (f 63 < f 727) (f 95) (f 726) := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r729 (E : Eqs s u f) : f 729 = sel (f 63 < f 310) (f 728) (f 46) := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r730 (E : Eqs s u f) : f 730 = f 524 * f 654 := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r731 (E : Eqs s u f) : f 731 = max (f 730) (f 63) := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r732 (E : Eqs s u f) : f 732 = f 731 - f 95 := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem r733 (E : Eqs s u f) : f 733 = sel (f 63 < f 732) (f 95) (f 731) := (S26 E).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem S27 (E : Eqs s u f) : f 734 = sel (f 63 < f 310) (f 733) (f 47) ∧ f 735 = sel (f 63 < f 310) (f 79) (f 48) ∧ f 736 = sel (f 63 < f 310) (f 63) (f 95) ∧ f 737 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) ∧ f 738 = (((944473296573929) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) ∧ f 739 = (((4951760157141521) : ℤ) : ℝ) / ((4951760157141521099596496896 : ℕ) : ℝ) ∧ True := a27 E
theorem r734 (E : Eqs s u f) : f 734 = sel (f 63 < f 310) (f 733) (f 47) := (S27 E).1
theorem r735 (E : Eqs s u f) : f 735 = sel (f 63 < f 310) (f 79) (f 48) := (S27 E).2.1
theorem r736 (E : Eqs s u f) : f 736 = sel (f 63 < f 310) (f 63) (f 95) := (S27 E).2.2.1
theorem r737 (E : Eqs s u f) : f 737 = (((1152921504606847) : ℤ) : ℝ) / ((1152921504606846976 : ℕ) : ℝ) := (S27 E).2.2.2.1
theorem r738 (E : Eqs s u f) : f 738 = (((944473296573929) : ℤ) : ℝ) / ((9444732965739290427392 : ℕ) : ℝ) := (S27 E).2.2.2.2.1
theorem r739 (E : Eqs s u f) : f 739 = (((4951760157141521) : ℤ) : ℝ) / ((4951760157141521099596496896 : ℕ) : ℝ) := (S27 E).2.2.2.2.2.1
theorem l0 (E : Eqs s u f) : f 0 = (s 0) := E.state 0 (by decide)
theorem l1 (E : Eqs s u f) : f 1 = (s 1) := E.state 1 (by decide)
theorem l2 (E : Eqs s u f) : f 2 = (s 2) := E.state 2 (by decide)
theorem l3 (E : Eqs s u f) : f 3 = (s 3) := E.state 3 (by decide)
theorem l4 (E : Eqs s u f) : f 4 = (s 4) := E.state 4 (by decide)
theorem l5 (E : Eqs s u f) : f 5 = (s 5) := E.state 5 (by decide)
theorem l6 (E : Eqs s u f) : f 6 = (s 6) := E.state 6 (by decide)
theorem l7 (E : Eqs s u f) : f 7 = (s 7) := E.state 7 (by decide)
theorem l8 (E : Eqs s u f) : f 8 = (s 8) := E.state 8 (by decide)
theorem l9 (E : Eqs s u f) : f 9 = (s 9) := E.state 9 (by decide)
theorem l10 (E : Eqs s u f) : f 10 = (s 10) := E.state 10 (by decide)
theorem l11 (E : Eqs s u f) : f 11 = (s 11) := E.state 11 (by decide)
theorem l12 (E : Eqs s u f) : f 12 = (s 12) := E.state 12 (by decide)
theorem l13 (E : Eqs s u f) : f 13 = (s 13) := E.state 13 (by decide)
theorem l14 (E : Eqs s u f) : f 14 = (s 14) := E.state 14 (by decide)
theorem l15 (E : Eqs s u f) : f 15 = (s 15) := E.state 15 (by decide)
theorem l16 (E : Eqs s u f) : f 16 = (s 16) := E.state 16 (by decide)
theorem l17 (E : Eqs s u f) : f 17 = (s 17) := E.state 17 (by decide)
theorem l18 (E : Eqs s u f) : f 18 = (s 18) := E.state 18 (by decide)
theorem l19 (E : Eqs s u f) : f 19 = (s 19) := E.state 19 (by decide)
theorem l20 (E : Eqs s u f) : f 20 = (s 20) := E.state 20 (by decide)
theorem l21 (E : Eqs s u f) : f 21 = (s 21) := E.state 21 (by decide)
theorem l22 (E : Eqs s u f) : f 22 = (s 22) := E.state 22 (by decide)
theorem l23 (E : Eqs s u f) : f 23 = (s 23) := E.state 23 (by decide)
theorem l24 (E : Eqs s u f) : f 24 = (s 24) := E.state 24 (by decide)
theorem l25 (E : Eqs s u f) : f 25 = (s 25) := E.state 25 (by decide)
theorem l26 (E : Eqs s u f) : f 26 = (s 26) := E.state 26 (by decide)
theorem l27 (E : Eqs s u f) : f 27 = (s 27) := E.state 27 (by decide)
theorem l28 (E : Eqs s u f) : f 28 = (s 28) := E.state 28 (by decide)
theorem l29 (E : Eqs s u f) : f 29 = (s 29) := E.state 29 (by decide)
theorem l30 (E : Eqs s u f) : f 30 = (s 30) := E.state 30 (by decide)
theorem l31 (E : Eqs s u f) : f 31 = (s 31) := E.state 31 (by decide)
theorem l32 (E : Eqs s u f) : f 32 = (s 32) := E.state 32 (by decide)
theorem l33 (E : Eqs s u f) : f 33 = (s 33) := E.state 33 (by decide)
theorem l34 (E : Eqs s u f) : f 34 = (s 34) := E.state 34 (by decide)
theorem l35 (E : Eqs s u f) : f 35 = (s 35) := E.state 35 (by decide)
theorem l36 (E : Eqs s u f) : f 36 = (s 36) := E.state 36 (by decide)
theorem l37 (E : Eqs s u f) : f 37 = (s 37) := E.state 37 (by decide)
theorem l38 (E : Eqs s u f) : f 38 = (s 38) := E.state 38 (by decide)
theorem l39 (E : Eqs s u f) : f 39 = (s 39) := E.state 39 (by decide)
theorem l40 (E : Eqs s u f) : f 40 = (s 40) := E.state 40 (by decide)
theorem l41 (E : Eqs s u f) : f 41 = (s 41) := E.state 41 (by decide)
theorem l42 (E : Eqs s u f) : f 42 = (s 42) := E.state 42 (by decide)
theorem l43 (E : Eqs s u f) : f 43 = (s 43) := E.state 43 (by decide)
theorem l44 (E : Eqs s u f) : f 44 = (s 44) := E.state 44 (by decide)
theorem l45 (E : Eqs s u f) : f 45 = (s 45) := E.state 45 (by decide)
theorem l46 (E : Eqs s u f) : f 46 = (s 46) := E.state 46 (by decide)
theorem l47 (E : Eqs s u f) : f 47 = (s 47) := E.state 47 (by decide)
theorem l48 (E : Eqs s u f) : f 48 = (s 48) := E.state 48 (by decide)
theorem l49 (E : Eqs s u f) : f 49 = (s 49) := E.state 49 (by decide)
theorem l50 (E : Eqs s u f) : f 50 = (u 0) := E.input 0 (by decide)
theorem l51 (E : Eqs s u f) : f 51 = (u 1) := E.input 1 (by decide)
theorem l52 (E : Eqs s u f) : f 52 = (u 2) := E.input 2 (by decide)
theorem l53 (E : Eqs s u f) : f 53 = (u 3) := E.input 3 (by decide)
theorem l54 (E : Eqs s u f) : f 54 = (u 4) := E.input 4 (by decide)
theorem l55 (E : Eqs s u f) : f 55 = (u 5) := E.input 5 (by decide)
theorem l56 (E : Eqs s u f) : f 56 = (u 6) := E.input 6 (by decide)
theorem l57 (E : Eqs s u f) : f 57 = (u 7) := E.input 7 (by decide)
theorem l58 (E : Eqs s u f) : f 58 = (u 8) := E.input 8 (by decide)
theorem n63 (E : Eqs s u f) : f 63 = (0:ℝ) := lit_of (r63 E) (by norm_num)
theorem n76 (E : Eqs s u f) : f 76 = (1/2:ℝ) := lit_of (r76 E) (by norm_num)
theorem n95 (E : Eqs s u f) : f 95 = (1:ℝ) := lit_of (r95 E) (by norm_num)
theorem n96 (E : Eqs s u f) : f 96 = (100000000000:ℝ) := lit_of (r96 E) (by norm_num)
theorem n97 (E : Eqs s u f) : f 97 = (-100000000000:ℝ) := lit_of (r97 E) (by norm_num)
theorem n165 (E : Eqs s u f) : f 165 = (5000:ℝ) := lit_of (r165 E) (by norm_num)
theorem n168 (E : Eqs s u f) : f 168 = (100000:ℝ) := lit_of (r168 E) (by norm_num)
theorem n171 (E : Eqs s u f) : f 171 = (50000000000:ℝ) := lit_of (r171 E) (by norm_num)
theorem n174 (E : Eqs s u f) : f 174 = (10000:ℝ) := lit_of (r174 E) (by norm_num)
theorem n177 (E : Eqs s u f) : f 177 = (100000000:ℝ) := lit_of (r177 E) (by norm_num)
theorem n184 (E : Eqs s u f) : f 184 = (1/1000:ℝ) := lit_of (r184 E) (by norm_num)
theorem n193 (E : Eqs s u f) : f 193 = (1/10000000:ℝ) := lit_of (r193 E) (by norm_num)
theorem n198 (E : Eqs s u f) : f 198 = (1/1000000000000:ℝ) := lit_of (r198 E) (by norm_num)
theorem n207 (E : Eqs s u f) : f 207 = (3:ℝ) := lit_of (r207 E) (by norm_num)
theorem n304 (E : Eqs s u f) : f 304 = (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) := lit_of (r304 E) (by norm_num)
theorem n737 (E : Eqs s u f) : f 737 = (1152921504606847/1152921504606846976:ℝ) := lit_of (r737 E) (by norm_num)
theorem n738 (E : Eqs s u f) : f 738 = (944473296573929/9444732965739290427392:ℝ) := lit_of (r738 E) (by norm_num)
theorem n739 (E : Eqs s u f) : f 739 = (4951760157141521/4951760157141521099596496896:ℝ) := lit_of (r739 E) (by norm_num)
def P99 (f : ℕ → ℝ) : Prop := (f 63 < f 98)
theorem b99 (E : Eqs s u f) : Says (f 99) (P99 f) := says_if (r99 E) (n95 E) (n63 E) Iff.rfl
def P100 (f : ℕ → ℝ) : Prop := ¬P99 f
theorem b100 (E : Eqs s u f) : Says (f 100) (P100 f) := says_not (r100 E) (n95 E) (b99 E)
def P102 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 101) ∧ P100 f
theorem b102 (E : Eqs s u f) : Says (f 102) (P102 f) := says_and_not (r102 E) Iff.rfl (n63 E) (b100 E)
def P104 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 103) ∧ P102 f
theorem b104 (E : Eqs s u f) : Says (f 104) (P104 f) := says_and_not (r104 E) Iff.rfl (n63 E) (b102 E)
def P106 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 105) ∧ P104 f
theorem b106 (E : Eqs s u f) : Says (f 106) (P106 f) := says_and_not (r106 E) Iff.rfl (n63 E) (b104 E)
def P108 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 107) ∧ P106 f
theorem b108 (E : Eqs s u f) : Says (f 108) (P108 f) := says_and_not (r108 E) Iff.rfl (n63 E) (b106 E)
def P110 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 109) ∧ P108 f
theorem b110 (E : Eqs s u f) : Says (f 110) (P110 f) := says_and_not (r110 E) Iff.rfl (n63 E) (b108 E)
def P112 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 111) ∧ P110 f
theorem b112 (E : Eqs s u f) : Says (f 112) (P112 f) := says_and_not (r112 E) Iff.rfl (n63 E) (b110 E)
def P114 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 113) ∧ P112 f
theorem b114 (E : Eqs s u f) : Says (f 114) (P114 f) := says_and_not (r114 E) Iff.rfl (n63 E) (b112 E)
def P116 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 115) ∧ P114 f
theorem b116 (E : Eqs s u f) : Says (f 116) (P116 f) := says_and_not (r116 E) Iff.rfl (n63 E) (b114 E)
def P118 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 117) ∧ P116 f
theorem b118 (E : Eqs s u f) : Says (f 118) (P118 f) := says_and_not (r118 E) Iff.rfl (n63 E) (b116 E)
def P120 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 119) ∧ P118 f
theorem b120 (E : Eqs s u f) : Says (f 120) (P120 f) := says_and_not (r120 E) Iff.rfl (n63 E) (b118 E)
def P122 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 121) ∧ P120 f
theorem b122 (E : Eqs s u f) : Says (f 122) (P122 f) := says_and_not (r122 E) Iff.rfl (n63 E) (b120 E)
def P124 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 123) ∧ P122 f
theorem b124 (E : Eqs s u f) : Says (f 124) (P124 f) := says_and_not (r124 E) Iff.rfl (n63 E) (b122 E)
def P126 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 125) ∧ P124 f
theorem b126 (E : Eqs s u f) : Says (f 126) (P126 f) := says_and_not (r126 E) Iff.rfl (n63 E) (b124 E)
def P128 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 127) ∧ P126 f
theorem b128 (E : Eqs s u f) : Says (f 128) (P128 f) := says_and_not (r128 E) Iff.rfl (n63 E) (b126 E)
def P130 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 129) ∧ P128 f
theorem b130 (E : Eqs s u f) : Says (f 130) (P130 f) := says_and_not (r130 E) Iff.rfl (n63 E) (b128 E)
def P132 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 131) ∧ P130 f
theorem b132 (E : Eqs s u f) : Says (f 132) (P132 f) := says_and_not (r132 E) Iff.rfl (n63 E) (b130 E)
def P134 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 133) ∧ P132 f
theorem b134 (E : Eqs s u f) : Says (f 134) (P134 f) := says_and_not (r134 E) Iff.rfl (n63 E) (b132 E)
def P136 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 135) ∧ P134 f
theorem b136 (E : Eqs s u f) : Says (f 136) (P136 f) := says_and_not (r136 E) Iff.rfl (n63 E) (b134 E)
def P138 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 137) ∧ P136 f
theorem b138 (E : Eqs s u f) : Says (f 138) (P138 f) := says_and_not (r138 E) Iff.rfl (n63 E) (b136 E)
def P140 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 139) ∧ P138 f
theorem b140 (E : Eqs s u f) : Says (f 140) (P140 f) := says_and_not (r140 E) Iff.rfl (n63 E) (b138 E)
def P142 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 141) ∧ P140 f
theorem b142 (E : Eqs s u f) : Says (f 142) (P142 f) := says_and_not (r142 E) Iff.rfl (n63 E) (b140 E)
def P144 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 143) ∧ P142 f
theorem b144 (E : Eqs s u f) : Says (f 144) (P144 f) := says_and_not (r144 E) Iff.rfl (n63 E) (b142 E)
def P146 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 145) ∧ P144 f
theorem b146 (E : Eqs s u f) : Says (f 146) (P146 f) := says_and_not (r146 E) Iff.rfl (n63 E) (b144 E)
def P148 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 147) ∧ P146 f
theorem b148 (E : Eqs s u f) : Says (f 148) (P148 f) := says_and_not (r148 E) Iff.rfl (n63 E) (b146 E)
def P150 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 149) ∧ P148 f
theorem b150 (E : Eqs s u f) : Says (f 150) (P150 f) := says_and_not (r150 E) Iff.rfl (n63 E) (b148 E)
def P152 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 151) ∧ P150 f
theorem b152 (E : Eqs s u f) : Says (f 152) (P152 f) := says_and_not (r152 E) Iff.rfl (n63 E) (b150 E)
def P154 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 153) ∧ P152 f
theorem b154 (E : Eqs s u f) : Says (f 154) (P154 f) := says_and_not (r154 E) Iff.rfl (n63 E) (b152 E)
def P156 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 155) ∧ P154 f
theorem b156 (E : Eqs s u f) : Says (f 156) (P156 f) := says_and_not (r156 E) Iff.rfl (n63 E) (b154 E)
def P158 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 157) ∧ P156 f
theorem b158 (E : Eqs s u f) : Says (f 158) (P158 f) := says_and_not (r158 E) Iff.rfl (n63 E) (b156 E)
def P160 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 159) ∧ P158 f
theorem b160 (E : Eqs s u f) : Says (f 160) (P160 f) := says_and_not (r160 E) Iff.rfl (n63 E) (b158 E)
def P162 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 161) ∧ P160 f
theorem b162 (E : Eqs s u f) : Says (f 162) (P162 f) := says_and_not (r162 E) Iff.rfl (n63 E) (b160 E)
def P164 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 163) ∧ P162 f
theorem b164 (E : Eqs s u f) : Says (f 164) (P164 f) := says_and_not (r164 E) Iff.rfl (n63 E) (b162 E)
def P167 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 166) ∧ P164 f
theorem b167 (E : Eqs s u f) : Says (f 167) (P167 f) := says_and_not (r167 E) Iff.rfl (n63 E) (b164 E)
def P170 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 169) ∧ P167 f
theorem b170 (E : Eqs s u f) : Says (f 170) (P170 f) := says_and_not (r170 E) Iff.rfl (n63 E) (b167 E)
def P173 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 172) ∧ P170 f
theorem b173 (E : Eqs s u f) : Says (f 173) (P173 f) := says_and_not (r173 E) Iff.rfl (n63 E) (b170 E)
def P176 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 175) ∧ P173 f
theorem b176 (E : Eqs s u f) : Says (f 176) (P176 f) := says_and_not (r176 E) Iff.rfl (n63 E) (b173 E)
def P179 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 178) ∧ P176 f
theorem b179 (E : Eqs s u f) : Says (f 179) (P179 f) := says_and_not (r179 E) Iff.rfl (n63 E) (b176 E)
def P181 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 180) ∧ P179 f
theorem b181 (E : Eqs s u f) : Says (f 181) (P181 f) := says_and_not (r181 E) Iff.rfl (n63 E) (b179 E)
def P183 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 182) ∧ P181 f
theorem b183 (E : Eqs s u f) : Says (f 183) (P183 f) := says_and_not (r183 E) Iff.rfl (n63 E) (b181 E)
def P186 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 185) ∧ P183 f
theorem b186 (E : Eqs s u f) : Says (f 186) (P186 f) := says_and_not (r186 E) Iff.rfl (n63 E) (b183 E)
def P188 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 187) ∧ P186 f
theorem b188 (E : Eqs s u f) : Says (f 188) (P188 f) := says_and_not (r188 E) Iff.rfl (n63 E) (b186 E)
def P190 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 189) ∧ P188 f
theorem b190 (E : Eqs s u f) : Says (f 190) (P190 f) := says_and_not (r190 E) Iff.rfl (n63 E) (b188 E)
def P192 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 191) ∧ P190 f
theorem b192 (E : Eqs s u f) : Says (f 192) (P192 f) := says_and_not (r192 E) Iff.rfl (n63 E) (b190 E)
def P195 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 194) ∧ P192 f
theorem b195 (E : Eqs s u f) : Says (f 195) (P195 f) := says_and_not (r195 E) Iff.rfl (n63 E) (b192 E)
def P197 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 196) ∧ P195 f
theorem b197 (E : Eqs s u f) : Says (f 197) (P197 f) := says_and_not (r197 E) Iff.rfl (n63 E) (b195 E)
def P200 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 199) ∧ P197 f
theorem b200 (E : Eqs s u f) : Says (f 200) (P200 f) := says_and_not (r200 E) Iff.rfl (n63 E) (b197 E)
def P202 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 201) ∧ P200 f
theorem b202 (E : Eqs s u f) : Says (f 202) (P202 f) := says_and_not (r202 E) Iff.rfl (n63 E) (b200 E)
def P204 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 203) ∧ P202 f
theorem b204 (E : Eqs s u f) : Says (f 204) (P204 f) := says_and_not (r204 E) Iff.rfl (n63 E) (b202 E)
def P206 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 205) ∧ P204 f
theorem b206 (E : Eqs s u f) : Says (f 206) (P206 f) := says_and_not (r206 E) Iff.rfl (n63 E) (b204 E)
def P216 (f : ℕ → ℝ) : Prop := (f 63 < f 215)
theorem b216 (E : Eqs s u f) : Says (f 216) (P216 f) := says_if (r216 E) (n95 E) (n63 E) Iff.rfl
def P217 (f : ℕ → ℝ) : Prop := ¬P216 f
theorem b217 (E : Eqs s u f) : Says (f 217) (P217 f) := says_not (r217 E) (n95 E) (b216 E)
def P218 (f : ℕ → ℝ) : Prop := P206 f ∧ P217 f
theorem b218 (E : Eqs s u f) : Says (f 218) (P218 f) := says_and (r218 E) ((gt_zero (n63 E) rfl).trans (says_pos (b206 E))) (b217 E) (n63 E)
def P222 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 221) ∧ P218 f
theorem b222 (E : Eqs s u f) : Says (f 222) (P222 f) := says_and_not (r222 E) Iff.rfl (n63 E) (b218 E)
def P224 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 223) ∧ P222 f
theorem b224 (E : Eqs s u f) : Says (f 224) (P224 f) := says_and_not (r224 E) Iff.rfl (n63 E) (b222 E)
def P226 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 225) ∧ P224 f
theorem b226 (E : Eqs s u f) : Says (f 226) (P226 f) := says_and_not (r226 E) Iff.rfl (n63 E) (b224 E)
def P228 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 227) ∧ P226 f
theorem b228 (E : Eqs s u f) : Says (f 228) (P228 f) := says_and_not (r228 E) Iff.rfl (n63 E) (b226 E)
def P230 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 229) ∧ P228 f
theorem b230 (E : Eqs s u f) : Says (f 230) (P230 f) := says_and_not (r230 E) Iff.rfl (n63 E) (b228 E)
def P232 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 231) ∧ P230 f
theorem b232 (E : Eqs s u f) : Says (f 232) (P232 f) := says_and_not (r232 E) Iff.rfl (n63 E) (b230 E)
def P234 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 233) ∧ P232 f
theorem b234 (E : Eqs s u f) : Says (f 234) (P234 f) := says_and_not (r234 E) Iff.rfl (n63 E) (b232 E)
def P236 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 235) ∧ P234 f
theorem b236 (E : Eqs s u f) : Says (f 236) (P236 f) := says_and_not (r236 E) Iff.rfl (n63 E) (b234 E)
def P238 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 237) ∧ P236 f
theorem b238 (E : Eqs s u f) : Says (f 238) (P238 f) := says_and_not (r238 E) Iff.rfl (n63 E) (b236 E)
def P240 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 239) ∧ P238 f
theorem b240 (E : Eqs s u f) : Says (f 240) (P240 f) := says_and_not (r240 E) Iff.rfl (n63 E) (b238 E)
def P242 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 241) ∧ P240 f
theorem b242 (E : Eqs s u f) : Says (f 242) (P242 f) := says_and_not (r242 E) Iff.rfl (n63 E) (b240 E)
def P244 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 243) ∧ P242 f
theorem b244 (E : Eqs s u f) : Says (f 244) (P244 f) := says_and_not (r244 E) Iff.rfl (n63 E) (b242 E)
def P246 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 245) ∧ P244 f
theorem b246 (E : Eqs s u f) : Says (f 246) (P246 f) := says_and_not (r246 E) Iff.rfl (n63 E) (b244 E)
def P248 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 247) ∧ P246 f
theorem b248 (E : Eqs s u f) : Says (f 248) (P248 f) := says_and_not (r248 E) Iff.rfl (n63 E) (b246 E)
def P250 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 249) ∧ P248 f
theorem b250 (E : Eqs s u f) : Says (f 250) (P250 f) := says_and_not (r250 E) Iff.rfl (n63 E) (b248 E)
def P252 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 251) ∧ P250 f
theorem b252 (E : Eqs s u f) : Says (f 252) (P252 f) := says_and_not (r252 E) Iff.rfl (n63 E) (b250 E)
def P306 (f : ℕ → ℝ) : Prop := (f 63 < f 305)
theorem b306 (E : Eqs s u f) : Says (f 306) (P306 f) := says_if (r306 E) (n95 E) (n63 E) Iff.rfl
def P308 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 307) ∧ P306 f
theorem b308 (E : Eqs s u f) : Says (f 308) (P308 f) := says_and_not (r308 E) Iff.rfl (n63 E) (b306 E)
def P309 (f : ℕ → ℝ) : Prop := ¬(f 63 < f 49) ∧ P308 f
theorem b309 (E : Eqs s u f) : Says (f 309) (P309 f) := says_and_not (r309 E) Iff.rfl (n63 E) (b308 E)
def P310 (f : ℕ → ℝ) : Prop := P309 f ∧ P252 f
theorem b310 (E : Eqs s u f) : Says (f 310) (P310 f) := says_and (r310 E) ((gt_zero (n63 E) rfl).trans (says_pos (b309 E))) (b252 E) (n63 E)
def P736 (f : ℕ → ℝ) : Prop := ¬P310 f
theorem b736 (E : Eqs s u f) : Says (f 736) (P736 f) := says_unless (r736 E) (n63 E) (n95 E) ((gt_zero (n63 E) rfl).trans (says_pos (b310 E)))
theorem g0 (E : Eqs s u f) : ¬(f 63 < f 98) ↔ ((-100000000000:ℝ) ≤ (s 0)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r98 E) (n97 E) (l0 E))))
theorem g1 (E : Eqs s u f) : ¬(f 63 < f 101) ↔ ((s 0) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r101 E) (l0 E) (n96 E))))
theorem g2 (E : Eqs s u f) : ¬(f 63 < f 103) ↔ ((-100000000000:ℝ) ≤ (s 1)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r103 E) (n97 E) (l1 E))))
theorem g3 (E : Eqs s u f) : ¬(f 63 < f 105) ↔ ((s 1) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r105 E) (l1 E) (n96 E))))
theorem g4 (E : Eqs s u f) : ¬(f 63 < f 107) ↔ ((-100000000000:ℝ) ≤ (s 2)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r107 E) (n97 E) (l2 E))))
theorem g5 (E : Eqs s u f) : ¬(f 63 < f 109) ↔ ((s 2) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r109 E) (l2 E) (n96 E))))
theorem g6 (E : Eqs s u f) : ¬(f 63 < f 111) ↔ ((-100000000000:ℝ) ≤ (s 3)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r111 E) (n97 E) (l3 E))))
theorem g7 (E : Eqs s u f) : ¬(f 63 < f 113) ↔ ((s 3) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r113 E) (l3 E) (n96 E))))
theorem g8 (E : Eqs s u f) : ¬(f 63 < f 115) ↔ ((-100000000000:ℝ) ≤ (s 4)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r115 E) (n97 E) (l4 E))))
theorem g9 (E : Eqs s u f) : ¬(f 63 < f 117) ↔ ((s 4) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r117 E) (l4 E) (n96 E))))
theorem g10 (E : Eqs s u f) : ¬(f 63 < f 119) ↔ ((-100000000000:ℝ) ≤ (s 5)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r119 E) (n97 E) (l5 E))))
theorem g11 (E : Eqs s u f) : ¬(f 63 < f 121) ↔ ((s 5) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r121 E) (l5 E) (n96 E))))
theorem g12 (E : Eqs s u f) : ¬(f 63 < f 123) ↔ ((-100000000000:ℝ) ≤ (s 6)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r123 E) (n97 E) (l6 E))))
theorem g13 (E : Eqs s u f) : ¬(f 63 < f 125) ↔ ((s 6) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r125 E) (l6 E) (n96 E))))
theorem g14 (E : Eqs s u f) : ¬(f 63 < f 127) ↔ ((-100000000000:ℝ) ≤ (s 7)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r127 E) (n97 E) (l7 E))))
theorem g15 (E : Eqs s u f) : ¬(f 63 < f 129) ↔ ((s 7) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r129 E) (l7 E) (n96 E))))
theorem g16 (E : Eqs s u f) : ¬(f 63 < f 131) ↔ ((-100000000000:ℝ) ≤ (s 8)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r131 E) (n97 E) (l8 E))))
theorem g17 (E : Eqs s u f) : ¬(f 63 < f 133) ↔ ((s 8) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r133 E) (l8 E) (n96 E))))
theorem g18 (E : Eqs s u f) : ¬(f 63 < f 135) ↔ ((-100000000000:ℝ) ≤ (s 9)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r135 E) (n97 E) (l9 E))))
theorem g19 (E : Eqs s u f) : ¬(f 63 < f 137) ↔ ((s 9) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r137 E) (l9 E) (n96 E))))
theorem g20 (E : Eqs s u f) : ¬(f 63 < f 139) ↔ ((-100000000000:ℝ) ≤ (s 10)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r139 E) (n97 E) (l10 E))))
theorem g21 (E : Eqs s u f) : ¬(f 63 < f 141) ↔ ((s 10) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r141 E) (l10 E) (n96 E))))
theorem g22 (E : Eqs s u f) : ¬(f 63 < f 143) ↔ ((-100000000000:ℝ) ≤ (s 11)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r143 E) (n97 E) (l11 E))))
theorem g23 (E : Eqs s u f) : ¬(f 63 < f 145) ↔ ((s 11) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r145 E) (l11 E) (n96 E))))
theorem g24 (E : Eqs s u f) : ¬(f 63 < f 147) ↔ ((-100000000000:ℝ) ≤ (s 12)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r147 E) (n97 E) (l12 E))))
theorem g25 (E : Eqs s u f) : ¬(f 63 < f 149) ↔ ((s 12) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r149 E) (l12 E) (n96 E))))
theorem g26 (E : Eqs s u f) : ¬(f 63 < f 151) ↔ ((-100000000000:ℝ) ≤ (s 13)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r151 E) (n97 E) (l13 E))))
theorem g27 (E : Eqs s u f) : ¬(f 63 < f 153) ↔ ((s 13) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r153 E) (l13 E) (n96 E))))
theorem g28 (E : Eqs s u f) : ¬(f 63 < f 155) ↔ ((-100000000000:ℝ) ≤ (s 14)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r155 E) (n97 E) (l14 E))))
theorem g29 (E : Eqs s u f) : ¬(f 63 < f 157) ↔ ((s 14) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r157 E) (l14 E) (n96 E))))
theorem g30 (E : Eqs s u f) : ¬(f 63 < f 159) ↔ ((-100000000000:ℝ) ≤ (s 15)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r159 E) (n97 E) (l15 E))))
theorem g31 (E : Eqs s u f) : ¬(f 63 < f 161) ↔ ((s 15) ≤ (100000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r161 E) (l15 E) (n96 E))))
theorem g32 (E : Eqs s u f) : ¬(f 63 < f 163) ↔ ((1:ℝ) ≤ (u 0)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r163 E) (n95 E) (l50 E))))
theorem g33 (E : Eqs s u f) : ¬(f 63 < f 166) ↔ ((u 0) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r166 E) (l50 E) (n165 E))))
theorem g34 (E : Eqs s u f) : ¬(f 63 < f 169) ↔ ((100000:ℝ) ≤ (u 1)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r169 E) (n168 E) (l51 E))))
theorem g35 (E : Eqs s u f) : ¬(f 63 < f 172) ↔ ((u 1) ≤ (50000000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r172 E) (l51 E) (n171 E))))
theorem g36 (E : Eqs s u f) : ¬(f 63 < f 175) ↔ ((10000:ℝ) ≤ (u 2)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r175 E) (n174 E) (l52 E))))
theorem g37 (E : Eqs s u f) : ¬(f 63 < f 178) ↔ ((u 2) ≤ (100000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r178 E) (l52 E) (n177 E))))
theorem g38 (E : Eqs s u f) : ¬(f 63 < f 180) ↔ ((10000:ℝ) ≤ (u 3)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r180 E) (n174 E) (l53 E))))
theorem g39 (E : Eqs s u f) : ¬(f 63 < f 182) ↔ ((u 3) ≤ (100000000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r182 E) (l53 E) (n177 E))))
theorem g40 (E : Eqs s u f) : ¬(f 63 < f 185) ↔ ((1/1000:ℝ) ≤ (u 4)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r185 E) (n184 E) (l54 E))))
theorem g41 (E : Eqs s u f) : ¬(f 63 < f 187) ↔ ((u 4) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r187 E) (l54 E) (n165 E))))
theorem g42 (E : Eqs s u f) : ¬(f 63 < f 189) ↔ ((1/1000:ℝ) ≤ (u 5)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r189 E) (n184 E) (l55 E))))
theorem g43 (E : Eqs s u f) : ¬(f 63 < f 191) ↔ ((u 5) ≤ (5000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r191 E) (l55 E) (n165 E))))
theorem g44 (E : Eqs s u f) : ¬(f 63 < f 194) ↔ ((1/10000000:ℝ) ≤ (u 6)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r194 E) (n193 E) (l56 E))))
theorem g45 (E : Eqs s u f) : ¬(f 63 < f 196) ↔ ((u 6) ≤ (1:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r196 E) (l56 E) (n95 E))))
theorem g46 (E : Eqs s u f) : ¬(f 63 < f 199) ↔ ((1/1000000000000:ℝ) ≤ (u 7)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r199 E) (n198 E) (l57 E))))
theorem g47 (E : Eqs s u f) : ¬(f 63 < f 201) ↔ ((u 7) ≤ (100000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r201 E) (l57 E) (n168 E))))
theorem e0 (x0 : ℝ) : (-x0) = ((0:ℝ) - x0) := by field_identity
theorem g48 (E : Eqs s u f) : ¬(f 63 < f 203) ↔ ((0:ℝ) ≤ (u 8)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((neg_of (r203 E) (l58 E)).trans (e0 (u 8)))))
theorem g49 (E : Eqs s u f) : ¬(f 63 < f 205) ↔ ((u 8) ≤ (10000:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff (sub_of (r205 E) (l58 E) (n174 E))))
theorem g50 (E : Eqs s u f) : ¬(f 63 < f 307) ↔ ((0:ℝ) ≤ (s 49)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((neg_of (r307 E) (l49 E)).trans (e0 (s 49)))))
theorem e1 (x0 : ℝ) : x0 = (x0 - (0:ℝ)) := by field_identity
theorem g51 (E : Eqs s u f) : ¬(f 63 < f 49) ↔ ((s 49) ≤ (0:ℝ)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((l49 E).trans (e1 (s 49)))))
noncomputable def p66 (s u : ℕ → ℝ) : ℝ := ((u 2)⁻¹)
theorem t66 (E : Eqs s u f) : f 66 = (p66 s u) := (rcp_of (r66 E) (l52 E))
noncomputable def p209 (s u : ℕ → ℝ) : ℝ := ((u 4) * (p66 s u))
theorem t209 (E : Eqs s u f) : f 209 = (p209 s u) := (mul_of (r209 E) (l54 E) (t66 E))
noncomputable def p70 (s u : ℕ → ℝ) : ℝ := ((u 3)⁻¹)
theorem t70 (E : Eqs s u f) : f 70 = (p70 s u) := (rcp_of (r70 E) (l53 E))
noncomputable def p210 (s u : ℕ → ℝ) : ℝ := ((u 5) * (p70 s u))
theorem t210 (E : Eqs s u f) : f 210 = (p210 s u) := (mul_of (r210 E) (l55 E) (t70 E))
theorem e2 (x0 x1 x2 x3 : ℝ) : ((x0 * (x1⁻¹)) - (x2 * (x3⁻¹))) = ((x0 / x1) - (x2 / x3)) := by field_identity
theorem e3 (x0 x1 : ℝ) : (x0 * (x1⁻¹)) = (x0 / x1) := by field_identity
theorem t212 (E : Eqs s u f) : f 212 = (max ((u 4) / (u 2)) ((u 5) / (u 3))) := ((max_sel (r212 E) (n63 E) ((sub_of (r211 E) (t209 E) (t210 E)).trans (e2 (u 4) (u 2) (u 5) (u 3))) ((t209 E).trans (e3 (u 4) (u 2))) ((t210 E).trans (e3 (u 5) (u 3)))))
theorem e4 (x0 x1 x2 : ℝ) : (((x0 * (3:ℝ)) * x1) - (x2 * x2)) = ((((3:ℝ) * x0) * x1) - (x2 ^ 2)) := by field_identity
theorem g52 (E : Eqs s u f) : ¬(f 63 < f 215) ↔ ((((3:ℝ) * (u 7)) * (max ((u 4) / (u 2)) ((u 5) / (u 3)))) ≤ ((u 6) ^ 2)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r215 E) (mul_of (r213 E) (mul_of (r208 E) (l57 E) (n207 E)) (t212 E)) (mul_of (r214 E) (l56 E) (l56 E))).trans (e4 (u 7) (max ((u 4) / (u 2)) ((u 5) / (u 3))) (u 6)))))
noncomputable def p220 (s u : ℕ → ℝ) : ℝ := ((u 0) * (-(u 2)))
theorem t220 (E : Eqs s u f) : f 220 = (p220 s u) := (mul_of (r220 E) (l50 E) (neg_of (r219 E) (l52 E)))
theorem e5 (x0 x1 x2 : ℝ) : ((x0 * (-x1)) - x2) = (((-x1) * x0) - x2) := by field_identity
theorem g53 (E : Eqs s u f) : ¬(f 63 < f 221) ↔ (((-(u 2)) * (u 0)) ≤ (s 0)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r221 E) (t220 E) (l0 E)).trans (e5 (u 0) (u 2) (s 0)))))
theorem g54 (E : Eqs s u f) : ¬(f 63 < f 223) ↔ (((-(u 2)) * (u 0)) ≤ (s 1)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r223 E) (t220 E) (l1 E)).trans (e5 (u 0) (u 2) (s 1)))))
theorem g55 (E : Eqs s u f) : ¬(f 63 < f 225) ↔ (((-(u 2)) * (u 0)) ≤ (s 2)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r225 E) (t220 E) (l2 E)).trans (e5 (u 0) (u 2) (s 2)))))
theorem g56 (E : Eqs s u f) : ¬(f 63 < f 227) ↔ (((-(u 2)) * (u 0)) ≤ (s 3)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r227 E) (t220 E) (l3 E)).trans (e5 (u 0) (u 2) (s 3)))))
theorem g57 (E : Eqs s u f) : ¬(f 63 < f 229) ↔ (((-(u 2)) * (u 0)) ≤ (s 4)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r229 E) (t220 E) (l4 E)).trans (e5 (u 0) (u 2) (s 4)))))
theorem g58 (E : Eqs s u f) : ¬(f 63 < f 231) ↔ (((-(u 2)) * (u 0)) ≤ (s 5)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r231 E) (t220 E) (l5 E)).trans (e5 (u 0) (u 2) (s 5)))))
theorem g59 (E : Eqs s u f) : ¬(f 63 < f 233) ↔ (((-(u 2)) * (u 0)) ≤ (s 6)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r233 E) (t220 E) (l6 E)).trans (e5 (u 0) (u 2) (s 6)))))
theorem g60 (E : Eqs s u f) : ¬(f 63 < f 235) ↔ (((-(u 2)) * (u 0)) ≤ (s 7)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r235 E) (t220 E) (l7 E)).trans (e5 (u 0) (u 2) (s 7)))))
theorem g61 (E : Eqs s u f) : ¬(f 63 < f 237) ↔ (((-(u 2)) * (u 0)) ≤ (s 8)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r237 E) (t220 E) (l8 E)).trans (e5 (u 0) (u 2) (s 8)))))
theorem g62 (E : Eqs s u f) : ¬(f 63 < f 239) ↔ (((-(u 2)) * (u 0)) ≤ (s 9)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r239 E) (t220 E) (l9 E)).trans (e5 (u 0) (u 2) (s 9)))))
theorem g63 (E : Eqs s u f) : ¬(f 63 < f 241) ↔ (((-(u 2)) * (u 0)) ≤ (s 10)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r241 E) (t220 E) (l10 E)).trans (e5 (u 0) (u 2) (s 10)))))
theorem g64 (E : Eqs s u f) : ¬(f 63 < f 243) ↔ (((-(u 2)) * (u 0)) ≤ (s 11)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r243 E) (t220 E) (l11 E)).trans (e5 (u 0) (u 2) (s 11)))))
theorem g65 (E : Eqs s u f) : ¬(f 63 < f 245) ↔ (((-(u 2)) * (u 0)) ≤ (s 12)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r245 E) (t220 E) (l12 E)).trans (e5 (u 0) (u 2) (s 12)))))
theorem g66 (E : Eqs s u f) : ¬(f 63 < f 247) ↔ (((-(u 2)) * (u 0)) ≤ (s 13)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r247 E) (t220 E) (l13 E)).trans (e5 (u 0) (u 2) (s 13)))))
theorem g67 (E : Eqs s u f) : ¬(f 63 < f 249) ↔ (((-(u 2)) * (u 0)) ≤ (s 14)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r249 E) (t220 E) (l14 E)).trans (e5 (u 0) (u 2) (s 14)))))
theorem g68 (E : Eqs s u f) : ¬(f 63 < f 251) ↔ (((-(u 2)) * (u 0)) ≤ (s 15)) := ((not_congr (gt_zero (n63 E) rfl)).trans (le_iff ((sub_of (r251 E) (t220 E) (l15 E)).trans (e5 (u 0) (u 2) (s 15)))))
theorem m253 (E : Eqs s u f) (h : Valid s u) : f 253 ≤ (100000000000:ℝ) := abs_le_of (r253 E) (l0 E) h.1.1.1 h.1.1.2.1 (by norm_num) (by norm_num)
theorem m254 (E : Eqs s u f) (h : Valid s u) : f 254 ≤ (100000000000:ℝ) := abs_le_of (r254 E) (l1 E) h.1.1.2.2.1 h.1.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m255 (E : Eqs s u f) (h : Valid s u) : f 255 ≤ (200000000000:ℝ) := add_bound (r255 E) (m253 E h) (m254 E h) (by norm_num)
theorem m256 (E : Eqs s u f) (h : Valid s u) : f 256 ≤ (100000000000:ℝ) := abs_le_of (r256 E) (l2 E) h.1.1.2.2.2.2.1 h.1.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m257 (E : Eqs s u f) (h : Valid s u) : f 257 ≤ (300000000000:ℝ) := add_bound (r257 E) (m255 E h) (m256 E h) (by norm_num)
theorem m258 (E : Eqs s u f) (h : Valid s u) : f 258 ≤ (100000000000:ℝ) := abs_le_of (r258 E) (l3 E) h.1.1.2.2.2.2.2.2.1 h.1.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m259 (E : Eqs s u f) (h : Valid s u) : f 259 ≤ (400000000000:ℝ) := add_bound (r259 E) (m257 E h) (m258 E h) (by norm_num)
theorem m260 (E : Eqs s u f) (h : Valid s u) : f 260 ≤ (100000000000:ℝ) := abs_le_of (r260 E) (l4 E) h.1.2.1.1 h.1.2.1.2.1 (by norm_num) (by norm_num)
theorem m261 (E : Eqs s u f) (h : Valid s u) : f 261 ≤ (500000000000:ℝ) := add_bound (r261 E) (m259 E h) (m260 E h) (by norm_num)
theorem m262 (E : Eqs s u f) (h : Valid s u) : f 262 ≤ (100000000000:ℝ) := abs_le_of (r262 E) (l5 E) h.1.2.1.2.2.1 h.1.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m263 (E : Eqs s u f) (h : Valid s u) : f 263 ≤ (600000000000:ℝ) := add_bound (r263 E) (m261 E h) (m262 E h) (by norm_num)
theorem m264 (E : Eqs s u f) (h : Valid s u) : f 264 ≤ (100000000000:ℝ) := abs_le_of (r264 E) (l6 E) h.1.2.1.2.2.2.2.1 h.1.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m265 (E : Eqs s u f) (h : Valid s u) : f 265 ≤ (700000000000:ℝ) := add_bound (r265 E) (m263 E h) (m264 E h) (by norm_num)
theorem m266 (E : Eqs s u f) (h : Valid s u) : f 266 ≤ (100000000000:ℝ) := abs_le_of (r266 E) (l7 E) h.1.2.1.2.2.2.2.2.2.1 h.1.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m267 (E : Eqs s u f) (h : Valid s u) : f 267 ≤ (800000000000:ℝ) := add_bound (r267 E) (m265 E h) (m266 E h) (by norm_num)
theorem m268 (E : Eqs s u f) (h : Valid s u) : f 268 ≤ (100000000000:ℝ) := abs_le_of (r268 E) (l8 E) h.1.2.2.1.1 h.1.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m269 (E : Eqs s u f) (h : Valid s u) : f 269 ≤ (900000000000:ℝ) := add_bound (r269 E) (m267 E h) (m268 E h) (by norm_num)
theorem m270 (E : Eqs s u f) (h : Valid s u) : f 270 ≤ (100000000000:ℝ) := abs_le_of (r270 E) (l9 E) h.1.2.2.1.2.2.1 h.1.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m271 (E : Eqs s u f) (h : Valid s u) : f 271 ≤ (1000000000000:ℝ) := add_bound (r271 E) (m269 E h) (m270 E h) (by norm_num)
theorem m272 (E : Eqs s u f) (h : Valid s u) : f 272 ≤ (100000000000:ℝ) := abs_le_of (r272 E) (l10 E) h.1.2.2.1.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m273 (E : Eqs s u f) (h : Valid s u) : f 273 ≤ (1100000000000:ℝ) := add_bound (r273 E) (m271 E h) (m272 E h) (by norm_num)
theorem m274 (E : Eqs s u f) (h : Valid s u) : f 274 ≤ (100000000000:ℝ) := abs_le_of (r274 E) (l11 E) h.1.2.2.1.2.2.2.2.2.2.1 h.1.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m275 (E : Eqs s u f) (h : Valid s u) : f 275 ≤ (1200000000000:ℝ) := add_bound (r275 E) (m273 E h) (m274 E h) (by norm_num)
theorem m276 (E : Eqs s u f) (h : Valid s u) : f 276 ≤ (100000000000:ℝ) := abs_le_of (r276 E) (l12 E) h.1.2.2.2.1.1 h.1.2.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m277 (E : Eqs s u f) (h : Valid s u) : f 277 ≤ (1300000000000:ℝ) := add_bound (r277 E) (m275 E h) (m276 E h) (by norm_num)
theorem m278 (E : Eqs s u f) (h : Valid s u) : f 278 ≤ (100000000000:ℝ) := abs_le_of (r278 E) (l13 E) h.1.2.2.2.1.2.2.1 h.1.2.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m279 (E : Eqs s u f) (h : Valid s u) : f 279 ≤ (1400000000000:ℝ) := add_bound (r279 E) (m277 E h) (m278 E h) (by norm_num)
theorem m280 (E : Eqs s u f) (h : Valid s u) : f 280 ≤ (100000000000:ℝ) := abs_le_of (r280 E) (l14 E) h.1.2.2.2.1.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m281 (E : Eqs s u f) (h : Valid s u) : f 281 ≤ (1500000000000:ℝ) := add_bound (r281 E) (m279 E h) (m280 E h) (by norm_num)
theorem m282 (E : Eqs s u f) (h : Valid s u) : f 282 ≤ (100000000000:ℝ) := abs_le_of (r282 E) (l15 E) h.1.2.2.2.1.2.2.2.2.2.2.1 h.1.2.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m283 (E : Eqs s u f) (h : Valid s u) : f 283 ≤ (1600000000000:ℝ) := add_bound (r283 E) (m281 E h) (m282 E h) (by norm_num)
theorem m284 (E : Eqs s u f) (h : Valid s u) : f 284 ≤ (0:ℝ) := abs_le_of (r284 E) (l49 E) h.2.1.1 h.2.1.2.1 (by norm_num) (by norm_num)
theorem m285 (E : Eqs s u f) (h : Valid s u) : f 285 ≤ (1600000000000:ℝ) := add_bound (r285 E) (m283 E h) (m284 E h) (by norm_num)
theorem m286 (E : Eqs s u f) (h : Valid s u) : f 286 ≤ (5000:ℝ) := abs_le_of (r286 E) (l50 E) h.1.2.2.2.2.1.1 h.1.2.2.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m287 (E : Eqs s u f) (h : Valid s u) : f 287 ≤ (1600000005000:ℝ) := add_bound (r287 E) (m285 E h) (m286 E h) (by norm_num)
theorem m288 (E : Eqs s u f) (h : Valid s u) : f 288 ≤ (50000000000:ℝ) := abs_le_of (r288 E) (l51 E) h.1.2.2.2.2.1.2.2.1 h.1.2.2.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m289 (E : Eqs s u f) (h : Valid s u) : f 289 ≤ (1650000005000:ℝ) := add_bound (r289 E) (m287 E h) (m288 E h) (by norm_num)
theorem m290 (E : Eqs s u f) (h : Valid s u) : f 290 ≤ (100000000:ℝ) := abs_le_of (r290 E) (l52 E) h.1.2.2.2.2.1.2.2.2.2.1 h.1.2.2.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m291 (E : Eqs s u f) (h : Valid s u) : f 291 ≤ (1650100005000:ℝ) := add_bound (r291 E) (m289 E h) (m290 E h) (by norm_num)
theorem m292 (E : Eqs s u f) (h : Valid s u) : f 292 ≤ (100000000:ℝ) := abs_le_of (r292 E) (l53 E) h.1.2.2.2.2.1.2.2.2.2.2.2.1 h.1.2.2.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m293 (E : Eqs s u f) (h : Valid s u) : f 293 ≤ (1650200005000:ℝ) := add_bound (r293 E) (m291 E h) (m292 E h) (by norm_num)
theorem m294 (E : Eqs s u f) (h : Valid s u) : f 294 ≤ (5000:ℝ) := abs_le_of (r294 E) (l54 E) h.1.2.2.2.2.2.1.1 h.1.2.2.2.2.2.1.2.1 (by norm_num) (by norm_num)
theorem m295 (E : Eqs s u f) (h : Valid s u) : f 295 ≤ (1650200010000:ℝ) := add_bound (r295 E) (m293 E h) (m294 E h) (by norm_num)
theorem m296 (E : Eqs s u f) (h : Valid s u) : f 296 ≤ (5000:ℝ) := abs_le_of (r296 E) (l55 E) h.1.2.2.2.2.2.1.2.2.1 h.1.2.2.2.2.2.1.2.2.2.1 (by norm_num) (by norm_num)
theorem m297 (E : Eqs s u f) (h : Valid s u) : f 297 ≤ (1650200015000:ℝ) := add_bound (r297 E) (m295 E h) (m296 E h) (by norm_num)
theorem m298 (E : Eqs s u f) (h : Valid s u) : f 298 ≤ (1:ℝ) := abs_le_of (r298 E) (l56 E) h.1.2.2.2.2.2.1.2.2.2.2.1 h.1.2.2.2.2.2.1.2.2.2.2.2.1 (by norm_num) (by norm_num)
theorem m299 (E : Eqs s u f) (h : Valid s u) : f 299 ≤ (1650200015001:ℝ) := add_bound (r299 E) (m297 E h) (m298 E h) (by norm_num)
theorem m300 (E : Eqs s u f) (h : Valid s u) : f 300 ≤ (100000:ℝ) := abs_le_of (r300 E) (l57 E) h.1.2.2.2.2.2.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m301 (E : Eqs s u f) (h : Valid s u) : f 301 ≤ (1650200115001:ℝ) := add_bound (r301 E) (m299 E h) (m300 E h) (by norm_num)
theorem m302 (E : Eqs s u f) (h : Valid s u) : f 302 ≤ (10000:ℝ) := abs_le_of (r302 E) (l58 E) h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2 (by norm_num) (by norm_num)
theorem m303 (E : Eqs s u f) (h : Valid s u) : f 303 ≤ (1650200125001:ℝ) := add_bound (r303 E) (m301 E h) (m302 E h) (by norm_num)
theorem back (E : Eqs s u f) (q : P310 f) : Valid s u := by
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
  have q40 := q38.1
  have q41 := q38.2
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
  have q76 := q75.1
  have q77 := q75.2
  have q78 := q77.1
  have q79 := q77.2
  have q80 := q79.1
  have q81 := q79.2
  have q82 := q81.1
  have q83 := q81.2
  have q84 := q83.1
  have q85 := q83.2
  have q86 := q85.1
  have q87 := q85.2
  have q88 := q87.1
  have q89 := q87.2
  have q90 := q89.1
  have q91 := q89.2
  have q92 := q91.1
  have q93 := q91.2
  have q94 := q93.1
  have q95 := q93.2
  have q96 := q95.1
  have q97 := q95.2
  have q98 := q97.1
  have q99 := q97.2
  have q100 := q99.1
  have q101 := q99.2
  have q102 := q101.1
  have q103 := q101.2
  have q104 := q103.1
  have q105 := q103.2
  have q106 := q105.1
  have q107 := q105.2
  have q108 := q107.1
  have q109 := q107.2
  have q110 := q109.1
  have q111 := q109.2
  have q112 := q111.1
  have q113 := q111.2
  have q114 := q113.1
  have q115 := q113.2
  have q116 := q115.1
  have q117 := q115.2
  have q118 := q117.1
  have q119 := q117.2
  have q120 := q119.1
  have q121 := q119.2
  have q122 := q121.1
  have q123 := q121.2
  have q124 := q123.1
  have q125 := q123.2
  have q126 := q125.1
  have q127 := q125.2
  have q128 := q127.1
  have q129 := q127.2
  have q130 := q129.1
  have q131 := q129.2
  have q132 := q131.1
  have q133 := q131.2
  have q134 := q133.1
  have q135 := q133.2
  have q136 := q135.1
  have q137 := q135.2
  exact (And.intro (And.intro (And.intro ((g0 E).1 q137) (And.intro ((g1 E).1 q136) (And.intro ((g2 E).1 q134) (And.intro ((g3 E).1 q132) (And.intro ((g4 E).1 q130) (And.intro ((g5 E).1 q128) (And.intro ((g6 E).1 q126) ((g7 E).1 q124)))))))) (And.intro (And.intro ((g8 E).1 q122) (And.intro ((g9 E).1 q120) (And.intro ((g10 E).1 q118) (And.intro ((g11 E).1 q116) (And.intro ((g12 E).1 q114) (And.intro ((g13 E).1 q112) (And.intro ((g14 E).1 q110) ((g15 E).1 q108)))))))) (And.intro (And.intro ((g16 E).1 q106) (And.intro ((g17 E).1 q104) (And.intro ((g18 E).1 q102) (And.intro ((g19 E).1 q100) (And.intro ((g20 E).1 q98) (And.intro ((g21 E).1 q96) (And.intro ((g22 E).1 q94) ((g23 E).1 q92)))))))) (And.intro (And.intro ((g24 E).1 q90) (And.intro ((g25 E).1 q88) (And.intro ((g26 E).1 q86) (And.intro ((g27 E).1 q84) (And.intro ((g28 E).1 q82) (And.intro ((g29 E).1 q80) (And.intro ((g30 E).1 q78) ((g31 E).1 q76)))))))) (And.intro (And.intro ((g32 E).1 q74) (And.intro ((g33 E).1 q72) (And.intro ((g34 E).1 q70) (And.intro ((g35 E).1 q68) (And.intro ((g36 E).1 q66) (And.intro ((g37 E).1 q64) (And.intro ((g38 E).1 q62) ((g39 E).1 q60)))))))) (And.intro (And.intro ((g40 E).1 q58) (And.intro ((g41 E).1 q56) (And.intro ((g42 E).1 q54) (And.intro ((g43 E).1 q52) (And.intro ((g44 E).1 q50) (And.intro ((g45 E).1 q48) (And.intro ((g46 E).1 q46) ((g47 E).1 q44)))))))) (And.intro ((g48 E).1 q42) ((g49 E).1 q40)))))))) (And.intro (And.intro ((g50 E).1 q4) (And.intro ((g51 E).1 q2) (And.intro ((g52 E).1 q39) (And.intro ((g53 E).1 q36) (And.intro ((g54 E).1 q34) (And.intro ((g55 E).1 q32) (And.intro ((g56 E).1 q30) ((g57 E).1 q28)))))))) (And.intro (And.intro ((g58 E).1 q26) (And.intro ((g59 E).1 q24) (And.intro ((g60 E).1 q22) (And.intro ((g61 E).1 q20) (And.intro ((g62 E).1 q18) (And.intro ((g63 E).1 q16) (And.intro ((g64 E).1 q14) ((g65 E).1 q12)))))))) (And.intro ((g66 E).1 q10) (And.intro ((g67 E).1 q8) ((g68 E).1 q6))))))
theorem forth (E : Eqs s u f) (h : Valid s u) : P310 f := by
  have v102 : P102 f := And.intro ((g1 E).2 h.1.1.2.1) ((g0 E).2 h.1.1.1)
  have v104 : P104 f := And.intro ((g2 E).2 h.1.1.2.2.1) v102
  have v106 : P106 f := And.intro ((g3 E).2 h.1.1.2.2.2.1) v104
  have v108 : P108 f := And.intro ((g4 E).2 h.1.1.2.2.2.2.1) v106
  have v110 : P110 f := And.intro ((g5 E).2 h.1.1.2.2.2.2.2.1) v108
  have v112 : P112 f := And.intro ((g6 E).2 h.1.1.2.2.2.2.2.2.1) v110
  have v114 : P114 f := And.intro ((g7 E).2 h.1.1.2.2.2.2.2.2.2) v112
  have v116 : P116 f := And.intro ((g8 E).2 h.1.2.1.1) v114
  have v118 : P118 f := And.intro ((g9 E).2 h.1.2.1.2.1) v116
  have v120 : P120 f := And.intro ((g10 E).2 h.1.2.1.2.2.1) v118
  have v122 : P122 f := And.intro ((g11 E).2 h.1.2.1.2.2.2.1) v120
  have v124 : P124 f := And.intro ((g12 E).2 h.1.2.1.2.2.2.2.1) v122
  have v126 : P126 f := And.intro ((g13 E).2 h.1.2.1.2.2.2.2.2.1) v124
  have v128 : P128 f := And.intro ((g14 E).2 h.1.2.1.2.2.2.2.2.2.1) v126
  have v130 : P130 f := And.intro ((g15 E).2 h.1.2.1.2.2.2.2.2.2.2) v128
  have v132 : P132 f := And.intro ((g16 E).2 h.1.2.2.1.1) v130
  have v134 : P134 f := And.intro ((g17 E).2 h.1.2.2.1.2.1) v132
  have v136 : P136 f := And.intro ((g18 E).2 h.1.2.2.1.2.2.1) v134
  have v138 : P138 f := And.intro ((g19 E).2 h.1.2.2.1.2.2.2.1) v136
  have v140 : P140 f := And.intro ((g20 E).2 h.1.2.2.1.2.2.2.2.1) v138
  have v142 : P142 f := And.intro ((g21 E).2 h.1.2.2.1.2.2.2.2.2.1) v140
  have v144 : P144 f := And.intro ((g22 E).2 h.1.2.2.1.2.2.2.2.2.2.1) v142
  have v146 : P146 f := And.intro ((g23 E).2 h.1.2.2.1.2.2.2.2.2.2.2) v144
  have v148 : P148 f := And.intro ((g24 E).2 h.1.2.2.2.1.1) v146
  have v150 : P150 f := And.intro ((g25 E).2 h.1.2.2.2.1.2.1) v148
  have v152 : P152 f := And.intro ((g26 E).2 h.1.2.2.2.1.2.2.1) v150
  have v154 : P154 f := And.intro ((g27 E).2 h.1.2.2.2.1.2.2.2.1) v152
  have v156 : P156 f := And.intro ((g28 E).2 h.1.2.2.2.1.2.2.2.2.1) v154
  have v158 : P158 f := And.intro ((g29 E).2 h.1.2.2.2.1.2.2.2.2.2.1) v156
  have v160 : P160 f := And.intro ((g30 E).2 h.1.2.2.2.1.2.2.2.2.2.2.1) v158
  have v162 : P162 f := And.intro ((g31 E).2 h.1.2.2.2.1.2.2.2.2.2.2.2) v160
  have v164 : P164 f := And.intro ((g32 E).2 h.1.2.2.2.2.1.1) v162
  have v167 : P167 f := And.intro ((g33 E).2 h.1.2.2.2.2.1.2.1) v164
  have v170 : P170 f := And.intro ((g34 E).2 h.1.2.2.2.2.1.2.2.1) v167
  have v173 : P173 f := And.intro ((g35 E).2 h.1.2.2.2.2.1.2.2.2.1) v170
  have v176 : P176 f := And.intro ((g36 E).2 h.1.2.2.2.2.1.2.2.2.2.1) v173
  have v179 : P179 f := And.intro ((g37 E).2 h.1.2.2.2.2.1.2.2.2.2.2.1) v176
  have v181 : P181 f := And.intro ((g38 E).2 h.1.2.2.2.2.1.2.2.2.2.2.2.1) v179
  have v183 : P183 f := And.intro ((g39 E).2 h.1.2.2.2.2.1.2.2.2.2.2.2.2) v181
  have v186 : P186 f := And.intro ((g40 E).2 h.1.2.2.2.2.2.1.1) v183
  have v188 : P188 f := And.intro ((g41 E).2 h.1.2.2.2.2.2.1.2.1) v186
  have v190 : P190 f := And.intro ((g42 E).2 h.1.2.2.2.2.2.1.2.2.1) v188
  have v192 : P192 f := And.intro ((g43 E).2 h.1.2.2.2.2.2.1.2.2.2.1) v190
  have v195 : P195 f := And.intro ((g44 E).2 h.1.2.2.2.2.2.1.2.2.2.2.1) v192
  have v197 : P197 f := And.intro ((g45 E).2 h.1.2.2.2.2.2.1.2.2.2.2.2.1) v195
  have v200 : P200 f := And.intro ((g46 E).2 h.1.2.2.2.2.2.1.2.2.2.2.2.2.1) v197
  have v202 : P202 f := And.intro ((g47 E).2 h.1.2.2.2.2.2.1.2.2.2.2.2.2.2) v200
  have v204 : P204 f := And.intro ((g48 E).2 h.1.2.2.2.2.2.2.1) v202
  have v206 : P206 f := And.intro ((g49 E).2 h.1.2.2.2.2.2.2.2) v204
  have v218 : P218 f := And.intro v206 ((g52 E).2 h.2.1.2.2.1)
  have v222 : P222 f := And.intro ((g53 E).2 h.2.1.2.2.2.1) v218
  have v224 : P224 f := And.intro ((g54 E).2 h.2.1.2.2.2.2.1) v222
  have v226 : P226 f := And.intro ((g55 E).2 h.2.1.2.2.2.2.2.1) v224
  have v228 : P228 f := And.intro ((g56 E).2 h.2.1.2.2.2.2.2.2.1) v226
  have v230 : P230 f := And.intro ((g57 E).2 h.2.1.2.2.2.2.2.2.2) v228
  have v232 : P232 f := And.intro ((g58 E).2 h.2.2.1.1) v230
  have v234 : P234 f := And.intro ((g59 E).2 h.2.2.1.2.1) v232
  have v236 : P236 f := And.intro ((g60 E).2 h.2.2.1.2.2.1) v234
  have v238 : P238 f := And.intro ((g61 E).2 h.2.2.1.2.2.2.1) v236
  have v240 : P240 f := And.intro ((g62 E).2 h.2.2.1.2.2.2.2.1) v238
  have v242 : P242 f := And.intro ((g63 E).2 h.2.2.1.2.2.2.2.2.1) v240
  have v244 : P244 f := And.intro ((g64 E).2 h.2.2.1.2.2.2.2.2.2.1) v242
  have v246 : P246 f := And.intro ((g65 E).2 h.2.2.1.2.2.2.2.2.2.2) v244
  have v248 : P248 f := And.intro ((g66 E).2 h.2.2.2.1) v246
  have v250 : P250 f := And.intro ((g67 E).2 h.2.2.2.2.1) v248
  have v252 : P252 f := And.intro ((g68 E).2 h.2.2.2.2.2) v250
  have v308 : P308 f := And.intro ((g50 E).2 h.2.1.1) ((gt_zero (n63 E) rfl).2 (fits (r305 E) (n304 E) (m303 E h) (by norm_num)))
  have v309 : P309 f := And.intro ((g51 E).2 h.2.1.2.1) v308
  have v310 : P310 f := And.intro v309 v252
  exact v310
theorem valid (E : Eqs s u f) : f 63 < f 310 ↔ Valid s u :=
  ((gt_zero (n63 E) rfl).trans (says_pos (b310 E))).trans ⟨back E, forth E⟩
noncomputable def p89 (s u : ℕ → ℝ) : ℝ := ((u 6)⁻¹)
theorem t89 (E : Eqs s u f) : f 89 = (p89 s u) := (rcp_of (r89 E) (l56 E))
noncomputable def p60 (s u : ℕ → ℝ) : ℝ := ((u 8) - (u 0))
theorem t60 (E : Eqs s u f) : f 60 = (p60 s u) := (sub_of (r60 E) (l58 E) (l50 E))
theorem t64 (E : Eqs s u f) : f 64 = (c0 s u) := (ite_of (r64 E) ((gt_zero (n63 E) rfl).trans (lt_iff (sub_of (r59 E) (l50 E) (l58 E)))) (mul_of (r61 E) (l54 E) (t60 E)) (mul_of (r62 E) (l55 E) (t60 E)))
theorem e6 (x0 x1 x2 : ℝ) : (x0 * (x1 * (x2⁻¹))) = (x0 * (x1 / x2)) := by field_identity
noncomputable def p69 (s u : ℕ → ℝ) : ℝ := ((s 0) - (u 1))
theorem t69 (E : Eqs s u f) : f 69 = (p69 s u) := (sub_of (r69 E) (l0 E) (l51 E))
theorem e7 (x0 x1 x2 x3 : ℝ) : (x0 * ((x1 - x2) * (x3⁻¹))) = (x0 * ((x1 - x2) / x3)) := by field_identity
theorem t73 (E : Eqs s u f) : f 73 = (sel ((u 1) < (s 0)) ((u 5) * (((s 0) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r73 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t69 E))) ((mul_of (r72 E) (l55 E) (mul_of (r71 E) (t69 E) (t70 E))).trans (e7 (u 5) (s 0) (u 1) (u 3))) (n63 E))
theorem t74 (E : Eqs s u f) : f 74 = (sel ((s 0) < (0:ℝ)) ((u 4) * ((s 0) / (u 2))) (sel ((u 1) < (s 0)) ((u 5) * (((s 0) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r74 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r65 E) (l0 E)).trans (e0 (s 0))))) ((mul_of (r68 E) (l54 E) (mul_of (r67 E) (l0 E) (t66 E))).trans (e6 (u 4) (s 0) (u 2))) (t73 E))
theorem e8 (x0 x1 x2 : ℝ) : ((x0 - x1) * ((x2 * (1/2:ℝ))⁻¹)) = ((x0 - x1) / (x2 / (2:ℝ))) := by field_identity
theorem t79 (E : Eqs s u f) : f 79 = (c1 s u) := ((mul_of (r79 E) (sub_of (r75 E) (t64 E) (t74 E)) (rcp_of (r78 E) (mul_of (r77 E) (l56 E) (n76 E)))).trans (e8 (c0 s u) (sel ((s 0) < (0:ℝ)) ((u 4) * ((s 0) / (u 2))) (sel ((u 1) < (s 0)) ((u 5) * (((s 0) - (u 1)) / (u 3))) (0:ℝ))) (u 6)))
noncomputable def p83 (s u : ℕ → ℝ) : ℝ := ((s 1) - (u 1))
theorem t83 (E : Eqs s u f) : f 83 = (p83 s u) := (sub_of (r83 E) (l1 E) (l51 E))
theorem e9 (x0 x1 x2 x3 : ℝ) : (x0 * ((x1⁻¹) * (x2 - x3))) = (x0 * ((x2 - x3) / x1)) := by field_identity
theorem t86 (E : Eqs s u f) : f 86 = (sel ((u 1) < (s 1)) ((u 5) * (((s 1) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r86 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t83 E))) ((mul_of (r85 E) (l55 E) (mul_of (r84 E) (t70 E) (t83 E))).trans (e9 (u 5) (u 3) (s 1) (u 1))) (n63 E))
theorem t87 (E : Eqs s u f) : f 87 = (sel ((s 1) < (0:ℝ)) ((u 4) * ((s 1) / (u 2))) (sel ((u 1) < (s 1)) ((u 5) * (((s 1) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r87 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r80 E) (l1 E)).trans (e0 (s 1))))) ((mul_of (r82 E) (l54 E) (mul_of (r81 E) (l1 E) (t66 E))).trans (e6 (u 4) (s 1) (u 2))) (t86 E))
theorem e10 (x0 x1 x2 : ℝ) : ((x0 - x1) * (x2⁻¹)) = ((x0 - x1) / x2) := by field_identity
theorem t90 (E : Eqs s u f) : f 90 = (c2 s u) := ((mul_of (r90 E) (sub_of (r88 E) (t74 E) (t87 E)) (t89 E)).trans (e10 (sel ((s 0) < (0:ℝ)) ((u 4) * ((s 0) / (u 2))) (sel ((u 1) < (s 0)) ((u 5) * (((s 0) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 1) < (0:ℝ)) ((u 4) * ((s 1) / (u 2))) (sel ((u 1) < (s 1)) ((u 5) * (((s 1) - (u 1)) / (u 3))) (0:ℝ))) (u 6)))
theorem e11 (x0 x1 x2 x3 x4 : ℝ) : (x0 + (x1 * ((x2⁻¹) * (x3 - x4)))) = (x0 + (x1 * ((x3 - x4) / x2))) := by field_identity
theorem t94 (E : Eqs s u f) : f 94 = (c18 s u) := ((add_of (r94 E) (l0 E) (mul_of (r93 E) (l57 E) (mul_of (r92 E) (t89 E) (sub_of (r91 E) (t79 E) (t90 E))))).trans (e11 (s 0) (u 7) (u 6) (c1 s u) (c2 s u)))
theorem y0 (E : Eqs s u f) (h : Valid s u) : f 311 = (c18 s u) := (pick_yes (r311 E) (valid E) h).trans (t94 E)
theorem w0 (E : Eqs s u f) (h : ¬Valid s u) : f 311 = (s 0) := (pick_no (r311 E) (valid E) h).trans (l0 E)
theorem Y0 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 0 = next s u 0 := y0 (eqs s u) h
theorem W0 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 0 = if 0 = 49 then 1 else s 0 := (w0 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p315 (s u : ℕ → ℝ) : ℝ := ((s 2) - (u 1))
theorem t315 (E : Eqs s u f) : f 315 = (p315 s u) := (sub_of (r315 E) (l2 E) (l51 E))
theorem t318 (E : Eqs s u f) : f 318 = (sel ((u 1) < (s 2)) ((u 5) * (((s 2) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r318 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t315 E))) ((mul_of (r317 E) (l55 E) (mul_of (r316 E) (t70 E) (t315 E))).trans (e9 (u 5) (u 3) (s 2) (u 1))) (n63 E))
theorem t319 (E : Eqs s u f) : f 319 = (sel ((s 2) < (0:ℝ)) ((u 4) * ((s 2) / (u 2))) (sel ((u 1) < (s 2)) ((u 5) * (((s 2) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r319 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r312 E) (l2 E)).trans (e0 (s 2))))) ((mul_of (r314 E) (l54 E) (mul_of (r313 E) (l2 E) (t66 E))).trans (e6 (u 4) (s 2) (u 2))) (t318 E))
theorem e12 (x0 x1 x2 : ℝ) : ((x0⁻¹) * (x1 - x2)) = ((x1 - x2) / x0) := by field_identity
theorem t321 (E : Eqs s u f) : f 321 = (c3 s u) := ((mul_of (r321 E) (t89 E) (sub_of (r320 E) (t87 E) (t319 E))).trans (e12 (u 6) (sel ((s 1) < (0:ℝ)) ((u 4) * ((s 1) / (u 2))) (sel ((u 1) < (s 1)) ((u 5) * (((s 1) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 2) < (0:ℝ)) ((u 4) * ((s 2) / (u 2))) (sel ((u 1) < (s 2)) ((u 5) * (((s 2) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t325 (E : Eqs s u f) : f 325 = (c19 s u) := ((add_of (r325 E) (l1 E) (mul_of (r324 E) (l57 E) (mul_of (r323 E) (t89 E) (sub_of (r322 E) (t90 E) (t321 E))))).trans (e11 (s 1) (u 7) (u 6) (c2 s u) (c3 s u)))
theorem y1 (E : Eqs s u f) (h : Valid s u) : f 326 = (c19 s u) := (pick_yes (r326 E) (valid E) h).trans (t325 E)
theorem w1 (E : Eqs s u f) (h : ¬Valid s u) : f 326 = (s 1) := (pick_no (r326 E) (valid E) h).trans (l1 E)
theorem Y1 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 1 = next s u 1 := y1 (eqs s u) h
theorem W1 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 1 = if 1 = 49 then 1 else s 1 := (w1 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p330 (s u : ℕ → ℝ) : ℝ := ((s 3) - (u 1))
theorem t330 (E : Eqs s u f) : f 330 = (p330 s u) := (sub_of (r330 E) (l3 E) (l51 E))
theorem t333 (E : Eqs s u f) : f 333 = (sel ((u 1) < (s 3)) ((u 5) * (((s 3) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r333 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t330 E))) ((mul_of (r332 E) (l55 E) (mul_of (r331 E) (t70 E) (t330 E))).trans (e9 (u 5) (u 3) (s 3) (u 1))) (n63 E))
theorem t334 (E : Eqs s u f) : f 334 = (sel ((s 3) < (0:ℝ)) ((u 4) * ((s 3) / (u 2))) (sel ((u 1) < (s 3)) ((u 5) * (((s 3) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r334 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r327 E) (l3 E)).trans (e0 (s 3))))) ((mul_of (r329 E) (l54 E) (mul_of (r328 E) (l3 E) (t66 E))).trans (e6 (u 4) (s 3) (u 2))) (t333 E))
theorem t336 (E : Eqs s u f) : f 336 = (c4 s u) := ((mul_of (r336 E) (t89 E) (sub_of (r335 E) (t319 E) (t334 E))).trans (e12 (u 6) (sel ((s 2) < (0:ℝ)) ((u 4) * ((s 2) / (u 2))) (sel ((u 1) < (s 2)) ((u 5) * (((s 2) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 3) < (0:ℝ)) ((u 4) * ((s 3) / (u 2))) (sel ((u 1) < (s 3)) ((u 5) * (((s 3) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t340 (E : Eqs s u f) : f 340 = (c20 s u) := ((add_of (r340 E) (l2 E) (mul_of (r339 E) (l57 E) (mul_of (r338 E) (t89 E) (sub_of (r337 E) (t321 E) (t336 E))))).trans (e11 (s 2) (u 7) (u 6) (c3 s u) (c4 s u)))
theorem y2 (E : Eqs s u f) (h : Valid s u) : f 341 = (c20 s u) := (pick_yes (r341 E) (valid E) h).trans (t340 E)
theorem w2 (E : Eqs s u f) (h : ¬Valid s u) : f 341 = (s 2) := (pick_no (r341 E) (valid E) h).trans (l2 E)
theorem Y2 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 2 = next s u 2 := y2 (eqs s u) h
theorem W2 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 2 = if 2 = 49 then 1 else s 2 := (w2 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p345 (s u : ℕ → ℝ) : ℝ := ((s 4) - (u 1))
theorem t345 (E : Eqs s u f) : f 345 = (p345 s u) := (sub_of (r345 E) (l4 E) (l51 E))
theorem t348 (E : Eqs s u f) : f 348 = (sel ((u 1) < (s 4)) ((u 5) * (((s 4) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r348 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t345 E))) ((mul_of (r347 E) (l55 E) (mul_of (r346 E) (t70 E) (t345 E))).trans (e9 (u 5) (u 3) (s 4) (u 1))) (n63 E))
theorem t349 (E : Eqs s u f) : f 349 = (sel ((s 4) < (0:ℝ)) ((u 4) * ((s 4) / (u 2))) (sel ((u 1) < (s 4)) ((u 5) * (((s 4) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r349 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r342 E) (l4 E)).trans (e0 (s 4))))) ((mul_of (r344 E) (l54 E) (mul_of (r343 E) (l4 E) (t66 E))).trans (e6 (u 4) (s 4) (u 2))) (t348 E))
theorem t351 (E : Eqs s u f) : f 351 = (c5 s u) := ((mul_of (r351 E) (t89 E) (sub_of (r350 E) (t334 E) (t349 E))).trans (e12 (u 6) (sel ((s 3) < (0:ℝ)) ((u 4) * ((s 3) / (u 2))) (sel ((u 1) < (s 3)) ((u 5) * (((s 3) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 4) < (0:ℝ)) ((u 4) * ((s 4) / (u 2))) (sel ((u 1) < (s 4)) ((u 5) * (((s 4) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t355 (E : Eqs s u f) : f 355 = (c21 s u) := ((add_of (r355 E) (l3 E) (mul_of (r354 E) (l57 E) (mul_of (r353 E) (t89 E) (sub_of (r352 E) (t336 E) (t351 E))))).trans (e11 (s 3) (u 7) (u 6) (c4 s u) (c5 s u)))
theorem y3 (E : Eqs s u f) (h : Valid s u) : f 356 = (c21 s u) := (pick_yes (r356 E) (valid E) h).trans (t355 E)
theorem w3 (E : Eqs s u f) (h : ¬Valid s u) : f 356 = (s 3) := (pick_no (r356 E) (valid E) h).trans (l3 E)
theorem Y3 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 3 = next s u 3 := y3 (eqs s u) h
theorem W3 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 3 = if 3 = 49 then 1 else s 3 := (w3 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p360 (s u : ℕ → ℝ) : ℝ := ((s 5) - (u 1))
theorem t360 (E : Eqs s u f) : f 360 = (p360 s u) := (sub_of (r360 E) (l5 E) (l51 E))
theorem t363 (E : Eqs s u f) : f 363 = (sel ((u 1) < (s 5)) ((u 5) * (((s 5) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r363 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t360 E))) ((mul_of (r362 E) (l55 E) (mul_of (r361 E) (t70 E) (t360 E))).trans (e9 (u 5) (u 3) (s 5) (u 1))) (n63 E))
theorem t364 (E : Eqs s u f) : f 364 = (sel ((s 5) < (0:ℝ)) ((u 4) * ((s 5) / (u 2))) (sel ((u 1) < (s 5)) ((u 5) * (((s 5) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r364 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r357 E) (l5 E)).trans (e0 (s 5))))) ((mul_of (r359 E) (l54 E) (mul_of (r358 E) (l5 E) (t66 E))).trans (e6 (u 4) (s 5) (u 2))) (t363 E))
theorem t366 (E : Eqs s u f) : f 366 = (c6 s u) := ((mul_of (r366 E) (t89 E) (sub_of (r365 E) (t349 E) (t364 E))).trans (e12 (u 6) (sel ((s 4) < (0:ℝ)) ((u 4) * ((s 4) / (u 2))) (sel ((u 1) < (s 4)) ((u 5) * (((s 4) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 5) < (0:ℝ)) ((u 4) * ((s 5) / (u 2))) (sel ((u 1) < (s 5)) ((u 5) * (((s 5) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t370 (E : Eqs s u f) : f 370 = (c22 s u) := ((add_of (r370 E) (l4 E) (mul_of (r369 E) (l57 E) (mul_of (r368 E) (t89 E) (sub_of (r367 E) (t351 E) (t366 E))))).trans (e11 (s 4) (u 7) (u 6) (c5 s u) (c6 s u)))
theorem y4 (E : Eqs s u f) (h : Valid s u) : f 371 = (c22 s u) := (pick_yes (r371 E) (valid E) h).trans (t370 E)
theorem w4 (E : Eqs s u f) (h : ¬Valid s u) : f 371 = (s 4) := (pick_no (r371 E) (valid E) h).trans (l4 E)
theorem Y4 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 4 = next s u 4 := y4 (eqs s u) h
theorem W4 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 4 = if 4 = 49 then 1 else s 4 := (w4 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p375 (s u : ℕ → ℝ) : ℝ := ((s 6) - (u 1))
theorem t375 (E : Eqs s u f) : f 375 = (p375 s u) := (sub_of (r375 E) (l6 E) (l51 E))
theorem t378 (E : Eqs s u f) : f 378 = (sel ((u 1) < (s 6)) ((u 5) * (((s 6) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r378 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t375 E))) ((mul_of (r377 E) (l55 E) (mul_of (r376 E) (t70 E) (t375 E))).trans (e9 (u 5) (u 3) (s 6) (u 1))) (n63 E))
theorem t379 (E : Eqs s u f) : f 379 = (sel ((s 6) < (0:ℝ)) ((u 4) * ((s 6) / (u 2))) (sel ((u 1) < (s 6)) ((u 5) * (((s 6) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r379 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r372 E) (l6 E)).trans (e0 (s 6))))) ((mul_of (r374 E) (l54 E) (mul_of (r373 E) (l6 E) (t66 E))).trans (e6 (u 4) (s 6) (u 2))) (t378 E))
theorem t381 (E : Eqs s u f) : f 381 = (c7 s u) := ((mul_of (r381 E) (t89 E) (sub_of (r380 E) (t364 E) (t379 E))).trans (e12 (u 6) (sel ((s 5) < (0:ℝ)) ((u 4) * ((s 5) / (u 2))) (sel ((u 1) < (s 5)) ((u 5) * (((s 5) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 6) < (0:ℝ)) ((u 4) * ((s 6) / (u 2))) (sel ((u 1) < (s 6)) ((u 5) * (((s 6) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t385 (E : Eqs s u f) : f 385 = (c23 s u) := ((add_of (r385 E) (l5 E) (mul_of (r384 E) (l57 E) (mul_of (r383 E) (t89 E) (sub_of (r382 E) (t366 E) (t381 E))))).trans (e11 (s 5) (u 7) (u 6) (c6 s u) (c7 s u)))
theorem y5 (E : Eqs s u f) (h : Valid s u) : f 386 = (c23 s u) := (pick_yes (r386 E) (valid E) h).trans (t385 E)
theorem w5 (E : Eqs s u f) (h : ¬Valid s u) : f 386 = (s 5) := (pick_no (r386 E) (valid E) h).trans (l5 E)
theorem Y5 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 5 = next s u 5 := y5 (eqs s u) h
theorem W5 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 5 = if 5 = 49 then 1 else s 5 := (w5 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p390 (s u : ℕ → ℝ) : ℝ := ((s 7) - (u 1))
theorem t390 (E : Eqs s u f) : f 390 = (p390 s u) := (sub_of (r390 E) (l7 E) (l51 E))
theorem t393 (E : Eqs s u f) : f 393 = (sel ((u 1) < (s 7)) ((u 5) * (((s 7) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r393 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t390 E))) ((mul_of (r392 E) (l55 E) (mul_of (r391 E) (t70 E) (t390 E))).trans (e9 (u 5) (u 3) (s 7) (u 1))) (n63 E))
theorem t394 (E : Eqs s u f) : f 394 = (sel ((s 7) < (0:ℝ)) ((u 4) * ((s 7) / (u 2))) (sel ((u 1) < (s 7)) ((u 5) * (((s 7) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r394 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r387 E) (l7 E)).trans (e0 (s 7))))) ((mul_of (r389 E) (l54 E) (mul_of (r388 E) (l7 E) (t66 E))).trans (e6 (u 4) (s 7) (u 2))) (t393 E))
theorem t396 (E : Eqs s u f) : f 396 = (c8 s u) := ((mul_of (r396 E) (t89 E) (sub_of (r395 E) (t379 E) (t394 E))).trans (e12 (u 6) (sel ((s 6) < (0:ℝ)) ((u 4) * ((s 6) / (u 2))) (sel ((u 1) < (s 6)) ((u 5) * (((s 6) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 7) < (0:ℝ)) ((u 4) * ((s 7) / (u 2))) (sel ((u 1) < (s 7)) ((u 5) * (((s 7) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t400 (E : Eqs s u f) : f 400 = (c24 s u) := ((add_of (r400 E) (l6 E) (mul_of (r399 E) (l57 E) (mul_of (r398 E) (t89 E) (sub_of (r397 E) (t381 E) (t396 E))))).trans (e11 (s 6) (u 7) (u 6) (c7 s u) (c8 s u)))
theorem y6 (E : Eqs s u f) (h : Valid s u) : f 401 = (c24 s u) := (pick_yes (r401 E) (valid E) h).trans (t400 E)
theorem w6 (E : Eqs s u f) (h : ¬Valid s u) : f 401 = (s 6) := (pick_no (r401 E) (valid E) h).trans (l6 E)
theorem Y6 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 6 = next s u 6 := y6 (eqs s u) h
theorem W6 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 6 = if 6 = 49 then 1 else s 6 := (w6 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p405 (s u : ℕ → ℝ) : ℝ := ((s 8) - (u 1))
theorem t405 (E : Eqs s u f) : f 405 = (p405 s u) := (sub_of (r405 E) (l8 E) (l51 E))
theorem t408 (E : Eqs s u f) : f 408 = (sel ((u 1) < (s 8)) ((u 5) * (((s 8) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r408 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t405 E))) ((mul_of (r407 E) (l55 E) (mul_of (r406 E) (t70 E) (t405 E))).trans (e9 (u 5) (u 3) (s 8) (u 1))) (n63 E))
theorem t409 (E : Eqs s u f) : f 409 = (sel ((s 8) < (0:ℝ)) ((u 4) * ((s 8) / (u 2))) (sel ((u 1) < (s 8)) ((u 5) * (((s 8) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r409 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r402 E) (l8 E)).trans (e0 (s 8))))) ((mul_of (r404 E) (l54 E) (mul_of (r403 E) (l8 E) (t66 E))).trans (e6 (u 4) (s 8) (u 2))) (t408 E))
theorem t411 (E : Eqs s u f) : f 411 = (c9 s u) := ((mul_of (r411 E) (t89 E) (sub_of (r410 E) (t394 E) (t409 E))).trans (e12 (u 6) (sel ((s 7) < (0:ℝ)) ((u 4) * ((s 7) / (u 2))) (sel ((u 1) < (s 7)) ((u 5) * (((s 7) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 8) < (0:ℝ)) ((u 4) * ((s 8) / (u 2))) (sel ((u 1) < (s 8)) ((u 5) * (((s 8) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t415 (E : Eqs s u f) : f 415 = (c25 s u) := ((add_of (r415 E) (l7 E) (mul_of (r414 E) (l57 E) (mul_of (r413 E) (t89 E) (sub_of (r412 E) (t396 E) (t411 E))))).trans (e11 (s 7) (u 7) (u 6) (c8 s u) (c9 s u)))
theorem y7 (E : Eqs s u f) (h : Valid s u) : f 416 = (c25 s u) := (pick_yes (r416 E) (valid E) h).trans (t415 E)
theorem w7 (E : Eqs s u f) (h : ¬Valid s u) : f 416 = (s 7) := (pick_no (r416 E) (valid E) h).trans (l7 E)
theorem Y7 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 7 = next s u 7 := y7 (eqs s u) h
theorem W7 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 7 = if 7 = 49 then 1 else s 7 := (w7 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p420 (s u : ℕ → ℝ) : ℝ := ((s 9) - (u 1))
theorem t420 (E : Eqs s u f) : f 420 = (p420 s u) := (sub_of (r420 E) (l9 E) (l51 E))
theorem t423 (E : Eqs s u f) : f 423 = (sel ((u 1) < (s 9)) ((u 5) * (((s 9) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r423 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t420 E))) ((mul_of (r422 E) (l55 E) (mul_of (r421 E) (t70 E) (t420 E))).trans (e9 (u 5) (u 3) (s 9) (u 1))) (n63 E))
theorem t424 (E : Eqs s u f) : f 424 = (sel ((s 9) < (0:ℝ)) ((u 4) * ((s 9) / (u 2))) (sel ((u 1) < (s 9)) ((u 5) * (((s 9) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r424 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r417 E) (l9 E)).trans (e0 (s 9))))) ((mul_of (r419 E) (l54 E) (mul_of (r418 E) (l9 E) (t66 E))).trans (e6 (u 4) (s 9) (u 2))) (t423 E))
theorem t426 (E : Eqs s u f) : f 426 = (c10 s u) := ((mul_of (r426 E) (t89 E) (sub_of (r425 E) (t409 E) (t424 E))).trans (e12 (u 6) (sel ((s 8) < (0:ℝ)) ((u 4) * ((s 8) / (u 2))) (sel ((u 1) < (s 8)) ((u 5) * (((s 8) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 9) < (0:ℝ)) ((u 4) * ((s 9) / (u 2))) (sel ((u 1) < (s 9)) ((u 5) * (((s 9) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t430 (E : Eqs s u f) : f 430 = (c26 s u) := ((add_of (r430 E) (l8 E) (mul_of (r429 E) (l57 E) (mul_of (r428 E) (t89 E) (sub_of (r427 E) (t411 E) (t426 E))))).trans (e11 (s 8) (u 7) (u 6) (c9 s u) (c10 s u)))
theorem y8 (E : Eqs s u f) (h : Valid s u) : f 431 = (c26 s u) := (pick_yes (r431 E) (valid E) h).trans (t430 E)
theorem w8 (E : Eqs s u f) (h : ¬Valid s u) : f 431 = (s 8) := (pick_no (r431 E) (valid E) h).trans (l8 E)
theorem Y8 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 8 = next s u 8 := y8 (eqs s u) h
theorem W8 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 8 = if 8 = 49 then 1 else s 8 := (w8 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p435 (s u : ℕ → ℝ) : ℝ := ((s 10) - (u 1))
theorem t435 (E : Eqs s u f) : f 435 = (p435 s u) := (sub_of (r435 E) (l10 E) (l51 E))
theorem t438 (E : Eqs s u f) : f 438 = (sel ((u 1) < (s 10)) ((u 5) * (((s 10) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r438 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t435 E))) ((mul_of (r437 E) (l55 E) (mul_of (r436 E) (t70 E) (t435 E))).trans (e9 (u 5) (u 3) (s 10) (u 1))) (n63 E))
theorem t439 (E : Eqs s u f) : f 439 = (sel ((s 10) < (0:ℝ)) ((u 4) * ((s 10) / (u 2))) (sel ((u 1) < (s 10)) ((u 5) * (((s 10) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r439 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r432 E) (l10 E)).trans (e0 (s 10))))) ((mul_of (r434 E) (l54 E) (mul_of (r433 E) (l10 E) (t66 E))).trans (e6 (u 4) (s 10) (u 2))) (t438 E))
theorem t441 (E : Eqs s u f) : f 441 = (c11 s u) := ((mul_of (r441 E) (t89 E) (sub_of (r440 E) (t424 E) (t439 E))).trans (e12 (u 6) (sel ((s 9) < (0:ℝ)) ((u 4) * ((s 9) / (u 2))) (sel ((u 1) < (s 9)) ((u 5) * (((s 9) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 10) < (0:ℝ)) ((u 4) * ((s 10) / (u 2))) (sel ((u 1) < (s 10)) ((u 5) * (((s 10) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t445 (E : Eqs s u f) : f 445 = (c27 s u) := ((add_of (r445 E) (l9 E) (mul_of (r444 E) (l57 E) (mul_of (r443 E) (t89 E) (sub_of (r442 E) (t426 E) (t441 E))))).trans (e11 (s 9) (u 7) (u 6) (c10 s u) (c11 s u)))
theorem y9 (E : Eqs s u f) (h : Valid s u) : f 446 = (c27 s u) := (pick_yes (r446 E) (valid E) h).trans (t445 E)
theorem w9 (E : Eqs s u f) (h : ¬Valid s u) : f 446 = (s 9) := (pick_no (r446 E) (valid E) h).trans (l9 E)
theorem Y9 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 9 = next s u 9 := y9 (eqs s u) h
theorem W9 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 9 = if 9 = 49 then 1 else s 9 := (w9 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p450 (s u : ℕ → ℝ) : ℝ := ((s 11) - (u 1))
theorem t450 (E : Eqs s u f) : f 450 = (p450 s u) := (sub_of (r450 E) (l11 E) (l51 E))
theorem t453 (E : Eqs s u f) : f 453 = (sel ((u 1) < (s 11)) ((u 5) * (((s 11) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r453 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t450 E))) ((mul_of (r452 E) (l55 E) (mul_of (r451 E) (t70 E) (t450 E))).trans (e9 (u 5) (u 3) (s 11) (u 1))) (n63 E))
theorem t454 (E : Eqs s u f) : f 454 = (sel ((s 11) < (0:ℝ)) ((u 4) * ((s 11) / (u 2))) (sel ((u 1) < (s 11)) ((u 5) * (((s 11) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r454 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r447 E) (l11 E)).trans (e0 (s 11))))) ((mul_of (r449 E) (l54 E) (mul_of (r448 E) (l11 E) (t66 E))).trans (e6 (u 4) (s 11) (u 2))) (t453 E))
theorem t456 (E : Eqs s u f) : f 456 = (c12 s u) := ((mul_of (r456 E) (t89 E) (sub_of (r455 E) (t439 E) (t454 E))).trans (e12 (u 6) (sel ((s 10) < (0:ℝ)) ((u 4) * ((s 10) / (u 2))) (sel ((u 1) < (s 10)) ((u 5) * (((s 10) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 11) < (0:ℝ)) ((u 4) * ((s 11) / (u 2))) (sel ((u 1) < (s 11)) ((u 5) * (((s 11) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t460 (E : Eqs s u f) : f 460 = (c28 s u) := ((add_of (r460 E) (l10 E) (mul_of (r459 E) (l57 E) (mul_of (r458 E) (t89 E) (sub_of (r457 E) (t441 E) (t456 E))))).trans (e11 (s 10) (u 7) (u 6) (c11 s u) (c12 s u)))
theorem y10 (E : Eqs s u f) (h : Valid s u) : f 461 = (c28 s u) := (pick_yes (r461 E) (valid E) h).trans (t460 E)
theorem w10 (E : Eqs s u f) (h : ¬Valid s u) : f 461 = (s 10) := (pick_no (r461 E) (valid E) h).trans (l10 E)
theorem Y10 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 10 = next s u 10 := y10 (eqs s u) h
theorem W10 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 10 = if 10 = 49 then 1 else s 10 := (w10 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p465 (s u : ℕ → ℝ) : ℝ := ((s 12) - (u 1))
theorem t465 (E : Eqs s u f) : f 465 = (p465 s u) := (sub_of (r465 E) (l12 E) (l51 E))
theorem t468 (E : Eqs s u f) : f 468 = (sel ((u 1) < (s 12)) ((u 5) * (((s 12) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r468 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t465 E))) ((mul_of (r467 E) (l55 E) (mul_of (r466 E) (t70 E) (t465 E))).trans (e9 (u 5) (u 3) (s 12) (u 1))) (n63 E))
theorem t469 (E : Eqs s u f) : f 469 = (sel ((s 12) < (0:ℝ)) ((u 4) * ((s 12) / (u 2))) (sel ((u 1) < (s 12)) ((u 5) * (((s 12) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r469 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r462 E) (l12 E)).trans (e0 (s 12))))) ((mul_of (r464 E) (l54 E) (mul_of (r463 E) (l12 E) (t66 E))).trans (e6 (u 4) (s 12) (u 2))) (t468 E))
theorem t471 (E : Eqs s u f) : f 471 = (c13 s u) := ((mul_of (r471 E) (t89 E) (sub_of (r470 E) (t454 E) (t469 E))).trans (e12 (u 6) (sel ((s 11) < (0:ℝ)) ((u 4) * ((s 11) / (u 2))) (sel ((u 1) < (s 11)) ((u 5) * (((s 11) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 12) < (0:ℝ)) ((u 4) * ((s 12) / (u 2))) (sel ((u 1) < (s 12)) ((u 5) * (((s 12) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t475 (E : Eqs s u f) : f 475 = (c29 s u) := ((add_of (r475 E) (l11 E) (mul_of (r474 E) (l57 E) (mul_of (r473 E) (t89 E) (sub_of (r472 E) (t456 E) (t471 E))))).trans (e11 (s 11) (u 7) (u 6) (c12 s u) (c13 s u)))
theorem y11 (E : Eqs s u f) (h : Valid s u) : f 476 = (c29 s u) := (pick_yes (r476 E) (valid E) h).trans (t475 E)
theorem w11 (E : Eqs s u f) (h : ¬Valid s u) : f 476 = (s 11) := (pick_no (r476 E) (valid E) h).trans (l11 E)
theorem Y11 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 11 = next s u 11 := y11 (eqs s u) h
theorem W11 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 11 = if 11 = 49 then 1 else s 11 := (w11 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p480 (s u : ℕ → ℝ) : ℝ := ((s 13) - (u 1))
theorem t480 (E : Eqs s u f) : f 480 = (p480 s u) := (sub_of (r480 E) (l13 E) (l51 E))
theorem t483 (E : Eqs s u f) : f 483 = (sel ((u 1) < (s 13)) ((u 5) * (((s 13) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r483 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t480 E))) ((mul_of (r482 E) (l55 E) (mul_of (r481 E) (t70 E) (t480 E))).trans (e9 (u 5) (u 3) (s 13) (u 1))) (n63 E))
theorem t484 (E : Eqs s u f) : f 484 = (sel ((s 13) < (0:ℝ)) ((u 4) * ((s 13) / (u 2))) (sel ((u 1) < (s 13)) ((u 5) * (((s 13) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r484 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r477 E) (l13 E)).trans (e0 (s 13))))) ((mul_of (r479 E) (l54 E) (mul_of (r478 E) (l13 E) (t66 E))).trans (e6 (u 4) (s 13) (u 2))) (t483 E))
theorem t486 (E : Eqs s u f) : f 486 = (c14 s u) := ((mul_of (r486 E) (t89 E) (sub_of (r485 E) (t469 E) (t484 E))).trans (e12 (u 6) (sel ((s 12) < (0:ℝ)) ((u 4) * ((s 12) / (u 2))) (sel ((u 1) < (s 12)) ((u 5) * (((s 12) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 13) < (0:ℝ)) ((u 4) * ((s 13) / (u 2))) (sel ((u 1) < (s 13)) ((u 5) * (((s 13) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t490 (E : Eqs s u f) : f 490 = (c30 s u) := ((add_of (r490 E) (l12 E) (mul_of (r489 E) (l57 E) (mul_of (r488 E) (t89 E) (sub_of (r487 E) (t471 E) (t486 E))))).trans (e11 (s 12) (u 7) (u 6) (c13 s u) (c14 s u)))
theorem y12 (E : Eqs s u f) (h : Valid s u) : f 491 = (c30 s u) := (pick_yes (r491 E) (valid E) h).trans (t490 E)
theorem w12 (E : Eqs s u f) (h : ¬Valid s u) : f 491 = (s 12) := (pick_no (r491 E) (valid E) h).trans (l12 E)
theorem Y12 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 12 = next s u 12 := y12 (eqs s u) h
theorem W12 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 12 = if 12 = 49 then 1 else s 12 := (w12 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p495 (s u : ℕ → ℝ) : ℝ := ((s 14) - (u 1))
theorem t495 (E : Eqs s u f) : f 495 = (p495 s u) := (sub_of (r495 E) (l14 E) (l51 E))
theorem t498 (E : Eqs s u f) : f 498 = (sel ((u 1) < (s 14)) ((u 5) * (((s 14) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r498 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t495 E))) ((mul_of (r497 E) (l55 E) (mul_of (r496 E) (t70 E) (t495 E))).trans (e9 (u 5) (u 3) (s 14) (u 1))) (n63 E))
theorem t499 (E : Eqs s u f) : f 499 = (sel ((s 14) < (0:ℝ)) ((u 4) * ((s 14) / (u 2))) (sel ((u 1) < (s 14)) ((u 5) * (((s 14) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r499 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r492 E) (l14 E)).trans (e0 (s 14))))) ((mul_of (r494 E) (l54 E) (mul_of (r493 E) (l14 E) (t66 E))).trans (e6 (u 4) (s 14) (u 2))) (t498 E))
theorem t501 (E : Eqs s u f) : f 501 = (c15 s u) := ((mul_of (r501 E) (t89 E) (sub_of (r500 E) (t484 E) (t499 E))).trans (e12 (u 6) (sel ((s 13) < (0:ℝ)) ((u 4) * ((s 13) / (u 2))) (sel ((u 1) < (s 13)) ((u 5) * (((s 13) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 14) < (0:ℝ)) ((u 4) * ((s 14) / (u 2))) (sel ((u 1) < (s 14)) ((u 5) * (((s 14) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t505 (E : Eqs s u f) : f 505 = (c31 s u) := ((add_of (r505 E) (l13 E) (mul_of (r504 E) (l57 E) (mul_of (r503 E) (t89 E) (sub_of (r502 E) (t486 E) (t501 E))))).trans (e11 (s 13) (u 7) (u 6) (c14 s u) (c15 s u)))
theorem y13 (E : Eqs s u f) (h : Valid s u) : f 506 = (c31 s u) := (pick_yes (r506 E) (valid E) h).trans (t505 E)
theorem w13 (E : Eqs s u f) (h : ¬Valid s u) : f 506 = (s 13) := (pick_no (r506 E) (valid E) h).trans (l13 E)
theorem Y13 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 13 = next s u 13 := y13 (eqs s u) h
theorem W13 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 13 = if 13 = 49 then 1 else s 13 := (w13 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p510 (s u : ℕ → ℝ) : ℝ := ((s 15) - (u 1))
theorem t510 (E : Eqs s u f) : f 510 = (p510 s u) := (sub_of (r510 E) (l15 E) (l51 E))
theorem t513 (E : Eqs s u f) : f 513 = (sel ((u 1) < (s 15)) ((u 5) * (((s 15) - (u 1)) / (u 3))) (0:ℝ)) := (ite_of (r513 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t510 E))) ((mul_of (r512 E) (l55 E) (mul_of (r511 E) (t70 E) (t510 E))).trans (e9 (u 5) (u 3) (s 15) (u 1))) (n63 E))
theorem t514 (E : Eqs s u f) : f 514 = (sel ((s 15) < (0:ℝ)) ((u 4) * ((s 15) / (u 2))) (sel ((u 1) < (s 15)) ((u 5) * (((s 15) - (u 1)) / (u 3))) (0:ℝ))) := (ite_of (r514 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r507 E) (l15 E)).trans (e0 (s 15))))) ((mul_of (r509 E) (l54 E) (mul_of (r508 E) (l15 E) (t66 E))).trans (e6 (u 4) (s 15) (u 2))) (t513 E))
theorem t516 (E : Eqs s u f) : f 516 = (c16 s u) := ((mul_of (r516 E) (t89 E) (sub_of (r515 E) (t499 E) (t514 E))).trans (e12 (u 6) (sel ((s 14) < (0:ℝ)) ((u 4) * ((s 14) / (u 2))) (sel ((u 1) < (s 14)) ((u 5) * (((s 14) - (u 1)) / (u 3))) (0:ℝ))) (sel ((s 15) < (0:ℝ)) ((u 4) * ((s 15) / (u 2))) (sel ((u 1) < (s 15)) ((u 5) * (((s 15) - (u 1)) / (u 3))) (0:ℝ)))))
theorem t520 (E : Eqs s u f) : f 520 = (c32 s u) := ((add_of (r520 E) (l14 E) (mul_of (r519 E) (l57 E) (mul_of (r518 E) (t89 E) (sub_of (r517 E) (t501 E) (t516 E))))).trans (e11 (s 14) (u 7) (u 6) (c15 s u) (c16 s u)))
theorem y14 (E : Eqs s u f) (h : Valid s u) : f 521 = (c32 s u) := (pick_yes (r521 E) (valid E) h).trans (t520 E)
theorem w14 (E : Eqs s u f) (h : ¬Valid s u) : f 521 = (s 14) := (pick_no (r521 E) (valid E) h).trans (l14 E)
theorem Y14 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 14 = next s u 14 := y14 (eqs s u) h
theorem W14 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 14 = if 14 = 49 then 1 else s 14 := (w14 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e13 (x0 x1 x2 x3 : ℝ) : (x0 + (x1 * ((x2⁻¹) * x3))) = (x0 + (x1 * ((x3 - (0:ℝ)) / x2))) := by field_identity
theorem t524 (E : Eqs s u f) : f 524 = (c33 s u) := ((add_of (r524 E) (l15 E) (mul_of (r523 E) (l57 E) (mul_of (r522 E) (t89 E) (t516 E)))).trans (e13 (s 15) (u 7) (u 6) (c16 s u)))
theorem y15 (E : Eqs s u f) (h : Valid s u) : f 525 = (c33 s u) := (pick_yes (r525 E) (valid E) h).trans (t524 E)
theorem w15 (E : Eqs s u f) (h : ¬Valid s u) : f 525 = (s 15) := (pick_no (r525 E) (valid E) h).trans (l15 E)
theorem Y15 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 15 = next s u 15 := y15 (eqs s u) h
theorem W15 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 15 = if 15 = 49 then 1 else s 15 := (w15 (eqs s u) h).trans (if_neg (by decide)).symm
theorem e14 (x0 x1 : ℝ) : ((x0⁻¹) * x1) = (x1 / x0) := by field_identity
noncomputable def p528 (s u : ℕ → ℝ) : ℝ := ((c18 s u) - (u 1))
theorem t528 (E : Eqs s u f) : f 528 = (p528 s u) := (sub_of (r528 E) (t94 E) (l51 E))
theorem t530 (E : Eqs s u f) : f 530 = (sel ((u 1) < (c18 s u)) (((c18 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r530 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t528 E))) ((mul_of (r529 E) (t70 E) (t528 E)).trans (e12 (u 3) (c18 s u) (u 1))) (n63 E))
theorem t531 (E : Eqs s u f) : f 531 = (sel ((c18 s u) < (0:ℝ)) ((c18 s u) / (u 2)) (sel ((u 1) < (c18 s u)) (((c18 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r531 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r526 E) (t94 E)).trans (e0 (c18 s u))))) ((mul_of (r527 E) (t66 E) (t94 E)).trans (e14 (u 2) (c18 s u))) (t530 E))
theorem t532 (E : Eqs s u f) : f 532 = (c34 s u) := (add_of (r532 E) (l50 E) (t531 E))
theorem y16 (E : Eqs s u f) (h : Valid s u) : f 533 = (c34 s u) := (pick_yes (r533 E) (valid E) h).trans (t532 E)
theorem w16 (E : Eqs s u f) (h : ¬Valid s u) : f 533 = (s 16) := (pick_no (r533 E) (valid E) h).trans (l16 E)
theorem Y16 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 16 = next s u 16 := y16 (eqs s u) h
theorem W16 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 16 = if 16 = 49 then 1 else s 16 := (w16 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p536 (s u : ℕ → ℝ) : ℝ := ((c19 s u) - (u 1))
theorem t536 (E : Eqs s u f) : f 536 = (p536 s u) := (sub_of (r536 E) (t325 E) (l51 E))
theorem t538 (E : Eqs s u f) : f 538 = (sel ((u 1) < (c19 s u)) (((c19 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r538 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t536 E))) ((mul_of (r537 E) (t70 E) (t536 E)).trans (e12 (u 3) (c19 s u) (u 1))) (n63 E))
theorem t539 (E : Eqs s u f) : f 539 = (sel ((c19 s u) < (0:ℝ)) ((c19 s u) / (u 2)) (sel ((u 1) < (c19 s u)) (((c19 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r539 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r534 E) (t325 E)).trans (e0 (c19 s u))))) ((mul_of (r535 E) (t66 E) (t325 E)).trans (e14 (u 2) (c19 s u))) (t538 E))
theorem t540 (E : Eqs s u f) : f 540 = (c35 s u) := (add_of (r540 E) (l50 E) (t539 E))
theorem y17 (E : Eqs s u f) (h : Valid s u) : f 541 = (c35 s u) := (pick_yes (r541 E) (valid E) h).trans (t540 E)
theorem w17 (E : Eqs s u f) (h : ¬Valid s u) : f 541 = (s 17) := (pick_no (r541 E) (valid E) h).trans (l17 E)
theorem Y17 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 17 = next s u 17 := y17 (eqs s u) h
theorem W17 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 17 = if 17 = 49 then 1 else s 17 := (w17 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p544 (s u : ℕ → ℝ) : ℝ := ((c20 s u) - (u 1))
theorem t544 (E : Eqs s u f) : f 544 = (p544 s u) := (sub_of (r544 E) (t340 E) (l51 E))
theorem t546 (E : Eqs s u f) : f 546 = (sel ((u 1) < (c20 s u)) (((c20 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r546 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t544 E))) ((mul_of (r545 E) (t70 E) (t544 E)).trans (e12 (u 3) (c20 s u) (u 1))) (n63 E))
theorem t547 (E : Eqs s u f) : f 547 = (sel ((c20 s u) < (0:ℝ)) ((c20 s u) / (u 2)) (sel ((u 1) < (c20 s u)) (((c20 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r547 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r542 E) (t340 E)).trans (e0 (c20 s u))))) ((mul_of (r543 E) (t66 E) (t340 E)).trans (e14 (u 2) (c20 s u))) (t546 E))
theorem t548 (E : Eqs s u f) : f 548 = (c36 s u) := (add_of (r548 E) (l50 E) (t547 E))
theorem y18 (E : Eqs s u f) (h : Valid s u) : f 549 = (c36 s u) := (pick_yes (r549 E) (valid E) h).trans (t548 E)
theorem w18 (E : Eqs s u f) (h : ¬Valid s u) : f 549 = (s 18) := (pick_no (r549 E) (valid E) h).trans (l18 E)
theorem Y18 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 18 = next s u 18 := y18 (eqs s u) h
theorem W18 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 18 = if 18 = 49 then 1 else s 18 := (w18 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p552 (s u : ℕ → ℝ) : ℝ := ((c21 s u) - (u 1))
theorem t552 (E : Eqs s u f) : f 552 = (p552 s u) := (sub_of (r552 E) (t355 E) (l51 E))
theorem t554 (E : Eqs s u f) : f 554 = (sel ((u 1) < (c21 s u)) (((c21 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r554 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t552 E))) ((mul_of (r553 E) (t70 E) (t552 E)).trans (e12 (u 3) (c21 s u) (u 1))) (n63 E))
theorem t555 (E : Eqs s u f) : f 555 = (sel ((c21 s u) < (0:ℝ)) ((c21 s u) / (u 2)) (sel ((u 1) < (c21 s u)) (((c21 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r555 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r550 E) (t355 E)).trans (e0 (c21 s u))))) ((mul_of (r551 E) (t66 E) (t355 E)).trans (e14 (u 2) (c21 s u))) (t554 E))
theorem t556 (E : Eqs s u f) : f 556 = (c37 s u) := (add_of (r556 E) (l50 E) (t555 E))
theorem y19 (E : Eqs s u f) (h : Valid s u) : f 557 = (c37 s u) := (pick_yes (r557 E) (valid E) h).trans (t556 E)
theorem w19 (E : Eqs s u f) (h : ¬Valid s u) : f 557 = (s 19) := (pick_no (r557 E) (valid E) h).trans (l19 E)
theorem Y19 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 19 = next s u 19 := y19 (eqs s u) h
theorem W19 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 19 = if 19 = 49 then 1 else s 19 := (w19 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p560 (s u : ℕ → ℝ) : ℝ := ((c22 s u) - (u 1))
theorem t560 (E : Eqs s u f) : f 560 = (p560 s u) := (sub_of (r560 E) (t370 E) (l51 E))
theorem t562 (E : Eqs s u f) : f 562 = (sel ((u 1) < (c22 s u)) (((c22 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r562 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t560 E))) ((mul_of (r561 E) (t70 E) (t560 E)).trans (e12 (u 3) (c22 s u) (u 1))) (n63 E))
theorem t563 (E : Eqs s u f) : f 563 = (sel ((c22 s u) < (0:ℝ)) ((c22 s u) / (u 2)) (sel ((u 1) < (c22 s u)) (((c22 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r563 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r558 E) (t370 E)).trans (e0 (c22 s u))))) ((mul_of (r559 E) (t66 E) (t370 E)).trans (e14 (u 2) (c22 s u))) (t562 E))
theorem t564 (E : Eqs s u f) : f 564 = (c38 s u) := (add_of (r564 E) (l50 E) (t563 E))
theorem y20 (E : Eqs s u f) (h : Valid s u) : f 565 = (c38 s u) := (pick_yes (r565 E) (valid E) h).trans (t564 E)
theorem w20 (E : Eqs s u f) (h : ¬Valid s u) : f 565 = (s 20) := (pick_no (r565 E) (valid E) h).trans (l20 E)
theorem Y20 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 20 = next s u 20 := y20 (eqs s u) h
theorem W20 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 20 = if 20 = 49 then 1 else s 20 := (w20 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p568 (s u : ℕ → ℝ) : ℝ := ((c23 s u) - (u 1))
theorem t568 (E : Eqs s u f) : f 568 = (p568 s u) := (sub_of (r568 E) (t385 E) (l51 E))
theorem t570 (E : Eqs s u f) : f 570 = (sel ((u 1) < (c23 s u)) (((c23 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r570 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t568 E))) ((mul_of (r569 E) (t70 E) (t568 E)).trans (e12 (u 3) (c23 s u) (u 1))) (n63 E))
theorem t571 (E : Eqs s u f) : f 571 = (sel ((c23 s u) < (0:ℝ)) ((c23 s u) / (u 2)) (sel ((u 1) < (c23 s u)) (((c23 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r571 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r566 E) (t385 E)).trans (e0 (c23 s u))))) ((mul_of (r567 E) (t66 E) (t385 E)).trans (e14 (u 2) (c23 s u))) (t570 E))
theorem t572 (E : Eqs s u f) : f 572 = (c39 s u) := (add_of (r572 E) (l50 E) (t571 E))
theorem y21 (E : Eqs s u f) (h : Valid s u) : f 573 = (c39 s u) := (pick_yes (r573 E) (valid E) h).trans (t572 E)
theorem w21 (E : Eqs s u f) (h : ¬Valid s u) : f 573 = (s 21) := (pick_no (r573 E) (valid E) h).trans (l21 E)
theorem Y21 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 21 = next s u 21 := y21 (eqs s u) h
theorem W21 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 21 = if 21 = 49 then 1 else s 21 := (w21 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p576 (s u : ℕ → ℝ) : ℝ := ((c24 s u) - (u 1))
theorem t576 (E : Eqs s u f) : f 576 = (p576 s u) := (sub_of (r576 E) (t400 E) (l51 E))
theorem t578 (E : Eqs s u f) : f 578 = (sel ((u 1) < (c24 s u)) (((c24 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r578 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t576 E))) ((mul_of (r577 E) (t70 E) (t576 E)).trans (e12 (u 3) (c24 s u) (u 1))) (n63 E))
theorem t579 (E : Eqs s u f) : f 579 = (sel ((c24 s u) < (0:ℝ)) ((c24 s u) / (u 2)) (sel ((u 1) < (c24 s u)) (((c24 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r579 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r574 E) (t400 E)).trans (e0 (c24 s u))))) ((mul_of (r575 E) (t66 E) (t400 E)).trans (e14 (u 2) (c24 s u))) (t578 E))
theorem t580 (E : Eqs s u f) : f 580 = (c40 s u) := (add_of (r580 E) (l50 E) (t579 E))
theorem y22 (E : Eqs s u f) (h : Valid s u) : f 581 = (c40 s u) := (pick_yes (r581 E) (valid E) h).trans (t580 E)
theorem w22 (E : Eqs s u f) (h : ¬Valid s u) : f 581 = (s 22) := (pick_no (r581 E) (valid E) h).trans (l22 E)
theorem Y22 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 22 = next s u 22 := y22 (eqs s u) h
theorem W22 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 22 = if 22 = 49 then 1 else s 22 := (w22 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p584 (s u : ℕ → ℝ) : ℝ := ((c25 s u) - (u 1))
theorem t584 (E : Eqs s u f) : f 584 = (p584 s u) := (sub_of (r584 E) (t415 E) (l51 E))
theorem t586 (E : Eqs s u f) : f 586 = (sel ((u 1) < (c25 s u)) (((c25 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r586 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t584 E))) ((mul_of (r585 E) (t70 E) (t584 E)).trans (e12 (u 3) (c25 s u) (u 1))) (n63 E))
theorem t587 (E : Eqs s u f) : f 587 = (sel ((c25 s u) < (0:ℝ)) ((c25 s u) / (u 2)) (sel ((u 1) < (c25 s u)) (((c25 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r587 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r582 E) (t415 E)).trans (e0 (c25 s u))))) ((mul_of (r583 E) (t66 E) (t415 E)).trans (e14 (u 2) (c25 s u))) (t586 E))
theorem t588 (E : Eqs s u f) : f 588 = (c41 s u) := (add_of (r588 E) (l50 E) (t587 E))
theorem y23 (E : Eqs s u f) (h : Valid s u) : f 589 = (c41 s u) := (pick_yes (r589 E) (valid E) h).trans (t588 E)
theorem w23 (E : Eqs s u f) (h : ¬Valid s u) : f 589 = (s 23) := (pick_no (r589 E) (valid E) h).trans (l23 E)
theorem Y23 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 23 = next s u 23 := y23 (eqs s u) h
theorem W23 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 23 = if 23 = 49 then 1 else s 23 := (w23 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p592 (s u : ℕ → ℝ) : ℝ := ((c26 s u) - (u 1))
theorem t592 (E : Eqs s u f) : f 592 = (p592 s u) := (sub_of (r592 E) (t430 E) (l51 E))
theorem t594 (E : Eqs s u f) : f 594 = (sel ((u 1) < (c26 s u)) (((c26 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r594 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t592 E))) ((mul_of (r593 E) (t70 E) (t592 E)).trans (e12 (u 3) (c26 s u) (u 1))) (n63 E))
theorem t595 (E : Eqs s u f) : f 595 = (sel ((c26 s u) < (0:ℝ)) ((c26 s u) / (u 2)) (sel ((u 1) < (c26 s u)) (((c26 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r595 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r590 E) (t430 E)).trans (e0 (c26 s u))))) ((mul_of (r591 E) (t66 E) (t430 E)).trans (e14 (u 2) (c26 s u))) (t594 E))
theorem t596 (E : Eqs s u f) : f 596 = (c42 s u) := (add_of (r596 E) (l50 E) (t595 E))
theorem y24 (E : Eqs s u f) (h : Valid s u) : f 597 = (c42 s u) := (pick_yes (r597 E) (valid E) h).trans (t596 E)
theorem w24 (E : Eqs s u f) (h : ¬Valid s u) : f 597 = (s 24) := (pick_no (r597 E) (valid E) h).trans (l24 E)
theorem Y24 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 24 = next s u 24 := y24 (eqs s u) h
theorem W24 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 24 = if 24 = 49 then 1 else s 24 := (w24 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p600 (s u : ℕ → ℝ) : ℝ := ((c27 s u) - (u 1))
theorem t600 (E : Eqs s u f) : f 600 = (p600 s u) := (sub_of (r600 E) (t445 E) (l51 E))
theorem t602 (E : Eqs s u f) : f 602 = (sel ((u 1) < (c27 s u)) (((c27 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r602 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t600 E))) ((mul_of (r601 E) (t70 E) (t600 E)).trans (e12 (u 3) (c27 s u) (u 1))) (n63 E))
theorem t603 (E : Eqs s u f) : f 603 = (sel ((c27 s u) < (0:ℝ)) ((c27 s u) / (u 2)) (sel ((u 1) < (c27 s u)) (((c27 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r603 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r598 E) (t445 E)).trans (e0 (c27 s u))))) ((mul_of (r599 E) (t66 E) (t445 E)).trans (e14 (u 2) (c27 s u))) (t602 E))
theorem t604 (E : Eqs s u f) : f 604 = (c43 s u) := (add_of (r604 E) (l50 E) (t603 E))
theorem y25 (E : Eqs s u f) (h : Valid s u) : f 605 = (c43 s u) := (pick_yes (r605 E) (valid E) h).trans (t604 E)
theorem w25 (E : Eqs s u f) (h : ¬Valid s u) : f 605 = (s 25) := (pick_no (r605 E) (valid E) h).trans (l25 E)
theorem Y25 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 25 = next s u 25 := y25 (eqs s u) h
theorem W25 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 25 = if 25 = 49 then 1 else s 25 := (w25 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p608 (s u : ℕ → ℝ) : ℝ := ((c28 s u) - (u 1))
theorem t608 (E : Eqs s u f) : f 608 = (p608 s u) := (sub_of (r608 E) (t460 E) (l51 E))
theorem t610 (E : Eqs s u f) : f 610 = (sel ((u 1) < (c28 s u)) (((c28 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r610 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t608 E))) ((mul_of (r609 E) (t70 E) (t608 E)).trans (e12 (u 3) (c28 s u) (u 1))) (n63 E))
theorem t611 (E : Eqs s u f) : f 611 = (sel ((c28 s u) < (0:ℝ)) ((c28 s u) / (u 2)) (sel ((u 1) < (c28 s u)) (((c28 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r611 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r606 E) (t460 E)).trans (e0 (c28 s u))))) ((mul_of (r607 E) (t66 E) (t460 E)).trans (e14 (u 2) (c28 s u))) (t610 E))
theorem t612 (E : Eqs s u f) : f 612 = (c44 s u) := (add_of (r612 E) (l50 E) (t611 E))
theorem y26 (E : Eqs s u f) (h : Valid s u) : f 613 = (c44 s u) := (pick_yes (r613 E) (valid E) h).trans (t612 E)
theorem w26 (E : Eqs s u f) (h : ¬Valid s u) : f 613 = (s 26) := (pick_no (r613 E) (valid E) h).trans (l26 E)
theorem Y26 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 26 = next s u 26 := y26 (eqs s u) h
theorem W26 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 26 = if 26 = 49 then 1 else s 26 := (w26 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p616 (s u : ℕ → ℝ) : ℝ := ((c29 s u) - (u 1))
theorem t616 (E : Eqs s u f) : f 616 = (p616 s u) := (sub_of (r616 E) (t475 E) (l51 E))
theorem t618 (E : Eqs s u f) : f 618 = (sel ((u 1) < (c29 s u)) (((c29 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r618 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t616 E))) ((mul_of (r617 E) (t70 E) (t616 E)).trans (e12 (u 3) (c29 s u) (u 1))) (n63 E))
theorem t619 (E : Eqs s u f) : f 619 = (sel ((c29 s u) < (0:ℝ)) ((c29 s u) / (u 2)) (sel ((u 1) < (c29 s u)) (((c29 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r619 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r614 E) (t475 E)).trans (e0 (c29 s u))))) ((mul_of (r615 E) (t66 E) (t475 E)).trans (e14 (u 2) (c29 s u))) (t618 E))
theorem t620 (E : Eqs s u f) : f 620 = (c45 s u) := (add_of (r620 E) (l50 E) (t619 E))
theorem y27 (E : Eqs s u f) (h : Valid s u) : f 621 = (c45 s u) := (pick_yes (r621 E) (valid E) h).trans (t620 E)
theorem w27 (E : Eqs s u f) (h : ¬Valid s u) : f 621 = (s 27) := (pick_no (r621 E) (valid E) h).trans (l27 E)
theorem Y27 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 27 = next s u 27 := y27 (eqs s u) h
theorem W27 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 27 = if 27 = 49 then 1 else s 27 := (w27 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p624 (s u : ℕ → ℝ) : ℝ := ((c30 s u) - (u 1))
theorem t624 (E : Eqs s u f) : f 624 = (p624 s u) := (sub_of (r624 E) (t490 E) (l51 E))
theorem t626 (E : Eqs s u f) : f 626 = (sel ((u 1) < (c30 s u)) (((c30 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r626 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t624 E))) ((mul_of (r625 E) (t70 E) (t624 E)).trans (e12 (u 3) (c30 s u) (u 1))) (n63 E))
theorem t627 (E : Eqs s u f) : f 627 = (sel ((c30 s u) < (0:ℝ)) ((c30 s u) / (u 2)) (sel ((u 1) < (c30 s u)) (((c30 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r627 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r622 E) (t490 E)).trans (e0 (c30 s u))))) ((mul_of (r623 E) (t66 E) (t490 E)).trans (e14 (u 2) (c30 s u))) (t626 E))
theorem t628 (E : Eqs s u f) : f 628 = (c46 s u) := (add_of (r628 E) (l50 E) (t627 E))
theorem y28 (E : Eqs s u f) (h : Valid s u) : f 629 = (c46 s u) := (pick_yes (r629 E) (valid E) h).trans (t628 E)
theorem w28 (E : Eqs s u f) (h : ¬Valid s u) : f 629 = (s 28) := (pick_no (r629 E) (valid E) h).trans (l28 E)
theorem Y28 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 28 = next s u 28 := y28 (eqs s u) h
theorem W28 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 28 = if 28 = 49 then 1 else s 28 := (w28 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p632 (s u : ℕ → ℝ) : ℝ := ((c31 s u) - (u 1))
theorem t632 (E : Eqs s u f) : f 632 = (p632 s u) := (sub_of (r632 E) (t505 E) (l51 E))
theorem t634 (E : Eqs s u f) : f 634 = (sel ((u 1) < (c31 s u)) (((c31 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r634 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t632 E))) ((mul_of (r633 E) (t70 E) (t632 E)).trans (e12 (u 3) (c31 s u) (u 1))) (n63 E))
theorem t635 (E : Eqs s u f) : f 635 = (sel ((c31 s u) < (0:ℝ)) ((c31 s u) / (u 2)) (sel ((u 1) < (c31 s u)) (((c31 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r635 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r630 E) (t505 E)).trans (e0 (c31 s u))))) ((mul_of (r631 E) (t66 E) (t505 E)).trans (e14 (u 2) (c31 s u))) (t634 E))
theorem t636 (E : Eqs s u f) : f 636 = (c47 s u) := (add_of (r636 E) (l50 E) (t635 E))
theorem y29 (E : Eqs s u f) (h : Valid s u) : f 637 = (c47 s u) := (pick_yes (r637 E) (valid E) h).trans (t636 E)
theorem w29 (E : Eqs s u f) (h : ¬Valid s u) : f 637 = (s 29) := (pick_no (r637 E) (valid E) h).trans (l29 E)
theorem Y29 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 29 = next s u 29 := y29 (eqs s u) h
theorem W29 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 29 = if 29 = 49 then 1 else s 29 := (w29 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p640 (s u : ℕ → ℝ) : ℝ := ((c32 s u) - (u 1))
theorem t640 (E : Eqs s u f) : f 640 = (p640 s u) := (sub_of (r640 E) (t520 E) (l51 E))
theorem t642 (E : Eqs s u f) : f 642 = (sel ((u 1) < (c32 s u)) (((c32 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r642 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t640 E))) ((mul_of (r641 E) (t70 E) (t640 E)).trans (e12 (u 3) (c32 s u) (u 1))) (n63 E))
theorem t643 (E : Eqs s u f) : f 643 = (sel ((c32 s u) < (0:ℝ)) ((c32 s u) / (u 2)) (sel ((u 1) < (c32 s u)) (((c32 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r643 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r638 E) (t520 E)).trans (e0 (c32 s u))))) ((mul_of (r639 E) (t66 E) (t520 E)).trans (e14 (u 2) (c32 s u))) (t642 E))
theorem t644 (E : Eqs s u f) : f 644 = (c48 s u) := (add_of (r644 E) (l50 E) (t643 E))
theorem y30 (E : Eqs s u f) (h : Valid s u) : f 645 = (c48 s u) := (pick_yes (r645 E) (valid E) h).trans (t644 E)
theorem w30 (E : Eqs s u f) (h : ¬Valid s u) : f 645 = (s 30) := (pick_no (r645 E) (valid E) h).trans (l30 E)
theorem Y30 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 30 = next s u 30 := y30 (eqs s u) h
theorem W30 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 30 = if 30 = 49 then 1 else s 30 := (w30 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p648 (s u : ℕ → ℝ) : ℝ := ((c33 s u) - (u 1))
theorem t648 (E : Eqs s u f) : f 648 = (p648 s u) := (sub_of (r648 E) (t524 E) (l51 E))
theorem t650 (E : Eqs s u f) : f 650 = (sel ((u 1) < (c33 s u)) (((c33 s u) - (u 1)) / (u 3)) (0:ℝ)) := (ite_of (r650 E) ((gt_zero (n63 E) rfl).trans (lt_iff (t648 E))) ((mul_of (r649 E) (t70 E) (t648 E)).trans (e12 (u 3) (c33 s u) (u 1))) (n63 E))
theorem t651 (E : Eqs s u f) : f 651 = (sel ((c33 s u) < (0:ℝ)) ((c33 s u) / (u 2)) (sel ((u 1) < (c33 s u)) (((c33 s u) - (u 1)) / (u 3)) (0:ℝ))) := (ite_of (r651 E) ((gt_zero (n63 E) rfl).trans (lt_iff ((neg_of (r646 E) (t524 E)).trans (e0 (c33 s u))))) ((mul_of (r647 E) (t66 E) (t524 E)).trans (e14 (u 2) (c33 s u))) (t650 E))
theorem t652 (E : Eqs s u f) : f 652 = (c49 s u) := (add_of (r652 E) (l50 E) (t651 E))
theorem y31 (E : Eqs s u f) (h : Valid s u) : f 653 = (c49 s u) := (pick_yes (r653 E) (valid E) h).trans (t652 E)
theorem w31 (E : Eqs s u f) (h : ¬Valid s u) : f 653 = (s 31) := (pick_no (r653 E) (valid E) h).trans (l31 E)
theorem Y31 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 31 = next s u 31 := y31 (eqs s u) h
theorem W31 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 31 = if 31 = 49 then 1 else s 31 := (w31 (eqs s u) h).trans (if_neg (by decide)).symm
noncomputable def p654 (s u : ℕ → ℝ) : ℝ := ((u 1)⁻¹)
theorem t654 (E : Eqs s u f) : f 654 = (p654 s u) := (rcp_of (r654 E) (l51 E))
theorem t656 (E : Eqs s u f) : f 656 = (max ((c18 s u) / (u 1)) (0:ℝ)) := (max_of (r656 E) ((mul_of (r655 E) (t94 E) (t654 E)).trans (e3 (c18 s u) (u 1))) (n63 E))
theorem t658 (E : Eqs s u f) : f 658 = (c50 s u) := ((min_sel (r658 E) (n63 E) (sub_of (r657 E) (t656 E) (n95 E)) (n95 E) (t656 E)))
theorem y32 (E : Eqs s u f) (h : Valid s u) : f 659 = (c50 s u) := (pick_yes (r659 E) (valid E) h).trans (t658 E)
theorem w32 (E : Eqs s u f) (h : ¬Valid s u) : f 659 = (s 32) := (pick_no (r659 E) (valid E) h).trans (l32 E)
theorem Y32 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 32 = next s u 32 := y32 (eqs s u) h
theorem W32 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 32 = if 32 = 49 then 1 else s 32 := (w32 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t661 (E : Eqs s u f) : f 661 = (max ((c19 s u) / (u 1)) (0:ℝ)) := (max_of (r661 E) ((mul_of (r660 E) (t325 E) (t654 E)).trans (e3 (c19 s u) (u 1))) (n63 E))
theorem t663 (E : Eqs s u f) : f 663 = (c51 s u) := ((min_sel (r663 E) (n63 E) (sub_of (r662 E) (t661 E) (n95 E)) (n95 E) (t661 E)))
theorem y33 (E : Eqs s u f) (h : Valid s u) : f 664 = (c51 s u) := (pick_yes (r664 E) (valid E) h).trans (t663 E)
theorem w33 (E : Eqs s u f) (h : ¬Valid s u) : f 664 = (s 33) := (pick_no (r664 E) (valid E) h).trans (l33 E)
theorem Y33 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 33 = next s u 33 := y33 (eqs s u) h
theorem W33 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 33 = if 33 = 49 then 1 else s 33 := (w33 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t666 (E : Eqs s u f) : f 666 = (max ((c20 s u) / (u 1)) (0:ℝ)) := (max_of (r666 E) ((mul_of (r665 E) (t340 E) (t654 E)).trans (e3 (c20 s u) (u 1))) (n63 E))
theorem t668 (E : Eqs s u f) : f 668 = (c52 s u) := ((min_sel (r668 E) (n63 E) (sub_of (r667 E) (t666 E) (n95 E)) (n95 E) (t666 E)))
theorem y34 (E : Eqs s u f) (h : Valid s u) : f 669 = (c52 s u) := (pick_yes (r669 E) (valid E) h).trans (t668 E)
theorem w34 (E : Eqs s u f) (h : ¬Valid s u) : f 669 = (s 34) := (pick_no (r669 E) (valid E) h).trans (l34 E)
theorem Y34 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 34 = next s u 34 := y34 (eqs s u) h
theorem W34 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 34 = if 34 = 49 then 1 else s 34 := (w34 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t671 (E : Eqs s u f) : f 671 = (max ((c21 s u) / (u 1)) (0:ℝ)) := (max_of (r671 E) ((mul_of (r670 E) (t355 E) (t654 E)).trans (e3 (c21 s u) (u 1))) (n63 E))
theorem t673 (E : Eqs s u f) : f 673 = (c53 s u) := ((min_sel (r673 E) (n63 E) (sub_of (r672 E) (t671 E) (n95 E)) (n95 E) (t671 E)))
theorem y35 (E : Eqs s u f) (h : Valid s u) : f 674 = (c53 s u) := (pick_yes (r674 E) (valid E) h).trans (t673 E)
theorem w35 (E : Eqs s u f) (h : ¬Valid s u) : f 674 = (s 35) := (pick_no (r674 E) (valid E) h).trans (l35 E)
theorem Y35 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 35 = next s u 35 := y35 (eqs s u) h
theorem W35 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 35 = if 35 = 49 then 1 else s 35 := (w35 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t676 (E : Eqs s u f) : f 676 = (max ((c22 s u) / (u 1)) (0:ℝ)) := (max_of (r676 E) ((mul_of (r675 E) (t370 E) (t654 E)).trans (e3 (c22 s u) (u 1))) (n63 E))
theorem t678 (E : Eqs s u f) : f 678 = (c54 s u) := ((min_sel (r678 E) (n63 E) (sub_of (r677 E) (t676 E) (n95 E)) (n95 E) (t676 E)))
theorem y36 (E : Eqs s u f) (h : Valid s u) : f 679 = (c54 s u) := (pick_yes (r679 E) (valid E) h).trans (t678 E)
theorem w36 (E : Eqs s u f) (h : ¬Valid s u) : f 679 = (s 36) := (pick_no (r679 E) (valid E) h).trans (l36 E)
theorem Y36 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 36 = next s u 36 := y36 (eqs s u) h
theorem W36 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 36 = if 36 = 49 then 1 else s 36 := (w36 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t681 (E : Eqs s u f) : f 681 = (max ((c23 s u) / (u 1)) (0:ℝ)) := (max_of (r681 E) ((mul_of (r680 E) (t385 E) (t654 E)).trans (e3 (c23 s u) (u 1))) (n63 E))
theorem t683 (E : Eqs s u f) : f 683 = (c55 s u) := ((min_sel (r683 E) (n63 E) (sub_of (r682 E) (t681 E) (n95 E)) (n95 E) (t681 E)))
theorem y37 (E : Eqs s u f) (h : Valid s u) : f 684 = (c55 s u) := (pick_yes (r684 E) (valid E) h).trans (t683 E)
theorem w37 (E : Eqs s u f) (h : ¬Valid s u) : f 684 = (s 37) := (pick_no (r684 E) (valid E) h).trans (l37 E)
theorem Y37 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 37 = next s u 37 := y37 (eqs s u) h
theorem W37 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 37 = if 37 = 49 then 1 else s 37 := (w37 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t686 (E : Eqs s u f) : f 686 = (max ((c24 s u) / (u 1)) (0:ℝ)) := (max_of (r686 E) ((mul_of (r685 E) (t400 E) (t654 E)).trans (e3 (c24 s u) (u 1))) (n63 E))
theorem t688 (E : Eqs s u f) : f 688 = (c56 s u) := ((min_sel (r688 E) (n63 E) (sub_of (r687 E) (t686 E) (n95 E)) (n95 E) (t686 E)))
theorem y38 (E : Eqs s u f) (h : Valid s u) : f 689 = (c56 s u) := (pick_yes (r689 E) (valid E) h).trans (t688 E)
theorem w38 (E : Eqs s u f) (h : ¬Valid s u) : f 689 = (s 38) := (pick_no (r689 E) (valid E) h).trans (l38 E)
theorem Y38 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 38 = next s u 38 := y38 (eqs s u) h
theorem W38 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 38 = if 38 = 49 then 1 else s 38 := (w38 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t691 (E : Eqs s u f) : f 691 = (max ((c25 s u) / (u 1)) (0:ℝ)) := (max_of (r691 E) ((mul_of (r690 E) (t415 E) (t654 E)).trans (e3 (c25 s u) (u 1))) (n63 E))
theorem t693 (E : Eqs s u f) : f 693 = (c57 s u) := ((min_sel (r693 E) (n63 E) (sub_of (r692 E) (t691 E) (n95 E)) (n95 E) (t691 E)))
theorem y39 (E : Eqs s u f) (h : Valid s u) : f 694 = (c57 s u) := (pick_yes (r694 E) (valid E) h).trans (t693 E)
theorem w39 (E : Eqs s u f) (h : ¬Valid s u) : f 694 = (s 39) := (pick_no (r694 E) (valid E) h).trans (l39 E)
theorem Y39 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 39 = next s u 39 := y39 (eqs s u) h
theorem W39 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 39 = if 39 = 49 then 1 else s 39 := (w39 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t696 (E : Eqs s u f) : f 696 = (max ((c26 s u) / (u 1)) (0:ℝ)) := (max_of (r696 E) ((mul_of (r695 E) (t430 E) (t654 E)).trans (e3 (c26 s u) (u 1))) (n63 E))
theorem t698 (E : Eqs s u f) : f 698 = (c58 s u) := ((min_sel (r698 E) (n63 E) (sub_of (r697 E) (t696 E) (n95 E)) (n95 E) (t696 E)))
theorem y40 (E : Eqs s u f) (h : Valid s u) : f 699 = (c58 s u) := (pick_yes (r699 E) (valid E) h).trans (t698 E)
theorem w40 (E : Eqs s u f) (h : ¬Valid s u) : f 699 = (s 40) := (pick_no (r699 E) (valid E) h).trans (l40 E)
theorem Y40 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 40 = next s u 40 := y40 (eqs s u) h
theorem W40 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 40 = if 40 = 49 then 1 else s 40 := (w40 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t701 (E : Eqs s u f) : f 701 = (max ((c27 s u) / (u 1)) (0:ℝ)) := (max_of (r701 E) ((mul_of (r700 E) (t445 E) (t654 E)).trans (e3 (c27 s u) (u 1))) (n63 E))
theorem t703 (E : Eqs s u f) : f 703 = (c59 s u) := ((min_sel (r703 E) (n63 E) (sub_of (r702 E) (t701 E) (n95 E)) (n95 E) (t701 E)))
theorem y41 (E : Eqs s u f) (h : Valid s u) : f 704 = (c59 s u) := (pick_yes (r704 E) (valid E) h).trans (t703 E)
theorem w41 (E : Eqs s u f) (h : ¬Valid s u) : f 704 = (s 41) := (pick_no (r704 E) (valid E) h).trans (l41 E)
theorem Y41 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 41 = next s u 41 := y41 (eqs s u) h
theorem W41 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 41 = if 41 = 49 then 1 else s 41 := (w41 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t706 (E : Eqs s u f) : f 706 = (max ((c28 s u) / (u 1)) (0:ℝ)) := (max_of (r706 E) ((mul_of (r705 E) (t460 E) (t654 E)).trans (e3 (c28 s u) (u 1))) (n63 E))
theorem t708 (E : Eqs s u f) : f 708 = (c60 s u) := ((min_sel (r708 E) (n63 E) (sub_of (r707 E) (t706 E) (n95 E)) (n95 E) (t706 E)))
theorem y42 (E : Eqs s u f) (h : Valid s u) : f 709 = (c60 s u) := (pick_yes (r709 E) (valid E) h).trans (t708 E)
theorem w42 (E : Eqs s u f) (h : ¬Valid s u) : f 709 = (s 42) := (pick_no (r709 E) (valid E) h).trans (l42 E)
theorem Y42 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 42 = next s u 42 := y42 (eqs s u) h
theorem W42 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 42 = if 42 = 49 then 1 else s 42 := (w42 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t711 (E : Eqs s u f) : f 711 = (max ((c29 s u) / (u 1)) (0:ℝ)) := (max_of (r711 E) ((mul_of (r710 E) (t475 E) (t654 E)).trans (e3 (c29 s u) (u 1))) (n63 E))
theorem t713 (E : Eqs s u f) : f 713 = (c61 s u) := ((min_sel (r713 E) (n63 E) (sub_of (r712 E) (t711 E) (n95 E)) (n95 E) (t711 E)))
theorem y43 (E : Eqs s u f) (h : Valid s u) : f 714 = (c61 s u) := (pick_yes (r714 E) (valid E) h).trans (t713 E)
theorem w43 (E : Eqs s u f) (h : ¬Valid s u) : f 714 = (s 43) := (pick_no (r714 E) (valid E) h).trans (l43 E)
theorem Y43 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 43 = next s u 43 := y43 (eqs s u) h
theorem W43 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 43 = if 43 = 49 then 1 else s 43 := (w43 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t716 (E : Eqs s u f) : f 716 = (max ((c30 s u) / (u 1)) (0:ℝ)) := (max_of (r716 E) ((mul_of (r715 E) (t490 E) (t654 E)).trans (e3 (c30 s u) (u 1))) (n63 E))
theorem t718 (E : Eqs s u f) : f 718 = (c62 s u) := ((min_sel (r718 E) (n63 E) (sub_of (r717 E) (t716 E) (n95 E)) (n95 E) (t716 E)))
theorem y44 (E : Eqs s u f) (h : Valid s u) : f 719 = (c62 s u) := (pick_yes (r719 E) (valid E) h).trans (t718 E)
theorem w44 (E : Eqs s u f) (h : ¬Valid s u) : f 719 = (s 44) := (pick_no (r719 E) (valid E) h).trans (l44 E)
theorem Y44 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 44 = next s u 44 := y44 (eqs s u) h
theorem W44 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 44 = if 44 = 49 then 1 else s 44 := (w44 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t721 (E : Eqs s u f) : f 721 = (max ((c31 s u) / (u 1)) (0:ℝ)) := (max_of (r721 E) ((mul_of (r720 E) (t505 E) (t654 E)).trans (e3 (c31 s u) (u 1))) (n63 E))
theorem t723 (E : Eqs s u f) : f 723 = (c63 s u) := ((min_sel (r723 E) (n63 E) (sub_of (r722 E) (t721 E) (n95 E)) (n95 E) (t721 E)))
theorem y45 (E : Eqs s u f) (h : Valid s u) : f 724 = (c63 s u) := (pick_yes (r724 E) (valid E) h).trans (t723 E)
theorem w45 (E : Eqs s u f) (h : ¬Valid s u) : f 724 = (s 45) := (pick_no (r724 E) (valid E) h).trans (l45 E)
theorem Y45 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 45 = next s u 45 := y45 (eqs s u) h
theorem W45 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 45 = if 45 = 49 then 1 else s 45 := (w45 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t726 (E : Eqs s u f) : f 726 = (max ((c32 s u) / (u 1)) (0:ℝ)) := (max_of (r726 E) ((mul_of (r725 E) (t520 E) (t654 E)).trans (e3 (c32 s u) (u 1))) (n63 E))
theorem t728 (E : Eqs s u f) : f 728 = (c64 s u) := ((min_sel (r728 E) (n63 E) (sub_of (r727 E) (t726 E) (n95 E)) (n95 E) (t726 E)))
theorem y46 (E : Eqs s u f) (h : Valid s u) : f 729 = (c64 s u) := (pick_yes (r729 E) (valid E) h).trans (t728 E)
theorem w46 (E : Eqs s u f) (h : ¬Valid s u) : f 729 = (s 46) := (pick_no (r729 E) (valid E) h).trans (l46 E)
theorem Y46 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 46 = next s u 46 := y46 (eqs s u) h
theorem W46 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 46 = if 46 = 49 then 1 else s 46 := (w46 (eqs s u) h).trans (if_neg (by decide)).symm
theorem t731 (E : Eqs s u f) : f 731 = (max ((c33 s u) / (u 1)) (0:ℝ)) := (max_of (r731 E) ((mul_of (r730 E) (t524 E) (t654 E)).trans (e3 (c33 s u) (u 1))) (n63 E))
theorem t733 (E : Eqs s u f) : f 733 = (c65 s u) := ((min_sel (r733 E) (n63 E) (sub_of (r732 E) (t731 E) (n95 E)) (n95 E) (t731 E)))
theorem y47 (E : Eqs s u f) (h : Valid s u) : f 734 = (c65 s u) := (pick_yes (r734 E) (valid E) h).trans (t733 E)
theorem w47 (E : Eqs s u f) (h : ¬Valid s u) : f 734 = (s 47) := (pick_no (r734 E) (valid E) h).trans (l47 E)
theorem Y47 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 47 = next s u 47 := y47 (eqs s u) h
theorem W47 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 47 = if 47 = 49 then 1 else s 47 := (w47 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y48 (E : Eqs s u f) (h : Valid s u) : f 735 = (c66 s u) := (pick_yes (r735 E) (valid E) h).trans (t79 E)
theorem w48 (E : Eqs s u f) (h : ¬Valid s u) : f 735 = (s 48) := (pick_no (r735 E) (valid E) h).trans (l48 E)
theorem Y48 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 48 = next s u 48 := y48 (eqs s u) h
theorem W48 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 48 = if 48 = 49 then 1 else s 48 := (w48 (eqs s u) h).trans (if_neg (by decide)).symm
theorem y49 (E : Eqs s u f) (h : Valid s u) : f 736 = (0:ℝ) := (pick_yes (r736 E) (valid E) h).trans (n63 E)
theorem w49 (E : Eqs s u f) (h : ¬Valid s u) : f 736 = (1:ℝ) := (pick_no (r736 E) (valid E) h).trans (n95 E)
theorem Y49 (s u : ℕ → ℝ) (h : Valid s u) : prog.stepR u s 49 = next s u 49 := y49 (eqs s u) h
theorem W49 (s u : ℕ → ℝ) (h : ¬Valid s u) : prog.stepR u s 49 = if 49 = 49 then 1 else s 49 := (w49 (eqs s u) h).trans (if_pos rfl).symm
theorem dU (s u : ℕ → ℝ) : ∀ k, k < prog.size → Nat.testBit 5060633014005125754532803045230693131125626210038026924232656260105951115068331658819908166530705899653117044977362391868221841944362708607557437729757743225341051344405607434756802141331537542111742599410595164558620360704 k = true → prog.defR s u k := closed_sound (K := []) (N := []) (R := []) wf (by decide +kernel) trivial trivial trivial
theorem dV (h : Valid s u) : ∀ k, k < prog.size → Nat.testBit 87453335495480283776488571527893537840358027480676028092745741897618454696498165602170065511526597838216633819301304949278480950852925843487098139272794754065730808835358530542041239655940841595471585224379168977636556800 k = true → prog.defR s u k := closed_sound (C := 87453335495480283776488571527893537840358027480676028092745741897618454696498165602170065511526597838216633819301304949278480950852925843487098139272794754065730808835358530542041239655940841595471585224379168977636556800) (K := []) (N := [51, 52, 53, 56, 77]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l51 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (100000:ℝ)) h.1.2.2.2.2.1.2.2.1))) (And.intro (ne_of (l52 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) h.1.2.2.2.2.1.2.2.2.2.1))) (And.intro (ne_of (l53 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) h.1.2.2.2.2.1.2.2.2.2.2.2.1))) (And.intro (ne_of (l56 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000:ℝ)) h.1.2.2.2.2.2.1.2.2.2.2.1))) (And.intro (ne_of (mul_of (r77 (eqs s u)) (l56 (eqs s u)) (n76 (eqs s u))) (LT.lt.ne' (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (1/10000000:ℝ)) h.1.2.2.2.2.2.1.2.2.2.2.1) (by norm_num : (0:ℝ) < (1/2:ℝ))))) trivial))))) trivial
theorem d218 (s u : ℕ → ℝ) : prog.defR s u 218 := (defR_ite (k := 159) (c := .gt) (a := 206) (b := 63) (x := 217) (y := 63) wf (by decide +kernel) (by decide +kernel) (dU s u 206 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (closed_sound (C := 421043478604563596036402739586862060502071622139726385380201594880) (K := []) (N := [52, 53]) (R := []) wf (by decide +kernel) trivial (And.intro (ne_of (l52 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g36 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b206 (eqs s u)))).1 t0).2.2.2.2.2.2.2.2.2.2.2.2.2.1)))) (And.intro (ne_of (l53 (eqs s u)) (LT.lt.ne' (lt_of_lt_of_le (by norm_num : (0:ℝ) < (10000:ℝ)) ((g38 (eqs s u)).1 (((gt_zero (n63 (eqs s u)) rfl).trans (says_pos (b206 (eqs s u)))).1 t0).2.2.2.2.2.2.2.2.2.2.2.1)))) trivial)) trivial 217 (by decide +kernel) (by decide +kernel))) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))))
theorem d222 (s u : ℕ → ℝ) : prog.defR s u 222 := (defR_ite (k := 163) (c := .gt) (a := 221) (b := 63) (x := 63) (y := 218) wf (by decide +kernel) (by decide +kernel) (dU s u 221 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d218 s u)))
theorem d224 (s u : ℕ → ℝ) : prog.defR s u 224 := (defR_ite (k := 165) (c := .gt) (a := 223) (b := 63) (x := 63) (y := 222) wf (by decide +kernel) (by decide +kernel) (dU s u 223 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d222 s u)))
theorem d226 (s u : ℕ → ℝ) : prog.defR s u 226 := (defR_ite (k := 167) (c := .gt) (a := 225) (b := 63) (x := 63) (y := 224) wf (by decide +kernel) (by decide +kernel) (dU s u 225 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d224 s u)))
theorem d228 (s u : ℕ → ℝ) : prog.defR s u 228 := (defR_ite (k := 169) (c := .gt) (a := 227) (b := 63) (x := 63) (y := 226) wf (by decide +kernel) (by decide +kernel) (dU s u 227 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d226 s u)))
theorem d230 (s u : ℕ → ℝ) : prog.defR s u 230 := (defR_ite (k := 171) (c := .gt) (a := 229) (b := 63) (x := 63) (y := 228) wf (by decide +kernel) (by decide +kernel) (dU s u 229 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d228 s u)))
theorem d232 (s u : ℕ → ℝ) : prog.defR s u 232 := (defR_ite (k := 173) (c := .gt) (a := 231) (b := 63) (x := 63) (y := 230) wf (by decide +kernel) (by decide +kernel) (dU s u 231 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d230 s u)))
theorem d234 (s u : ℕ → ℝ) : prog.defR s u 234 := (defR_ite (k := 175) (c := .gt) (a := 233) (b := 63) (x := 63) (y := 232) wf (by decide +kernel) (by decide +kernel) (dU s u 233 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d232 s u)))
theorem d236 (s u : ℕ → ℝ) : prog.defR s u 236 := (defR_ite (k := 177) (c := .gt) (a := 235) (b := 63) (x := 63) (y := 234) wf (by decide +kernel) (by decide +kernel) (dU s u 235 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d234 s u)))
theorem d238 (s u : ℕ → ℝ) : prog.defR s u 238 := (defR_ite (k := 179) (c := .gt) (a := 237) (b := 63) (x := 63) (y := 236) wf (by decide +kernel) (by decide +kernel) (dU s u 237 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d236 s u)))
theorem d240 (s u : ℕ → ℝ) : prog.defR s u 240 := (defR_ite (k := 181) (c := .gt) (a := 239) (b := 63) (x := 63) (y := 238) wf (by decide +kernel) (by decide +kernel) (dU s u 239 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d238 s u)))
theorem d242 (s u : ℕ → ℝ) : prog.defR s u 242 := (defR_ite (k := 183) (c := .gt) (a := 241) (b := 63) (x := 63) (y := 240) wf (by decide +kernel) (by decide +kernel) (dU s u 241 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d240 s u)))
theorem d244 (s u : ℕ → ℝ) : prog.defR s u 244 := (defR_ite (k := 185) (c := .gt) (a := 243) (b := 63) (x := 63) (y := 242) wf (by decide +kernel) (by decide +kernel) (dU s u 243 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d242 s u)))
theorem d246 (s u : ℕ → ℝ) : prog.defR s u 246 := (defR_ite (k := 187) (c := .gt) (a := 245) (b := 63) (x := 63) (y := 244) wf (by decide +kernel) (by decide +kernel) (dU s u 245 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d244 s u)))
theorem d248 (s u : ℕ → ℝ) : prog.defR s u 248 := (defR_ite (k := 189) (c := .gt) (a := 247) (b := 63) (x := 63) (y := 246) wf (by decide +kernel) (by decide +kernel) (dU s u 247 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d246 s u)))
theorem d250 (s u : ℕ → ℝ) : prog.defR s u 250 := (defR_ite (k := 191) (c := .gt) (a := 249) (b := 63) (x := 63) (y := 248) wf (by decide +kernel) (by decide +kernel) (dU s u 249 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d248 s u)))
theorem d252 (s u : ℕ → ℝ) : prog.defR s u 252 := (defR_ite (k := 193) (c := .gt) (a := 251) (b := 63) (x := 63) (y := 250) wf (by decide +kernel) (by decide +kernel) (dU s u 251 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))) (fun t0 => (d250 s u)))
theorem d310 (s u : ℕ → ℝ) : prog.defR s u 310 := (defR_ite (k := 251) (c := .gt) (a := 309) (b := 63) (x := 252) (y := 63) wf (by decide +kernel) (by decide +kernel) (dU s u 309 (by decide +kernel) (by decide +kernel)) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t0 => (d252 s u)) (fun t0 => (dU s u 63 (by decide +kernel) (by decide +kernel))))
theorem V0 (h : Valid s u) : prog.defR s u 94 := dV h 94 (by decide +kernel) (by decide +kernel)
theorem D0 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 0 0) := defR_ite (k := 252) (c := .gt) (a := 310) (b := 63) (x := 94) (y := 0) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V0 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 0) (by decide)))
theorem V1 (h : Valid s u) : prog.defR s u 325 := dV h 325 (by decide +kernel) (by decide +kernel)
theorem D1 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 1 0) := defR_ite (k := 267) (c := .gt) (a := 310) (b := 63) (x := 325) (y := 1) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V1 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 1) (by decide)))
theorem V2 (h : Valid s u) : prog.defR s u 340 := dV h 340 (by decide +kernel) (by decide +kernel)
theorem D2 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 2 0) := defR_ite (k := 282) (c := .gt) (a := 310) (b := 63) (x := 340) (y := 2) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V2 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 2) (by decide)))
theorem V3 (h : Valid s u) : prog.defR s u 355 := dV h 355 (by decide +kernel) (by decide +kernel)
theorem D3 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 3 0) := defR_ite (k := 297) (c := .gt) (a := 310) (b := 63) (x := 355) (y := 3) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V3 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 3) (by decide)))
theorem V4 (h : Valid s u) : prog.defR s u 370 := dV h 370 (by decide +kernel) (by decide +kernel)
theorem D4 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 4 0) := defR_ite (k := 312) (c := .gt) (a := 310) (b := 63) (x := 370) (y := 4) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V4 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 4) (by decide)))
theorem V5 (h : Valid s u) : prog.defR s u 385 := dV h 385 (by decide +kernel) (by decide +kernel)
theorem D5 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 5 0) := defR_ite (k := 327) (c := .gt) (a := 310) (b := 63) (x := 385) (y := 5) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V5 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 5) (by decide)))
theorem V6 (h : Valid s u) : prog.defR s u 400 := dV h 400 (by decide +kernel) (by decide +kernel)
theorem D6 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 6 0) := defR_ite (k := 342) (c := .gt) (a := 310) (b := 63) (x := 400) (y := 6) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V6 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 6) (by decide)))
theorem V7 (h : Valid s u) : prog.defR s u 415 := dV h 415 (by decide +kernel) (by decide +kernel)
theorem D7 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 7 0) := defR_ite (k := 357) (c := .gt) (a := 310) (b := 63) (x := 415) (y := 7) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V7 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 7) (by decide)))
theorem V8 (h : Valid s u) : prog.defR s u 430 := dV h 430 (by decide +kernel) (by decide +kernel)
theorem D8 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 8 0) := defR_ite (k := 372) (c := .gt) (a := 310) (b := 63) (x := 430) (y := 8) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V8 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 8) (by decide)))
theorem V9 (h : Valid s u) : prog.defR s u 445 := dV h 445 (by decide +kernel) (by decide +kernel)
theorem D9 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 9 0) := defR_ite (k := 387) (c := .gt) (a := 310) (b := 63) (x := 445) (y := 9) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V9 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 9) (by decide)))
theorem V10 (h : Valid s u) : prog.defR s u 460 := dV h 460 (by decide +kernel) (by decide +kernel)
theorem D10 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 10 0) := defR_ite (k := 402) (c := .gt) (a := 310) (b := 63) (x := 460) (y := 10) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V10 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 10) (by decide)))
theorem V11 (h : Valid s u) : prog.defR s u 475 := dV h 475 (by decide +kernel) (by decide +kernel)
theorem D11 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 11 0) := defR_ite (k := 417) (c := .gt) (a := 310) (b := 63) (x := 475) (y := 11) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V11 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 11) (by decide)))
theorem V12 (h : Valid s u) : prog.defR s u 490 := dV h 490 (by decide +kernel) (by decide +kernel)
theorem D12 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 12 0) := defR_ite (k := 432) (c := .gt) (a := 310) (b := 63) (x := 490) (y := 12) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V12 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 12) (by decide)))
theorem V13 (h : Valid s u) : prog.defR s u 505 := dV h 505 (by decide +kernel) (by decide +kernel)
theorem D13 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 13 0) := defR_ite (k := 447) (c := .gt) (a := 310) (b := 63) (x := 505) (y := 13) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V13 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 13) (by decide)))
theorem V14 (h : Valid s u) : prog.defR s u 520 := dV h 520 (by decide +kernel) (by decide +kernel)
theorem D14 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 14 0) := defR_ite (k := 462) (c := .gt) (a := 310) (b := 63) (x := 520) (y := 14) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V14 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 14) (by decide)))
theorem V15 (h : Valid s u) : prog.defR s u 524 := dV h 524 (by decide +kernel) (by decide +kernel)
theorem D15 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 15 0) := defR_ite (k := 466) (c := .gt) (a := 310) (b := 63) (x := 524) (y := 15) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V15 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 15) (by decide)))
theorem V16 (h : Valid s u) : prog.defR s u 532 := dV h 532 (by decide +kernel) (by decide +kernel)
theorem D16 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 16 0) := defR_ite (k := 474) (c := .gt) (a := 310) (b := 63) (x := 532) (y := 16) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V16 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 16) (by decide)))
theorem V17 (h : Valid s u) : prog.defR s u 540 := dV h 540 (by decide +kernel) (by decide +kernel)
theorem D17 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 17 0) := defR_ite (k := 482) (c := .gt) (a := 310) (b := 63) (x := 540) (y := 17) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V17 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 17) (by decide)))
theorem V18 (h : Valid s u) : prog.defR s u 548 := dV h 548 (by decide +kernel) (by decide +kernel)
theorem D18 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 18 0) := defR_ite (k := 490) (c := .gt) (a := 310) (b := 63) (x := 548) (y := 18) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V18 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 18) (by decide)))
theorem V19 (h : Valid s u) : prog.defR s u 556 := dV h 556 (by decide +kernel) (by decide +kernel)
theorem D19 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 19 0) := defR_ite (k := 498) (c := .gt) (a := 310) (b := 63) (x := 556) (y := 19) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V19 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 19) (by decide)))
theorem V20 (h : Valid s u) : prog.defR s u 564 := dV h 564 (by decide +kernel) (by decide +kernel)
theorem D20 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 20 0) := defR_ite (k := 506) (c := .gt) (a := 310) (b := 63) (x := 564) (y := 20) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V20 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 20) (by decide)))
theorem V21 (h : Valid s u) : prog.defR s u 572 := dV h 572 (by decide +kernel) (by decide +kernel)
theorem D21 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 21 0) := defR_ite (k := 514) (c := .gt) (a := 310) (b := 63) (x := 572) (y := 21) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V21 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 21) (by decide)))
theorem V22 (h : Valid s u) : prog.defR s u 580 := dV h 580 (by decide +kernel) (by decide +kernel)
theorem D22 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 22 0) := defR_ite (k := 522) (c := .gt) (a := 310) (b := 63) (x := 580) (y := 22) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V22 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 22) (by decide)))
theorem V23 (h : Valid s u) : prog.defR s u 588 := dV h 588 (by decide +kernel) (by decide +kernel)
theorem D23 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 23 0) := defR_ite (k := 530) (c := .gt) (a := 310) (b := 63) (x := 588) (y := 23) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V23 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 23) (by decide)))
theorem V24 (h : Valid s u) : prog.defR s u 596 := dV h 596 (by decide +kernel) (by decide +kernel)
theorem D24 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 24 0) := defR_ite (k := 538) (c := .gt) (a := 310) (b := 63) (x := 596) (y := 24) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V24 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 24) (by decide)))
theorem V25 (h : Valid s u) : prog.defR s u 604 := dV h 604 (by decide +kernel) (by decide +kernel)
theorem D25 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 25 0) := defR_ite (k := 546) (c := .gt) (a := 310) (b := 63) (x := 604) (y := 25) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V25 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 25) (by decide)))
theorem V26 (h : Valid s u) : prog.defR s u 612 := dV h 612 (by decide +kernel) (by decide +kernel)
theorem D26 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 26 0) := defR_ite (k := 554) (c := .gt) (a := 310) (b := 63) (x := 612) (y := 26) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V26 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 26) (by decide)))
theorem V27 (h : Valid s u) : prog.defR s u 620 := dV h 620 (by decide +kernel) (by decide +kernel)
theorem D27 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 27 0) := defR_ite (k := 562) (c := .gt) (a := 310) (b := 63) (x := 620) (y := 27) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V27 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 27) (by decide)))
theorem V28 (h : Valid s u) : prog.defR s u 628 := dV h 628 (by decide +kernel) (by decide +kernel)
theorem D28 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 28 0) := defR_ite (k := 570) (c := .gt) (a := 310) (b := 63) (x := 628) (y := 28) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V28 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 28) (by decide)))
theorem V29 (h : Valid s u) : prog.defR s u 636 := dV h 636 (by decide +kernel) (by decide +kernel)
theorem D29 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 29 0) := defR_ite (k := 578) (c := .gt) (a := 310) (b := 63) (x := 636) (y := 29) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V29 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 29) (by decide)))
theorem V30 (h : Valid s u) : prog.defR s u 644 := dV h 644 (by decide +kernel) (by decide +kernel)
theorem D30 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 30 0) := defR_ite (k := 586) (c := .gt) (a := 310) (b := 63) (x := 644) (y := 30) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V30 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 30) (by decide)))
theorem V31 (h : Valid s u) : prog.defR s u 652 := dV h 652 (by decide +kernel) (by decide +kernel)
theorem D31 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 31 0) := defR_ite (k := 594) (c := .gt) (a := 310) (b := 63) (x := 652) (y := 31) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V31 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 31) (by decide)))
theorem V32 (h : Valid s u) : prog.defR s u 658 := dV h 658 (by decide +kernel) (by decide +kernel)
theorem D32 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 32 0) := defR_ite (k := 600) (c := .gt) (a := 310) (b := 63) (x := 658) (y := 32) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V32 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 32) (by decide)))
theorem V33 (h : Valid s u) : prog.defR s u 663 := dV h 663 (by decide +kernel) (by decide +kernel)
theorem D33 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 33 0) := defR_ite (k := 605) (c := .gt) (a := 310) (b := 63) (x := 663) (y := 33) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V33 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 33) (by decide)))
theorem V34 (h : Valid s u) : prog.defR s u 668 := dV h 668 (by decide +kernel) (by decide +kernel)
theorem D34 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 34 0) := defR_ite (k := 610) (c := .gt) (a := 310) (b := 63) (x := 668) (y := 34) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V34 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 34) (by decide)))
theorem V35 (h : Valid s u) : prog.defR s u 673 := dV h 673 (by decide +kernel) (by decide +kernel)
theorem D35 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 35 0) := defR_ite (k := 615) (c := .gt) (a := 310) (b := 63) (x := 673) (y := 35) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V35 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 35) (by decide)))
theorem V36 (h : Valid s u) : prog.defR s u 678 := dV h 678 (by decide +kernel) (by decide +kernel)
theorem D36 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 36 0) := defR_ite (k := 620) (c := .gt) (a := 310) (b := 63) (x := 678) (y := 36) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V36 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 36) (by decide)))
theorem V37 (h : Valid s u) : prog.defR s u 683 := dV h 683 (by decide +kernel) (by decide +kernel)
theorem D37 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 37 0) := defR_ite (k := 625) (c := .gt) (a := 310) (b := 63) (x := 683) (y := 37) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V37 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 37) (by decide)))
theorem V38 (h : Valid s u) : prog.defR s u 688 := dV h 688 (by decide +kernel) (by decide +kernel)
theorem D38 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 38 0) := defR_ite (k := 630) (c := .gt) (a := 310) (b := 63) (x := 688) (y := 38) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V38 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 38) (by decide)))
theorem V39 (h : Valid s u) : prog.defR s u 693 := dV h 693 (by decide +kernel) (by decide +kernel)
theorem D39 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 39 0) := defR_ite (k := 635) (c := .gt) (a := 310) (b := 63) (x := 693) (y := 39) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V39 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 39) (by decide)))
theorem V40 (h : Valid s u) : prog.defR s u 698 := dV h 698 (by decide +kernel) (by decide +kernel)
theorem D40 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 40 0) := defR_ite (k := 640) (c := .gt) (a := 310) (b := 63) (x := 698) (y := 40) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V40 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 40) (by decide)))
theorem V41 (h : Valid s u) : prog.defR s u 703 := dV h 703 (by decide +kernel) (by decide +kernel)
theorem D41 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 41 0) := defR_ite (k := 645) (c := .gt) (a := 310) (b := 63) (x := 703) (y := 41) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V41 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 41) (by decide)))
theorem V42 (h : Valid s u) : prog.defR s u 708 := dV h 708 (by decide +kernel) (by decide +kernel)
theorem D42 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 42 0) := defR_ite (k := 650) (c := .gt) (a := 310) (b := 63) (x := 708) (y := 42) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V42 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 42) (by decide)))
theorem V43 (h : Valid s u) : prog.defR s u 713 := dV h 713 (by decide +kernel) (by decide +kernel)
theorem D43 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 43 0) := defR_ite (k := 655) (c := .gt) (a := 310) (b := 63) (x := 713) (y := 43) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V43 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 43) (by decide)))
theorem V44 (h : Valid s u) : prog.defR s u 718 := dV h 718 (by decide +kernel) (by decide +kernel)
theorem D44 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 44 0) := defR_ite (k := 660) (c := .gt) (a := 310) (b := 63) (x := 718) (y := 44) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V44 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 44) (by decide)))
theorem V45 (h : Valid s u) : prog.defR s u 723 := dV h 723 (by decide +kernel) (by decide +kernel)
theorem D45 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 45 0) := defR_ite (k := 665) (c := .gt) (a := 310) (b := 63) (x := 723) (y := 45) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V45 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 45) (by decide)))
theorem V46 (h : Valid s u) : prog.defR s u 728 := dV h 728 (by decide +kernel) (by decide +kernel)
theorem D46 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 46 0) := defR_ite (k := 670) (c := .gt) (a := 310) (b := 63) (x := 728) (y := 46) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V46 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 46) (by decide)))
theorem V47 (h : Valid s u) : prog.defR s u 733 := dV h 733 (by decide +kernel) (by decide +kernel)
theorem D47 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 47 0) := defR_ite (k := 675) (c := .gt) (a := 310) (b := 63) (x := 733) (y := 47) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V47 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 47) (by decide)))
theorem V48 (h : Valid s u) : prog.defR s u 79 := dV h 79 (by decide +kernel) (by decide +kernel)
theorem D48 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 48 0) := defR_ite (k := 676) (c := .gt) (a := 310) (b := 63) (x := 79) (y := 48) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V48 ((valid (eqs s u)).1 t)) (fun _ => (Graph.defR_leaf wf s u (i := 48) (by decide)))
theorem V49 (h : Valid s u) : prog.defR s u 63 := dV h 63 (by decide +kernel) (by decide +kernel)
theorem D49 (s u : ℕ → ℝ) : prog.defR s u (prog.outs.getD 49 0) := defR_ite (k := 677) (c := .gt) (a := 310) (b := 63) (x := 63) (y := 95) wf (by decide +kernel) (by decide +kernel) (d310 s u) (dU s u 63 (by decide +kernel) (by decide +kernel)) (fun t => V49 ((valid (eqs s u)).1 t)) (fun _ => (dU s u 95 (by decide +kernel) (by decide +kernel)))
theorem judged : prog.Meets 50 9 49 Valid next where
  wf := wf
  states := rfl
  inputs := rfl
  taken := fun s u h => Upto.of (p := fun j => prog.stepR u s j = next s u j) (n := 50) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (Y0 s u h)) (Y1 s u h)) (Y2 s u h)) (Y3 s u h)) (Y4 s u h)) (Y5 s u h)) (Y6 s u h)) (Y7 s u h)) (Y8 s u h)) (Y9 s u h)) (Y10 s u h)) (Y11 s u h)) (Y12 s u h)) (Y13 s u h)) (Y14 s u h)) (Y15 s u h)) (Y16 s u h)) (Y17 s u h)) (Y18 s u h)) (Y19 s u h)) (Y20 s u h)) (Y21 s u h)) (Y22 s u h)) (Y23 s u h)) (Y24 s u h)) (Y25 s u h)) (Y26 s u h)) (Y27 s u h)) (Y28 s u h)) (Y29 s u h)) (Y30 s u h)) (Y31 s u h)) (Y32 s u h)) (Y33 s u h)) (Y34 s u h)) (Y35 s u h)) (Y36 s u h)) (Y37 s u h)) (Y38 s u h)) (Y39 s u h)) (Y40 s u h)) (Y41 s u h)) (Y42 s u h)) (Y43 s u h)) (Y44 s u h)) (Y45 s u h)) (Y46 s u h)) (Y47 s u h)) (Y48 s u h)) (Y49 s u h))
  held := fun s u h => Upto.of (p := fun j => prog.stepR u s j = if j = 49 then 1 else s j) (n := 50) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (W0 s u h)) (W1 s u h)) (W2 s u h)) (W3 s u h)) (W4 s u h)) (W5 s u h)) (W6 s u h)) (W7 s u h)) (W8 s u h)) (W9 s u h)) (W10 s u h)) (W11 s u h)) (W12 s u h)) (W13 s u h)) (W14 s u h)) (W15 s u h)) (W16 s u h)) (W17 s u h)) (W18 s u h)) (W19 s u h)) (W20 s u h)) (W21 s u h)) (W22 s u h)) (W23 s u h)) (W24 s u h)) (W25 s u h)) (W26 s u h)) (W27 s u h)) (W28 s u h)) (W29 s u h)) (W30 s u h)) (W31 s u h)) (W32 s u h)) (W33 s u h)) (W34 s u h)) (W35 s u h)) (W36 s u h)) (W37 s u h)) (W38 s u h)) (W39 s u h)) (W40 s u h)) (W41 s u h)) (W42 s u h)) (W43 s u h)) (W44 s u h)) (W45 s u h)) (W46 s u h)) (W47 s u h)) (W48 s u h)) (W49 s u h))
  defined := fun s u => Upto.of (p := fun j => prog.defR s u (prog.outs.getD j 0)) (n := 50) (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro trivial (D0 s u)) (D1 s u)) (D2 s u)) (D3 s u)) (D4 s u)) (D5 s u)) (D6 s u)) (D7 s u)) (D8 s u)) (D9 s u)) (D10 s u)) (D11 s u)) (D12 s u)) (D13 s u)) (D14 s u)) (D15 s u)) (D16 s u)) (D17 s u)) (D18 s u)) (D19 s u)) (D20 s u)) (D21 s u)) (D22 s u)) (D23 s u)) (D24 s u)) (D25 s u)) (D26 s u)) (D27 s u)) (D28 s u)) (D29 s u)) (D30 s u)) (D31 s u)) (D32 s u)) (D33 s u)) (D34 s u)) (D35 s u)) (D36 s u)) (D37 s u)) (D38 s u)) (D39 s u)) (D40 s u)) (D41 s u)) (D42 s u)) (D43 s u)) (D44 s u)) (D45 s u)) (D46 s u)) (D47 s u)) (D48 s u)) (D49 s u))

end LeapLib.Law.Judged

open LeapLib.Law LeapLib.Law.Judged in
theorem verdict : prog.Meets 50 9 49 Valid next := judged

#print axioms verdict
