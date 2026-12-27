import LeapLib.Research.Source.Generated.electricity313

namespace LeapLib.Source.electricity313
noncomputable section

theorem cylinder : Statement_cylinder := by
  intro ρ L A B J E V I R hρ hL hA hAB hI hJ hE hV hR
  have hB := lt_trans hA hAB
  have hRA : R * A = ρ * L := by
    apply mul_left_cancel₀ hI
    calc
      I * (R * A) = V * A := by rw [hR]; ring
      _ = ρ * L * (J * A) := by rw [hV, hE]; ring
      _ = I * (ρ * L) := by rw [hJ]; ring
  have hRB : ρ * L / B * B = ρ * L := (eq_div_iff hB.ne').1 rfl
  have hdiff : R - ρ * L / B = ρ * L * (B - A) / (A * B) := by
    apply (eq_div_iff (mul_pos hA hB).ne').2
    calc
      (R - ρ * L / B) * (A * B) = R * A * B - (ρ * L / B * B) * A := by ring
      _ = ρ * L * (B - A) := by rw [hRA, hRB]; ring
  refine ⟨(eq_div_iff hA.ne').2 hRA, hdiff, sub_pos.mp ?_⟩
  rw [hdiff]
  exact div_pos (mul_pos (mul_pos hρ hL) (sub_pos.mpr hAB)) (mul_pos hA hB)

theorem slope : Statement_slope := by
  intro A L H ρ c x y hA _ _ _ hx hy
  constructor
  · intro h
    have hn := sub_ne_zero.mpr h
    refine ⟨(eq_div_iff hn).2 ?_, (eq_div_iff hn).2 ?_⟩
    · calc
        ρ * (H - L) = ρ * H - ρ * L := by ring
        _ = A * (y - x) := by rw [← hx, ← hy]; ring
    · apply mul_left_cancel₀ hA.ne'
      calc
        A * (c * (H - L)) = A * (x * H - y * L) + A * (y - c) * L - A * (x - c) * H := by ring
        _ = A * (x * H - y * L) := by rw [hx, hy]; ring
  · intro h
    subst H
    constructor
    · apply mul_left_cancel₀ hA.ne'
      calc
        A * x = A * (x - c) + A * c := by ring
        _ = A * (y - c) + A * c := by rw [hx, hy]
        _ = A * y := by ring
    · intro z
      constructor
      · calc
          _ = A * (x - c) - A * z * L := by ring
          _ = _ := by rw [hx]; ring
      · calc
          _ = A * (y - c) - A * z * L := by ring
          _ = _ := by rw [hy]; ring

theorem diameter : Statement_diameter := by
  intro R k L C d e x hR hk hL hC he hd hm
  have hp : 0 < C := by
    apply lt_of_not_ge
    intro bad
    have h := mul_nonpos_of_nonpos_of_nonneg bad hL.le
    linarith only [hC, h, mul_pos hR hk]
  obtain ⟨hl, hu⟩ := abs_le.mp hm
  have h₁ : d - e ≤ x := by linarith only [hl]
  have h₂ : x ≤ d + e := by linarith only [hu]
  have hx := lt_of_lt_of_le (sub_pos.mpr hd) h₁
  have hlo : C * (d - e) ^ 2 ≤ C * x ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₁ (sub_pos.mpr hd).le hx.le) hp.le
  have hhi : C * x ^ 2 ≤ C * (d + e) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₂ hx.le (le_trans hx.le h₂)) hp.le
  refine ⟨hx, hlo, hhi, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hz := mul_nonneg hp.le (sq_nonneg e)
    ring_nf at hlo hz ⊢
    linarith only [hlo, hz]
  · ring_nf at hhi ⊢
    linarith only [hhi]

theorem isotropic : Statement_isotropic := by
  intro r R a g d s hr hd ha hscale hs h
  have hR : R * s = r * (1 + a * d) := by
    apply mul_left_cancel₀ hs.ne'
    calc
      s * (R * s) = R * s ^ 2 := by ring
      _ = s * (r * (1 + a * d)) := by rw [h]; ring
  have hc : (R - r) / (r * d) = (a - g) / s := by
    apply (div_eq_div_iff (mul_ne_zero hr.ne' hd) hs.ne').2
    calc
      (R - r) * s = R * s - r * s := by ring
      _ = (a - g) * (r * d) := by rw [hR, hscale]; ring
  refine ⟨hR, hc, ?_⟩
  intro hg
  rw [hc]
  apply lt_of_not_ge
  intro bad
  have hm := mul_le_mul_of_nonneg_right bad hs.le
  have hdiv : (a - g) / s * s = a - g := (eq_div_iff hs.ne').1 rfl
  rw [hdiv, hscale] at hm
  have hgap := mul_pos hg ha
  ring_nf at hm hgap
  linarith only [hm, hgap]

theorem reference : Statement_reference := by
  intro r a d u b z _ hd hu hb
  have hb' := (eq_div_iff hd.ne').1 hb
  have h : u * b = r * a := by
    calc
      u * b = r * (b * (1 + a * d)) := by rw [hu]; ring
      _ = r * a := by rw [hb']
  refine ⟨h, ?_⟩
  calc
    u * (1 + b * z) = u + u * b * z := by ring
    _ = r * (1 + a * (d + z)) := by rw [h, hu]; ring

theorem inversion : Statement_inversion := by
  intro r a d R M e hr ha _ hR hM
  have hn := mul_ne_zero hr.ne' ha
  have h₁ : d * (r * a) = R - r := by rw [hR]; ring
  have h₂ : (M - r) / (r * a) * (r * a) = M - r := (eq_div_iff hn).1 rfl
  have h : ((M - r) / (r * a) - d) * (r * a) = e := by
    rw [sub_mul, h₂, h₁, hM]
    ring
  refine ⟨(eq_div_iff hn).2 h₁, (eq_div_iff hn).2 h, ?_⟩
  rw [← abs_mul, h]

theorem series : Statement_series := by
  intro A p q L H u v a b d g _ hp hq hL hH hu hv h₁ h₂ hg
  refine ⟨(eq_div_iff (add_pos (mul_pos hp hL) (mul_pos hq hH)).ne').2 ?_, ?_, ?_⟩
  · calc
      g * (p * L + q * H) = (g * (u + v)) * A := by rw [← h₁, ← h₂]; ring
      _ = p * L * a + q * H * b := by rw [hg, ← h₁, ← h₂]; ring
  · calc
      _ = u + v + (u * a + v * b) * d := by ring
      _ = (u + v) * (1 + g * d) := by rw [← hg]; ring
  · intro hab
    constructor
    · apply le_of_not_gt
      intro h
      have hmul := mul_lt_mul_of_pos_right h (add_pos hu hv)
      have hweigh := mul_le_mul_of_nonneg_left hab hv.le
      ring_nf at hmul hg hweigh
      linarith only [hmul, hg, hweigh]
    · apply le_of_not_gt
      intro h
      have hmul := mul_lt_mul_of_pos_right h (add_pos hu hv)
      have hweigh := mul_le_mul_of_nonneg_left hab hu.le
      ring_nf at hmul hg hweigh
      linarith only [hmul, hg, hweigh]

theorem parallel : Statement_parallel := by
  intro x y r V i j hx hxy hV hr hi hj
  have hs := add_pos hx (lt_of_lt_of_le hx hxy)
  have hn : j ≠ 0 := by
    intro h
    apply hV
    rw [← hj, h, zero_mul]
  refine ⟨?_, ?_, hn, (div_eq_div_iff hn hx.ne').2 ?_⟩
  · apply le_of_not_gt
    intro h
    have hm := mul_lt_mul_of_pos_right h hs
    have hsq := mul_le_mul_of_nonneg_left hxy hx.le
    ring_nf at hr hm hsq
    linarith only [hr, hm, hsq]
  · apply lt_of_not_ge
    intro h
    have hm := mul_le_mul_of_nonneg_right h hs.le
    have hsq := sq_pos_of_pos hx
    ring_nf at hr hm hsq
    linarith only [hr, hm, hsq]
  · rw [hi, mul_comm y j, hj]

theorem parallelheat : Statement_parallelheat := by
  intro x y r V hx hy hr he
  have hi : 1 / x * x = 1 := (eq_div_iff hx.ne').1 rfl
  have hj : 1 / y * y = 1 := (eq_div_iff hy.ne').1 rfl
  have hk : 1 / r * r = 1 := (eq_div_iff hr.ne').1 rfl
  refine ⟨(eq_div_iff (add_pos hx hy).ne').2 ?_, ?_⟩
  · calc
      r * (x + y) = r * ((1 / x * x) * y + (1 / y * y) * x) := by rw [hi, hj]; ring
      _ = (1 / x + 1 / y) * r * (x * y) := by ring
      _ = x * y := by rw [← he, hk, one_mul]
  · calc
      V ^ 2 / x + V ^ 2 / y = V ^ 2 * (1 / x + 1 / y) := by ring
      _ = V ^ 2 / r := by rw [← he]; ring

theorem short : Statement_short := by
  intro ρ L A B s R S _ hL _ hB hs hvol hR hS
  have h : B * s = A := by
    apply mul_left_cancel₀ hL.ne'
    calc
      L * (B * s) = B * (s * L) := by ring
      _ = L * A := by rw [hvol]; ring
  refine ⟨(eq_div_iff hs.ne').2 h, ?_⟩
  apply mul_left_cancel₀ hB.ne'
  calc
    B * S = ρ * (s * L) := by rw [mul_comm B S, hS]
    _ = s * (R * A) := by rw [hR]; ring
    _ = B * (s ^ 2 * R) := by rw [← h]; ring

theorem feedback : Statement_feedback := by
  intro I r a G p hI hr _ _ hp
  have hpos : 0 < p := by
    rw [hp]
    exact mul_pos (sq_pos_of_ne_zero hI) hr
  have collapse : ∀ x : ℚ, G * x = p * (1 + a * x) ↔ x * (G - p * a) = p := by
    intro x
    constructor
    · intro h
      calc
        x * (G - p * a) = G * x - p * (a * x) := by ring
        _ = p := by rw [h]; ring
    · intro h
      calc
        G * x = x * (G - p * a) + p * (a * x) := by ring
        _ = p * (1 + a * x) := by rw [h]; ring
  have margin : ∀ x : ℚ, 0 ≤ x → G * x = p * (1 + a * x) → p * a < G := by
    intro x hx he
    apply lt_of_not_ge
    intro bad
    have hn := mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr bad)
    rw [(collapse x).1 he] at hn
    exact (not_le_of_gt hpos) hn
  constructor
  · constructor
    · intro h
      obtain ⟨x, hx, he⟩ := h
      exact margin x hx he
    · intro h
      have hd := sub_pos.mpr h
      refine ⟨p / (G - p * a), (div_pos hpos hd).le, (collapse _).2 ?_⟩
      exact (eq_div_iff hd.ne').1 rfl
  · intro x hx he
    exact (eq_div_iff (sub_pos.mpr (margin x hx he)).ne').2 ((collapse x).1 he)

theorem voltage : Statement_voltage := by
  intro V r a G x y hr ha hG hx hy h₁ h₂
  have hdx := mul_pos hr (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hx))
  have hdy := mul_pos hr (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le hy))
  have hxy := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le (add_nonneg hx hy))
  have hu := (eq_div_iff hdx.ne').1 h₁
  have hv := (eq_div_iff hdy.ne').1 h₂
  have he : G * r * (1 + a * (x + y)) * (x - y) = 0 := by
    calc
      _ = G * x * (r * (1 + a * x)) - G * y * (r * (1 + a * y)) := by ring
      _ = 0 := by rw [hu, hv, sub_self]
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_pos (mul_pos hG hr) hxy).ne'
  rw [he, mul_zero]

theorem equipower : Statement_equipower := by
  intro R x y i j m Q hR hx hy hm hQ
  have hs := add_pos hx hy
  have hd : Q - R * (x + y) * m ^ 2 = R * x * y * (i - j) ^ 2 / (x + y) := by
    apply (eq_div_iff hs.ne').2
    calc
      _ = Q * (x + y) - R * (m * (x + y)) ^ 2 := by ring
      _ = R * x * y * (i - j) ^ 2 := by rw [hm, hQ]; ring
  refine ⟨hd, ?_⟩
  intro h
  apply sub_pos.mp
  rw [hd]
  exact div_pos (mul_pos (mul_pos (mul_pos hR hx) hy)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr h))) hs

theorem powerbalance : Statement_powerbalance := by
  intro ε V I R r _ hr hI he hv
  have h : ε = V + I * r := by linarith only [he]
  constructor
  · rw [h, hv]
    ring
  · exact mul_le_mul_of_nonneg_right
      (show V ≤ ε by linarith only [he, mul_nonneg hI hr]) hI

theorem zerooffset : Statement_zerooffset := by
  intro I R b d P N hI _ hP hN
  have hn : (2 : ℚ) * I ≠ 0 := mul_ne_zero (by norm_num) hI
  have hd : d / (2 * I) * (2 * I) = d := (eq_div_iff hn).1 rfl
  have hs : (P - N) / (2 * I) = R - d / (2 * I) := by
    apply (div_eq_iff hn).2
    rw [sub_mul, hd, hP, hN]
    ring
  have hb : (P + N) / 2 = b + d / 2 := by rw [hP, hN]; ring
  refine ⟨hs, hb, ?_⟩
  intro h
  constructor
  · rw [hs, h, zero_div, sub_zero]
  · rw [hb, h, zero_div, add_zero]

theorem residual : Statement_residual := by
  intro a b u v f₀ f₁ g₀ g₁ x₀ x₁ y₀ y₁ hx₀ hx₁ hy₀ hy₁
  have hx : x₁ - x₀ = f₁ - f₀ := by rw [hx₁, hx₀]; ring
  have hy : y₁ - y₀ = g₁ - g₀ := by rw [hy₁, hy₀]; ring
  refine ⟨hx, hy, ?_, ?_⟩
  · rw [hx, hy]
  · rw [hx, hy, sub_eq_zero]

theorem normalization : Statement_normalization := by
  intro a b x y q ha hb hq hx hy
  have hx' := (div_eq_iff ha.ne').1 hx
  have hy' := (div_eq_iff hb.ne').1 hy
  refine ⟨(eq_div_iff ha.ne').2 ?_, ?_, ?_⟩
  · rw [hx', hy']
    ring
  · rw [hx', hy']
    constructor
    · exact fun h => mul_left_cancel₀ hq.ne' h
    · intro h
      rw [h]
  · intro z e he
    have h : q * z - y = q * (z - b) := by rw [hy']; ring
    rw [h, abs_mul, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left he hq.le

theorem rescale : Statement_rescale := by
  intro a b f g h A B x₀ y₀ x y hab hfg hA hB hAf hBf hx₀ hy₀ hx hy
  have hX : A * (1 - x₀) = f - g := by
    rw [mul_sub, mul_one, hx₀, hAf]
    ring
  have hY : B * (1 - y₀) = f - g := by
    rw [mul_sub, mul_one, hy₀, hBf]
    ring
  have nx : 1 - x₀ ≠ 0 := by
    intro bad
    rw [bad, mul_zero] at hX
    exact (sub_ne_zero.mpr hfg) hX.symm
  have ny : 1 - y₀ ≠ 0 := by
    intro bad
    rw [bad, mul_zero] at hY
    exact (sub_ne_zero.mpr hfg) hY.symm
  refine ⟨?_, nx, ny, (eq_div_iff hB.ne').2 ?_, (div_eq_div_iff nx ny).2 ?_⟩
  · intro bad
    apply hab
    linarith only [bad, hAf, hBf]
  · calc
      (y - 1) * B = B * y - B := by ring
      _ = A * (x - 1) := by rw [mul_sub, mul_one, hy, hx, hAf, hBf]; ring
  · have hU : A * (x - x₀) = h - g := by rw [mul_sub, hx, hx₀]; ring
    have hV : B * (y - y₀) = h - g := by rw [mul_sub, hy, hy₀]; ring
    apply mul_left_cancel₀ (mul_pos hA hB).ne'
    calc
      _ = (A * (x - x₀)) * (B * (1 - y₀)) := by ring
      _ = (B * (y - y₀)) * (A * (1 - x₀)) := by rw [hU, hV, hX, hY]
      _ = _ := by ring

theorem bracket : Statement_bracket := by
  intro c u x v w _ _ hu hv _ _
  refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hu]
  · linarith only [hv]
  · have hm : w * (v - u) ≤ max (w * (v - u)) ((1 - w) * (v - u)) := le_max_left _ _
    ring_nf at hm ⊢
    linarith only [hu, hm]
  · have hm : (1 - w) * (v - u) ≤ max (w * (v - u)) ((1 - w) * (v - u)) := le_max_right _ _
    ring_nf at hm ⊢
    linarith only [hv, hm]

theorem transfer : Statement_transfer := by
  intro u v a b U V A B d δ₀ δ₁ eU eV eA eB p h₀ h₁ hU hV hA hB hp
  obtain ⟨l₀, r₀⟩ := abs_le.mp h₀
  obtain ⟨l₁, r₁⟩ := abs_le.mp h₁
  obtain ⟨lU, rU⟩ := abs_le.mp hU
  obtain ⟨lV, rV⟩ := abs_le.mp hV
  obtain ⟨lA, rA⟩ := abs_le.mp hA
  obtain ⟨lB, rB⟩ := abs_le.mp hB
  have he : |p - b| ≤ δ₀ + δ₁ + eU + eV + eA := by
    apply abs_le.mpr
    constructor
    · linarith only [hp, l₀, r₁, rU, lV, lA]
    · linarith only [hp, r₀, l₁, lU, rV, rA]
  refine ⟨he, abs_le.mpr ?_⟩
  obtain ⟨hl, hr⟩ := abs_le.mp he
  constructor <;> linarith only [hl, hr, lB, rB]

end
end LeapLib.Source.electricity313
