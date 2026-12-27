import LeapLib.Research.Source.Generated.friction357

namespace LeapLib.Source.friction357
noncomputable section

theorem stick : Statement_stick := by
  intro T μ N _ _
  constructor
  · constructor
    · intro hcase
      obtain ⟨f, h, hb⟩ := hcase
      have hf : f = -T := by linarith only [h]
      rw [hf, abs_neg] at hb
      exact hb
    · intro h
      exact ⟨-T, by ring, by rw [abs_neg]; exact h⟩
  · intro f h
    have hf : f = -T := by linarith only [h]
    exact ⟨hf, by rw [hf, abs_neg]; exact fun hb => hb⟩

theorem incline : Statement_incline := by
  intro g a b μ hg _ _ _ ha hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_of_not_gt fun h => (not_le_of_gt (mul_lt_mul_of_pos_left h hg)) ha
  · exact le_of_not_gt fun h => (not_le_of_gt (mul_lt_mul_of_pos_left h hg)) hb
  · intro h
    exact lt_of_not_ge fun he => (not_le_of_gt h) (mul_le_mul_of_nonneg_left he hg.le)
  · exact ⟨fun h => mul_left_cancel₀ hg.ne' h, fun h => by rw [h]⟩

theorem slide : Statement_slide := by
  intro g s c v μ a hg _ hc _ hv hμ ha
  refine ⟨(eq_div_iff (mul_pos hg hc).ne').2 ?_, ?_, ?_⟩
  · rw [ha]
    ring
  · rw [ha, div_lt_iff₀ hc]
    constructor
    · intro h
      exact lt_of_not_ge fun he => (not_le_of_gt h) (mul_nonneg hg.le (sub_nonneg.mpr he))
    · intro h
      exact mul_neg_of_pos_of_neg hg (sub_neg.mpr h)
  · have he : -μ * g * c * v = -(μ * g * c * v) := by ring
    rw [he]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg hμ hg.le) hc.le) hv.le)

theorem push : Statement_push := by
  intro m a N D μ s v T U _ _ hD hμ hs hv ht hu
  have hd : U - T = s * μ * D := by rw [ht, hu]; ring
  have hp : U * v - T * v = μ * D * (s * v) := by rw [← sub_mul, hd]; ring
  refine ⟨hd, ?_, hp, ?_⟩
  · calc
      s * (U - T) = s ^ 2 * μ * D := by rw [hd]; ring
      _ = μ * D := by rw [hs]; ring
  · rw [hp]
    exact mul_nonneg (mul_nonneg hμ hD) hv.le

theorem twoload : Statement_twoload := by
  intro N M F G μ b hN _ hne _ hf hg
  have hd := sub_ne_zero.mpr hne
  refine ⟨(eq_div_iff hd).2 ?_, (eq_div_iff hd).2 ?_, ?_, ?_⟩
  · rw [hf, hg]
    ring
  · rw [hf, hg]
    ring
  · have hc : b / N * N = b := (eq_div_iff hN.ne').1 rfl
    rw [sub_eq_iff_eq_add, div_eq_iff hN.ne', add_mul, hc, hf]
    ring
  · intro p q
    have hc : (q - p) / (M - N) * (M - N) = q - p := (eq_div_iff hd).1 rfl
    rw [sub_eq_iff_eq_add, div_eq_iff hd, add_mul ((q - p) / (M - N)) μ, hc, hf, hg]
    ring

theorem flip : Statement_flip := by
  intro N μ b d x y hN _ hx hy
  have hd : 0 < 2 * N := mul_pos (by norm_num) hN
  have hc : d / (2 * N) * (2 * N) = d := (eq_div_iff hd.ne').1 rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, hy]
    ring
  · rw [hx, hy]
    ring
  · rw [sub_eq_iff_eq_add, div_eq_iff hd.ne', add_mul, hc, hx, hy]
    ring

theorem ratio : Statement_ratio := by
  intro N M F G r s hN hM hr hs
  have hnm := add_pos hN hM
  have hd : 0 < 2 * (N + M) := mul_pos (by norm_num) hnm
  have hc : (F + G) / (N + M) * (N + M) = F + G := (eq_div_iff hnm.ne').1 rfl
  have hx : (r + s) / 2 - (F + G) / (N + M) = (M - N) * (r - s) / (2 * (N + M)) := by
    apply (eq_div_iff hd.ne').2
    calc
      ((r + s) / 2 - (F + G) / (N + M)) * (2 * (N + M)) =
          (r + s) * (N + M) - 2 * ((F + G) / (N + M) * (N + M)) := by ring
      _ = (M - N) * (r - s) := by rw [hc, ← hr, ← hs]; ring
  refine ⟨hx, ?_⟩
  constructor
  · intro he
    have hh := (eq_div_iff hd.ne').1 hx
    rw [he, sub_self, zero_mul] at hh
    rcases mul_eq_zero.mp hh.symm with h | h
    · exact Or.inl (sub_eq_zero.mp h).symm
    · exact Or.inr (sub_eq_zero.mp h)
  · intro he
    apply sub_eq_zero.mp
    rw [hx]
    rcases he with h | h
    · rw [h, sub_self, zero_mul, zero_div]
    · rw [h, sub_self, mul_zero, zero_div]

theorem interval : Statement_interval := by
  intro l h L H μ hl hlh hL hLH
  have hH := lt_of_lt_of_le hL hLH
  constructor
  · intro hh
    obtain ⟨hμ, F, N, hlo, hhi, hn, hn', hf⟩ := hh
    rw [hf] at hlo hhi
    exact ⟨(div_le_iff₀ hH).2 (hlo.trans (mul_le_mul_of_nonneg_left hn' hμ.le)),
      (le_div_iff₀ hL).2 ((mul_le_mul_of_nonneg_left hn hμ.le).trans hhi)⟩
  · intro hh
    obtain ⟨hlo, hhi⟩ := hh
    have hμ := lt_of_lt_of_le (div_pos hl hH) hlo
    by_cases hcase : l ≤ μ * L
    · exact ⟨hμ, μ * L, L, hcase, (le_div_iff₀ hL).1 hhi, le_rfl, hLH, rfl⟩
    · have h1 : L ≤ l / μ := by
        rw [le_div_iff₀ hμ, mul_comm]
        exact (lt_of_not_ge hcase).le
      have h2 : l / μ ≤ H := by rw [div_le_iff₀ hμ, mul_comm]; exact (div_le_iff₀ hH).1 hlo
      have h3 : l = μ * (l / μ) := by rw [mul_comm]; symm; exact (eq_div_iff hμ.ne').1 rfl
      exact ⟨hμ, l, l / μ, le_rfl, hlh, h1, h2, h3⟩

theorem lost : Statement_lost := by
  intro g N μ b X Y hg hN _ hx hy
  have hX : 0 < X := by rw [hx]; exact mul_pos hg hN
  have hc : b / X * X = b := (eq_div_iff hX.ne').1 rfl
  refine ⟨(div_eq_iff hX.ne').2 ?_, ?_, ?_⟩
  · rw [hx, hy]
    ring
  · rw [sub_eq_iff_eq_add, div_eq_iff hX.ne', add_mul, hc, hx, hy]
    ring
  · intro a G _ hG
    refine ⟨X / G, Y - G * (a * (X / G)), div_pos hX hG, ?_, by ring⟩
    rw [mul_comm]
    symm
    exact (eq_div_iff hG.ne').1 rfl

theorem projection : Statement_projection := by
  intro m B v j k _ hB hj hk
  obtain ⟨hjlo, hjhi⟩ := abs_le.mp hj
  have hbox : -B ≤ B := by linarith only [hB]
  have hfeas : |k| ≤ B := by
    rw [hk]
    exact abs_le.mpr ⟨le_max_left _ _, max_le hbox (min_le_left _ _)⟩
  have hprod : 0 ≤ (m * v + k) * (j - k) := by
    by_cases hlo : -m * v ≤ -B
    · rw [min_eq_right (hlo.trans hbox), max_eq_left hlo] at hk
      rw [hk]
      rw [neg_mul] at hlo
      exact mul_nonneg (by linarith only [hlo]) (sub_nonneg.mpr hjlo)
    · by_cases hhi : B ≤ -m * v
      · rw [min_eq_left hhi, max_eq_right hbox] at hk
        rw [hk]
        rw [neg_mul] at hhi
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hhi]) (sub_nonpos.mpr hjhi)
      · rw [min_eq_right (lt_of_not_ge hhi).le, max_eq_right (lt_of_not_ge hlo).le] at hk
        rw [hk]
        have hz : m * v + -m * v = 0 := by ring
        rw [hz, zero_mul] <;> exact le_rfl
  have hgap : (j - k) ^ 2 ≤ (m * v + j) ^ 2 - (m * v + k) ^ 2 := by
    have he : (m * v + j) ^ 2 - (m * v + k) ^ 2 - (j - k) ^ 2 =
        2 * ((m * v + k) * (j - k)) := by ring
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (by norm_num) hprod
  refine ⟨hfeas, hgap, sub_nonneg.mp ((sq_nonneg (j - k)).trans hgap), ?_⟩
  constructor
  · intro he
    by_contra bad
    rw [he, sub_self] at hgap
    exact (not_le_of_gt (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))) hgap
  · intro he
    rw [he]

theorem stopping : Statement_stopping := by
  intro m N μ u a T d _ hN hμ _ ha hma ht hd
  have hp := mul_pos hμ hN
  have hw : μ * N * d = m * u ^ 2 / 2 := by
    calc
      μ * N * d = m * (2 * a * d) / 2 := by rw [← hma]; ring
      _ = m * u ^ 2 / 2 := by rw [hd]
  refine ⟨(eq_div_iff hp.ne').2 ?_, (eq_div_iff (mul_pos (mul_pos (by norm_num) hμ) hN).ne').2 ?_,
    ?_, ?_⟩
  · calc
      T * (μ * N) = m * (a * T) := by rw [← hma]; ring
      _ = m * u := by rw [ht]
  · calc
      d * (2 * μ * N) = 2 * (μ * N * d) := by ring
      _ = m * u ^ 2 := by rw [hw]; ring
  · rw [neg_mul, hw]
  · intro t _ hte
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hte ha.le).trans ht.le)

theorem substep : Statement_substep := by
  intro u a h w v hu ha hh hw hv
  have hp := mul_pos ha hh
  have gap : w ^ 2 - u ^ 2 = a * h * (a * h - 2 * u) := by rw [hw]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hw, sub_neg]
  · rw [← sub_pos, gap]
    constructor
    · intro hpos
      exact lt_of_not_ge fun he =>
        (not_le_of_gt hpos) (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr he))
    · intro hlt
      exact mul_pos hp (sub_pos.mpr hlt)
  · rw [hv]
    exact le_max_left _ _
  · rw [hv, hw]
    exact max_le hu.le (sub_le_self _ hp.le)
  · rw [hv, hw]
    constructor
    · intro he
      exact sub_nonpos.mp ((le_max_right 0 (u - a * h)).trans he.le)
    · intro he
      exact max_eq_left (sub_nonpos.mpr he)

theorem contactstep : Statement_contactstep := by
  intro u a h t d hu ha _ hstop ht hd
  have hden : 0 < 2 * a := mul_pos (by norm_num) ha
  have hta := (eq_div_iff ha.ne').1 ht
  have hx : d * (2 * a) = u ^ 2 := by
    calc
      d * (2 * a) = 2 * u * (t * a) - (t * a) ^ 2 := by rw [hd]; ring
      _ = u ^ 2 := by rw [hta]; ring
  refine ⟨?_, ?_, (eq_div_iff hden.ne').2 hx, ?_, (eq_div_iff hden.ne').2 ?_⟩
  · rw [ht]
    exact div_pos hu ha
  · rw [ht, div_le_iff₀ ha, mul_comm]
    exact hstop
  · rw [max_eq_left (sub_nonpos.mpr hstop), zero_mul, zero_sub]
  · rw [sub_mul, hx]
    ring

theorem disks : Statement_disks := by
  intro m g s c k μ a F hm hg hs _ _ hk _ hma hf
  have hd : 0 < 1 + k := add_pos (by norm_num) hk
  have hp := mul_pos hm hg
  have ha : a * (1 + k) = g * s := by
    apply mul_left_cancel₀ hm.ne'
    calc
      m * (a * (1 + k)) = m * a + k * m * a := by ring
      _ = m * (g * s) := by rw [← hf, hma]; ring
  have ht : F * (1 + k) = k * m * g * s := by
    calc
      F * (1 + k) = k * m * (a * (1 + k)) := by rw [hf]; ring
      _ = k * m * g * s := by rw [ha]; ring
  have he := (eq_div_iff hd.ne').2 ht
  refine ⟨(eq_div_iff hd.ne').2 ha, he, ?_, ?_⟩
  · rw [he]
    exact div_nonneg (mul_nonneg (mul_pos (mul_pos hk hm) hg).le hs) hd.le
  · rw [he, div_le_iff₀ hd]
    have h1 : k * m * g * s = m * g * (k * s) := by ring
    have h2 : μ * m * g * c * (1 + k) = m * g * (μ * c * (1 + k)) := by ring
    rw [h1, h2]
    exact ⟨fun h => le_of_not_gt fun bad => (not_le_of_gt (mul_lt_mul_of_pos_left bad hp)) h,
      fun h => mul_le_mul_of_nonneg_left h hp.le⟩

theorem rollenergy : Statement_rollenergy := by
  intro m g h r k v ω hm hg hh _ hk hv he
  have hd : 0 < 1 + k := add_pos (by norm_num) hk
  have hp : 0 < 2 * m * g * h := mul_pos (mul_pos (mul_pos (by norm_num) hm) hg) hh
  have ht : k * m * r ^ 2 * ω ^ 2 = k * m * v ^ 2 := by rw [hv]; ring
  rw [ht] at he
  refine ⟨(eq_div_iff hd.ne').2 ?_, (div_eq_div_iff hp.ne' hd.ne').2 ?_, by ring⟩
  · apply mul_left_cancel₀ hm.ne'
    calc
      m * (v ^ 2 * (1 + k)) = m * v ^ 2 + k * m * v ^ 2 := by ring
      _ = m * (2 * g * h) := by rw [← he]; ring
  · rw [ht, he]
    ring

theorem inertia : Statement_inertia := by
  intro D a b k _ ha hab hk he
  have hd : D / a = 1 + k := (div_eq_iff ha.ne').2 he
  have hq : D / (a + b) * (a + b) = D := (eq_div_iff hab.ne').1 rfl
  have hx : D / (a + b) - 1 - k = -((1 + k) * b) / (a + b) := by
    apply (eq_div_iff hab.ne').2
    rw [sub_mul, sub_mul, hq, he]
    ring
  refine ⟨?_, hx, ?_⟩
  · rw [hd]
    ring
  · intro hb
    apply sub_neg.mp
    rw [hx]
    have hpos := mul_pos (add_pos (show (0 : ℚ) < 1 by norm_num) hk) hb
    rw [div_lt_iff₀ hab, zero_mul]
    linarith only [hpos]

theorem rotations : Statement_rotations := by
  intro r v ω F τ _ hv ht
  have hp : F * v + τ * ω = 0 := by
    calc
      F * v + τ * ω = F * (v + r * ω) := by rw [ht]; ring
      _ = 0 := by rw [hv, mul_zero]
  exact ⟨by rw [neg_mul]; linarith only [hv], by linarith only [hv], hp, by linarith only [hp]⟩

theorem relative : Statement_relative := by
  intro m I r v ω u z J hm hI _ hu hw hr
  have hd := add_pos_of_pos_of_nonneg hI (mul_nonneg hm.le (sq_nonneg r))
  have hinv : I * z - m * r * u = I * ω - m * r * v := by
    apply sub_eq_zero.mp
    calc
      I * z - m * r * u - (I * ω - m * r * v) = I * (z - ω) - r * (m * (u - v)) := by ring
      _ = 0 := by rw [hu, hw, sub_self]
  have hz : z * (I + m * r ^ 2) = I * ω - m * r * v := by
    calc
      z * (I + m * r ^ 2) = (I * z - m * r * u) + m * r * (u + r * z) := by ring
      _ = I * ω - m * r * v := by rw [hr, hinv, mul_zero, add_zero]
  have hv : u * (I + m * r ^ 2) = m * r ^ 2 * v - r * I * ω := by
    calc
      u * (I + m * r ^ 2) = (u + r * z) * (I + m * r ^ 2) - r * (z * (I + m * r ^ 2)) := by ring
      _ = m * r ^ 2 * v - r * I * ω := by rw [hr, hz]; ring
  refine ⟨hinv, (eq_div_iff hd.ne').2 ?_, (eq_div_iff hd.ne').2 hv, (eq_div_iff hd.ne').2 hz⟩
  calc
    J * (I + m * r ^ 2) = m * (u * (I + m * r ^ 2) - v * (I + m * r ^ 2)) := by rw [← hu]; ring
    _ = -(m * I * (v + r * ω)) := by rw [hv]; ring

theorem thermalwork : Statement_thermalwork := by
  intro m I r v ω u z J D hm hI _ hu hw hr he
  have hd := add_pos_of_pos_of_nonneg hI (mul_nonneg hm.le (sq_nonneg r))
  have hp : 0 < 2 * (I + m * r ^ 2) := mul_pos (by norm_num) hd
  have hj : J * (I + m * r ^ 2) = -(m * I * (v + r * ω)) := by
    calc
      J * (I + m * r ^ 2) = I * (m * (u - v)) + m * r * (r * J) := by rw [hu]; ring
      _ = m * I * ((u + r * z) - (v + r * ω)) := by rw [← hw]; ring
      _ = -(m * I * (v + r * ω)) := by rw [hr]; ring
  have hwork : D = -(J * (v + r * ω)) / 2 := by
    calc
      D = -(m * (u - v) * (u + v) + I * (z - ω) * (z + ω)) / 2 := by rw [he]; ring
      _ = -(J * ((u + r * z) + (v + r * ω))) / 2 := by rw [hu, hw]; ring
      _ = -(J * (v + r * ω)) / 2 := by rw [hr, zero_add]
  have hfrac : D = m * I * (v + r * ω) ^ 2 / (2 * (I + m * r ^ 2)) := by
    apply (eq_div_iff hp.ne').2
    calc
      D * (2 * (I + m * r ^ 2)) = -(J * (I + m * r ^ 2)) * (v + r * ω) := by rw [hwork]; ring
      _ = m * I * (v + r * ω) ^ 2 := by rw [hj]; ring
  refine ⟨hwork, hfrac, ?_, ?_⟩
  · rw [hfrac]
    exact div_nonneg (mul_nonneg (mul_pos hm hI).le (sq_nonneg _)) hp.le
  · constructor
    · intro hz
      by_contra bad
      have hpos := div_pos (mul_pos (mul_pos hm hI) (sq_pos_of_ne_zero bad)) hp
      exact hpos.ne' (hfrac.symm.trans hz)
    · intro hz
      rw [hwork, hz, mul_zero, neg_zero, zero_div]

theorem sampling : Statement_sampling := by
  intro n m a b F G R T hn hm ha hb _ _ hr ht
  have hd := mul_pos (add_pos hn hm) (add_pos (mul_pos hn ha) (mul_pos hm hb))
  refine ⟨(eq_div_iff hd.ne').2 ?_, ?_⟩
  · calc
      (R - T) * ((n + m) * (n * a + m * b)) =
          R * (n + m) * (n * a + m * b) - T * (n * a + m * b) * (n + m) := by ring
      _ = n * m * (b - a) * (F - G) := by rw [hr, ht]; ring
  · intro u v _ _
    rw [ht]
    ring

end
end LeapLib.Source.friction357
