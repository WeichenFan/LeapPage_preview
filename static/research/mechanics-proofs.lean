import LeapLib.Research.Source.Generated.mechanics280

namespace LeapLib.Source.mechanics280
noncomputable section

theorem bar : Statement_bar := by
  intro Y A L x F hY hA hL
  constructor
  · rw [div_eq_iff hA.ne']
    constructor <;> intro he <;> rw [he] <;> ring
  · intro hx he
    rw [he]
    exact neg_lt_zero.mpr (mul_pos (div_pos (mul_pos hY hA) hL) hx)

theorem seriesbar : Statement_seriesbar := by
  intro u v x y f g hu hv hux hvy hbal
  have hfg := sub_eq_zero.mp hbal
  refine ⟨hfg, (eq_div_iff (add_pos hu hv).ne').2 ?_⟩
  calc
    f * (u + v) = f * v + g * u := by rw [hfg]; ring
    _ = u * v * (x + y) := by rw [hux, hvy]; ring

theorem parallelbar : Statement_parallelbar := by
  intro u v x F hu hv h
  have hx : x = F / (u + v) := by
    rw [eq_div_iff (add_pos hu hv).ne', h]
    ring
  refine ⟨hx, ?_, ?_⟩ <;> rw [hx] <;> ring

theorem modulus : Statement_modulus := by
  intro Y A L P x y f g _ hA _ hxy hf hg
  apply (eq_div_iff (mul_pos hA (sub_pos.mpr hxy)).ne').2
  calc
    Y * (A * (y - x)) = Y * A * y - Y * A * x := by ring
    _ = (g - f) * L := by rw [← hg, ← hf]; ring

theorem compliance : Statement_compliance := by
  intro Y A C L H u v hY hA _ _ hLH hu hv
  have huv : u < v := by
    apply lt_of_not_ge
    intro h
    have h' : v - C ≤ u - C := by linarith only [h]
    have hx := mul_le_mul_of_nonneg_left h' (mul_pos hA hY).le
    rw [hu, hv] at hx
    exact (not_le_of_gt hLH) hx
  refine ⟨huv, (eq_div_iff (mul_pos hA (sub_pos.mpr huv)).ne').2 ?_,
      (eq_div_iff (sub_pos.mpr hLH).ne').2 ?_⟩
  · rw [← hu, ← hv]
    ring
  · rw [← hu, ← hv]
    ring

theorem lateral : Statement_lateral := by
  intro S A L Y B H F x hS hA hL _ _ hH hx
  constructor
  · rw [eq_div_iff (mul_pos hS hA).ne', hx]
    ring
  · exact div_eq_div_iff hL.ne' hH.ne'

theorem volume : Statement_volume := by
  intro B V p d hB hV hp hd
  have hdneg : d < 0 := by
    apply lt_of_not_ge
    intro h
    have hn := mul_nonneg hB.le h
    linarith only [hn, hd, mul_pos hp hV]
  refine ⟨hdneg, ?_⟩
  have hprod : B * (V + d) = (B - p) * V := by rw [mul_add, hd]; ring
  constructor
  · intro h
    apply lt_of_not_ge
    intro bad
    have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) hV.le
    linarith only [hn, hprod, mul_pos hB h]
  · intro h
    apply lt_of_not_ge
    intro bad
    have hn := mul_nonpos_of_nonneg_of_nonpos hB.le bad
    linarith only [hn, hprod, mul_pos (sub_pos.mpr h) hV]

theorem energy : Statement_energy := by
  intro Y A L e x k _ _ _ hx hk
  calc
    k * x ^ 2 / 2 = (k * L) * (e ^ 2 * L) / 2 := by rw [hx]; ring
    _ = Y * e ^ 2 / 2 * (A * L) := by rw [hk]; ring

theorem work : Statement_work := by
  intro x y z f g h q hxy hyz
  have he : lineWork x y f g + lineWork y z g h + lineWork z y h q + lineWork y x q f =
      (g - q) * (z - x) / 2 := by unfold lineWork; ring
  refine ⟨he, ?_⟩
  intro hq
  change 0 < lineWork x y f g + lineWork y z g h + lineWork z y h q + lineWork y x q f
  rw [he]
  exact div_pos (mul_pos (sub_pos.mpr hq) (sub_pos.mpr (lt_trans hxy hyz))) (by norm_num)

theorem uncertain : Statement_uncertain := by
  intro A f₀ f f₁ L₀ L L₁ x₀ x x₁ hA hf₀ hfl hfh hL₀ hLl hLh hx₀ hxl hxh
  have hf := lt_of_lt_of_le hf₀ hfl
  have hL := lt_of_lt_of_le hL₀ hLl
  have hx := lt_of_lt_of_le hx₀ hxl
  have hf₁ := lt_of_lt_of_le hf hfh
  constructor
  · calc
      _ ≤ f₀ * L₀ / (A * x) := div_le_div_of_nonneg_left
        (mul_pos hf₀ hL₀).le (mul_pos hA hx) (mul_le_mul_of_nonneg_left hxh hA.le)
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hfl hLl hL₀.le hf.le) (mul_pos hA hx).le
  · calc
      _ ≤ f * L / (A * x₀) := div_le_div_of_nonneg_left
        (mul_pos hf hL).le (mul_pos hA hx₀) (mul_le_mul_of_nonneg_left hxl hA.le)
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hfh hLh hL.le hf₁.le) (mul_pos hA hx₀).le

theorem frequency : Statement_frequency := by
  intro M a d k u v _ _ had hM _ hv hu' hv'
  have hvu : v < u := by
    apply lt_of_not_ge
    intro h
    have h₁ := mul_le_mul_of_nonneg_left h hM.le
    have h₃ : (M + a) * v < (M + d) * v :=
      mul_lt_mul_of_pos_right (by linarith only [had]) hv
    linarith only [hu', hv', h₁, h₃]
  refine ⟨hvu, (eq_div_iff (sub_pos.mpr hvu).ne').2 ?_,
      (eq_div_iff (sub_pos.mpr hvu).ne').2 ?_⟩
  · calc
      M * (u - v) = (M + a) * u - (M + d) * v + (d * v - a * u) := by ring
      _ = d * v - a * u := by rw [hu', hv']; ring
  · calc
      k * (u - v) = k * u - k * v := by ring
      _ = ((M + d) * v) * u - ((M + a) * u) * v := by rw [hu', hv']
      _ = (d - a) * u * v := by ring

theorem addedmass : Statement_addedmass := by
  intro M a k u v hM ha _ hu h₁ h₂
  have hm : 0 < M + 2 * a := by linarith only [hM, ha]
  constructor
  · apply lt_of_not_ge
    intro bad
    have hn := mul_le_mul_of_nonneg_left bad hm.le
    have hs : (M + 2 * a) * (u / 2) = k - M * u / 2 := by rw [← h₁]; ring
    rw [h₂, hs] at hn
    linarith only [hn, mul_pos hM hu]
  · apply lt_of_not_ge
    intro bad
    have hn := mul_le_mul_of_nonneg_left bad hm.le
    have hs : (M + 2 * a) * u = k + a * u := by rw [← h₁]; ring
    rw [h₂, hs] at hn
    linarith only [hn, mul_pos ha hu]

theorem decay : Statement_decay := by
  intro m b k α s hm _ _ hb hk
  have hh : 4 * m ^ 2 * s = 4 * m * k - b ^ 2 := by
    rw [← hb, ← hk]
    ring
  have hm' : 0 < 4 * m ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hm)
  refine ⟨hh, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hs
    linarith only [hh, mul_pos hm' hs]
  · intro hd
    apply lt_of_not_ge
    intro bad
    linarith only [hh, hd, mul_nonpos_of_nonneg_of_nonpos hm'.le bad]
  · intro hs
    rw [hs] at hh
    linarith only [hh]
  · intro hd
    apply mul_left_cancel₀ hm'.ne'
    rw [hh, hd]
    ring

theorem envelope : Statement_envelope := by
  intro m b k α s T d _ _ _ hT hd hb hk
  constructor
  · rw [eq_div_iff hT.ne', hb, hd]
    ring
  · have hr : d / T = α := (div_eq_iff hT.ne').2 hd
    rw [hr, hk]

theorem forward : Statement_forward := by
  intro m k h x v a hm hk _ ha
  have he : oscEnergy m k (x + h * v) (v + h * a) - oscEnergy m k x v =
      h ^ 2 * (k * v ^ 2 + m * a ^ 2) / 2 := by
    unfold oscEnergy
    calc
      _ = h ^ 2 * (k * v ^ 2 + m * a ^ 2) / 2 + h * v * (m * a + k * x) := by ring
      _ = _ := by rw [ha]; ring
  refine ⟨he, ?_⟩
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg (mul_nonneg (sq_nonneg h) (add_nonneg
    (mul_nonneg hk.le (sq_nonneg v)) (mul_nonneg hm.le (sq_nonneg a)))) (by norm_num)

theorem midpoint : Statement_midpoint := by
  intro m k b h x y v w u _ _ hb hh hx hv hF
  have he : oscEnergy m k y w - oscEnergy m k x v = -(h * b * u ^ 2) := by
    calc
      _ = (m * (w - v) * (v + w) + k * (y - x) * (x + y)) / 2 := by unfold oscEnergy; ring
      _ = _ := by rw [hF, hv, hx]; ring
  refine ⟨he, ?_, ?_⟩
  · apply sub_nonpos.mp
    rw [he]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hh.le hb) (sq_nonneg u))
  · intro hz
    apply sub_eq_zero.mp
    rw [he, hz]
    ring

theorem response : Statement_response := by
  intro m b k ω F u v _ hb _ hw _ hsin hcos
  have hd : 0 < driveDen m b k (ω ^ 2) := add_pos_of_nonneg_of_pos
    (sq_nonneg _) (mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos hw))
  apply (eq_div_iff hd.ne').2
  calc
    _ = ((k - m * ω ^ 2) * u - b * ω * v) ^ 2 +
        (b * ω * u + (k - m * ω ^ 2) * v) ^ 2 := by unfold driveDen; ring
    _ = _ := by rw [hsin, hcos]; ring

theorem phase : Statement_phase := by
  intro R Z F u v hZ hF hsin hcos
  have hu : (R ^ 2 + Z ^ 2) * u = R * F := by
    calc
      _ = R * (R * u - Z * v) + Z * (Z * u + R * v) := by ring
      _ = _ := by rw [hsin, hcos]; ring
  have hv : (R ^ 2 + Z ^ 2) * v = -(Z * F) := by
    calc
      _ = R * (Z * u + R * v) - Z * (R * u - Z * v) := by ring
      _ = _ := by rw [hsin, hcos]; ring
  refine ⟨hu, hv, ?_, ?_⟩
  · apply lt_of_not_ge
    intro bad
    have hn := mul_nonneg (add_nonneg (sq_nonneg R) (sq_nonneg Z)) bad
    linarith only [hn, hv, mul_pos hZ hF]
  · intro hr
    rw [hr] at hsin hcos
    constructor
    · apply mul_left_cancel₀ hZ.ne'
      linarith only [hcos]
    · rw [eq_div_iff hZ.ne']
      linarith only [hsin]

theorem peak : Statement_peak := by
  intro m b k c s hm _ _ _ hc
  have hp : 0 < 2 * m ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hm)
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · calc
      _ = m ^ 2 * (s - c) ^ 2 + (s - c) * (2 * m ^ 2 * c - (2 * m * k - b ^ 2)) :=
          by unfold driveDen; ring
      _ = _ := by rw [hc]; ring
  · intro h
    linarith only [hc, mul_pos hp h]
  · intro h
    apply lt_of_not_ge
    intro bad
    linarith only [hc, h, mul_nonpos_of_nonneg_of_nonpos hp.le bad]
  · intro hneg hs
    have hn : 0 ≤ b ^ 2 - 2 * m * k := by
      linarith only [hc, mul_nonpos_of_nonneg_of_nonpos hp.le hneg]
    have he : driveDen m b k s - driveDen m b k 0 =
        m ^ 2 * s ^ 2 + s * (b ^ 2 - 2 * m * k) := by unfold driveDen; ring
    apply sub_pos.mp
    rw [he]
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos hs))
      (mul_nonneg hs.le hn)

theorem power : Statement_power := by
  intro R b ω F u v hb _ _ hsin hcos
  have he : -(F * ω * v) / 2 = b * ω ^ 2 * (u ^ 2 + v ^ 2) / 2 := by
    calc
      _ = ω / 2 * ((b * ω * u + R * v) * u - (R * u - b * ω * v) * v) := by
        rw [hsin, hcos]
        ring
      _ = _ := by ring
  refine ⟨he, ?_⟩
  rw [he]
  exact div_nonneg (mul_nonneg (mul_nonneg hb.le (sq_nonneg ω))
    (add_nonneg (sq_nonneg u) (sq_nonneg v))) (by norm_num)

theorem heldout : Statement_heldout := by
  intro Y A B L H F x y r hY _ hB _ _ hx hr
  apply mul_left_cancel₀ hY.ne'
  calc
    _ = L * (Y * B * (r + y)) - Y * (B * L * y) := by ring
    _ = L * (F * H) - Y * (B * L * y) := by
      have he : (r + y) * (Y * B) = F * H := by
        apply (eq_div_iff (mul_pos hY hB).ne').mp
        rw [hr]
        ring
      rw [mul_comm (Y * B) (r + y), he]
    _ = (Y * A * x) * H - Y * (B * L * y) := by rw [hx]; ring
    _ = _ := by ring

theorem decision : Statement_decision := by
  intro r u t hu ht
  constructor
  · constructor
    · intro hp
      have h₁ := (abs_le.mp (hp u (le_of_eq (abs_of_nonneg hu)))).2
      have h₂ := (abs_le.mp (hp (-u) (le_of_eq ((abs_neg u).trans (abs_of_nonneg hu))))).1
      have hh : |r| ≤ t - u := by
        apply abs_le.mpr
        constructor <;> linarith only [h₁, h₂]
      linarith only [hh]
    · intro h e he
      obtain ⟨hr₁, hr₂⟩ := abs_le.mp (show |r| ≤ t - u by linarith only [h])
      obtain ⟨he₁, he₂⟩ := abs_le.mp he
      apply abs_le.mpr
      constructor <;> linarith only [hr₁, hr₂, he₁, he₂]
  · constructor
    · intro hf
      apply lt_of_not_ge
      intro bad
      obtain ⟨hr₁, hr₂⟩ := abs_le.mp bad
      by_cases high : u < r
      · have h := hf (-u) (le_of_eq ((abs_neg u).trans (abs_of_nonneg hu)))
        rw [abs_of_nonneg (show 0 ≤ r + -u by linarith only [high])] at h
        linarith only [hr₂, h]
      by_cases low : r < -u
      · have h := hf u (le_of_eq (abs_of_nonneg hu))
        rw [abs_of_nonpos (show r + u ≤ 0 by linarith only [low])] at h
        linarith only [hr₁, h]
      have hn : |-r| ≤ u := by
        rw [abs_neg, abs_le]
        exact ⟨le_of_not_gt low, le_of_not_gt high⟩
      have h := hf (-r) hn
      rw [add_neg_cancel, abs_zero] at h
      exact (not_lt_of_ge ht) h
    · intro h e he
      apply lt_of_not_ge
      intro bad
      obtain ⟨he₁, he₂⟩ := abs_le.mp he
      obtain ⟨hs₁, hs₂⟩ := abs_le.mp bad
      have hr : |r| ≤ t + u := by
        apply abs_le.mpr
        constructor <;> linarith only [he₁, he₂, hs₁, hs₂]
      exact (not_lt_of_ge hr) h

end
end LeapLib.Source.mechanics280
