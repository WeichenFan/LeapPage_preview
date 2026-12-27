import LeapLib.Research.Source.Generated.fluid331

namespace LeapLib.Source.fluid331
noncomputable section

theorem shear : Statement_shear := by
  intro A L η v F hA hL hη he
  constructor
  · intro hv
    refine ⟨(eq_div_iff (mul_ne_zero hv hA.ne')).2 ?_, ?_⟩
    · rw [he]
      ring
    · have h : F * v = η * A * v ^ 2 / L := by
        apply (eq_div_iff hL.ne').2
        calc
          F * v * L = F * L * v := by ring
          _ = η * A * v ^ 2 := by rw [he]; ring
      rw [h]
      exact div_pos (mul_pos (mul_pos hη hA) (sq_pos_of_ne_zero hv)) hL
  · intro hv
    have hf : F = 0 := by
      apply mul_left_cancel₀ hL.ne'
      rw [mul_comm L F, he, hv]
      ring
    refine ⟨hf, ?_⟩
    intro z _
    rw [hf, hv]
    ring

theorem slip : Statement_slip := by
  intro L H b c η x y hL hH hb hc hη hx hy
  have hp : 0 < x := by
    apply lt_of_not_ge
    intro bad
    have h := mul_nonpos_of_nonneg_of_nonpos hη.le bad
    linarith only [hx, h, hL, hb, hc]
  have hs : η * (y - x) = H - L := by rw [mul_sub, hx, hy]; ring
  have hn : y - x ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    exact (sub_pos.mpr hH).ne' hs.symm
  refine ⟨div_pos hL hp, (div_lt_iff₀ hp).2 ?_, (eq_div_iff hn).2 hs,
    (eq_div_iff hn).2 ?_, ?_⟩
  · linarith only [hx, hb, hc]
  · calc
      (b + c) * (y - x) = (η * x - L) * y - (η * y - H) * x := by rw [hx, hy]; ring
      _ = H * x - L * y := by ring
  · intro t _ _
    constructor
    · rw [hx]
      ring
    · rw [hy]
      ring

theorem sheets : Statement_sheets := by
  intro a b x y u v z τ ha hb hx hy hu hv hz
  constructor
  · apply (eq_div_iff (add_pos (mul_pos hx hb) (mul_pos hy ha)).ne').2
    calc
      τ * (x * b + y * a) = τ * x * b + τ * y * a := by ring
      _ = a * b * z := by rw [← hu, ← hv, hz]; ring
  · intro hτ
    have he : b * (a * z - τ * x) = a * y * τ := by
      calc
        b * (a * z - τ * x) = a * (b * v) := by rw [hz, ← hu]; ring
        _ = a * y * τ := by rw [hv]; ring
    have hn : a * z - τ * x ≠ 0 := by
      intro bad
      rw [bad, mul_zero] at he
      exact mul_ne_zero (mul_pos ha hy).ne' hτ he.symm
    exact ⟨hn, (eq_div_iff hn).2 he⟩

theorem loss : Statement_loss := by
  intro η A L F v hη hA hL he
  have hp : F * v = η * A * v ^ 2 / L := by
    apply (eq_div_iff hL.ne').2
    calc
      F * v * L = F * L * v := by ring
      _ = η * A * v ^ 2 := by rw [he]; ring
  refine ⟨hp, ?_, by ring, by ring⟩
  rw [hp]
  exact div_nonneg (mul_nonneg (mul_pos hη hA).le (sq_nonneg v)) hL.le

theorem viscometer : Statement_viscometer := by
  intro d c x y F G _ hf hg
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hn := sub_ne_zero.mpr h
    refine ⟨(eq_div_iff hn).2 ?_, (eq_div_iff hn).2 ?_⟩
    · rw [hf, hg]
      ring
    · rw [hf, hg]
      ring
  · intro h
    refine ⟨by rw [hf, hg, h], ?_⟩
    intro k _
    rw [hf, hg, h]
    constructor <;> ring
  · intro t _ ht
    refine ⟨d - t, sub_pos.mpr ht, ?_, ?_⟩
    · rw [hf]
      ring
    · rw [hg]
      ring

theorem kinematic : Statement_kinematic := by
  intro η ρ ν l h r s hl hlη hηh hr hrρ hρs he
  have hη := lt_of_lt_of_le hl hlη
  have hρ := lt_of_lt_of_le hr hrρ
  have hs := lt_of_lt_of_le hρ hρs
  rw [(eq_div_iff hρ.ne').2 he]
  refine ⟨div_pos hl hs, ?_, ?_, ?_⟩
  · calc
      l / s ≤ η / s := div_le_div_of_nonneg_right hlη hs.le
      _ ≤ η / ρ := div_le_div_of_nonneg_left hη.le hρ hρs
  · calc
      η / ρ ≤ η / r := div_le_div_of_nonneg_left hη.le hr hrρ
      _ ≤ h / r := div_le_div_of_nonneg_right hηh hr.le
  · intro hrs
    exact div_lt_div_of_pos_left hη hr hrs

theorem hydraulic : Statement_hydraulic := by
  intro κ η L r p q u _ hη hL _ _ hq hu
  have hd : 0 < 8 * η * L := mul_pos (mul_pos (by norm_num) hη) hL
  constructor
  · apply mul_left_cancel₀ hd.ne'
    calc
      8 * η * L * u = u * (8 * η * L) := by ring
      _ = 16 * (q * (8 * η * L)) := by rw [hu, hq]; ring
      _ = _ := by ring
  · intro e z _ hz
    apply mul_left_cancel₀ hd.ne'
    calc
      8 * η * L * (z - q) = z * (8 * η * L) - q * (8 * η * L) := by ring
      _ = q * (8 * η * L) * (4 * e + 6 * e ^ 2 + 4 * e ^ 3 + e ^ 4) := by rw [hz, hq]; ring
      _ = _ := by ring

theorem obstruction : Statement_obstruction := by
  intro q z d hq hd h₁ hz
  have he : (q - z) / q = 1 - (1 - d) ^ 4 := by
    apply (div_eq_iff hq.ne').2
    rw [hz]
    ring
  rw [he]
  refine ⟨rfl, ?_, ?_⟩
  · have h := sub_pos.mpr h₁
    calc
      0 < d * (1 + (1 - d) + (1 - d) ^ 2 + (1 - d) ^ 3) :=
        mul_pos hd (add_pos (add_pos (add_pos zero_lt_one h) (pow_pos h 2)) (pow_pos h 3))
      _ = 1 - (1 - d) ^ 4 := by ring
  · apply sub_pos.mp
    have h : 0 < (d - 2) ^ 2 + 2 := by linarith only [sq_nonneg (d - 2)]
    calc
      0 < d ^ 2 * ((d - 2) ^ 2 + 2) := mul_pos (sq_pos_of_pos hd) h
      _ = 4 * d - (1 - (1 - d) ^ 4) := by ring

theorem lengths : Statement_lengths := by
  intro a b p u z q ha hb hp hz
  have hn := (add_pos ha hb).ne'
  refine ⟨(eq_div_iff hn).2 ?_, (eq_div_iff hn).2 ?_⟩
  · calc
      q * (a + b) = a * q + b * q := by ring
      _ = p - z := by rw [← hp, ← hz]; ring
  · calc
      u * (a + b) = b * p + a * z - b * (p - u) + a * (u - z) := by ring
      _ = b * p + a * z := by rw [hp, hz]; ring

theorem branches : Statement_branches := by
  intro a b x y q R ha hab he hq hr
  have hs := add_pos ha (lt_trans ha hab)
  have hx : x * (a + b) = b * q := by
    calc
      x * (a + b) = a * x + b * x := by ring
      _ = b * q := by rw [he, hq]; ring
  refine ⟨(eq_div_iff hs.ne').2 hx, (eq_div_iff hs.ne').2 ?_, ?_, ?_, ?_⟩
  · calc
      y * (a + b) = a * y + b * y := by ring
      _ = a * q := by rw [← he, hq]; ring
  · apply lt_of_not_ge
    intro bad
    have hm := mul_le_mul_of_nonneg_right bad hs.le
    have hg := mul_lt_mul_of_pos_left hab ha
    ring_nf at hr hm hg
    linarith only [hr, hm, hg]
  · apply lt_of_not_ge
    intro bad
    have hm := mul_le_mul_of_nonneg_right bad hs.le
    have hg := sq_pos_of_pos ha
    ring_nf at hr hm hg
    linarith only [hr, hm, hg]
  · apply mul_left_cancel₀ hs.ne'
    calc
      (a + b) * (a * x) = a * (x * (a + b)) := by ring
      _ = R * (a + b) * q := by rw [hx, hr]; ring
      _ = (a + b) * (R * q) := by ring

theorem balance : Statement_balance := by
  intro a b x y q P ha hb _ _ hq hp
  have hs := add_pos ha hb
  have he : (a + b) * P - a * b * q ^ 2 = (a * x - b * y) ^ 2 := by
    rw [hq, hp]
    ring
  refine ⟨he, (div_le_iff₀ hs).2 ?_, ?_⟩
  · rw [mul_comm P]
    apply sub_nonneg.mp
    rw [he]
    exact sq_nonneg _
  · rw [eq_div_iff hs.ne', mul_comm P]
    constructor
    · intro h
      by_contra bad
      have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr bad)
      linarith only [hpos, he, h]
    · intro h
      rw [h, sub_self, show (0 : ℚ) ^ 2 = 0 by norm_num] at he
      exact sub_eq_zero.mp he

theorem reynolds : Statement_reynolds := by
  intro κ r L η ρ p q v N hκ hr hL hη _ _ hq hv hn
  have hd : 0 < 8 * η * L := mul_pos (mul_pos (by norm_num) hη) hL
  have ha := mul_pos hκ (sq_pos_of_pos hr)
  have he : v * (8 * η * L) = r ^ 2 * p := by
    apply mul_left_cancel₀ ha.ne'
    calc
      κ * r ^ 2 * (v * (8 * η * L)) = v * (κ * r ^ 2) * (8 * η * L) := by ring
      _ = κ * r ^ 2 * (r ^ 2 * p) := by rw [hv, hq]; ring
  have hk : 0 < 4 * η ^ 2 * L := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hη)) hL
  refine ⟨(eq_div_iff hd.ne').2 he, (eq_div_iff hk.ne').2 ?_, (div_eq_iff hη.ne').2 ?_⟩
  · calc
      N * (4 * η ^ 2 * L) = N * η * (4 * η * L) := by ring
      _ = ρ * r * (v * (8 * η * L)) := by rw [hn]; ring
      _ = ρ * p * r ^ 3 := by rw [he]; ring
  · calc
      2 * ρ * (2 * v) * r = 2 * (N * η) := by rw [hn]; ring
      _ = 2 * N * η := by ring

theorem regime : Statement_regime := by
  intro κ r q l ρ h u η w N hκ hr hq hl hlρ hρh hu huη hηw he
  have hρ := lt_of_lt_of_le hl hlρ
  have hη := lt_of_lt_of_le hu huη
  have hw := lt_of_lt_of_le hη hηw
  have hc := mul_pos hκ hr
  have hk : 0 < 2 * q := mul_pos (by norm_num) hq
  have hlo : 2 * q * l / (κ * r * w) ≤ N := by
    rw [he]
    calc
      _ ≤ 2 * q * ρ / (κ * r * w) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlρ hk.le) (mul_pos hc hw).le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_pos hk hρ).le (mul_pos hc hη)
        (mul_le_mul_of_nonneg_left hηw hc.le)
  have hhi : N ≤ 2 * q * h / (κ * r * u) := by
    rw [he]
    calc
      _ ≤ 2 * q * ρ / (κ * r * u) :=
        div_le_div_of_nonneg_left (mul_pos hk hρ).le (mul_pos hc hu)
          (mul_le_mul_of_nonneg_left huη hc.le)
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρh hk.le) (mul_pos hc hu).le
  refine ⟨hlo, hhi, ?_, ?_⟩
  · intro h₁
    exact lt_of_le_of_lt hhi ((div_lt_iff₀ (mul_pos hc hu)).2 h₁)
  · intro h₂
    exact lt_of_lt_of_le ((lt_div_iff₀ (mul_pos hc hw)).2 h₂) hlo

theorem pressure : Statement_pressure := by
  intro R c x y p q _ h hp hq
  have hn := sub_ne_zero.mpr h
  refine ⟨(eq_div_iff hn).2 ?_, (eq_div_iff hn).2 ?_, ?_⟩
  · rw [hp, hq]
    ring
  · rw [hp, hq]
    ring
  · intro hy
    have hx : x ≠ 0 := by
      intro bad
      apply h
      rw [hy, bad, neg_zero]
    refine ⟨?_, (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hx)).2 ?_⟩
    · rw [hp, hq, hy]
      ring
    · rw [hp, hq, hy]
      ring

theorem unknowns : Statement_unknowns := by
  intro κ p L r η s q _ _ _ hr _ _ hq
  constructor
  · calc
      q * (8 * (s ^ 4 * η) * L) = s ^ 4 * (q * (8 * η * L)) := by ring
      _ = κ * p * (s * r) ^ 4 := by rw [hq]; ring
  · intro h bad
    apply h
    apply mul_left_cancel₀ hr.ne'
    rw [mul_comm r s, bad, mul_one]

theorem sensitivity : Statement_sensitivity := by
  intro C a p b x q y η hC ha hap hpb hx hxq hqy he
  have hp := lt_of_lt_of_le ha hap
  have hb := lt_of_lt_of_le hp hpb
  have hq := lt_of_lt_of_le hx hxq
  have hy := lt_of_lt_of_le hq hqy
  have hη : 0 < η := by
    rw [(eq_div_iff hq.ne').2 he]
    exact div_pos (mul_pos hC hp) hq
  have hh : 1 / η = q / (C * p) := by
    apply (div_eq_div_iff hη.ne' (mul_pos hC hp).ne').2
    rw [one_mul, mul_comm q η, he]
  refine ⟨hη, ?_, ?_, ?_, ?_⟩
  · rw [(eq_div_iff hq.ne').2 he]
    calc
      _ ≤ C * p / y := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hap hC.le) hy.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_pos hC hp).le hq hqy
  · rw [(eq_div_iff hq.ne').2 he]
    calc
      _ ≤ C * p / x := div_le_div_of_nonneg_left (mul_pos hC hp).le hx hxq
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpb hC.le) hx.le
  · rw [hh]
    calc
      _ ≤ q / (C * b) := div_le_div_of_nonneg_right hxq (mul_pos hC hb).le
      _ ≤ _ := div_le_div_of_nonneg_left hq.le (mul_pos hC hp) (mul_le_mul_of_nonneg_left hpb hC.le)
  · rw [hh]
    calc
      _ ≤ q / (C * a) :=
        div_le_div_of_nonneg_left hq.le (mul_pos hC ha) (mul_le_mul_of_nonneg_left hap hC.le)
      _ ≤ _ := div_le_div_of_nonneg_right hqy (mul_pos hC ha).le

theorem headloss : Statement_headloss := by
  intro p L H T c k x y z _ _ hl ht hc hk _ _ hz hx hy he
  have hs := sub_pos.mpr hl
  refine ⟨(eq_div_iff hs.ne').2 ?_, (eq_div_iff hs.ne').2 ?_, ?_⟩
  · rw [hx, hy]
    ring
  · rw [hx, hy]
    ring
  · have hd : (H - T) * (p / x) + (T - L) * (p / y) = (H - L) * (c + k * T) := by
      rw [hx, hy]
      ring
    have hp := add_pos_of_nonneg_of_pos hc (mul_pos hk ht)
    rw [hd]
    apply (eq_div_iff (mul_pos hs hp).ne').2
    calc
      z * ((H - L) * (c + k * T)) = (c + k * T) * z * (H - L) := by ring
      _ = p * (H - L) := by rw [← (div_eq_iff hz.ne').1 he]

theorem compound : Statement_compound := by
  intro η e C p q z W U hη he _ hp hq h₁ h₂ hw hu
  have hz : z * (1 + e) = q := by
    apply mul_left_cancel₀ hη.ne'
    calc
      η * (z * (1 + e)) = z * (η * (1 + e)) := by ring
      _ = η * q := by rw [h₂, mul_comm η q, h₁]
  have hb : (z - q) * (1 + e) = -e * q := by
    rw [sub_mul, hz]
    ring
  refine ⟨(div_eq_div_iff hq.ne' he.ne').2 hb, ?_, ?_, ?_⟩
  · rw [hu, hw]
    apply (div_eq_div_iff (mul_pos hp hq).ne' he.ne').2
    calc
      (p * z - p * q) * (1 + e) = p * ((z - q) * (1 + e)) := by ring
      _ = -e * (p * q) := by rw [hb]; ring
  · intro h
    rw [(eq_div_iff he.ne').2 hz, div_lt_iff₀ he, mul_add, mul_one]
    linarith only [mul_pos hq h]
  · intro h
    rw [(eq_div_iff he.ne').2 hz, lt_div_iff₀ he, mul_add, mul_one]
    linarith only [mul_neg_of_pos_of_neg hq h]

theorem dilution : Statement_dilution := by
  intro m n ρ σ w φ hm hn hs hρ hσ hw hf
  have hw' : w = m / (m + n) := (eq_div_iff hs.ne').2 hw
  have hd : (φ - w) * (m + n) * (m * σ + n * ρ) = m * n * (σ - ρ) := by
    calc
      _ = φ * (m * σ + n * ρ) * (m + n) - w * (m + n) * (m * σ + n * ρ) := by ring
      _ = _ := by rw [hf, hw]; ring
  refine ⟨?_, ?_, ?_, hd, ?_⟩
  · rw [hw']
    exact div_nonneg hm hs.le
  · rw [hw', div_le_iff₀ hs, one_mul]
    linarith only [hn]
  · intro hp
    have h : w < 1 := by
      rw [hw', div_lt_iff₀ hs, one_mul]
      linarith only [hp]
    apply (div_eq_div_iff hp.ne' (sub_pos.mpr h).ne').2
    rw [mul_sub, mul_one]
    rw [mul_add] at hw
    linarith only [hw]
  · intro h₁ h₂
    constructor
    · intro h
      have he : σ - ρ = 0 := by
        apply mul_left_cancel₀ (mul_pos h₁ h₂).ne'
        rw [← hd, h, sub_self, zero_mul, zero_mul, mul_zero]
      exact (sub_eq_zero.mp he).symm
    · intro h
      have hp := add_pos (mul_pos h₁ hσ) (mul_pos h₂ hρ)
      apply sub_eq_zero.mp
      apply mul_left_cancel₀ (mul_pos hs hp).ne'
      calc
        _ = (φ - w) * (m + n) * (m * σ + n * ρ) := by ring
        _ = _ := by rw [hd, h]; ring

theorem brackets : Statement_brackets := by
  intro a b w A H ha hb hw hw' hA hH
  have hc := sub_nonneg.mpr hw'
  have hd : 0 < w * b + (1 - w) * a := by
    by_cases he : w = 0
    · rw [he, zero_mul, sub_zero, one_mul, zero_add]
      exact ha
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hw (fun h => he (Eq.symm h))) hb) (mul_nonneg hc ha.le)
  have hg : A - H = w * (1 - w) * (a - b) ^ 2 / (w * b + (1 - w) * a) := by
    apply (eq_div_iff hd.ne').2
    rw [sub_mul, hH, hA]
    ring
  refine ⟨hg, ?_, ?_⟩
  · apply sub_nonneg.mp
    rw [hg]
    exact div_nonneg (mul_nonneg (mul_nonneg hw hc) (sq_nonneg _)) hd.le
  · constructor
    · intro he
      have h : w * (1 - w) * (a - b) ^ 2 = 0 := by
        calc
          _ = (A - H) * (w * b + (1 - w) * a) := ((eq_div_iff hd.ne').1 hg).symm
          _ = 0 := by rw [he, sub_self, zero_mul]
      rw [pow_two] at h
      rcases mul_eq_zero.mp h with h₁ | h₂
      · rcases mul_eq_zero.mp h₁ with h₃ | h₄
        · exact Or.inl h₃
        · exact Or.inr (Or.inl (sub_eq_zero.mp h₄).symm)
      · rcases mul_eq_zero.mp h₂ with h₃ | h₄
        · exact Or.inr (Or.inr (sub_eq_zero.mp h₃))
        · exact Or.inr (Or.inr (sub_eq_zero.mp h₄))
    · intro h
      symm
      apply sub_eq_zero.mp
      rw [hg]
      rcases h with h₁ | h₂ | h₃
      · rw [h₁, zero_mul, zero_mul, zero_div]
      · rw [h₂, sub_self, mul_zero, zero_mul, zero_div]
      · rw [h₃, sub_self, pow_two, zero_mul, mul_zero, zero_div]

end
end LeapLib.Source.fluid331
