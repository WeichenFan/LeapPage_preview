import LeapLib.Research.Source.Generated.uncertainty342

namespace LeapLib.Source.uncertainty342
noncomputable section

theorem signed : Statement_signed := by
  intro f g p m S R hS hR hs hr
  obtain ⟨s₁, s₂⟩ := abs_le.mp hs
  obtain ⟨r₁, r₂⟩ := abs_le.mp hr
  refine ⟨by ring, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith only [s₂, r₁]
  · linarith only [s₁, r₂]
  · intro e
    constructor
    · intro he
      obtain ⟨l, h⟩ := abs_le.mp he
      by_cases ha : p - m - e ≤ S
      · by_cases hb : -S ≤ p - m - e
        · refine ⟨p - m - e, 0, abs_le.mpr ⟨hb, ha⟩, ?_, by ring⟩
          rw [abs_zero]
          exact hR
        · refine ⟨-S, -S - (p - m - e), ?_, abs_le.mpr ⟨?_, ?_⟩, by ring⟩
          · rw [abs_neg, abs_of_nonneg hS]
          · linarith only [lt_of_not_ge hb, hR]
          · linarith only [h]
      · refine ⟨S, S - (p - m - e), ?_, abs_le.mpr ⟨?_, ?_⟩, by ring⟩
        · rw [abs_of_nonneg hS]
        · linarith only [l]
        · linarith only [lt_of_not_ge ha, hR]
    · rintro ⟨s, r, hu, hv, he⟩
      obtain ⟨u₁, u₂⟩ := abs_le.mp hu
      obtain ⟨v₁, v₂⟩ := abs_le.mp hv
      exact abs_le.mpr ⟨by linarith only [he, u₂, v₁], by linarith only [he, u₁, v₂]⟩

theorem passes : Statement_passes := by
  intro a b t hab ht
  have hp : (∃ z : ℚ, a ≤ z ∧ z ≤ b ∧ |z| ≤ t) ↔ a ≤ t ∧ -t ≤ b := by
    constructor
    · rintro ⟨z, ha, hb, hz⟩
      obtain ⟨l, h⟩ := abs_le.mp hz
      exact ⟨le_trans ha h, le_trans l hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨max a (-t), le_max_left _ _, max_le hab hb,
        abs_le.mpr ⟨le_max_right _ _, max_le ha (by linarith only [ht])⟩⟩
  have hall : (∀ z : ℚ, a ≤ z → z ≤ b → |z| ≤ t) ↔ -t ≤ a ∧ b ≤ t := by
    constructor
    · intro h
      exact ⟨(abs_le.mp (h a le_rfl hab)).1, (abs_le.mp (h b hab le_rfl)).2⟩
    · rintro ⟨l, h⟩ z ha hb
      exact abs_le.mpr ⟨le_trans l ha, le_trans hb h⟩
  refine ⟨hall, ?_, hp, ?_⟩
  · constructor
    · intro h
      by_cases hl : b < -t
      · exact Or.inl hl
      · right
        apply lt_of_not_ge
        intro hu
        obtain ⟨z, ha, hb, hz⟩ := hp.mpr ⟨hu, le_of_not_gt hl⟩
        exact (not_le_of_gt (h z ha hb)) hz
    · intro h z ha hb
      apply lt_of_not_ge
      intro hz
      obtain ⟨l, u⟩ := abs_le.mp hz
      rcases h with h₁ | h₂
      · linarith only [h₁, hb, l]
      · linarith only [h₂, ha, u]
  · constructor
    · rintro ⟨z, ha, hb, hz⟩
      by_cases hl : a < -t
      · exact Or.inl hl
      · right
        apply lt_of_not_ge
        intro hu
        exact (not_le_of_gt hz) (hall.mpr ⟨le_of_not_gt hl, hu⟩ z ha hb)
    · intro h
      rcases h with h₁ | h₂
      · refine ⟨a, le_rfl, hab, lt_of_not_ge ?_⟩
        intro h
        exact (not_le_of_gt h₁) (abs_le.mp h).1
      · refine ⟨b, hab, le_rfl, lt_of_not_ge ?_⟩
        intro h
        exact (not_le_of_gt h₂) (abs_le.mp h).2

theorem threshold : Statement_threshold := by
  intro a b c d t hab hcd
  refine ⟨⟨fun h => h a le_rfl hab, fun h _ hx _ => le_trans h hx⟩,
    ⟨fun h => h b hab le_rfl, fun h _ _ hx => lt_of_le_of_lt hx h⟩, ?_⟩
  constructor
  · intro h
    by_cases ha : t ≤ a
    · refine Or.inl ⟨ha, lt_of_not_ge ?_⟩
      intro hd
      exact h a d le_rfl hab hcd le_rfl ⟨fun _ => hd, fun _ => ha⟩
    · have hc : t ≤ c := by
        apply le_of_not_gt
        intro hc
        exact h a c le_rfl hab le_rfl hcd
          ⟨fun x => False.elim (ha x), fun y => False.elim ((not_le_of_gt hc) y)⟩
      refine Or.inr ⟨lt_of_not_ge ?_, hc⟩
      intro hb
      exact h b c hab le_rfl le_rfl hcd ⟨fun _ => hc, fun _ => hb⟩
  · intro h x y ha hb hc hd he
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (not_le_of_gt (lt_of_le_of_lt hd h₂)) (he.mp (le_trans h₁ ha))
    · exact (not_le_of_gt (lt_of_le_of_lt hb h₁)) (he.mpr (le_trans h₂ hc))

theorem sparse : Statement_sparse := by
  intro a b D h
  let k := 4 * D / (b - a) ^ 2
  have hk : k * (b - a) ^ 2 = 4 * D := (eq_div_iff (sq_pos_of_pos (sub_pos.mpr h)).ne').1 rfl
  refine ⟨k, ?_, ?_⟩
  · intro x hx
    apply ite_eq_right
    intro ha
    rcases hx with h₁ | h₂
    · exact (not_le_of_gt ha.1) h₁
    · exact (not_le_of_gt ha.2) h₂
  · rw [ite_eq_left (show a < (a + b) / 2 ∧ (a + b) / 2 < b from
      ⟨by linarith only [h], by linarith only [h]⟩)]
    calc
      _ = k * (b - a) ^ 2 / 4 := by ring
      _ = D := by rw [hk]; ring

theorem lipschitz : Statement_lipschitz := by
  intro A B h L t f _ _ hc _ _ ha hb
  obtain ⟨a₁, a₂⟩ := abs_le.mp ha
  obtain ⟨b₁, b₂⟩ := abs_le.mp hb
  rw [mul_sub] at b₁ b₂
  have hlo : (A + B - L * h) / 2 ≤ f := by linarith only [a₁, b₁]
  have hhi : f ≤ (A + B + L * h) / 2 := by linarith only [a₂, b₂]
  refine ⟨hlo, hhi, ?_, ?_⟩
  · rcases le_total 0 f with he | he
    · rw [abs_of_nonneg he]
      linarith only [hhi, le_abs_self (A + B)]
    · rw [abs_of_nonpos he]
      linarith only [hlo, neg_le_abs (A + B)]
  · intro hl
    obtain ⟨c₁, c₂⟩ := abs_le.mp hc
    have hd : 0 < 2 * L := mul_pos (by norm_num) hl
    let x := (B - A + L * h) / (2 * L)
    have hx : x * (2 * L) = B - A + L * h := (eq_div_iff hd.ne').1 rfl
    have hp : 0 ≤ x := div_nonneg (show 0 ≤ B - A + L * h by linarith only [c₁]) hd.le
    have hq : x ≤ h := by
      apply (div_le_iff₀ hd).2
      ring_nf at c₂ ⊢
      linarith only [c₂]
    refine ⟨x, hp, hq, ?_, ?_, ?_, ?_⟩ <;> ring_nf at hx ⊢ <;> linarith only [hx]

theorem sensor : Statement_sensor := by
  intro x y c a b M N B _ ha hb
  obtain ⟨a₁, a₂⟩ := abs_le.mp ha
  obtain ⟨b₁, b₂⟩ := abs_le.mp hb
  refine ⟨by ring, abs_le.mpr ⟨?_, ?_⟩, by ring, ?_⟩
  · linarith only [a₂, b₁]
  · linarith only [a₁, b₂]
  · intro u v hu hv
    obtain ⟨u₁, u₂⟩ := abs_le.mp hu
    obtain ⟨v₁, v₂⟩ := abs_le.mp hv
    exact abs_le.mpr ⟨by linarith only [a₂, b₁, u₂, v₁], by linarith only [a₁, b₂, u₁, v₂]⟩

theorem covariant : Statement_covariant := by
  intro u v ρ W hu hv hl hh hw
  have hd : 0 ≤ 2 * u * v := mul_nonneg (mul_nonneg (by norm_num) hu) hv
  have he : W = (u - v) ^ 2 + 2 * u * v * (1 - ρ) := by rw [hw]; ring
  have hlo : (u - v) ^ 2 ≤ W := by
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg hd (sub_nonneg.mpr hh))
  refine ⟨he, le_trans (sq_nonneg _) hlo, hlo, ?_, ?_⟩
  · apply sub_nonneg.mp
    have h : (u + v) ^ 2 - W = 2 * u * v * (1 + ρ) := by rw [hw]; ring
    rw [h]
    exact mul_nonneg hd (by linarith only [hl])
  · intro hr ha hb
    rw [hw]
    exact sub_lt_self _ (mul_pos (mul_pos (mul_pos (by norm_num) hr) ha) hb)

theorem meanerror : Statement_meanerror := by
  intro n v ρ W hn hv _ hρ hp hw
  have h : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have he : W * n = (1 + (n - 1) * ρ) * v := by
    apply mul_left_cancel₀ h.ne'
    calc
      n * (W * n) = W * n ^ 2 := by ring
      _ = _ := by rw [hw]; ring
  have hi : W = ρ * v + (1 - ρ) * v / n := by
    have h₁ : W - ρ * v = (1 - ρ) * v / n := by
      apply (eq_div_iff h.ne').2
      rw [sub_mul, he]
      ring
    linarith only [h₁]
  have hg := sub_nonneg.mpr hρ
  refine ⟨hi, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(eq_div_iff h.ne').2 he]
    exact div_nonneg (mul_nonneg hp hv) h.le
  · rw [hi]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hg hv) h.le)
  · rw [(eq_div_iff h.ne').2 he, div_le_iff₀ h]
    apply sub_nonneg.mp
    have hd : v * n - (1 + (n - 1) * ρ) * v = (n - 1) * (1 - ρ) * v := by ring
    rw [hd]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) hg) hv
  · intro hr
    rw [hi, hr, zero_mul, sub_zero, one_mul, zero_add]
  · intro hr
    rw [hi, hr, one_mul, sub_self, zero_mul, zero_div, add_zero]

theorem unknown : Statement_unknown := by
  intro u hu
  refine ⟨by ring, by ring, by ring, by ring, ?_, ?_⟩
  · have hn : ¬ 2 * u < u := by linarith only [hu]
    rw [abs_neg, abs_of_pos hu, ite_eq_right hn, add_zero]
  · have ha : -3 * u < 0 := by linarith only [hu]
    have hb : 0 < 3 * u := by linarith only [hu]
    have hc : 2 * u < -(-3 * u) := by linarith only [hu]
    have hd : 2 * u < 3 * u := by linarith only [hu]
    have he : ¬ 2 * u < 0 := by linarith only [hu]
    simp only [abs_of_neg ha, abs_zero, abs_of_pos hb, ite_eq_left hc, ite_eq_left hd, ite_eq_right he]
    norm_num

theorem scales : Statement_scales := by
  intro x y a b B ha _
  have he : (a * x + b) - (a * y + b) = a * (x - y) := by ring
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [he, abs_mul]
    constructor
    · intro h
      apply le_of_not_gt
      intro bad
      exact (not_le_of_gt (mul_lt_mul_of_pos_left bad (abs_pos.mpr ha))) h
    · intro h
      exact mul_le_mul_of_nonneg_left h (abs_nonneg a)
  · intro h
    refine ⟨-(a * y), by ring, ?_⟩
    rw [show a * x + -(a * y) = a * (x - y) by ring]
    exact mul_ne_zero ha (sub_ne_zero.mpr h)
  · intro d _
    rw [show a * y + (d - a * y) = d by ring]
    ring

theorem paired : Statement_paired := by
  intro a b l h hl
  have he : ∀ x : ℚ, (b - x) ^ 2 - (a - x) ^ 2 = (b - a) * (a + b - 2 * x) := by
    intro x
    ring
  constructor
  · intro hp
    rcases lt_trichotomy a b with ha | ha | ha
    · refine Or.inl ⟨ha, lt_of_not_ge ?_⟩
      intro bad
      have hg := sub_pos.mpr (hp h hl le_rfl)
      rw [he] at hg
      exact (not_le_of_gt hg)
        (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ha).le (sub_nonpos.mpr bad))
    · have hg := hp l le_rfl hl
      rw [ha] at hg
      exact False.elim ((lt_irrefl _) hg)
    · refine Or.inr ⟨ha, lt_of_not_ge ?_⟩
      intro bad
      have hg := sub_pos.mpr (hp l le_rfl hl)
      rw [he] at hg
      exact (not_le_of_gt hg)
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.le) (sub_nonneg.mpr bad))
  · intro hp x hx hy
    apply sub_pos.mp
    rw [he]
    rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mul_pos (sub_pos.mpr ha) (by linarith only [hb, hy])
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr ha) (by linarith only [hb, hx])

theorem separate : Statement_separate := by
  intro s n hs hn
  have hd := add_pos hn zero_lt_one
  have he : (n * (2 * s) + 2 * s) / (n + 1) = 2 * s := by
    apply (div_eq_iff hd.ne').2
    ring
  refine ⟨by linarith only [hs], ?_, by linarith only [hs]⟩
  rw [he, div_lt_iff₀ hd]
  constructor
  · intro h
    apply lt_of_not_ge
    intro bad
    have hm := mul_le_mul_of_nonneg_right bad hs.le
    ring_nf at h hm
    linarith only [h, hm]
  · intro h
    have hm := mul_lt_mul_of_pos_right h hs
    ring_nf at hm ⊢
    linarith only [hm]

theorem consistent : Statement_consistent := by
  intro u e q x y z _ hq hx hy hz
  have hd := (sub_pos.mpr hq).ne'
  refine ⟨?_, (eq_div_iff hd).2 ?_, (eq_div_iff hd).2 ?_⟩
  · rw [hx, hy, hz]
    ring
  · rw [hy, hz]
    ring
  · rw [hy, hz]
    ring

theorem order : Statement_order := by
  intro x y z q t hd hq _ hh ht
  have he := (eq_div_iff hd).1 hq
  have hn := (sub_pos.mpr hh).ne'
  have hu := (eq_div_iff hn).1 ht
  have hx : (y - x) - (z - y) = (1 - q) * (y - x) := by rw [← he]; ring
  refine ⟨he, ?_, ?_, ?_⟩
  · ring_nf at hu he ⊢
    linarith only [hu, he]
  · ring_nf at hu ⊢
    linarith only [hu]
  · have hc : (t - z) * (1 - q) = q * (z - y) := by
      rw [sub_mul, hu]
      ring
    rw [hx]
    apply (eq_div_iff (mul_ne_zero hn hd)).2
    calc
      (t - z) * ((1 - q) * (y - x)) = (t - z) * (1 - q) * (y - x) := by ring
      _ = q * (y - x) * (z - y) := by rw [hc]; ring
      _ = (z - y) ^ 2 := by rw [he]; ring

theorem misleading : Statement_misleading := by
  intro u c x y z T hc hx hy hz
  have h₁ : z < y := by linarith only [hy, hz, hc]
  have h₂ : y < x := by linarith only [hx, hy, hc]
  refine ⟨h₁, h₂, (div_eq_iff (sub_neg.mpr h₂).ne).2 ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx, hy, hz]
    ring
  · rw [hy, hz]
    ring
  · rw [hy, hz]
    ring
  · rw [pow_zero]
    ring
  · intro n
    rw [pow_succ]
    ring

theorem contraction : Statement_contraction := by
  intro c f t q hq hh hc
  have ht : |c - t| ≤ |f - c| + |f - t| := by
    apply abs_le.mpr
    constructor
    · linarith only [le_abs_self (f - c), neg_le_abs (f - t)]
    · linarith only [neg_le_abs (f - c), le_abs_self (f - t)]
  have hm := mul_le_mul_of_nonneg_left ht hq
  rw [le_div_iff₀ (sub_pos.mpr hh)]
  rw [mul_add] at hm
  rw [mul_sub, mul_one, mul_comm |f - t| q]
  linarith only [hm, hc]

theorem fourlevel : Statement_fourlevel := by
  intro x y z w q hd hq hp hh
  have he := (eq_div_iff hd).1 hq
  have hn := (sub_neg.mpr hh).ne
  have hc : q * (z - y) = (z - y) ^ 2 / (y - x) := by
    apply (eq_div_iff hd).2
    calc
      _ = q * (y - x) * (z - y) := by ring
      _ = _ := by rw [he]; ring
  refine ⟨(div_eq_div_iff (mul_ne_zero hp.ne' hn) hn).2 ?_, ?_, ?_, ?_⟩
  · rw [← he]
    ring
  · have ht : y - q * x = z - q * y := by
      rw [mul_sub] at he
      linarith only [he]
    rw [ht]
  · rw [hc]
    ring
  · rw [hc, sub_eq_zero, ← eq_div_iff hd]
    constructor <;> intro h <;> linarith only [h]

theorem refinement : Statement_refinement := by
  intro c f y s g hs hg
  have hl : |c - y| ≤ |f - c| + |f - y| := by
    apply abs_le.mpr
    constructor
    · linarith only [le_abs_self (f - c), neg_le_abs (f - y)]
    · linarith only [neg_le_abs (f - c), le_abs_self (f - y)]
  have hh : |f - y| ≤ |f - c| + |c - y| := by
    apply abs_le.mpr
    constructor
    · linarith only [neg_le_abs (f - c), neg_le_abs (c - y)]
    · linarith only [le_abs_self (f - c), le_abs_self (c - y)]
  have he : |g| ≤ |s| := by
    rw [hs, hg]
    exact abs_le.mpr ⟨by linarith only [hh], by linarith only [hl]⟩
  refine ⟨he, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := abs_le.mp he
    exact abs_le.mpr ⟨by linarith only [h₁, le_abs_self s], by linarith only [h₂, neg_le_abs s]⟩
  · intro h₁ h₂
    rw [hg, hs, abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h₂)]
    ring
  · intro h₁ h₂
    rw [hg, hs, abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂)]
    ring
  · intro h₁ h₂
    rw [hg, abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂)]
    ring
  · intro h₁ h₂
    rw [hg, abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonpos (sub_nonpos.mpr h₁)]
    ring

end
end LeapLib.Source.uncertainty342
