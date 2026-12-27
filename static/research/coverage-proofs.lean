import LeapLib.Research.Source.Generated.coverage511

namespace LeapLib.Source.coverage511
noncomputable section

theorem rank : Statement_rank := by
  intro p hp
  rw [hp]
  norm_num

theorem infinite : Statement_infinite := by
  intro n _
  constructor
  · constructor <;> intro h <;> linarith only [h]
  · norm_num

theorem fraction : Statement_fraction := by
  intro n k p hn _ _ _ hl hu
  have h : 0 < n+1 := by linarith only [hn]
  have he : k/(n+1)*(n+1) = k := (eq_div_iff h.ne').1 rfl
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ h).2 (by linarith only [hu]))
  · apply (lt_div_iff₀ h).2
    linarith only [he,hl]

theorem closed : Statement_closed := by
  intro n l t k hn _ _ _ hl hu
  refine ⟨?_,?_,?_,?_⟩
  · exact (div_lt_div_iff₀ hn hn).2 (mul_lt_mul_of_pos_right hl hn)
  · exact div_le_div_of_nonneg_right hu hn.le
  · rw [add_div]
    ring
  · decide

theorem weighted : Statement_weighted := by
  intro a b x y r s ha hb _ _ _ _ hx hy
  rw [hx,hy]
  refine ⟨rfl,?_,?_⟩
  · intro h
    constructor
    · apply (le_div_iff₀ (add_pos ha hb)).2
      linarith only [mul_le_mul_of_nonneg_left h ha.le]
    · apply (div_le_iff₀ (add_pos ha hb)).2
      linarith only [mul_le_mul_of_nonneg_left h hb.le]
  · norm_num

theorem pooled : Statement_pooled := by
  intro a b c d _ ha _ hb _ hc _ hd h
  constructor
  · exact le_min (by linarith only [hb,hc,hd,h]) (le_min (by linarith only [ha,hc,hd,h])
      (le_min (by linarith only [ha,hb,hd,h]) (by linarith only [ha,hb,hc,h])))
  · norm_num

theorem misses : Statement_misses := by
  intro n p x y a b u v hn hp _ _ hx hu _ hy hv _
  refine ⟨div_le_div_iff₀ hn hp,⟨div_le_div_of_nonneg_right hx hn.le,
    div_le_div_of_nonneg_right hu hn.le⟩,⟨div_le_div_of_nonneg_right hy hp.le,
    div_le_div_of_nonneg_right hv hp.le⟩,?_⟩
  intro h
  apply (div_lt_div_iff₀ hp hn).2
  linarith only [h,mul_le_mul_of_nonneg_right hv hn.le,mul_le_mul_of_nonneg_right hx hp.le]

theorem overlap : Statement_overlap := by
  intro n a b c hn hc _ _ h
  refine ⟨max_le hc (by linarith only [h]),?_,?_⟩
  · intro ha hb
    apply (le_div_iff₀ hn).2
    linarith only [ha,hb,h]
  · norm_num

theorem simultaneous : Statement_simultaneous := by
  intro n u v c a b hn hc _ _ _ _ _ hu hv
  have h : 1-a-b ≤ (n-u-v+c)/n := by
    apply (le_div_iff₀ hn).2
    linarith only [hc,hu,hv]
  refine ⟨h,?_,?_⟩
  · constructor <;> intro he <;> linarith only [he]
  · intro he
    linarith only [he,h]

theorem dependence : Statement_dependence := by
  intro t ht hu
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [ht]
  · linarith only [hu]
  · ring
  · ring
  · linarith only [ht]
  · linarith only [hu]
  · intro h
    linarith only [h]
  · intro h
    linarith only [h]

theorem bonferroni : Statement_bonferroni := by
  intro p hp
  rw [hp]
  norm_num

theorem drift : Statement_drift := by
  intro a b w v _ _ _ _ _ _ _ _
  constructor
  · ring
  · norm_num

theorem shift : Statement_shift := by
  intro r h R hr hh
  constructor
  · intro H
    apply H r (r+h) hr le_rfl (add_nonneg hr hh)
    exact abs_le.mpr ⟨by linarith only [hh],by linarith only [hh]⟩
  · intro H x y _ hx _ hy
    linarith only [H,hx,(abs_le.mp hy).2]

theorem scale : Statement_scale := by
  intro c x y r hc
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro h
      exact mul_le_mul_of_nonneg_left h hc.le
    · intro h
      by_contra hn
      exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hc)
  · constructor
    · intro h
      exact mul_lt_mul_of_pos_left h hc
    · intro h
      by_contra hn
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt hn) hc.le)) h
  · norm_num

theorem rescale : Statement_rescale := by
  intro a b x y r ha hb hx hy _
  constructor
  · rw [max_le_iff,div_le_iff₀ ha,div_le_iff₀ hb]
  · rw [max_le_iff,div_le_iff₀ ha,div_le_iff₀ hb,zero_mul,zero_mul]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨le_antisymm h hx,le_antisymm k hy⟩
    · rintro ⟨h,k⟩
      exact ⟨h.le,k.le⟩

theorem twod : Statement_twod := by
  intro x y s r hs hr he
  have upper : ∀ z : ℚ, z^2 ≤ r^2 → z ≤ r := by
    intro z hz
    by_contra hn
    have hp := lt_of_not_ge hn
    linarith only [hz,mul_pos (sub_pos.mpr hp) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hr hp) hr)]
  have h : s ≤ r ↔ x^2+y^2 ≤ r^2 := by
    constructor
    · intro h
      linarith only [he,mul_nonneg (sub_nonneg.mpr h) (add_nonneg hr hs)]
    · intro h
      exact upper s (by linarith only [he,h])
  refine ⟨h,?_,?_⟩
  · intro H
    have hx : x^2 ≤ r^2 := by linarith only [h.1 H,sq_nonneg y]
    have hy : y^2 ≤ r^2 := by linarith only [h.1 H,sq_nonneg x]
    constructor
    · rw [abs_le]
      exact ⟨by linarith only [upper (-x) (by linarith only [hx])],upper x hx⟩
    · rw [abs_le]
      exact ⟨by linarith only [upper (-y) (by linarith only [hy])],upper y hy⟩
  · norm_num

theorem yaw : Statement_yaw := by
  intro d r _ _ _ _
  constructor
  · rw [min_le_iff]
    constructor
    · rintro (h|h)
      · exact Or.inl h
      · exact Or.inr (by linarith only [h])
    · rintro (h|h)
      · exact Or.inl h
      · exact Or.inr (by linarith only [h])
  · norm_num [min_def]

theorem translation : Statement_translation := by
  intro d a b R ha hb
  have span : ∀ i f : ℚ, |i| ≤ a → |f| ≤ b →
      d-(a+b) ≤ d+f-i ∧ d+f-i ≤ d+(a+b) := by
    intro i f hi hf
    constructor
    · linarith only [(abs_le.mp hi).2,(abs_le.mp hf).1]
    · linarith only [(abs_le.mp hi).1,(abs_le.mp hf).2]
  refine ⟨span,?_,?_⟩
  · intro h
    rcases le_total 0 d with hd|hd
    · rw [abs_of_nonneg hd]
      have he := h (-a) b (by rw [abs_neg,abs_of_nonneg ha]) (by rw [abs_of_nonneg hb])
      linarith only [(abs_le.mp he).2]
    · rw [abs_of_nonpos hd]
      have he := h a (-b) (by rw [abs_of_nonneg ha]) (by rw [abs_neg,abs_of_nonneg hb])
      linarith only [(abs_le.mp he).1]
  · intro h i f hi hf
    have he := span i f hi hf
    apply abs_le.mpr
    constructor
    · linarith only [he.1,h,neg_le_abs d]
    · linarith only [he.2,h,le_abs_self d]

theorem bias : Statement_bias := by
  intro a b x y u v ha hb _ _
  have he : (a+b)*(u+v+a*x^2+b*y^2) =
      (a+b)*(u+v)+(a*x+b*y)^2+a*b*(x-y)^2 := by ring
  refine ⟨he,?_,?_⟩
  · intro hz hn
    rw [hz,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at he
    apply (div_lt_div_iff₀ (add_pos ha hb) (add_pos ha hb)).2
    linarith only [he,mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
  · norm_num

theorem tight : Statement_tight := by
  intro r c P hr hc hp
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_right hc hr]
  · apply (div_eq_iff (mul_pos hp (pow_pos hr 2)).ne').2
    ring
  · linarith only [hc,mul_pos (sub_pos.mpr hc) (sub_pos.mpr hc)]
  · norm_num

theorem «trivial» : Statement_trivial := by
  intro a b h _ hh
  refine ⟨?_,?_,?_⟩
  · intro x hx hy
    constructor <;> linarith only [hh,hx,hy]
  · ring
  · linarith only [hh]

theorem temporal : Statement_temporal := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exchange : Statement_exchange := by
  intro w z _ _ h
  refine ⟨?_,?_,?_⟩
  · constructor <;> intro H <;> linarith only [h,H]
  · intro H
    linarith only [h,H]
  · norm_num

theorem poison : Statement_poison := by
  intro n h k m _ hk hh hm
  refine ⟨?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · norm_num

end
end LeapLib.Source.coverage511
