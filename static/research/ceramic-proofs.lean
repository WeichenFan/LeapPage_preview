import LeapLib.Research.Source.Generated.ceramic401

namespace LeapLib.Source.ceramic401
noncomputable section

theorem ratio : Statement_ratio := by
  intro x s c _ hs hc
  refine ⟨(div_eq_div_iff (mul_pos hc hs).ne' hs.ne').2 (by ring), by ring, by ring, ?_⟩
  intro hx h
  have he : x < c*x := by linarith only [mul_lt_mul_of_pos_right h hx]
  exact (div_lt_div_iff₀ hs hs).2 (mul_lt_mul_of_pos_right he hs)

theorem modulus : Statement_modulus := by
  intro x hx
  have hp : 0 < x+1 := by linarith only [hx]
  have he : x^4-x^2 = x^2*(x-1)*(x+1) := by ring
  refine ⟨he, ?_, ?_, ?_, by ring, ?_⟩
  · intro h hl
    apply sub_neg.mp
    rw [he]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.ne') (sub_neg.mpr hl)) hp
  · intro h
    rw [h]
    norm_num
  · intro h
    have hx' : 0 < x := by linarith only [h]
    apply sub_pos.mp
    rw [he]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero hx'.ne') (sub_pos.mpr h)) hp
  · intro h
    constructor
    · intro hu
      apply lt_of_not_ge
      intro bad
      linarith only [hu, mul_le_mul_of_nonneg_left bad hx]
    · intro hu
      linarith only [mul_lt_mul_of_pos_left hu h]

theorem chain : Statement_chain := by
  intro p q r F hr hp hq h1 he
  refine ⟨by linarith only [he, hq], by linarith only [he, hp], by linarith only [he, h1],
    by linarith only [he], by linarith only [he, hr], ?_⟩
  intro h
  rw [he, h]
  ring

theorem correlated : Statement_correlated := by
  intro p J hp hu hj
  have he : J/p = 1 := (div_eq_iff hp.ne').2 (by rw [hj, one_mul])
  exact ⟨by rw [hj]; ring, by linarith only [hj, mul_pos hp (sub_pos.mpr hu)], he, by rw [he]; exact hu⟩

theorem parallelpaths : Statement_parallelpaths := by
  intro p q S P hp hp' hq hq' hs ht
  have ha := mul_pos hp (sub_pos.mpr hq')
  have hb := mul_pos hq (sub_pos.mpr hp')
  exact ⟨by rw [hs, ht]; ring, by linarith only [hs, ha], by linarith only [ht, hb],
    by linarith only [hs, hb], by linarith only [ht, ha]⟩

theorem conditional : Statement_conditional := by
  intro a b j ha _ _ _ hj hja hjb hu
  have hl : max 0 (a+b-1) ≤ j := max_le hj (by linarith only [hu])
  have hh : j ≤ min a b := le_min hja hjb
  refine ⟨div_nonneg hj ha.le, (div_le_iff₀ ha).2 (by rw [one_mul]; exact hja),
    (div_le_div_iff₀ ha ha).2 (mul_le_mul_of_nonneg_right hl ha.le),
    (div_le_div_iff₀ ha ha).2 (mul_le_mul_of_nonneg_right hh ha.le), ?_⟩
  rw [div_eq_iff ha.ne', mul_comm b a]

theorem location : Statement_location := by
  intro x t s c _ h hs
  refine ⟨div_pos (sub_pos.mpr h) hs, by ring, by ring, by ring, ?_⟩
  intro ht
  apply (div_lt_div_iff₀ hs hs).2
  exact mul_lt_mul_of_pos_right (by linarith only [ht]) hs

theorem weighting : Statement_weighting := by
  intro k A B V hk _ _ hv he
  have hh : k*A+k*B = k*V := by rw [← he]; ring
  refine ⟨hh, ?_, by linarith only [mul_pos hk hv]⟩
  rw [← add_div]
  exact (div_eq_iff hv.ne').2 hh

theorem gradient : Statement_gradient := by
  intro w x d hw _ _
  have he : w*(x+d)^2+w*(x-d)^2-2*w*x^2 = 2*w*d^2 := by ring
  have hp : 0 < 2*w := by linarith only [hw]
  refine ⟨by ring, he, ?_, ?_⟩
  · linarith only [he, mul_nonneg hp.le (sq_nonneg d)]
  · constructor
    · intro h
      by_contra hn
      linarith only [he, h, mul_pos hp (sq_pos_of_ne_zero hn)]
    · intro h
      rw [h]
      ring

theorem surface : Statement_surface := by
  intro a b x _ hb hx
  have hp := mul_pos hb (pow_pos hx 3)
  have ht : 0 < 2*x := by linarith only [hx]
  have hq := mul_pos hb (pow_pos ht 3)
  refine ⟨by ring, by ring, (div_eq_div_iff hp.ne' (mul_pos hb hx).ne').2 (by ring), ?_⟩
  apply (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).2
  have he : (a*(2*x)^2)/(b*(2*x)^3)*2 = (a*(2*x)^2*2)/(b*(2*x)^3) := by ring
  rw [he]
  exact (div_eq_div_iff hq.ne' hp.ne').2 (by ring)

theorem unequal : Statement_unequal := by
  intro u v a b l h H hu hv _ hla hah hlb hbh he
  have h₁ := mul_nonneg hu (sub_nonneg.mpr hla)
  have h₂ := mul_nonneg hv (sub_nonneg.mpr hlb)
  have h₃ := mul_nonneg hu (sub_nonneg.mpr hah)
  have h₄ := mul_nonneg hv (sub_nonneg.mpr hbh)
  refine ⟨by linarith only [he, h₁, h₂], by linarith only [he, h₃, h₄], ?_, ?_⟩
  · constructor
    · intro hh
      constructor <;> linarith only [hh, he, h₁, h₂]
    · rintro ⟨ha, hb⟩
      linarith only [he, ha, hb]
  · constructor
    · intro hh
      constructor <;> linarith only [hh, he, h₃, h₄]
    · rintro ⟨ha, hb⟩
      linarith only [he, ha, hb]

theorem superpose : Statement_superpose := by
  intro a b x P Q R ha hb hx hp hq hr
  have hu := mul_pos ha (pow_pos hx 2)
  have hv := mul_pos hb (pow_pos hx 4)
  have hd := mul_pos (mul_pos ha hb) (pow_pos hx 6)
  have he : R*P-Q^2 = 144*a*b*x^6 := by rw [hr, hp, hq]; ring
  exact ⟨by linarith only [hp, hu, hv], by linarith only [hq, hp, hv],
    by linarith only [hq, hp, hu], he, by linarith only [he, hd]⟩

theorem scatter : Statement_scatter := by
  intro t p q S J ht hu _ _ _ _ hs hj
  have he : J-S^2 = t*(1-t)*(p-q)^2 := by rw [hs, hj]; ring
  have hp := mul_pos ht (sub_pos.mpr hu)
  refine ⟨he, by linarith only [he, mul_nonneg hp.le (sq_nonneg (p-q))], ?_⟩
  constructor
  · intro h
    by_contra bad
    have hh := mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))
    linarith only [h, he, hh]
  · intro h
    rw [hs, hj, h]
    ring

theorem separation : Statement_separation := by
  intro n m a b E P hn hm he hp
  have hd : 0 < 2*(n+m) := by linarith only [hn, hm]
  have h : 2*(n+m)*(E-P) = (m-n)*(a-b) := by rw [he]; linarith only [hp]
  refine ⟨h, ?_⟩
  constructor
  · intro hh
    have hz : (m-n)*(a-b) = 0 := by rw [← h, hh, sub_self, mul_zero]
    rcases mul_eq_zero.mp hz with h' | h'
    · exact Or.inl (sub_eq_zero.mp h').symm
    · exact Or.inr (sub_eq_zero.mp h')
  · intro hh
    have hz : (m-n)*(a-b) = 0 := by
      rcases hh with h' | h'
      · rw [h', sub_self, zero_mul]
      · rw [h', sub_self, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (h.trans hz)).resolve_left hd.ne')

theorem quantiles : Statement_quantiles := by
  intro k V W s t H G hk hv hw hs ht hh hg
  have ht2 := sq_pos_of_ne_zero ht.ne'
  have hp : 0 < G := by rw [hg]; exact mul_pos (mul_pos hk hw) ht2
  refine ⟨hp, (div_eq_div_iff ht2.ne' (mul_pos hp hv).ne').2 ?_, ?_⟩
  · rw [hh, hg]
    ring
  · intro h
    have he : V*s^2 = W*t^2 := by
      apply mul_left_cancel₀ hk.ne'
      linarith only [hh, hg, h]
    refine ⟨he, ?_⟩
    intro h'
    apply lt_of_not_ge
    intro bad
    have hl := mul_nonneg (sub_nonneg.mpr bad) (add_pos ht hs).le
    have hu : s^2 ≤ t^2 := by linarith only [hl]
    linarith only [he, mul_le_mul_of_nonneg_left hu hv.le, mul_lt_mul_of_pos_right h' ht2]

theorem linearity : Statement_linearity := by
  intro x y z A B C hxy _ hab
  have hd := sub_pos.mpr hxy
  constructor
  · intro he
    let m := (B-A)/(y-x)
    have hp : 0 < m := div_pos (sub_pos.mpr hab) hd
    have hm : m*(y-x) = B-A := (eq_div_iff hd.ne').1 rfl
    have hh : m*(z-x) = C-A := by
      apply mul_right_cancel₀ hd.ne'
      calc
        _ = m*(y-x)*(z-x) := by ring
        _ = (C-A)*(y-x) := by rw [hm, he]
    exact ⟨m, A-m*x, hp, by ring, by linarith only [hm], by linarith only [hh]⟩
  · rintro ⟨m, r, _, ha, hb, hc⟩
    rw [ha, hb, hc]
    ring

theorem midrank : Statement_midrank := by
  intro n hn
  have hp : 0 < n := by linarith only [hn]
  have hq : 0 < n+1 := by linarith only [hp]
  refine ⟨div_pos (by norm_num) hp, (div_lt_div_iff₀ hp hq).2 ?_, (div_lt_iff₀ hq).2 ?_,
    div_pos hp hq, (div_lt_div_iff₀ hq hp).2 ?_, (div_lt_iff₀ hp).2 ?_⟩
  · linarith only [hn]
  · linarith only [hp]
  · linarith only [hn]
  · linarith

theorem ties : Statement_ties := by
  intro n a r hn ha hr hu
  have he : (a+r)/n-a/n = r/n := by ring
  refine ⟨div_nonneg ha hn.le, ?_, (div_le_iff₀ hn).2 (by rw [one_mul]; exact hu), he, ?_⟩
  · exact sub_nonneg.mp (by rw [he]; exact div_nonneg hr hn.le)
  · constructor
    · intro h
      have hh := (eq_div_iff hn.ne').1 he
      rw [h, sub_self, zero_mul] at hh
      exact hh.symm
    · intro h
      rw [h, add_zero]

theorem brier : Statement_brier := by
  intro f p L _ _ _ _ hl
  have he : L = f*(1-f)+(p-f)^2 := by rw [hl]; ring
  refine ⟨he, by linarith only [he, sq_nonneg (p-f)], ?_⟩
  constructor
  · intro h
    by_contra bad
    linarith only [he, h, sq_pos_of_ne_zero (sub_ne_zero.mpr bad)]
  · intro h
    rw [he, h]
    ring

theorem scoregap : Statement_scoregap := by
  intro p q y hp hq hu hy
  have h₀ : y = 0 → (p-y)^2 < (q-y)^2 := by
    intro h
    have hl : 0 < q+p := by linarith only [hp, hq]
    rw [h]
    linarith only [mul_pos (sub_pos.mpr hq) hl]
  have h₁ : y = 1 → (q-y)^2 < (p-y)^2 := by
    intro h
    have hl : 0 < 2-p-q := by linarith only [hq, hu]
    rw [h]
    linarith only [mul_pos (sub_pos.mpr hq) hl]
  refine ⟨by ring, ⟨?_, h₀⟩, ⟨?_, h₁⟩⟩
  · intro h
    exact hy.resolve_right fun h' => (not_lt_of_ge (h₁ h').le) h
  · intro h
    exact hy.resolve_left fun h' => (not_lt_of_ge (h₀ h').le) h

theorem pooling : Statement_pooling := by
  intro a b m U V _ _ _ _ hm hu hv
  have he : U-V = (a-b)^2/4 := by rw [hu, hv, hm]; ring
  refine ⟨by rw [he, hm]; ring, he, ?_, ?_⟩
  · linarith only [he, sq_nonneg (a-b)]
  · intro h
    linarith only [he, sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

theorem bracket : Statement_bracket := by
  intro A B p q u v ha hab hb _ _ hu hv
  have hx := abs_le.mp hu
  have hy := abs_le.mp hv
  exact ⟨sub_nonneg.mpr hab, by linarith only [ha, hb], by ring, abs_le.mpr
    ⟨by linarith only [hx.2, hy.1], by linarith only [hx.1, hy.2]⟩⟩

theorem tailcount : Statement_tailcount := by
  intro a b c d p q E V _ _ _ _ _ hp hq he hv
  have hh : E = p+q := by rw [he, hp, hq]; ring
  have hd : V = p*(1-p)+q*(1-q)+2*(d-p*q) := by rw [hv, he, hp, hq]; ring
  refine ⟨hh, hd, ?_, ?_⟩
  · constructor <;> intro h <;> linarith only [hd, h]
  · intro h
    linarith only [hd, h]

theorem stability : Statement_stability := by
  intro N n M A L hn hN he
  have hp := sub_pos.mpr hN
  have hd : L-M = n*(M-A)/(N-n) := (eq_div_iff hp.ne').2 (by linarith only [he])
  refine ⟨hd, ?_, ?_⟩
  · constructor
    · intro h
      have hh := (eq_div_iff hp.ne').1 hd
      rw [h, sub_self, zero_mul] at hh
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hn.ne')).symm
    · intro h
      apply sub_eq_zero.mp
      rw [hd, h, sub_self, mul_zero, zero_div]
  · constructor
    · intro h
      have hh := mul_pos (sub_pos.mpr h) hp
      have hk := (eq_div_iff hp.ne').1 hd
      apply lt_of_not_ge
      intro bad
      linarith only [hh, hk, mul_nonpos_of_nonneg_of_nonpos hn.le (sub_nonpos.mpr bad)]
    · intro h
      apply sub_pos.mp
      rw [hd]
      exact div_pos (mul_pos hn (sub_pos.mpr h)) hp

end
end LeapLib.Source.ceramic401
