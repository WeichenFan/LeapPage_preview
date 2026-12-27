import LeapLib.Research.Source.Generated.rebound351

namespace LeapLib.Source.rebound351
noncomputable section

theorem bound : Statement_bound := by
  intro m u e v _ hu he he₁ hv
  have h : v = e * u := by rw [hv]; ring
  rw [h]
  refine ⟨mul_nonneg he hu.le, ?_, by ring, ?_⟩
  · have hm := mul_le_mul_of_nonneg_right he₁ hu.le
    rw [one_mul] at hm
    exact hm
  · intro hp
    exact ⟨mul_pos hp hu, mul_neg_of_neg_of_pos (show -e < 0 by linarith only [hp]) (mul_pos hp hu)⟩

theorem heights : Statement_heights := by
  intro g h k l u v w e f hg hh _ he _ _ _ h₀ hv h₁ hw h₂
  have hd : 0 < 2 * g := mul_pos (by norm_num) hg
  have hx : k = e ^ 2 * h := by
    apply mul_left_cancel₀ hd.ne'
    calc
      2 * g * k = e ^ 2 * u ^ 2 := by rw [← h₁, hv]; ring
      _ = 2 * g * (e ^ 2 * h) := by rw [h₀]; ring
  have hk : 0 < k := by rw [hx]; exact mul_pos (sq_pos_of_pos he) hh
  refine ⟨(div_eq_iff hh.ne').2 hx, (div_eq_iff hk.ne').2 ?_, ?_⟩
  · apply mul_left_cancel₀ hd.ne'
    calc
      2 * g * l = f ^ 2 * v ^ 2 := by rw [← h₂, hw]; ring
      _ = 2 * g * (f ^ 2 * k) := by rw [h₁]; ring
  · rw [hw, hv]
    ring

theorem timings : Statement_timings := by
  intro g u T U a b e hg _ ht ha _ _ _ h₀ h₁
  have hd := add_pos_of_pos_of_nonneg ht ha
  have hu : U = e * T := by
    apply mul_left_cancel₀ hg.ne'
    calc
      g * U = e * (g * T) := by rw [h₁, h₀]; ring
      _ = g * (e * T) := by ring
  refine ⟨(div_eq_iff ht.ne').2 hu, ?_, ?_⟩
  · have hc : (b - e * a) / (T + a) * (T + a) = b - e * a := (eq_div_iff hd.ne').1 rfl
    rw [sub_eq_iff_eq_add, div_eq_iff hd.ne', add_mul, hc, hu]
    ring
  · rw [div_eq_iff hd.ne', hu, mul_add]
    constructor <;> intro h <;> linarith only [h]

theorem impulse : Statement_impulse := by
  intro m g u e t J hm hg _ _ _ _ h
  have hx : J = m * ((1 + e) * u + g * t) := by
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    ring
  refine ⟨hx, ?_, ?_⟩
  · rw [hx]
    ring
  · intro ht
    have hc := mul_pos (mul_pos hm hg) ht
    rw [hx]
    ring_nf at hc ⊢
    linarith only [hc]

theorem tails : Statement_tails := by
  intro h e hh he h₁
  have hd : 0 < 1 - e ^ 2 := by
    rw [show 1 - e ^ 2 = (1 - e) * (1 + e) by ring]
    exact mul_pos (sub_pos.mpr h₁) (add_pos_of_pos_of_nonneg zero_lt_one he)
  have hc : ∀ z : ℚ, z / (1 - e ^ 2) * (1 - e ^ 2) = z := fun _ => (eq_div_iff hd.ne').1 rfl
  constructor
  · intro n
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh.le)
      (pow_nonneg (sq_nonneg e) (n + 1))) hd.le, (eq_div_iff hd.ne').2 ?_⟩
    rw [add_mul, add_mul, hc, hc, pow_succ (e ^ 2) n]
    ring
  · intro z bad
    norm_num at bad
    linarith only [bad, hh]

theorem elapsed : Statement_elapsed := by
  intro T e d ht he h₁ _ n
  have hd := sub_pos.mpr h₁
  have hc : ∀ z : ℚ, z / (1 - e) * (1 - e) = z := fun _ => (eq_div_iff hd.ne').1 rfl
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.le)
    (pow_nonneg he (n + 1))) hd.le, (eq_div_iff hd.ne').2 ?_, ?_, ?_⟩
  · rw [add_mul, add_mul, hc, hc, pow_succ e n]
    ring
  · intro r
    exact div_le_iff₀ hd
  · intro F C hf hC
    linarith only [hf, hC]

theorem twobody : Statement_twobody := by
  intro m n u v a b J e hm hn hv he _ ha hb hr
  have hd := add_pos hm hn
  have hj : J = m * n * (1 + e) * (u - v) / (m + n) := by
    apply (eq_div_iff hd.ne').2
    calc
      J * (m + n) = n * (m * (u - a)) + m * (n * (b - v)) := by rw [ha, hb]; ring
      _ = m * n * ((u - v) + (b - a)) := by ring
      _ = m * n * (1 + e) * (u - v) := by rw [hr]; ring
  refine ⟨hj, ?_, ?_⟩
  · rw [hj]
    exact div_pos (mul_pos (mul_pos (mul_pos hm hn) (add_pos_of_pos_of_nonneg zero_lt_one he))
      (sub_pos.mpr hv)) hd
  · have hc : m * a + n * b = m * u + n * v := by
      rw [mul_sub] at ha hb
      linarith only [ha, hb]
    rw [hc]

theorem relative : Statement_relative := by
  intro m n u v a b e D hm hn hv he h₁ hp hr hw
  have hd : 0 < 2 * (m + n) := mul_pos (by norm_num) (add_pos hm hn)
  have hl : D = m * n * (1 - e ^ 2) * (u - v) ^ 2 / (2 * (m + n)) := by
    apply (eq_div_iff hd.ne').2
    calc
      D * (2 * (m + n)) = (m * u + n * v) ^ 2 - (m * a + n * b) ^ 2 +
        m * n * ((u - v) ^ 2 - (b - a) ^ 2) := by rw [hw]; ring
      _ = m * n * (1 - e ^ 2) * (u - v) ^ 2 := by rw [hp, hr]; ring
  have hf : 1 - e ^ 2 = (1 - e) * (1 + e) := by ring
  have hs := add_pos_of_pos_of_nonneg zero_lt_one he
  have hv' := sq_pos_of_pos (sub_pos.mpr hv)
  refine ⟨hl, ?_, ?_⟩
  · rw [hl, hf]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_pos hm hn).le
      (mul_nonneg (sub_nonneg.mpr h₁) hs.le)) hv'.le) hd.le
  · constructor
    · intro hz
      by_contra bad
      have hx : 0 < D := by
        rw [hl, hf]
        exact div_pos (mul_pos (mul_pos (mul_pos hm hn)
          (mul_pos (sub_pos.mpr (lt_of_le_of_ne h₁ bad)) hs)) hv') hd
      exact hx.ne' hz
    · intro hx
      rw [hl, hx]
      ring

theorem base : Statement_base := by
  intro U v w e hv _ _ h
  have hw : w = (1 + e) * U - e * v := by
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    ring
  refine ⟨hw, (div_eq_iff (sub_pos.mpr hv).ne').2 ?_, ?_⟩
  · rw [h]
    ring
  · intro h₁ h₂ h₃
    rw [hw, h₁, h₂, h₃]
    norm_num

theorem normal : Statement_normal := by
  intro n t e R _ he h₁ hd hr
  have hf : 1 - e ^ 2 = (1 - e) * (1 + e) := by ring
  have hs := add_pos_of_pos_of_nonneg zero_lt_one he
  have hg : 0 ≤ 1 - e ^ 2 := by
    rw [hf]
    exact mul_nonneg (sub_nonneg.mpr h₁) hs.le
  have hx : n ^ 2 + t ^ 2 - ((e * n) ^ 2 + t ^ 2) = (1 - e ^ 2) * n ^ 2 := by ring
  have hy : (e * n) ^ 2 + t ^ 2 - e ^ 2 * (n ^ 2 + t ^ 2) = (1 - e ^ 2) * t ^ 2 := by ring
  have hz := (eq_div_iff hd.ne').2 hr
  refine ⟨hx, ?_, ?_, ?_, ?_⟩
  · rw [hz, le_div_iff₀ hd]
    apply sub_nonneg.mp
    rw [hy]
    exact mul_nonneg hg (sq_nonneg t)
  · rw [hz, div_le_iff₀ hd, one_mul]
    apply sub_nonneg.mp
    rw [hx]
    exact mul_nonneg hg (sq_nonneg n)
  · intro hn
    rw [hz, div_eq_iff hd.ne', hn]
    ring
  · intro ht hl
    rw [hz, lt_div_iff₀ hd]
    apply sub_pos.mp
    rw [hy, hf]
    exact mul_pos (mul_pos (sub_pos.mpr hl) hs) (sq_pos_of_ne_zero ht)

theorem box : Statement_box := by
  intro h H k K x y e hh h₁ h₂ _ h₃ h₄ he hu hy
  have hx := lt_of_lt_of_le hh h₁
  have hp := lt_of_lt_of_le hx h₂
  have hs : e ^ 2 ≤ 1 := by
    apply sub_nonneg.mp
    rw [show 1 - e ^ 2 = (1 - e) * (1 + e) by ring]
    exact mul_nonneg (sub_nonneg.mpr hu) (add_pos_of_pos_of_nonneg zero_lt_one he).le
  refine ⟨(div_le_iff₀ hp).2 ?_, (le_div_iff₀ hh).2 ?_, hs, ?_⟩
  · calc
      k ≤ y := h₃
      _ = e ^ 2 * x := hy
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg e)
  · calc
      e ^ 2 * h ≤ e ^ 2 * x := mul_le_mul_of_nonneg_left h₁ (sq_nonneg e)
      _ = y := hy.symm
      _ ≤ K := h₄
  · calc
      k ≤ y := h₃
      _ = e ^ 2 * x := hy
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right hs hx.le
      _ = x := one_mul x
      _ ≤ H := h₂

theorem offset : Statement_offset := by
  intro x y z b q hx _ _ hd hy hz
  refine ⟨?_, ?_, ?_⟩
  · have hc : b * (1 - q) / (x + b) * (x + b) = b * (1 - q) := (eq_div_iff hd.ne').1 rfl
    rw [sub_eq_iff_eq_add, div_eq_iff hd.ne', add_mul, hc, hy]
    ring
  · intro hl
    have hp : 0 < (x + b) - (y + b) := by
      rw [hy, show (x + b) - (q * x + b) = (1 - q) * x by ring]
      exact mul_pos (sub_pos.mpr hl) hx
    refine ⟨hp, (div_eq_iff hp.ne').2 ?_⟩
    rw [hz, hy]
    ring
  · intro he
    rw [hz, hy, he]
    constructor <;> ring

theorem timestamps : Statement_timestamps := by
  intro A B d a b c _ hA hB ha hb hc
  obtain ⟨a₁, a₂⟩ := abs_le.mp ha
  obtain ⟨b₁, b₂⟩ := abs_le.mp hb
  obtain ⟨c₁, c₂⟩ := abs_le.mp hc
  have hl : A - 2 * d ≤ A + b - a := by linarith only [a₂, b₁]
  have hu : A + b - a ≤ A + 2 * d := by linarith only [a₁, b₂]
  have hn : B - 2 * d ≤ B + c - b := by linarith only [b₂, c₁]
  have hm : B + c - b ≤ B + 2 * d := by linarith only [b₁, c₂]
  have hx := lt_of_lt_of_le (sub_pos.mpr hA) hl
  have hy := lt_of_lt_of_le (sub_pos.mpr hB) hn
  refine ⟨hx, ?_, ?_⟩
  · calc
      _ ≤ (B - 2 * d) / (A + b - a) := div_le_div_of_nonneg_left (sub_pos.mpr hB).le hx hu
      _ ≤ _ := div_le_div_of_nonneg_right hn hx.le
  · calc
      _ ≤ (B + c - b) / (A - 2 * d) := div_le_div_of_nonneg_left hy.le (sub_pos.mpr hA) hl
      _ ≤ _ := div_le_div_of_nonneg_right hm (sub_pos.mpr hA).le

theorem fit : Statement_fit := by
  intro A B C k t ha hk
  have he : (A * t ^ 2 - 2 * B * t + C) - (A * k ^ 2 - 2 * B * k + C) = A * (t - k) ^ 2 := by
    rw [← hk]
    ring
  have h := (eq_div_iff ha.ne').2 hk
  refine ⟨he, ?_, ?_, ?_⟩
  · constructor
    · intro hx
      by_contra bad
      have hp := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))
      rw [hx, sub_self] at he
      exact hp.ne he
    · intro hx
      rw [hx]
  · intro hl hu
    rw [h]
    refine ⟨div_nonneg hl ha.le, (div_le_iff₀ ha).2 ?_⟩
    rw [one_mul]
    exact hu
  · intro hl
    rw [h, lt_div_iff₀ ha, one_mul]
    exact hl

theorem dependence : Statement_dependence := by
  intro u h hl hu hh
  refine ⟨by linarith only [hu], by linarith only [hl], ?_, ?_⟩
  · intro he
    rw [he]
    norm_num
  · intro he
    rw [he]
    exact ⟨by ring, by linarith only [hh]⟩

theorem drag : Statement_drag := by
  intro E D R e d u hE _ _ hd hd₁ hu hu₁ hD hR
  have he : R / E = (1 - d) * (1 - u) * e ^ 2 := by
    apply (div_eq_iff hE.ne').2
    rw [hR, hD]
    ring
  have hh := sub_nonneg.mpr hu₁
  have hk : (1 - d) * (1 - u) ≤ 1 := by
    calc
      _ ≤ 1 * (1 - u) := mul_le_mul_of_nonneg_right (by linarith only [hd]) hh
      _ ≤ 1 := by linarith only [hu]
  rw [he]
  refine ⟨rfl, mul_nonneg (mul_nonneg (sub_pos.mpr hd₁).le hh) (sq_nonneg e), ?_, by norm_num⟩
  have h := mul_le_mul_of_nonneg_right hk (sq_nonneg e)
  rw [one_mul] at h
  exact h

theorem eventstep : Statement_eventstep := by
  intro g t d e u v hg ht hd _ _ hu hv
  have hp := add_pos_of_pos_of_nonneg ht hd
  have hk : 0 < 2 * g := mul_pos (by norm_num) hg
  have hs := mul_pos hg hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv, hu]
    ring
  · rw [hv, hu]
    ring
  · rw [← sub_div, div_eq_iff hk.ne', hv, hu]
    ring
  · have hc : -e * d / (t + d) * (t + d) = -e * d := (eq_div_iff hp.ne').1 rfl
    rw [sub_eq_iff_eq_add, hv, div_eq_iff hs.ne', hu]
    calc
      e * (g * t) = g * ((-e * d / (t + d) * (t + d)) + e * (t + d)) := by rw [hc]; ring
      _ = _ := by ring

theorem compliance : Statement_compliance := by
  intro J T P Q hj ht hp hq
  have hl : 0 < Q * T := by
    rw [mul_assoc] at hq
    linarith only [hq, hj]
  have hu : Q * T < P * T := by
    rw [mul_assoc] at hq
    linarith only [hq, hp, hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp]
    ring
  · ring_nf at hq ⊢
    linarith only [hq]
  · apply lt_of_not_ge
    intro bad
    exact (not_le_of_gt hl) (mul_nonpos_of_nonpos_of_nonneg bad ht.le)
  · apply lt_of_not_ge
    intro bad
    exact (not_le_of_gt hu) (mul_le_mul_of_nonneg_right bad ht.le)

theorem censor : Statement_censor := by
  intro H a b t p w s k _ _ hab _ hp h₁ hl hu hw hs hk
  rw [ite_eq_right (not_le_of_gt hl)] at hw
  rw [ite_eq_left hu] at hs
  have he : k = b := by
    apply mul_left_cancel₀ (sub_pos.mpr h₁).ne'
    rw [hw, hs, zero_add, zero_mul, zero_add] at hk
    rw [mul_comm (1 - p) k, hk]
  refine ⟨hw, hs, he, ?_, mul_pos hp (sub_pos.mpr hab)⟩
  rw [he]
  ring

theorem slope : Statement_slope := by
  intro u v x a b y _ h ha ha₁ hb hb₁ he
  have hd := sub_pos.mpr h
  have hy := (eq_div_iff hd.ne').2 he
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hl hu
    have hm := sub_nonneg.mpr hu
    have hn := sub_nonneg.mpr hl
    rw [hy]
    refine ⟨div_nonneg (add_nonneg (mul_nonneg ha hm) (mul_nonneg hb hn)) hd.le,
      (div_le_iff₀ hd).2 ?_⟩
    have ha' := mul_le_mul_of_nonneg_right ha₁ hm
    have hb' := mul_le_mul_of_nonneg_right hb₁ hn
    linarith only [ha', hb']
  · intro h₁
    rw [hy, div_eq_iff hd.ne', h₁]
    ring
  · intro h₂
    rw [hy, div_eq_iff hd.ne', h₂]
    ring
  · intro _ hx
    rw [hy, div_lt_iff₀ hd, zero_mul]
    have hf : a * (v - x) + b * (x - u) = b * (v - u) - (a - b) * (x - v) := by ring
    rw [hf]
    exact sub_neg.mpr hx

end
end LeapLib.Source.rebound351
