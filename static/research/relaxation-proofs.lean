import LeapLib.Research.Source.Generated.visco379

namespace LeapLib.Source.visco379
noncomputable section

theorem initial : Statement_initial := by
  intro E k e S P _ _ he hs hp
  have h : S/e = E+k := by rw [div_eq_iff he.ne', hs]; ring
  have j : P/e = E := by rw [div_eq_iff he.ne']; exact hp
  refine ⟨h, j, ?_, ?_⟩
  · rw [h, j]
    ring
  · rw [h]
    constructor <;> intro hx <;> linarith only [hx]

theorem monotone : Statement_monotone := by
  intro E k e r s hE hk he hr hrs hs
  have h₁ : E*e ≤ (E+k*r)*e := by
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hk.le hr)) he.le
  have h₂ : (E+k*r)*e ≤ (E+k*s)*e :=
    mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hrs hk.le]) he.le
  have h₃ : (E+k*s)*e ≤ (E+k)*e := by
    have h : k*s ≤ k := by
      have ht := mul_le_mul_of_nonneg_left hs hk.le
      rw [mul_one] at ht
      exact ht
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) he.le
  refine ⟨mul_nonneg hE he.le, h₁, h₂, h₃, ?_, ?_, ?_⟩
  · rw [mul_neg, mul_neg]
    exact neg_le_neg h₂
  · rw [mul_neg, mul_neg]
    exact neg_le_neg h₁
  · intro h
    have ht := mul_lt_mul_of_pos_left h hk
    exact mul_lt_mul_of_pos_right (by linarith only [ht]) he

theorem clock : Statement_clock := by
  intro k q a b r s t τ c x y _ hr hr' hs hs' ht hτ hc hx hy
  have hd := mul_pos hc hτ
  refine ⟨?_, mul_nonneg hr hs, ?_, (div_eq_div_iff hd.ne' hτ.ne').2 ?_, ?_⟩
  · rw [hy, hx]
    ring
  · have h := mul_le_mul_of_nonneg_left hs' hr
    rw [mul_one] at h
    exact h.trans hr'
  · ring
  · intro h
    apply (div_lt_div_iff₀ hd hτ).2
    apply mul_lt_mul_of_pos_left _ ht
    have h' := mul_lt_mul_of_pos_right h hτ
    rw [one_mul] at h'
    exact h'

theorem ramp : Statement_ramp := by
  intro E k e x r S _ hk he hx _ hr hd hs
  have ht : S/e = E + k*((1-r)/x) := by rw [div_eq_iff he.ne', hs]; ring
  have hl : r < (1-r)/x := by
    apply (lt_div_iff₀ hx).2
    rw [add_mul, one_mul, mul_comm x r] at hr
    linarith only [hr]
  have hu : (1-r)/x < 1 := by rw [div_lt_iff₀ hx, one_mul]; exact hd
  refine ⟨ht, ?_, ?_⟩
  · rw [ht]
    linarith only [mul_lt_mul_of_pos_left hl hk]
  · rw [ht]
    have h := mul_lt_mul_of_pos_left hu hk
    rw [mul_one] at h
    linarith only [h]

theorem «return» : Statement_return := by
  intro E k e r s q S _ hk he _ hr hs hs' hq hx
  have ht : S = -(k*e*(1-r)) := by rw [hx, hq]; ring
  have hp := mul_pos (mul_pos hk he) (sub_pos.mpr hr)
  have hn : S < 0 := by rw [ht]; linarith only [hp]
  refine ⟨ht, hn, ?_, mul_nonpos_of_nonneg_of_nonpos hs hn.le⟩
  apply sub_nonneg.mp
  have h : s*S-S = (s-1)*S := by ring
  rw [h]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs') hn.le

theorem history : Statement_history := by
  intro E k e a r q p X Y _ _ hr _ hx hy
  have he : X-Y = r*(q-p) := by rw [hx, hy]; ring
  refine ⟨?_, he, ?_⟩
  · constructor <;> intro h <;> linarith only [h]
  · constructor
    · intro h
      rw [h, sub_self] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hr.ne')
    · intro h
      rw [hx, hy, h]

theorem «parallel» : Statement_parallel := by
  intro P A B r s X Y Z ha hb _ _ _ _ hd hx hy hz
  have he : (X-P)*(Z-P)-(Y-P)^2 = A*B*(r-s)^2 := by rw [hx, hy, hz]; ring
  refine ⟨he, ?_⟩
  apply sub_pos.mp
  rw [he]
  exact mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))

theorem series : Statement_series := by
  intro k η t x r S e hk hη _ hs hr hx hd he
  have h₁ : S/k*k = S := (eq_div_iff hk.ne').1 rfl
  have h₂ : S*t/η*k = S*x := by
    have ht : S*t/η*η = S*t := (eq_div_iff hη.ne').1 rfl
    apply mul_left_cancel₀ hη.ne'
    calc
      η*(S*t/η*k) = S*t/η*η*k := by ring
      _ = S*(t*k) := by rw [ht]; ring
      _ = η*(S*x) := by rw [← hx]; ring
  have h : e/S = (1+x)/k := by
    apply (div_eq_div_iff hs.ne' hk.ne').2
    rw [he, add_mul, h₁, h₂]
    ring
  refine ⟨h, ?_⟩
  rw [h]
  apply (div_lt_div_iff₀ hk (mul_pos hk hr)).2
  calc
    (1+x)*(k*r) = ((1+x)*r)*k := by ring
    _ < 1*k := mul_lt_mul_of_pos_right hd hk

theorem retard : Statement_retard := by
  intro E k τ T r C D J hE hk ht hr hs he hc hd hj
  have hp := add_pos hE hk
  have h₁ : T = τ + τ*k/E := by
    rw [add_comm τ, ← sub_eq_iff_eq_add]
    apply (eq_div_iff hE.ne').2
    calc
      (T-τ)*E = E*T-E*τ := by ring
      _ = τ*k := by rw [he]; ring
  have h₂ : C < D := by
    rw [hc, hd, div_lt_div_iff₀ hp hE, one_mul, one_mul]
    linarith only [hk]
  have h₃ : J-C = (1-r)*(D-C) := by rw [hj]; ring
  refine ⟨h₁, ?_, h₂, ?_, ?_, h₃⟩
  · rw [h₁]
    linarith only [div_pos (mul_pos ht hk) hE]
  · apply sub_nonneg.mp
    rw [h₃]
    exact mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h₂.le)
  · rw [hj]
    exact sub_le_self _ (mul_nonneg hr (sub_nonneg.mpr h₂.le))

theorem storage : Statement_storage := by
  intro k η q w v r hk hη hr hs hv
  have he : q^2/(2*k) - (r*q)^2/(2*k) = q^2*(1-r^2)/(2*k) := by ring
  refine ⟨?_, div_nonneg (sq_nonneg q) hη.le, he, ?_⟩
  · rw [hv]
    ring
  · have hp : 0 ≤ 1-r^2 := by
      have ht : 1-r^2 = (1-r)*(1+r) := by ring
      rw [ht]
      exact mul_nonneg (sub_nonneg.mpr hs) (add_nonneg (by norm_num) hr)
    rw [he]
    exact div_nonneg (mul_nonneg (sq_nonneg q) hp) (mul_nonneg (by norm_num) hk.le)

theorem «explicit» : Statement_explicit := by
  intro a q w ha hq hw
  have he : w^2-q^2 = a*(a-2)*q^2 := by rw [hw]; ring
  have ht : w^2-q^2 = (a*q^2)*(a-2) := by rw [he]; ring
  have hp := mul_pos ha (sq_pos_of_ne_zero hq.ne')
  refine ⟨?_, he, ?_, ?_⟩
  · rw [hw]
    constructor
    · intro h
      exact lt_of_not_ge fun bad =>
        (not_le_of_gt h) (mul_nonneg (sub_nonneg.mpr bad) hq.le)
    · intro h
      exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hq
  · rw [← sub_nonpos, ht]
    constructor
    · intro h
      exact le_of_not_gt fun bad => (not_le_of_gt (mul_pos hp (sub_pos.mpr bad))) h
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)
  · rw [← sub_eq_zero, ht]
    constructor
    · intro h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp.ne')
    · intro h
      rw [h, sub_self, mul_zero]

theorem «implicit» : Statement_implicit := by
  intro a q w z ha hq hw hz
  have h₁ : 0 < 1+a := add_pos (by norm_num) ha
  have h₂ : 0 < (1+a/2)^2 := by
    have hp : 0 < 1+a/2 := add_pos (by norm_num) (div_pos ha (by norm_num))
    exact sq_pos_of_ne_zero hp.ne'
  have hf : w = q/(1+a) := (eq_div_iff h₁.ne').2 (by rw [mul_comm, hw])
  have hh : z = q/(1+a/2)^2 := (eq_div_iff h₂.ne').2 (by rw [mul_comm, hz])
  have he : (1+a/2)^2 - (1+a) = a^2/4 := by ring
  refine ⟨hf, hh, he, ?_, ?_, ?_⟩
  · rw [hh]
    exact div_pos hq h₂
  · rw [hf, hh, div_lt_div_iff₀ h₂ h₁]
    apply mul_lt_mul_of_pos_left _ hq
    apply sub_pos.mp
    rw [he]
    exact div_pos (sq_pos_of_ne_zero ha.ne') (by norm_num)
  · rw [hf, div_lt_iff₀ h₁, mul_add, mul_one]
    linarith only [mul_pos hq ha]

theorem trapezoid : Statement_trapezoid := by
  intro a r ha hr
  have hd : 0 < 2+a := add_pos (by norm_num) ha
  have hp := sq_pos_of_ne_zero hd.ne'
  have ht : r = (2-a)/(2+a) := (eq_div_iff hd.ne').2 (by rw [mul_comm, hr])
  have he : 1-r^2 = 8*a/(2+a)^2 := by
    apply (eq_div_iff hp.ne').2
    calc
      (1-r^2)*(2+a)^2 = (2+a)^2 - ((2+a)*r)^2 := by ring
      _ = 8*a := by rw [hr]; ring
  refine ⟨ht, ?_, he, ?_⟩
  · rw [ht, le_div_iff₀ hd, zero_mul, sub_nonneg]
  · apply sub_pos.mp
    rw [he]
    exact div_pos (mul_pos (by norm_num) ha) hp

theorem detect : Statement_detect := by
  intro P A r X Y Z _ ha _ hr hx hy hz
  have h₁ : X-Y = A*(1-r) := by rw [hx, hy]; ring
  have h₂ : X-2*Y+Z = A*(1-r)^2 := by rw [hx, hy, hz]; ring
  have hp : 0 < X-Y := by rw [h₁]; exact mul_pos ha (sub_pos.mpr hr)
  have hq : 0 < X-2*Y+Z := by
    rw [h₂]
    exact mul_pos ha (sq_pos_of_ne_zero (sub_pos.mpr hr).ne')
  refine ⟨h₁, h₂, hp, hq, (eq_div_iff hp.ne').2 ?_, (eq_div_iff hq.ne').2 ?_⟩
  · rw [hx, hy, hz]
    ring
  · rw [hx, hy, hz]
    ring

theorem predict : Statement_predict := by
  intro X Y Z W r T hxy _ _ hr hs
  have hd := sub_pos.mpr hxy
  have he : (Z-W)*(X-Y) = (Y-Z)^2 := by
    calc
      (Z-W)*(X-Y) = (Y-Z)*(r*(X-Y)) := by rw [hs]; ring
      _ = (Y-Z)^2 := by rw [← hr]; ring
  have hp : (X-Y)*(Z-T)-(Y-Z)^2 = (X-Y)*(W-T) := by rw [← he]; ring
  refine ⟨?_, hp, ?_⟩
  · have ht := (eq_div_iff hd.ne').2 he
    rw [← ht]
    ring
  · rw [hp]
    constructor
    · intro h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd.ne')).symm
    · intro h
      rw [h, sub_self, mul_zero]

theorem scaling : Statement_scaling := by
  intro E k η e r c D hE hk _ he _ hr hc hd
  have hp := add_pos_of_nonneg_of_pos hE hk
  have hx : 0 < (c*E+c*k)*e := by rw [← mul_add]; exact mul_pos (mul_pos hc hp) he
  have hm := (eq_div_iff hp.ne').1 hd
  refine ⟨(div_eq_div_iff (mul_pos hc hk).ne' hk.ne').2 ?_, ?_,
    (div_eq_div_iff (sub_pos.mpr hr).ne' hp.ne').2 ?_, ?_⟩
  · ring
  · rw [hd]
    apply (div_eq_div_iff hx.ne' hp.ne').2
    ring
  · rw [sub_mul, hm]
    ring
  · intro hne h
    have ht : (c-1)*((E+k)*e) = 0 := by
      calc
        (c-1)*((E+k)*e) = (c*E+c*k)*e-(E+k)*e := by ring
        _ = 0 := by rw [h, sub_self]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (mul_pos hp he).ne' ht

theorem deform : Statement_deform := by
  intro E k a b r X Y d hE hk ha hb _ _ hx hy
  have hp := add_pos_of_nonneg_of_pos hE hk
  have hd : a*(Y+d)-b*X = a*d := by rw [hx, hy]; ring
  refine ⟨(div_eq_div_iff ha hb).2 ?_, (div_eq_div_iff (mul_ne_zero hp.ne' ha)
    (mul_ne_zero hp.ne' hb)).2 ?_, hd, ?_⟩
  · rw [hx, hy]
    ring
  · rw [hx, hy]
    ring
  · rw [← sub_eq_zero, hd]
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left ha
    · intro h
      rw [h, mul_zero]

theorem relaxfit : Statement_relaxfit := by
  intro P q r R X Y hq hr hh hR hx hy
  have hs := sub_pos.mpr (lt_of_le_of_lt hh hR)
  refine ⟨?_, ?_, (eq_div_iff hs.ne').2 ?_, (le_div_iff₀ (sub_pos.mpr hR)).2 ?_⟩
  · rw [hy]
    linarith only [mul_pos hr hq]
  · rw [hy, hx]
    have h := mul_lt_mul_of_pos_right (lt_of_le_of_lt hh hR) hq
    rw [one_mul] at h
    linarith only [h]
  · rw [hx, hy]
    ring
  · apply sub_nonneg.mp
    have he : (X-Y)*R - (Y-P)*(1-R) = (R-r)*q := by rw [hx, hy]; ring
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr hh) hq.le

theorem delay : Statement_delay := by
  intro P A d r X Y ha hd hd' _ _ hx hy
  have ht : X-P = A*d := by rw [hx]; ring
  have hp : 0 < X-P := by rw [ht]; exact mul_pos ha hd
  refine ⟨hp, ?_, (div_eq_iff hp.ne').2 ?_, ?_⟩
  · rw [ht]
    have h := mul_lt_mul_of_pos_left hd' ha
    rw [mul_one] at h
    exact h
  · rw [hy, ht]
    ring
  · intro c hc _
    have h : A*d/c*c = A*d := (eq_div_iff hc.ne').1 rfl
    refine ⟨A*d/c, div_pos (mul_pos ha hd) hc, ?_, ?_⟩
    · rw [h, hx]
    · rw [h, hy]

theorem modulus : Statement_modulus := by
  intro E k x u v _ hk hx hu hv
  have hd : 0 < 1+x^2 := add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg x)
  have hxv := sub_eq_zero.mp hu
  have hp : v*(1+x^2) = k*x := by
    calc
      v*(1+x^2) = v+x*u := by rw [hxv]; ring
      _ = k*x := hv
  have ht : u = k*x^2/(1+x^2) := by
    apply (eq_div_iff hd.ne').2
    calc
      u*(1+x^2) = x*(v*(1+x^2)) := by rw [hxv]; ring
      _ = k*x^2 := by rw [hp]; ring
  have hw := (eq_div_iff hd.ne').2 hp
  refine ⟨?_, hw, ?_, ?_, ?_, ?_⟩
  · rw [ht]
  · rw [ht]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hk.le (sq_nonneg x)) hd.le)
  · have h : u < k := by
      rw [ht, div_lt_iff₀ hd, mul_add, mul_one]
      linarith only [hk]
    linarith only [h]
  · rw [hw]
    exact div_nonneg (mul_nonneg hk.le hx) hd.le
  · calc
      u^2+v^2 = v*(v+x*u) := by rw [hxv]; ring
      _ = k*u := by rw [hv, hxv]; ring

theorem cycle : Statement_cycle := by
  intro E k A x y u L M _ hk ha hx hy hxy hl hm hu
  have h₁ : (x+y)*L = k := by
    apply mul_left_cancel₀ hx.ne'
    calc
      x*((x+y)*L) = L*(x*y+x^2) := by ring
      _ = x*k := by rw [hxy, hl]; ring
  have h₂ : (x+y)*M = k := by
    apply mul_left_cancel₀ hy.ne'
    calc
      y*((x+y)*M) = M*(x*y+y^2) := by ring
      _ = y*k := by rw [hxy, hm]; ring
  have he : L = M := mul_left_cancel₀ (add_pos hx hy).ne' (h₁.trans h₂.symm)
  have hp : 0 < L := by
    have hd : 0 < 1+x^2 := add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg x)
    rw [(eq_div_iff hd.ne').2 hl]
    exact div_pos (mul_pos hk hx) hd
  have hd : 0 < 2*k := mul_pos (by norm_num) hk
  have ht : (u*A)^2/(2*k)*(2*k) = (u*A)^2 := (eq_div_iff hd.ne').1 rfl
  have hgap : (E+u)*A^2/2 - (E*A^2/2 + (u*A)^2/(2*k)) = (L*A)^2/(2*k) := by
    apply (eq_div_iff hd.ne').2
    rw [sub_mul, add_mul (E*A^2/2), ht]
    calc
      (E+u)*A^2/2*(2*k) - (E*A^2/2*(2*k) + (u*A)^2) = k*u*A^2-(u*A)^2 := by ring
      _ = (L*A)^2 := by rw [← hu]; ring
  refine ⟨he, by rw [he], mul_pos hp (sq_pos_of_ne_zero ha.ne'), hgap, ?_⟩
  apply sub_pos.mp
  rw [hgap]
  exact div_pos (sq_pos_of_ne_zero (mul_pos hp ha).ne') hd

theorem confidence : Statement_confidence := by
  intro F A p q f a _ hf hq
  have hg : q < A ↔ ∀ z : ℚ, |z-A| ≤ q → 0 < z := by
    constructor
    · intro h z hz
      have hu := (abs_le.mp hz).1
      linarith only [hu, h]
    · intro h
      apply sub_pos.mp
      apply h
      have he : A-q-A = -q := by ring
      rw [he, abs_neg, abs_of_nonneg hq] <;> exact le_rfl
  refine ⟨hg, ?_⟩
  intro hQ hF hA
  have ha := hg.mp hQ a hA
  have hb := add_pos_of_pos_of_nonneg (lt_of_le_of_lt hq hQ) hq
  obtain ⟨h₁,h₂⟩ := abs_le.mp hF
  obtain ⟨h₃,h₄⟩ := abs_le.mp hA
  have hlo : F-p ≤ f := by linarith only [h₁]
  have hhi : f ≤ F+p := by linarith only [h₂]
  have hmin : A-q ≤ a := by linarith only [h₃]
  have hmax : a ≤ A+q := by linarith only [h₄]
  have hp := sub_nonneg.mpr hf
  refine ⟨ha, (div_le_div_iff₀ hb ha).2 ?_, (div_le_div_iff₀ ha (sub_pos.mpr hQ)).2 ?_⟩
  · exact (mul_le_mul_of_nonneg_left hmax hp).trans (mul_le_mul_of_nonneg_right hlo hb.le)
  · exact (mul_le_mul_of_nonneg_left hmin (hp.trans hlo)).trans (mul_le_mul_of_nonneg_right hhi ha.le)

theorem transverse : Statement_transverse := by
  intro F A B s ha hb _ hs
  have ht : F/A*A = F := (eq_div_iff ha.ne').1 rfl
  have he : F/B = s*(F/A) := by
    apply (div_eq_iff hb.ne').2
    calc
      F = F/A*(B*s) := by rw [hs, ht]
      _ = s*(F/A)*B := by ring
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    ring
  · intro hf h
    have hp := mul_lt_mul_of_pos_right h (div_pos hf ha)
    rw [one_mul, ← he] at hp
    exact hp

theorem replicate : Statement_replicate := by
  intro P A r d b Y Z W _ _ _ _ hd hb hy hz hw
  have he : P + r*(Y-P) = Z := by rw [hy, hz]; ring
  have ht : W-Z = d+b*r^2 := by rw [hz, hw]; ring
  have hp := mul_nonneg hb (sq_nonneg r)
  refine ⟨he, by rw [he, ht], ?_, ?_⟩
  · rw [ht]
    exact le_add_of_nonneg_right hp
  · rw [he, ht]
    exact sq_pos_of_ne_zero (add_pos_of_pos_of_nonneg hd hp).ne'

end
end LeapLib.Source.visco379
