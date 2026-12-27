import LeapLib.Research.Source.Generated.resonance434

namespace LeapLib.Source.resonance434
noncomputable section

theorem work : Statement_work := by
  intro m b k x v a f _ hb _ he
  have h : m*v*a+k*x*v = f*v-b*v^2 := by rw [← he]; ring
  have hu : m*v*a+k*x*v ≤ f*v := by linarith only [h, mul_nonneg hb (sq_nonneg v)]
  refine ⟨h, hu, fun hneg => lt_of_le_of_lt hu hneg, ?_⟩
  intro hp hv
  linarith only [h, mul_pos hp (sq_pos_of_ne_zero hv)]

theorem loss : Statement_loss := by
  intro m b k h x v X V z w f E _ hb _ hh hz hw hx hv he
  have iden : E = h*(f*w-b*w^2) := by
    calc
      _ = (m*(V-v)*(v+V)+k*(X-x)*(x+X))/2 := by rw [he]; ring
      _ = h*(f*w-b*w^2) := by rw [← hw, ← hz, hx, hv]; ring
  have hu : E ≤ h*f*w := by
    linarith only [iden, mul_nonneg (mul_nonneg hh.le hb) (sq_nonneg w)]
  refine ⟨iden, hu, ?_, ?_⟩
  · intro h₀
    rw [h₀] at hu
    linarith only [hu]
  · intro hn
    have hc : f-b*w = E/(h*w) := (eq_div_iff (mul_ne_zero hh.ne' hn)).2 (by rw [iden]; ring)
    linarith only [hc]

theorem stepbias : Statement_stepbias := by
  intro m b k h x v X V E hm _ hk hh hx hv he
  have err : 2*m*E = -2*m*h*b*v^2+h^2*((k*x+b*v)^2+m*k*v^2) := by
    calc
      _ = (m*(V-v))^2+2*m*v*(m*(V-v))+m*k*(X^2-x^2) := by rw [he]; ring
      _ = -2*m*h*b*v^2+h^2*((k*x+b*v)^2+m*k*v^2) := by rw [hv, hx]; ring
  refine ⟨err, ?_, ?_⟩
  · intro h₀
    rw [err, h₀]
    ring
  · intro h₀ hn
    rw [h₀] at err
    apply lt_of_not_ge
    intro bad
    have hp := mul_pos (pow_pos hh 2) (mul_pos (pow_pos hk 2) (sq_pos_of_ne_zero hn))
    linarith only [err, hp, mul_nonpos_of_nonneg_of_nonpos hm.le bad]

theorem modified : Statement_modified := by
  intro k h x v X V J hk _ hv hx hj
  have hs : 4*J = (2*v-h*k*x)^2+k*(4-h^2*k)*x^2 := by rw [hj]; ring
  refine ⟨by rw [hx, hv, hj]; ring, hs, ?_⟩
  intro hu hn
  by_cases hc : x = 0
  · have hne := hn.resolve_left (by intro hne; exact hne hc)
    rw [hc] at hj
    linarith only [hj, sq_pos_of_ne_zero hne]
  · have hp := mul_pos (mul_pos hk (sub_pos.mpr hu)) (sq_pos_of_ne_zero hc)
    linarith only [hs, hp, sq_nonneg (2*v-h*k*x)]

theorem decay : Statement_decay := by
  intro m b k a w X Y v hm _ _ hw hb hk hv
  refine ⟨by rw [← hb, ← hk]; ring, by rw [← hb]; ring, ?_, ?_⟩
  · constructor
    · intro hy
      rw [hv, hy]
      ring
    · intro h
      have hh : w*Y = 0 := by linarith only [hv, h]
      exact (mul_eq_zero.mp hh).resolve_left hw.ne'
  · rw [← hb, ← hk]
    linarith only [mul_pos (pow_pos hm 2) (pow_pos hw 2)]

theorem critical : Statement_critical := by
  intro m b k u hm _ _
  have h : 4*m*(m*u^2+b*u+k) = (2*m*u+b)^2+4*m*k-b^2 := by ring
  have hp : 0 < 2*m := by linarith only [hm]
  refine ⟨h, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro he
    rw [he.1, he.2] at h
    exact ⟨by linarith only [h], (eq_div_iff hp.ne').2 (by linarith only [he.2])⟩
  · intro he
    have hu := (eq_div_iff hp.ne').1 he.2
    have hz : 2*m*u+b = 0 := by linarith only [hu]
    rw [hz] at h
    refine ⟨?_, hz⟩
    apply mul_left_cancel₀ hm.ne'
    linarith only [h, he.1]
  · intro he
    have hz : (u+2)*(2*u+1) = 0 := by linarith only [he]
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · exact Or.inl (by linarith only [h₁])
    · exact Or.inr (by linarith only [h₂])
  · intro he
    rcases he with ha | ha <;> rw [ha] <;> norm_num

theorem logdrop : Statement_logdrop := by
  intro m b k a w T l q hm _ _ _ ht hb hk hl hq
  refine ⟨(div_eq_div_iff hm.ne' ht.ne').2 ?_, (div_eq_div_iff hm.ne' (pow_pos ht 2).ne').2 ?_, ?_⟩
  · rw [← hb, hl]
    ring
  · rw [← hk, hq, hl]
    ring
  · intro s hs
    have hp := mul_pos hs hm
    exact ⟨(div_eq_div_iff hp.ne' hm.ne').2 (by ring), (div_eq_div_iff hp.ne' hm.ne').2 (by ring)⟩

theorem forced : Statement_forced := by
  intro A B F D P Q h hd hp hq
  have hpos : 0 < D := by
    rcases h with ha | hb
    · linarith only [hd, sq_pos_of_ne_zero ha, sq_nonneg B]
    · linarith only [hd, sq_pos_of_ne_zero hb, sq_nonneg A]
  refine ⟨hpos, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hpos.ne'
    calc
      _ = A*(P*D)-B*(Q*D) := by ring
      _ = F*D := by rw [hp, hq, hd]; ring
  · apply mul_right_cancel₀ hpos.ne'
    calc
      _ = B*(P*D)+A*(Q*D) := by ring
      _ = 0*D := by rw [hp, hq]; ring
  · intro p q hf hz
    constructor
    · apply mul_right_cancel₀ hpos.ne'
      calc
        _ = A*(A*p-B*q)+B*(B*p+A*q) := by rw [hd]; ring
        _ = P*D := by rw [hf, hz, hp]; ring
    · apply mul_right_cancel₀ hpos.ne'
      calc
        _ = -B*(A*p-B*q)+A*(B*p+A*q) := by rw [hd]; ring
        _ = Q*D := by rw [hf, hz, hq]; ring

theorem norm : Statement_norm := by
  intro A B F D P Q S hd hf hz hs
  have h : D*S = F^2 := by
    calc
      _ = (A*P-B*Q)^2+(B*P+A*Q)^2 := by rw [hd, hs]; ring
      _ = F^2 := by rw [hf, hz]; ring
  have zer : F^2 = 0 → F = 0 := by
    intro h₀
    by_contra bad
    linarith only [h₀, sq_pos_of_ne_zero bad]
  refine ⟨h, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro he
    constructor
    · by_contra bad
      linarith only [he, hd, sq_pos_of_ne_zero bad, sq_nonneg B]
    · by_contra bad
      linarith only [he, hd, sq_pos_of_ne_zero bad, sq_nonneg A]
  · intro he
    rw [hd, he.1, he.2]
    norm_num
  · intro he
    rw [he] at h
    exact zer (by linarith only [h])
  · intro hp
    refine ⟨(eq_div_iff hp.ne').2 (by linarith only [h]), ⟨?_, ?_⟩⟩
    · intro he
      rw [he] at h
      exact zer (by linarith only [h])
    · intro he
      rw [he] at h
      apply mul_left_cancel₀ hp.ne'
      linarith only [h]

theorem phase : Statement_phase := by
  intro m b k w F P Q _ hb hw hf hk hp hq
  rw [hk] at hp hq
  have hh := mul_pos hb hw
  have hz : P = 0 := by
    apply mul_left_cancel₀ hh.ne'
    linarith only [hq]
  have he : -w*Q = F/b := (eq_div_iff hb.ne').2 (by linarith only [hp])
  exact ⟨hz, (eq_div_iff hh.ne').2 (by linarith only [hp]), he, by rw [he]; exact div_pos hf hb⟩

theorem peak : Statement_peak := by
  intro m b k p y hm hb _ hp
  have h : ((k-m*y)^2+b^2*y)-((k-m*p)^2+b^2*p) = m^2*(y-p)^2 := by
    calc
      _ = m^2*(y-p)^2+(y-p)*(2*m^2*p-(2*m*k-b^2)) := by ring
      _ = m^2*(y-p)^2 := by rw [hp]; ring
  have hs := pow_pos hm 2
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · intro hu
    linarith only [hp, mul_pos hs hu]
  · intro hu
    apply lt_of_not_ge
    intro bad
    linarith only [hu, hp, mul_nonpos_of_nonneg_of_nonpos hs.le bad]
  · intro hu
    refine ⟨by linarith only [sq_nonneg (k-m*p), mul_pos (pow_pos hb 2) hu], ?_⟩
    intro hn
    linarith only [h, mul_pos hs (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]

theorem edge : Statement_edge := by
  intro m b k F y hm hk hf hy hb
  have h : ((k-m*y)^2+b^2*y)-k^2 = m^2*y^2+(b^2-2*m*k)*y := by ring
  have hu : k^2 < (k-m*y)^2+b^2*y := by
    linarith only [h, mul_pos (pow_pos hm 2) (pow_pos hy 2), mul_nonneg (sub_nonneg.mpr hb) hy.le]
  have hp := pow_pos hk 2
  exact ⟨h, hu, (div_lt_div_iff₀ (hp.trans hu) hp).2 (mul_lt_mul_of_pos_left hu (pow_pos hf 2))⟩

theorem conflict : Statement_conflict := by
  intro w X Y hw hx hy
  rw [hw] at hx
  have h₁ : X = 5000/1193 := by linarith only [hx]
  have h₂ : Y = 4 := by linarith only [hy]
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩
  · rw [h₁, h₂]
    norm_num
  · rw [hw, h₁]
    norm_num
  · rw [hw, h₁, h₂]
    norm_num

theorem ranking : Statement_ranking := by
  intro m b k n d p hm hb _ hn hd hp
  have hs := pow_pos hm 2
  have ht := pow_pos hb 2
  have hu : m^2*n = m*k := by rw [← hn]; ring
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply lt_of_not_ge
    intro bad
    linarith only [hp, hd, ht, mul_le_mul_of_nonneg_left bad hs.le]
  · apply lt_of_not_ge
    intro bad
    linarith only [hu, hd, ht, mul_le_mul_of_nonneg_left bad hs.le]
  · apply mul_left_cancel₀ hs.ne'
    linarith only [hp, hd, hu]
  · intro h
    linarith only [hp, mul_pos hs h]
  · intro h
    apply lt_of_not_ge
    intro bad
    linarith only [hp, h, mul_nonpos_of_nonneg_of_nonpos hs.le bad]
  · intro h
    linarith only [hd, mul_pos hs h]
  · intro h
    apply lt_of_not_ge
    intro bad
    linarith only [hd, h, mul_nonpos_of_nonneg_of_nonpos hs.le bad]

theorem power : Statement_power := by
  intro m b k F y D S P _ hb _ hf hy hd hs hp
  have hD : 0 < D := by linarith only [hd, sq_nonneg (k-m*y), mul_pos (pow_pos hb 2) hy]
  have hu : 0 < 2*D := by linarith only [hD]
  have hv : 0 < 2*b := by linarith only [hb]
  have hF := pow_pos hf 2
  have he : P = b*y*F^2/(2*D) := by
    apply (eq_div_iff hu.ne').2
    calc
      _ = (2*P)*D := by ring
      _ = b*y*(S*D) := by rw [hp]; ring
      _ = b*y*F^2 := by rw [hs]
  refine ⟨he, ?_, ?_⟩
  · rw [he, div_le_div_iff₀ hu hv, hd]
    linarith only [mul_nonneg hF.le (sq_nonneg (k-m*y))]
  · rw [he, div_eq_div_iff hu.ne' hv.ne', hd]
    constructor
    · intro h
      by_contra bad
      have h₀ := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm bad))
      linarith only [h, mul_pos hF h₀]
    · intro h
      rw [h]
      ring

theorem width : Statement_width := by
  intro m b k p q hm hb _ hp hq hl hu
  have he : m*(q-p) = b := by
    apply mul_right_cancel₀ (add_pos hp hq).ne'
    linarith only [hl, hu]
  have h : q-p = b/m := (eq_div_iff hm.ne').2 (by linarith only [he])
  have hh : k-m*q^2 = -(b*q) := by linarith only [hu]
  refine ⟨by rw [hl]; ring, by rw [hh]; ring, sub_pos.mp ?_, (eq_div_iff hm.ne').2 ?_, h⟩
  · rw [h]
    exact div_pos hb hm
  · rw [← he] at hl
    linarith only [hl]

theorem displacement : Statement_displacement := by
  intro z s M hz hu hs hm
  have hp : 0 < 4*z*(1-z) := mul_pos (mul_pos (by norm_num) hz) (by linarith only [hu])
  have hh : 0 < 1-2*z := by linarith only [hu]
  rw [hs] at hm
  have he : M-1 = (1-2*z)^2/(4*z*(1-z)) :=
    (eq_div_iff hp.ne').2 (by linarith only [hm])
  refine ⟨(eq_div_iff hp.ne').2 (by linarith only [hm]), he, sub_pos.mp ?_⟩
  rw [he]
  exact div_pos (pow_pos hh 2) hp

theorem inverse : Statement_inverse := by
  intro m k b w F P Q S _ hw hf hs hp hq ht
  have h₁ : k-m*w^2 = F*P/S := by
    apply (eq_div_iff hs.ne').2
    calc
      _ = ((k-m*w^2)*P-b*w*Q)*P+(b*w*P+(k-m*w^2)*Q)*Q := by rw [ht]; ring
      _ = F*P := by rw [hp, hq]; ring
  have hh := mul_pos hw hs
  have h₂ : b = -F*Q/(w*S) := by
    apply (eq_div_iff hh.ne').2
    calc
      _ = (b*w*P+(k-m*w^2)*Q)*P-((k-m*w^2)*P-b*w*Q)*Q := by rw [ht]; ring
      _ = -F*Q := by rw [hp, hq]; ring
  refine ⟨h₁, h₂, by linarith only [h₁], ?_⟩
  rw [h₂, lt_div_iff₀ hh]
  constructor
  · intro h
    apply lt_of_not_ge
    intro bad
    linarith only [h, mul_nonneg hf.le bad]
  · intro h
    linarith only [mul_neg_of_pos_of_neg hf h]

theorem pair : Statement_pair := by
  intro m k y z A B e f _ hyz ha hb
  have hd := sub_pos.mpr hyz
  have hh : 0 < (z-y)/2 := by linarith only [hd]
  have h₁ : ((A+e)-(B+f))/(z-y)*(z-y) = (A+e)-(B+f) := (eq_div_iff hd.ne').1 rfl
  have h₂ : (e-f)/(z-y)*(z-y) = e-f := (eq_div_iff hd.ne').1 rfl
  exact ⟨(eq_div_iff hd.ne').2 (by linarith only [ha, hb]),
    (eq_div_iff hd.ne').2 (by rw [ha, hb]; ring),
    (eq_div_iff hd.ne').2 (by linarith only [ha, hb, h₁]),
    (div_eq_iff hh.ne').2 (by linarith only [h₂])⟩

theorem sample : Statement_sample := by
  intro m b k F p y z A B X Y hm hf _ hyz hp ha hb hA hB hx hy
  have hu : B-A = m^2*(z-y)*(y+z-2*p) := by
    calc
      _ = (z-y)*(m^2*(y+z)-(2*m*k-b^2)) := by rw [hb, ha]; ring
      _ = m^2*(z-y)*(y+z-2*p) := by rw [← hp]; ring
  have hd := mul_pos hA hB
  have hpos := mul_pos (mul_pos (pow_pos hf 2) (pow_pos hm 2)) (sub_pos.mpr hyz)
  have he : X-Y = F^2*m^2*(z-y)*(y+z-2*p)/(A*B) := by
    apply (eq_div_iff hd.ne').2
    calc
      _ = (X*A)*B-(Y*B)*A := by ring
      _ = F^2*(B-A) := by rw [hx, hy]; ring
      _ = F^2*m^2*(z-y)*(y+z-2*p) := by rw [hu]; ring
  refine ⟨he, ?_⟩
  rw [← sub_pos, he, lt_div_iff₀ hd]
  constructor
  · intro h
    apply lt_of_not_ge
    intro bad
    linarith only [h, mul_le_mul_of_nonneg_left bad hpos.le]
  · intro h
    linarith only [mul_pos hpos (sub_pos.mpr h)]

theorem scaling : Statement_scaling := by
  intro m b k F w x v a s D hs hd he
  have h₁ : ((s*k)-(s*m)*w^2)^2+(s*b)^2*w^2 = s^2*D := by rw [he]; ring
  refine ⟨⟨?_, ?_⟩, ?_, by ring⟩
  · intro h
    apply mul_left_cancel₀ hs.ne'
    linarith only [h]
  · intro h
    rw [← h]
    ring
  · rw [h₁]
    apply (div_eq_div_iff (mul_pos (pow_pos hs 2) hd).ne' hd.ne').2
    ring

theorem units : Statement_units := by
  intro q f w hf hl hu hw
  have hp : 0 < q := by linarith only [hl]
  have ha : 39 < q^2 := by
    have h := mul_le_mul_of_nonneg_left hl hp.le
    linarith only [h, hl]
  have hb : q^2 < 40 := by
    have h := mul_le_mul_of_nonneg_left hu hp.le
    linarith only [h, hu]
  have he : w^2 = q^2*f^2 := by rw [hw]; ring
  exact ⟨he, by rw [he]; exact mul_lt_mul_of_pos_right ha (pow_pos hf 2),
    by rw [he]; exact mul_lt_mul_of_pos_right hb (pow_pos hf 2)⟩

theorem nopeak : Statement_nopeak := by
  intro m k b d p hm _ _ hl hu hd hp
  have hs := pow_pos hm 2
  refine ⟨?_, ?_, ?_⟩
  · apply lt_of_not_ge
    intro bad
    linarith only [hd, hu, mul_nonpos_of_nonneg_of_nonpos hs.le bad]
  · apply le_of_not_gt
    intro bad
    linarith only [hp, hl, mul_pos hs bad]
  · intro h₁ h₂ h₃
    rw [h₁, h₂, h₃] at hd hp
    exact ⟨by linarith only [hd], by linarith only [hp]⟩

theorem tolerance : Statement_tolerance := by
  intro l u K hl hlu hk
  have mon : ∀ a b : ℚ, 0 ≤ a → a ≤ b → a^2 ≤ b^2 := by
    intro a b ha hab
    linarith only [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha (ha.trans hab))]
  have witness : 0 < u → l^2 < K → ∃ a : ℚ, l ≤ a ∧ a ≤ u ∧ 0 < a ∧ a^2 < K := by
    intro hu hsmall
    by_cases hp : 0 < l
    · exact ⟨l, le_refl l, hlu, hp, hsmall⟩
    · have hz : l = 0 := le_antisymm (le_of_not_gt hp) hl
      have hd := add_pos hk (pow_pos hu 2)
      have h₁ : 0 < K*u/(K+u^2) := div_pos (mul_pos hk hu) hd
      have h₂ : K*u/(K+u^2) ≤ u := by
        apply (div_le_iff₀ hd).2
        linarith only [pow_pos hu 3]
      have h₃ : K*u/(K+u^2)*u < K := by
        have he : K*u/(K+u^2)*(K+u^2) = K*u := (eq_div_iff hd.ne').1 rfl
        have h : K*u/(K+u^2)*u = (K*u^2)/(K+u^2) := by
          apply (eq_div_iff hd.ne').2
          calc
            _ = K*u/(K+u^2)*(K+u^2)*u := by ring
            _ = K*u^2 := by rw [he]; ring
        rw [h, div_lt_iff₀ hd]
        linarith only [pow_pos hk 2]
      refine ⟨K*u/(K+u^2), by rw [hz]; exact h₁.le, h₂, h₁, ?_⟩
      linarith only [h₃, mul_le_mul_of_nonneg_left h₂ h₁.le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact ⟨(h l (le_refl l) hlu).1, (h u hlu (le_refl u)).2⟩
  · intro h b h₁ h₂
    have hb := lt_of_lt_of_le h.1 h₁
    exact ⟨hb, lt_of_le_of_lt (mon b u hb.le h₂) h.2⟩
  · intro h
    by_cases hu : 0 < u
    · right
      apply le_of_not_gt
      intro bad
      rcases witness hu bad with ⟨a, h₁, h₂, h₃, h₄⟩
      exact h a h₁ h₂ ⟨h₃, h₄⟩
    · exact Or.inl (le_antisymm (le_of_not_gt hu) (hl.trans hlu))
  · intro h b h₁ h₂ hp
    rcases h with hz | hh
    · linarith only [hz, h₂, hp.1]
    · linarith only [hh, mon l b hl h₁, hp.2]
  · intro hu hsmall h
    rcases witness hu hsmall with ⟨a, h₁, h₂, h₃, h₄⟩
    rcases h with hz | hh
    · exact ⟨a, l, h₁, h₂, h₃, h₄, le_refl l, hlu, fun hp => by linarith only [hz, hp.1]⟩
    · exact ⟨a, u, h₁, h₂, h₃, h₄, hlu, le_refl u, fun hp => by linarith only [hh, hp.2]⟩

end
end LeapLib.Source.resonance434
