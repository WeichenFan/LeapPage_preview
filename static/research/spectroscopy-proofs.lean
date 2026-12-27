import LeapLib.Research.Source.Generated.spectroscopy442

namespace LeapLib.Source.spectroscopy442
noncomputable section

theorem balance : Statement_balance := by
  intro k x a b _ _
  have hd : 0 < 1+x^2 := by linarith only [sq_nonneg x]
  rw [eq_div_iff hd.ne', eq_div_iff hd.ne']
  constructor
  · rintro ⟨ha,hb⟩
    have h : b*(1+x^2) = k*x := by rw [ha] at hb; linarith only [hb]
    exact ⟨by rw [ha]; linarith only [congrArg (fun r : ℚ => x*r) h], h⟩
  · rintro ⟨ha,hb⟩
    have h : a = x*b := by
      apply mul_right_cancel₀ hd.ne'
      linarith only [ha, congrArg (fun r : ℚ => x*r) hb]
    exact ⟨h, by rw [h]; linarith only [hb]⟩

theorem elastic : Statement_elastic := by
  intro k x y hk hx hxy
  have hd : 0 < 1+x^2 := by linarith only [sq_nonneg x]
  have he : 0 < 1+y^2 := by linarith only [sq_nonneg y]
  refine ⟨?_, div_pos hk he, (div_lt_div_iff₀ he hd).2 ?_⟩
  · have h : k = k*x^2/(1+x^2)+k/(1+x^2) := by
      rw [← add_div, eq_div_iff hd.ne']
      ring
    linarith only [h]
  · have hp : 0 < y+x := by linarith only [hx,hxy]
    linarith only [mul_pos hk (mul_pos (sub_pos.mpr hxy) hp)]

theorem peak : Statement_peak := by
  intro k x hk _
  have hd : 0 < 1+x^2 := by linarith only [sq_nonneg x]
  have h2 : (0 : ℚ) < 2 := by norm_num
  rw [div_le_div_iff₀ hd h2, div_eq_div_iff hd.ne' h2.ne']
  refine ⟨by linarith only [mul_nonneg hk.le (sq_nonneg (x-1))], ?_⟩
  constructor
  · intro h
    by_contra hn
    linarith only [h, mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
  · intro h
    rw [h]
    ring

theorem symmetry : Statement_symmetry := by
  intro k x y v w hk _ _ hv hw
  have hd : 0 < (1+x^2)*(1+y^2) := by
    exact mul_pos (by linarith only [sq_nonneg x]) (by linarith only [sq_nonneg y])
  have h : (v-w)*((1+x^2)*(1+y^2)) = k*((x-y)*(1-x*y)) := by
    linarith only [congrArg (fun r : ℚ => r*(1+y^2)) hv, congrArg (fun r : ℚ => r*(1+x^2)) hw]
  have he : v = w ↔ x = y ∨ x*y = 1 := by
    constructor
    · intro h0
      have hz : (x-y)*(1-x*y) = 0 := by
        apply mul_left_cancel₀ hk.ne'
        linarith only [h, congrArg (fun r : ℚ => r*((1+x^2)*(1+y^2))) h0]
      rcases mul_eq_zero.mp hz with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2).symm
    · intro h0
      have hz : (x-y)*(1-x*y) = 0 := by
        rcases h0 with h1 | h2
        · rw [h1, sub_self, zero_mul]
        · rw [h2, sub_self, mul_zero]
      rw [hz, mul_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hd.ne')
  refine ⟨he, ?_⟩
  intro hxy
  rw [← he.mpr (Or.inr hxy)]
  calc
    x*v+y*v = y*(v*(1+x^2))+x*v*(1-x*y) := by ring
    _ = k*(x*y) := by
      have hzero : 1-x*y = 0 := by rw [hxy,sub_self]
      rw [hv,hzero]
      ring
    _ = k := by rw [hxy, mul_one]

theorem arc : Statement_arc := by
  intro e k x u v _ hk hx ha hv
  have hd : 0 < 1+x^2 := by linarith only [sq_nonneg x]
  have hp : 0 < v := by
    rw [(eq_div_iff hd.ne').2 hv]
    exact div_pos (mul_pos hk hx) hd
  refine ⟨hp, ?_⟩
  rw [ha]
  linarith only [congrArg (fun r : ℚ => r*v) hv]

theorem spectrum : Statement_spectrum := by
  intro p q x y k l a v hp hq _ _ hxy hk hl ha hv
  have h : (k+l)*a-a^2-v^2 = p*q*(x-y)^2 := by rw [hk,hl,ha,hv]; ring
  exact ⟨h, by linarith only [h, mul_pos (mul_pos hp hq) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]⟩

theorem phasor : Statement_phasor := by
  intro e p x u v he hp hx hu hv
  have h : u^2+v^2 = e^2+(2*e+p*(1+x^2))*(u-e) := by rw [hu,hv]; ring
  have h1 : 0 < 2*e+p*(1+x^2) := by
    linarith only [he, hp, mul_nonneg hp.le (sq_nonneg x)]
  have h2 : 0 < u-e := by linarith only [hu, mul_pos hp (pow_pos hx 2)]
  exact ⟨h, by linarith only [h, mul_pos h1 h2]⟩

theorem angle : Statement_angle := by
  intro e k x z he hk _ hz h
  have hb := add_pos he hk
  have hd (u : ℚ) : 0 < e+(e+k)*u^2 := add_pos_of_pos_of_nonneg he (mul_nonneg hb.le (sq_nonneg u))
  have diff : k*z*(e+(e+k)*x^2)-k*x*(e+(e+k)*z^2) = k*(e+k)*z*(x-z)^2 := by
    linarith only [congrArg (fun r : ℚ => k*(x-z)*r) h]
  refine ⟨diff, ?_⟩
  intro hn
  apply (div_lt_div_iff₀ (hd x) (hd z)).2
  linarith only [diff, mul_pos (mul_pos (mul_pos hk hb) hz) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]

theorem damping : Statement_damping := by
  intro x y a b e u v hx hxy ha hb he hu hv
  have hy := lt_of_lt_of_le hx hxy
  have hp : 0 < u-e := by linarith only [hu, mul_pos hx ha, mul_pos hy hb]
  have hq : 0 < u := by linarith only [he,hp]
  have hr : 0 < v := by rw [hv]; exact add_pos ha hb
  refine ⟨(div_le_div_iff₀ hy hp).2 ?_, (div_le_div_iff₀ hp hx).2 ?_, div_pos hr hq,
    (div_le_div_iff₀ hq hp).2 ?_, ?_⟩
  · rw [hv,hu]
    linarith only [mul_le_mul_of_nonneg_right hxy ha.le]
  · rw [hv,hu]
    linarith only [mul_le_mul_of_nonneg_right hxy hb.le]
  · linarith only [mul_nonneg hr.le he]
  · intro h
    apply (div_lt_div_iff₀ hq hp).2
    linarith only [mul_pos hr h]

theorem passivity : Statement_passivity := by
  intro k l x y t c v w hk hl hx hy hv hw
  have h : 0 ≤ v+w := by
    rw [hv,hw]
    exact add_nonneg (div_nonneg (mul_nonneg hk hx.le) (by linarith only [sq_nonneg x]))
      (div_nonneg (mul_nonneg hl hy.le) (by linarith only [sq_nonneg y]))
  exact ⟨h, mul_nonneg (sq_nonneg t) h, by ring, by ring⟩

theorem compliance : Statement_compliance := by
  intro u v d p q hv hd hpos hp hq
  rw [hp,hq]
  refine ⟨?_, ?_, (div_le_iff₀ hpos).2 (by linarith only [hv]), ?_⟩
  · rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff hpos.ne', hd]
    ring
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hpos.ne']
    ring
  · intro h
    exact (div_lt_iff₀ hpos).2 (by linarith only [h])

theorem coupling : Statement_coupling := by
  intro x y p v w hx hxy hp hv hw
  have h : x*y*((y*w-x*v)^2+(w-v)^2) = (y-x)^2*v*w := by rw [hv,hw]; ring
  have hpos := mul_pos hx (lt_trans hx hxy)
  have hf : w-v = p*(y-x)*(1-x*y) := by rw [hv,hw]; ring
  refine ⟨h, by linarith only [h, mul_nonneg hpos.le (sq_nonneg (w-v))], ?_⟩
  constructor
  · intro he
    by_contra hn
    have hnz : w-v ≠ 0 := by
      rw [hf]
      exact mul_ne_zero (mul_pos hp (sub_pos.mpr hxy)).ne' (sub_ne_zero.mpr (Ne.symm hn))
    linarith only [he, h, mul_pos hpos (sq_pos_of_ne_zero hnz)]
  · intro he
    rw [he,sub_self,mul_zero] at hf
    rw [hf] at h
    linarith only [h]

theorem inversion : Statement_inversion := by
  intro a v x k ha hv
  rw [eq_div_iff hv.ne', eq_div_iff ha.ne']
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1.symm, ?_⟩
    rw [h1] at h2 ⊢
    linarith only [congrArg (fun r : ℚ => r*v) h2]
  · rintro ⟨h1,h2⟩
    refine ⟨h1.symm, ?_⟩
    rw [← h1] at h2 ⊢
    apply mul_right_cancel₀ hv.ne'
    linarith only [h2]

theorem ambiguous : Statement_ambiguous := by
  intro h hh
  refine ⟨by ring, by ring, ?_⟩
  have h1 : 2*h*2/(1+2^2) = 4*h/5 := by ring
  have h2 : (10*h/3)*(2/3)/(1+(2/3)^2) = 20*h/13 := by ring
  rw [h1,h2]
  linarith only [hh]

theorem recover : Statement_recover := by
  intro k t a b v w _ ht ha hab _ hw hv1 hw1
  have hb := lt_trans ha hab
  have h : b*v-a*w = a*b*(b*w-a*v)*t^2 := by
    linarith only [congrArg (fun r : ℚ => b*r) hv1, congrArg (fun r : ℚ => a*r) hw1]
  have hpos : 0 < b*w-a*v := by
    by_contra hn
    have h0 := le_of_not_gt hn
    have h1 : b*v-a*w ≤ 0 := by
      rw [h]
      have hm := mul_le_mul_of_nonneg_left h0 (mul_pos ha hb).le
      linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg t)]
    linarith only [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h0 hb.le,
      mul_pos hw (mul_pos (sub_pos.mpr hab) (add_pos hb ha))]
  have hp := mul_pos (mul_pos ha hb) hpos
  exact ⟨hpos, by rw [h]; exact mul_pos hp (pow_pos ht 2),
    (eq_div_iff hp.ne').2 (by linarith only [h])⟩

theorem frequency : Statement_frequency := by
  intro x c p v w hx hc hp hv hw
  have h : w-v = p*x*(c-1)*(1-c*x^2) := by rw [hv,hw]; ring
  have hpos := mul_pos (mul_pos hp hx) (sub_pos.mpr hc)
  refine ⟨?_,h,?_,?_,?_⟩
  · rw [hv,hw]
    linarith only [mul_pos (mul_pos hpos hx) (show 0 < c+1 by linarith only [hc])]
  · intro hl
    linarith only [h, mul_pos hpos (sub_pos.mpr hl)]
  · intro he
    rw [he,sub_self,mul_zero] at h
    exact (sub_eq_zero.mp h).symm
  · intro hr
    linarith only [h, mul_pos hpos (sub_pos.mpr hr)]

theorem offset : Statement_offset := by
  intro u v a d b r s t z ha hr hs ht hz
  have hp : 0 < 2*a := by linarith only [ha]
  rw [hr,hs,ht,hz]
  refine ⟨by ring, (div_eq_iff hp.ne').2 (by ring), (div_eq_iff hp.ne').2 (by ring), ?_, ?_⟩
  · have h : (b+a*v)/a = b/a+v := by
      rw [add_div, mul_comm a v, mul_div_cancel_right₀ _ ha.ne']
    linarith only [h]
  · have h : (b+a*u)/a = b/a+u := by
      rw [add_div, mul_comm a u, mul_div_cancel_right₀ _ ha.ne']
    linarith only [h]

theorem phase : Statement_phase := by
  intro u v c s h
  refine ⟨?_,?_⟩
  · linarith only [congrArg (fun r : ℚ => (u^2+v^2)*r) h]
  · intro _ hl
    exact ⟨by norm_num, by linarith only [hl]⟩

theorem mixing : Statement_mixing := by
  intro u v j h r s t z hr hs ht hz
  rw [hr,hs,ht,hz]
  refine ⟨by ring, by ring, by ring, by ring, ?_⟩
  intro hn he
  exact hn (by linarith only [he])

theorem dwell : Statement_dwell := by
  intro a z b e f d r s ha ha1 _ he hf hr hs
  have hd := sub_pos.mpr ha1
  have h : (s-a*r)/(1-a)-z = (f-a*e)/(1-a) := by
    have h1 : (s-a*r)/(1-a)-(f-a*e)/(1-a) = z := by
      rw [← sub_div, div_eq_iff hd.ne', hr, hs]
      ring
    linarith only [h1]
  obtain ⟨hl,hu⟩ := abs_le.mp he
  obtain ⟨gl,gu⟩ := abs_le.mp hf
  refine ⟨h, ?_⟩
  rw [h,abs_le,← neg_div]
  constructor
  · apply (div_le_div_iff₀ hd hd).2
    exact mul_le_mul_of_nonneg_right (by linarith only [gl, mul_le_mul_of_nonneg_left hu ha.le]) hd.le
  · apply (div_le_div_iff₀ hd hd).2
    exact mul_le_mul_of_nonneg_right (by linarith only [gu, mul_le_mul_of_nonneg_left hl ha.le]) hd.le

theorem jitter : Statement_jitter := by
  intro u v a b e f r q hv ha hau _ he hf hr hq
  obtain ⟨hl,hu⟩ := abs_le.mp he
  obtain ⟨gl,gu⟩ := abs_le.mp hf
  have h1 := sub_pos.mpr hau
  have h2 : 0 < u+e := by linarith only [hl,h1]
  have h3 := lt_of_le_of_lt ha hau
  have h4 : 0 ≤ q := by rw [hq]; exact div_nonneg hv h3.le
  have h : (r-q)*(u+e) = f-q*e := by
    linarith only [(eq_div_iff h2.ne').1 hr, (eq_div_iff h3.ne').1 hq]
  refine ⟨h2,h,(le_div_iff₀ h1).2 ?_⟩
  calc
    |r-q| * (u-a) ≤ |r-q| * (u+e) :=
      mul_le_mul_of_nonneg_left (by linarith only [hl]) (abs_nonneg _)
    _ = |(r-q)*(u+e)| := by rw [abs_mul, abs_of_pos h2]
    _ ≤ b+q*a := by
      rw [h,abs_le]
      exact ⟨by linarith only [gl, mul_le_mul_of_nonneg_left hu h4],
        by linarith only [gu, mul_le_mul_of_nonneg_left hl h4]⟩

theorem shift : Statement_shift := by
  intro a c w t ha hc hn _ ht
  have h : (c*a)*w*(t/c) = a*w*t := by
    rw [← mul_div_assoc, div_eq_iff hc.ne']
    ring
  refine ⟨?_,?_,h,?_,?_⟩
  · intro he
    apply hn
    apply mul_right_cancel₀ ha.ne'
    linarith only [he]
  · intro he
    apply hn
    apply mul_right_cancel₀ ht.ne'
    linarith only [(div_eq_iff hc.ne').1 he]
  · rw [h]
  · rw [h]

theorem identifiability : Statement_identifiability := by
  intro a b x y p q r s d ha hab hx hxy hp hq hr hs hd
  have hb := lt_trans ha hab
  have hy := lt_trans hx hxy
  have hp1 (t : ℚ) : 0 < 1+t^2 := by linarith only [sq_nonneg t]
  have hd0 : 0 < d := by
    rw [hd]
    exact mul_pos (mul_pos (mul_pos (hp1 _) (hp1 _)) (hp1 _)) (hp1 _)
  have h : (q*r-p*s)*d = a*b*x*y*(b^2-a^2)*(y^2-x^2) := by
    calc
      (q*r-p*s)*d =
          (q*(1+(a*y)^2))*(r*(1+(b*x)^2))*(1+(a*x)^2)*(1+(b*y)^2) -
          (p*(1+(a*x)^2))*(s*(1+(b*y)^2))*(1+(a*y)^2)*(1+(b*x)^2) := by
        rw [hd]
        ring
      _ = a*b*x*y*(b^2-a^2)*(y^2-x^2) := by rw [hq,hr,hp,hs]; ring
  have h1 : 0 < b^2-a^2 := by linarith only [mul_pos (sub_pos.mpr hab) (add_pos hb ha)]
  have h2 : 0 < y^2-x^2 := by linarith only [mul_pos (sub_pos.mpr hxy) (add_pos hy hx)]
  refine ⟨h,?_⟩
  by_contra hn
  have hn1 := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hd0.le
  linarith only [hn1, h, mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ha hb) hx) hy) h1) h2]

theorem transfer : Statement_transfer := by
  intro u v a b c hu _ ha _ hc
  have hc1 : 0 < c := by linarith only [hc]
  have ht := sub_pos.mpr hc
  have hd := add_pos hu (mul_pos ht ha)
  rw [div_eq_div_iff (mul_pos hc1 hu).ne' hu.ne', div_eq_div_iff hd.ne' hu.ne']
  refine ⟨by ring,?_⟩
  constructor
  · intro h
    apply mul_left_cancel₀ ht.ne'
    linarith only [h]
  · intro h
    linarith only [congrArg (fun r : ℚ => (c-1)*r) h]

end
end LeapLib.Source.spectroscopy442
