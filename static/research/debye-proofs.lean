import LeapLib.Research.Source.Generated.debye408

namespace LeapLib.Source.debye408
noncomputable section

theorem limitfactor : Statement_limitfactor := by
  intro p hl hu
  have ht : ∀ x y : ℚ, 0 ≤ x → x ≤ y → x^4 ≤ y^4 := by
    intro x y hx hxy
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx (hx.trans hxy)))
      (add_nonneg (sq_nonneg x) (sq_nonneg y))
    linarith only [h]
  have hp : 0 ≤ p := by linarith only [hl]
  have hlo : (2337817:ℚ)/10000 < 12*(31415926/10000000)^4/5 := by norm_num
  have hhi : 12*((31415927:ℚ)/10000000)^4/5 < 2337819/10000 := by norm_num
  have h₁ := ht (31415926/10000000) p (by norm_num) hl
  have h₂ := ht _ _ hp hu
  exact ⟨by linarith only [hlo, h₁], by linarith only [hhi, h₂], by linarith only [hhi, h₂]⟩

theorem countmodes : Statement_countmodes := by
  intro a A D N hd _ ha h
  have hp := pow_pos hd 3
  rw [ha] at h
  exact ⟨(eq_div_iff hp.ne').2 (by rw [ha]; linarith only [h]),
    (eq_div_iff hp.ne').2 (by linarith only [h]), by linarith only [h]⟩

theorem cutoff : Statement_cutoff := by
  intro A D N _ hn he
  have hp : 0 < 3*N := by linarith only [hn]
  exact ⟨(div_eq_iff hp.ne').2 (by linarith only [he]), (div_eq_iff hp.ne').2 (by linarith only [he])⟩

theorem polarizations : Statement_polarizations := by
  intro u v K L T hv hk hu hl ht
  have hp := pow_pos hv 3
  have hh := (eq_div_iff hp.ne').2 ht
  have hT : 0 < T := by rw [hh]; exact div_pos hk hp
  have he : T = 8*L := by
    apply mul_right_cancel₀ hp.ne'
    rw [hu] at hl
    linarith only [ht, hl]
  have hd : 0 < L+2*T := by linarith only [he, hT]
  exact ⟨hT, he, (div_eq_iff hd.ne').2 (by linarith only [he]),
    (div_eq_iff hd.ne').2 (by linarith only [he])⟩

theorem speedmean : Statement_speedmean := by
  intro u v E hu hv h
  have hp := pow_pos hu 3
  have hq := pow_pos hv 3
  have hr : 0 < 3*u^3*v^3 := mul_pos (mul_pos (by norm_num) hp) hq
  have hc : 1/u^3*u^3 = 1 := (eq_div_iff hp.ne').1 rfl
  have hd : 2/v^3*v^3 = 2 := (eq_div_iff hq.ne').1 rfl
  have he : E = (v^3+2*u^3)/(3*u^3*v^3) := by
    apply (eq_div_iff hr.ne').2
    calc
      _ = 3*E*(u^3*v^3) := by ring
      _ = 1/u^3*u^3*v^3+2/v^3*v^3*u^3 := by rw [h]; ring
      _ = v^3+2*u^3 := by rw [hc, hd, one_mul]
  refine ⟨he, ?_⟩
  intro hh
  have hs : 0 < 24*v^3 := by linarith only [hq]
  have ht : E = 17/(24*v^3) := by
    rw [he]
    apply (div_eq_div_iff hr.ne' hs.ne').2
    rw [hh]
    ring
  have ha : 0 < (u+2*v)/3 := by linarith only [hu, hv]
  refine ⟨ht, ?_⟩
  rw [ht, div_lt_div_iff₀ (pow_pos ha 3) hs, hh]
  linarith only [hq]

theorem density : Statement_density := by
  intro X Y V W A B _ hy hv _ ha hd hc
  have he : B*V = W*A := by
    apply mul_right_cancel₀ hy.ne'
    calc
      _ = B*Y*V := by ring
      _ = A*(X*V) := by rw [← hc]; ring
      _ = W*A*Y := by rw [hd]; ring
  refine ⟨(div_eq_div_iff ha.ne' hv.ne').2 he, ?_⟩
  intro h
  apply lt_of_not_ge
  intro bad
  linarith only [he, mul_le_mul_of_nonneg_right bad hv.le, mul_lt_mul_of_pos_right h ha]

theorem similarity : Statement_similarity := by
  intro T D c ht hd hc I
  have h : (c*T)/(c*D) = T/D := (div_eq_div_iff (mul_pos hc hd).ne' hd.ne').2 (by ring)
  have h' : (c*D)/(c*T) = D/T := (div_eq_div_iff (mul_pos hc ht).ne' ht.ne').2 (by ring)
  exact ⟨h, by rw [h, h']⟩

theorem molar : Statement_molar := by
  intro R M C A B hr hm hc ha hb
  have he : B = 5*A := by
    apply mul_right_cancel₀ hm.ne'
    linarith only [ha, hb]
  have hd : A = 15*R/M := (eq_div_iff hm.ne').2 (by linarith only [ha, hc])
  have hp : 0 < A := by rw [hd]; exact div_pos (mul_pos (by norm_num) hr) hm
  exact ⟨by linarith only [hc], by linarith only [hc], hd, he, by linarith only [he, hp]⟩

theorem lowslope : Statement_lowslope := by
  intro x y A B hx _ ha _
  have hp := pow_pos hx 3
  constructor
  · constructor
    · intro h
      have hd : A/x^3*x^3 = A := (eq_div_iff hp.ne').1 rfl
      refine ⟨A/x^3, div_pos ha hp, hd.symm, ?_⟩
      apply mul_right_cancel₀ hp.ne'
      calc
        _ = A*y^3 := h
        _ = A/x^3*x^3*y^3 := by rw [hd]
        _ = A/x^3*y^3*x^3 := by ring
    · rintro ⟨b, _, h₁, h₂⟩
      rw [h₁, h₂]
      ring
  · intro h
    constructor
    · rw [div_pow]
      exact (div_eq_div_iff ha.ne' hp.ne').2 (by rw [h, mul_comm A])
    · intro h'
      apply mul_right_cancel₀ hp.ne'
      rw [h, h']
      ring

theorem linearterm : Statement_linearterm := by
  intro x y A B g b hx hy ha hb
  constructor
  · intro h
    have hn : y^2-x^2 ≠ 0 := by
      rw [show y^2-x^2 = (y-x)*(y+x) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h)) (add_pos hy hx).ne'
    refine ⟨(eq_div_iff hn).2 ?_, (eq_div_iff hn).2 ?_⟩
    · rw [ha, hb]
      ring
    · rw [ha, hb]
      ring
  · intro h
    have he : A = B := by rw [ha, hb, h]
    refine ⟨he, ?_⟩
    intro k
    rw [he, h]
    constructor <;> ring

theorem thirdpoint : Statement_thirdpoint := by
  intro x y z g b u v w e A B C D _ hxy hyz _ hu hv hw ha hb hc hd
  have he : D = (z-y)*u-(z-x)*v+(y-x)*w := by rw [hd, ha, hb, hc]; ring
  have h₁ := (sub_pos.mpr hyz).le
  have h₂ := (sub_pos.mpr (hxy.trans hyz)).le
  have h₃ := (sub_pos.mpr hxy).le
  refine ⟨he, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith only [he, mul_le_mul_of_nonneg_left (abs_le.mp hu).1 h₁,
      mul_le_mul_of_nonneg_left (abs_le.mp hv).2 h₂, mul_le_mul_of_nonneg_left (abs_le.mp hw).1 h₃]
  · linarith only [he, mul_le_mul_of_nonneg_left (abs_le.mp hu).2 h₁,
      mul_le_mul_of_nonneg_left (abs_le.mp hv).1 h₂, mul_le_mul_of_nonneg_left (abs_le.mp hw).2 h₃]
  · intro h h'
    have hh : D = (y-x)*w := by rw [he, h, h']; ring
    rw [hh]
    exact ⟨fun h0 => (mul_eq_zero.mp h0).resolve_left (sub_pos.mpr hxy).ne',
      fun h0 => by rw [h0, mul_zero]⟩

theorem missingheat : Statement_missingheat := by
  intro x b c A B hx _ ha hb
  have hp := pow_pos hx 3
  have hq := pow_pos (mul_pos (by norm_num : (0:ℚ) < 2) hx) 3
  have hu : A/x^3*x^3 = A := (eq_div_iff hp.ne').1 rfl
  have hv : B/(2*x)^3*(2*x)^3 = B := (eq_div_iff hq.ne').1 rfl
  refine ⟨(eq_div_iff hp.ne').2 ?_, ?_, ?_⟩
  · linarith only [hu, ha]
  · apply mul_right_cancel₀ hp.ne'
    linarith only [hu, hv, ha, hb]
  · rw [div_eq_div_iff hp.ne' hq.ne']
    constructor
    · intro h
      have hh : c*x^3 = 0 := by rw [ha, hb] at h; linarith only [h]
      exact (mul_eq_zero.mp hh).resolve_right hp.ne'
    · intro h
      rw [ha, hb, h]
      ring

theorem offsettemp : Statement_offsettemp := by
  intro T d P Q ht hd hu hp hq
  have he : (P+Q)*T^2 = 6*d^2 := by
    apply mul_right_cancel₀ ht.ne'
    linarith only [hp, hq]
  have h₁ := pow_pos ht 3
  have h₂ := mul_pos hd (add_pos (mul_pos (by norm_num : (0:ℚ) < 3)
    (mul_pos ht (sub_pos.mpr hu))) (sq_pos_of_ne_zero hd.ne'))
  refine ⟨by rw [hp]; ring, by rw [hq]; ring, he, ?_, ?_⟩
  · apply lt_of_not_ge
    intro bad
    linarith only [hq, h₂, mul_nonneg bad h₁.le]
  · apply lt_of_not_ge
    intro bad
    have h : P+Q ≤ 0 := by linarith only [bad]
    linarith only [he, sq_pos_of_ne_zero hd.ne', mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg T)]

theorem admissible : Statement_admissible := by
  intro l T h p C q b hl hlt hth _ hp hq hb hc
  have ht := lt_of_lt_of_le hl hlt
  have hh := lt_of_lt_of_le ht hth
  have mon : ∀ x y : ℚ, 0 < x → x ≤ y → x^3 ≤ y^3 := by
    intro x y hx hy
    have hm := mul_nonneg (sub_nonneg.mpr hy)
      (add_nonneg (add_nonneg (sq_nonneg x) (mul_nonneg hx.le (hx.le.trans hy))) (sq_nonneg y))
    linarith only [hm]
  refine ⟨(div_le_iff₀ (pow_pos hh 3)).2 ?_, (le_div_iff₀ (pow_pos hl 3)).2 ?_⟩
  · linarith only [hp, hc, mul_le_mul_of_nonneg_left (mon T h ht hth) hb.le]
  · linarith only [hq, hc, mul_le_mul_of_nonneg_left (mon l T hl hlt) hb.le]

theorem clamp : Statement_clamp := by
  intro K r hk _
  constructor
  · rw [div_lt_iff₀ hk, mul_comm K]
  · intro h he
    rw [he]
    linarith only [h]

theorem energyinc : Statement_energyinc := by
  intro b x y U hb hx hxy hu
  have hy := hx.trans hxy
  have he : U = b*(y-x)*(x+y)*(x^2+y^2)/4 := by rw [hu]; ring
  refine ⟨he, ?_⟩
  rw [he]
  exact div_pos (mul_pos (mul_pos (mul_pos hb (sub_pos.mpr hxy)) (add_pos hx hy))
    (add_pos (sq_pos_of_ne_zero hx.ne') (sq_pos_of_ne_zero hy.ne'))) (by norm_num)

theorem entropyinc : Statement_entropyinc := by
  intro b x y A B S hb hx hxy ha hc hs
  have hy := hx.trans hxy
  have he : S = b*(y-x)*(x^2+x*y+y^2)/3 := by rw [hs]; ring
  refine ⟨by rw [ha, hc, hs]; ring, he, ?_⟩
  rw [he]
  exact div_pos (mul_pos (mul_pos hb (sub_pos.mpr hxy))
    (add_pos (add_pos (sq_pos_of_ne_zero hx.ne') (mul_pos hx hy)) (sq_pos_of_ne_zero hy.ne')))
    (by norm_num)

theorem quadrature : Statement_quadrature := by
  intro b x y U L hb hx hxy hu hl
  have hp := mul_pos hb (pow_pos (sub_pos.mpr hxy) 3)
  have he : L-U = b*(y-x)^3*(x+y)/4 := by rw [hl, hu]; ring
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact div_pos (mul_pos hp (add_pos hx (hx.trans hxy))) (by norm_num)
  · linarith only [he, mul_le_mul_of_nonneg_left hxy.le hp.le]

theorem simpson : Statement_simpson := by
  intro x y b c _ hxy _ hc
  exact ⟨by ring, by ring, div_pos (mul_pos hc (pow_pos (sub_pos.mpr hxy) 5)) (by norm_num)⟩

theorem cpdiff : Statement_cpdiff := by
  intro T V k a D W ht hv hk hd hw
  have hp := mul_pos ht hv
  have he : D = 9*W := by
    apply mul_right_cancel₀ hk.ne'
    linarith only [hd, hw]
  have hh : W = T*V*a^2/k := (eq_div_iff hk.ne').2 hw
  have hl : 0 ≤ W := by rw [hh]; exact div_nonneg (mul_nonneg hp.le (sq_nonneg a)) hk.le
  refine ⟨he, hl, by linarith only [hl, he], ?_⟩
  constructor
  · intro h
    by_contra bad
    have hu : 0 < W := by rw [hh]; exact div_pos (mul_pos hp (sq_pos_of_ne_zero bad)) hk
    linarith only [hu, he, h]
  · intro h
    rw [he, hh, h]
    norm_num

theorem optical : Statement_optical := by
  intro n A B hn ha hb
  have hp : 0 < n := by linarith only [hn]
  have hd : 0 < 3*n := by linarith only [hn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ha, div_eq_div_iff hd.ne' hp.ne']
    ring
  · rw [ha, hb, ← add_div, div_eq_iff hd.ne']
    ring
  · rw [ha]
    exact div_pos (by norm_num) hd
  · rw [hb]
    exact div_nonneg (by linarith only [hn]) hd.le
  · rw [hb, div_eq_iff hd.ne', zero_mul]
    constructor <;> intro h <;> linarith only [h]

theorem thinfilm : Statement_thinfilm := by
  intro a b x y ha hb hx hxy he
  have hp := pow_pos hx 2
  have hq := pow_pos hx 3
  have hd : a = b*x := by
    apply mul_right_cancel₀ hp.ne'
    rw [he]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, div_eq_div_iff (mul_pos ha hp).ne' hp.ne']
    ring
  · rw [div_pow, div_eq_div_iff (mul_pos hb hq).ne' hq.ne']
    ring
  · rw [hd]
    linarith only [mul_pos (mul_pos hb (sub_pos.mpr hxy)) (sq_pos_of_ne_zero (hx.trans hxy).ne')]

theorem finitering : Statement_finitering := by
  intro L k q Q D hl _ hq hD he hh
  have hd := hq.trans hD
  have ht : Q = q/2 := by
    apply mul_right_cancel₀ hl.ne'
    linarith only [he, hh]
  have hp : 0 < q/D := div_pos hq hd
  have hu : q/D < 1 := (div_lt_iff₀ hd).2 (by rw [one_mul]; exact hD)
  refine ⟨by rw [← he]; ring, ht, by rw [ht]; ring, pow_pos hp 3, ?_⟩
  have h := mul_pos (sub_pos.mpr hu)
    (add_pos (add_pos (sq_pos_of_ne_zero hp.ne') hp) (by norm_num : (0:ℚ) < 1))
  linarith only [h]

theorem mixture : Statement_mixture := by
  intro a b w M E ha hab hw hu hm he
  have hb := ha.trans hab
  have ht := sub_pos.mpr hu
  have h₁ : a < M := by linarith only [hm, mul_pos ht (sub_pos.mpr hab)]
  have h₂ : M < b := by linarith only [hm, mul_pos hw (sub_pos.mpr hab)]
  have hp := ha.trans h₁
  have hx : w/a^3*a^3 = w := (eq_div_iff (pow_pos ha 3).ne').1 rfl
  have hy : (1-w)/b^3*b^3 = 1-w := (eq_div_iff (pow_pos hb 3).ne').1 rfl
  refine ⟨hp, ?_, ?_⟩
  · calc
      _ = w/a^3*a^3*b^3+(1-w)/b^3*b^3*a^3 := by rw [he]; ring
      _ = w*b^3+(1-w)*a^3 := by rw [hx, hy]
  · have line : ∀ x : ℚ, 0 < x → x ≠ M → 4*M-3*x < M^4/x^3 := by
      intro x h h'
      apply (lt_div_iff₀ (pow_pos h 3)).2
      have hk : 0 < 3*x^2+2*x*M+M^2 :=
        by linarith only [sq_nonneg x, mul_pos h hp, sq_nonneg M]
      have hd := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h')) hk
      linarith only [hd]
    have hl := mul_lt_mul_of_pos_left (line a ha h₁.ne) hw
    have hr := mul_lt_mul_of_pos_left (line b hb h₂.ne') ht
    have hsum : M < E*M^4 := by
      calc
        M = w*(4*M-3*a)+(1-w)*(4*M-3*b) := by linarith only [hm]
        _ < w*(M^4/a^3)+(1-w)*(M^4/b^3) := add_lt_add hl hr
        _ = E*M^4 := by rw [he]; ring
    apply (div_lt_iff₀ (pow_pos hp 3)).2
    apply lt_of_not_ge
    intro bad
    linarith only [hsum, mul_le_mul_of_nonneg_right bad hp.le]

end
end LeapLib.Source.debye408
