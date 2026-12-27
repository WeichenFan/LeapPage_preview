import LeapLib.Research.Source.Generated.lattice367

namespace LeapLib.Source.lattice367
noncomputable section

theorem uniform : Statement_uniform := by
  intro κ x v t h _ hh
  refine ⟨by ring, by ring, ?_⟩
  constructor
  · intro he
    have hz : v * h = 0 := by
      calc
        v * h = (x + v * (t + h)) - (x + v * t) := by ring
        _ = 0 := by rw [he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right hh.ne'
  · intro hv
    rw [hv]
    ring

theorem restore : Statement_restore := by
  intro κ x y z w Q hk hq
  have he : Q = -κ * ((y-x)^2 + (z-y)^2 + (w-z)^2 + (x-w)^2) := by
    rw [hq]
    ring
  have h₁ := sq_nonneg (y-x)
  have h₂ := sq_nonneg (z-y)
  have h₃ := sq_nonneg (w-z)
  have h₄ := sq_nonneg (x-w)
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le)
      (add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄)
  · constructor
    · intro h
      rw [he] at h
      have hz := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hk.ne')
      refine ⟨?_, ?_, ?_⟩
      · by_contra bad
        have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm bad))
        linarith only [hz, hp, h₂, h₃, h₄]
      · by_contra bad
        have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm bad))
        linarith only [hz, h₁, hp, h₃, h₄]
      · by_contra bad
        have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm bad))
        linarith only [hz, h₁, h₂, hp, h₄]
    · intro hs
      rw [he, hs.1, hs.2.1, hs.2.2]
      ring

theorem edge : Statement_edge := by
  intro κ m A ν _ hm _ hv
  have h : ν * m = 4 * κ := by rw [(eq_div_iff hm.ne').1 hv]; ring
  have ht : m * ν = 4 * κ := by rw [mul_comm]; exact h
  refine ⟨?_, ?_, (eq_div_iff hm.ne').2 h, (div_eq_iff (mul_pos (by norm_num) hm).ne').2 ?_⟩
  · rw [ht]
    ring
  · rw [ht]
    ring
  · calc
      4 * κ = ν * m := h.symm
      _ = ν / 2 * (2 * m) := by ring

theorem quarter : Statement_quarter := by
  intro κ m A ν _ hm _ hv
  have h : ν * m = 2 * κ := by rw [(eq_div_iff hm.ne').1 hv]; ring
  have ht : m * ν = 2 * κ := by rw [mul_comm]; exact h
  refine ⟨?_, by ring, ?_, by ring, (eq_div_iff hm.ne').2 ?_⟩
  · rw [ht]
    ring
  · rw [ht]
    ring
  · rw [mul_assoc, h]
    ring

theorem defect : Statement_defect := by
  intro κ m M A ν hk hm hM hA hr
  have h : ν * m = 4 * κ := by
    apply mul_left_cancel₀ hA
    apply sub_eq_zero.mp
    calc
      A * (ν * m) - A * (4 * κ) = -4 * κ * A + m * ν * A := by ring
      _ = 0 := hr
  have hv := (eq_div_iff hm.ne').2 h
  have hp : 0 < ν := by rw [hv]; exact div_pos (mul_pos (by norm_num) hk) hm
  have hd : -4 * κ * A + M * ν * A = (M - m) * ν * A := by
    calc
      -4 * κ * A + M * ν * A = (-4 * κ * A + m * ν * A) + (M - m) * ν * A := by ring
      _ = (M - m) * ν * A := by rw [hr, zero_add]
  refine ⟨hv, hd, ?_⟩
  rw [hd]
  exact mul_ne_zero (mul_pos (sub_pos.mpr hM) hp).ne' hA

theorem bond : Statement_bond := by
  intro κ K A c F G _ _ hK hA hf hg
  have he : F - (-4 * κ * A) = 2 * (κ - K) * A := by rw [hf]; ring
  refine ⟨?_, ?_, he, ?_⟩
  · rw [hf, hg]
    ring
  · rw [hf]
    ring
  · apply sub_ne_zero.mp
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hK))) hA

theorem scale : Statement_scale := by
  intro m M κ K d c hm hM _ _ hd hc
  have hx : d * κ / m * m = d * κ := (eq_div_iff hm.ne').1 rfl
  refine ⟨(div_eq_div_iff (mul_pos hc hm).ne' hm.ne').2 ?_, ?_, (eq_div_iff hd.ne').2 ?_⟩
  · ring
  · rw [div_eq_div_iff hM.ne' hm.ne', mul_assoc d K, mul_assoc d κ]
    exact ⟨fun h => mul_left_cancel₀ hd.ne' h, fun h => by rw [h]⟩
  · rw [hx]
    ring

theorem coarse : Statement_coarse := by
  intro κ A a b c d e x y z u v _ hA ha hb hc hd he hx hy hz hu hv
  subst e d c b a v u z y x
  refine ⟨by ring, by ring, by ring, by ring, ?_, by ring, by ring, by ring, by ring⟩
  intro bad
  apply hA
  linarith only [bad]

theorem branch : Statement_branch := by
  intro a q s c p ha hq hs hp
  have ht : a*q*(p/a) = p*q := by
    have hh : p/a*a = p := (eq_div_iff ha.ne').1 rfl
    calc
      a*q*(p/a) = p/a*a*q := by ring
      _ = p*q := by rw [hh]
  refine ⟨?_, by ring, mul_pos (mul_pos ha hq) (by norm_num),
    (div_eq_iff (mul_pos (by norm_num) hq).ne').2 ?_, ?_⟩
  · calc
      (a*q*c)^2 + (a*(2*q*s)/2)^2 = (a*q)^2 * (s^2+c^2) := by ring
      _ = (a*q)^2 := by rw [hs, mul_one]
  · rw [ht]
    ring
  · rw [ht]
    exact mul_lt_mul_of_pos_right hp hq

theorem clock : Statement_clock := by
  intro h ν A c B D hh _ hA hb hd
  have hp := sq_pos_of_ne_zero hh.ne'
  have he : B - (-(ν*A)) = A * (ν*h^2 - 2*(1-c)) / h^2 := by
    apply (eq_div_iff hp.ne').2
    rw [sub_mul, (eq_div_iff hp.ne').1 hb]
    ring
  refine ⟨he, ?_, (div_eq_iff hp.ne').2 ?_⟩
  · rw [← sub_pos, he, lt_div_iff₀ hp, zero_mul]
    constructor
    · intro hx
      exact lt_of_not_ge fun bad =>
        (not_le_of_gt hx) (mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr bad))
    · intro hx
      exact mul_pos hA (sub_pos.mpr hx)
  · rw [hd]
    ring

theorem resonance : Statement_resonance := by
  intro ν h A B n s _ _ hh hs
  have he : (s*(A+n*B))^2 = (A+n*B)^2 := by rw [mul_pow, hs, one_mul]
  refine ⟨?_, he, ?_, ?_⟩
  · rw [hh]
    ring
  · have hx : (A+(n+1)*B) - (A+n*B) = B := by ring
    rw [hx]
  · intro hb ha hn
    rw [he]
    apply sub_nonneg.mp
    have hx : (A+n*B)^2 - (n*B)^2 = A^2 + 2*A*(n*B) := by ring
    rw [hx]
    exact add_nonneg (sq_nonneg A) (mul_nonneg (mul_nonneg (by norm_num) ha) (mul_nonneg hn hb.le))

theorem finite : Statement_finite := by
  intro A x y z u v hA hx hy hz hu hv
  subst v u z y x
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring,
    div_pos (sq_pos_of_ne_zero hA) (by norm_num)⟩

theorem reference : Statement_reference := by
  intro x y z b V hb hv
  have he : ((x-x)^2 + (y-x)^2 + (z-x)^2)/3 = V + (b-x)^2 := by
    rw [hv, hb]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  constructor
  · intro h
    by_contra bad
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr bad)
    linarith only [h, hp]
  · intro h
    rw [h]
    ring

theorem rigid : Statement_rigid := by
  intro x d c p g b _ hb
  rw [hb]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem unwrap : Statement_unwrap := by
  intro L d hd hL
  have hp : 0 < L := by linarith only [hd, hL]
  have he : (d - (L-d))^2/4 - (2*d)^2/4 = L*(L-4*d)/4 := by ring
  refine ⟨by ring, he, ?_, by ring, by ring⟩
  apply sub_pos.mp
  rw [he]
  exact div_pos (mul_pos hp (sub_pos.mpr hL)) (by norm_num)

theorem index : Statement_index := by
  intro x y c h hc
  rw [hc]
  exact ⟨by ring, by ring, by ring, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (by norm_num),
    by ring, by ring⟩

theorem variance : Statement_variance := by
  intro x y z a b c X Y Z P Q D hX hY hZ hP hQ hD
  rw [hP, hQ, hD, hX, hY, hZ]
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem block : Statement_block := by
  intro a b P Q V W U _ _ hp hq hu
  have he : U = (V+W)/2 + (a-b)^2/4 := by rw [hu, hp, hq]; ring
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg (a-b)) (by norm_num))
  · rw [he]
    constructor
    · intro h
      by_contra bad
      have hh : 0 < (a-b)^2/4 := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr bad)) (by norm_num)
      linarith only [hh, h]
    · intro h
      rw [h]
      ring

theorem sampling : Statement_sampling := by
  intro A a b p R T hA hb hab hp hr ht
  have hd := add_pos (lt_trans hb hab) hb
  have hm := (eq_div_iff hd.ne').1 hp
  have hu : R = A^2/4 := by rw [hr]; ring
  have hw : T = p*(1-p)*A^2 := by
    rw [ht]
    apply (div_eq_iff hd.ne').2
    calc
      a*(0-p*A)^2+b*(A-p*A)^2 =
          p*(1-p)*A^2*(a+b) + (b-p*(a+b))*(1-2*p)*A^2 := by ring
      _ = p*(1-p)*A^2*(a+b) := by rw [hm]; ring
  have he : R-T = (p-1/2)^2*A^2 := by rw [hu, hw]; ring
  have hl : p < 1/2 := by
    rw [hp, div_lt_iff₀ hd]
    linarith only [hab]
  refine ⟨hu, hw, he, ?_⟩
  apply sub_pos.mp
  rw [he]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hl.ne)) (sq_pos_of_ne_zero hA)

theorem covariance : Statement_covariance := by
  intro x y C V hc hv
  rw [hc, hv]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · intro h
    rw [h]
    exact ⟨by ring, by ring⟩
  · intro h
    rw [h]
    exact ⟨by ring, by ring⟩

theorem anisotropy : Statement_anisotropy := by
  intro x y z p q h
  refine ⟨by ring, by ring, ?_⟩
  simp only [one_mul, zero_mul, add_zero]
  exact h

theorem units : Statement_units := by
  intro x y z b c V hc hb hv
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]
    ring
  · rw [hv]
    ring
  · intro r hr
    exact ⟨mul_nonneg hc.le hr, by ring⟩

theorem phase : Statement_phase := by
  intro x y A _ ha
  have he : A^2/2 - ((x-(x+y)/2)^2+(y-(x+y)/2)^2)/2 = (x+y)^2/4 := by
    rw [← ha]
    ring
  refine ⟨by ring, ?_, he, ?_⟩
  · rw [← ha]
    ring
  · apply sub_nonneg.mp
    rw [he]
    exact div_nonneg (sq_nonneg (x+y)) (by norm_num)

theorem motion : Statement_motion := by
  intro m κ A B V U K _ _ _ hb hv hu hk
  have he : U = 8*κ*A^2 := by rw [hu]; ring
  have ht : K = 8*κ*A^2 := by
    calc
      K = 2*(m*B^2) := by rw [hk]; ring
      _ = 8*κ*A^2 := by rw [hb]; ring
  rw [hv, he, ht]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

end
end LeapLib.Source.lattice367
