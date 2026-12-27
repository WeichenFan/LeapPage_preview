import LeapLib.Research.Source.Generated.dielectrics491

namespace LeapLib.Source.dielectrics491
noncomputable section

theorem static : Statement_static := by
  intro H D x E L _ _ _ he hl
  have h : (E-H)^2+L^2 = D*(E-H) := by rw [← he,hl]; ring
  refine ⟨?_,h,?_⟩
  · intro hx
    rw [hx] at he hl
    constructor <;> linarith only [he,hl]
  · rw [h]
    linarith only [congrArg (fun t : ℚ => D*t) he,h,sq_nonneg (E-H),sq_nonneg L]

theorem storage : Statement_storage := by
  intro H D x E _ hd _ he
  have hp : 0 < 1+x^2 := by linarith only [sq_nonneg x]
  have hs : H ≤ E := by
    by_contra hn
    linarith only [he,hd,mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hn)) hp]
  have hl : E = H ↔ D = 0 := by
    constructor
    · intro h
      rw [h] at he
      linarith only [he]
    · intro h
      apply sub_eq_zero.mp
      apply mul_right_cancel₀ hp.ne'
      rw [he,h]
      ring
  refine ⟨hs,by linarith only [he,mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg x)],hl,⟨?_,?_⟩⟩
  · intro h
    by_cases h0 : D = 0
    · exact Or.inl h0
    right
    by_contra hx
    rw [h] at he
    linarith only [he,mul_pos (lt_of_le_of_ne hd (Ne.symm h0)) (sq_pos_of_ne_zero hx)]
  · intro h
    rcases h with hd0 | hx
    · linarith only [hl.mpr hd0,hd0]
    · rw [hx] at he
      linarith only [he]

theorem passive : Statement_passive := by
  intro D x L hd hx hl
  have hp : 0 < 1+x^2 := by linarith only [sq_nonneg x]
  have he : L = D*x/(1+x^2) := (eq_div_iff hp.ne').2 hl
  refine ⟨by rw [he]; exact div_nonneg (mul_nonneg hd hx) hp.le,⟨?_,?_⟩,?_⟩
  · intro h
    rw [h] at hl
    exact mul_eq_zero.mp (show D*x = 0 by linarith only [hl])
  · intro h
    rw [he,mul_eq_zero.mpr h,zero_div]
  · intro ha hb
    rw [he]
    exact div_pos (mul_pos ha hb) hp

theorem contrast : Statement_contrast := by
  intro D x y s t hd hx hxy hs ht
  have he : (s-t)*((1+x^2)*(1+y^2)) = D*(y-x)*(y+x) := by
    linarith only [congrArg (fun r : ℚ => r*(1+y^2)) hs,congrArg (fun r : ℚ => r*(1+x^2)) ht]
  have hp := mul_pos (show 0 < 1+x^2 by linarith only [sq_nonneg x])
    (show 0 < 1+y^2 by linarith only [sq_nonneg y])
  have hb := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hxy)) (add_nonneg (le_trans hx hxy) hx)
  refine ⟨he,?_,⟨?_,?_⟩⟩
  · by_contra hn
    linarith only [he,hb,mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hn)) hp]
  · intro h
    by_cases h0 : D = 0
    · exact Or.inl h0
    right
    by_contra hn
    have hf := lt_of_le_of_ne hxy hn
    have hg := mul_pos (mul_pos (lt_of_le_of_ne hd (Ne.symm h0)) (sub_pos.mpr hf))
      (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hx hf) hx)
    rw [h] at he
    linarith only [hg,he]
  · intro h
    apply mul_right_cancel₀ hp.ne'
    rcases h with h0 | h1
    · rw [h0] at he
      linarith only [he]
    · rw [h1] at he ⊢
      linarith only [he]

theorem peak : Statement_peak := by
  intro D x L hd _ hl
  have hp : 0 < 1+x^2 := by linarith only [sq_nonneg x]
  have he : (D-2*L)*(1+x^2) = D*(x-1)^2 := by linarith only [hl]
  refine ⟨he,?_,⟨?_,?_⟩⟩
  · by_contra hn
    have ha : D-2*L < 0 := by linarith only [lt_of_not_ge hn]
    linarith only [he,mul_neg_of_neg_of_pos ha hp,mul_nonneg hd (sq_nonneg (x-1))]
  · intro h
    by_cases h0 : D = 0
    · exact Or.inl h0
    right
    by_contra hn
    rw [h] at he
    linarith only [he,mul_pos (lt_of_le_of_ne hd (Ne.symm h0)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
  · intro h
    apply mul_right_cancel₀ hp.ne'
    rcases h with h0 | h1
    · rw [h0] at he ⊢
      linarith only [he]
    · rw [h1] at he ⊢
      linarith only [he]

theorem rising : Statement_rising := by
  intro D x y L M hd _ hxy hh hl hm
  have he : (M-L)*((1+x^2)*(1+y^2)) = D*(y-x)*(1-x*y) := by
    linarith only [congrArg (fun r : ℚ => r*(1+y^2)) hl,congrArg (fun r : ℚ => r*(1+x^2)) hm]
  have hp := mul_pos (show 0 < 1+x^2 by linarith only [sq_nonneg x])
    (show 0 < 1+y^2 by linarith only [sq_nonneg y])
  refine ⟨he,?_⟩
  by_contra hn
  linarith only [he,mul_pos (mul_pos hd (sub_pos.mpr hxy)) (sub_pos.mpr hh),
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hn)) hp.le]

theorem falling : Statement_falling := by
  intro D x y L M hd _ hxy hl hm
  have he : (L-M)*((1+x^2)*(1+y^2)) = D*(y-x)*(x*y-1) := by
    linarith only [congrArg (fun r : ℚ => r*(1+y^2)) hl,congrArg (fun r : ℚ => r*(1+x^2)) hm]
  have hp := mul_pos (show 0 < 1+x^2 by linarith only [sq_nonneg x])
    (show 0 < 1+y^2 by linarith only [sq_nonneg y])
  have hs := mul_pos hd (sub_pos.mpr hxy)
  refine ⟨he,?_,⟨?_,?_⟩⟩
  · intro hh
    by_contra hn
    linarith only [he,mul_pos hs (sub_pos.mpr hh),
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hn)) hp.le]
  · intro h
    rw [h] at he
    apply mul_left_cancel₀ hs.ne'
    linarith only [he]
  · intro h
    rw [h] at he
    apply mul_right_cancel₀ hp.ne'
    linarith only [he]

theorem dual : Statement_dual := by
  intro D x y s t _ _ _ hxy hs ht
  have h : x^2*(1+y^2) = 1+x^2 := by linarith only [congrArg (fun r : ℚ => r^2) hxy]
  have hp : 0 < 1+y^2 := by linarith only [sq_nonneg y]
  have he : t = x^2*s := by
    apply mul_right_cancel₀ hp.ne'
    linarith only [hs,ht,congrArg (fun r : ℚ => r*s) h]
  refine ⟨he,by linarith only [he,hs],?_⟩
  rw [he]
  linarith only [congrArg (fun r : ℚ => r*x*s) hxy]

theorem circle : Statement_circle := by
  intro H D x E L _ hd hx he hl
  have hp : 0 < 1+x^2 := by linarith only [sq_nonneg x]
  have hs : 0 ≤ E-H := by
    by_contra hn
    linarith only [he,hd,mul_neg_of_neg_of_pos (lt_of_not_ge hn) hp]
  rw [hl]
  refine ⟨?_,?_,mul_nonneg hx hs⟩ <;> linarith only [congrArg (fun r : ℚ => r*(E-H)) he]

theorem phase : Statement_phase := by
  intro D w t s L hd hw _ hs hl
  have hp : 0 < 1+(w*t)^2 := by linarith only [sq_nonneg (w*t)]
  have ha : 0 < s := by
    rw [(eq_div_iff hp.ne').2 hs]
    exact div_pos hd hp
  have he : L = w*t*s := by
    apply mul_right_cancel₀ hp.ne'
    linarith only [hl,congrArg (fun r : ℚ => r*w*t) hs]
  exact ⟨ha,(div_eq_iff ha.ne').2 he,(div_eq_iff (mul_pos hw ha).ne').2 (by linarith only [he])⟩

theorem ratio : Statement_ratio := by
  intro s L D u hs hu he
  have h : L^2/s = D-s := (div_eq_iff hs.ne').2 (by linarith only [he])
  refine ⟨by linarith only [h],?_,?_⟩
  · rw [← h]
    apply (div_le_div_iff₀ (lt_of_lt_of_le hs hu) hs).2
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg L)
  · intro hn
    linarith only [h,div_pos (sq_pos_of_ne_zero hn) hs]

theorem limit : Statement_limit := by
  intro D x s L hd hx he hl
  have hp : 0 < 1+x^2 := by linarith only [sq_nonneg x]
  have hs : 0 ≤ s := by
    rw [(eq_div_iff hp.ne').2 he]
    exact div_nonneg hd hp.le
  have h1 : D/x^2-s = s/x^2 := by
    apply (eq_div_iff (pow_pos hx 2).ne').2
    have hh : D/x^2*x^2 = D := (eq_div_iff (pow_pos hx 2).ne').1 rfl
    linarith only [hh,he]
  have h2 : D/x-L = s/x := by
    apply (eq_div_iff hx.ne').2
    have hh : D/x*x = D := (eq_div_iff hx.ne').1 rfl
    rw [hl]
    linarith only [hh,he]
  refine ⟨hs,?_,by rw [hl]; exact mul_nonneg hx.le hs,?_,h1,h2⟩
  · linarith only [h1,div_nonneg hs (sq_nonneg x)]
  · linarith only [h2,div_nonneg hs hx.le]

theorem tangent : Statement_tangent := by
  intro H D S x y s L p q hh hd hS _ hxy hs hl hp hq
  have hx : 0 < S+H*x^2 := by linarith only [hS,hh,hd,mul_nonneg hh.le (sq_nonneg x)]
  have hy : 0 < S+H*y^2 := by linarith only [hS,hh,hd,mul_nonneg hh.le (sq_nonneg y)]
  have he : p*(S+H*x^2) = D*x := by
    have h : S+H*x^2 = (H+s)*(1+x^2) := by linarith only [hs,hS]
    rw [h,← mul_assoc,hp,hl]
    linarith only [congrArg (fun r : ℚ => r*x) hs]
  have ha : (q-p)*((S+H*x^2)*(S+H*y^2)) = D*(y-x)*(S-H*x*y) := by
    linarith only [congrArg (fun r : ℚ => r*(S+H*x^2)) hq,congrArg (fun r : ℚ => r*(S+H*y^2)) he]
  have hb := mul_pos hd (sub_pos.mpr hxy)
  have hc := mul_pos hx hy
  refine ⟨(eq_div_iff hx.ne').2 he,ha,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro ht
    by_contra hn
    linarith only [ha,mul_pos (sub_pos.mpr ht) hc,
      mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr (le_of_not_gt hn))]
  · intro ht
    by_contra hn
    linarith only [ha,mul_pos hb (sub_pos.mpr ht),
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hn)) hc.le]
  · intro ht
    rw [ht] at ha
    apply mul_left_cancel₀ hb.ne'
    linarith only [ha]
  · intro ht
    have hz : S-H*x*y = 0 := by linarith only [ht]
    rw [hz] at ha
    apply mul_right_cancel₀ hc.ne'
    linarith only [ha]
  · intro ht
    by_contra hn
    linarith only [ha,mul_neg_of_neg_of_pos (sub_neg.mpr ht) hc,
      mul_nonneg hb.le (sub_nonneg.mpr (le_of_not_gt hn))]
  · intro ht
    by_contra hn
    linarith only [ha,mul_neg_of_pos_of_neg hb (sub_neg.mpr ht),
      mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) hc.le]

theorem units : Statement_units := by
  intro H D w t c x y _ _ _ _ hc hx hy
  have hd : t/c*c = t := (eq_div_iff hc.ne').1 rfl
  have he : x = y := by
    rw [hx,hy]
    linarith only [congrArg (fun r : ℚ => r*w) hd]
  refine ⟨he,by rw [he],by rw [he],?_⟩
  intro hD hX hC
  have ha : 0 < 1+(c*x)^2 := by linarith only [sq_nonneg (c*x)]
  have hb : 0 < 1+x^2 := by linarith only [sq_nonneg x]
  apply (div_lt_div_iff₀ ha hb).2
  have hp := mul_pos (mul_pos (sub_pos.mpr hC) (show 0 < c+1 by linarith only [hc]))
    (pow_pos hX 2)
  linarith only [mul_pos hD hp]

theorem zero : Statement_zero := by
  intro H S x E L b _ _ _ he hb hs hl
  have h1 : L/E*E = L := (eq_div_iff he.ne').1 rfl
  have h2 : L/(E+b)*(E+b) = L := (eq_div_iff (add_pos he hb).ne').1 rfl
  refine ⟨by linarith only [hs],by linarith only [hl],?_,?_⟩
  · linarith only [congrArg (fun r : ℚ => r*(E+b)) h1,congrArg (fun r : ℚ => r*E) h2]
  · intro h
    apply (div_lt_div_iff₀ (add_pos he hb) he).2
    linarith only [mul_pos h hb]

theorem ohmic : Statement_ohmic := by
  intro x y L M a b hx hy _ _
  constructor
  · rintro ⟨k,hk,ha,hb⟩
    have h1 : k/x*x = k := (eq_div_iff hx.ne').1 rfl
    have h2 : k/y*y = k := (eq_div_iff hy.ne').1 rfl
    rw [ha,hb]
    exact ⟨by linarith only [div_nonneg hk hx.le],by linarith only [h1,h2]⟩
  · rintro ⟨ha,he⟩
    refine ⟨x*(a-L),mul_nonneg hx.le (sub_nonneg.mpr ha),?_,?_⟩
    · have h : x*(a-L)/x = a-L := (div_eq_iff hx.ne').2 (by ring)
      linarith only [h]
    · have h : x*(a-L)/y = b-M := (div_eq_iff hy.ne').2 (by linarith only [he])
      linarith only [h]

theorem mixture : Statement_mixture := by
  intro A B x y L M ha hb hx hxy hl hm
  have single : ∀ a t l : ℚ, 0 < a → 0 ≤ t → l*(1+t^2) = a*t →
      0 ≤ l ∧ 2*l ≤ a ∧ (2*l = a → t = 1) := by
    intro a t l h1 h2 h3
    have hp : 0 < 1+t^2 := by linarith only [sq_nonneg t]
    have he : (a-2*l)*(1+t^2) = a*(t-1)^2 := by linarith only [h3]
    refine ⟨?_,?_,?_⟩
    · rw [(eq_div_iff hp.ne').2 h3]
      exact div_nonneg (mul_nonneg h1.le h2) hp.le
    · by_contra hn
      linarith only [he,mul_nonneg h1.le (sq_nonneg (t-1)),
        mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hn)) hp]
    · intro h
      by_contra hn
      rw [h] at he
      linarith only [he,mul_pos h1 (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
  obtain ⟨hl1,hl2,hl3⟩ := single A x L ha hx hl
  obtain ⟨hm1,hm2,hm3⟩ := single B y M hb (le_trans hx hxy.le) hm
  refine ⟨add_nonneg hl1 hm1,?_⟩
  by_contra hn
  have hx1 := hl3 (by linarith only [hl2,hm2,le_of_not_gt hn])
  have hy1 := hm3 (by linarith only [hl2,hm2,le_of_not_gt hn])
  linarith only [hx1,hy1,hxy]

theorem inside : Statement_inside := by
  intro H s t x y E S L _ hs ht _ _ he hS hl
  have h : (E-H)*(S-E)-L^2 = s*t*(x-y)^2 := by rw [he,hS,hl]; ring
  refine ⟨h,by linarith only [h,mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x-y))],⟨?_,?_⟩⟩
  · intro h0
    by_cases h1 : s = 0
    · exact Or.inl h1
    right
    by_cases h2 : t = 0
    · exact Or.inl h2
    right
    by_contra hn
    have hp := mul_ne_zero (mul_ne_zero h1 h2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)).ne'
    exact hp (by linarith only [h0,h])
  · rintro (h1 | h2 | h3)
    · rw [h1] at h
      linarith only [h]
    · rw [h2] at h
      linarith only [h]
    · rw [h3] at h
      linarith only [h]

theorem weight : Statement_weight := by
  intro s t x y R hs ht _ hxy hr
  have hp := add_pos hs ht
  have h := sub_pos.mpr hxy
  refine ⟨(eq_div_iff hp.ne').2 (by linarith only [hr]),?_,?_,?_⟩
  · by_contra hn
    linarith only [hr,mul_pos ht h,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hp.le]
  · by_contra hn
    linarith only [hr,mul_pos hs h,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hp.le]
  · apply (div_eq_div_iff h.ne' hp.ne').2
    linarith only [hr]

theorem work : Statement_work := by
  intro k L F c W V hk hl hf _ hw hv
  refine ⟨by rw [hw,hv]; ring,by rw [hw]; exact mul_nonneg (mul_nonneg hk.le hl) (sq_nonneg F),⟨?_,?_⟩⟩
  · intro h
    constructor
    · by_contra hn
      have hz := le_antisymm (le_of_not_gt hn) hl
      rw [hz] at hw
      linarith only [hw,h]
    · by_contra hn
      have hz := le_antisymm (le_of_not_gt hn) hf
      rw [hz] at hw
      linarith only [hw,h]
  · rintro ⟨ha,hb⟩
    rw [hw]
    exact mul_pos (mul_pos hk ha) (pow_pos hb 2)

theorem difference : Statement_difference := by
  intro y m hm
  rcases le_total 0 y with h | h
  · have h0 : -y ≤ 0 := by linarith only [h]
    rw [max_eq_right h0,max_eq_left h]
    refine ⟨abs_nonneg _,⟨?_,?_⟩,?_⟩
    · intro he
      exact (sub_eq_zero.mp (abs_eq_zero.mp he)).symm
    · intro he
      rw [he,sub_self,abs_zero]
    · intro he
      linarith only [he,hm]
  · have h0 : 0 ≤ -y := by linarith only [h]
    have hl : y-m ≤ 0 := by linarith only [h,hm]
    rw [max_eq_left h0,max_eq_right h,abs_of_nonpos hl]
    refine ⟨by linarith only [hm],⟨?_,?_⟩,?_⟩ <;> intro he <;> linarith only [he,hm]

theorem offset : Statement_offset := by
  intro E F L M b p q r s _ _ he hf hp hq hr hs
  have ha : (r-s)*(E+b)*(F+b) = L*F-M*E+b*(L-M) := by
    linarith only [congrArg (fun t : ℚ => t*(F+b)) hr,congrArg (fun t : ℚ => t*(E+b)) hs]
  refine ⟨?_,?_,ha,⟨?_,?_⟩⟩
  · linarith only [congrArg (fun t : ℚ => t*E) hr,congrArg (fun t : ℚ => t*(E+b)) hp]
  · linarith only [congrArg (fun t : ℚ => t*F) hs,congrArg (fun t : ℚ => t*(F+b)) hq]
  · intro h
    linarith only [ha,mul_pos (mul_pos (sub_pos.mpr h) he) hf]
  · intro h
    by_contra hn
    have h0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hn)) he.le
    linarith only [ha,h,mul_nonpos_of_nonpos_of_nonneg h0 hf.le]

theorem bracket : Statement_bracket := by
  intro a b c d E L ha he hE hc hl hL
  have hp := lt_of_lt_of_le ha he
  have hb := lt_of_lt_of_le hp hE
  refine ⟨(div_le_div_iff₀ hb hp).2 ?_,(div_le_div_iff₀ hp ha).2 ?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hE hc) (mul_le_mul_of_nonneg_right hl hb.le)
  · exact le_trans (mul_le_mul_of_nonneg_left he (le_trans hc hl)) (mul_le_mul_of_nonneg_right hL hp.le)
  · apply (eq_div_iff (mul_pos ha hb).ne').2
    have h1 : d/a*a = d := (eq_div_iff ha.ne').1 rfl
    have h2 : c/b*b = c := (eq_div_iff hb.ne').1 rfl
    linarith only [congrArg (fun r : ℚ => r*b) h1,congrArg (fun r : ℚ => r*a) h2]

theorem paired : Statement_paired := by
  intro r D x s t L M _ _ _ hs ht hl hm
  rw [hl,hm]
  refine ⟨by ring,?_,?_⟩
  · linarith only [congrArg (fun z : ℚ => z*s*t) hs,congrArg (fun z : ℚ => z*s*t) ht]
  · linarith only [congrArg (fun z : ℚ => z*(1+(r*x)^2)) hs,congrArg (fun z : ℚ => z*(1+x^2)) ht]

end
end LeapLib.Source.dielectrics491
