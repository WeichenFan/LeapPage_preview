import LeapLib.Research.Source.Generated.rocks501

namespace LeapLib.Source.rocks501
noncomputable section

theorem velocity : Statement_velocity := by
  intro r K G p s hr hk _ hp hs h1 h2
  have he : 3*p^2-4*s^2 = 3*K/r := by
    apply (eq_div_iff hr.ne').2
    linarith only [h1,h2]
  have h : 4*s^2 < 3*p^2 := by
    linarith only [he,div_pos (mul_pos (show (0 : ℚ) < 3 by norm_num) hk) hr]
  refine ⟨he,h,?_⟩
  by_contra hn
  linarith only [h,sq_nonneg s,mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (add_pos hs hp).le]

theorem recover : Statement_recover := by
  intro r p s K G H J _ _ _ h1 h2 h3 h4
  refine ⟨?_,?_,?_⟩ <;> linarith only [h1,h2,h3,h4]

theorem density : Statement_density := by
  intro r K G p s c hr hk hg _ _ hc hp hs
  refine ⟨mul_pos hc hr,mul_pos hc hk,mul_pos hc hg,?_,?_,?_⟩
  · linarith only [congrArg (fun a : ℚ => c*a) hp]
  · linarith only [congrArg (fun a : ℚ => c*a) hs]
  · intro h
    constructor
    · intro he
      exact h (mul_right_cancel₀ hk.ne' (by linarith only [he]))
    · intro he
      exact h (mul_right_cancel₀ hg.ne' (by linarith only [he]))

theorem admissible : Statement_admissible := by
  intro r p s hr _ hs
  constructor
  · rintro ⟨K,G,hk,_,h1,h2⟩
    by_contra hn
    linarith only [h1,h2,hk,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hr.le]
  · intro h
    refine ⟨r*(3*p^2-4*s^2)/3,r*s^2,?_,mul_pos hr (pow_pos hs 2),by ring,rfl⟩
    exact div_pos (mul_pos hr (sub_pos.mpr h)) (by norm_num)

theorem ratio : Statement_ratio := by
  intro r K G p s _ hk hg _ hs h1 h2
  have he : (K+4*G/3)/G = p^2/s^2 := by
    apply (div_eq_div_iff hg.ne' (pow_pos hs 2).ne').2
    linarith only [congrArg (fun a : ℚ => a*s^2) h1,congrArg (fun a : ℚ => a*p^2) h2]
  have hx : K/G = p^2/s^2-4/3 := by
    rw [← he]
    have h : (4*G/3)/G = 4/3 := (div_eq_iff hg.ne').2 (by ring)
    rw [add_div,h]
    ring
  exact ⟨hx,by linarith only [hx,div_pos hk hg]⟩

theorem difference : Statement_difference := by
  intro r K G H J p s P S hr h1 h2 h3 h4
  have he : 3*(H-K) = r*(3*(P-p)*(P+p)-4*(S-s)*(S+s)) := by linarith only [h1,h2,h3,h4]
  refine ⟨he,⟨?_,?_⟩⟩
  · intro hx
    by_contra hn
    linarith only [hx,he,mul_nonneg hr.le (sub_nonneg.mpr (le_of_not_gt hn))]
  · intro hx
    linarith only [he,mul_neg_of_pos_of_neg hr (sub_neg.mpr hx)]

theorem shear : Statement_shear := by
  intro r s G J e hr hs he hg hj
  have hp : 0 < G := by rw [hg]; exact mul_pos hr (pow_pos hs 2)
  have h : (J-G)/G = 2*e+e^2 := by
    apply (div_eq_iff hp.ne').2
    rw [hg,hj]
    ring
  have h1 : J-G = G*(2+e)*e := by rw [hg,hj]; ring
  have h2 := mul_pos hp (show 0 < 2+e by linarith only [he])
  refine ⟨h,by linarith only [h,sq_nonneg e],⟨?_,?_⟩⟩
  · intro ht
    by_contra hn
    linarith only [ht,h1,mul_nonneg h2.le (le_of_not_gt hn)]
  · intro ht
    linarith only [h1,mul_neg_of_pos_of_neg h2 ht]

theorem isotropy : Statement_isotropy := by
  intro r K G p P a b m hr hp hP h1 h2
  have he : p = P := by
    apply mul_left_cancel₀ (mul_pos hr (add_pos hp hP)).ne'
    linarith only [h1,h2]
  have ha : |m-a| ≤ max |m-a| |m-b| := le_max_left _ _
  have hb : |m-b| ≤ max |m-a| |m-b| := le_max_right _ _
  refine ⟨he,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [(abs_le.mp ha).2,(abs_le.mp hb).1]
  · linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2]
  · have h3 : (a+b)/2-a = -((a-b)/2) := by ring
    have h4 : (a+b)/2-b = (a-b)/2 := by ring
    rw [h3,h4,abs_neg,max_self,abs_div,abs_of_pos (show (0 : ℚ) < 2 by norm_num)]

theorem polarized : Statement_polarized := by
  intro a b m E he
  have h : E = (m-(a+b)/2)^2+(a-b)^2/4 := by linarith only [he]
  refine ⟨h,by linarith only [h,sq_nonneg (m-(a+b)/2)],⟨?_,?_⟩⟩
  · intro ht
    by_contra hn
    have h0 : m-(a+b)/2 ≠ 0 := fun hx => hn (by linarith only [hx])
    linarith only [h,ht,sq_pos_of_ne_zero h0]
  · intro ht
    have hx : m = (a+b)/2 := by linarith only [ht]
    rw [h,hx]
    ring

theorem variance : Statement_variance := by
  intro a b c d u m S T hu hs ht
  have h : T = S+4*(m-u)^2 := by
    linarith only [hs,ht,congrArg (fun r : ℚ => r*(m-u)) hu]
  refine ⟨h,by linarith only [h,sq_nonneg (m-u)],⟨?_,?_⟩⟩
  · intro hx
    by_contra hn
    linarith only [h,hx,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  · intro hx
    rw [h,hx]
    ring

theorem «split» : Statement_split := by
  intro r s t G J hr hs ht hg hj
  have he : G-J = r*(s+t)*(s-t) := by rw [hg,hj]; ring
  have h := mul_pos hr (add_pos hs ht)
  refine ⟨?_,⟨?_,?_⟩⟩
  · rw [he,abs_mul,abs_of_pos h]
  · intro hx
    apply mul_left_cancel₀ h.ne'
    linarith only [hx,he]
  · intro hx
    rw [hg,hj,hx]

theorem worst : Statement_worst := by
  intro a b x y ha hb hx hy
  constructor
  · rintro ⟨v,_,h1,h2⟩
    obtain ⟨hl,hu⟩ := abs_le.mp h1
    obtain ⟨hk,ht⟩ := abs_le.mp h2
    apply abs_le.mpr
    constructor <;> linarith only [hl,hu,hk,ht]
  · intro h
    obtain ⟨h1,h2⟩ := abs_le.mp h
    have hl := add_pos_of_pos_of_nonneg ha hx
    have hu := add_pos_of_pos_of_nonneg hb hy
    rcases le_total (a+x) (b+y) with h0 | h0
    · refine ⟨a+x,hl,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [h1,h2,hx,hy,h0]
    · refine ⟨b+y,hu,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [h1,h2,hx,hy,h0]

theorem uncertain : Statement_uncertain := by
  intro r a b c d p s K hr ha hap hpb hc hcs hsd hk
  have hp := lt_of_lt_of_le ha hap
  have hs := lt_of_lt_of_le hc hcs
  have hb := lt_of_lt_of_le hp hpb
  have hd := lt_of_lt_of_le hs hsd
  have square : ∀ x y : ℚ, 0 < x → 0 < y → x ≤ y → r*x^2 ≤ r*y^2 := by
    intro x y hx hy hxy
    linarith only [mul_nonneg (mul_pos hr (add_pos hx hy)).le (sub_nonneg.mpr hxy)]
  refine ⟨?_,?_,⟨?_,?_⟩⟩
  · linarith only [hk,square a p ha hp hap,square s d hs hd hsd]
  · linarith only [hk,square p b hp hb hpb,square c s hc hs hcs]
  · intro h
    by_contra hn
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr (le_of_not_gt hn))]
  · intro h
    linarith only [mul_pos hr (sub_pos.mpr h)]

theorem scaling : Statement_scaling := by
  intro r R p s K G H J hr _ _ hs hk h1 h2 h3 h4
  have hg : R*G = r*J := by rw [← h2,← h4]; ring
  have he : R*K = r*H := by
    linarith only [hg,congrArg (fun a : ℚ => R*a) h1,congrArg (fun a : ℚ => r*a) h3]
  refine ⟨he,hg,?_⟩
  intro h
  constructor
  · by_contra hn
    linarith only [he,mul_lt_mul_of_pos_right h hk,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hr.le]
  · rw [← h2,← h4]
    exact mul_lt_mul_of_pos_right h (pow_pos hs 2)

theorem monotone : Statement_monotone := by
  intro r p P K G H J hr hp hP hk hg hs h1 h2
  have he : 3*r*(P-p)*(P+p) = 3*(H-K)+4*(J-G) := by linarith only [h1,h2]
  refine ⟨he,?_⟩
  by_contra hn
  have hn' := mul_nonpos_of_nonneg_of_nonpos (mul_pos hr (add_pos hP hp)).le
    (sub_nonpos.mpr (le_of_not_gt hn))
  rcases hs with hx | hx <;> linarith only [he,hn',hk,hg,hx]

theorem degrade : Statement_degrade := by
  intro r K G p P a b hr hk hg hp _ _ _ _ _ h1 h2
  have hd : 0 < 3*K+4*G := by linarith only [hk,hg]
  have he : P^2/p^2 = (3*a*K+4*b*G)/(3*K+4*G) := by
    apply (div_eq_div_iff (pow_pos hp 2).ne' hd.ne').2
    rw [← h1,← h2]
    ring
  refine ⟨he,?_,?_⟩
  · rw [he]
    apply (le_div_iff₀ hd).2
    linarith only [mul_le_mul_of_nonneg_right (min_le_left a b) hk.le,
      mul_le_mul_of_nonneg_right (min_le_right a b) hg.le]
  · rw [he]
    apply (div_le_iff₀ hd).2
    linarith only [mul_le_mul_of_nonneg_right (le_max_left a b) hk.le,
      mul_le_mul_of_nonneg_right (le_max_right a b) hg.le]

theorem interpolate : Statement_interpolate := by
  intro r a b x y z t hr hx hy hz ht hu ha hb hc
  have he : z^2 = (1-t)*x^2+t*y^2 := by
    apply mul_left_cancel₀ hr.ne'
    rw [← ha,← hb] at hc
    linarith only [hc]
  have hd : z^2-((1-t)*x+t*y)^2 = t*(1-t)*(x-y)^2 := by rw [he]; ring
  have hp := sub_nonneg.mpr hu
  have hn := mul_nonneg (mul_nonneg ht hp) (sq_nonneg (x-y))
  refine ⟨he,hd,?_⟩
  by_contra h
  have hs : 0 < (1-t)*x+t*y+z := by
    linarith only [hz,mul_nonneg hp hx.le,mul_nonneg ht hy.le]
  linarith only [hn,hd,mul_pos (sub_pos.mpr (lt_of_not_ge h)) hs]

theorem plateau : Statement_plateau := by
  intro A B C q h X Y Z hb hc hq hh hx hy hz
  have ha := add_pos_of_pos_of_nonneg hc hq
  have hd := add_pos ha hh
  have he : 0 < C+q+2*h := by linarith only [ha,hh]
  have hp := mul_pos (mul_pos ha hd) he
  have h1 : (Y-X)*((C+q)*(C+q+h)) = B*C*h := by
    linarith only [congrArg (fun a : ℚ => a*(C+q+h)) hx,congrArg (fun a : ℚ => a*(C+q)) hy]
  have h2 : (Z-Y)*((C+q+h)*(C+q+2*h)) = B*C*h := by
    linarith only [congrArg (fun a : ℚ => a*(C+q+2*h)) hy,congrArg (fun a : ℚ => a*(C+q+h)) hz]
  have h3 : ((Y-X)-(Z-Y))*((C+q)*(C+q+h)*(C+q+2*h)) = 2*B*C*h^2 := by
    linarith only [congrArg (fun a : ℚ => a*(C+q+2*h)) h1,congrArg (fun a : ℚ => a*(C+q)) h2]
  refine ⟨h1,h3,?_,?_,?_⟩
  · by_contra hn
    linarith only [h2,mul_neg_of_neg_of_pos (lt_of_not_ge hn) (mul_pos hd he),
      mul_nonneg (mul_nonneg hb hc.le) hh.le]
  · by_contra hn
    linarith only [h3,mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hn)) hp,
      mul_nonneg (mul_nonneg hb hc.le) (sq_nonneg h)]
  · intro ht
    by_contra hn
    linarith only [h3,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hn)) hp.le,
      mul_pos (mul_pos ht hc) (pow_pos hh 2)]

theorem history : Statement_history := by
  intro a b m _ hab
  have ha := le_abs_self (m-a)
  have hb := neg_le_abs (m-b)
  refine ⟨by linarith only [ha,hb],⟨?_,?_⟩,?_⟩
  · intro he
    constructor
    · linarith only [he,hb,neg_le_abs (m-a)]
    · linarith only [he,ha,le_abs_self (m-b)]
  · rintro ⟨hx,hy⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonpos (sub_nonpos.mpr hy)]
    ring
  · intro hx
    rw [hx,abs_of_nonpos (sub_nonpos.mpr hab.le)]
    ring

theorem arrival : Statement_arrival := by
  intro L p s a b hl hs hsp ha hb
  have hp := lt_trans hs hsp
  have he : a = L/p := (eq_div_iff hp.ne').2 (by linarith only [ha])
  have h : 0 < a := by rw [he]; exact div_pos hl hp
  have ht : b-a = L*(p-s)/(p*s) := by
    apply (eq_div_iff (mul_pos hp hs).ne').2
    linarith only [congrArg (fun t : ℚ => s*t) ha,congrArg (fun t : ℚ => p*t) hb]
  refine ⟨h,ht,?_,?_⟩
  · apply sub_pos.mp
    rw [ht]
    exact div_pos (mul_pos hl (sub_pos.mpr hsp)) (mul_pos hp hs)
  · apply (div_eq_div_iff h.ne' hs.ne').2
    linarith only [ha,hb]

theorem delay : Statement_delay := by
  intro a b d ha hab hd
  have hp := add_pos ha hd
  refine ⟨(lt_div_iff₀ hp).2 ?_,(div_lt_div_iff₀ hp ha).2 ?_,?_⟩
  · linarith only [hab]
  · linarith only [mul_pos hd (sub_pos.mpr hab)]
  · apply (eq_div_iff (mul_pos ha hp).ne').2
    have h1 : b/a*a = b := (eq_div_iff ha.ne').1 rfl
    have h2 : (b+d)/(a+d)*(a+d) = b+d := (eq_div_iff hp.ne').1 rfl
    linarith only [congrArg (fun t : ℚ => t*(a+d)) h1,congrArg (fun t : ℚ => t*a) h2]

theorem horizon : Statement_horizon := by
  intro x y p s T U hx hy hp hs ht hu
  have hn : 0 < T := by rw [ht]; exact add_pos (div_pos hx hp) (div_pos hy hs)
  have hd := add_pos (mul_pos hx hs) (mul_pos hy hp)
  have h1 : x/p*p = x := (eq_div_iff hp.ne').1 rfl
  have h2 : y/s*s = y := (eq_div_iff hs.ne').1 rfl
  have h3 : T*p*s = x*s+y*p := by
    rw [ht]
    linarith only [congrArg (fun t : ℚ => t*s) h1,congrArg (fun t : ℚ => t*p) h2]
  have he : U*(x*s+y*p) = (x+y)*p*s := by rw [← h3,← hu]; ring
  refine ⟨hn,(eq_div_iff hd.ne').2 he,?_⟩
  intro hh
  rw [hh] at he
  have h4 : U*(p+s) = 2*p*s := by
    apply mul_left_cancel₀ hy.ne'
    linarith only [he]
  have h5 := add_pos hp hs
  have h6 : 0 < 2*(p+s) := by linarith only [h5]
  have h7 : (p+s)/2-U = (p-s)^2/(2*(p+s)) := by
    apply (eq_div_iff h6.ne').2
    linarith only [h4]
  refine ⟨(eq_div_iff h5.ne').2 h4,h7,?_⟩
  linarith only [h7,div_nonneg (sq_nonneg (p-s)) h6.le]

theorem pressure : Statement_pressure := by
  intro a b q Q t h
  refine ⟨by ring,by ring,?_⟩
  intro A B h1 h2
  have hb : B = b := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    linarith only [h1,h2]
  rw [hb] at h1
  exact ⟨by linarith only [h1],hb⟩

theorem path : Statement_path := by
  intro a b c u v w t x y X Y hs ht h1 h2
  have hd : (a+t*u)+(b+t*v)*X+(c+t*w)*Y-(a+b*X+c*Y) = t*(u+v*X+w*Y) := by ring
  refine ⟨?_,?_,hd,?_⟩
  · rcases hs with hv | hw
    · left
      intro h
      exact mul_ne_zero ht hv (by linarith only [h])
    · right
      intro h
      exact mul_ne_zero ht hw (by linarith only [h])
  · linarith only [congrArg (fun r : ℚ => t*r) h1]
  · intro h
    exact mul_ne_zero ht h2 (by linarith only [h,hd])

end
end LeapLib.Source.rocks501
