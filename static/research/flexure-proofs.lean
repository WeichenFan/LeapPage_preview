import LeapLib.Research.Source.Generated.flexure452

namespace LeapLib.Source.flexure452
noncomputable section

theorem moment : Statement_moment := by
  intro p d L c F S I M _ hd _ _ hi hm
  rw [hi,hm]
  constructor
  · intro h
    apply mul_right_cancel₀ hd.ne'
    linarith only [h]
  · intro h
    linarith only [congrArg (fun t : ℚ => t*d) h]

theorem angle : Statement_angle := by
  intro F c s hf hs hsc h
  have hc := lt_trans hs hsc
  refine ⟨?_, mul_lt_mul_of_pos_left hsc hf, ?_, ?_⟩
  · linarith only [congrArg (fun t : ℚ => F^2*t) h]
  · rw [div_eq_div_iff (mul_pos hf hc).ne' hc.ne']
    ring
  · rw [div_eq_div_iff (mul_pos hf hs).ne' hs.ne']
    ring

theorem length : Statement_length := by
  intro a b u v ha hab hu h
  have hb := lt_trans ha hab
  have h1 := (eq_div_iff hb.ne').2 h.symm
  have h2 : u-v = u*(b-a)/b := (eq_div_iff hb.ne').2 (by linarith only [h])
  refine ⟨h1,h2,?_,?_⟩
  · rw [h1]
    exact div_pos (mul_pos hu ha) hb
  · exact sub_pos.mp (by rw [h2]; exact div_pos (mul_pos hu (sub_pos.mpr hab)) hb)

theorem size : Statement_size := by
  intro r d L c C F G hr _ hl hc h
  have h1 := congrArg (fun t : ℚ => r^3*t) h
  constructor
  · constructor
    · intro h2
      apply mul_right_cancel₀ (mul_pos (mul_pos hr hl) hc).ne'
      linarith only [h1,h2]
    · intro h2
      rw [h2]
      linarith only [h1]
  · constructor
    · intro h2
      apply mul_right_cancel₀ (mul_pos hl hc).ne'
      linarith only [h1,h2]
    · intro h2
      rw [h2]
      linarith only [h1]

theorem curvature : Statement_curvature := by
  intro E H I d k h M u v he heh hi hd hk hm hn hu hv
  have h1 : u*I = M*d/2 := by
    rw [hu,← hm]
    ring
  have h2 : v*I = M*d/2 := by
    rw [hv,← hn]
    ring
  refine ⟨h1,mul_right_cancel₀ hi.ne' (h1.trans h2.symm),?_,?_⟩
  · by_contra ht
    have h3 := mul_le_mul_of_nonneg_left (le_of_not_gt ht)
      (mul_pos (lt_trans he heh) hi).le
    linarith only [h3,hm,hn,mul_pos (mul_pos (sub_pos.mpr heh) hi) hk]
  · linarith only [hu,mul_pos (mul_pos (sub_pos.mpr heh) hk) hd]

theorem energy : Statement_energy := by
  intro p d L E S P I W hp hd hl he hs hi h hw
  rw [hi] at hw
  have heq : 96*E*W = p*S^2*d^2*L := by
    apply mul_right_cancel₀ (mul_pos hp (pow_pos hd 4)).ne'
    linarith only [hw,congrArg (fun r : ℚ => r^2*L) h]
  refine ⟨heq,?_⟩
  by_contra hn
  linarith only [heq,mul_le_mul_of_nonneg_left (le_of_not_gt hn) he.le,
    mul_pos (mul_pos (mul_pos hp (pow_pos hs 2)) (pow_pos hd 2)) hl]

theorem contact : Statement_contact := by
  intro F c s m T hf hc hs hm ht
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have h1 : F*(c-m*s) ≤ F*c+T*s := by
    linarith only [mul_le_mul_of_nonneg_right hl hs.le]
  have h2 : F*c+T*s ≤ F*(c+m*s) := by
    linarith only [mul_le_mul_of_nonneg_right hu hs.le]
  refine ⟨h1,h2,?_,?_⟩
  · intro h
    exact ⟨(div_le_iff₀ (add_pos_of_pos_of_nonneg hc (mul_nonneg hm hs.le))).2 h2,
      (le_div_iff₀ (sub_pos.mpr h)).2 h1⟩
  · intro h
    refine ⟨-(F*c)/s,abs_le.mpr ⟨(le_div_iff₀ hs).2 ?_,(div_le_iff₀ hs).2 ?_⟩,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left h hf.le]
    · linarith only [mul_pos hf hc, mul_nonneg (mul_nonneg hm hf.le) hs.le]
    · have hz : (-(F*c)/s)*s = -(F*c) := (eq_div_iff hs.ne').1 rfl
      linarith only [hz]

theorem axial : Statement_axial := by
  intro F C d L c s hC hd hl hc hs h hbal
  have h1 : F = C*d^3/(L*c-d*s/8) :=
    (eq_div_iff (sub_pos.mpr h).ne').2 (by linarith only [hbal])
  refine ⟨h1,?_⟩
  rw [h1,div_lt_div_iff₀ (mul_pos hl hc) (sub_pos.mpr h)]
  linarith only [mul_pos (mul_pos hC (pow_pos hd 3)) (mul_pos hd hs)]

theorem neutral : Statement_neutral := by
  intro d L c s z hd hl hc _
  have h0 : 0 < 16*L*c := by linarith only [mul_pos hl hc]
  constructor
  · rw [eq_div_iff h0.ne']
    constructor <;> intro h <;> linarith only [h]
  · constructor
    · intro h
      have hh := h (-d/2) (le_refl _) (by linarith only [hd])
      by_contra hn
      linarith only [hh, mul_lt_mul_of_pos_right (lt_of_not_ge hn) hd]
    · intro h y hy _
      linarith only [mul_le_mul_of_nonneg_right h hd.le, mul_le_mul_of_nonneg_left hy h0.le]

theorem offset : Statement_offset := by
  intro a b u v h _ _ hv hvu h0 hm
  have hp := sub_pos.mpr hvu
  have hu := lt_trans hv hvu
  refine ⟨(eq_div_iff hp.ne').2 (by linarith only [hm]),?_,?_⟩
  · constructor
    · intro hh
      linarith only [hm,mul_nonneg hh hp.le]
    · intro hs
      by_contra hh
      linarith only [hm,hs,mul_lt_mul_of_pos_right (lt_of_not_ge hh) hp]
  · have h1 : (1/v)*v = 1 := (eq_div_iff hv.ne').1 rfl
    have h2 : (1/u)*u = 1 := (eq_div_iff hu.ne').1 rfl
    apply (eq_div_iff (mul_pos hu h0).ne').2
    calc
      (1/v-1/u)*(u*(a+h)) = (1/v)*(u*(a+h))-(1/u)*(u*(a+h)) := by ring
      _ = (1/v)*(v*(b+h))-(1/u)*(u*(a+h)) := by
        exact congrArg (fun t : ℚ => (1/v)*t-(1/u)*(u*(a+h))) hm
      _ = b-a := by
        linarith only [congrArg (fun t : ℚ => t*(b+h)) h1,congrArg (fun t : ℚ => t*(a+h)) h2]

theorem fit : Statement_fit := by
  intro x y z u v w d b t hx _ _ hd hb
  have hp : 0 < d := by linarith only [hd,pow_pos hx 2,sq_nonneg y,sq_nonneg z]
  have eqn : (u-x*t)^2+(v-y*t)^2+(w-z*t)^2 =
      ((u-x*b)^2+(v-y*b)^2+(w-z*b)^2)+d*(t-b)^2 := by
    rw [hd] at hb ⊢
    linarith only [congrArg (fun r : ℚ => (t-b)*r) hb]
  refine ⟨eqn,?_⟩
  intro h
  linarith only [eqn,mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]

theorem leverage : Statement_leverage := by
  intro q x y k b a h hx hq hb ha hh
  have hx2 := pow_pos hx 2
  have hpos := lt_trans hx2 hq
  have h1 : h < 1 := by rw [hh,div_lt_iff₀ hpos]; linarith only [hq]
  refine ⟨by rw [hh]; exact div_pos hx2 hpos, h1, ?_⟩
  apply (eq_div_iff (sub_pos.mpr h1).ne').2
  apply mul_right_cancel₀ hpos.ne'
  linarith only [congrArg (fun r : ℚ => r*(y-x*a)) ((eq_div_iff hpos.ne').1 hh),
    congrArg (fun r : ℚ => x*r) hb,congrArg (fun r : ℚ => x*r) ha]

theorem censor : Statement_censor := by
  intro p y hy
  refine ⟨max_le (by linarith only [hy,le_abs_self (y-p)]) (abs_nonneg _),?_,?_,?_⟩
  · intro e he
    by_cases h : p ≤ 5
    · refine ⟨5+e/2,by linarith only [he],?_⟩
      rw [abs_of_nonneg (show 0 ≤ 5+e/2-p by linarith only [h,he])]
      linarith only [he,le_max_left (5-p) 0]
    · refine ⟨p,lt_of_not_ge h,?_⟩
      rw [sub_self,abs_zero]
      linarith only [he,le_max_right (5-p) 0]
  · intro h
    rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [hy,le_abs_self (y-p)]
  · intro h
    exact ⟨p,h,by rw [sub_self,abs_zero]⟩

theorem uncertainty : Statement_uncertainty := by
  intro f F g l L m b c a h d k hf hfF hFg hl hlL hLm hb hbc hca hh hhd hdk
  have triple (x y z X Y Z : ℚ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (h1 : x ≤ X) (h2 : y ≤ Y) (h3 : z ≤ Z) : x*y*z ≤ X*Y*Z := by
    have hp := lt_of_lt_of_le hx h1
    have hq := lt_of_lt_of_le hy h2
    have hxy : x*y ≤ X*Y := le_trans (mul_le_mul_of_nonneg_right h1 hy.le)
      (mul_le_mul_of_nonneg_left h2 hp.le)
    exact le_trans (mul_le_mul_of_nonneg_right hxy hz.le)
      (mul_le_mul_of_nonneg_left h3 (mul_pos hp hq).le)
  have cube (x y : ℚ) (hx : 0 < x) (hxy : x ≤ y) : x^3 ≤ y^3 := by
    linarith only [triple x x x y y y hx hx hx hxy hxy hxy]
  have hF := lt_of_lt_of_le hf hfF
  have hL := lt_of_lt_of_le hl hlL
  have hc := lt_of_lt_of_le hb hbc
  have hd := lt_of_lt_of_le hh hhd
  constructor
  · calc
      f*l*b/k^3 ≤ f*l*b/d^3 :=
        div_le_div_of_nonneg_left (mul_pos (mul_pos hf hl) hb).le (pow_pos hd 3) (cube d k hd hdk)
      _ ≤ F*L*c/d^3 :=
        div_le_div_of_nonneg_right (triple f l b F L c hf hl hb hfF hlL hbc) (pow_pos hd 3).le
  · calc
      F*L*c/d^3 ≤ F*L*c/h^3 :=
        div_le_div_of_nonneg_left (mul_pos (mul_pos hF hL) hc).le (pow_pos hh 3) (cube h d hh hhd)
      _ ≤ g*m*a/h^3 :=
        div_le_div_of_nonneg_right (triple F L c g m a hF hL hc hFg hLm hca) (pow_pos hh 3).le

theorem bias : Statement_bias := by
  intro x y u v hx hy hu hv
  have h := add_pos hx hy
  have hd : 0 < 2*x*y*(x+y) := by linarith only [mul_pos (mul_pos hx hy) h]
  have he : (u+v)/2 - 2/(x+y) = (x-y)^2/(2*x*y*(x+y)) := by
    have h1 : (2/(x+y))*(x+y) = 2 := (eq_div_iff h.ne').1 rfl
    apply (eq_div_iff hd.ne').2
    linarith only [congrArg (fun t : ℚ => t*y*(x+y)) hu,
      congrArg (fun t : ℚ => t*x*(x+y)) hv,congrArg (fun t : ℚ => t*x*y) h1]
  refine ⟨he,?_⟩
  intro hn
  apply sub_pos.mp
  rw [he]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) hd

theorem limits : Statement_limits := by
  intro a b c d ha hab _ hcd
  constructor
  · rintro ⟨k,_,hak,hkb,hck,hkd⟩
    exact ⟨le_trans hak hkd, le_trans hck hkb⟩
  · rintro ⟨had,hcb⟩
    exact ⟨max a c,le_trans ha (le_max_left _ _),le_max_left _ _,max_le hab hcb,
      le_max_right _ _,max_le had hcd⟩

theorem threshold : Statement_threshold := by
  intro h hh hu
  have h1 : 0 < (5+h)-4 := by linarith only [hh]
  have h2 : (5+h)-7 < 0 := by linarith only [hu]
  rw [abs_of_pos h1,abs_of_neg h2,abs_of_pos (show (0 : ℚ) < 7-4 by norm_num),sub_self,abs_zero]
  exact ⟨by linarith only [hh],by linarith only [hu],by linarith only [hu],
    by norm_num,by norm_num⟩

theorem release : Statement_release := by
  intro R B a h u v _ hb _ hh hu hv
  have he : (v-u)/h = R-B*(a+h/2) := by
    rw [div_eq_iff hh.ne',hu,hv]
    ring
  refine ⟨he,by linarith only [he,mul_pos hb hh],?_,?_⟩
  · have h1 : (v-u)/h < 0 ↔ R < B*(a+h/2) := by rw [he,sub_neg]
    rw [div_lt_iff₀ hh,zero_mul,sub_neg] at h1
    exact h1
  · have h2 : (v-u)/h = 0 ↔ R = B*(a+h/2) := by rw [he,sub_eq_zero]
    rw [div_eq_iff hh.ne',zero_mul,sub_eq_zero] at h2
    exact h2

theorem barrier : Statement_barrier := by
  intro R B a t hr hb _ ht
  have h0 : t = R/B := (eq_div_iff hb.ne').2 (by linarith only [ht])
  have h : (R*t-B*t^2/2)-(R*a-B*a^2/2) = B*(a-t)^2/2 := by
    rw [← ht]
    ring
  refine ⟨by rw [h0]; exact div_pos hr hb,h0,h,?_⟩
  intro hn
  linarith only [h,mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]

theorem notch : Statement_notch := by
  intro p a E g u v hp ha _ _ hu hv h1 h2
  have h : (u-2*v)*(u+2*v) = 0 := by
    apply mul_left_cancel₀ (mul_pos hp ha).ne'
    linarith only [h1,h2]
  have hs : 0 < u+2*v := by linarith only [hu,hv]
  linarith only [(mul_eq_zero.mp h).resolve_right hs.ne']

theorem detection : Statement_detection := by
  intro a b t h f _ hm ha hb ht hfirst
  have hd := sub_pos.mpr (lt_of_lt_of_le ha hb)
  refine ⟨?_,?_,?_⟩
  · by_contra hn
    linarith only [ha,ht,hm t a (le_of_not_gt hn)]
  · by_contra hn
    linarith only [hb,hfirst b (lt_of_not_ge hn)]
  · intro hi
    have he : t-a = (h-f a)*(b-a)/(f b-f a) := by
      rw [eq_div_iff hd.ne',← ht]
      linarith only [hi]
    linarith only [he]

theorem sampling : Statement_sampling := by
  intro b h a t hl hu
  have ha : 0 < a := by linarith only [hl,hu]
  have he : b+a-(b+4*a*t*(1-t)) = a*(2*t-1)^2 := by ring
  refine ⟨by linarith only [hl],by linarith only [hl],by linarith only [hu],
    by linarith only [he,mul_nonneg ha.le (sq_nonneg (2*t-1))],?_⟩
  constructor
  · intro h0
    by_contra hn
    have h1 : 2*t-1 ≠ 0 := by
      intro h2
      exact hn (by linarith only [h2])
    linarith only [he,h0,mul_pos ha (sq_pos_of_ne_zero h1)]
  · intro h0
    rw [h0]
    ring

theorem fragment : Statement_fragment := by
  intro x y a p _ _ ha _
  exact ⟨by ring,by ring,by linarith only [ha]⟩

theorem balance : Statement_balance := by
  intro m n u v w g a H hm hn _ _ hw
  have hd : 0 < 2*(m+n) := by linarith only [hm,hn]
  have eqn : (m*u^2+n*v^2)/2-(m+n)*w^2/2 = m*n*(u-v)^2/(2*(m+n)) := by
    apply (eq_div_iff hd.ne').2
    linarith only [congrArg (fun r : ℚ => r^2) hw]
  refine ⟨by linarith only [eqn],?_⟩
  intro h
  have hk := div_nonneg (mul_nonneg (mul_pos hm hn).le (sq_nonneg (u-v))) hd.le
  refine ⟨by linarith only [h,hk,eqn],?_⟩
  have hr : m*n*(u-v)^2/(2*(m+n)) ≤ H-2*g*a-(m+n)*w^2/2 := by linarith only [h,eqn]
  linarith only [(div_le_iff₀ hd).1 hr]

end
end LeapLib.Source.flexure452
