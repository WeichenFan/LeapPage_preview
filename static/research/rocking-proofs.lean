import LeapLib.Research.Source.Generated.rocking565

namespace LeapLib.Source.rocking565
noncomputable section

theorem balance : Statement_balance := by
  intro m g b h F N x hm hg hb hh hf hn hx
  have hp := lt_trans hb hh
  have hw := mul_pos hm hg
  rw [hn] at hx
  refine ⟨?_,div_pos (mul_pos hw hb) hp,?_,?_⟩
  · by_contra bad
    linarith only [hx,mul_nonneg hf hp.le,mul_neg_of_pos_of_neg hw (lt_of_not_ge bad)]
  · rw [le_div_iff₀ hp]
    constructor
    · intro h1
      linarith only [hx,mul_le_mul_of_nonneg_left h1 hw.le]
    · intro h1
      by_contra bad
      linarith only [hx,h1,mul_lt_mul_of_pos_left (lt_of_not_ge bad) hw]
  · rw [eq_div_iff hp.ne']
    constructor
    · intro h1
      rw [h1] at hx
      exact hx.symm
    · intro h1
      exact mul_left_cancel₀ hw.ne' (hx.trans h1)

theorem slide : Statement_slide := by
  intro m g b h u hm hg hb hh hu
  have hp := lt_trans hb hh
  have hw := mul_pos hm hg
  refine ⟨mul_nonneg hu hw.le,?_,?_,?_⟩
  · rw [lt_div_iff₀ hp,lt_div_iff₀ hp]
    constructor
    · intro r
      by_contra bad
      linarith only [r,mul_le_mul_of_nonneg_left (le_of_not_gt bad) hw.le]
    · intro r
      linarith only [mul_lt_mul_of_pos_left r hw]
  · rw [eq_div_iff hp.ne',eq_div_iff hp.ne']
    constructor
    · intro r
      apply mul_left_cancel₀ hw.ne'
      linarith only [r]
    · intro r
      linarith only [congrArg (fun z : ℚ => (m*g)*z) r]
  · rw [div_lt_iff₀ hp,div_lt_iff₀ hp]
    constructor
    · intro r
      by_contra bad
      linarith only [r,mul_le_mul_of_nonneg_left (le_of_not_gt bad) hw.le]
    · intro r
      linarith only [mul_lt_mul_of_pos_left r hw]

theorem uplift : Statement_uplift := by
  intro m n g a b h s hm hn hg ha hb hh hs
  have hp := lt_trans hb hh
  have hw := mul_pos hn hs
  refine ⟨?_,?_,?_,div_pos (mul_pos hg hb) hp,mul_nonneg hm.le ha⟩
  · rw [le_div_iff₀ hp]
    constructor
    · intro r
      by_contra bad
      linarith only [r,mul_lt_mul_of_pos_left (lt_of_not_ge bad) hm]
    · intro r
      linarith only [mul_le_mul_of_nonneg_left r hm.le]
  · rw [le_div_iff₀ hp]
    constructor
    · intro r
      by_contra bad
      linarith only [r,mul_lt_mul_of_pos_left (lt_of_not_ge bad) hw]
    · intro r
      linarith only [mul_le_mul_of_nonneg_left r hw.le]
  · apply (div_eq_div_iff (mul_pos hs hp).ne' hp.ne').2
    ring

theorem pivot : Statement_pivot := by
  intro m g b h d J I hm hg hb hh hd hr hj hi
  have hp : 0 < 4*d := by linarith only [hd]
  have hx : J = m*d^2/3 := by
    rw [hj,hr]
    ring
  have he : I = 4*m*d^2/3 := by
    rw [hi,hx]
    ring
  have ht : 0 < I := by linarith only [he,mul_pos hm (pow_pos hd 2)]
  refine ⟨?_,hx,he,ht,?_,div_pos (mul_pos (mul_pos hm hg) hd) ht⟩
  · by_contra bad
    have hw := mul_nonneg (sub_nonneg.mpr (le_of_not_gt bad)) (add_pos (lt_trans hb hh) hd).le
    linarith only [hr,hw,pow_pos hb 2]
  · apply (div_eq_div_iff ht.ne' hp.ne').2
    rw [he]
    ring

theorem frequency : Statement_frequency := by
  intro d g s P Q hd hg hs ha hb
  have hu : 0 < 3*g := by linarith only [hg]
  have hv : 0 < 4*d := by linarith only [hd]
  have hw : 0 < 4*(s*d) := by linarith only [mul_pos hs hd]
  have hp : 0 < P := by
    rw [ha]
    exact div_pos hu hv
  have hq : 0 < Q := by
    rw [hb]
    exact div_pos hu hw
  have he : Q = P/s := by
    apply (eq_div_iff hs.ne').2
    apply mul_right_cancel₀ hv.ne'
    linarith only [(eq_div_iff hv.ne').1 ha,(eq_div_iff hw.ne').1 hb]
  refine ⟨hp,hq,he,?_,?_⟩
  · rw [he,div_lt_iff₀ hs]
    constructor
    · intro r
      by_contra bad
      linarith only [r,mul_le_mul_of_nonneg_left (le_of_not_gt bad) hp.le]
    · intro r
      linarith only [mul_lt_mul_of_pos_left r hp]
  · rw [he,div_eq_iff hs.ne']
    constructor
    · intro r
      apply mul_left_cancel₀ hp.ne'
      linarith only [r]
    · intro r
      rw [r,mul_one]

theorem angle : Statement_angle := by
  intro b h g hb hh hg
  have hp := lt_trans hb hh
  have hx : b/h*h = b := (eq_div_iff hp.ne').1 rfl
  have hy : h/b*b = h := (eq_div_iff hb.ne').1 rfl
  refine ⟨div_pos hb hp,?_,?_,?_,?_,?_,by norm_num⟩
  · rw [div_lt_iff₀ hp,one_mul]
    exact hh
  · rw [lt_div_iff₀ hb,one_mul]
    exact hh
  · apply mul_right_cancel₀ (mul_pos hp hb).ne'
    linarith only [congrArg (fun z : ℚ => z*(h/b)*b) hx,congrArg (fun z : ℚ => b*z) hy]
  · exact (div_lt_iff₀ hp).2 (mul_lt_mul_of_pos_left hh hg)
  · exact (lt_div_iff₀ hb).2 (mul_lt_mul_of_pos_left hh hg)

theorem direction : Statement_direction := by
  intro P a x y hp ha hx hu hl hy
  have hn := mul_neg_of_pos_of_neg hp (sub_neg.mpr hu)
  have hq : 0 < P*(y+a) := mul_pos hp (by linarith only [hl])
  have hr := mul_pos hp ha
  exact ⟨hn,hq,mul_neg_of_pos_of_neg hx hn,mul_neg_of_neg_of_pos hy hq,
         by linarith only [hr],by linarith only [hr],by linarith only [hr]⟩

theorem reflection : Statement_reflection := by
  intro P a x v w u hx ha
  refine ⟨by linarith only [ha],by linarith only [hx],?_,by ring⟩
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by linarith only [h],by linarith only [k]⟩
  · rintro ⟨h,k⟩
    exact ⟨by linarith only [h],by linarith only [k]⟩

theorem translation : Statement_translation := by
  intro P a x y u v hp _ _
  refine ⟨by ring,?_,?_⟩
  · constructor <;> intro h <;> linarith only [h]
  · intro hu hv
    constructor
    · intro h
      by_contra bad
      linarith only [hu,hv,h,mul_le_mul_of_nonneg_left (le_of_not_gt bad) hp.le]
    · intro h
      linarith only [hu,hv,mul_lt_mul_of_pos_left h hp]

theorem restoration : Statement_restoration := by
  intro m b h d I u v e hm hb hh hd hi hv he
  have hs : 0 < d^2 := by
    rw [hd]
    exact add_pos (pow_pos hb 2) (pow_pos (lt_trans hb hh) 2)
  have hp : 0 < I := by linarith only [hi,mul_pos hm hs]
  have hx : 0 < 2*d^2 := by linarith only [hs]
  have hr : (1-e)*(2*d^2) = 3*b^2 := by
    apply (eq_div_iff hx.ne').1
    linarith only [he]
  have ht : v = e*u := by
    apply mul_left_cancel₀ hp.ne'
    rw [hi] at hv ⊢
    linarith only [hv,congrArg (fun z : ℚ => m*u*z) hr]
  refine ⟨hp,ht,?_,?_⟩
  · intro h1
    exact (div_eq_iff h1).2 ht
  · intro h1
    rw [ht,h1,mul_zero]

theorem retain : Statement_retain := by
  intro b h e hb hh he
  have hs := pow_pos hb 2
  have hu := mul_pos (sub_pos.mpr hh) (add_pos (lt_trans hb hh) hb)
  have hp : 0 < 2*(b^2+h^2) := by linarith only [hs,sq_nonneg h]
  have hl : (1 : ℚ)/4 < e := by
    have ht : 3*b^2/(2*(b^2+h^2)) < 3/4 := by
      apply (div_lt_iff₀ hp).2
      linarith only [hu]
    linarith only [he,ht]
  have hr : e < 1 := by
    have hn : 0 < 3*b^2 := by linarith only [hs]
    linarith only [he,div_pos hn hp]
  have hq : 0 < e := by linarith only [hl]
  have ha : 0 < e+1/4 := by linarith only [hl]
  exact ⟨hl,hr,by linarith only [mul_pos (sub_pos.mpr hl) ha],
         by linarith only [mul_lt_mul_of_pos_left hr hq],by norm_num⟩

theorem squash : Statement_squash := by
  intro b c h e f hb hbc hch he hf
  have hc := lt_trans hb hbc
  have hh := lt_trans hc hch
  have hp : 0 < 2*(b^2+h^2) := by linarith only [pow_pos hb 2,sq_nonneg h]
  have hq : 0 < 2*(c^2+h^2) := by linarith only [pow_pos hc 2,sq_nonneg h]
  have hd := mul_pos hp (add_pos (pow_pos hc 2) (pow_pos hh 2))
  have ha : (1-e)*(2*(b^2+h^2)) = 3*b^2 := by
    apply (eq_div_iff hp.ne').1
    linarith only [he]
  have hk : (1-f)*(2*(c^2+h^2)) = 3*c^2 := by
    apply (eq_div_iff hq.ne').1
    linarith only [hf]
  have hx : e-f = 3*h^2*(c^2-b^2)/(2*(b^2+h^2)*(c^2+h^2)) := by
    apply (eq_div_iff hd.ne').2
    linarith only [congrArg (fun z : ℚ => z*(c^2+h^2)) ha,
                   congrArg (fun z : ℚ => z*(b^2+h^2)) hk]
  have hs : 0 < c^2-b^2 := by
    linarith only [mul_pos (sub_pos.mpr hbc) (add_pos hc hb)]
  have ht : 0 < 3*h^2 := by linarith only [pow_pos hh 2]
  exact ⟨hx,by linarith only [hx,div_pos (mul_pos ht hs) hd]⟩

theorem ratio : Statement_ratio := by
  intro b h d g s hb hh hr hd hg hs
  have hp : 0 < 4*d := by linarith only [hd]
  have hq : 0 < 4*(s*d) := by linarith only [mul_pos hs hd]
  have hu : 0 < 3*g := by linarith only [hg]
  have hx : 0 < 2*d^2 := by linarith only [pow_pos hd 2]
  have hy : 0 < 2*(s*d)^2 := by linarith only [pow_pos (mul_pos hs hd) 2]
  refine ⟨?_,?_,?_,mul_pos hs hb,mul_lt_mul_of_pos_left hh hs⟩
  · linarith only [congrArg (fun z : ℚ => s^2*z) hr]
  · have h1 : 3*(s*b)^2/(2*(s*d)^2) = 3*b^2/(2*d^2) := by
      apply (div_eq_div_iff hy.ne' hx.ne').2
      ring
    rw [h1]
  · apply (div_eq_div_iff (div_pos hu hp).ne' hs.ne').2
    have ha : 3*g/(4*d)*(4*d) = 3*g := (eq_div_iff hp.ne').1 rfl
    have hk : 3*g/(4*(s*d))*(4*(s*d)) = 3*g := (eq_div_iff hq.ne').1 rfl
    apply mul_right_cancel₀ hp.ne'
    linarith only [ha,hk]

theorem energy : Statement_energy := by
  intro I e u v hi he hu hv
  have hp : 0 < 1+e := by linarith only [he]
  have h : I*u^2/2-I*v^2/2 = (1-e)*(1+e)*(I*u^2/2) := by
    rw [hv]
    ring
  refine ⟨by rw [hv]; ring,h,?_,?_⟩
  · have ha : 0 ≤ I*u^2/2 := by linarith only [mul_nonneg hi.le (sq_nonneg u)]
    linarith only [h,mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) hp.le) ha]
  · constructor
    · intro r
      by_cases ha : u = 0
      · exact Or.inl ha
      right
      by_contra bad
      have hx : 0 < I*u^2/2 := by linarith only [mul_pos hi (sq_pos_of_ne_zero ha)]
      have hy := sub_pos.mpr (lt_of_le_of_ne hu bad)
      linarith only [r,h,mul_pos (mul_pos hy hp) hx]
    · rintro (r|r) <;> rw [hv,r] <;> ring

theorem confusion : Statement_confusion := by
  intro I e u hi he hu hn
  have ha : 0 < 1-e^2 := by linarith only [hu,mul_lt_mul_of_pos_left hu he]
  have hb : 0 < I*u^2/2 := by linarith only [mul_pos hi (sq_pos_of_ne_zero hn)]
  have hc := mul_pos (mul_pos (pow_pos he 2) ha) hb
  exact ⟨by ring,by ring,by linarith only [hc]⟩

theorem twice : Statement_twice := by
  intro I e f u v w z hi hn hv hw hz
  have hp : 0 < I*u^2/2 := by linarith only [mul_pos hi (sq_pos_of_ne_zero hn)]
  have h : I*z^2/2 = (e*f)^2*(I*u^2/2) := by
    rw [hz,mul_pow,hw,hv]
    ring
  refine ⟨h,(div_eq_iff hp.ne').2 h,?_⟩
  intro r
  rw [h,r]
  ring

theorem work : Statement_work := by
  intro m g I H w hm hg hi _ he
  have hp := mul_pos hm hg
  refine ⟨?_,?_,?_⟩
  · apply (eq_div_iff hi.ne').2
    linarith only [he]
  · constructor
    · intro r
      rw [r] at he
      apply mul_left_cancel₀ hp.ne'
      linarith only [he]
    · intro r
      rw [r] at he
      by_contra bad
      linarith only [he,mul_pos hi (sq_pos_of_ne_zero bad)]
  · intro d hd h
    have hq : 0 < 2*d^2 := by linarith only [pow_pos hd 2]
    rw [h] at he
    apply (eq_div_iff hq.ne').2
    apply mul_left_cancel₀ hm.ne'
    linarith only [he]

theorem loss : Statement_loss := by
  intro m g I H K u v e hm hg _ hh he hu ha hv hb
  have hp := mul_pos hm hg
  have hx : u ≠ 0 := by
    intro h
    rw [h] at ha
    linarith only [ha,mul_pos hp hh]
  have hk : K = e^2*H := by
    apply mul_left_cancel₀ hp.ne'
    rw [hv] at hb
    linarith only [hb,congrArg (fun z : ℚ => e^2*z) ha]
  have hr := (div_eq_iff hh.ne').2 hk
  have hs : e^2 < e := by linarith only [mul_lt_mul_of_pos_left hu he]
  refine ⟨hx,hk,hr,?_,by linarith only [hr,hs],?_⟩
  · rw [hk]
    exact mul_pos (pow_pos he 2) hh
  · linarith only [hk,mul_lt_mul_of_pos_right (lt_trans hs hu) hh]

theorem peak : Statement_peak := by
  intro b h d c s z hb hh hd he ho hz hu
  have hp := lt_of_lt_of_le (lt_trans hb hh) hu
  have hq := add_pos hd hp
  have hx : z^2+(b*c-h*s)^2 = d^2 := by
    rw [hz,he]
    linarith only [congrArg (fun x : ℚ => (b^2+h^2)*x) ho]
  have hr : d-z = (b*c-h*s)^2/(d+z) := by
    apply (eq_div_iff hq.ne').2
    linarith only [hx]
  refine ⟨hx,hr,?_,?_⟩
  · linarith only [hr,div_nonneg (sq_nonneg (b*c-h*s)) hq.le]
  · constructor
    · intro r
      rw [r] at hx
      by_contra bad
      linarith only [hx,sq_pos_of_ne_zero (sub_ne_zero.mpr bad)]
    · intro r
      rw [r,sub_self] at hr
      norm_num at hr
      linarith only [hr]

theorem threshold : Statement_threshold := by
  intro I m g d h w hi hm hg _ hh
  have hp := mul_pos (mul_pos hm hg) (sub_pos.mpr hh)
  have hq : 0 < 2*m*g*(d-h) := by linarith only [hp]
  refine ⟨hp,div_pos hq hi,?_,?_,?_⟩
  · rw [lt_div_iff₀ hi]
    constructor <;> intro r <;> linarith only [r]
  · rw [eq_div_iff hi.ne']
    constructor <;> intro r <;> linarith only [r]
  · rw [div_lt_iff₀ hi]
    constructor <;> intro r <;> linarith only [r]

theorem support : Statement_support := by
  intro h d z r hh hd hr
  have hp := sub_pos.mpr hd
  have hx := (eq_div_iff hp.ne').1 hr
  refine ⟨?_,?_,?_,by linarith only [hx],?_⟩
  · constructor
    · rintro ⟨a,b⟩
      exact ⟨by linarith only [hx,mul_nonneg a hp.le],
             by linarith only [hx,mul_le_mul_of_nonneg_right b hp.le]⟩
    · rintro ⟨a,b⟩
      constructor
      · by_contra bad
        linarith only [hx,a,mul_neg_of_neg_of_pos (lt_of_not_ge bad) hp]
      · by_contra bad
        linarith only [hx,b,mul_lt_mul_of_pos_right (lt_of_not_ge bad) hp]
  · constructor
    · intro h1
      rw [h1] at hx
      linarith only [hx]
    · intro h1
      rw [hr,h1,sub_self,zero_div]
  · constructor
    · intro h1
      rw [h1] at hx
      linarith only [hx]
    · intro h1
      rw [hr,h1,div_self hp.ne']
  · intro a
    linarith only [hh,hx,mul_nonneg a hp.le]

theorem product : Statement_product := by
  intro x y r s hx ha hy hb hr hu hs hv
  have he : r*x-s*y = r*(x-y)+(r-s)*y := by ring
  refine ⟨mul_nonneg hr hx,?_,mul_nonneg hs hy,?_,he,?_,?_⟩
  · linarith only [hu,mul_le_mul_of_nonneg_left ha hr]
  · linarith only [hv,mul_le_mul_of_nonneg_left hb hs]
  · have h : |r*(x-y)+(r-s)*y| ≤ |r*(x-y)| + |(r-s)*y| := by
      apply abs_le.mpr
      constructor
      · linarith only [neg_le_abs (r*(x-y)),neg_le_abs ((r-s)*y)]
      · linarith only [le_abs_self (r*(x-y)),le_abs_self ((r-s)*y)]
    rw [abs_mul r (x-y),abs_mul (r-s) y,abs_of_nonneg hr,abs_of_nonneg hy] at h
    rw [he]
    exact h
  · linarith only [mul_le_mul_of_nonneg_right hu (abs_nonneg (x-y)),
                   mul_le_mul_of_nonneg_left hb (abs_nonneg (r-s))]

theorem crossing : Statement_crossing := by
  intro a b u v hab hu hv
  have hp : 0 < u-v := by linarith only [hu,hv]
  have hh := sub_pos.mpr hab
  have hr := div_pos hu hp
  have hs : u/(u-v) < 1 := by
    apply (div_lt_iff₀ hp).2
    linarith only [hv]
  have hz : u/(u-v)*(u-v) = u := (eq_div_iff hp.ne').1 rfl
  dsimp only
  refine ⟨hr,hs,?_,?_,?_,?_⟩
  · linarith only [mul_pos hr hh]
  · linarith only [mul_lt_mul_of_pos_right hs hh]
  · linarith only [hz]
  · intro x h
    apply (eq_div_iff hp.ne').2
    linarith only [h]

theorem bias : Statement_bias := by
  intro r hn
  have hp := abs_pos.mpr hn
  refine ⟨by ring,?_,?_,?_⟩
  · rw [abs_neg]
    ring
  · rw [abs_neg]
    linarith only [hp]
  · rw [abs_of_pos (by norm_num : (0 : ℚ) < 1/100),
        abs_of_neg (by norm_num : (-1 : ℚ)/100 < 0)]
    norm_num

end
end LeapLib.Source.rocking565
