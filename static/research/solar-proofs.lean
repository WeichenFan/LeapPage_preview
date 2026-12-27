import LeapLib.Research.Source.Generated.solar519

namespace LeapLib.Source.solar519
noncomputable section

theorem balance : Statement_balance := by
  intro L d u G i hu hg he
  have h : (L-d)-i = G*u := by linarith only [he]
  refine ⟨by linarith only [he],h,by linarith only [h,mul_nonneg hg hu],?_,?_⟩
  · intro hi
    exact mul_eq_zero.mp (by linarith only [hi,h] : G*u = 0)
  · intro hz
    linarith only [h,mul_eq_zero.mpr hz]

theorem loss : Statement_loss := by
  intro L d u G i v R hv hi hr hd hg hu hl
  have hn : 0 ≤ u := by
    rw [hu]
    exact add_nonneg hv (mul_nonneg hr hi)
  have h1 := mul_nonneg hr (sq_nonneg i)
  have h2 := mul_nonneg hn hd
  have h3 := mul_nonneg hg (sq_nonneg u)
  have he : u*L = v*i+R*i^2+u*d+G*u^2 := by
    rw [hl,hu]
    ring
  refine ⟨he,by linarith only [he,h1,h2,h3],?_,?_⟩
  · intro h
    refine ⟨?_,?_,?_⟩ <;> linarith only [he,h1,h2,h3,h]
  · rintro ⟨ha,hb,hc⟩
    linarith only [he,ha,hb,hc]

theorem unique : Statement_unique := by
  intro L v G R i j hv hg hr hi hj D monoD h1 h2
  rcases le_total i j with h|h
  · have hU : v+R*i ≤ v+R*j := by linarith only [mul_le_mul_of_nonneg_left h hr]
    have hd := monoD _ _ (add_nonneg hv (mul_nonneg hr hi)) hU
    linarith only [h,h1,h2,hd,mul_le_mul_of_nonneg_left hU hg]
  · have hU : v+R*j ≤ v+R*i := by linarith only [mul_le_mul_of_nonneg_left h hr]
    have hd := monoD _ _ (add_nonneg hv (mul_nonneg hr hj)) hU
    linarith only [h,h1,h2,hd,mul_le_mul_of_nonneg_left hU hg]

theorem decline : Statement_decline := by
  intro L v w G R i j hv hw hg hr hi _ D monoD h1 h2
  have hn := add_nonneg hv (mul_nonneg hr hi)
  have step : i ≤ j → v+R*i < w+R*j := by
    intro h
    linarith only [hw,mul_le_mul_of_nonneg_left h hr]
  constructor
  · by_contra h
    have he := lt_of_not_ge h
    have u := step he.le
    linarith only [he,h1,h2,monoD _ _ hn u.le,mul_le_mul_of_nonneg_left u.le hg]
  · intro hs
    by_contra h
    have he := le_of_not_gt h
    have u := step he
    rcases hs with gp|dp
    · linarith only [he,h1,h2,monoD _ _ hn u.le,mul_lt_mul_of_pos_left u gp]
    · linarith only [he,h1,h2,dp _ _ hn u,mul_le_mul_of_nonneg_left u.le hg]

theorem leakage : Statement_leakage := by
  intro L v G H R i j hv hg hh hr hi _ D monoD h1 h2
  have hn := add_nonneg hv (mul_nonneg hr hi)
  have step : i ≤ j → v+R*i ≤ v+R*j := by
    intro h
    linarith only [mul_le_mul_of_nonneg_left h hr]
  constructor
  · by_contra h
    have he := lt_of_not_ge h
    have u := step he.le
    linarith only [he,h1,h2,monoD _ _ hn u,mul_le_mul_of_nonneg_right hh hn,
      mul_le_mul_of_nonneg_left u (le_trans hg hh)]
  · intro hs hu
    by_contra h
    have he := le_of_not_gt h
    have u := step he
    linarith only [he,h1,h2,monoD _ _ hn u,mul_lt_mul_of_pos_right hs hu,
      mul_le_mul_of_nonneg_left u (le_trans hg hh)]

theorem series : Statement_series := by
  intro L v G R S i j hv hg hr hs hi hj D monoD h1 h2
  have hn := add_nonneg hv (mul_nonneg hr hi)
  have h : j ≤ i := by
    by_contra hc
    have he := lt_of_not_ge hc
    have u : v+R*i ≤ v+S*j := by
      linarith only [mul_le_mul_of_nonneg_right hs hi,mul_le_mul_of_nonneg_left he.le (le_trans hr hs)]
    linarith only [he,h1,h2,monoD _ _ hn u,mul_le_mul_of_nonneg_left u hg]
  refine ⟨h,?_,?_⟩
  · intro hz
    linarith only [h,hj,hz]
  · intro hp gp ip
    by_contra hc
    have he := le_of_not_gt hc
    have u : v+R*i < v+S*j := by
      linarith only [mul_lt_mul_of_pos_right hp ip,mul_le_mul_of_nonneg_left he (le_trans hr hs)]
    linarith only [he,h1,h2,monoD _ _ hn u.le,mul_lt_mul_of_pos_left u gp]

theorem short : Statement_short := by
  intro L i d R G hi hd hr hg he
  have hu := mul_nonneg hg (mul_nonneg hr hi)
  have hl : 0 ≤ L := by linarith only [he,hi,hd,hu]
  have hp : 0 < 1+G*R := by linarith only [mul_nonneg hg hr]
  refine ⟨?_,?_,?_,?_⟩
  · apply (le_div_iff₀ hp).2
    linarith only [hd,he]
  · apply (div_le_iff₀ hp).2
    linarith only [mul_nonneg hl (mul_nonneg hg hr)]
  · intro h
    constructor <;> linarith only [h,he,hd,hu]
  · rintro ⟨h,k⟩
    linarith only [h,k,he]

theorem openload : Statement_openload := by
  intro L v G _ _ D
  constructor
  · intro R _
    simp only [mul_zero,add_zero,zero_add]
  · intro h
    constructor <;> simpa only [mul_zero,add_zero,zero_add] using h

theorem fill : Statement_fill := by
  intro v i a b ha hb hv h1 hi h2
  have hp := mul_pos ha hb
  have h3 := mul_le_mul_of_nonneg_left h2 hv
  have h4 := mul_le_mul_of_nonneg_right h1 hb.le
  refine ⟨div_nonneg (mul_nonneg hv hi) hp.le,?_,?_,?_⟩
  · apply (div_le_iff₀ hp).2
    linarith only [h3,h4]
  · rw [div_eq_iff hp.ne',zero_mul,mul_eq_zero]
  · rw [div_eq_iff hp.ne',one_mul]
    constructor
    · intro h
      have hV : v = a := mul_right_cancel₀ hb.ne' (by linarith only [h,h3,h4] : v*b = a*b)
      rw [hV] at h
      exact ⟨hV,mul_left_cancel₀ ha.ne' h⟩
    · rintro ⟨h,k⟩
      rw [h,k]

theorem unit : Statement_unit := by
  intro v i a b ha hb
  constructor
  · ring
  · have h : (0 : ℚ) < 1000 := by norm_num
    apply (div_eq_div_iff (mul_pos (div_pos ha h) (div_pos hb h)).ne' (mul_pos ha hb).ne').2
    ring

theorem impedance : Statement_impedance := by
  intro v i a b c hv hi ha hb hc
  refine ⟨div_pos hv hi,?_,?_,?_⟩
  · intro R
    exact (eq_div_iff hi.ne').symm
  · apply (div_eq_div_iff (mul_pos hc hi).ne' hc.ne').2
    have h : v/i*i = v := (eq_div_iff hi.ne').1 rfl
    linarith only [congrArg (fun z : ℚ => z*c) h]
  · apply (div_eq_div_iff (mul_pos ha (mul_pos hc hb)).ne' (mul_pos ha hb).ne').2
    ring

theorem matching : Statement_matching := by
  intro A B m v ha hb hm
  have hp : 0 < m := by
    by_contra h
    linarith only [ha,hm,mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt h)]
  have hc : A-B*m = A/2 := by linarith only [hm]
  have hi : 0 < A-B*m := by linarith only [hc,ha]
  have he : m*(A-B*m)-v*(A-B*v) = B*(v-m)^2 := by
    linarith only [congrArg (fun z : ℚ => (m-v)*z) hm]
  refine ⟨hp,hc,?_,he,?_⟩
  · apply (div_eq_div_iff hi.ne' hb.ne').2
    linarith only [hm]
  · intro hn
    linarith only [he,mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]

theorem stationary : Statement_stationary := by
  intro v i s hv hi h
  have hs : s < 0 := by
    by_contra hn
    linarith only [hi,h,mul_nonneg hv.le (le_of_not_gt hn)]
  refine ⟨hs,?_,?_⟩
  · apply (div_eq_div_iff hi.ne' hs.ne).2
    linarith only [h]
  · norm_num

theorem slope : Statement_slope := by
  intro d G R s hd hg hr h
  have hc := add_pos_of_pos_of_nonneg hd hg
  have hp : 0 < 1+R*(d+G) := by linarith only [mul_nonneg hr hc.le]
  have he : 1+R*s = 1/(1+R*(d+G)) := by
    apply (eq_div_iff hp.ne').2
    linarith only [congrArg (fun x : ℚ => R*x) h]
  have hu : 0 < 1+R*s := by
    rw [he]
    exact div_pos one_pos hp
  refine ⟨?_,?_,he,hu⟩
  · apply (eq_div_iff hp.ne').2
    linarith only [h]
  · linarith only [h,mul_pos hc hu]

theorem tangent : Statement_tangent := by
  intro v i d G R s _ hi hd hg _ h1 h2
  have hc := add_pos_of_pos_of_nonneg hd hg
  have he : v*(d+G) = i*(1+R*(d+G)) := by
    linarith only [congrArg (fun x : ℚ => x*(1+R*(d+G))) h1,congrArg (fun x : ℚ => v*x) h2]
  have hr : R+1/(d+G) = (1+R*(d+G))/(d+G) := by
    apply (eq_div_iff hc.ne').2
    have h : 1/(d+G)*(d+G) = 1 := (eq_div_iff hc.ne').1 rfl
    linarith only [h]
  constructor
  · rw [hr]
    apply (div_eq_div_iff hi.ne' hc.ne').2
    linarith only [he]
  · norm_num

theorem efficiency : Statement_efficiency := by
  intro E A a b P F he ha hv hi hp hf
  have hn := mul_pos he ha
  have h := (eq_div_iff (mul_pos hv hi).ne').1 hf
  refine ⟨?_,div_nonneg hp hn.le,?_⟩
  · rw [mul_assoc F a b,h]
  · rw [div_le_iff₀ hn,one_mul]

theorem normalise : Statement_normalise := by
  intro E H v i a b j c he hh ha hb _ _ hj hc
  have hn : 0 < c := by
    rw [hc]
    exact mul_pos (div_pos hh he) hb
  have hu : H/E*E = H := (eq_div_iff he.ne').1 rfl
  refine ⟨?_,?_,?_⟩
  · rw [hj]
    ring
  · apply (div_eq_div_iff hh.ne' he.ne').2
    rw [hj]
    linarith only [congrArg (fun x : ℚ => v*i*x) hu]
  · apply (div_eq_div_iff (mul_pos ha hn).ne' (mul_pos ha hb).ne').2
    rw [hj,hc]
    ring

theorem thermal : Statement_thermal := by
  intro v i a b t ha hb
  have he : (v+a*t)*(i+b*t) = v*i+(v*b+i*a)*t+a*b*t^2 := by ring
  refine ⟨he,?_⟩
  intro hn
  linarith only [he,mul_pos (mul_pos (neg_pos.mpr ha) hb) (sq_pos_of_ne_zero hn)]

theorem interpolate : Statement_interpolate := by
  intro v w i j t hv hi ht hu
  have he : ((1-t)*v+t*w)*((1-t)*i+t*j)-((1-t)*(v*i)+t*(w*j)) =
      t*(1-t)*(w-v)*(i-j) := by ring
  dsimp only
  rw [he]
  refine ⟨rfl,?_,?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sub_nonneg.mpr hv.le))
      (sub_nonneg.mpr hi)
  · intro h1 h2 h3
    exact mul_pos (mul_pos (mul_pos h1 (sub_pos.mpr h2)) (sub_pos.mpr hv)) (sub_pos.mpr h3)

theorem sampling : Statement_sampling := by
  intro p q s x y L h hl hh hp hq he hx
  have bd : p-q ≤ L*h := by
    linarith only [hq,he,le_abs_self (p-s),mul_le_mul_of_nonneg_left hx hl]
  have rev : ∀ a b : ℚ, |a-h| - |b-h| ≤ |a-b| := by
    intro a b
    rcases le_total 0 (a-h) with hn|hn
    · rw [abs_of_nonneg hn]
      linarith only [le_abs_self (b-h),le_abs_self (a-b)]
    · rw [abs_of_nonpos hn]
      linarith only [neg_le_abs (b-h),neg_le_abs (a-b)]
  refine ⟨sub_nonneg.mpr hp,bd,?_⟩
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [zero_sub,abs_neg,abs_of_nonneg hh,sub_self,mul_zero]
  · rw [show 2*h-h = h by ring,abs_of_nonneg hh,sub_self,mul_zero]
  · rw [sub_self,abs_zero,sub_zero]
  · intro v hv hu
    have hr : |v-h| ≤ h := abs_le.mpr ⟨by linarith only [hv],by linarith only [hu]⟩
    refine ⟨mul_nonneg hl (sub_nonneg.mpr hr),?_,?_⟩
    · apply mul_le_mul_of_nonneg_left _ hl
      rw [sub_self,abs_zero]
      linarith only [abs_nonneg (v-h)]
    · rcases le_total v h with hy|hy
      · exact Or.inl hy
      · exact Or.inr (by linarith only [hy])
  · intro v w
    have hw := rev w v
    rw [abs_sub_comm w v] at hw
    apply abs_le.mpr
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (rev v w) hl]
    · linarith only [mul_le_mul_of_nonneg_left hw hl]

theorem tolerance : Statement_tolerance := by
  intro v i x y a b hv hi hx hy
  have ha := le_trans (abs_nonneg x) hx
  have h1 : |x*y| ≤ a*b := by
    rw [abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_right hx (abs_nonneg y)) (mul_le_mul_of_nonneg_left hy ha)
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hi
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hi
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hv
  have h5 := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hv
  constructor
  · exact abs_le.mpr ⟨by linarith only [h2,h4,(abs_le.mp h1).1],
      by linarith only [h3,h5,(abs_le.mp h1).2]⟩
  · ring

theorem ranking : Statement_ranking := by
  intro p q e f he hf
  constructor
  · constructor
    · intro h
      have h1 : |p-e-p| ≤ e := abs_le.mpr ⟨by linarith only [he],by linarith only [he]⟩
      have h2 : |q+f-q| ≤ f := abs_le.mpr ⟨by linarith only [hf],by linarith only [hf]⟩
      linarith only [h (p-e) (q+f) h1 h2]
    · intro h u v hu hv
      linarith only [h,(abs_le.mp hu).1,(abs_le.mp hv).2]
  · intro h
    linarith only [h]

theorem spectrum : Statement_spectrum := by
  intro a b _ h _
  have step : ∀ v : ℚ, 0 < v → v < 1 →
      v*((1-a)*(1-v)+a*(1-v^2)) < v*((1-b)*(1-v)+b*(1-v^2)) := by
    intro v hv hu
    linarith only [mul_pos (mul_pos (sub_pos.mpr h) (pow_pos hv 2)) (sub_pos.mpr hu)]
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · ring
  · ring
  · ring
  · ring
  · intro v hv hu
    exact ⟨by ring,step v hv hu⟩
  · intro m p q hm hu hp hq
    rw [hp]
    exact lt_of_lt_of_le (step m hm hu) hq

theorem condition : Statement_condition := by
  intro u w i j d e L G h1 h2
  constructor
  · intro hn
    have hh := sub_ne_zero.mpr (Ne.symm hn)
    constructor
    · apply (eq_div_iff hh).2
      linarith only [h1,h2]
    · apply (eq_div_iff hh).2
      linarith only [congrArg (fun x : ℚ => x*w) h1,congrArg (fun x : ℚ => x*u) h2]
  · intro hu
    rw [hu] at h1 ⊢
    have he : i+d = j+e := by linarith only [h1,h2]
    exact ⟨he,fun H => congrArg (fun x : ℚ => x+H*w) he⟩

end
end LeapLib.Source.solar519
