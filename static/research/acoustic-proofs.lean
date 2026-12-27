import LeapLib.Research.Source.Generated.acoustics524

namespace LeapLib.Source.acoustics524
noncomputable section

theorem balance : Statement_balance := by
  intro r x hr
  have hd : 0 < (r+1)^2+x^2 := by linarith only [hr,sq_nonneg r,sq_nonneg x]
  refine ⟨hd,?_⟩
  have he : ((r-1)^2+x^2)/((r+1)^2+x^2)*((r+1)^2+x^2) = (r-1)^2+x^2 :=
    (eq_div_iff hd.ne').1 rfl
  apply (eq_div_iff hd.ne').2
  linarith only [he]

theorem passivity : Statement_passivity := by
  intro r x a hr ha
  have hd : 0 < (r+1)^2+x^2 := by linarith only [hr,sq_nonneg r,sq_nonneg x]
  rw [ha]
  refine ⟨div_nonneg (by linarith only [hr]) hd.le,?_,?_⟩
  · apply (div_le_iff₀ hd).2
    linarith only [sq_nonneg (r-1),sq_nonneg x]
  · rw [div_eq_iff hd.ne',zero_mul]
    constructor <;> intro h <;> linarith only [h]

theorem matching : Statement_matching := by
  intro r x a hr ha
  have hd : 0 < (r+1)^2+x^2 := by linarith only [hr,sq_nonneg r,sq_nonneg x]
  constructor
  · rw [ha,div_eq_iff hd.ne',one_mul]
    constructor
    · intro h
      constructor
      · by_contra hn
        linarith only [h,sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg x]
      · by_contra hn
        linarith only [h,sq_pos_of_ne_zero hn,sq_nonneg (r-1)]
    · rintro ⟨he,hx⟩
      rw [he,hx]
      norm_num
  · norm_num

theorem reflection : Statement_reflection := by
  intro r x p q hr h1 h2
  have hd : 0 < (r+1)^2+x^2 := by linarith only [hr,sq_nonneg r,sq_nonneg x]
  refine ⟨?_,?_,?_⟩
  · apply (eq_div_iff hd.ne').2
    linarith only [congrArg (fun u : ℚ => u*(r+1)) h1,congrArg (fun u : ℚ => u*x) h2]
  · apply (eq_div_iff hd.ne').2
    linarith only [congrArg (fun u : ℚ => u*x) h1,congrArg (fun u : ℚ => u*(r+1)) h2]
  · apply (eq_div_iff hd.ne').2
    linarith only [congrArg (fun u : ℚ => u^2) h1,congrArg (fun u : ℚ => u^2) h2]

theorem phase : Statement_phase := by
  intro r x hr hx
  have hd : 0 < (r+1)^2+x^2 := by linarith only [hr,sq_nonneg r,sq_nonneg x]
  rw [show (-x)^2 = x^2 by ring]
  refine ⟨rfl,rfl,?_,?_⟩
  · ring
  · exact div_ne_zero (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hx) hd.ne'

theorem ambiguity : Statement_ambiguity := by
  intro r s hr hs h
  have hr1 : 0 < r+1 := by linarith only [hr]
  have hs1 : 0 < s+1 := by linarith only [hs]
  refine ⟨?_,?_,?_⟩
  · apply (div_eq_div_iff (pow_pos hr1 2).ne' (pow_pos hs1 2).ne').2
    linarith only [congrArg (fun u : ℚ => u*(s-r)) h]
  · rw [← neg_div]
    apply (div_eq_div_iff hr1.ne' hs1.ne').2
    linarith only [h]
  · norm_num

theorem circle : Statement_circle := by
  intro r x a h hr ha hh
  have hd : 0 < (r+1)^2+x^2 := by linarith only [hr,sq_nonneg r,sq_nonneg x]
  have he : (h+1)*a = 2 := (eq_div_iff ha.ne').1 (by linarith only [hh])
  have hm := congrArg (fun u : ℚ => u*r) he
  constructor
  · rw [eq_div_iff hd.ne']
    constructor
    · intro H
      apply mul_left_cancel₀ ha.ne'
      linarith only [H,hm]
    · intro H
      linarith only [congrArg (fun u : ℚ => a*u) H,hm]
  · norm_num

theorem inverse : Statement_inverse := by
  intro p q r x h hr hx
  have hn : 1-p ≠ 0 := by
    intro hc
    have hp : p = 1 := by linarith only [hc]
    rw [hp] at h
    linarith only [h,sq_nonneg q]
  have hd := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg q)
  have h1 := (eq_div_iff hd.ne').1 hr
  have h2 := (eq_div_iff hd.ne').1 hx
  refine ⟨hd,?_,?_,?_⟩
  · rw [hr]
    exact div_pos (by linarith only [h]) hd
  · apply mul_right_cancel₀ hd.ne'
    linarith only [congrArg (fun u : ℚ => (p-1)*u) h1,congrArg (fun u : ℚ => q*u) h2]
  · apply mul_right_cancel₀ hd.ne'
    linarith only [congrArg (fun u : ℚ => q*u) h1,congrArg (fun u : ℚ => (p-1)*u) h2]

theorem extreme : Statement_extreme := by
  intro r x y hr ht
  have hx : 0 < (r+1)^2+x^2 := by linarith only [hr,sq_nonneg r,sq_nonneg x]
  have hy : 0 < (r+1)^2+y^2 := by linarith only [hx,ht]
  rw [div_le_div_iff₀ hy hx,div_lt_div_iff₀ hy hx]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ht hr]
  · intro h
    constructor
    · by_contra hn
      have he := le_antisymm (le_of_not_gt hn) hr
      rw [he] at h
      linarith only [h]
    · by_contra hn
      linarith only [h,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hr]
  · rintro ⟨hp,hu⟩
    linarith only [mul_lt_mul_of_pos_left hu hp]

theorem optimum : Statement_optimum := by
  intro m x hm
  have pos : ∀ r : ℚ, 0 < r → 0 < (r+1)^2+x^2 := by
    intro r hr
    linarith only [hr,sq_nonneg r,sq_nonneg x]
  have strict : m^2 = 1+x^2 → ∀ r : ℚ, 0 < r → r ≠ m →
      4*r/((r+1)^2+x^2) < 4*m/((m+1)^2+x^2) := by
    intro h r hr hn
    apply (div_lt_div_iff₀ (pos r hr) (pos m hm)).2
    linarith only [mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)),
      congrArg (fun u : ℚ => u*(m-r)) h]
  refine ⟨?_,strict⟩
  constructor
  · intro best
    let s := (m^2+1+x^2)/(2*m)
    have hd : 0 < 2*m := by linarith only [hm]
    have hs : 0 < s := div_pos (by linarith only [sq_nonneg m,sq_nonneg x]) hd
    have he : s*(2*m) = m^2+1+x^2 := (eq_div_iff hd.ne').1 rfl
    have hc := (div_le_div_iff₀ (pos s hs) (pos m hm)).1 (best s hs)
    have eq : s = m := by
      by_contra hn
      linarith only [hc,mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)),
        congrArg (fun u : ℚ => u*(s-m)) he]
    rw [eq] at he
    linarith only [he]
  · intro h r hr
    by_cases hn : r = m
    · rw [hn]
    · exact (strict h r hr hn).le

theorem conductance : Statement_conductance := by
  intro r x d u v hr hd he hu hv
  have h1 := (eq_div_iff hd.ne').1 hu
  have h2 := (eq_div_iff hd.ne').1 hv
  have hn : 0 ≤ u := by
    rw [hu]
    exact div_nonneg hr hd.le
  have h3 : d*(u^2+v^2) = 1 := by
    apply mul_right_cancel₀ hd.ne'
    linarith only [he,congrArg (fun z : ℚ => z^2) h1,congrArg (fun z : ℚ => z^2) h2]
  have h4 : d*((u+1)^2+v^2) = (r+1)^2+x^2 := by linarith only [h1,h3,he]
  have h5 : 0 < (u+1)^2+v^2 := by linarith only [hn,sq_nonneg u,sq_nonneg v]
  have h6 : 0 < (r+1)^2+x^2 := by linarith only [hr,sq_nonneg r,sq_nonneg x]
  refine ⟨hn,h4,?_⟩
  apply (div_eq_div_iff h5.ne' h6.ne').2
  rw [← h4]
  linarith only [congrArg (fun z : ℚ => z*((u+1)^2+v^2)) h1]

theorem lossless : Statement_lossless := by
  intro r x hr hx
  rw [show x+(-x) = 0 by ring,zero_pow (by norm_num : (2 : ℕ) ≠ 0),add_zero]
  have hd : 0 < (r+1)^2 := by linarith only [hr,sq_nonneg r]
  have hp := sq_pos_of_ne_zero hx
  refine ⟨?_,rfl⟩
  apply (div_lt_div_iff₀ (add_pos hd hp) hd).2
  linarith only [mul_pos hr hp]

theorem layer : Statement_layer := by
  intro r x t hr ht
  have hd : 0 < (r+1)^2+x^2 := by linarith only [hr,sq_nonneg r,sq_nonneg x]
  have he : 0 < (r+t+1)^2+x^2 := by linarith only [hr,ht,sq_nonneg (r+t),sq_nonneg x]
  constructor
  · rw [div_lt_div_iff₀ he hd]
    constructor
    · intro h
      by_contra hn
      linarith only [h,mul_le_mul_of_nonneg_left (le_of_not_gt hn) ht.le]
    · intro h
      linarith only [mul_lt_mul_of_pos_left h ht]
  · norm_num

theorem plenum : Statement_plenum := by
  intro r x s y hr hs h1 h2 hx
  have hy : y ≠ 0 := by
    intro h
    exact hx (by linarith only [h,h2])
  have hd : 0 < (r+1)^2+x^2 := by linarith only [hr,sq_nonneg r,sq_nonneg x]
  have he : 0 < (s+1)^2+y^2 := by linarith only [hs,sq_nonneg s,sq_nonneg y]
  refine ⟨?_,?_,?_⟩
  · apply (div_lt_iff₀ hd).2
    linarith only [sq_nonneg (r-1),sq_pos_of_ne_zero hx]
  · apply (div_lt_iff₀ he).2
    linarith only [sq_nonneg (s-1),sq_pos_of_ne_zero hy]
  · rw [h1,h2]
    norm_num

theorem scaling : Statement_scaling := by
  intro R X Z c hr hz hc
  have hp : 0 < R+Z := by linarith only [hr,hz]
  have hd := add_pos_of_pos_of_nonneg (pow_pos hp 2) (sq_nonneg X)
  have he : (c*R+c*Z)^2+(c*X)^2 = c^2*((R+Z)^2+X^2) := by ring
  refine ⟨he,?_⟩
  rw [he]
  apply (div_eq_div_iff (mul_pos (pow_pos hc 2) hd).ne' hd.ne').2
  ring

theorem air : Statement_air := by
  intro R X z w hr hz hw
  have hu := lt_trans hz hw
  have hd := add_pos_of_pos_of_nonneg (pow_pos (add_pos hr hz) 2) (sq_nonneg X)
  have he := add_pos_of_pos_of_nonneg (pow_pos (add_pos hr hu) 2) (sq_nonneg X)
  have hp := mul_pos hr (sub_pos.mpr hw)
  rw [div_lt_div_iff₀ hd he,div_eq_div_iff hd.ne' he.ne']
  constructor
  · constructor
    · intro h
      by_contra hn
      linarith only [h,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hp.le]
    · intro h
      linarith only [mul_lt_mul_of_pos_left h hp]
  · constructor
    · intro h
      apply mul_left_cancel₀ hp.ne'
      linarith only [h]
    · intro h
      linarith only [congrArg (fun u : ℚ => R*(w-z)*u) h]

theorem leakage : Statement_leakage := by
  intro p t a b _ _ _ _ ht hb
  refine ⟨by linarith only [ht,hb],?_,?_⟩
  · constructor <;> intro h <;> linarith only [h]
  · intro d
    constructor
    · rintro ⟨u,ha,hu,hd⟩
      constructor <;> linarith only [ha,hu,hd]
    · rintro ⟨h1,h2⟩
      refine ⟨1-p-d,?_,?_,?_⟩ <;> linarith only [h1,h2]

theorem standing : Statement_standing := by
  intro A B t ha hb hl h
  have hd := add_pos_of_pos_of_nonneg ha hb
  have he := (eq_div_iff hd.ne').1 h
  have ht : 1-t^2 = 4*A*B/(A+B)^2 := by
    apply (eq_div_iff (pow_pos hd 2).ne').2
    linarith only [congrArg (fun u : ℚ => u^2) he]
  refine ⟨?_,?_,ht,?_,?_⟩
  · rw [h]
    exact div_nonneg (sub_nonneg.mpr hl) hd.le
  · rw [h,div_le_iff₀ hd]
    linarith only [hb]
  · intro hz
    rw [ht,hz,mul_zero,zero_div]
  · intro hz
    rw [h,hz,sub_self,zero_div]
    norm_num

theorem drift : Statement_drift := by
  intro u v hu h1 hv h2
  constructor
  · rw [show (1-u^2)-(1-v^2) = (u-v)*(-(u+v)) by ring,
      abs_mul,abs_neg,abs_of_nonneg (add_nonneg hu hv)]
    linarith only [mul_le_mul_of_nonneg_left (show u+v ≤ 2 by linarith only [h1,h2]) (abs_nonneg (u-v))]
  · norm_num

theorem averaging : Statement_averaging := by
  intro p q u v _ _
  dsimp only
  have he : (1-((p+u)/2)^2-((q+v)/2)^2)-((1-p^2-q^2)+(1-u^2-v^2))/2 =
      ((p-u)^2+(q-v)^2)/4 := by ring
  refine ⟨he,?_,?_,?_⟩
  · linarith only [he,sq_nonneg (p-u),sq_nonneg (q-v)]
  · intro h
    constructor
    · by_contra hn
      linarith only [h,he,sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (q-v)]
    · by_contra hn
      linarith only [h,he,sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (p-u)]
  · rintro ⟨h1,h2⟩
    rw [he,h1,h2]
    ring

theorem bandpower : Statement_bandpower := by
  intro a b c d x y _ _ _ _ _ _ h hx hy
  have hp := add_pos hx hy
  refine ⟨by linarith only [h],?_,?_⟩
  · rw [div_lt_div_iff₀ hp hp]
    constructor
    · intro he
      by_contra hn
      linarith only [he,mul_le_mul_of_nonneg_right (le_of_not_gt hn) hp.le]
    · intro he
      linarith only [mul_lt_mul_of_pos_right he hp]
  · norm_num

theorem extrapolation : Statement_extrapolation := by
  intro a b c _ h _ hc _
  refine ⟨by linarith only [hc],?_,?_,?_⟩
  · intro z
    have h1 := le_trans (le_abs_self (z-b)) (le_max_left (|z-b|) (|z-c|))
    have h2 := le_trans (neg_le_abs (z-c)) (le_max_right (|z-b|) (|z-c|))
    linarith only [h1,h2,hc]
  · have h1 : 0 ≤ 2*b-a-b := by linarith only [h]
    have h2 : 2*b-a-c ≤ 0 := by linarith only [hc,h]
    rw [abs_of_nonneg h1,abs_of_nonpos h2,show -(2*b-a-c) = 2*b-a-b by linarith only [hc],
      max_self]
    ring
  · norm_num

theorem weights : Statement_weights := by
  intro a b n hn
  have h : 0 < 3*n+n := by linarith only [hn]
  have he : (3*n*a+n*b)/(3*n+n) = (3*a+b)/4 := by
    apply (div_eq_iff h.ne').2
    ring
  rw [he]
  refine ⟨by ring,?_,?_⟩ <;> intro hc <;> linarith only [hc]

theorem bins : Statement_bins := by
  intro a b s m t hm ht
  refine ⟨by norm_num,by linarith only [hm,ht],?_,?_⟩
  · constructor <;> intro h <;> linarith only [hm,ht,h]
  · intro h1 h2 h3 h4 h5 h6
    apply abs_le.mpr
    constructor <;> linarith only [h1,h2,h3,h4,h5,h6,hm,ht]

end
end LeapLib.Source.acoustics524
