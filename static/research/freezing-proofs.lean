import LeapLib.Research.Source.Generated.freezing532

namespace LeapLib.Source.freezing532
noncomputable section

theorem flux : Statement_flux := by
  intro k x R q u v hk hx hr h hu hv
  have hp : 0 < R+x/k := by
    rcases h with he|he
    · linarith only [hr,div_pos he hk]
    · linarith only [he,div_nonneg hx hk.le]
  have he : x/k*k = x := (eq_div_iff hk.ne').1 rfl
  have hs : x+k*R = (R+x/k)*k := by linarith only [he]
  have hn : 0 < x+k*R := by
    rw [hs]
    exact mul_pos hp hk
  have hb : q*(R+x/k) = u+v := by
    rw [hu,hv]
    ring
  refine ⟨hp,(eq_div_iff hp.ne').2 hb,?_,?_⟩
  · apply (eq_div_iff hn.ne').2
    rw [hs,← mul_assoc,hb,mul_comm]
  · intro hz
    rw [hz,zero_div,add_zero] at hp
    exact ⟨hp,by rw [hv,hz,zero_div,mul_zero]⟩

theorem latent : Statement_latent := by
  intro A H q v ha hh he
  have h : q = H*v := by
    apply mul_left_cancel₀ ha.ne'
    linarith only [he]
  refine ⟨h,?_,?_,?_⟩
  · apply (eq_div_iff hh.ne').2
    linarith only [h]
  · constructor
    · intro hp
      by_contra hn
      linarith only [h,hp,mul_nonpos_of_nonneg_of_nonpos hh.le (le_of_not_gt hn)]
    · intro hp
      rw [h]
      exact mul_pos hh hp
  · constructor
    · intro hz
      exact (mul_eq_zero.mp (h.symm.trans hz)).resolve_left hh.ne'
    · intro hz
      rw [h,hz,mul_zero]

theorem square : Statement_square := by
  intro x y a k H D _ hh
  have he : 2*k*D/H*H = 2*k*D := (eq_div_iff hh.ne').1 rfl
  constructor
  · intro h
    apply mul_right_cancel₀ hh.ne'
    linarith only [h,he]
  · intro h
    linarith only [congrArg (fun u : ℚ => u*H) h,he]

theorem unique : Statement_unique := by
  intro x y z a B _ hy hz ha h1 h2
  rcases lt_trichotomy y z with h|h|h
  · have hp : 0 < y+z+2*a := by linarith only [h,hy,ha]
    linarith only [h1,h2,mul_pos (sub_pos.mpr h) hp]
  · exact h
  · have hp : 0 < y+z+2*a := by linarith only [h,hz,ha]
    linarith only [h1,h2,mul_pos (sub_pos.mpr h) hp]

theorem slope : Statement_slope := by
  intro x y z a b D E _ hy hz ha hb h1 h2
  constructor
  · intro h
    by_contra hn
    have hp : 0 ≤ y+z+2*a := by linarith only [hy,hz,ha]
    linarith only [h1,h2,mul_lt_mul_of_pos_left h hb,mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) hp]
  · intro h
    by_contra hn
    have hp : 0 < y+z+2*a := by linarith only [hy,h,ha]
    linarith only [h1,h2,mul_pos (sub_pos.mpr h) hp,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hb.le]

theorem memory : Statement_memory := by
  intro x y z a b d e t s _ _ _ _ _ _ _ h1 h2
  have h : (z+a)^2 = (x+a)^2+b*(d*t+e*s) := by linarith only [h1,h2]
  refine ⟨h,?_⟩
  intro hp
  have hu : (d*t+e*s)/(t+s)*(t+s) = d*t+e*s := (eq_div_iff hp.ne').1 rfl
  linarith only [h,congrArg (fun u : ℚ => b*u) hu]

theorem duration : Statement_duration := by
  intro x y u v a B hx hy hu hv ha hb h1 h2
  have hp : 0 < v-y := by
    by_contra hn
    have h : 0 ≤ y+v+2*a := by linarith only [hx,hy,hv,ha]
    linarith only [h2,hb,mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) h]
  refine ⟨hp,?_⟩
  by_contra hn
  have h := le_of_not_gt hn
  have he : u+x+2*a < v+y+2*a := by linarith only [h,hy]
  have hnz : 0 ≤ u+x+2*a := by linarith only [hu,hx,ha]
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h hnz,mul_lt_mul_of_pos_left he hp]

theorem scale : Statement_scale := by
  intro x y b D n hx hy _ _ hn h1 h2
  have he : y^2 = (n*x)^2 := by linarith only [h2,congrArg (fun u : ℚ => n^2*u) h1]
  rcases lt_trichotomy y (n*x) with h|h|h
  · have hp : 0 < n*x+y := by linarith only [h,hy]
    linarith only [he,mul_pos (sub_pos.mpr h) hp]
  · exact h
  · have hp : 0 < n*x+y := by linarith only [h,mul_nonneg hn hx]
    linarith only [he,mul_pos (sub_pos.mpr h) hp]

theorem finite : Statement_finite := by
  intro x y z a B hx hy hz ha hb h1 h2
  have h : x ≤ z := by
    by_contra hn
    have he := lt_of_not_ge hn
    have hp : 0 < x+z+2*a := by linarith only [he,hz,ha]
    linarith only [hb,h2,mul_pos (sub_pos.mpr he) hp]
  refine ⟨h,?_,?_⟩
  · by_contra hn
    have he := lt_of_not_ge hn
    have hp : 0 < y+z := by linarith only [he,hy]
    linarith only [h1,h2,mul_pos (sub_pos.mpr he) hp,mul_le_mul_of_nonneg_left h ha]
  · intro hp hq
    have he : x < z := by
      by_contra hn
      have heq := le_antisymm h (le_of_not_gt hn)
      rw [heq] at h2
      linarith only [h2,hq]
    by_contra hn
    linarith only [h1,h2,mul_lt_mul_of_pos_left he hp,
      mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) (add_nonneg hy hz)]

theorem clock : Statement_clock := by
  intro x y m a b D hx hy hm ha hb h
  have hn : 0 ≤ m+x+2*a := by linarith only [hx,hm,ha]
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hm) hn) hb.le,?_⟩
  rw [div_le_iff₀ hb]
  constructor
  · intro he
    have hp : 0 ≤ m+y+2*a := by linarith only [hx,hm,hy,ha]
    linarith only [h,mul_nonneg (sub_nonneg.mpr he) hp]
  · intro he
    by_contra hn
    have hu := lt_of_not_ge hn
    have hp : 0 < m+y+2*a := by linarith only [hu,hy,ha]
    linarith only [h,he,mul_pos (sub_pos.mpr hu) hp]

theorem linear : Statement_linear := by
  intro x y R k H D hx hy hr hk hh hd h
  have hp : 0 < x+y+2*k*R := by linarith only [hx,hy,mul_pos hk hr]
  have he : 0 ≤ y-x := by
    by_contra hn
    have hu := lt_of_not_ge hn
    linarith only [h,mul_nonneg hk.le hd,mul_pos (mul_pos hh (neg_pos.mpr hu)) hp]
  refine ⟨he,?_,?_⟩
  · apply (le_div_iff₀ (mul_pos hh hr)).2
    by_contra hn
    linarith only [h,mul_lt_mul_of_pos_left (lt_of_not_ge hn) hk,
      mul_nonneg (mul_nonneg hh.le he) (add_nonneg hx hy)]
  · intro hu
    have hv : 0 < y-x := by
      by_contra hn
      have hz := le_antisymm (le_of_not_gt hn) he
      rw [hz] at h
      linarith only [h,mul_pos hk hu]
    have hs : 0 < x+y := by linarith only [hx,hv]
    apply (lt_div_iff₀ (mul_pos hh hr)).2
    by_contra hn
    linarith only [h,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hk.le,mul_pos (mul_pos hh hv) hs]

theorem offset : Statement_offset := by
  intro u v w b f c e t hb ht h1 h2
  refine ⟨by linarith only [h1,h2],?_,?_⟩
  · intro h
    by_contra hn
    linarith only [h,h1,h2,mul_nonpos_of_nonneg_of_nonpos (mul_pos hb ht).le (le_of_not_gt hn)]
  · intro h
    linarith only [h1,h2,mul_pos (mul_pos hb ht) h]

theorem intercept : Statement_intercept := by
  intro u v b r s _ _ _
  refine ⟨?_,?_⟩
  · constructor
    · intro h
      linarith only [h (max r s) (le_max_left r s) (le_max_right r s)]
    · intro h t _ _
      linarith only [h]
  · intro t _
    ring

theorem stable : Statement_stable := by
  intro x y a b D _ _ _ hb hd h
  have he : (y-x)*(x+y+2*a) = b*D := by linarith only [h]
  refine ⟨(eq_div_iff hd.ne').2 he,?_,?_⟩
  · intro hz
    rw [hz] at h
    exact (mul_eq_zero.mp (by linarith only [h] : b*D = 0)).resolve_left hb.ne'
  · intro hz
    rw [hz,mul_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd.ne')

theorem density : Statement_density := by
  intro r l s m k D a x y _ _ _ _ _ he
  constructor
  · rw [he]
  · norm_num

theorem mobility : Statement_mobility := by
  intro k H j L D x y z _ hh _ hl h _ hy hz h1 h2
  have hp : 2*k*D/H = 2*j*D/L := by
    apply (div_eq_div_iff hh.ne' hl.ne').2
    linarith only [congrArg (fun v : ℚ => D*v) ((div_eq_div_iff hh.ne' hl.ne').1 h)]
  constructor
  · rcases lt_trichotomy y z with he|he|he
    · have hu : 0 < y+z := by linarith only [hy,he]
      linarith only [h1,h2,hp,mul_pos (sub_pos.mpr he) hu]
    · exact he
    · have hu : 0 < y+z := by linarith only [hz,he]
      linarith only [h1,h2,hp,mul_pos (sub_pos.mpr he) hu]
  · norm_num

theorem inversion : Statement_inversion := by
  intro x y B _ h
  have hp : 0 < 2*(y-x) := by linarith only [h]
  constructor
  · constructor
    · rintro ⟨a,ha,he⟩
      linarith only [he,mul_nonneg ha hp.le]
    · intro he
      let a := (B-(y^2-x^2))/(2*(y-x))
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr he) hp.le
      have hb : a*(2*(y-x)) = B-(y^2-x^2) := (eq_div_iff hp.ne').1 rfl
      exact ⟨a,ha,by linarith only [hb]⟩
  · intro a he
    apply (eq_div_iff hp.ne').2
    linarith only [he]

theorem curvature : Statement_curvature := by
  intro x y z a B _ hy _ ha h1 h2
  refine ⟨by linarith only [h1,h2],?_,by ring⟩
  by_contra hn
  have he := lt_of_not_ge hn
  have hp : 0 < x+z+2*y+4*a := by linarith only [he,hy,ha]
  linarith only [h1,h2,sq_nonneg (x-z),mul_pos (sub_pos.mpr he) hp]

theorem convection : Statement_convection := by
  intro H v w d P hh _ hp he
  have hc : H*P*v = d-w*P := by
    have hd : d/P*P = d := (eq_div_iff hp.ne').1 rfl
    linarith only [hd,congrArg (fun u : ℚ => P*u) he]
  have hz := mul_pos hh hp
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro h
      linarith only [hc,mul_pos hz h]
    · intro h
      by_contra hn
      linarith only [hc,h,mul_nonpos_of_nonneg_of_nonpos hz.le (le_of_not_gt hn)]
  · constructor
    · intro h
      rw [h] at hc
      linarith only [hc]
    · intro h
      exact (mul_eq_zero.mp (by linarith only [hc,h] : H*P*v = 0)).resolve_left hz.ne'
  · constructor
    · intro h
      linarith only [hc,mul_pos hz (neg_pos.mpr h)]
    · intro h
      by_contra hn
      linarith only [hc,h,mul_nonneg hz.le (le_of_not_gt hn)]

theorem stall : Statement_stall := by
  intro k R w d z hk hr hw h
  have hd : d/w*w = d := (eq_div_iff hw.ne').1 rfl
  have he : z*w = k*(d-w*R) := by
    linarith only [congrArg (fun x : ℚ => x*w) h,congrArg (fun x : ℚ => k*x) hd]
  have hs : ∀ x : ℚ, 0 < x → (d/(R+x/k) = w ↔ x = z) := by
    intro x hx
    have hp : 0 < R+x/k := by linarith only [hr,div_pos hx hk]
    have hu : x/k*k = x := (eq_div_iff hk.ne').1 rfl
    have ht := congrArg (fun a : ℚ => w*a) hu
    rw [div_eq_iff hp.ne']
    constructor
    · intro hf
      apply mul_right_cancel₀ hw.ne'
      linarith only [he,ht,congrArg (fun a : ℚ => k*a) hf]
    · intro hf
      apply mul_left_cancel₀ hk.ne'
      linarith only [he,ht,congrArg (fun a : ℚ => w*a) hf]
  refine ⟨?_,hs,fun hp => (hs z hp).2 rfl⟩
  constructor
  · intro hp
    by_contra hn
    linarith only [he,mul_pos hp hw,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hk.le]
  · intro hp
    by_contra hn
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hw.le,mul_pos hk (sub_pos.mpr hp)]

theorem tendency : Statement_tendency := by
  intro H v w k d a x z hh hw _ _ _ hx _ h1 h2
  have hp := mul_pos hh hx
  have he : H*(x+a)*v = w*(z-x) := by linarith only [h1,h2]
  have ht : 0 < v ↔ x < z := by
    constructor
    · intro h
      by_contra hn
      linarith only [he,mul_pos hp h,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hw.le]
    · intro h
      by_contra hn
      linarith only [he,mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hn),mul_pos hw (sub_pos.mpr h)]
  have hu : v < 0 ↔ z < x := by
    constructor
    · intro h
      by_contra hn
      linarith only [he,mul_pos hp (neg_pos.mpr h),mul_le_mul_of_nonneg_left (le_of_not_gt hn) hw.le]
    · intro h
      by_contra hn
      linarith only [he,mul_nonneg hp.le (le_of_not_gt hn),mul_pos hw (sub_pos.mpr h)]
  refine ⟨ht,hu,?_,?_⟩
  · constructor
    · intro h
      rw [h] at he
      apply mul_left_cancel₀ hw.ne'
      linarith only [he]
    · intro h
      rw [← h,sub_self,mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hp.ne'
  · rcases lt_trichotomy x z with h|h|h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (ht.2 h).le
    · rw [h,sub_self,zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (hu.2 h).le

theorem perturb : Statement_perturb := by
  intro x y e a he hx ha hl hu
  have h1 : 0 ≤ y+x-e+2*a := by linarith only [hx,ha,hl]
  have h2 : 0 ≤ x+e+y+2*a := by linarith only [he,h1]
  refine ⟨?_,?_,by ring,?_⟩
  · linarith only [mul_nonneg (sub_nonneg.mpr hl) h1]
  · linarith only [mul_nonneg (sub_nonneg.mpr hu) h2]
  · norm_num

theorem averaging : Statement_averaging := by
  intro x y a _ _ _
  have he : ((x+a)^2+(y+a)^2)/2-((x+y)/2+a)^2 = (x-y)^2/4 := by ring
  refine ⟨he,?_,?_,?_⟩
  · linarith only [he,sq_nonneg (x-y)]
  · intro h
    by_contra hn
    linarith only [he,h,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  · intro h
    rw [h]
    ring

theorem units : Statement_units := by
  intro x y a b D c hc
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro h
      apply mul_left_cancel₀ (pow_pos hc 2).ne'
      linarith only [h]
    · intro h
      linarith only [congrArg (fun u : ℚ => c^2*u) h]
  · intro k R
    have he : k/c*c = k := (eq_div_iff hc.ne').1 rfl
    linarith only [congrArg (fun u : ℚ => c*R*u) he]
  · norm_num

end
end LeapLib.Source.freezing532
