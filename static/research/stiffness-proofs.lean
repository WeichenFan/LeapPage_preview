import LeapLib.Research.Source.Generated.stiffness546

namespace LeapLib.Source.stiffness546
noncomputable section

theorem shear : Statement_shear := by
  intro E n G he hl hu
  have hp : 0 < 2*(1+n) := by linarith only [hl]
  refine ⟨?_,div_pos he hp,by linarith only [hu],?_,?_⟩
  · rw [eq_div_iff hp.ne']
    constructor <;> intro h <;> linarith only [h]
  · intro L a b
    apply (eq_div_iff hp.ne').2
    linarith only [a,b]
  · norm_num

theorem poisson : Statement_poisson := by
  intro E G n he hg h
  have hp : 0 < 2*G := by linarith only [hg]
  have hn : E/(2*G) = 1+n := by
    apply (div_eq_iff hp.ne').2
    linarith only [h]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hn]
  · linarith only [hn,div_pos he hp]
  · constructor
    · intro q
      linarith only [h,mul_lt_mul_of_pos_left q hg]
    · intro q
      by_contra hn'
      linarith only [h,q,mul_le_mul_of_nonneg_left (le_of_not_gt hn') hg.le]
  · constructor
    · intro q
      rw [h,q]
      ring
    · intro q
      apply mul_left_cancel₀ hg.ne'
      linarith only [h,q]

theorem bound : Statement_bound := by
  intro G l h n E hg hl hh hu he
  have hp : 0 < 2*G := by linarith only [hg]
  refine ⟨?_,by ring,?_,mul_pos hp (by linarith only [hl]),?_,?_⟩
  · constructor
    · rintro ⟨a,b⟩
      exact ⟨by linarith only [he,mul_le_mul_of_nonneg_left a hg.le],
             by linarith only [he,mul_le_mul_of_nonneg_left b hg.le]⟩
    · rintro ⟨a,b⟩
      constructor
      · by_contra bad
        linarith only [a,mul_lt_mul_of_pos_left (lt_of_not_ge bad) hg,he]
      · by_contra bad
        linarith only [b,mul_lt_mul_of_pos_left (lt_of_not_ge bad) hg,he]
  · constructor
    · intro q
      linarith only [mul_left_cancel₀ hp.ne' q]
    · intro q
      rw [q]
  · linarith only [mul_le_mul_of_nonneg_left hh hg.le]
  · linarith only [mul_lt_mul_of_pos_left hu hg]

theorem ratio : Statement_ratio := by
  intro E F G H he hf hg hh
  have ha : (2 : ℚ)*G ≠ 0 := by linarith only [hg]
  have hb : (2 : ℚ)*H ≠ 0 := by linarith only [hh]
  refine ⟨?_,div_eq_div_iff hg.ne' hh.ne',div_pos he hg,div_pos hf hh⟩
  have cancel : (E/(2*G)-1 = F/(2*H)-1) ↔ E/(2*G) = F/(2*H) := by
    constructor <;> intro h <;> linarith only [h]
  rw [cancel,div_eq_div_iff ha hb,div_eq_div_iff hg.ne' hh.ne']
  constructor <;> intro h <;> linarith only [h]

theorem «lambda» : Statement_lambda := by
  intro E n G L he hl hu hg hL
  have ha : 0 < 1+n := by linarith only [hl]
  have hb : 0 < 1-2*n := by linarith only [hu]
  have hc : 0 < 2*(1+n) := by linarith only [ha]
  have hd := mul_pos ha hb
  have hx := (eq_div_iff hc.ne').1 hg
  have hy := (eq_div_iff hd.ne').1 hL
  refine ⟨?_,?_,?_⟩
  · apply (eq_div_iff hb.ne').2
    apply mul_right_cancel₀ ha.ne'
    linarith only [hy,congrArg (fun z : ℚ => z*n) hx]
  · rw [hL,div_lt_iff₀ hd]
    constructor
    · intro h
      by_contra bad
      linarith only [h,mul_nonneg he.le (le_of_not_gt bad)]
    · intro h
      linarith only [mul_neg_of_pos_of_neg he h]
  · norm_num

theorem bulk : Statement_bulk := by
  intro E n G L K he hu hg hL hk
  have hp : 0 < 3*(1-2*n) := by linarith only [hu]
  have h : K*(3*(1-2*n)) = E := by
    rw [hk]
    linarith only [hg,hL]
  have ht := (eq_div_iff hp.ne').2 h
  exact ⟨ht,by rw [ht]; exact div_pos he hp,by linarith only [h]⟩

theorem hydro : Statement_hydro := by
  intro G L K x y z e p hK hk hx hy hz hp
  rw [hx,hy,hz] at hp ⊢
  have hr : -p = 3*K*e := by
    rw [hk]
    linarith only [hp]
  refine ⟨by rw [hk]; ring,by rw [hk]; ring,by rw [hk]; ring,?_,?_⟩
  · linarith only [hr]
  · constructor
    · intro h
      by_contra bad
      linarith only [h,hr,mul_nonneg hK.le (le_of_not_gt bad)]
    · intro h
      linarith only [hr,mul_neg_of_pos_of_neg hK h]

theorem deviator : Statement_deviator := by
  intro G L x y z a b c ha hb hc
  rw [ha,hb,hc]
  refine ⟨by ring,by ring,by ring,?_⟩
  intro h k
  rw [h,k]
  exact ⟨by ring,by ring,by ring⟩

theorem axis : Statement_axis := by
  intro E n G L x hl hu hg hL
  have ha : 0 < 2*(1+n) := by linarith only [hl]
  have hb : 0 < 1-2*n := by linarith only [hu]
  have hx := congrArg (fun z : ℚ => z*x) ((eq_div_iff ha.ne').1 hg)
  have hy := congrArg (fun z : ℚ => z*x) ((eq_div_iff hb.ne').1 hL)
  refine ⟨by linarith only [hx,hy],by linarith only [hy],?_⟩
  intro h
  exact ⟨(div_eq_iff h).2 rfl,(div_eq_iff h).2 (by ring)⟩

theorem constrained : Statement_constrained := by
  intro G n E L M x hg hu he hL hm
  have hp : 0 < 1-2*n := by linarith only [hu]
  have h : (M-E)*(1-2*n) = 4*G*n^2 := by
    rw [hm,he]
    linarith only [hL]
  refine ⟨by rw [hm]; ring,h,?_,?_⟩
  · by_contra bad
    have hn : M-E < 0 := by linarith only [lt_of_not_ge bad]
    linarith only [h,mul_neg_of_neg_of_pos hn hp,mul_nonneg hg.le (sq_nonneg n)]
  · constructor
    · intro q
      rw [q] at h
      by_contra bad
      linarith only [h,mul_pos hg (sq_pos_of_ne_zero bad)]
    · intro q
      rw [q] at h
      linarith only [h]

theorem engineering : Statement_engineering := by
  intro G e g t hg he h ht
  have hp : g ≠ 0 := by
    rw [h]
    exact mul_ne_zero (by norm_num) he
  have hq : 2*g ≠ 0 := mul_ne_zero (by norm_num) hp
  have hx : t/g = G := by
    apply (div_eq_iff hp).2
    rw [h,ht]
    ring
  have hy : t/e = 2*G := (div_eq_iff he).2 ht
  refine ⟨hp,hx,hy,?_,by linarith only [hx,hy,hg]⟩
  apply (div_eq_iff hq).2
  rw [h,ht]
  ring

theorem sign : Statement_sign := by
  intro G L x y z
  refine ⟨by ring,by ring,by ring,?_,by ring⟩
  intro r
  ring

theorem energy : Statement_energy := by
  intro E x t he ht
  rw [ht]
  refine ⟨by ring,?_,?_,?_⟩
  · apply (eq_div_iff (by linarith only [he] : (2 : ℚ)*E ≠ 0)).2
    ring
  · linarith only [mul_nonneg he.le (sq_nonneg x)]
  · constructor
    · intro h hx
      rw [hx] at h
      linarith only [h]
    · intro h
      linarith only [mul_pos he (sq_pos_of_ne_zero h)]

theorem load : Statement_load := by
  intro E F t he hf
  have hx : t/F*F = t := (eq_div_iff hf.ne').1 rfl
  have hy : t/E*E = t := (eq_div_iff he.ne').1 rfl
  refine ⟨?_,?_,?_⟩
  · apply (eq_div_iff (mul_pos hf he).ne').2
    linarith only [congrArg (fun z : ℚ => z*E) hx,congrArg (fun z : ℚ => z*F) hy]
  · intro h
    rw [sub_neg,sub_pos,div_lt_div_iff₀ hf he,div_lt_div_iff₀ he hf]
    constructor
    · constructor
      · intro q
        by_contra bad
        exact (not_le_of_gt q) (mul_le_mul_of_nonneg_left (le_of_not_gt bad) h.le)
      · intro q
        exact mul_lt_mul_of_pos_left q h
    · constructor
      · intro q
        by_contra bad
        exact (not_le_of_gt q) (mul_le_mul_of_nonneg_left (le_of_not_gt bad) h.le)
      · intro q
        exact mul_lt_mul_of_pos_left q h
  · intro h
    rw [h,zero_div,zero_div]

theorem displacement : Statement_displacement := by
  intro E F x hx
  have h : F*x-E*x = (F-E)*x := by ring
  refine ⟨h,?_,?_,by ring,?_⟩
  · rw [h,abs_mul]
  · constructor
    · exact fun q => mul_right_cancel₀ hx q
    · intro q
      rw [q]
  · norm_num

theorem secant : Statement_secant := by
  intro a b x y h
  have hp : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have he : (y-x)/(b-a)*(b-a) = y-x := (eq_div_iff hp).1 rfl
  dsimp only
  refine ⟨by ring,by linarith only [he],?_,?_⟩
  · intro k hk
    apply (eq_div_iff hp).2
    linarith only [hk]
  · intro t q hq
    constructor
    · intro r
      have hz : q*(t-a)*(t-b) = 0 := by linarith only [r]
      rcases mul_eq_zero.mp hz with ha | hb
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hq))
      · exact Or.inr (sub_eq_zero.mp hb)
    · rintro (r|r) <;> rw [r] <;> ring

theorem offset : Statement_offset := by
  intro a b x y t m c h
  have hs : (b+27315/100)-(a+27315/100) = b-a := by ring
  dsimp only
  rw [hs]
  refine ⟨sub_ne_zero.mpr (Ne.symm h),rfl,by ring,?_⟩
  constructor
  · intro q
    linarith only [q]
  · intro q
    rw [q]
    ring

theorem mean : Statement_mean := by
  intro a b c d e f t
  exact ⟨by ring,by norm_num⟩

theorem slope : Statement_slope := by
  intro a b t x y d hab hd
  have hp := sub_pos.mpr hab
  have hm : ∀ z : ℚ, 1 < z → |d| < |z*d| := by
    intro z hz
    have h : 0 < z := by linarith only [hz]
    rw [abs_mul,abs_of_pos h]
    linarith only [mul_lt_mul_of_pos_right hz (abs_pos.mpr hd)]
  dsimp only
  refine ⟨by ring,by ring,?_,?_,by norm_num⟩
  · intro h
    have hr : 1 < (t-a)/(b-a) := by
      apply (lt_div_iff₀ hp).2
      linarith only [h]
    exact ⟨hr,hm _ hr⟩
  · intro h
    have hl : (t-a)/(b-a) < 0 := by
      apply (div_lt_iff₀ hp).2
      linarith only [h]
    have hr : 1 < 1-(t-a)/(b-a) := by linarith only [hl]
    exact ⟨hr,hm _ hr⟩

theorem unknown : Statement_unknown := by
  intro a E m n he h
  refine ⟨?_,by ring,?_,by norm_num⟩
  · rw [sub_self,mul_zero,add_zero]
    exact he
  · intro t
    constructor
    · intro q
      by_contra bad
      have hp : t-a ≠ 0 := sub_ne_zero.mpr bad
      apply h
      apply mul_right_cancel₀ hp
      linarith only [q]
    · intro q
      rw [q]
      ring

theorem calibration : Statement_calibration := by
  intro a b x y u v p q hab hu hv
  have hp := sub_pos.mpr hab
  refine ⟨?_,?_,?_⟩
  · rw [← sub_div,abs_div,abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    apply abs_le.mpr
    exact ⟨by linarith only [(abs_le.mp hu).2,(abs_le.mp hv).1],
           by linarith only [(abs_le.mp hu).1,(abs_le.mp hv).2]⟩
  · intro ha hb
    rw [ha,hb,← sub_div]
    ring
  · intro h
    rw [show v-u = y-x by linarith only [h]]

theorem residual : Statement_residual := by
  intro a h x y z hp
  have ht : 0 < 2*h := by linarith only [hp]
  have he : (z-x)/(2*h)*(2*h) = z-x := (eq_div_iff ht.ne').1 rfl
  refine ⟨by linarith only [he],?_,?_⟩
  · constructor <;> intro q <;> linarith only [q]
  · intro m c hx hy hz
    rw [hx,hy,hz]
    ring

theorem «constant» : Statement_constant := by
  intro a t m c
  have h : (m*a+c)-(m*t+c) = m*(a-t) := by ring
  refine ⟨h,?_,?_,?_⟩
  · rw [h,abs_mul]
  · rw [← sub_eq_zero,h,mul_eq_zero,sub_eq_zero]
  · constructor
    · intro h1
      exact mul_eq_zero.mp (by linarith only [h1] : m*a = 0)
    · rintro (r|r) <;> rw [r] <;> ring

theorem influence : Statement_influence := by
  intro x y z d
  have h : ((x+d)+y+z)/3-(x+y+z)/3 = d/3 := by ring
  refine ⟨h,?_,?_,?_,by ring⟩
  · rw [h,abs_div,abs_of_pos (by norm_num : (0 : ℚ) < 3)]
  · intro hn
    linarith only [abs_pos.mpr hn]
  · intro r
    rw [show x+d-x = d by ring,sub_self,sub_self,abs_zero]
    constructor
    · exact fun k => k.1
    · intro k
      have hr := le_trans (abs_nonneg d) k
      exact ⟨k,hr,hr⟩

end
end LeapLib.Source.stiffness546
