import LeapLib.Research.Source.Generated.rheology537

namespace LeapLib.Source.rheology537
noncomputable section

theorem ratio : Statement_ratio := by
  intro g t e hg
  refine ⟨?_,?_,?_⟩
  · rw [eq_div_iff hg.ne']
    constructor <;> intro h <;> linarith only [h]
  · intro a b
    ring
  · norm_num

theorem newton : Statement_newton := by
  intro g h t u hg hh ht _
  constructor
  · constructor
    · rintro ⟨m,_,ha,hb⟩
      rw [ha,hb]
      ring
    · intro he
      have ha : t/g*g = t := (eq_div_iff hg.ne').1 rfl
      have hb := (div_eq_div_iff hg.ne' hh.ne').2 he
      exact ⟨t/g,div_nonneg ht hg.le,ha.symm,((eq_div_iff hh.ne').1 hb).symm⟩
  · intro m n ha hb
    exact mul_right_cancel₀ hg.ne' (ha.symm.trans hb)

theorem secant : Statement_secant := by
  intro g h t u hg hh ht _
  have hp := lt_trans hg hh
  refine ⟨div_lt_div_iff₀ hp hg,?_,?_⟩
  · rw [div_lt_div_iff₀ hp hg,div_lt_div_iff₀ ht hg,mul_comm h t]
  · norm_num

theorem half : Statement_half := by
  intro g t s h u hg ht hs hh hu
  have hp : 0 < h := by
    rw [hh]
    exact mul_pos hg (pow_pos hs 2)
  have he : u/h*s = t/g := by
    have hb : u/h*h = u := (eq_div_iff hp.ne').1 rfl
    apply (eq_div_iff hg.ne').2
    apply mul_right_cancel₀ hs.ne'
    linarith only [hb,hu,congrArg (fun z : ℚ => u/h*z) hh]
  refine ⟨hp,?_,?_,?_⟩
  · apply (div_eq_iff ht.ne').2
    rw [hu,mul_comm]
  · apply (div_eq_div_iff (div_pos ht hg).ne' hs.ne').2
    rw [he,one_mul]
  · intro h1
    have hn : t < u := by linarith only [hu,mul_lt_mul_of_pos_left h1 ht]
    refine ⟨hn,?_⟩
    linarith only [he,mul_lt_mul_of_pos_left h1 (div_pos (lt_trans ht hn) hp)]

theorem double : Statement_double := by
  intro g K hg hk
  have hp : 0 < 2*g := by linarith only [hg]
  have h1 : K*g^2/g = K*g := by
    apply (div_eq_iff hg.ne').2
    ring
  have h2 : K*(2*g)^2/(2*g) = K*(2*g) := by
    apply (div_eq_iff hp.ne').2
    ring
  rw [h1,h2]
  exact ⟨by ring,by ring,by linarith only [mul_pos hk hg]⟩

theorem third : Statement_third := by
  intro g t h u hg ht hh hu
  have hp : 0 < h := by linarith only [hh,hg]
  have he : u/h = (t/g)/4 := by
    apply (div_eq_div_iff hp.ne' (by norm_num : (4 : ℚ) ≠ 0)).2
    have hb : t/g*g = t := (eq_div_iff hg.ne').1 rfl
    rw [hu,hh]
    linarith only [hb]
  refine ⟨?_,he,?_,?_⟩
  · apply (div_eq_iff hg.ne').2
    linarith only [hh]
  · linarith only [he,div_pos ht hg]
  · norm_num

theorem zero : Statement_zero := by
  intro t g h ht hg hh
  have hp := lt_trans hg hh
  have hi := (div_lt_div_iff₀ hp hg).2 (mul_lt_mul_of_pos_left hh ht)
  refine ⟨div_pos ht hp,hi,?_⟩
  rintro ⟨m,h1,h2⟩
  have he : m = t/g := (eq_div_iff hg.ne').2 h1.symm
  have hu : m = t/h := (eq_div_iff hp.ne').2 h2.symm
  linarith only [he,hu,hi]

theorem flux : Statement_flux := by
  intro g m hm
  have he : m*g*g = m*g^2 := by ring
  refine ⟨he,?_,?_,by ring,by ring⟩
  · rw [he]
    exact mul_nonneg hm.le (sq_nonneg g)
  · constructor
    · intro h
      by_contra hn
      linarith only [he,h,mul_pos hm (sq_pos_of_ne_zero hn)]
    · intro h
      simp only [h,mul_zero]

theorem energy : Statement_energy := by
  intro g t h u s hg ht hs hh hu
  constructor
  · apply (div_eq_iff (mul_pos ht hg).ne').2
    rw [hh,hu]
    ring
  · intro h1
    have h2 : 1 < s^2 := by linarith only [h1,sq_nonneg (s-1)]
    have hg1 : g < h := by linarith only [hh,mul_lt_mul_of_pos_left h2 hg]
    have ht1 : t < u := by linarith only [hu,mul_lt_mul_of_pos_left h1 ht]
    exact lt_trans (mul_lt_mul_of_pos_left hg1 ht) (mul_lt_mul_of_pos_right ht1 (lt_trans hg hg1))

theorem average : Statement_average := by
  intro g h m hm
  have he : (m*g^2+m*h^2)/2-m*((g+h)/2)^2 = m*(g-h)^2/4 := by ring
  refine ⟨he,?_,?_,?_⟩
  · linarith only [he,mul_nonneg hm.le (sq_nonneg (g-h))]
  · intro hz
    by_contra hn
    linarith only [he,hz,mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
  · intro hz
    rw [hz]
    ring

theorem apparent : Statement_apparent := by
  intro g h t u a b hg hh ht hu
  have hp := add_pos hg hh
  have hd : 0 < 2*(g+h) := by linarith only [hp]
  have he : (t+u)/(g+h)*(g+h) = t+u := (eq_div_iff hp.ne').1 rfl
  refine ⟨?_,?_,?_⟩
  · rw [ht,hu]
    ring
  · apply (eq_div_iff hd.ne').2
    linarith only [he,ht,hu]
  · norm_num

theorem bias : Statement_bias := by
  intro g h m c hg hh _ hc
  have hp := lt_trans hg hh
  have he : (m*g+c)/g*g = m*g+c := (eq_div_iff hg.ne').1 rfl
  have hf : (m*h+c)/h*h = m*h+c := (eq_div_iff hp.ne').1 rfl
  refine ⟨?_,?_,?_⟩
  · apply (div_lt_div_iff₀ hp hg).2
    linarith only [mul_lt_mul_of_pos_left hh hc]
  · linarith only [congrArg (fun v : ℚ => v*h) he,congrArg (fun v : ℚ => v*g) hf]
  · apply (div_eq_div_iff hg.ne' hp.ne').2
    ring

theorem scale : Statement_scale := by
  intro g h t u c d hg hh hc hd
  have hp := mul_pos hc hd
  have hg1 := mul_pos hd hg
  have hh1 := mul_pos hd hh
  refine ⟨?_,?_,?_⟩
  · have he : c/d*d = c := (eq_div_iff hd.ne').1 rfl
    have hf : t/g*g = t := (eq_div_iff hg.ne').1 rfl
    apply (div_eq_iff hg1.ne').2
    linarith only [congrArg (fun z : ℚ => z*(t/g*g)) he,congrArg (fun z : ℚ => c*z) hf]
  · rw [div_lt_div_iff₀ hg hh,div_lt_div_iff₀ hg1 hh1]
    constructor
    · intro h1
      linarith only [mul_lt_mul_of_pos_left h1 hp]
    · intro h1
      by_contra hn
      linarith only [h1,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hp.le]
  · rw [div_eq_div_iff hg.ne' hh.ne',div_eq_div_iff hg1.ne' hh1.ne']
    constructor
    · intro h1
      linarith only [congrArg (fun z : ℚ => c*d*z) h1]
    · intro h1
      apply mul_left_cancel₀ hp.ne'
      linarith only [h1]

theorem error : Statement_error := by
  intro l h a b g t hl hg hh ha ht hb
  have gp := lt_of_lt_of_le hl hg
  have hp := lt_of_lt_of_le gp hh
  have tp := lt_of_lt_of_le ha ht
  refine ⟨div_pos ha hp,?_,?_,?_,?_⟩
  · apply (div_le_div_iff₀ hp gp).2
    exact le_trans (mul_le_mul_of_nonneg_left hh ha.le) (mul_le_mul_of_nonneg_right ht hp.le)
  · apply (div_le_div_iff₀ gp hl).2
    exact le_trans (mul_le_mul_of_nonneg_left hg tp.le) (mul_le_mul_of_nonneg_right hb gp.le)
  · intro h1 h2
    rw [h1,h2]
  · intro h1 h2
    rw [h1,h2]

theorem sweep : Statement_sweep := by
  intro u v z
  have h : |u-v| ≤ |z-u| + |z-v| := by
    apply abs_le.mpr
    constructor
    · linarith only [le_abs_self (z-u),neg_le_abs (z-v)]
    · linarith only [neg_le_abs (z-u),le_abs_self (z-v)]
  refine ⟨by linarith only [h],?_,?_⟩
  · rw [show (u+v)/2-u = -(u-v)/2 by ring,show (u+v)/2-v = (u-v)/2 by ring,
      abs_div,abs_div,abs_neg,abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    ring
  · rw [abs_sub_comm v u,sub_self,abs_zero,add_zero]

theorem loop : Statement_loop := by
  intro h a b hh ha
  have hp := mul_pos hh (sub_pos.mpr ha)
  have h1 : 0 < h*((a-b)+0)/2 := by linarith only [hp]
  have h2 : h*(0+(b-a))/2 < 0 := by linarith only [hp]
  dsimp only
  rw [abs_of_pos h1,abs_of_neg h2]
  exact ⟨by ring,by ring,by linarith only [hp]⟩

theorem area : Statement_area := by
  intro g h a b c d _ hh
  have he : (h-g)*(a+b)/2+(g-h)*(c+d)/2 = (h-g)*((a-c)+(b-d))/2 := by ring
  refine ⟨he,?_,?_⟩
  · intro hz
    apply mul_left_cancel₀ (sub_pos.mpr hh).ne'
    linarith only [hz]
  · intro hz
    linarith only [congrArg (fun z : ℚ => (h-g)*z) hz]

theorem step : Statement_step := by
  intro g a b hg ha hb
  constructor
  · constructor
    · rintro ⟨C,_,h1,h2⟩
      have h : (b-2*a)*(b+2*a) = 0 := by linarith only [h1,h2]
      have hp : 0 < b+2*a := by linarith only [ha,hb]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne')
    · intro h
      have he : a^2/g*g = a^2 := (eq_div_iff hg.ne').1 rfl
      refine ⟨a^2/g,div_pos (pow_pos ha 2) hg,he.symm,?_⟩
      rw [h]
      linarith only [he]
  · have hp : 0 < 4*g := by linarith only [hg]
    have he : a/g*g = a := (eq_div_iff hg.ne').1 rfl
    rw [div_eq_iff hp.ne']
    constructor <;> intro h <;> linarith only [h,he]

theorem triple : Statement_triple := by
  intro a b c r _ _ h1 h2
  constructor
  · rw [h2,h1]
    ring
  · norm_num

theorem inverse : Statement_inverse := by
  intro a b c ha hb _ he
  have h : b/a*a = b := (eq_div_iff ha.ne').1 rfl
  refine ⟨div_pos hb ha,h.symm,?_,?_⟩
  · apply mul_right_cancel₀ ha.ne'
    linarith only [he,congrArg (fun u : ℚ => u*b) h]
  · intro r hr _
    exact (eq_div_iff ha.ne').2 hr.symm

theorem window : Statement_window := by
  intro m n a b hn hm
  have hp : 0 < m+n := by linarith only [hn,hm]
  have hd : 0 < 2*(m+n) := by linarith only [hp]
  have he : (m*a+n*b)/(m+n)*(m+n) = m*a+n*b := (eq_div_iff hp.ne').1 rfl
  refine ⟨?_,?_,?_⟩
  · apply (eq_div_iff hd.ne').2
    linarith only [he]
  · rw [lt_div_iff₀ hp]
    constructor
    · intro h
      by_contra hc
      linarith only [h,mul_le_mul_of_nonneg_left (le_of_not_gt hc) (sub_nonneg.mpr hm.le)]
    · intro h
      linarith only [mul_pos (sub_pos.mpr hm) (sub_pos.mpr h)]
  · rw [eq_div_iff hp.ne']
    constructor
    · intro h
      apply mul_left_cancel₀ (sub_pos.mpr hm).ne'
      linarith only [h]
    · intro h
      rw [h]
      ring

theorem bound : Statement_bound := by
  intro g t u e hg he
  rw [← sub_div,abs_div,abs_of_pos hg]
  refine ⟨?_,?_,?_⟩
  · rw [div_le_div_iff₀ hg hg]
    constructor
    · intro h
      by_contra hn
      exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right (lt_of_not_ge hn) hg)
    · intro h
      exact mul_le_mul_of_nonneg_right h hg.le
  · rw [div_eq_div_iff hg.ne' hg.ne']
    constructor
    · intro h
      exact mul_right_cancel₀ hg.ne' h
    · intro h
      rw [h]
  · intro h
    rw [h,show t+e-t = e by ring,abs_of_nonneg he]

theorem retention : Statement_retention := by
  intro g a b hg
  have hn : a/g ≠ 0 ↔ a ≠ 0 := by
    constructor
    · intro h ha
      exact h (by rw [ha,zero_div])
    · intro h
      exact div_ne_zero h hg.ne'
  refine ⟨hn,?_,?_⟩
  · intro ha
    apply (div_eq_div_iff (hn.2 ha) ha).2
    ring
  · intro ha
    rw [ha,zero_div]

theorem drift : Statement_drift := by
  intro a b c h k hh
  refine ⟨?_,by ring,by ring⟩
  constructor
  · rintro ⟨m,h1,h2⟩
    linarith only [h1,h2]
  · intro he
    have h1 : (b-a)/h*h = b-a := (eq_div_iff hh.ne').1 rfl
    exact ⟨(b-a)/h,h1.symm,by linarith only [he,h1]⟩

end
end LeapLib.Source.rheology537
