import LeapLib.Research.Source.Generated.flexure557

namespace LeapLib.Source.flexure557
noncomputable section

theorem sign : Statement_sign := by
  intro m B k q s A P a d ha hd
  rw [ha,hd]
  refine ⟨?_,?_,?_⟩
  · constructor <;> intro h <;> linarith only [h]
  · intro h
    rw [eq_div_iff (sub_ne_zero.mpr h)]
    constructor <;> intro r <;> linarith only [r]
  · intro h
    have he := congrArg (fun x : ℚ => x*A) h
    constructor <;> intro r <;> linarith only [he,r]

theorem rotary : Statement_rotary := by
  intro m J q s B k hm hJ
  have h : m ≤ m*(1+J*q^2) := by
    linarith only [mul_nonneg hm.le (mul_nonneg hJ (sq_nonneg q))]
  have hp := lt_of_lt_of_le hm h
  refine ⟨h,hp,?_,?_⟩
  · rw [eq_div_iff hp.ne']
    constructor <;> intro r <;> linarith only [r]
  · constructor
    · intro r
      by_cases ha : J = 0
      · exact Or.inl ha
      right
      by_contra hb
      have hj := lt_of_le_of_ne hJ (Ne.symm ha)
      linarith only [r,mul_pos hm (mul_pos hj (sq_pos_of_ne_zero hb))]
    · rintro (r|r) <;> rw [r] <;> ring

theorem dispersion : Statement_dispersion := by
  intro m B q s hm hb
  have hn : 0 ≤ q^4 := by linarith only [sq_nonneg (q^2)]
  refine ⟨?_,div_nonneg (mul_nonneg hb.le hn) hm.le,?_,?_⟩
  · rw [eq_div_iff hm.ne']
    constructor <;> intro h <;> linarith only [h]
  · constructor
    · intro h e
      rw [e] at h
      norm_num at h
    · intro h
      have hq := sq_pos_of_ne_zero h
      exact div_pos (mul_pos hb (by linarith only [mul_pos hq hq])) hm
  · have he : B*q^4/m*m = B*q^4 := (eq_div_iff hm.ne').1 rfl
    apply (div_eq_iff hm.ne').2
    linarith only [he]

theorem foundation : Statement_foundation := by
  intro m B q k s t hm hk hs ht
  have he : t-s = k/m := by
    apply (eq_div_iff hm.ne').2
    linarith only [hs,ht]
  refine ⟨he,by linarith only [he,div_nonneg hk hm.le],?_⟩
  constructor
  · intro h
    rw [h] at ht
    linarith only [hs,ht]
  · intro h
    rw [h,zero_div] at he
    linarith only [he]

theorem free : Statement_free := by
  intro a b c d
  constructor
  · constructor
    · rintro ⟨h,k⟩
      exact ⟨by linarith only [h],by linarith only [k]⟩
    · rintro ⟨h,k⟩
      exact ⟨by linarith only [h],by linarith only [k]⟩
  · constructor
    · rintro ⟨h,k⟩ x
      rw [show c = 0 by linarith only [h],show d = 0 by linarith only [k]]
      ring
    · intro r
      constructor <;> linarith only [r 1,r (-1)]

theorem clamped : Statement_clamped := by
  intro a b c d e
  dsimp only
  have hy : a+b*0+c*0^2+d*0^3+e*0^4 = a := by ring
  have hv : b+2*c*0+3*d*0^2+4*e*0^3 = b := by ring
  have hw : 2*c+6*d*0+12*e*0^2 = 2*c := by ring
  have hh : (2*c = 0) ↔ c = 0 := by
    constructor <;> intro r <;> linarith only [r]
  rw [hy,hv,hw]
  refine ⟨Iff.rfl,?_,?_,?_⟩
  · rw [hh]
  · intro ha hb hc
    exact ⟨ha,hb,fun r => hc (hh.mp r)⟩
  · intro ha hb hc
    exact ⟨ha,hb,hh.mpr hc⟩

theorem length : Statement_length := by
  intro m L a H s t hm hl ha hh hs ht
  have hp := mul_pos hm (pow_pos hl 4)
  have h1 : s = H/(m*L^4) := by
    apply (eq_div_iff hp.ne').2
    linarith only [hs]
  have h2 : 0 < s := by
    rw [h1]
    exact div_pos hh hp
  have h3 : t*a^4 = s := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [hs,ht]
  have h4 := pow_pos ha 4
  have hx := (eq_div_iff h4.ne').2 h3
  refine ⟨h2,?_,hx,?_,by norm_num⟩
  · rw [hx]
    exact div_pos h2 h4
  · apply (div_eq_div_iff h2.ne' h4.ne').2
    rw [h3,one_mul]

theorem mass : Statement_mass := by
  intro m L H s t hm hl hh hs ht
  have hp := mul_pos hm (pow_pos hl 4)
  have he : s = H/(m*L^4) := by
    apply (eq_div_iff hp.ne').2
    linarith only [hs]
  have h : 0 < s := by
    rw [he]
    exact div_pos hh hp
  have hu : t = s/2 := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [hs,ht]
  exact ⟨h,hu,by linarith only [hu,h],by linarith only [hu,h]⟩

theorem modulus : Statement_modulus := by
  intro A C E F s t ha hc he hf hs ht
  have hp : 0 < s := by
    have h1 : s = E*C/A := by
      apply (eq_div_iff ha.ne').2
      linarith only [hs]
    rw [h1]
    exact div_pos (mul_pos he hc) ha
  have hq : 0 < t := by
    have h1 : t = F*C/A := by
      apply (eq_div_iff ha.ne').2
      linarith only [ht]
    rw [h1]
    exact div_pos (mul_pos hf hc) ha
  refine ⟨hp,hq,?_,?_⟩
  · apply (div_eq_div_iff hp.ne' he.ne').2
    apply mul_left_cancel₀ ha.ne'
    linarith only [congrArg (fun x : ℚ => x*E) ht,congrArg (fun x : ℚ => x*F) hs]
  · constructor
    · intro h
      by_contra bad
      linarith only [hs,ht,mul_lt_mul_of_pos_left h ha,
        mul_le_mul_of_nonneg_right (le_of_not_gt bad) hc.le]
    · intro h
      by_contra bad
      linarith only [hs,ht,mul_lt_mul_of_pos_right h hc,
        mul_le_mul_of_nonneg_left (le_of_not_gt bad) ha.le]

theorem moment : Statement_moment := by
  intro b h a hb hh ha
  have hp : 0 < b*h^3/12 := by linarith only [mul_pos hb (pow_pos hh 3)]
  refine ⟨hp,by ring,?_,by ring,?_⟩
  · apply (div_eq_iff hp.ne').2
    ring
  · linarith only [pow_pos (mul_pos ha hh) 2]

theorem direction : Statement_direction := by
  intro b h C s t hb hh hc hs ht
  have hp : 0 < s := by
    rw [hs]
    linarith only [mul_pos hc (mul_pos hb (pow_pos hh 3))]
  have hq : 0 < t := by
    rw [ht]
    linarith only [mul_pos hc (mul_pos (pow_pos hb 3) hh)]
  have he : s*b^2 = h^2*t := by
    rw [hs,ht]
    ring
  refine ⟨hp,hq,?_,?_⟩
  · have h1 : (h/b)^2 = h^2/b^2 := by
      apply (eq_div_iff (pow_pos hb 2).ne').2
      have h2 : h/b*b = h := (eq_div_iff hb.ne').1 rfl
      linarith only [congrArg (fun z : ℚ => z^2) h2]
    rw [h1]
    exact (div_eq_div_iff hq.ne' (pow_pos hb 2).ne').2 he
  · constructor
    · intro h1
      rw [h1] at he
      have h2 : h^2 = b^2 := by
        apply mul_left_cancel₀ hq.ne'
        linarith only [he]
      apply mul_left_cancel₀ (add_pos hh hb).ne'
      linarith only [h2]
    · intro h1
      rw [hs,ht,h1]
      ring

theorem thermal : Statement_thermal := by
  intro a m M L E F C s t ha hM hl he hf hc hm hs ht
  have hmp : 0 < m := by
    rw [← hm]
    exact mul_pos hM ha
  have hp := mul_pos hmp (pow_pos hl 4)
  have hq := mul_pos hM (pow_pos (mul_pos ha hl) 4)
  have hsp : 0 < s := by
    have h : s = E*C/(m*L^4) := by
      apply (eq_div_iff hp.ne').2
      linarith only [hs]
    rw [h]
    exact div_pos (mul_pos he hc) hp
  have htp : 0 < t := by
    have h : t = F*(a^4*C)/(M*(a*L)^4) := by
      apply (eq_div_iff hq.ne').2
      linarith only [ht]
    rw [h]
    exact div_pos (mul_pos hf (mul_pos (pow_pos ha 4) hc)) hq
  have hr : t/s = (F/E)*a := by
    have hu : (F/E)*a = (F*a)/E := by
      apply (eq_div_iff he.ne').2
      have hw : F/E*E = F := (eq_div_iff he.ne').1 rfl
      linarith only [congrArg (fun z : ℚ => z*a) hw]
    rw [hu]
    apply (div_eq_div_iff hsp.ne' he.ne').2
    apply mul_left_cancel₀ hq.ne'
    rw [← hm] at hs
    linarith only [congrArg (fun z : ℚ => z*(F*a^4)) hs,congrArg (fun z : ℚ => z*E) ht]
  refine ⟨?_,hsp,htp,hr,?_⟩
  · rw [← hm]
    ring
  · intro h
    rw [hr,h,mul_one]

theorem angular : Statement_angular := by
  intro c f g hc hf hg
  have h0 := mul_pos hc hg
  have h : (c*f)/(c*g) = f/g := by
    apply (div_eq_div_iff h0.ne' hg.ne').2
    ring
  refine ⟨h,by rw [h],?_,div_pos hf hg⟩
  apply (div_eq_div_iff (pow_pos h0 2).ne' (pow_pos hg 2).ne').2
  ring

theorem inverse : Statement_inverse := by
  intro a R S ha
  refine ⟨?_,fun h => div_pos h ha,by norm_num,?_⟩
  · rw [eq_div_iff ha.ne']
    exact eq_comm
  · intro K p q u v E F hk hp hq hu hv he hf
    have he' : 0 < E := by
      rw [he]
      exact mul_pos (mul_pos hk hp) hu
    have hx : q*E*v = F*a*p*u := by
      rw [he,hf]
      ring
    have hF : F/E*E = F := (eq_div_iff he'.ne').1 rfl
    have hU : u/v*v = u := (eq_div_iff hv.ne').1 rfl
    have hh : (F/E)*a = (F*a)/E := by
      apply (eq_div_iff he'.ne').2
      linarith only [congrArg (fun z : ℚ => z*a) hF]
    have hy : q/p = (F/E)*a*(u/v) := by
      have hz : (F/E)*a*(u/v) = (F*a*u)/(E*v) := by
        apply (eq_div_iff (mul_pos he' hv).ne').2
        linarith only [congrArg (fun z : ℚ => z*a*(u/v)*v) hF,
                       congrArg (fun z : ℚ => F*a*z) hU]
      rw [hz]
      apply (div_eq_div_iff hp.ne' (mul_pos he' hv).ne').2
      linarith only [hx]
    refine ⟨hy,?_⟩
    constructor
    · intro h
      have hr : q*E = F*a*p := by
        rw [hh] at h
        exact (div_eq_div_iff hp.ne' he'.ne').1 h
      rw [← hr] at hx
      exact mul_left_cancel₀ (mul_pos hq he').ne' hx.symm
    · intro h
      rw [hy,h,div_self hv.ne',mul_one]

theorem ambiguity : Statement_ambiguity := by
  intro S a b hs ha hb hn
  refine ⟨div_pos hs ha,div_pos hs hb,?_,(eq_div_iff ha.ne').1 rfl,
          (eq_div_iff hb.ne').1 rfl,by norm_num⟩
  intro h
  have hr := (div_eq_div_iff ha.ne' hb.ne').1 h
  exact hn (mul_left_cancel₀ hs.ne' hr.symm)

theorem bounds : Statement_bounds := by
  intro l h a b R d hl hr hh ha hd hb
  have hp := le_trans hl hr
  have hq := le_trans hp hh
  have hs := le_trans ha.le hd
  have hu := le_trans hr hh
  have hw := le_trans hd hb
  refine ⟨mul_nonneg hl ha.le,?_,?_,?_,?_,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right hr ha.le) (mul_le_mul_of_nonneg_left hd hp)
  · exact le_trans (mul_le_mul_of_nonneg_right hh hs) (mul_le_mul_of_nonneg_left hb hq)
  · intro x y
    rw [x,y]
  · intro x y
    rw [x,y]
  · constructor
    · intro h1
      have h2 : l = h := by
        by_contra bad
        linarith only [h1,mul_lt_mul_of_pos_right (lt_of_le_of_ne hu bad) ha,
                       mul_le_mul_of_nonneg_left hw hq]
      rw [← h2] at h1
      refine ⟨h2,?_⟩
      by_cases hz : l = 0
      · exact Or.inl hz
      · exact Or.inr (mul_left_cancel₀ hz h1)
    · rintro ⟨q,r|r⟩
      · rw [← q,r,zero_mul,zero_mul]
      · rw [q,r]

theorem cooling : Statement_cooling := by
  intro f g a R hf hg ha h
  have hp := add_pos hf hg
  have hq := pow_pos hg 2
  rw [lt_div_iff₀ ha,eq_div_iff ha.ne',div_lt_iff₀ ha]
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro r
      by_contra bad
      linarith only [h,mul_lt_mul_of_pos_right r hp,
                     mul_le_mul_of_nonneg_right (le_of_not_gt bad) hq.le]
    · intro r
      by_contra bad
      linarith only [h,mul_lt_mul_of_pos_right r hq,
                     mul_le_mul_of_nonneg_right (le_of_not_gt bad) hp.le]
  · constructor
    · intro r
      rw [r] at h
      apply mul_right_cancel₀ hq.ne'
      linarith only [h]
    · intro r
      rw [r] at h
      apply mul_right_cancel₀ hp.ne'
      linarith only [h]
  · constructor
    · intro r
      by_contra bad
      linarith only [h,mul_lt_mul_of_pos_right r hp,
                     mul_le_mul_of_nonneg_right (le_of_not_gt bad) hq.le]
    · intro r
      by_contra bad
      linarith only [h,mul_lt_mul_of_pos_right r hq,
                     mul_le_mul_of_nonneg_right (le_of_not_gt bad) hp.le]

theorem firstorder : Statement_firstorder := by
  intro x y hy h
  have hp : 0 < y+1 := by linarith only [hy]
  have hq : 0 < 2*(y+1)^2 := by linarith only [pow_pos hp 2]
  have he : 1+x/2-y = (y-1)^2/2 := by linarith only [h]
  have hx : x = (y-1)*(y+1) := by linarith only [h]
  refine ⟨by linarith only [h,sq_nonneg y],he,?_,?_,?_⟩
  · apply (eq_div_iff hq.ne').2
    rw [he,hx]
    ring
  · linarith only [he,sq_nonneg (y-1)]
  · constructor
    · intro r
      have ht : y = 1 := by
        by_contra bad
        linarith only [r,he,sq_pos_of_ne_zero (sub_ne_zero.mpr bad)]
      rw [ht] at h
      linarith only [h]
    · intro r
      rw [r] at h ⊢
      apply mul_left_cancel₀ hp.ne'
      linarith only [h]

theorem error : Statement_error := by
  intro f g hf hg
  have hz : f+g = 0 ↔ f = 0 ∧ g = 0 := by
    constructor
    · intro h
      exact ⟨by linarith only [h,hg,hf],by linarith only [h,hg,hf]⟩
    · rintro ⟨ha,hb⟩
      rw [ha,hb,add_zero]
  refine ⟨by ring,?_,hz,?_⟩
  · intro h
    have hr : f-g = (f^2-g^2)/(f+g) := (eq_div_iff h.ne').2 (by ring)
    refine ⟨hr,?_⟩
    rw [hr,abs_div,abs_of_pos h]
  · intro h
    rw [(hz.mp h).1,(hz.mp h).2,sub_self,abs_zero]

theorem estimate : Statement_estimate := by
  intro f g d hf hg hd hu
  have hs : ∀ x y : ℚ, 0 ≤ x → 0 ≤ y → (x^2 ≤ y^2 ↔ x ≤ y) := by
    intro x y hx hy
    constructor
    · intro h
      by_contra bad
      have hr := lt_of_not_ge bad
      have hp : 0 < x+y := by linarith only [hy,hr]
      linarith only [h,mul_pos (sub_pos.mpr hr) hp]
    · intro h
      linarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hy)]
  have hn := div_nonneg hf hg.le
  refine ⟨?_,by norm_num⟩
  rw [sub_div,div_self hg.ne',abs_le,hs _ _ (sub_nonneg.mpr hu) hn,
      hs _ _ hn (by linarith only [hd] : (0 : ℚ) ≤ 1+d)]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨by linarith only [a],by linarith only [b]⟩
  · rintro ⟨a,b⟩
    exact ⟨by linarith only [a],by linarith only [b]⟩

theorem anchored : Statement_anchored := by
  intro h S m
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hp
    constructor
    · rw [eq_div_iff hp]
      constructor <;> intro r <;> linarith only [r]
    · intro n a b
      apply mul_right_cancel₀ hp
      linarith only [a,b]
  · intro z
    rw [z,mul_zero,add_zero]
    exact eq_comm
  · constructor <;> intro r <;> linarith only [r]
  · intro hp
    rw [div_lt_iff₀ hp]
    constructor <;> intro r <;> linarith only [r]
  · intro hn
    have hp := neg_pos.mpr hn
    have hr : -1/h = 1/(-h) := (div_eq_div_iff hn.ne hp.ne').2 (by ring)
    rw [hr,lt_div_iff₀ hp]
    constructor <;> intro r <;> linarith only [r]

theorem residual : Statement_residual := by
  intro f g d hg hp
  have ha : (f+d)/(g+d)*(g+d) = f+d := (eq_div_iff hp.ne').1 rfl
  have hb : f/g*g = f := (eq_div_iff hg.ne').1 rfl
  refine ⟨?_,?_,?_⟩
  · apply (eq_div_iff (mul_pos hg hp).ne').2
    linarith only [congrArg (fun x : ℚ => x*g) ha,congrArg (fun x : ℚ => x*(g+d)) hb]
  · rw [div_eq_div_iff hp.ne' hg.ne']
    constructor
    · intro h
      have ht : d*(f-g) = 0 := by linarith only [h]
      rcases mul_eq_zero.mp ht with hd|he
      · exact Or.inl hd
      · exact Or.inr (sub_eq_zero.mp he)
    · rintro (r|r) <;> rw [r] <;> ring
  · intro hd h
    apply (div_lt_div_iff₀ hg hp).2
    linarith only [mul_lt_mul_of_pos_left h hd]

theorem normal : Statement_normal := by
  intro h k A B
  let D := h^2+k^2
  let m := (h*(A-1)+k*(B-1))/D
  let J : ℚ → ℚ := fun s => (1+s*h-A)^2+(1+s*k-B)^2
  have hz : D = 0 ↔ h = 0 ∧ k = 0 := by
    dsimp only [D]
    constructor
    · intro q
      constructor
      · by_contra bad
        linarith only [q,sq_pos_of_ne_zero bad,sq_nonneg k]
      · by_contra bad
        linarith only [q,sq_pos_of_ne_zero bad,sq_nonneg h]
    · rintro ⟨x,y⟩
      rw [x,y]
      norm_num
  refine ⟨hz,?_,?_⟩
  · intro hp s
    have hd : 0 < D := hp
    have hm : m*D = h*(A-1)+k*(B-1) := (eq_div_iff hd.ne').1 rfl
    have he : J s-J m = D*(s-m)^2 := by
      have hr := congrArg (fun z : ℚ => z*(s-m)) hm
      dsimp only [J,D] at hr ⊢
      linarith only [hr]
    change J s-J m = D*(s-m)^2 ∧ J m ≤ J s ∧ (J s = J m ↔ s = m)
    refine ⟨he,?_,?_⟩
    · linarith only [he,mul_nonneg hd.le (sq_nonneg (s-m))]
    · constructor
      · intro q
        by_contra bad
        linarith only [he,q,mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))]
      · intro q
        rw [q]
  · intro q s t
    obtain ⟨x,y⟩ := hz.mp q
    change J s = J t
    dsimp only [J]
    rw [x,y]
    ring

theorem transfer : Statement_transfer := by
  intro A B z ha hb hn
  have h : |A-B| ≤ |z-A| + |z-B| := by
    apply abs_le.mpr
    constructor
    · linarith only [le_abs_self (z-A),neg_le_abs (z-B)]
    · linarith only [neg_le_abs (z-A),le_abs_self (z-B)]
  refine ⟨by linarith only [abs_pos.mpr (sub_ne_zero.mpr hn)],by linarith only [h],
          ?_,?_,?_,by linarith only [ha,hb],by ring⟩
  · by_cases r : |A-B| / 2 ≤ |z-A|
    · exact Or.inl r
    · exact Or.inr (by linarith only [h,lt_of_not_ge r])
  · rw [show (A+B)/2-A = -(A-B)/2 by ring,abs_div,abs_neg,
        abs_of_pos (by norm_num : (0 : ℚ) < 2)]
  · rw [show (A+B)/2-B = (A-B)/2 by ring,abs_div,
        abs_of_pos (by norm_num : (0 : ℚ) < 2)]

end
end LeapLib.Source.flexure557
