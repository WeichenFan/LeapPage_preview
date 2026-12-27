import LeapLib.Research.Source.Generated.beams464

namespace LeapLib.Source.beams464
noncomputable section

theorem frame : Statement_frame := by
  intro x y c s e g h he hg
  rw [he,hg]
  exact ⟨by linarith only [congrArg (fun t : ℚ => x*t) h],
    by linarith only [congrArg (fun t : ℚ => y*t) h],
    by linarith only [congrArg (fun t : ℚ => (x^2+y^2)*t) h]⟩

theorem power : Statement_power := by
  intro C H e g c s u v a b hc hh ha hb
  refine ⟨?_,by ring,add_nonneg (mul_nonneg hc.le (sq_nonneg a)) (mul_nonneg hh.le (sq_nonneg b))⟩
  rw [ha,hb]
  ring

theorem spin : Statement_spin := by
  intro x y c s a b hd h
  refine ⟨?_,?_,?_⟩
  · linarith only [congrArg (fun t : ℚ => (x*c+y*s)*t) h]
  · linarith only [congrArg (fun t : ℚ => (y*c-x*s)*t) h]
  · linarith only [hd,congrArg (fun t : ℚ => (c^2+s^2)*t) h]

theorem torque : Statement_torque := by
  intro h C H x y c s e g _ _ _ he hg
  rw [he,hg]
  ring

theorem couple : Statement_couple := by
  intro x y X Y u v G m r t h hr ht
  rw [hr,ht,h]
  exact ⟨by ring,by ring⟩

theorem balance : Statement_balance := by
  intro C H P h c s e g X hH hHC hP hh hc hs ho hx hy he
  have hC := lt_of_lt_of_le hH hHC
  have h1 : e*C = -P*s := by
    linarith only [congrArg (fun t : ℚ => c*t) hx,congrArg (fun t : ℚ => s*t) hy,
      congrArg (fun t : ℚ => C*e*t) ho]
  have h2 : g*H = -P*c := by
    linarith only [congrArg (fun t : ℚ => s*t) hx,congrArg (fun t : ℚ => c*t) hy,
      congrArg (fun t : ℚ => H*g*t) ho]
  have h3 : (X-h*c)*(C*H) = h*P*c*s*(C-H) := by
    rw [he]
    linarith only [congrArg (fun t : ℚ => h*c*H*t) h1,congrArg (fun t : ℚ => h*s*C*t) h2]
  refine ⟨(eq_div_iff hC.ne').2 h1,(eq_div_iff hH.ne').2 h2,h3,?_⟩
  by_contra hn
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (mul_pos hh hP).le hc) hs) (sub_nonneg.mpr hHC)
  linarith only [h3,hp,mul_lt_mul_of_pos_right (lt_of_not_ge hn) (mul_pos hC hH)]

theorem energy : Statement_energy := by
  intro C H h c s J hH hHC hh ho hj
  have hC := lt_of_lt_of_le hH hHC
  have hl : (J*C-h)*H = h*c^2*(C-H) := by
    linarith only [hj,congrArg (fun r : ℚ => h*H*r) ho]
  have hu : (h-J*H)*C = h*s^2*(C-H) := by
    linarith only [hj,congrArg (fun r : ℚ => h*C*r) ho]
  have eqn : h*c^2*(C-H) = 0 → J = h/C := by
    intro hz
    apply (eq_div_iff hC.ne').2
    apply mul_right_cancel₀ hH.ne'
    linarith only [hz,hl]
  refine ⟨(div_le_iff₀ hC).2 ?_,(le_div_iff₀ hH).2 ?_,?_,?_,?_⟩
  · by_contra hn
    linarith only [hl,mul_lt_mul_of_pos_right (lt_of_not_ge hn) hH,
      mul_nonneg (mul_nonneg hh.le (sq_nonneg c)) (sub_nonneg.mpr hHC)]
  · by_contra hn
    linarith only [hu,mul_lt_mul_of_pos_right (lt_of_not_ge hn) hC,
      mul_nonneg (mul_nonneg hh.le (sq_nonneg s)) (sub_nonneg.mpr hHC)]
  · intro h0
    exact eqn (by rw [h0]; ring)
  · intro h0
    rw [h0] at hu
    apply (eq_div_iff hH.ne').2
    apply mul_right_cancel₀ hC.ne'
    linarith only [hu]
  · intro h0
    exact eqn (by rw [h0]; ring)

theorem isotropic : Statement_isotropic := by
  intro C x y c s e g hc h he hg
  have eqn : C*(e^2+g^2) = C*((x-c)^2+(y-s)^2) := by
    rw [he,hg]
    linarith only [congrArg (fun t : ℚ => C*(x^2+y^2-1)*t) h]
  refine ⟨eqn,?_⟩
  rw [eqn]
  constructor
  · intro hz
    have h0 := (mul_eq_zero.mp hz).resolve_left hc.ne'
    constructor
    · by_contra hn
      linarith only [h0,sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (y-s)]
    · by_contra hn
      linarith only [h0,sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (x-c)]
  · rintro ⟨h1,h2⟩
    rw [h1,h2]
    ring

theorem slope : Statement_slope := by
  intro H h u v hH hh
  refine ⟨by ring,?_⟩
  intro hn
  linarith only [mul_pos (mul_pos hH hh) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]

theorem locking : Statement_locking := by
  intro H B h t u v r hH hb hh ht hr hu hv
  have hp : 0 < v := by
    by_contra hn
    linarith only [hv,mul_pos hb (sq_pos_of_ne_zero ht),
      mul_le_mul_of_nonneg_left (le_of_not_gt hn) hh.le]
  have h1 : 0 < 12*B := by linarith only [hb]
  have h2 : 0 < 12*(r^4*B) := by linarith only [mul_pos (pow_pos hr 4) hb]
  have he : u/v = H*h^2/(12*B) := by
    rw [div_eq_div_iff hp.ne' h1.ne']
    linarith only [congrArg (fun x : ℚ => B*x) hu,congrArg (fun x : ℚ => H*h*x) hv]
  refine ⟨hp,he,?_⟩
  rw [he,← mul_div_assoc,div_eq_div_iff h2.ne' h1.ne']
  ring

theorem tip : Statement_tip := by
  intro L H B P u t w z _ hh hb hu ht
  have h1 : 0 < 2*B := by linarith only [hb]
  have h2 : 0 < 4*B := by linarith only [hb]
  have he : (H*(w-L*z/2)^2+B*z^2-2*P*L*w)-(H*(u-L*t/2)^2+B*t^2-2*P*L*u) =
      H*((w-u)-L*(z-t)/2)^2+B*(z-t)^2 := by
    linarith only [congrArg (fun r : ℚ => ((w-u)-L*(z-t)/2)*r) hu,
      congrArg (fun r : ℚ => (z-t)*r) ht]
  refine ⟨(eq_div_iff h1.ne').2 (by linarith only [ht]),?_,he,?_⟩
  · have h3 : u-L*t/2 = P*L/H := (eq_div_iff hh.ne').2 (by linarith only [hu])
    have h4 : L*t/2 = P*L^3/(4*B) :=
      (eq_div_iff h2.ne').2 (by linarith only [congrArg (fun r : ℚ => L*r) ht])
    linarith only [h3,h4]
  · intro hn
    by_cases hz : z = t
    · have hw := hn.resolve_right (fun h => h hz)
      rw [hz] at he ⊢
      linarith only [he,mul_pos hh (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))]
    · linarith only [he,mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hz)),
        mul_nonneg hh.le (sq_nonneg ((w-u)-L*(z-t)/2))]

theorem «exact» : Statement_exact := by
  intro P L B H u w hp hl hb hh h1 h2
  have h3 := mul_pos hp hl
  have h4 := mul_pos hh (pow_pos hl 2)
  have h5 : 0 < 12*B+4*H*L^2 := by linarith only [hb,h4]
  have hw : 0 < w := by
    by_contra hn
    linarith only [h2,mul_pos h3 h5,mul_le_mul_of_nonneg_left (le_of_not_gt hn) (mul_pos hb hh).le]
  have hu : w-u = P*L^3/(12*B) := by
    rw [eq_div_iff (show 0 < 12*B by linarith only [hb]).ne']
    apply mul_right_cancel₀ hh.ne'
    linarith only [h1,h2]
  have he : (w-u)/w = H*L^2/(12*B+4*H*L^2) := by
    rw [div_eq_div_iff hw.ne' h5.ne']
    apply mul_right_cancel₀ (mul_pos hb hh).ne'
    linarith only [congrArg (fun r : ℚ => (12*B+3*H*L^2)*r) h2,
      congrArg (fun r : ℚ => (12*B+4*H*L^2)*r) h1]
  refine ⟨hu,hw,he,by rw [he]; exact div_pos h4 h5,?_⟩
  rw [he,div_lt_div_iff₀ h5 (show (0 : ℚ) < 4 by norm_num)]
  linarith only [hb]

theorem mesh : Statement_mesh := by
  intro n S T u v hn _ _ hu hv
  have hp : 0 < 12*n^2 := by linarith only [pow_pos hn 2]
  refine ⟨by ring,(eq_div_iff hp.ne').2 (by linarith only [hu]),?_⟩
  apply mul_right_cancel₀ (pow_pos hn 2).ne'
  linarith only [hu,hv]

theorem patch : Statement_patch := by
  intro H a b g t u v w hh ha hb h1 h2
  have h3 : (v-u)/a = t+g := (div_eq_iff ha.ne').2 (by linarith only [h1])
  have h4 : (w-v)/b = t+g := (div_eq_iff hb.ne').2 (by linarith only [h2])
  rw [h3,h4]
  refine ⟨by ring,by ring,?_⟩
  constructor
  · intro h
    apply mul_left_cancel₀ (mul_pos hh (add_pos ha hb)).ne'
    linarith only [h]
  · intro h
    rw [h]
    ring

theorem lumping : Statement_lumping := by
  intro m J a b u v hm hj
  refine ⟨by ring,?_⟩
  constructor
  · intro h
    constructor
    · by_contra hn
      linarith only [h,mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)),
        mul_nonneg hj.le (sq_nonneg (u-v))]
    · by_contra hn
      linarith only [h,mul_pos hj (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)),
        mul_nonneg hm.le (sq_nonneg (a-b))]
  · rintro ⟨h1,h2⟩
    rw [h1,h2]
    ring

theorem recoil : Statement_recoil := by
  intro m n x y v K hm hn hv hk
  have hp := add_pos hm hn
  have he : (2*K-v^2*(m+n))*(m+n) = m*n*(x-y)^2 := by
    linarith only [congrArg (fun r : ℚ => r^2) hv,congrArg (fun r : ℚ => r*(m+n)) hk]
  rw [le_div_iff₀ hp,eq_div_iff hp.ne']
  constructor
  · by_contra h
    linarith only [he,mul_nonneg (mul_pos hm hn).le (sq_nonneg (x-y)),
      mul_lt_mul_of_pos_right (lt_of_not_ge h) hp]
  · constructor
    · intro h
      by_contra hn0
      linarith only [he,congrArg (fun r : ℚ => r*(m+n)) h,
        mul_pos (mul_pos hm hn) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn0))]
    · intro h
      rw [h] at he
      apply mul_right_cancel₀ hp.ne'
      linarith only [he]

theorem kick : Statement_kick := by
  intro m n a b u v x y F G t _ _ _ h1 h2 h3 h4
  exact ⟨by linarith only [h1,h2],by linarith only [h3,h4],by linarith only [h1,h2,h3,h4]⟩

theorem shadow : Statement_shadow := by
  intro k t x v X V hk _ h hx hv
  have hp := mul_pos hk (show 0 < 1-t^2*k/4 by linarith only [h])
  have he : V^2+k*(1-t^2*k/4)*X^2 = v^2+k*(1-t^2*k/4)*x^2 := by
    rw [hx,hv]
    ring
  refine ⟨he,?_,by linarith only [he]⟩
  rintro (h1|h2)
  · linarith only [mul_pos hp (sq_pos_of_ne_zero h1),sq_nonneg v]
  · linarith only [sq_pos_of_ne_zero h2,mul_nonneg hp.le (sq_nonneg x)]

theorem contact : Statement_contact := by
  intro k K P d u m b hk hK hp hm _ hd hu
  have hd0 : 0 < d := by
    by_contra hn
    rw [max_eq_right (le_of_not_gt hn)] at hd
    linarith only [hd,hp]
  rw [max_eq_left hd0.le] at hd hu
  have ht := lt_trans hk hK
  have h1 : 0 < 2*k := by linarith only [hk]
  have h2 : 0 < 2*K := by linarith only [ht]
  have he : u = P^2/(2*k) := by
    rw [eq_div_iff h1.ne',← hd]
    linarith only [congrArg (fun r : ℚ => r*k) hu]
  refine ⟨(eq_div_iff hk.ne').2 (by linarith only [hd]),he,?_,?_⟩
  · rw [he,div_lt_div_iff₀ h2 h1]
    linarith only [mul_pos (pow_pos hp 2) (sub_pos.mpr hK)]
  · rw [div_lt_div_iff₀ hm hm]
    linarith only [mul_pos (sub_pos.mpr hK) hm]

theorem switching : Statement_switching := by
  intro K a b hk ha hb h
  rw [max_eq_left hb.le,max_eq_right ha,max_eq_right (show (a+b)/2 ≤ 0 by linarith only [h])]
  exact ⟨by ring,by linarith only [mul_pos hk (pow_pos hb 2)]⟩

theorem rim : Statement_rim := by
  intro K r d t a b hk hr ha hb
  rw [ha,hb]
  constructor
  · intro he
    obtain ⟨h1,h2⟩ := abs_le.mp he
    rw [max_eq_left (show 0 ≤ d+r*t by linarith only [h1]),max_eq_left (sub_nonneg.mpr h2)]
    exact ⟨by ring,by ring⟩
  · intro h0 ht
    have hp := mul_pos hr ht
    rw [h0,max_eq_left (show 0 ≤ 0+r*t by linarith only [hp]),
      max_eq_right (show 0-r*t ≤ 0 by linarith only [hp])]
    exact ⟨by ring,by ring,by linarith only [mul_pos hk hp]⟩

theorem units : Statement_units := by
  intro m J x y u v a b Fx Fy
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem residual : Statement_residual := by
  intro k x a r u b hk hr hu
  have hp : 0 < 2*k := by linarith only [hk]
  have he : u-b = r^2/(2*k) := by
    rw [eq_div_iff hp.ne',hr,hu]
    ring
  refine ⟨he,by linarith only [he,div_nonneg (sq_nonneg r) hp.le],?_⟩
  constructor
  · intro h
    by_contra hn
    linarith only [h,he,div_pos (sq_pos_of_ne_zero hn) hp]
  · intro h
    rw [h] at he
    have hz : (0 : ℚ)^2/(2*k) = 0 := by rw [div_eq_iff hp.ne']; ring
    linarith only [hz,he]

theorem «refine» : Statement_refine := by
  intro h C u a x y r s _ _ hx hy hr hs
  obtain ⟨r1,r2⟩ := abs_le.mp hr
  obtain ⟨s1,s2⟩ := abs_le.mp hs
  have he : (4*y-x)/3-u = (4*s-r)/3 := by rw [hx,hy]; ring
  refine ⟨he,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [he,s1,r2]
  · linarith only [he,s2,r1]

end
end LeapLib.Source.beams464
