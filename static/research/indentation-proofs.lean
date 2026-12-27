import LeapLib.Research.Source.Generated.hertz459

namespace LeapLib.Source.hertz459
noncomputable section

theorem effective : Statement_effective := by
  intro E v M he hl hu hm
  have hd : 0 < 1-v^2 := by
    linarith only [mul_pos (show 0 < 1+v by linarith only [hl]) (show 0 < 1-v by linarith only [hu])]
  have hp : 0 < M := by rw [(eq_div_iff hd.ne').2 hm]; exact div_pos he hd
  refine ⟨hp, by linarith only [hm,mul_nonneg hp.le (sq_nonneg v)],?_,?_⟩
  · intro hv
    have hs : 0 < 1/2+v := by linarith only [hv]
    linarith only [hm,mul_pos hp (mul_pos (sub_pos.mpr hu) hs)]
  · intro hv
    have hs : 0 < 1/2-v := by linarith only [hu]
    linarith only [hm,mul_pos hp (mul_pos (sub_pos.mpr hv) hs)]

theorem scales : Statement_scales := by
  intro R M d a F x y hr hm hd ha ha2 hf hx hy
  have hF : 0 ≤ F := by linarith only [hf,mul_nonneg (mul_nonneg hm.le ha) hd]
  have h1 : 0 ≤ x := by rw [(eq_div_iff hr.ne').2 hx]; exact div_nonneg hd hr.le
  have h2 := mul_pos hm (pow_pos hr 2)
  have h3 : 0 ≤ y := by rw [(eq_div_iff h2.ne').2 hy]; exact div_nonneg hF h2.le
  refine ⟨h1,h3,?_⟩
  rw [← hx] at ha2 hf
  rw [← hy] at hf
  apply mul_right_cancel₀ (pow_pos h2 2).ne'
  linarith only [congrArg (fun t : ℚ => t^2) hf,congrArg (fun t : ℚ => t*M^2*x^2*R^2) ha2]

theorem radius : Statement_radius := by
  intro R M d a F hr hm hf ha ha2 hF
  have eqn : 3*F*R = 4*M*a^3 := by
    linarith only [congrArg (fun r : ℚ => r*R) hF,congrArg (fun r : ℚ => M*a*r) ha2]
  have hp : 0 < a := by
    by_contra hn
    have he := le_antisymm (le_of_not_gt hn) ha
    rw [he] at eqn
    linarith only [eqn,mul_pos hf hr]
  refine ⟨eqn,hp,?_⟩
  intro b hb h
  have hs : 0 < a^2+a*b+b^2 := by
    linarith only [pow_pos hp 2,mul_nonneg ha hb,sq_nonneg b]
  apply mul_right_cancel₀ (mul_pos hm hs).ne'
  linarith only [eqn,h]

theorem depth : Statement_depth := by
  intro R M d a b F G p q _ hm hd ha hb ha2 hb2 hf hg hp hq
  have h1 : b = 2*a := by
    apply mul_right_cancel₀ (show 0 < b+2*a by linarith only [ha,hb]).ne'
    linarith only [ha2,hb2]
  rw [h1] at hg hq
  have h2 : G = 8*F := by linarith only [hf,hg]
  refine ⟨h1,h2,?_,?_⟩
  · apply mul_right_cancel₀ (pow_pos ha 2).ne'
    linarith only [hp,hq,h2]
  · linarith only [h2,hf,mul_pos (mul_pos hm ha) hd]

theorem pressure : Statement_pressure := by
  intro A F p t ha hf he ht h
  have hp : 0 < p := by
    by_contra hn
    linarith only [he,hf,mul_le_mul_of_nonneg_left (le_of_not_gt hn) ha.le]
  have h1 : t = 5/13 := by
    apply mul_right_cancel₀ (show 0 < t+5/13 by linarith only [ht]).ne'
    linarith only [h]
  refine ⟨?_,hp,h1,by linarith only [h1]⟩
  rw [div_eq_div_iff ha.ne' (show (3 : ℚ) ≠ 0 by norm_num)]
  linarith only [he]

theorem «ring» : Statement_ring := by
  intro x t hx hx1 ht h
  have h1 : 0 < t := by
    by_contra hn
    have hz := le_antisymm (le_of_not_gt hn) ht
    rw [hz] at h
    linarith only [h,mul_pos (sub_pos.mpr hx1) (show 0 < 1+x by linarith only [hx])]
  have h2 : t < 1 := by
    by_contra hn
    linarith only [h,pow_pos hx 2,mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
      (show 0 ≤ t+1 by linarith only [ht])]
  refine ⟨pow_pos h1 3,?_,?_⟩
  · linarith only [h,mul_pos (pow_pos h1 2) (sub_pos.mpr h2)]
  · intro hz
    rw [hz] at h ⊢
    have he : t = 4/5 := by
      apply mul_right_cancel₀ (show 0 < t+4/5 by linarith only [ht]).ne'
      linarith only [h]
    rw [he]
    norm_num

theorem limitload : Statement_limitload := by
  intro M N R p a F G hm hmn hr hp ha hf hg
  have hn := lt_trans hm hmn
  have h1 : 6*M^2*F = R^2*p^3 := by
    apply mul_right_cancel₀ hr.ne'
    linarith only [congrArg (fun t : ℚ => t^3) ha,congrArg (fun t : ℚ => M^2*t) hf]
  have h2 : 0 < G := by
    by_contra h
    linarith only [hg,mul_pos (pow_pos hr 2) (pow_pos hp 3),
      mul_le_mul_of_nonneg_left (le_of_not_gt h) (sq_nonneg N)]
  have h3 : G < F := by
    by_contra h
    linarith only [h1,hg,mul_le_mul_of_nonneg_left (le_of_not_gt h) (sq_nonneg M),
      mul_pos h2 (mul_pos (sub_pos.mpr hmn) (add_pos hn hm))]
  refine ⟨h1,h2,h3,?_⟩
  rw [div_eq_div_iff (lt_trans h2 h3).ne' (pow_pos hn 2).ne']
  linarith only [h1,hg]

theorem stiffness : Statement_stiffness := by
  intro M a d F t hm ha hd hf ht
  have hp : 0 < F := by linarith only [hf,mul_pos (mul_pos hm ha) hd]
  have hs := div_pos hp hd
  refine ⟨?_,hs,?_⟩
  · apply mul_right_cancel₀ hd.ne'
    linarith only [ht,hf]
  · have he : F/d*d = F := (eq_div_iff hd.ne').1 rfl
    rw [div_eq_div_iff hs.ne' (show (2 : ℚ) ≠ 0 by norm_num)]
    apply mul_right_cancel₀ hd.ne'
    linarith only [ht,he]

theorem chord : Statement_chord := by
  intro M a b k hm ha hab h
  have hb := lt_of_le_of_lt ha hab
  have hs : 0 < a+b := by linarith only [ha,hb]
  have he : 3*k*(a+b) = 4*M*(a^2+a*b+b^2) := by
    apply mul_right_cancel₀ (sub_pos.mpr hab).ne'
    linarith only [h]
  refine ⟨he,?_,?_⟩
  · by_contra hn
    have hp : 0 < 2*b+a := by linarith only [hb,ha]
    linarith only [he,mul_le_mul_of_nonneg_right (le_of_not_gt hn) hs.le,
      mul_pos (mul_pos hm (sub_pos.mpr hab)) hp]
  · by_contra hn
    have hp : 0 < b+2*a := by linarith only [hb,ha]
    linarith only [he,mul_le_mul_of_nonneg_right (le_of_not_gt hn) hs.le,
      mul_pos (mul_pos hm (sub_pos.mpr hab)) hp]

theorem spring : Statement_spring := by
  intro M R a b d t F G hm hr ha hb ha2 hb2 hf hg
  have eqn : 3*R*(F-G-2*M*b*(d-t)) = 2*M*(a-b)^2*(2*a+b) := by
    linarith only [hf,hg,congrArg (fun r : ℚ => r*M*b) ha2,congrArg (fun r : ℚ => r*M*b) hb2]
  have hp : 0 < 2*a+b := by linarith only [ha,hb]
  have hq := mul_pos hm hp
  refine ⟨eqn,?_,?_⟩
  · by_contra hn
    linarith only [eqn,mul_nonneg hq.le (sq_nonneg (a-b)),
      mul_lt_mul_of_pos_left (lt_of_not_ge hn) hr]
  · constructor
    · intro he
      by_contra hn
      linarith only [eqn,congrArg (fun r : ℚ => r*R) he,
        mul_pos hq (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
    · intro he
      rw [he] at eqn
      apply mul_right_cancel₀ hr.ne'
      linarith only [eqn]

theorem work : Statement_work := by
  intro F d u v hf hd hu hv
  have hp := mul_pos hf hd
  have hpos : 0 < v := by linarith only [hv,hp]
  refine ⟨by linarith only [hu,hp],by linarith only [hu,hv,hp],?_,by linarith only [hu,hv]⟩
  rw [div_eq_iff hpos.ne']
  linarith only [hu,hv]

theorem release : Statement_release := by
  intro x y f g
  refine ⟨by ring,?_⟩
  intro steps
  induction steps with
  | nil => simp only [List.foldr,add_zero]
  | cons z zs ih =>
    simp only [List.foldr]
    linarith only [ih]

theorem impact : Statement_impact := by
  intro K v w d D q hk _ hd hD hq h1 h2 hw
  let x := q^4*d
  have hx : 0 < x := mul_pos (pow_pos hq 4) hd
  have h : D^5 = x^5 := by
    apply mul_left_cancel₀ hk.ne'
    rw [h2,hw]
    dsimp [x]
    linarith only [congrArg (fun r : ℚ => q^20*r) h1]
  have hpos : 0 < D^4+D^3*x+D^2*x^2+D*x^3+x^4 := by
    exact add_pos (add_pos (add_pos (add_pos (pow_pos hD 4) (mul_pos (pow_pos hD 3) hx))
      (mul_pos (pow_pos hD 2) (pow_pos hx 2))) (mul_pos hD (pow_pos hx 3))) (pow_pos hx 4)
  have he : D = x := by
    apply mul_right_cancel₀ hpos.ne'
    linarith only [h]
  exact ⟨he,(div_eq_iff hd.ne').2 he⟩

theorem radii : Statement_radii := by
  intro R a h d hr hh hl h1 h2
  have h3 : h < d := by
    by_contra hn
    linarith only [h1,h2,mul_pos hh (sub_pos.mpr hl),mul_le_mul_of_nonneg_left (le_of_not_gt hn) hr.le]
  have h4 : d < 2*h := by
    by_contra hn
    linarith only [h1,h2,pow_pos hh 2,mul_le_mul_of_nonneg_left (le_of_not_gt hn) hr.le]
  have he : h-d/2 = h^2/(2*R) :=
    (eq_div_iff (show 0 < 2*R by linarith only [hr]).ne').2 (by linarith only [h1,h2])
  refine ⟨h3,h4,he,?_,?_⟩
  · apply (div_lt_iff₀ (show 0 < 8*R by linarith only [hr])).2
    linarith only [h1,h2,mul_pos (sub_pos.mpr h4) (show 0 < 2*h+d by linarith only [hh,h3])]
  · apply (lt_div_iff₀ (show 0 < 2*R by linarith only [hr])).2
    linarith only [h1,h2,mul_pos (sub_pos.mpr h3) (show 0 < d+h by linarith only [hh,h3])]

theorem pair : Statement_pair := by
  intro M N P A hm hn ha h
  have hs := add_pos hm hn
  have he := (eq_div_iff hs.ne').2 h
  have h1 : P < M := by rw [he,div_lt_iff₀ hs]; linarith only [pow_pos hm 2]
  have h2 : P < N := by rw [he,div_lt_iff₀ hs]; linarith only [pow_pos hn 2]
  exact ⟨he,by rw [he]; exact div_pos (mul_pos hm hn) hs,h1,h2,mul_lt_mul_of_pos_left h2 ha⟩

theorem recover : Statement_recover := by
  intro M N R S d F G hm hn hr _ hd hf hg h1 h2
  have he : F = G ↔ M^2*R = N^2*S := by
    constructor
    · intro h
      rw [h] at h1
      apply mul_right_cancel₀ (pow_pos hd 3).ne'
      linarith only [h1,h2]
    · intro h
      apply mul_right_cancel₀ (add_pos hf hg).ne'
      linarith only [h1,h2,congrArg (fun t : ℚ => t*d^3) h]
  refine ⟨he,?_,?_⟩
  · intro hs h
    apply he.mpr
    rw [hs,h]
    ring
  · intro h hz
    have h3 := mul_right_cancel₀ hd.ne' hz
    refine ⟨h3,?_⟩
    have h4 := he.mp h
    rw [← h3] at h4
    apply mul_right_cancel₀ (mul_pos hr (add_pos hm hn)).ne'
    linarith only [h4]

theorem offset : Statement_offset := by
  intro d D M N hd hD hm hn h
  have mon (a b u v : ℚ) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
      (he : u^2*a^3 = v^2*b^3) (hab : a < b) : v < u := by
    by_contra hh
    have h1 : 0 < b^3-a^3 := by
      have ht := add_pos (add_pos (pow_pos ha 2) (mul_pos ha hb)) (pow_pos hb 2)
      linarith only [mul_pos (sub_pos.mpr hab) ht]
    have h2 : 0 ≤ v^2-u^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt hh)) (add_pos hv hu).le]
    linarith only [he,mul_pos (pow_pos hv 2) h1,mul_nonneg h2 (pow_pos ha 3).le]
  refine ⟨mon D d N M hD hd hn hm h,mon d D M N hd hD hm hn h.symm,?_⟩
  intro he
  rw [he] at h
  have hp : 0 < N+27*M/8 := by linarith only [hn,hm]
  apply mul_right_cancel₀ (mul_pos hp (pow_pos hd 3)).ne'
  linarith only [h]

theorem interval : Statement_interval := by
  intro R f F g b a c hr hf hfF hFg hb hba hac
  have ha := lt_of_lt_of_le hb hba
  have hF := lt_of_lt_of_le hf hfF
  have hlow : 0 < 3*f*R/4 := by linarith only [mul_pos hf hr]
  have hmid : 0 < 3*F*R/4 := by linarith only [mul_pos hF hr]
  have cube (x y : ℚ) (hx : 0 < x) (hxy : x ≤ y) : x^3 ≤ y^3 := by
    have hp := lt_of_lt_of_le hx hxy
    have hpos := add_pos (add_pos (pow_pos hx 2) (mul_pos hx hp)) (pow_pos hp 2)
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) hpos.le]
  constructor
  · calc
      (3*f*R/4)/c^3 ≤ (3*f*R/4)/a^3 :=
        div_le_div_of_nonneg_left hlow.le (pow_pos ha 3) (cube a c ha hac)
      _ ≤ (3*F*R/4)/a^3 := div_le_div_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_right hfF hr.le]) (pow_pos ha 3).le
  · calc
      (3*F*R/4)/a^3 ≤ (3*F*R/4)/b^3 :=
        div_le_div_of_nonneg_left hmid.le (pow_pos hb 3) (cube b a hb hba)
      _ ≤ (3*g*R/4)/b^3 := div_le_div_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_right hFg hr.le]) (pow_pos hb 3).le

theorem mesh : Statement_mesh := by
  intro z t hz ht h
  have h1 : t < 1 := by
    have h2 : max (1-z) 0 < 1 := by
      by_cases h0 : z ≤ 1
      · rw [max_eq_left (sub_nonneg.mpr h0)]
        linarith only [hz]
      · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge h0).le)]
        norm_num
    by_contra hn
    linarith only [h,h2,mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
      (show 0 ≤ t+1 by linarith only [ht])]
  refine ⟨h1,?_,?_,?_⟩
  · constructor
    · intro h0
      rw [h0] at h
      linarith only [h,le_max_left (1-z) 0]
    · intro h0
      rw [max_eq_right (sub_nonpos.mpr h0)] at h
      by_contra hn
      linarith only [h,sq_pos_of_ne_zero hn]
  · intro hl
    rw [max_eq_left (sub_nonneg.mpr hl)] at h
    exact ⟨by linarith only [h],by linarith only [h,sq_nonneg (1-t)],
      by linarith only [h,mul_nonneg ht (sub_pos.mpr h1).le]⟩
  · intro he
    rw [he,max_eq_left (show (0 : ℚ) ≤ 1-8/9 by norm_num)] at h
    apply mul_right_cancel₀ (show 0 < t+1/3 by linarith only [ht]).ne'
    linarith only [h]

theorem penalty : Statement_penalty := by
  intro k H K e hk hh _ _ h
  have hs := add_pos hk hh
  have he := (eq_div_iff hs.ne').2 h
  have hp : 0 < K := by rw [he]; exact div_pos (mul_pos hk hh) hs
  have hl : K < H := by rw [he,div_lt_iff₀ hs]; linarith only [pow_pos hh 2]
  have hr : (H-K)/H = H/(k+H) := by
    rw [div_eq_div_iff hh.ne' hs.ne']
    linarith only [h]
  refine ⟨he,hp,hl,hr,?_⟩
  rw [hr,div_lt_iff₀ hs]
  constructor <;> intro h1 <;> linarith only [h1]

theorem compatibility : Statement_compatibility := by
  intro k l a b x y F G hk hl hxy hf hg
  have mono (t : ℚ) : max (x-t) 0 ≤ max (y-t) 0 := by
    exact max_le (le_trans (by linarith only [hxy]) (le_max_left _ _)) (le_max_right _ _)
  have hp : 0 ≤ F := by
    rw [hf]
    exact add_nonneg (mul_nonneg hk (le_max_right _ _)) (mul_nonneg hl (le_max_right _ _))
  have hm : F ≤ G := by
    rw [hf,hg]
    exact add_le_add (mul_le_mul_of_nonneg_left (mono a) hk) (mul_le_mul_of_nonneg_left (mono b) hl)
  refine ⟨hp,hm,?_,?_⟩
  · linarith only [mul_nonneg (add_nonneg hp (le_trans hp hm)) (sub_nonneg.mpr hxy)]
  · intro ha hb
    have hz : G = 0 := by
      rw [hg,max_eq_right (sub_nonpos.mpr ha),max_eq_right (sub_nonpos.mpr hb)]
      ring
    exact ⟨by linarith only [hp,hm,hz],hz⟩

theorem residue : Statement_residue := by
  intro z a b ha hb
  constructor
  · constructor
    · rintro ⟨e,f,he,hf,h⟩
      obtain ⟨e1,e2⟩ := abs_le.mp he
      obtain ⟨f1,f2⟩ := abs_le.mp hf
      exact abs_le.mpr ⟨by linarith only [e1,f1,h],by linarith only [e2,f2,h]⟩
    · intro h
      obtain ⟨hl,hu⟩ := abs_le.mp h
      by_cases h1 : a < z
      · exact ⟨a,z-a,(abs_of_nonneg ha).le,abs_le.mpr
          ⟨by linarith only [hb,h1],by linarith only [hu]⟩,by ring⟩
      by_cases h2 : z < -a
      · exact ⟨-a,z+a,((abs_neg a).trans (abs_of_nonneg ha)).le,abs_le.mpr
          ⟨by linarith only [hl],by linarith only [hb,h2]⟩,by ring⟩
      exact ⟨z,0,abs_le.mpr ⟨le_of_not_gt h2,le_of_not_gt h1⟩,by rw [abs_zero]; exact hb,
        by ring⟩
  · intro h e f he hf hh hz
    linarith only [hh,hz,(abs_le.mp he).2,(abs_le.mp hf).2]

theorem tilt : Statement_tilt := by
  intro A B C e r x y z _ hx hy hz
  rw [hx,hy,hz]
  exact ⟨by ring,by ring,by intro h; rw [h]; ring⟩

theorem replicates : Statement_replicates := by
  intro a b q _
  refine ⟨by linarith only [le_abs_self (q-a),neg_le_abs (q-b)],?_⟩
  constructor
  · intro he
    exact ⟨by linarith only [he,neg_le_abs (q-a),neg_le_abs (q-b)],
      by linarith only [he,le_abs_self (q-a),le_abs_self (q-b)]⟩
  · rintro ⟨h1,h2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonpos (sub_nonpos.mpr h2)]
    ring

end
end LeapLib.Source.hertz459
