import LeapLib.Research.Source.Generated.soil585

namespace LeapLib.Source.soil585
noncomputable section

theorem effective : Statement_effective := by
  intro r s x t hr h hs ht
  have hp := sub_pos.mpr h
  have hinv : x = (t-r)/(s-r) := (eq_div_iff hp.ne').2 (by linarith only [ht])
  have forward : 0 ≤ x → x ≤ 1 → r ≤ t ∧ t ≤ s := by
    intro a b
    exact ⟨by linarith only [ht,mul_nonneg hp.le a],
           by linarith only [ht,mul_le_mul_of_nonneg_left b hp.le]⟩
  refine ⟨hinv,⟨fun hx => forward hx.1 hx.2,?_⟩,?_,?_,?_,?_⟩
  · rintro ⟨a,b⟩
    rw [hinv]
    refine ⟨div_nonneg (sub_nonneg.mpr a) hp.le,?_⟩
    rw [div_le_iff₀ hp]
    linarith only [b]
  · intro a b
    obtain ⟨hl,hu⟩ := forward a b
    exact ⟨le_trans hr hl,le_trans hu hs⟩
  · constructor
    · intro h1
      rw [hinv,h1,sub_self,zero_div]
    · intro h1
      rw [ht,h1]
      ring
  · constructor
    · intro h1
      rw [hinv,h1,div_self hp.ne']
    · intro h1
      rw [ht,h1]
      ring
  · intro y
    ring

theorem span : Statement_span := by
  intro r s x y h
  have hp := sub_pos.mpr h
  have he : |(r+(s-r)*x)-(r+(s-r)*y)| = (s-r) * |x-y| := by
    rw [show (r+(s-r)*x)-(r+(s-r)*y) = (s-r)*(x-y) by ring,abs_mul,abs_of_pos hp]
  refine ⟨he,?_,by norm_num⟩
  rw [he]
  exact (eq_div_iff hp.ne').2 (mul_comm _ _)

theorem mixing : Statement_mixing := by
  intro u v r s a b x y hu hv hr ha hx hX hy hY
  let R := u*r+v*a
  let B := u*s+v*b
  let W := u*(r+(s-r)*x)+v*(a+(b-a)*y)
  let z := (W-R)/(B-R)
  let A := u*(s-r)
  let C := v*(b-a)
  have hp : 0 < A := mul_pos hu (sub_pos.mpr hr)
  have hq : 0 < C := mul_pos hv (sub_pos.mpr ha)
  have hd : B-R = A+C := by
    dsimp only [B,R,A,C]
    ring
  have hw : W-R = A*x+C*y := by
    dsimp only [W,R,A,C]
    ring
  have pos : 0 < B-R := by linarith only [hp,hq,hd]
  have hl : R ≤ W := by
    linarith only [hw,mul_nonneg hp.le hx,mul_nonneg hq.le hy]
  have hh : W ≤ B := by
    linarith only [hw,hd,mul_le_mul_of_nonneg_left hX hp.le,mul_le_mul_of_nonneg_left hY hq.le]
  have hz : z*(B-R) = W-R := (eq_div_iff pos.ne').1 rfl
  have he : z = (A*x+C*y)/(A+C) := by
    dsimp only [z]
    rw [hw,hd]
  refine ⟨sub_pos.mp pos,hl,hh,div_nonneg (sub_nonneg.mpr hl) pos.le,?_,?_,he,?_⟩
  · change (W-R)/(B-R) ≤ 1
    rw [div_le_iff₀ pos]
    linarith only [hh]
  · change W/(u+v) = (R+(B-R)*z)/(u+v)
    rw [show R+(B-R)*z = W by linarith only [hz]]
  · change z = x ↔ x = y
    rw [he,div_eq_iff (add_pos hp hq).ne']
    constructor
    · intro h
      exact mul_left_cancel₀ hq.ne' (by linarith only [h])
    · intro h
      rw [h]
      ring

theorem shift : Statement_shift := by
  intro r s x a b d hx hu ha hb
  let T := r+(s-r)*x
  let U := (r+a)+((s+b)-(r+a))*x
  have he : U-T = (1-x)*a+x*b := by
    dsimp only [T,U]
    ring
  have hd := le_trans (abs_nonneg a) ha
  obtain ⟨ha0,ha1⟩ := abs_le.mp ha
  obtain ⟨hb0,hb1⟩ := abs_le.mp hb
  have hp := sub_nonneg.mpr hu
  refine ⟨hd,he,?_,?_⟩
  · change |U-T| ≤ d
    apply abs_le.mpr
    constructor
    · linarith only [he,mul_le_mul_of_nonneg_left ha0 hp,mul_le_mul_of_nonneg_left hb0 hx]
    · linarith only [he,mul_le_mul_of_nonneg_left ha1 hp,mul_le_mul_of_nonneg_left hb1 hx]
  · intro h1 h2
    change |U-T| = d
    rw [h1,h2] at he
    rw [show U-T = d by linarith only [he],abs_of_nonneg hd]

theorem units : Statement_units := by
  intro h b a k hh hb ha hk
  have hc : a/k*k = a := (eq_div_iff hk.ne').1 rfl
  refine ⟨mul_nonneg hk.le hh,mul_pos hk hb,div_pos ha hk,?_,?_,?_,by norm_num⟩
  · constructor
    · intro hx
      by_contra bad
      linarith only [hx,mul_lt_mul_of_pos_left (lt_of_not_ge bad) hk]
    · intro hx
      exact mul_le_mul_of_nonneg_left hx hk.le
  · linarith only [congrArg (fun z : ℚ => z*h) hc]
  · intro h1
    exact (div_eq_div_iff (mul_pos hk h1).ne' h1.ne').2 (by ring)

theorem entry : Statement_entry := by
  intro b h S hb hh wet dry
  refine ⟨div_nonneg hh hb.le,?_⟩
  by_cases low : h ≤ b
  · have he := wet low
    rw [he]
    refine ⟨by norm_num,le_rfl,⟨fun _ => low,fun _ => rfl⟩,?_,?_,?_⟩
    · linarith only [abs_nonneg (h-b)]
    · intro _
      rw [sub_self,zero_div]
    · intro h1
      exact False.elim ((not_lt_of_ge low) h1)
  · have high := lt_of_not_ge low
    have hp := lt_trans hb high
    obtain ⟨hs,he⟩ := dry high.le
    have h1 : S < 1 := by
      by_contra bad
      have ha : 0 ≤ (S-1)*(S+1) :=
        mul_nonneg (sub_nonneg.mpr (le_of_not_gt bad)) (by linarith only [hs])
      linarith only [he,high,mul_nonneg hp.le ha]
    have hd := sub_pos.mpr high
    have hq := mul_pos hp (show 0 < 1+S by linarith only [hs])
    have heq : (S-1)/(h-b) = -1/(h*(1+S)) := by
      apply (div_eq_div_iff hd.ne' hq.ne').2
      linarith only [he]
    refine ⟨hs,h1.le,⟨fun h2 => False.elim (h1.ne h2),wet⟩,?_,?_,?_⟩
    · have hx : b ≤ h*(1+S) := by linarith only [high,mul_pos hp hs]
      linarith only [he,le_abs_self (h-b),mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h1.le)]
    · intro h2
      exact False.elim ((not_lt_of_ge high.le) h2)
    · intro _
      refine ⟨heq,?_⟩
      rw [div_lt_iff₀ hd]
      linarith only [h1]

theorem bcdecay : Statement_bcdecay := by
  intro b h k S T hb hh hk hs ht he hf
  have hp := lt_of_lt_of_le hb hh
  have hq := lt_of_lt_of_le hb hk
  have hd : h*(S-T)*(S+T) = (k-h)*T^2 := by linarith only [he,hf]
  have hu := mul_pos hp (add_pos hs ht)
  have hv := pow_pos ht 2
  refine ⟨(eq_div_iff hp.ne').2 (by linarith only [he]),
          (eq_div_iff hq.ne').2 (by linarith only [hf]),hd,?_,?_⟩
  · constructor
    · intro h1
      by_contra bad
      linarith only [hd,mul_pos hu (sub_pos.mpr h1),mul_nonneg (sub_nonneg.mpr (le_of_not_gt bad)) hv.le]
    · intro h1
      by_contra bad
      linarith only [hd,mul_pos (sub_pos.mpr h1) hv,mul_nonneg hu.le (sub_nonneg.mpr (le_of_not_gt bad))]
  · constructor
    · intro h1
      rw [h1] at he
      exact mul_right_cancel₀ hv.ne' (he.trans hf.symm)
    · intro h1
      rw [h1] at he
      have hh' := mul_left_cancel₀ hq.ne' (he.trans hf.symm)
      exact mul_right_cancel₀ (add_pos hs ht).ne' (by linarith only [hh'])

theorem halving : Statement_halving := by
  intro b h k S T hb hs ht he hf
  let H := max b h
  let K := max b k
  have hp : 0 < H := lt_of_lt_of_le hb (le_max_left _ _)
  change H*S^2 = b at he
  change K*T^2 = b at hf
  have eq : T = S/2 ↔ k = 4*H := by
    constructor
    · intro hx
      rw [hx] at hf
      have h1 : K = 4*H :=
        mul_right_cancel₀ (pow_pos hs 2).ne' (by linarith only [he,hf])
      have hh : b ≤ H := le_max_left _ _
      have hk : b < k := by
        by_contra bad
        have h2 : K = b := max_eq_left (le_of_not_gt bad)
        linarith only [hb,hh,h1,h2]
      exact (max_eq_right hk.le).symm.trans h1
    · intro hx
      have hh : b ≤ H := le_max_left _ _
      have hk : b ≤ k := by linarith only [hx,hp,hh]
      have h1 : K = 4*H := (max_eq_right hk).trans hx
      rw [h1] at hf
      have hh' : 4*T^2 = S^2 := mul_left_cancel₀ hp.ne' (by linarith only [he,hf])
      exact mul_right_cancel₀ (show 0 < T+S/2 by linarith only [hs,ht]).ne' (by linarith only [hh'])
  refine ⟨eq,?_,?_⟩
  · intro h1
    have hh : H = b := max_eq_left h1
    rw [eq,hh]
  · intro h1
    have hh : H = h := max_eq_right h1
    rw [eq,hh]

theorem drain : Statement_drain := by
  intro V r s x y z hv hr hz hy hx hu
  have hp := mul_pos hv (sub_pos.mpr hr)
  have hh : x-z ≤ 1 := by linarith only [hz,hu]
  dsimp only
  refine ⟨?_,?_,by ring,by ring,?_⟩
  · linarith only [mul_nonneg hp.le (sub_nonneg.mpr hx)]
  · linarith only [mul_nonneg hp.le (sub_nonneg.mpr hy)]
  · linarith only [mul_le_mul_of_nonneg_left hh hp.le]

theorem squaring : Statement_squaring := by
  intro x S he
  have hp : 0 < 1+x^2 := by linarith only [sq_nonneg x]
  have hs : 0 < S^2 := by
    by_contra bad
    linarith only [he,mul_nonneg (show 0 ≤ -S^2 by linarith only [le_of_not_gt bad]) hp.le]
  have hh : S^2 ≤ 1 := by linarith only [he,mul_nonneg hs.le (sq_nonneg x)]
  refine ⟨hs,hh,by linarith only [he],?_,by norm_num⟩
  intro h
  constructor
  · by_contra bad
    linarith only [hh,mul_pos (sub_pos.mpr (lt_of_not_ge bad)) (show 0 < S+1 by linarith only [h])]
  · intro T ht hf
    have hd := mul_right_cancel₀ hp.ne' (hf.trans he.symm)
    exact mul_right_cancel₀ (add_pos ht h).ne' (by linarith only [hd])

theorem vgorder : Statement_vgorder := by
  intro a h k S T ha hh hk hs ht he hf
  have hp : 0 < 1+(a*h)^2 := by linarith only [sq_nonneg (a*h)]
  have hd : (1+(a*h)^2)*(S-T)*(S+T) = a^2*(k-h)*(k+h)*T^2 := by
    linarith only [he,hf]
  have hq := mul_pos (mul_pos (mul_pos (pow_pos ha 2) (sub_pos.mpr hk))
    (show 0 < k+h by linarith only [hh,hk])) (pow_pos ht 2)
  refine ⟨hd,?_,?_⟩
  · by_contra bad
    have hu := mul_nonneg (mul_pos hp (add_pos hs ht)).le (sub_nonneg.mpr (le_of_not_gt bad))
    linarith only [hu,hd,hq]
  · have hu : S^2 ≤ 1 := by linarith only [he,mul_nonneg (sq_nonneg S) (sq_nonneg (a*h))]
    by_contra bad
    linarith only [hu,mul_pos (sub_pos.mpr (lt_of_not_ge bad)) (show 0 < S+1 by linarith only [hs])]

theorem inversion : Statement_inversion := by
  intro h S a hh hs hu ha he
  have hd := mul_pos (pow_pos hh 2) (pow_pos hs 2)
  refine ⟨?_,(eq_div_iff hd.ne').2 (by linarith only [he]),?_,?_⟩
  · linarith only [mul_pos (sub_pos.mpr hu) (show 0 < 1+S by linarith only [hs])]
  · intro c hc hf
    have heq : c^2 = a^2 := mul_right_cancel₀ hd.ne' (by linarith only [he,hf])
    exact mul_right_cancel₀ (add_pos hc ha).ne' (by linarith only [heq])
  · intro c
    ring

theorem transfer : Statement_transfer := by
  intro h k S T a hh hs
  let X := h^2*S^2
  let Y := k^2*T^2
  let P := S^2*(1+(a*h)^2)-1
  let Q := T^2*(1+(a*k)^2)-1
  let D := Y*(1-S^2)-X*(1-T^2)
  have hx : 0 < X := mul_pos (pow_pos hh 2) (pow_pos hs 2)
  have hy : 0 ≤ Y := mul_nonneg (sq_nonneg k) (sq_nonneg T)
  have he : X*Q-Y*P = D := by
    dsimp only [D,P,Q,X,Y]
    ring
  refine ⟨he,?_,?_⟩
  · change P = 0 → (Q = 0 ↔ D = 0)
    intro hp
    rw [hp,mul_zero,sub_zero] at he
    constructor
    · intro hq
      rw [← he,hq,mul_zero]
    · intro hd
      exact (mul_eq_zero.mp (he.trans hd)).resolve_left hx.ne'
  · intro d hp hq
    change |P| ≤ d at hp
    change |Q| ≤ d at hq
    change |D| ≤ (X+Y)*d
    obtain ⟨p0,p1⟩ := abs_le.mp hp
    obtain ⟨q0,q1⟩ := abs_le.mp hq
    apply abs_le.mpr
    constructor
    · linarith only [he,mul_le_mul_of_nonneg_left q0 hx.le,mul_le_mul_of_nonneg_left p1 hy]
    · linarith only [he,mul_le_mul_of_nonneg_left q1 hx.le,mul_le_mul_of_nonneg_left p0 hy]

theorem singular : Statement_singular := by
  intro S T hs h ht
  let X := (1-S^2)/S^2
  let Y := (1-T^2)/T^2
  have hp := pow_pos hs 2
  have hh := lt_trans hs h
  have hq := pow_pos hh 2
  have hu : 0 < 1-S^2 := by
    linarith only [mul_pos (sub_pos.mpr (lt_of_lt_of_le h ht)) (show 0 < 1+S by linarith only [hs])]
  have hv : 0 ≤ 1-T^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1+T by linarith only [hh])]
  have hx : 0 < X := div_pos hu hp
  have he : X*S^2 = 1-S^2 := (eq_div_iff hp.ne').1 rfl
  have hf : Y*T^2 = 1-T^2 := (eq_div_iff hq.ne').1 rfl
  have hd : (X-Y)*(S^2*T^2) = (T-S)*(T+S) := by
    linarith only [congrArg (fun z : ℚ => z*T^2) he,congrArg (fun z : ℚ => z*S^2) hf]
  refine ⟨hx,div_nonneg hv hq.le,(eq_div_iff (mul_pos hp hq).ne').2 hd,?_,?_,?_⟩
  · have hr : 0 < X-Y := by
      rw [(eq_div_iff (mul_pos hp hq).ne').2 hd]
      exact div_pos (mul_pos (sub_pos.mpr h) (add_pos hh hs)) (mul_pos hp hq)
    exact sub_pos.mp hr
  · change (X-Y)/X = (T-S)*(T+S)/(T^2*(1-S^2))
    apply (div_eq_div_iff hx.ne' (mul_pos hq hu).ne').2
    rw [← he]
    linarith only [congrArg (fun z : ℚ => X*z) hd]
  · intro h1
    change (X-Y)/X = 1
    have hy : Y = 0 := by
      dsimp only [Y]
      rw [h1]
      norm_num
    rw [hy,sub_zero,div_self hx.ne']

theorem drytail : Statement_drytail := by
  intro x S hx hs he
  have hp : 0 < x := by linarith only [hx]
  have hq := mul_pos hp hs
  have hh := pow_pos hs 2
  have hl : x*S < 1 := by
    by_contra bad
    have hr := mul_nonneg (sub_nonneg.mpr (le_of_not_gt bad))
      (show 0 ≤ x*S+1 by linarith only [hq])
    linarith only [hr,he,hh]
  have hd : 0 < 1+x*S := by linarith only [hq]
  have eq : 1-x*S = S^2/(1+x*S) := (eq_div_iff hd.ne').2 (by linarith only [he])
  refine ⟨?_,?_,hq,hl,eq,?_,?_⟩
  · rw [div_le_iff₀ (mul_pos (show (0 : ℚ) < 2 by norm_num) (pow_pos hp 2))]
    have ha : 0 ≤ x^2-1 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+1 by linarith only [hx])]
    linarith only [he,mul_nonneg hh.le ha]
  · rw [lt_div_iff₀ (pow_pos hp 2)]
    linarith only [he,hh]
  · rw [eq,lt_div_iff₀ hd]
    linarith only [mul_lt_mul_of_pos_left hl hh]
  · rw [eq,div_le_iff₀ hd]
    linarith only [mul_pos hh hq]

theorem wetlimit : Statement_wetlimit := by
  intro x S hx hu hs he
  have h2 := pow_pos hs 2
  have h0 := sq_nonneg x
  have hd : 0 < 1+S := by linarith only [hs]
  have hh : S^2 ≤ 1 := by linarith only [he,mul_nonneg h2.le h0]
  have hl : S ≤ 1 := by
    by_contra bad
    linarith only [hh,mul_pos (sub_pos.mpr (lt_of_not_ge bad)) hd]
  have hk : 1/2 ≤ S^2 := by
    have h : 0 ≤ 1-x^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+x by linarith only [hx])]
    linarith only [he,mul_nonneg h2.le h]
  have eq : 1-S = x^2*S^2/(1+S) := (eq_div_iff hd.ne').2 (by linarith only [he])
  refine ⟨eq,?_,?_,?_⟩
  · rw [eq,le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hk h0,mul_le_mul_of_nonneg_left hl h0]
  · rw [eq,div_le_iff₀ hd]
    have h : 2*S^2 ≤ 1+S := by linarith only [hh,mul_le_mul_of_nonneg_left hl hs.le]
    linarith only [mul_le_mul_of_nonneg_left h h0]
  · constructor
    · intro h
      rw [h] at he
      by_contra bad
      linarith only [he,sq_pos_of_ne_zero bad]
    · intro h
      rw [h] at he
      exact mul_right_cancel₀ hd.ne' (by linarith only [he])

theorem midpoint : Statement_midpoint := by
  intro a b h U ha hb hh he
  have hp : 0 < b := by
    rw [hb]
    exact div_pos (by norm_num) ha
  have hd : 0 < 1+(a*h)^2 := by linarith only [sq_nonneg (a*h)]
  have hu : U = 1/(1+(a*h)^2) := (eq_div_iff hd.ne').2 he
  have hc : 0 < 1+a*h := by linarith only [mul_nonneg ha.le hh]
  have hk : b*a = 1 := (eq_div_iff ha.ne').1 hb
  have eq : U = 1/2 ↔ h = b := by
    constructor
    · intro h1
      rw [h1] at he
      have hra : a*h = 1 := mul_right_cancel₀ hc.ne' (by linarith only [he])
      exact mul_right_cancel₀ ha.ne' (by linarith only [hra,hk])
    · intro h1
      rw [h1,show a*b = 1 by linarith only [hk]] at he
      linarith only [he]
  have hpu : 0 < U := by
    rw [hu]
    exact div_pos (by norm_num) hd
  refine ⟨hp,hpu,eq,?_,?_⟩
  · rw [hu,lt_div_iff₀ hd]
    constructor
    · intro h1
      by_contra bad
      have hra : 1 ≤ a*h := by
        linarith only [hk,mul_le_mul_of_nonneg_left (le_of_not_gt bad) ha.le]
      linarith only [h1,mul_nonneg (sub_nonneg.mpr hra) hc.le]
    · intro h1
      have hra : a*h < 1 := by linarith only [hk,mul_lt_mul_of_pos_left h1 ha]
      linarith only [mul_pos (sub_pos.mpr hra) hc]
  · intro h1
    refine ⟨?_,eq.mpr h1⟩
    rw [h1,max_self,div_self hp.ne']

theorem cross : Statement_cross := by
  intro x U V hx he hf
  let A := 1+x^2
  let B := max 1 x
  change U*A = 1 at he
  change V*B = 1 at hf
  have ha : 0 < A := by
    dsimp only [A]
    linarith only [sq_nonneg x]
  have hh : 1 ≤ B := le_max_left _ _
  have hb : 0 < B := by linarith only [hh]
  have hu : U = 1/A := (eq_div_iff ha.ne').2 he
  have hv : V = 1/B := (eq_div_iff hb.ne').2 hf
  have hp : 0 < U := by
    rw [hu]
    exact div_pos (by norm_num) ha
  have hw : V ≤ 1 := by
    rw [hv,div_le_iff₀ hb]
    linarith only [hh]
  have same : x = 0 → U = V := by
    intro h
    have h1 : B = 1 := max_eq_left (by linarith only [h])
    have h2 : A = 1 := by
      dsimp only [A]
      rw [h]
      norm_num
    rw [hu,hv,h1,h2]
  have strict : 0 < x → U < V := by
    intro h
    have hr : B < A := by
      by_cases a : x ≤ 1
      · have h1 : B = 1 := max_eq_left a
        rw [h1]
        dsimp only [A]
        linarith only [pow_pos h 2]
      · have h1 : B = x := max_eq_right (le_of_not_ge a)
        rw [h1]
        dsimp only [A]
        linarith only [sq_nonneg (x-1/2)]
    rw [hv,lt_div_iff₀ hb]
    linarith only [he,mul_lt_mul_of_pos_left hr hp]
  refine ⟨hp,?_,hw,⟨?_,same⟩,⟨?_,strict⟩,?_⟩
  · by_cases h : x = 0
    · exact (same h).le
    · exact (strict (lt_of_le_of_ne hx (Ne.symm h))).le
  · intro h
    by_contra bad
    exact (strict (lt_of_le_of_ne hx (Ne.symm bad))).ne h
  · intro h
    exact lt_of_le_of_ne hx (fun h1 => h.ne (same h1.symm))
  · intro h
    have h1 : B = 1 := max_eq_left h.le
    have h2 : A = 2 := by
      dsimp only [A]
      rw [h]
      norm_num
    rw [h2] at he
    rw [h1] at hf
    exact ⟨by linarith only [he],by linarith only [hf]⟩

theorem sandwich : Statement_sandwich := by
  intro u v d e y hd he
  constructor
  · constructor
    · rintro ⟨x,z,hx,hz,hzy,hyx⟩
      obtain ⟨_,hu⟩ := abs_le.mp hx
      obtain ⟨hv,_⟩ := abs_le.mp hz
      exact ⟨by linarith only [hzy,hv],by linarith only [hyx,hu]⟩
    · rintro ⟨hy,hz⟩
      refine ⟨u+d,v-e,?_,?_,hy,hz⟩
      · rw [show u+d-u = d by ring,abs_of_nonneg hd]
      · rw [show v-e-v = -e by ring,abs_neg,abs_of_nonneg he]
  · intro h
    rintro ⟨a,b⟩
    linarith only [h,a,b]

theorem counter : Statement_counter := by
  intro h b c hb hc hx hy
  rw [max_eq_left hx,max_eq_left hy,div_self hb.ne',div_self hc.ne']
  rw [max_eq_right (by norm_num : (1 : ℚ) ≤ 16),
      max_eq_right (by norm_num : (4 : ℚ) ≤ 16)]
  norm_num

theorem isotone : Statement_isotone := by
  intro u v x y hu h hv hy
  let m := (u+v)/2
  let d := (v-u)/2
  let J := max (|x-u|) (|y-v|)
  have hm : m-u = d := by
    dsimp only [m,d]
    ring
  have hn : m-v = -d := by
    dsimp only [m,d]
    ring
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by norm_num)
  have hx : x-u ≤ J := le_trans (le_abs_self _) (le_max_left _ _)
  have hz : -(y-v) ≤ J := le_trans (neg_le_abs _) (le_max_right _ _)
  have h1 : |m-u| = d := by rw [hm,abs_of_pos hd]
  have h2 : |m-v| = d := by rw [hn,abs_neg,abs_of_pos hd]
  refine ⟨?_,?_,hd,h1,h2,?_,?_⟩
  · change 0 ≤ m
    linarith only [hu,hm,hd]
  · change m ≤ 1
    linarith only [hv,hn,hd]
  · change d ≤ J
    linarith only [hm,hn,hy,hx,hz]
  · change J = d ↔ x = m ∧ y = m
    constructor
    · intro hj
      exact ⟨by linarith only [hm,hn,hy,hx,hz,hj],by linarith only [hm,hn,hy,hx,hz,hj]⟩
    · rintro ⟨he,hf⟩
      dsimp only [J]
      rw [he,hf,h1,h2,max_self]

theorem weight : Statement_weight := by
  intro n m a b hm hn hb ha
  have hp := lt_trans hm hn
  have hh := add_pos hp hm
  refine ⟨div_nonneg (mul_nonneg hm.le (le_trans hb ha.le)) hh.le,
          div_nonneg (mul_nonneg hp.le hb) hh.le,by linarith only [ha],?_,?_⟩
  · rw [div_lt_div_iff₀ hh hh]
    constructor
    · intro h
      by_contra bad
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (le_of_not_gt bad) hh.le)) h
    · intro h
      exact mul_lt_mul_of_pos_right h hh
  · norm_num

theorem boundary : Statement_boundary := by
  intro p H M hh he
  refine ⟨by linarith only [hh,he],?_,?_,by norm_num,by norm_num,by norm_num⟩
  · constructor <;> intro h <;> linarith only [h]
  · rw [he,mul_pow]
    constructor <;> intro h <;> linarith only [h]

theorem separation : Statement_separation := by
  intro p H W
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨⟨_,h⟩,⟨_,k⟩⟩
    linarith only [h,k]
  · intro h k
    exact ⟨fun hf => (not_le_of_gt h) hf.2,fun hd => (not_lt_of_ge k) hd.2⟩
  · intro h k
    exact ⟨fun hf => h hf.1,fun hd => k hd.1⟩
  · intro h
    exact ⟨fun hf => hf.1,fun hh => ⟨hh,h.le⟩⟩
  · intro h hd
    exact (not_lt_of_ge h.le) hd.2
  · intro h
    exact ⟨fun hd => hd.1,fun hw => ⟨hw,h⟩⟩

end
end LeapLib.Source.soil585
