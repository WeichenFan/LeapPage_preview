import LeapLib.Research.Source.Generated.sliding480

namespace LeapLib.Source.sliding480
noncomputable section

theorem sign : Statement_sign := by
  intro x y a b u v w f g
  constructor <;> ring

theorem disk : Statement_disk := by
  intro c s u v x y hc hs he hh
  have hl : (u*x+v*y)^2+(u*y-v*x)^2 = x^2+y^2 := by
    calc
      _ = (u^2+v^2)*(x^2+y^2) := by ring
      _ = x^2+y^2 := by rw [he,one_mul]
  have hp : u*x+v*y ≤ c := by
    by_contra hn
    have ha := sub_pos.mpr (lt_of_not_ge hn)
    have hb : 0 < u*x+v*y+c := by linarith only [ha,hc]
    linarith only [hl,hh,sq_nonneg (u*y-v*x),mul_pos ha hb]
  refine ⟨mul_le_mul_of_nonneg_left hp hs,⟨?_,?_⟩⟩
  · intro h
    by_cases hz : s = 0
    · exact Or.inl hz
    have hu := mul_left_cancel₀ hz h
    have hb : (x-c*u)^2+(y-c*v)^2 ≤ 0 := by
      linarith only [hh,congrArg (fun t : ℚ => c^2*t) he,congrArg (fun t : ℚ => c*t) hu]
    right
    constructor
    · by_contra hn
      linarith only [hb,sq_nonneg (y-c*v),sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    · by_contra hn
      linarith only [hb,sq_nonneg (x-c*u),sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  · rintro (h | ⟨h1,h2⟩)
    · rw [h]
      ring
    · rw [h1,h2]
      linarith only [congrArg (fun t : ℚ => s*c*t) he]

theorem support : Statement_support := by
  intro x y X Y a b c d u v w P Q T h1 h2 ht
  refine ⟨by linarith only [h1,h2,ht], ⟨?_,?_⟩⟩
  · intro he
    constructor <;> linarith only [h1,h2,ht,he]
  · rintro ⟨hp,hq⟩
    linarith only [hp,hq,ht]

theorem rest : Statement_rest := by
  intro a h M ha hh
  have bound : ∀ x y : ℚ, 0 ≤ y → x^2 ≤ y^2 → |x| ≤ y := by
    intro r t ht hr
    apply abs_le.mpr
    constructor
    · by_contra hn
      have h1 : 0 < -r-t := by linarith only [lt_of_not_ge hn]
      have h2 : 0 < -r+t := by linarith only [h1,ht]
      linarith only [hr,mul_pos h1 h2]
    · by_contra hn
      have h1 := sub_pos.mpr (lt_of_not_ge hn)
      have h2 : 0 < r+t := by linarith only [h1,ht]
      linarith only [hr,mul_pos h1 h2]
  have hp : 0 < 2*a := by linarith only [ha]
  constructor
  · intro hx
    let g := M/(2*a)
    have hg : |g| ≤ h := by
      have hl := abs_le.mp hx
      dsimp [g]
      apply abs_le.mpr
      exact ⟨(le_div_iff₀ hp).2 (by linarith only [hl.1]),
        (div_le_iff₀ hp).2 (by linarith only [hl.2])⟩
    have he : g*(2*a) = M := (eq_div_iff hp.ne').1 rfl
    refine ⟨0,g,?_,by linarith only [he]⟩
    have h1 := abs_le.mp hg
    have h2 : 0 ≤ h+g := by linarith only [h1.1]
    linarith only [mul_nonneg h2 (sub_nonneg.mpr h1.2)]
  · rintro ⟨f,g,hg,hM⟩
    have hb := bound g h hh (by linarith only [hg,sq_nonneg f])
    apply abs_le.mpr
    have he := abs_le.mp hb
    constructor <;> linarith only [hM,mul_le_mul_of_nonneg_left he.1 hp.le,
      mul_le_mul_of_nonneg_left he.2 hp.le]

theorem centroid : Statement_centroid := by
  intro m n a b x y p q T hm hn _ _ ht h0 h1 h2
  have he : T*(m+n)*(p-q) = m*n*(a-b)*(x-y) := by
    rw [h0] at h1 ⊢
    linarith only [congrArg (fun z : ℚ => (m+n)*z) h1,congrArg (fun z : ℚ => (m*a+n*b)*z) h2]
  have h := add_pos hm hn
  refine ⟨he,⟨?_,?_⟩,?_⟩
  · intro hx
    rw [hx] at he
    have hnz : (a-b)*(x-y) = 0 := by
      apply mul_left_cancel₀ (mul_pos hm hn).ne'
      linarith only [he]
    rcases mul_eq_zero.mp hnz with hab | hxy
    · exact Or.inl (sub_eq_zero.mp hab)
    · exact Or.inr (sub_eq_zero.mp hxy)
  · intro hx
    apply mul_left_cancel₀ (mul_pos ht h).ne'
    rcases hx with hab | hxy
    · rw [hab] at he
      linarith only [he]
    · rw [hxy] at he
      linarith only [he]
  · have hc : T/(m+n)*(m+n) = T := (eq_div_iff h.ne').1 rfl
    apply (eq_div_iff h.ne').2
    linarith only [hc,h0]

theorem barbell : Statement_barbell := by
  intro a h x y F M v w ha _ hf hm
  refine ⟨by rw [hf,hm]; ring,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨hx,hy⟩
    have lx := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ha.le
    have ux := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 ha.le
    have ly := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 ha.le
    have uy := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 ha.le
    have h1 := congrArg (fun z : ℚ => a*z) hf
    rcases le_total 0 F with hF | hF
    · rw [abs_of_nonneg hF]
      rcases le_total 0 M with hM | hM
      · rw [abs_of_nonneg hM]
        linarith only [h1,hm,ux]
      · rw [abs_of_nonpos hM]
        linarith only [h1,hm,uy]
    · rw [abs_of_nonpos hF]
      rcases le_total 0 M with hM | hM
      · rw [abs_of_nonneg hM]
        linarith only [h1,hm,ly]
      · rw [abs_of_nonpos hM]
        linarith only [h1,hm,lx]
  · intro he
    have h1 := congrArg (fun z : ℚ => a*z) hf
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self F) ha.le
    have h3 := mul_le_mul_of_nonneg_left (neg_le_abs F) ha.le
    have hx : |a*x| ≤ a*h := by
      apply abs_le.mpr
      constructor <;> linarith only [h1,hm,h2,h3,he,le_abs_self M,neg_le_abs M]
    have hy : |a*y| ≤ a*h := by
      apply abs_le.mpr
      constructor <;> linarith only [h1,hm,h2,h3,he,le_abs_self M,neg_le_abs M]
    constructor
    · by_contra hn
      rw [abs_mul,abs_of_pos ha] at hx
      exact (not_lt_of_ge hx) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) ha)
    · by_contra hn
      rw [abs_mul,abs_of_pos ha] at hy
      exact (not_lt_of_ge hy) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) ha)
  · intro h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (by linarith only [h1])
    · exact Or.inr (by linarith only [h2])
  · intro h0
    rcases h0 with h1 | h2
    · rw [h1]
      ring
    · rw [h2]
      ring

theorem spin : Statement_spin := by
  intro a b r u R ha hab hr hu hR
  have hb := lt_of_le_of_lt ha hab
  have h := sub_pos.mpr hab
  have hp : 0 < 6*(a+b) := by linarith only [ha,hb]
  have he : r-(a+b)/2 = (b-a)^2/(6*(a+b)) := by
    apply (eq_div_iff hp.ne').2
    apply mul_left_cancel₀ h.ne'
    linarith only [hr]
  refine ⟨he,?_,?_⟩
  · apply sub_pos.mp
    rw [he]
    exact div_pos (pow_pos h 2) hp
  · apply mul_right_cancel₀ (pow_pos hb 2).ne'
    linarith only [hr,hu,hR]

theorem moment : Statement_moment := by
  intro a b m n T U V _ hab hm hn ht hu hv
  have hp : 0 < T := by linarith only [ht,mul_pos hm hn]
  have he : V-U = T*(b-a) := by rw [ht,hu,hv]; ring
  refine ⟨hp, (div_eq_iff hp.ne').2 ?_, (div_eq_iff hp.ne').2 ?_, he,
    by linarith only [he,mul_pos hp (sub_pos.mpr hab)]⟩
  · rw [ht,hu]
    ring
  · rw [ht,hv]
    ring

theorem polarity : Statement_polarity := by
  intro x y z a b c D P hq hd he hp
  have h : D^2-P^2 = D^2*(1-a^2-b^2-c^2)+(a*y-b*x)^2+(a*z-c*x)^2+(b*z-c*y)^2 := by
    rw [he,hp]
    ring
  have hn : 0 ≤ 1-a^2-b^2-c^2 := by linarith only [hq]
  have ha : P^2 ≤ D^2 := by
    linarith only [h,mul_nonneg (sq_nonneg D) hn,sq_nonneg (a*y-b*x),
      sq_nonneg (a*z-c*x),sq_nonneg (b*z-c*y)]
  have bound : ∀ x y : ℚ, 0 ≤ y → x^2 ≤ y^2 → |x| ≤ y := by
    intro r t ht hr
    apply abs_le.mpr
    constructor
    · by_contra hn
      have h1 : 0 < -r-t := by linarith only [lt_of_not_ge hn]
      have h2 : 0 < -r+t := by linarith only [h1,ht]
      linarith only [hr,mul_pos h1 h2]
    · by_contra hn
      have h1 := sub_pos.mpr (lt_of_not_ge hn)
      have h2 : 0 < r+t := by linarith only [h1,ht]
      linarith only [hr,mul_pos h1 h2]
  exact ⟨h,bound P D hd ha⟩

theorem maximum : Statement_maximum := by
  intro x y z D a b c u v w P hd hh ha hb hc hq hp
  have he : a^2+b^2+c^2 = 1 := by
    apply mul_left_cancel₀ (pow_pos hd 2).ne'
    rw [← ha,← hb,← hc] at hh
    linarith only [hh]
  have hm : x*a+y*b+z*c = D := by
    rw [← ha,← hb,← hc]
    linarith only [congrArg (fun r : ℚ => D*r) he]
  have hu : D*((u-a)^2+(v-b)^2+(w-c)^2) ≤ 2*(D-P) := by
    rw [hp,← ha,← hb,← hc]
    linarith only [mul_le_mul_of_nonneg_left hq hd.le,congrArg (fun r : ℚ => D*r) he]
  have h1 := mul_nonneg hd.le (sq_nonneg (u-a))
  have h2 := mul_nonneg hd.le (sq_nonneg (v-b))
  have h3 := mul_nonneg hd.le (sq_nonneg (w-c))
  refine ⟨he,hm,hu,by linarith only [hu,h1,h2,h3],⟨?_,?_⟩⟩
  · intro hx
    refine ⟨?_,?_,?_⟩
    · by_contra hn
      linarith only [hu,hx,h2,h3,mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
    · by_contra hn
      linarith only [hu,hx,h1,h3,mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
    · by_contra hn
      linarith only [hu,hx,h1,h2,mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]
  · rintro ⟨hx,hy,hz⟩
    rw [hp,hx,hy,hz,hm]

theorem normal : Statement_normal := by
  intro A C F M u w D t _ hc hf hu hd ht hx hm
  have h := mul_ne_zero (pow_pos hc 2).ne' hf
  have he : w/u = A^2*M/(C^2*F) := by
    apply (div_eq_div_iff hu h).2
    apply mul_left_cancel₀ hd.ne'
    linarith only [congrArg (fun r : ℚ => A^2*u*r) hm,congrArg (fun r : ℚ => C^2*w*r) hx]
  refine ⟨he,?_⟩
  rw [he]
  apply (div_eq_div_iff (mul_ne_zero (pow_pos (mul_pos ht hc) 2).ne' (mul_ne_zero ht.ne' hf)) h).2
  ring

theorem ratio : Statement_ratio := by
  intro A B x y u v X Y U V D E _ hb hy hY hd he h1 h2 h3 h4
  have h := (pow_pos hb 2).ne'
  have hp : x*v/(y*u) = A^2/B^2 := by
    apply (div_eq_div_iff hy h).2
    apply mul_left_cancel₀ hd.ne'
    linarith only [congrArg (fun r : ℚ => B^2*v*r) h1,congrArg (fun r : ℚ => A^2*u*r) h2]
  have hq : X*V/(Y*U) = A^2/B^2 := by
    apply (div_eq_div_iff hY h).2
    apply mul_left_cancel₀ he.ne'
    linarith only [congrArg (fun r : ℚ => B^2*V*r) h3,congrArg (fun r : ℚ => A^2*U*r) h4]
  exact ⟨hp,hq,(div_eq_div_iff hy hY).1 (hp.trans hq.symm)⟩

theorem elliptic : Statement_elliptic := by
  intro A B D u v x y hb hba hd hu hv hx hy
  have he : D*(u*y-v*x) = -u*v*(A-B)*(A+B) := by
    linarith only [congrArg (fun r : ℚ => u*r) hy,congrArg (fun r : ℚ => v*r) hx]
  refine ⟨he,?_⟩
  by_contra hn
  have hp := mul_pos (mul_pos (mul_pos hu hv) (sub_pos.mpr hba)) (add_pos (lt_trans hb hba) hb)
  linarith only [hp,he,mul_nonneg hd.le (le_of_not_gt hn)]

theorem patch : Statement_patch := by
  intro a b p q x y _ _ hn hx hy
  refine ⟨add_le_add hx hy,⟨?_,?_⟩,by ring,?_⟩
  · intro h
    constructor <;> linarith only [h,hx,hy]
  · rintro ⟨h1,h2⟩
    rw [h1,h2]
  · linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

theorem damping : Statement_damping := by
  intro a b c x y z u v w r s t h1 h2
  refine ⟨by linarith only [h1,h2],⟨?_,?_⟩⟩
  · intro h
    constructor <;> linarith only [h1,h2,h]
  · rintro ⟨ha,hb⟩
    linarith only [ha,hb]

theorem witness : Statement_witness := by
  intro a b t ha hb he ht
  have h : a < 1 := by
    by_contra hn
    have hp : 0 < a+1 := by linarith only [ha]
    linarith only [he,sq_pos_of_ne_zero hb,mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn)) hp.le]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr ht)]
  · linarith only [mul_le_mul_of_nonneg_right h.le (show 0 ≤ t by linarith only [ht])]
  · intro hx
    exact (not_le_of_gt h) hx.1

theorem preload : Statement_preload := by
  intro a b n m d k _ hab hm hd hn hk
  refine ⟨sub_nonneg.mpr hn,add_nonneg hm hd.le,by ring,by ring,?_⟩
  linarith only [mul_pos (mul_pos hk hd) (sub_pos.mpr hab)]

theorem quadrature : Statement_quadrature := by
  intro x y a b s t w h k hs ht hh hk he hf hd
  have h1 : (x*(x-b*w)+y*(y+a*w))^2+(x*(y+a*w)-y*(x-b*w))^2 = (s*t)^2 := by
    rw [mul_pow,he,hf]
    ring
  have h2 : x*(x-b*w)+y*(y+a*w) ≤ s*t := by
    by_contra hn
    have h3 := sub_pos.mpr (lt_of_not_ge hn)
    have h4 : 0 < x*(x-b*w)+y*(y+a*w)+s*t := by linarith only [h3,mul_nonneg hs ht]
    linarith only [h1,sq_nonneg (x*(y+a*w)-y*(x-b*w)),mul_pos h3 h4]
  have h0 : (t-s)^2 ≤ w^2*(a^2+b^2) := by linarith only [he,hf,h2]
  have bound : ∀ x y : ℚ, 0 ≤ y → x^2 ≤ y^2 → |x| ≤ y := by
    intro r t ht hr
    apply abs_le.mpr
    constructor
    · by_contra hn
      have h1 : 0 < -r-t := by linarith only [lt_of_not_ge hn]
      have h2 : 0 < -r+t := by linarith only [h1,ht]
      linarith only [hr,mul_pos h1 h2]
    · by_contra hn
      have h1 := sub_pos.mpr (lt_of_not_ge hn)
      have h2 : 0 < r+t := by linarith only [h1,ht]
      linarith only [hr,mul_pos h1 h2]
  have hw : |w| ^ 2 = w^2 := by
    rcases le_total 0 w with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      ring
  have hl : |t-s| ≤ h * |w| := by
    apply bound _ _ (mul_nonneg hh (abs_nonneg w))
    rw [mul_pow,hw]
    linarith only [h0,mul_le_mul_of_nonneg_left hd (sq_nonneg w)]
  refine ⟨h0,?_⟩
  rw [← mul_sub,abs_mul,abs_of_nonneg hk,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl hk

theorem offaxis : Statement_offaxis := by
  intro a b x y d c hd hc hr hf
  have he : (d*c)^2-(a*y-b*x)^2 = d^2*(c^2-(x^2+y^2))+(a*x+b*y)^2 := by
    rw [mul_pow,← hr]
    ring
  have hp := mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hf)
  have hv := sq_nonneg (a*x+b*y)
  have bound : ∀ x y : ℚ, 0 ≤ y → x^2 ≤ y^2 → |x| ≤ y := by
    intro r t ht hr
    apply abs_le.mpr
    constructor
    · by_contra hn
      have h1 : 0 < -r-t := by linarith only [lt_of_not_ge hn]
      have h2 : 0 < -r+t := by linarith only [h1,ht]
      linarith only [hr,mul_pos h1 h2]
    · by_contra hn
      have h1 := sub_pos.mpr (lt_of_not_ge hn)
      have h2 : 0 < r+t := by linarith only [h1,ht]
      linarith only [hr,mul_pos h1 h2]
  refine ⟨bound _ _ (mul_nonneg hd hc) (by linarith only [he,hp,hv]),⟨?_,?_⟩⟩
  · intro ht
    by_cases hn : d = 0
    · exact Or.inl hn
    right
    constructor
    · apply mul_left_cancel₀ (sq_pos_of_ne_zero hn).ne'
      linarith only [ht,he,hp,hv]
    · by_contra hx
      linarith only [ht,he,hp,sq_pos_of_ne_zero hx]
  · rintro (h0 | ⟨h1,h2⟩)
    · rw [h0] at hr ⊢
      have ha : a = 0 := by
        by_contra hn
        linarith only [hr,sq_nonneg b,sq_pos_of_ne_zero hn]
      have hb : b = 0 := by
        by_contra hn
        linarith only [hr,sq_nonneg a,sq_pos_of_ne_zero hn]
      rw [ha,hb]
      ring
    · rw [h1,h2] at he
      linarith only [he]

theorem deviation : Statement_deviation := by
  intro a b c d x y P Q L hp hq hl
  have he : 2*(P+Q) = L+(2*x-a-c)^2+(2*y-b-d)^2 := by rw [hp,hq,hl]; ring
  have hx := sq_nonneg (2*x-a-c)
  have hy := sq_nonneg (2*y-b-d)
  have ha : P ≤ max P Q := le_max_left _ _
  have hb : Q ≤ max P Q := le_max_right _ _
  refine ⟨by linarith only [ha,hb,he,hx,hy],⟨?_,?_⟩⟩
  · intro ht
    constructor
    · by_contra hn
      have hn' : 2*x-a-c ≠ 0 := fun h => hn (by linarith only [h])
      linarith only [ht,ha,hb,he,hy,sq_pos_of_ne_zero hn']
    · by_contra hn
      have hn' : 2*y-b-d ≠ 0 := fun h => hn (by linarith only [h])
      linarith only [ht,ha,hb,he,hx,sq_pos_of_ne_zero hn']
  · rintro ⟨h1,h2⟩
    have h3 : x = (a+c)/2 := by linarith only [h1]
    have h4 : y = (b+d)/2 := by linarith only [h2]
    have h5 : P = Q := by rw [hp,hq,h3,h4]; ring
    rw [h5,max_self,hq,hl,h3,h4]
    ring

theorem centering : Statement_centering := by
  intro a b c d e f u v x y g h hu hv hg hh
  have he : g-h = (x-u)^2+(y-v)^2 := by
    linarith only [hg,hh,congrArg (fun r : ℚ => (x-u)*r) hu,congrArg (fun r : ℚ => (y-v)*r) hv]
  refine ⟨he,by linarith only [he,sq_nonneg (x-u),sq_nonneg (y-v)],⟨?_,?_⟩⟩
  · intro hz
    constructor
    · by_contra hn
      linarith only [hz,he,sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (y-v)]
    · by_contra hn
      linarith only [hz,he,sq_nonneg (x-u),sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  · rintro ⟨hx,hy⟩
    rw [hx,hy] at he
    linarith only [he]

theorem mixture : Statement_mixture := by
  intro a b p t ha hat htb _ hp he
  have hb := lt_trans (lt_of_lt_of_le ha hat) htb
  refine ⟨by linarith only [hp],by ring,by linarith only [he],?_⟩
  rw [abs_of_pos ha,abs_of_pos hb,if_pos hat,if_neg (not_le_of_gt htb)]
  ring

theorem angle : Statement_angle := by
  intro x y u v c s E F h he hf
  have h0 : (1-c)^2+s^2 = 2*(1-c) := by linarith only [h]
  have hr : ((c-1)*x-s*y)^2+(s*x+(c-1)*y)^2 = 2*(1-c)*(x^2+y^2) := by
    linarith only [congrArg (fun r : ℚ => r*(x^2+y^2)) h]
  have hd : F-E = -2*(u*((c-1)*x-s*y)+v*(s*x+(c-1)*y)) := by
    linarith only [he,hf,congrArg (fun r : ℚ => r*(x^2+y^2)) h]
  refine ⟨h0,hr,?_⟩
  rw [hd]
  linarith only [congrArg (fun r : ℚ => r*(u^2+v^2)) hr,
    sq_nonneg (v*((c-1)*x-s*y)-u*(s*x+(c-1)*y))]

theorem interval : Statement_interval := by
  intro a b x ha hb
  have hab := le_trans ha hb
  let l := if 0 ≤ a then a else if b ≤ 0 then b else 0
  let h := if a^2 ≤ b^2 then b else a
  have hl : a ≤ l ∧ l ≤ b ∧ l^2 ≤ x^2 := by
    dsimp only [l]
    by_cases h1 : 0 ≤ a
    · rw [if_pos h1]
      have hp : 0 ≤ x+a := by linarith only [ha,h1]
      exact ⟨le_refl _,hab,by linarith only [mul_nonneg (sub_nonneg.mpr ha) hp]⟩
    rw [if_neg h1]
    by_cases h2 : b ≤ 0
    · rw [if_pos h2]
      have hp : 0 ≤ -x-b := by linarith only [hb,h2]
      exact ⟨hab,le_refl _,by linarith only [mul_nonneg (sub_nonneg.mpr hb) hp]⟩
    rw [if_neg h2]
    exact ⟨le_of_not_ge h1,le_of_not_ge h2,by linarith only [sq_nonneg x]⟩
  have hh : a ≤ h ∧ h ≤ b ∧ x^2 ≤ h^2 := by
    dsimp only [h]
    by_cases h1 : a^2 ≤ b^2
    · rw [if_pos h1]
      refine ⟨hab, le_refl _, ?_⟩
      rcases le_total 0 x with hx | hx
      · have hp : 0 ≤ b+x := by linarith only [hb,hx]
        linarith only [mul_nonneg (sub_nonneg.mpr hb) hp]
      · have hp : 0 ≤ -a-x := by linarith only [ha,hx]
        linarith only [h1,mul_nonneg (sub_nonneg.mpr ha) hp]
    rw [if_neg h1]
    refine ⟨le_refl _,hab,?_⟩
    rcases le_total 0 x with hx | hx
    · have hp : 0 ≤ b+x := by linarith only [hb,hx]
      linarith only [lt_of_not_ge h1,mul_nonneg (sub_nonneg.mpr hb) hp]
    · have hp : 0 ≤ -a-x := by linarith only [ha,hx]
      linarith only [mul_nonneg (sub_nonneg.mpr ha) hp]
  exact ⟨hl.1,hl.2.1,hh.1,hh.2.1,hl.2.2,hh.2.2⟩

end
end LeapLib.Source.sliding480
