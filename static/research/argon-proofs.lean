import LeapLib.Research.Source.Generated.structure469

namespace LeapLib.Source.structure469
noncomputable section

theorem well : Statement_well := by
  intro e p z u he _ hz hu
  have h : u+e = e*(2*z-1)^2 := by rw [hu]; ring
  refine ⟨h, by linarith only [h, mul_nonneg he.le (sq_nonneg (2*z-1))], ?_⟩
  constructor
  · intro ha
    have h0 : 2*z-1 = 0 := by
      by_contra hn
      linarith only [h, ha, mul_pos he (sq_pos_of_ne_zero hn)]
    linarith only [hz, congrArg (fun t : ℚ => p*t) h0]
  · intro ha
    rw [ha] at hz
    have hx : z = 1/2 := by linarith only [hz]
    rw [hu,hx]
    ring

theorem radial : Statement_radial := by
  intro e r z u F he hr hz hu hf
  have ha : 0 < 24*e*z := mul_pos (mul_pos (by norm_num) he) hz
  refine ⟨by rw [hf,hu]; ring, ?_⟩
  rcases lt_trichotomy z (1/2) with h | h | h
  · have hn : F < 0 := by
      by_contra hn
      linarith only [hf, mul_nonneg hr.le (le_of_not_gt hn),
        mul_neg_of_pos_of_neg ha (show 2*z-1 < 0 by linarith only [h])]
    refine ⟨?_,?_,?_⟩ <;> constructor <;> intro ht <;> linarith only [h,hn,ht]
  · have hn : F = 0 := by
      apply mul_left_cancel₀ hr.ne'
      rw [hf,h]
      ring
    refine ⟨?_,?_,?_⟩ <;> constructor <;> intro ht <;> linarith only [h,hn,ht]
  · have hn : 0 < F := by
      by_contra hn
      linarith only [hf, mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hn),
        mul_pos ha (show 0 < 2*z-1 by linarith only [h])]
    refine ⟨?_,?_,?_⟩ <;> constructor <;> intro ht <;> linarith only [h,hn,ht]

theorem curvature : Statement_curvature := by
  intro e r z K he hr hz hk
  have hp := pow_pos hr 2
  have ha : 0 < 24*e*z := mul_pos (mul_pos (by norm_num) he) hz
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro h
    by_contra hn
    have h0 : 26*z-7 ≤ 0 := by linarith only [le_of_not_gt hn]
    linarith only [hk,mul_pos hp h,mul_nonpos_of_nonneg_of_nonpos ha.le h0]
  · intro h
    by_contra hn
    have h0 : 0 < 26*z-7 := by linarith only [h]
    linarith only [hk,mul_pos ha h0,mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hn)]
  · intro h
    rw [h] at hk
    have h0 : 26*z-7 = 0 := by
      apply mul_left_cancel₀ ha.ne'
      linarith only [hk]
    linarith only [h0]
  · intro h
    apply mul_left_cancel₀ hp.ne'
    rw [hk,h]
    ring
  · intro h
    apply (eq_div_iff hp.ne').2
    rw [h] at hk
    linarith only [hk]

theorem lattice : Statement_lattice := by
  intro a d n _ hd hn h1 h2
  have h : n^2*d^3 = 2 := by
    have he : n^2*(2*d)^3 = 16 := by rw [h2]; linarith only [congrArg (fun t : ℚ => t^2) h1]
    linarith only [he]
  have hp := mul_pos (show 0 < n+1 by linarith only [hn]) (pow_pos hd 3)
  refine ⟨h,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hx
    by_contra hb
    linarith only [h,hx,mul_nonneg hp.le (sub_nonneg.mpr (le_of_not_gt hb))]
  · intro hx
    linarith only [h,mul_pos hp (sub_pos.mpr hx)]
  · intro hx
    apply mul_left_cancel₀ hp.ne'
    linarith only [h,hx]
  · intro hx
    rw [hx] at h
    linarith only [h]

theorem reduced : Statement_reduced := by
  intro n s _ _
  refine ⟨by ring, ?_⟩
  intro hn hs
  rw [hn,hs]
  norm_num

theorem forces : Statement_forces := by
  intro x y L i d k F hL hd hf
  have h : x*F+y*(-F) = k*d^2+i*L*F := by rw [hf,hd]; ring
  refine ⟨h,⟨?_,?_⟩⟩
  · intro he
    have hn : i*L*F = 0 := by linarith only [he,h]
    rcases mul_eq_zero.mp hn with hi | h0
    · exact Or.inl ((mul_eq_zero.mp hi).resolve_right hL.ne')
    · exact Or.inr h0
  · intro he
    rcases he with hi | h0
    · rw [h,hi]
      ring
    · rw [h,h0]
      ring

theorem cutoff : Statement_cutoff := by
  intro r R u U F G E S f _ _ he hs hf
  refine ⟨by rw [hs,he,hf]; ring, by rw [hf]; ring, ?_⟩
  intro hr hu hg
  rw [he,hs,hf,hr,hu,hg]
  simp

theorem tail : Statement_tail := by
  intro A s x y T ha hs hb hx hy ht
  have h : T = A*s*(s^2-3)/9 := by linarith only [hx,hy,ht]
  have h1 := mul_pos (mul_pos ha hs) (sq_pos_of_ne_zero hs.ne')
  have h2 := mul_nonneg (mul_pos ha hs).le
    (mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+s by linarith only [hs]))
  refine ⟨h, by linarith only [h,h1], by linarith only [h,h2], ?_⟩
  linarith only [h,h2,mul_pos ha hs]

theorem pressure : Statement_pressure := by
  intro V e K A B R U P hv he _ hr hu hp
  have h : 0 < 3*V := mul_pos (by norm_num) hv
  have hc : 2*K/(3*V)*(3*V) = 2*K := (eq_div_iff h.ne').1 rfl
  have hf : 0 < 24*e := mul_pos (by norm_num) he
  refine ⟨?_,?_,⟨?_,?_⟩⟩
  · apply (eq_div_iff hv.ne').2
    linarith only [hc,hp,hr]
  · linarith only [hp,hr,congrArg (fun t : ℚ => 12*t) hu]
  · intro hx
    by_contra hy
    linarith only [hp,hr,hx,mul_nonpos_of_nonneg_of_nonpos hf.le (sub_nonpos.mpr (le_of_not_gt hy))]
  · intro hx
    linarith only [hp,hr,mul_pos hf (sub_pos.mpr hx)]

theorem images : Statement_images := by
  intro x L i j a b hl ha hb hij ha0 ha1 hb0 hb1
  have he : i = j := by
    rcases hij with h | h | h
    · exact h
    · linarith only [ha,hb,ha1,hb0,mul_le_mul_of_nonneg_right h hl.le]
    · linarith only [ha,hb,ha0,hb1,mul_le_mul_of_nonneg_right h hl.le]
  refine ⟨he,by rw [ha,hb,he],?_⟩
  intro ht
  linarith only [ht,ha]

theorem radius : Statement_radius := by
  intro a b D M ha hab hd hm
  have h : D-M = (b-a)^3/12 := by rw [hd,hm]; ring
  have hp := mul_pos (lt_of_le_of_lt ha hab) (sub_pos.mpr hab)
  have he : D-4*(D-M) = a*(b*(b-a)) := by rw [hd,hm]; ring
  refine ⟨h,?_,?_,⟨?_,?_⟩⟩
  · linarith only [h,pow_pos (sub_pos.mpr hab) 3]
  · linarith only [he,mul_nonneg ha hp.le]
  · intro hx
    apply mul_right_cancel₀ hp.ne'
    linarith only [he,hx]
  · intro hx
    rw [hx] at he
    linarith only [he]

theorem uniform : Statement_uniform := by
  intro V D F N C _ hd hf hn hc
  have hN : 0 < N := by linarith only [hn]
  have h := mul_pos (mul_pos (mul_pos hf hN) (sub_pos.mpr hn)) hd
  have h2 := mul_pos (mul_pos hf (pow_pos hN 2)) hd
  refine ⟨(div_eq_iff h.ne').2 (by linarith only [hc]),?_,div_pos (by norm_num) hN⟩
  have ht : 2*V*C/(F*N^2*D) = (N-1)/N := by
    apply (div_eq_div_iff h2.ne' hN.ne').2
    rw [hc]
    ring
  rw [ht]
  have hq : N/N = 1 := div_self hN.ne'
  calc
    1-(N-1)/N = N/N-(N-1)/N := by rw [hq]
    _ = 1/N := by rw [← sub_div]; ring

theorem diagonal : Statement_diagonal := by
  intro V D F N C O hv hd hf hn ho
  have hN : 0 < N := by linarith only [hn]
  have hx := mul_pos (sub_pos.mpr hn) hd
  have h := mul_pos (mul_pos (mul_pos hf hN) (sub_pos.mpr hn)) hd
  refine ⟨?_,?_⟩
  · rw [← sub_div]
    apply (div_eq_div_iff h.ne' hx.ne').2
    rw [ho]
    ring
  · intro hc
    have he : O = F*N := by rw [ho,hc]; ring
    have ha := mul_pos hf hN
    rw [he]
    refine ⟨div_pos (mul_pos hv ha) h, ?_⟩
    apply (div_lt_iff₀ h).2
    linarith only [mul_pos hv ha]

theorem merge : Statement_merge := by
  intro a b k x y g h ha hb _ hg hh
  have hs := add_pos ha hb
  have he : k*(x+y) = a*g+b*h := by rw [hg,hh]; ring
  rw [he]
  refine ⟨rfl,⟨?_,?_⟩⟩
  · intro hx
    have h0 : (a-b)*(g-h) = 0 := by linarith only [(div_eq_iff hs.ne').1 hx]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · intro hx
    apply (div_eq_iff hs.ne').2
    rcases hx with h1 | h2
    · rw [h1]
      ring
    · rw [h2]
      ring

theorem degree : Statement_degree := by
  intro V D F N C g S hv hd hf hn hg hs
  have hN : 0 < N := by linarith only [hn]
  have hfN := mul_pos hf hN
  have ha := mul_pos (mul_pos hfN (sub_pos.mpr hn)) hd
  have h : (N-1)*D*g/V = 2*C/(F*N) := by
    apply (div_eq_div_iff hv.ne' hfN.ne').2
    linarith only [hg]
  refine ⟨by rw [hs,h],h,⟨?_,?_⟩⟩
  · intro hx
    apply mul_left_cancel₀ ha.ne'
    rw [hg,hx]
    ring
  · intro hx
    rw [hx] at hg
    apply mul_left_cancel₀ hv.ne'
    linarith only [hg]

theorem mixture : Statement_mixture := by
  intro m n A B C x y z g l u hm hn hA hB hC hg hxl hxu hyl hyu hzl hzu
  have ha : 0 < m := by linarith only [hm]
  have hb : 0 < n := by linarith only [hn]
  have hs := mul_pos (add_pos ha hb) (show 0 < m+n-1 by linarith only [hm,hn])
  have hx := (mul_pos ha (sub_pos.mpr hm)).le
  have hy := (mul_pos hb (sub_pos.mpr hn)).le
  have hz := (mul_pos ha hb).le
  rw [hA,hB,hC] at hg
  have e : g = (m*(m-1)*x+n*(n-1)*y+2*m*n*z)/((m+n)*(m+n-1)) := by
    apply (eq_div_iff hs.ne').2
    linarith only [hg]
  refine ⟨e,?_,?_⟩
  · rw [e]
    apply (le_div_iff₀ hs).2
    linarith only [mul_le_mul_of_nonneg_left hxl hx,mul_le_mul_of_nonneg_left hyl hy,
      mul_le_mul_of_nonneg_left hzl hz]
  · rw [e]
    apply (div_le_iff₀ hs).2
    linarith only [mul_le_mul_of_nonneg_left hxu hx,mul_le_mul_of_nonneg_left hyu hy,
      mul_le_mul_of_nonneg_left hzu hz]

theorem frames : Statement_frames := by
  intro a b k x y g h p ha hb _ hg hh hp
  have hs := add_pos ha hb
  have he : (a+b)*p = a*g+b*h := by linarith only [hp,hg,hh]
  refine ⟨(eq_div_iff hs.ne').2 (by linarith only [he]), ?_⟩
  apply (eq_div_iff hs.ne').2
  linarith only [congrArg (fun t : ℚ => ((a+b)*p-t)^2) he]

theorem varying : Statement_varying := by
  intro k V W x y hk _ _
  have h : k*(V*x+W*y)/2-k*((V+W)/2)*((x+y)/2) = k*(V-W)*(x-y)/4 := by ring
  refine ⟨h,⟨?_,?_⟩⟩
  · intro he
    have hn : (V-W)*(x-y) = 0 := by
      apply mul_left_cancel₀ hk.ne'
      linarith only [h,he]
    rcases mul_eq_zero.mp hn with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · intro he
    rcases he with h1 | h2
    · rw [h1]
      ring
    · rw [h2]
      ring

theorem coordination : Statement_coordination := by
  intro a b r p q ha hab hr
  have h := sub_pos.mpr hab
  have hb := lt_of_le_of_lt ha hab
  have hs := add_pos_of_nonneg_of_pos ha hb
  have hp : 0 < 4*(a^2+a*b+b^2) := by
    linarith only [sq_nonneg a,mul_nonneg ha hb.le,pow_pos hb 2]
  have he : r-(a+b)/2 = (a+b)*(b-a)^2/(4*(a^2+a*b+b^2)) := by
    apply (eq_div_iff hp.ne').2
    apply mul_left_cancel₀ h.ne'
    linarith only [hr]
  have h0 : 0 < r-(a+b)/2 := by rw [he]; exact div_pos (mul_pos hs (pow_pos h 2)) hp
  refine ⟨he,sub_pos.mp h0,⟨?_,?_⟩⟩
  · intro hx
    apply mul_right_cancel₀ h0.ne'
    linarith only [hx]
  · intro hx
    rw [hx]
    ring

theorem energy : Statement_energy := by
  intro l h _
  intro es
  induction es with
  | nil =>
    intro _
    simp
  | cons e es ih =>
    intro he
    have hy := he e (by simp)
    have hs := ih (fun x hx => he x (List.mem_cons_of_mem e hx))
    dsimp only [List.foldr] at hs ⊢
    refine ⟨?_,?_,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hy.1,hy.2,hs.1,hs.2.1]

theorem block : Statement_block := by
  intro a b c d w m v _ hm hv
  have he : v = w+((a-b)^2+(c-d)^2)/8+(a+b-c-d)^2/16 := by
    linarith only [hv,congrArg (fun t : ℚ => (4*m-t)^2) hm]
  have ha := sq_nonneg (a-b)
  have hb := sq_nonneg (c-d)
  have hc := sq_nonneg (a+b-c-d)
  refine ⟨he,by linarith only [he,ha,hb,hc],⟨?_,?_⟩⟩
  · intro hx
    have h1 : a = b := by
      by_contra hn
      linarith only [he,hx,hb,hc,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    have h2 : c = d := by
      by_contra hn
      linarith only [he,hx,ha,hc,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    have h3 : a+b-c-d = 0 := by
      by_contra hn
      linarith only [he,hx,ha,hb,sq_pos_of_ne_zero hn]
    exact ⟨h1,by linarith only [h1,h2,h3],h2⟩
  · rintro ⟨h1,h2,h3⟩
    rw [he,h1,h2,h3]
    ring

theorem scatter : Statement_scatter := by
  intro X Y N C c s hn he hb h1
  have h : (X*c+Y*s)^2+(X*s-Y*c)^2 = X^2+Y^2 := by
    calc
      _ = (X^2+Y^2)*(c^2+s^2) := by ring
      _ = X^2+Y^2 := by rw [h1,mul_one]
  have hu : X*c+Y*s ≤ N := by
    by_contra hx
    have ha := lt_of_not_ge hx
    have hp := add_pos_of_pos_of_nonneg (lt_of_le_of_lt hn ha) hn
    linarith only [h,hb,sq_nonneg (X*s-Y*c),mul_pos (sub_pos.mpr ha) hp]
  refine ⟨?_,add_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  · linarith only [he,h1]
  · linarith only [hb,hu,h1]

theorem zero : Statement_zero := by
  intro u v w C k _ huv hw hc hk
  have h := sub_neg.mpr huv
  refine ⟨lt_of_lt_of_le h (mul_nonneg hk.le hc),?_,mul_pos hw (sub_pos.mpr huv)⟩
  rw [max_eq_right h.le]
  ring

theorem crystal : Statement_crystal := by
  intro x y z A hx hy hz ha
  have h : A^2 = 4*A := by
    apply sub_eq_zero.mp
    calc
      _ = x^2*y^2+x^2*z^2+y^2*z^2-3+
        2*((x^2-1)*y*z+(y^2-1)*x*z+(z^2-1)*x*y) := by rw [ha]; ring
      _ = 0 := by rw [hx,hy,hz]; ring
  have he : A = 4 ↔ x = y ∧ y = z := by
    constructor
    · intro ht
      have ho : (x-y)^2+(y-z)^2+(x-z)^2 = 0 := by linarith only [hx,hy,hz,ha,ht]
      constructor
      · by_contra hn
        linarith only [ho,sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (y-z),sq_nonneg (x-z)]
      · by_contra hn
        linarith only [ho,sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (x-y),sq_nonneg (x-z)]
    · rintro ⟨h1,h2⟩
      rw [ha,h1,h2]
      linarith only [hz]
  refine ⟨h,he,?_,by linarith only [sq_nonneg A],by linarith only [h,sq_nonneg (A-4)]⟩
  intro hn
  have h0 : A*(A-4) = 0 := by linarith only [h]
  rcases mul_eq_zero.mp h0 with e | e
  · exact e
  · have hc := he.mp (sub_eq_zero.mp e)
    rcases hn with h1 | h2
    · exact False.elim (h1 hc.1)
    · exact False.elim (h2 hc.2)

end
end LeapLib.Source.structure469
