import LeapLib.Research.Source.Generated.elastic384

namespace LeapLib.Source.elastic384
noncomputable section

theorem volume : Statement_volume := by
  intro A B x t S T hA hx ht hb
  have ht' : t = 1/x := (eq_div_iff hx.ne').2 (by rw [mul_comm, ht])
  have he : B*x = A := by
    calc
      B*x = A*(x*t) := by rw [hb]; ring
      _ = A := by rw [ht, mul_one]
  have hd := (eq_div_iff hx.ne').2 he
  have hp : 0 < B := by rw [hd]; exact div_pos hA hx
  have hs : x*S*B = S*A := by
    calc
      x*S*B = S*(B*x) := by ring
      _ = S*A := by rw [he]
  refine ⟨ht', hd, hp, ?_⟩
  rw [← hs]
  exact ⟨fun h => mul_right_cancel₀ hp.ne' h, fun h => by rw [h]⟩

theorem pressure : Statement_pressure := by
  intro μ x a b p hm hx ha hb hp
  have he := mul_left_cancel₀ hx.ne' (ha.trans hb.symm)
  have hd : a = 1/x := (eq_div_iff hx.ne').2 (by rw [mul_comm, ha])
  refine ⟨by rw [hp]; ring, by rw [hp, he]; ring, (eq_div_iff hx.ne').2 ?_, ?_, ?_⟩
  · calc
      p*x = μ*(x*a) := by rw [hp]; ring
      _ = μ := by rw [ha, mul_one]
  · rw [hp, hd]
    ring
  · constructor
    · intro h
      have hn : μ*a = μ*1 := by linarith only [h]
      have ho := mul_left_cancel₀ hm.ne' hn
      rw [ho, mul_one] at ha
      exact ha
    · intro h
      rw [h, one_mul] at ha
      rw [ha]
      ring

theorem translation : Statement_translation := by
  intro L u v c x μ S hL _ _ hx hs
  refine ⟨(div_eq_iff hL.ne').2 ?_, (eq_div_iff hL.ne').2 ?_, ?_⟩
  · linarith only [hx]
  · linarith only [hx]
  · intro h
    have hh : x*L = 1*L := by linarith only [h, hx]
    have ho := mul_right_cancel₀ hL.ne' hh
    exact ⟨ho, by rw [hs, ho]; norm_num⟩

theorem measure : Statement_measure := by
  intro μ x g S T _ hx hn hg hs ht
  have hp : 0 < x^2+x+1 := by linarith only [sq_nonneg x, hx]
  have hne : g ≠ 0 := by
    intro h
    have he : (x-1)*(x^2+x+1) = 0 := by
      rw [h, zero_mul] at hg
      linarith only [hg]
    exact mul_ne_zero (sub_ne_zero.mpr hn) hp.ne' he
  have he : T = x*S := by
    apply mul_right_cancel₀ hx.ne'
    calc
      T*x = μ*(g*x^2) := by rw [ht, hg]
      _ = x*S*x := by rw [hs]; ring
  refine ⟨hne, he, (div_eq_iff hne).2 ?_, (div_eq_div_iff (mul_ne_zero hx.ne' hne) hx.ne').2 ?_⟩
  · rw [he, hs]
    ring
  · rw [hs]
    ring

theorem units : Statement_units := by
  intro p x A μ S F ha _ _ hx hs hf
  refine ⟨by rw [hf]; ring, (eq_div_iff ha.ne').2 hf.symm, by rw [hf, hs, hx], ?_⟩
  rw [hx]
  ring

theorem secant : Statement_secant := by
  intro μ x S C hm hx hn hs hc
  have he : C*x^2 = μ*(x^2+x+1) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    calc
      C*x^2*(x-1) = C*(x-1)*x^2 := by ring
      _ = μ*(x^2+x+1)*(x-1) := by rw [hc, hs]; ring
  have hd : (C-3*μ)*x^2 = μ*(1-x)*(2*x+1) := by linarith only [he]
  have hp : 0 < 2*x+1 := by linarith only [hx]
  refine ⟨he, hd, ?_, ?_⟩
  · intro h
    have hl := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm (sub_neg.mpr h)) hp
    by_contra hn'
    have hk := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn')) (sq_nonneg x)
    linarith only [hl, hd, hk]
  · intro h
    have hl := mul_pos (mul_pos hm (sub_pos.mpr h)) hp
    by_contra hn'
    have hk := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hn')) (sq_nonneg x)
    linarith only [hl, hd, hk]

theorem growth : Statement_growth := by
  intro μ a b X Y hm ha hab hx hy
  have hb := ha.trans hab
  have he : (Y-X-μ*(b-a))*(a^2*b^2) = μ*(b-a)*(a+b) := by
    calc
      _ = Y*b^2*a^2 - X*a^2*b^2 - μ*(b-a)*(a^2*b^2) := by ring
      _ = μ*(b-a)*(a+b) := by rw [hx, hy]; ring
  have hd := mul_pos hm (sub_pos.mpr hab)
  have h : μ*(b-a) < Y-X := by
    by_contra bad
    have hlo := mul_pos hd (add_pos ha hb)
    have hhi := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt bad))
      (mul_nonneg (sq_nonneg a) (sq_nonneg b))
    linarith only [he, hlo, hhi]
  exact ⟨he, sub_pos.mp (hd.trans h), (lt_div_iff₀ hm).2 (by rw [mul_comm]; exact h)⟩

theorem strain : Statement_strain := by
  intro μ e P Q hm he hu hp hq
  have hd : (P+Q)*(1-e^2)^2 = -2*μ*e^2*(3-e^2) := by
    calc
      _ = P*(1+e)^2*(1-e)^2 + Q*(1-e)^2*(1+e)^2 := by ring
      _ = -2*μ*e^2*(3-e^2) := by rw [hp, hq]; ring
  have h := mul_pos (sub_pos.mpr hu) (add_pos (by norm_num : (0:ℚ) < 1) he)
  have hq' := mul_pos (mul_pos hm (sq_pos_of_ne_zero he.ne'))
    (by linarith only [h] : 0 < 3-e^2)
  refine ⟨hd, ?_⟩
  by_contra bad
  have hh := mul_nonneg (le_of_not_gt bad) (sq_nonneg (1-e^2))
  linarith only [hd, hq', hh]

theorem energy : Statement_energy := by
  intro μ x W hm hx hw
  have hp : 0 < 2*x := by linarith only [hx]
  have hc : 2/x*x = 2 := (eq_div_iff hx.ne').1 rfl
  have he : W = μ*(x-1)^2*(x+2)/(2*x) := by
    apply (eq_div_iff hp.ne').2
    calc
      W*(2*x) = μ*(x^3 + 2/x*x - 3*x) := by rw [hw]; ring
      _ = μ*(x-1)^2*(x+2) := by rw [hc]; ring
  have hd : 0 < x+2 := by linarith only [hx]
  rw [he]
  refine ⟨rfl, div_nonneg (mul_nonneg (mul_nonneg hm.le (sq_nonneg (x-1))) hd.le) hp.le, ?_⟩
  constructor
  · intro h
    by_contra bad
    have hh := div_pos (mul_pos (mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))) hd) hp
    exact hh.ne' h
  · intro h
    rw [h]
    norm_num

theorem area : Statement_area := by
  intro A B μ M g c ha _ hm _ hg hc
  have he : μ/c*c = μ := (eq_div_iff hc.ne').1 rfl
  refine ⟨⟨fun h => mul_right_cancel₀ hg h, fun h => by rw [h]⟩, ?_, ?_⟩
  · calc
      _ = A*(μ/c*c)*g := by ring
      _ = A*μ*g := by rw [he]
  · intro h
    constructor
    · intro heq
      exact h (mul_right_cancel₀ ha.ne' (show c*A = 1*A by rw [heq, one_mul]))
    · intro heq
      have h' := (div_eq_iff hc.ne').1 heq
      exact h (mul_left_cancel₀ hm.ne' (show μ*c = μ*1 by rw [mul_one]; exact h'.symm))

theorem invert : Statement_invert := by
  intro μ g h S T d _ hg hs
  have he := (eq_div_iff hg).2 hs.symm
  refine ⟨he, (div_eq_iff hg).2 ?_, ?_, ?_⟩
  · rw [hs]
    ring
  · have hk : h*S = g*(μ*h) := by rw [hs]; ring
    rw [hk]
    exact ⟨fun h' => by rw [h'], fun h' => mul_left_cancel₀ hg h'⟩
  · rw [he, add_div]
    ring

theorem baseline : Statement_baseline := by
  intro μ c a b h X Y T _ ha hab hx hy
  have hd := sub_ne_zero.mpr (Ne.symm hab)
  refine ⟨(eq_div_iff hd).2 ?_, (eq_div_iff hd).2 ?_, ?_, ?_⟩
  · rw [hx, hy]
    ring
  · rw [hx, hy]
    ring
  · rw [hx, add_div, (show μ*a/a = μ from (div_eq_iff ha).2 rfl)]
    ring
  · rw [hx, hy]
    ring

theorem average : Statement_average := by
  intro A B X Y P Q ha hb hp hq
  have he : 2*(A+B)*(P-Q) = (B-A)*(X-Y) := by rw [hp]; linarith only [hq]
  have hd : 0 < 2*(A+B) := by linarith only [ha, hb]
  refine ⟨he, ?_⟩
  constructor
  · intro h
    have hh : (B-A)*(X-Y) = 0 := by rw [← he, h, sub_self, mul_zero]
    rcases mul_eq_zero.mp hh with h' | h'
    · exact Or.inl (sub_eq_zero.mp h').symm
    · exact Or.inr (sub_eq_zero.mp h')
  · intro h
    have hh : (B-A)*(X-Y) = 0 := by
      rcases h with h' | h'
      · rw [h', sub_self, zero_mul]
      · rw [h', sub_self, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (he.trans hh)).resolve_left hd.ne')

theorem slope : Statement_slope := by
  intro μ a b X Y C hm ha hab hx hy hc
  have hb := ha.trans hab
  have hp := mul_pos (sq_pos_of_ne_zero ha.ne') (sq_pos_of_ne_zero hb.ne')
  have he : C = μ*(a^2*b^2+a+b)/(a^2*b^2) := by
    apply (eq_div_iff hp.ne').2
    apply mul_right_cancel₀ (sub_pos.mpr hab).ne'
    calc
      _ = C*(b-a)*(a^2*b^2) := by ring
      _ = Y*b^2*a^2-X*a^2*b^2 := by rw [hc]; ring
      _ = μ*(a^2*b^2+a+b)*(b-a) := by rw [hy, hx]; ring
  refine ⟨he, ?_, ?_⟩
  · rw [he, lt_div_iff₀ hp]
    constructor
    · intro h
      apply lt_of_not_ge
      intro h'
      linarith only [h, mul_le_mul_of_nonneg_left h' hm.le]
    · intro h
      linarith only [mul_lt_mul_of_pos_left h hm]
  · rw [he, div_lt_iff₀ hp]
    constructor
    · intro h
      apply lt_of_not_ge
      intro h'
      linarith only [h, mul_le_mul_of_nonneg_left h' hm.le]
    · intro h
      linarith only [mul_lt_mul_of_pos_left h hm]

theorem calibration : Statement_calibration := by
  intro A B C u ha hz hu
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    have hc : B/A*A = B := (eq_div_iff hp.ne').1 rfl
    have he : (A*u^2-2*B*u+C) - (A*(B/A)^2-2*B*(B/A)+C) = A*(u-B/A)^2 := by
      calc
        _ = A*(u-B/A)^2 + 2*(B/A*A-B)*(u-B/A) := by ring
        _ = A*(u-B/A)^2 := by rw [hc, sub_self, mul_zero, zero_mul, add_zero]
    refine ⟨he, ?_⟩
    intro h
    apply sub_pos.mp
    rw [he]
    exact mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  · intro hb
    have h := mul_nonpos_of_nonpos_of_nonneg hb hu
    linarith only [h, mul_nonneg ha (sq_nonneg u)]
  · intro h
    rw [h, hz h]
    ring

theorem residual : Statement_residual := by
  intro a b p
  have he : ((a-p)^2+(b-p)^2)/2 = ((a+b)/2-p)^2 + (a-b)^2/4 := by ring
  refine ⟨by ring, he, ?_⟩
  intro h
  have hp : 0 < (a-b)^2/4 := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (by norm_num)
  linarith only [he, hp]

theorem law : Statement_law := by
  intro μ a b X Y hm ha hab hx hy
  have hp : 0 < a := by linarith only [ha]
  have hq := hp.trans hab
  have he : (Y*(a-1)-X*(b-1))*(a^2*b^2) = -μ*(a-1)*(b-1)*(b-a)*(a*b+a+b) := by
    calc
      _ = Y*b^2*a^2*(a-1)-X*a^2*b^2*(b-1) := by ring
      _ = -μ*(a-1)*(b-1)*(b-a)*(a*b+a+b) := by rw [hy, hx]; ring
  have hX : 0 < X := by
    have hk : 0 < a^2+a+1 := by linarith only [sq_nonneg a, hp]
    have hh := mul_pos hm (mul_pos (sub_pos.mpr ha) hk)
    apply lt_of_not_ge
    intro h
    linarith only [hh, hx, mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg a)]
  refine ⟨he, hX, (div_lt_div_iff₀ hX (sub_pos.mpr ha)).2 ?_⟩
  have hn := mul_pos (mul_pos (mul_pos (mul_pos hm (sub_pos.mpr ha)) (sub_pos.mpr (ha.trans hab)))
    (sub_pos.mpr hab)) (add_pos (add_pos (mul_pos hp hq) hp) hq)
  apply lt_of_not_ge
  intro h
  have hd := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (sq_nonneg a) (sq_nonneg b))
  linarith only [hd, hn, he]

theorem mesh : Statement_mesh := by
  intro μ a b x A B X L hm ha hab hx hA hB hX hl
  have hb := ha.trans hab
  have he : (X-L)*(a^2*b^2*x^2) = μ*(x-a)*(b-x)*((a+b)*x+a*b) := by
    apply mul_right_cancel₀ (sub_pos.mpr hab).ne'
    calc
      _ = X*x^2*a^2*b^2*(b-a)-L*(b-a)*(a^2*b^2*x^2) := by ring
      _ = X*x^2*a^2*b^2*(b-a)-A*a^2*b^2*x^2*(b-x)-B*b^2*a^2*x^2*(x-a) := by
        rw [hl]
        ring
      _ = μ*(x-a)*(b-x)*((a+b)*x+a*b)*(b-a) := by rw [hA, hB, hX]; ring
  have hd := mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg x)
  have hp := add_pos (mul_pos (add_pos ha hb) hx) (mul_pos ha hb)
  refine ⟨he, ?_, ?_⟩
  · intro hl' hu
    have hk := mul_pos (mul_pos (mul_pos hm (sub_pos.mpr hl')) (sub_pos.mpr hu)) hp
    apply lt_of_not_ge
    intro h
    have hu' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd
    linarith only [hk, he, hu']
  · intro h
    have hk := mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hm (sub_pos.mpr (hab.trans h))) (sub_neg.mpr h)) hp
    apply lt_of_not_ge
    intro h'
    have hu := mul_nonneg (sub_nonneg.mpr h') hd
    linarith only [hk, he, hu]

theorem path : Statement_path := by
  intro a b c P Q R d U V _ hab hbc hu hv
  have he : U+V = -d*(c-a)/2 := by rw [hu, hv]; ring
  refine ⟨he, ?_⟩
  constructor
  · intro h
    have hh : d*(c-a) = 0 := by linarith only [he, h]
    exact (mul_eq_zero.mp hh).resolve_right (sub_pos.mpr (hab.trans hbc)).ne'
  · intro h
    rw [he, h]
    ring

theorem confinement : Statement_confinement := by
  intro μ x t q p S Z A _ hx ht _ _ hp hs hz
  have hu : μ*t = μ/x := by
    apply (eq_div_iff hx.ne').2
    calc
      _ = μ*(x*t) := by ring
      _ = μ := by rw [ht, mul_one]
  have hd : (Z-S)*x = q := by linarith only [hp, hs, hz]
  have he := (eq_div_iff hx.ne').2 hd
  refine ⟨by linarith only [hu, hp], by linarith only [he], (eq_div_iff hx.ne').2 ?_, ?_⟩
  · calc
      _ = -(A*((Z-S)*x)) := by ring
      _ = -(A*q) := by rw [hd]
  · intro h
    apply sub_pos.mp
    rw [he]
    exact div_pos h hx

theorem bound : Statement_bound := by
  intro l f h a A b hl hlf hfh ha haa hab
  have hA := lt_of_lt_of_le ha haa
  have hb := lt_of_lt_of_le hA hab
  have hf := hl.trans hlf
  have hx : l/b ≤ f/A := (div_le_div_iff₀ hb hA).2 (mul_le_mul hlf hab hA.le hf)
  have hy : f/A ≤ h/a := (div_le_div_iff₀ hA ha).2 (mul_le_mul hfh haa ha.le (hf.trans hfh))
  rw [neg_div]
  exact ⟨hx, hy, neg_le_neg hy, neg_le_neg hx⟩

theorem reciprocal : Statement_reciprocal := by
  intro μ x y S T C D hm hx hy hs ht hc hd
  have hp : 0 < x := by linarith only [hx]
  have he : y = 1/x := (eq_div_iff hp.ne').2 (by rw [mul_comm, hy])
  have hu : y < 1 := by rw [he, div_lt_iff₀ hp, one_mul]; exact hx
  have hq := mul_pos hp (sub_pos.mpr hx)
  have hT : 0 < T := by rw [ht]; exact mul_pos hm (by linarith only [hu, hx, hq])
  have hC : C = -T := by rw [hc, ht]; ring
  refine ⟨he, hC, by rw [hd, hs]; ring, ?_, hT, by linarith only [hC, hT]⟩
  calc
    T = μ*(x^2-(x*y)*y) := by rw [hy, one_mul, ht]
    _ = x*S := by rw [hs]; ring

theorem damage : Statement_damage := by
  intro a b p q hp hq
  constructor
  · rintro ⟨X, Y, hx, hy, h⟩
    linarith only [(abs_le.mp hx).1, (abs_le.mp hy).2, h]
  · intro h
    refine ⟨a-p, b+q, abs_le.mpr ?_, abs_le.mpr ?_, by linarith only [h]⟩
    · constructor <;> linarith only [hp]
    · constructor <;> linarith only [hq]

theorem zero : Statement_zero := by
  intro L d δ x y μ S T hl _ hx hy hm hX hY hs ht
  have he : x-y = δ*y/L := (eq_div_iff hl.ne').2 (by linarith only [hX, hY])
  have hc : (d-δ)/L*L = d-δ := (eq_div_iff hl.ne').1 rfl
  have hd : (S-T)*(x^2*y^2) = μ*(x-y)*(x^2*y^2+x+y) := by
    calc
      _ = S*x^2*y^2 - T*y^2*x^2 := by ring
      _ = μ*(x-y)*(x^2*y^2+x+y) := by rw [hs, ht]; ring
  refine ⟨he, (eq_div_iff hl.ne').2 ?_, hd, ?_⟩
  · linarith only [hc, hX]
  · intro h
    have hk : 0 < x-y := by rw [he]; exact div_pos (mul_pos h hy) hl
    have hp := mul_pos (mul_pos hm hk)
      (add_pos (add_pos (mul_pos (sq_pos_of_ne_zero hx.ne') (sq_pos_of_ne_zero hy.ne')) hx) hy)
    apply lt_of_not_ge
    intro h'
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h')
      (mul_nonneg (sq_nonneg x) (sq_nonneg y))
    linarith only [hd, hp, hh]

end
end LeapLib.Source.elastic384
