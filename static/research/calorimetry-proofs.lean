import LeapLib.Research.Source.Generated.thermal395

namespace LeapLib.Source.thermal395
noncomputable section

theorem origin : Statement_origin := by
  intro x y r s
  refine ⟨by ring, by ring, ?_⟩
  constructor <;> intro h <;> linarith only [h]

theorem units : Statement_units := by
  intro C M n d c m hc hm _ he hw
  have h : c = 1000*C/M := (eq_div_iff hm.ne').2 (by linarith only [he])
  have h' : c = 1000*(C/M) := by rw [h]; ring
  refine ⟨h, h', ?_, ?_⟩
  · linarith only [h', div_pos hc hm]
  · calc
      _ = n*(c*(M/1000))*d := by rw [hw]; ring
      _ = n*C*d := by rw [he]

theorem affine : Statement_affine := by
  intro a b t x y H _ _ hh
  rw [hh]
  constructor <;> ring

theorem bias : Statement_bias := by
  intro a b d H hb hd _ _ hh
  have hp := mul_pos hb (sq_pos_of_ne_zero hd)
  exact ⟨by linarith only [hh], by linarith only [hh, hp],
    by linarith only [hh], by linarith only [hh, hp]⟩

theorem midpoint : Statement_midpoint := by
  intro c b d u hb hd hc
  have hp := mul_pos hb (sq_pos_of_ne_zero hd.ne')
  have hq := mul_pos hp hd
  exact ⟨by linarith only [hc, mul_nonneg hb.le (sq_nonneg u)], by linarith only [hp],
    by ring, by ring, by linarith only [hq]⟩

theorem secant : Statement_secant := by
  intro a b w u H L hb hw hu huw hH hL
  have he : L = a*u+b*w*u/2 := by
    apply mul_right_cancel₀ hw.ne'
    rw [hL]
    ring
  have hd : L-H = b*u*(w-u)/2 := by rw [he, hH]; ring
  have hp := mul_nonneg (mul_nonneg hb hu) (sub_nonneg.mpr huw)
  have hq := mul_nonneg hb (sq_nonneg (w-2*u))
  refine ⟨hd, by linarith only [hp, hd], by linarith only [hq, hd], ?_⟩
  intro h
  rw [hd, h]
  ring

theorem averaging : Statement_averaging := by
  intro d e A B M hd he hm
  have hp := add_pos hd he
  have h : 2*(d+e)*(M-(A+B)/2) = (d-e)*(A-B) := by linarith only [hm]
  have hq : 0 < 2*(d+e) := by linarith only [hp]
  refine ⟨(eq_div_iff hp.ne').2 hm, h, ?_⟩
  constructor
  · intro hh
    have hz : (d-e)*(A-B) = 0 := by rw [← h, hh, sub_self, mul_zero]
    rcases mul_eq_zero.mp hz with h' | h'
    · exact Or.inl (sub_eq_zero.mp h')
    · exact Or.inr (sub_eq_zero.mp h')
  · intro hh
    have hz : (d-e)*(A-B) = 0 := by
      rcases hh with h' | h'
      · rw [h', sub_self, zero_mul]
      · rw [h', sub_self, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (h.trans hz)).resolve_left hq.ne')

theorem derivative : Statement_derivative := by
  intro X Y c u v p q w D hw _ _ hu hv hd
  have hc : (Y-X)/w*w = Y-X := (eq_div_iff hw.ne').1 rfl
  have he : D-(Y-X)/w = (v-u)/w := by
    apply (eq_div_iff hw.ne').2
    rw [sub_mul, hc]
    linarith only [hd]
  refine ⟨he, ?_, ?_⟩
  · rw [he, abs_le, ← neg_div, div_le_div_iff₀ hw hw, div_le_div_iff₀ hw hw]
    constructor
    · apply mul_le_mul_of_nonneg_right _ hw.le
      linarith only [(abs_le.mp hu).2, (abs_le.mp hv).1]
    · apply mul_le_mul_of_nonneg_right _ hw.le
      linarith only [(abs_le.mp hu).1, (abs_le.mp hv).2]
  · intro h
    apply (eq_div_iff hw.ne').2
    linarith only [hd, h]

theorem inverse : Statement_inverse := by
  intro x y H A B _ hh ha hab hl hu
  have hb := lt_of_lt_of_le ha hab
  have hL : H/B ≤ y-x := (div_le_iff₀ hb).2 (by linarith only [hu])
  have hU : y-x ≤ H/A := (le_div_iff₀ ha).2 (by linarith only [hl])
  exact ⟨sub_pos.mp (lt_of_lt_of_le (div_pos hh hb) hL),
    by linarith only [hL], by linarith only [hU]⟩

theorem plateau : Statement_plateau := by
  intro x t y A B L u v H _ _ _ _ _ hl _ huv _ hh
  have hp := mul_pos (sub_pos.mpr huv) hl
  exact ⟨by linarith only [hh], by linarith only [hp], hp, by ring⟩

theorem balance : Statement_balance := by
  intro A B x y t ha hb _ hxy he
  have hp := add_pos ha hb
  have ht : t = (A*x+B*y)/(A+B) := (eq_div_iff hp.ne').2 (by linarith only [he])
  refine ⟨ht, ?_, ?_, ?_⟩
  · rw [ht, lt_div_iff₀ hp]
    linarith only [mul_lt_mul_of_pos_left hxy hb]
  · rw [ht, div_lt_iff₀ hp]
    linarith only [mul_lt_mul_of_pos_left hxy ha]
  · intro z hz
    apply mul_right_cancel₀ hp.ne'
    linarith only [he, hz]

theorem vessel : Statement_vessel := by
  intro n h C e r F D hn hc _ he hf hd
  have hu : F/n*n = F := (eq_div_iff hn.ne').1 rfl
  have hv : (F-D)/n*n = F-D := (eq_div_iff hn.ne').1 rfl
  have ha : F/n-h = C/n := by
    apply (eq_div_iff hn.ne').2
    rw [sub_mul, hu]
    linarith only [hf]
  have hb : (F-D)/n-h = -e/n := by
    apply (eq_div_iff hn.ne').2
    rw [sub_mul, hv]
    linarith only [hf, hd]
  refine ⟨ha, sub_pos.mp (by rw [ha]; exact div_pos hc hn),
    (div_eq_iff hn.ne').2 (by linarith only [hf]), hb, ?_⟩
  rw [hb, abs_le, ← neg_div, div_le_div_iff₀ hn hn, div_le_div_iff₀ hn hn]
  constructor
  · exact mul_le_mul_of_nonneg_right (neg_le_neg (abs_le.mp he).2) hn.le
  · apply mul_le_mul_of_nonneg_right _ hn.le
    linarith only [(abs_le.mp he).1]

theorem pairs : Statement_pairs := by
  intro h c e X Y hx hy
  refine ⟨by rw [hx, hy]; ring, by rw [hx, hy]; ring, ?_, ?_⟩
  · intro hz
    rw [hx, hy, hz]
    ring
  · intro r hr
    exact ⟨h+2*r, by ring, by linarith only [hr]⟩

theorem scale : Statement_scale := by
  intro x y H k c _ hxy hh hk
  have he : (k*y+c)-(k*x+c) = k*(y-x) := by ring
  have hd := sub_pos.mpr hxy
  have hp := mul_pos hk hd
  have ht : H/(k*(y-x))*(k*(y-x)) = H := (eq_div_iff hp.ne').1 rfl
  have hx : H/(y-x)*(y-x) = H := (eq_div_iff hd.ne').1 rfl
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    apply (eq_div_iff hk.ne').2
    apply mul_right_cancel₀ hd.ne'
    rw [mul_assoc, ht, hx]
  · intro h
    rw [he, div_lt_div_iff₀ hp hd]
    exact mul_lt_mul_of_pos_left (by linarith only [mul_lt_mul_of_pos_right h hd]) hh

theorem isolate : Statement_isolate := by
  intro h w e r hh hw he hr
  have hd := add_pos (mul_pos hh hw) he
  have hp : 0 < r := by rw [hr]; exact div_pos (mul_pos hw he) hd
  have hu : r < w := by
    rw [hr, div_lt_iff₀ hd]
    linarith only [mul_pos hh (sq_pos_of_ne_zero hw.ne')]
  refine ⟨hp, hu, by ring, mul_pos hh hp, ?_⟩
  have hk := (eq_div_iff hd.ne').1 hr
  apply lt_of_not_ge
  intro bad
  have hl := mul_le_mul_of_nonneg_right bad hw.le
  linarith only [hl, hk, mul_pos hp he]

theorem entropy : Statement_entropy := by
  intro x y u v A B hx hxy hxu huy hxv hvy ha hb
  have hy := hx.trans hxy
  have hu := lt_of_lt_of_le hx hxu
  have hv := lt_of_lt_of_le hx hxv
  have h₁ : A/y ≤ A/u := (div_le_div_iff₀ hy hu).2 (mul_le_mul_of_nonneg_left huy ha)
  have h₂ : B/y ≤ B/v := (div_le_div_iff₀ hy hv).2 (mul_le_mul_of_nonneg_left hvy hb)
  have h₃ : A/u ≤ A/x := (div_le_div_iff₀ hu hx).2 (mul_le_mul_of_nonneg_left hxu ha)
  have h₄ : B/v ≤ B/x := (div_le_div_iff₀ hv hx).2 (mul_le_mul_of_nonneg_left hxv hb)
  rw [add_div, add_div]
  exact ⟨add_le_add h₁ h₂, add_le_add h₃ h₄⟩

theorem sweep : Statement_sweep := by
  intro a b h k F R _ hb hh hk hf hr
  have he : F+R = -b*(h^2+k^2) := by rw [hf, hr]; ring
  have hp := mul_pos hb (add_pos (sq_pos_of_ne_zero hh.ne') (sq_pos_of_ne_zero hk.ne'))
  exact ⟨he, by linarith only [he, hp], by ring⟩

theorem reproduce : Statement_reproduce := by
  intro h d e c hd he hc
  have hp : 0 < e+d := by linarith only [he, hd]
  have hh := mul_pos (sub_pos.mpr he) hp
  refine ⟨by ring, by linarith only [hh], by ring, ?_, ?_, lt_of_lt_of_le he hc⟩
  · have hl : h-d-h ≤ 0 := by linarith only [hd]
    have hu : 0 ≤ h+d-h := by linarith only [hd]
    rw [abs_of_nonpos hl, abs_of_nonneg hu]
    ring
  · have hl : 0 ≤ h-d+c-h := by linarith only [he, hc]
    have hu : 0 ≤ h+d+c-h := by linarith only [hd, he, hc]
    rw [abs_of_nonneg hl, abs_of_nonneg hu]
    ring

theorem domain : Statement_domain := by
  intro x w A B C _ hw hb ha he
  have h : C = 2*B-A := by
    apply mul_right_cancel₀ hw.ne'
    linarith only [he]
  exact ⟨by linarith only [hb, ha], h, by linarith only [h, ha]⟩

theorem correction : Statement_correction := by
  intro X c k n r H J _ hn hh hj
  have he : H-J = (k-1)*c/n := by rw [hh, hj]; ring
  refine ⟨he, ?_, by rw [hh]; ring⟩
  constructor
  · intro h
    have hz := (eq_div_iff hn.ne').1 he
    rw [h, sub_self, zero_mul] at hz
    rcases mul_eq_zero.mp hz.symm with h' | h'
    · exact Or.inl (sub_eq_zero.mp h')
    · exact Or.inr h'
  · intro h
    apply sub_eq_zero.mp
    rcases h with h' | h'
    · rw [he, h', sub_self, zero_mul, zero_div]
    · rw [he, h', mul_zero, zero_div]

theorem conditioning : Statement_conditioning := by
  intro a b m n d e X Y hd he hx hy
  refine ⟨?_, ?_, ?_⟩
  · intro h
    linarith only [hd, he, h]
  · intro h
    have hn := sub_ne_zero.mpr (Ne.symm h)
    refine ⟨(eq_div_iff hn).2 ?_, (eq_div_iff hn).2 ?_⟩
    · rw [hx, hy]
      ring
    · rw [hx, hy]
      ring
  · intro h
    have heq : X = Y := by rw [hx, hy, h]
    refine ⟨heq, ?_⟩
    intro k
    rw [heq, h]
    constructor <;> ring

theorem defect : Statement_defect := by
  intro X Y d e p q _ _
  constructor
  · rintro ⟨M, h₁, h₂⟩
    have hx := abs_le.mp h₁
    have hy := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩
  · intro h
    have hl := abs_le.mp h
    refine ⟨((X-d)+(Y-e))/2, abs_le.mpr ?_, abs_le.mpr ?_⟩
    · constructor <;> linarith only [hl.1, hl.2]
    · constructor <;> linarith only [hl.1, hl.2]

theorem closure : Statement_closure := by
  intro x y z u v w p q r _ _ _ hu hv hw
  have hx := abs_le.mp hu
  have hy := abs_le.mp hv
  have hz := abs_le.mp hw
  exact ⟨by ring, by ring, abs_le.mpr
    ⟨by linarith only [hx.1, hy.1, hz.2], by linarith only [hx.2, hy.2, hz.1]⟩⟩

theorem model : Statement_model := by
  intro d e a b hd he ha
  have hp := mul_pos hd ha
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff he.ne']
    constructor <;> intro h <;> linarith only [h]
  · intro h
    have hb : b < 0 := by
      apply lt_of_not_ge
      intro h'
      linarith only [mul_nonneg he.le h', h, hp]
    have hn := mul_neg_of_pos_of_neg he hb
    refine ⟨hb, hp, ?_⟩
    rw [abs_of_nonneg hp.le, abs_of_nonpos hn.le]
    linarith only [h]

end
end LeapLib.Source.thermal395
