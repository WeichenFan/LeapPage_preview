import LeapLib.Research.Source.Generated.diffusion429

namespace LeapLib.Source.diffusion429
noncomputable section

theorem flux : Statement_flux := by
  intro k A h d L R f P E hk ha hh hd hf hp he
  have hu : E = k*A*d*(L-R)/h := by
    apply (eq_div_iff hh.ne').2
    calc
      _ = d*A*(f*h) := by rw [he, hp]; ring
      _ = k*A*d*(L-R) := by rw [hf]; ring
  have pos := mul_pos (mul_pos hk ha) hd
  refine ⟨hu, ?_, ?_, ?_⟩
  · rw [hu, lt_div_iff₀ hh]
    constructor
    · intro h₁
      apply lt_of_not_ge
      intro bad
      linarith only [h₁, mul_le_mul_of_nonneg_left bad pos.le]
    · intro h₁
      linarith only [mul_lt_mul_of_pos_left h₁ pos]
  · rw [hu, div_eq_iff hh.ne']
    constructor
    · intro hz
      apply mul_left_cancel₀ pos.ne'
      linarith only [hz]
    · intro hz
      rw [hz]
      ring
  · rw [hu, div_lt_iff₀ hh]
    constructor
    · intro h₁
      apply lt_of_not_ge
      intro bad
      linarith only [h₁, mul_le_mul_of_nonneg_left bad pos.le]
    · intro h₁
      linarith only [mul_lt_mul_of_pos_left h₁ pos]

theorem balance : Statement_balance := by
  intro k A h d n D G B r L C R U _ ha hh _ hn hD hG hB hr hu
  have hb : 0 < B := by rw [hB]; exact mul_pos (mul_pos hn ha) hh
  have he : B*r = d*G := by
    apply mul_right_cancel₀ hh.ne'
    calc
      _ = n*A*(r*h^2) := by rw [hB]; ring
      _ = d*((D*n)*A) := by rw [hr]; ring
      _ = d*G*h := by rw [hD, ← hG]; ring
  have h₁ : U = C+r*(L-2*C+R) := by
    apply mul_left_cancel₀ hb.ne'
    calc
      _ = B*C+B*(U-C) := by ring
      _ = B*C+d*G*(L-2*C+R) := by rw [hu]; ring
      _ = B*(C+r*(L-2*C+R)) := by rw [← he]; ring
  exact ⟨he, h₁, by rw [h₁]; ring⟩

theorem «constant» : Statement_constant := by
  intro r L C R z
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem convexity : Statement_convexity := by
  intro m M L C R r U hl hL hc hC hr hR ha hb hu
  have h : 0 ≤ 1-2*r := by linarith only [hb]
  constructor
  · linarith only [hu, mul_le_mul_of_nonneg_left hl ha, mul_le_mul_of_nonneg_left hc h,
      mul_le_mul_of_nonneg_left hr ha]
  · linarith only [hu, mul_le_mul_of_nonneg_left hL ha, mul_le_mul_of_nonneg_left hC h,
      mul_le_mul_of_nonneg_left hR ha]

theorem necessary : Statement_necessary := by
  intro r
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have h₁ := h 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    have h₂ := h 0 1 0 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
  · intro h L C R hl hc hr
    have hm : 0 ≤ 1-2*r := by linarith only [h.2]
    linarith only [mul_nonneg h.1 hl, mul_nonneg hm hc, mul_nonneg h.1 hr]
  · intro h
    linarith only [h]
  · intro h
    linarith only [h]

theorem sensitivity : Statement_sensitivity := by
  intro r e B he hb
  have bound : ∀ a t : ℚ, |t| ≤ e → |a*t| ≤ |a| * e := by
    intro a t ht
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg a)
  have hit : ∀ a : ℚ, ∃ t : ℚ, |t| ≤ e ∧ a*t = |a| * e := by
    intro a
    by_cases h : 0 ≤ a
    · exact ⟨e, le_of_eq (abs_of_nonneg he), by rw [abs_of_nonneg h]⟩
    · have hn := lt_of_not_ge h
      exact ⟨-e, le_of_eq (by rw [abs_neg, abs_of_nonneg he]), by rw [abs_of_neg hn]; ring⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z hx hy hz
    have X := abs_le.mp (bound r x hx)
    have Y := abs_le.mp (bound (1-2*r) y hy)
    have Z := abs_le.mp (bound r z hz)
    exact abs_le.mpr ⟨by linarith only [X.1, Y.1, Z.1, hb], by linarith only [X.2, Y.2, Z.2, hb]⟩
  · rcases hit r with ⟨x, hx, hx'⟩
    rcases hit (1-2*r) with ⟨y, hy, hy'⟩
    exact ⟨x, y, hx, hy, by linarith only [hx', hy', hb]⟩
  · intro hl hu
    have h : 0 ≤ 1-2*r := by linarith only [hu]
    rw [hb, abs_of_nonneg hl, abs_of_nonneg h]
    ring
  · intro hp h
    rcases h with hl | hu
    · have h₁ : 0 ≤ 1-2*r := by linarith only [hl]
      rw [hb, abs_of_neg hl, abs_of_nonneg h₁]
      linarith only [mul_neg_of_neg_of_pos hl hp]
    · have h₁ : 1-2*r < 0 := by linarith only [hu]
      have h₂ : 0 ≤ r := by linarith only [hu]
      rw [hb, abs_of_nonneg h₂, abs_of_neg h₁]
      linarith only [mul_neg_of_neg_of_pos h₁ hp]

theorem insulated : Statement_insulated := by
  intro L C R r U V W T hu hv hw
  refine ⟨by linarith only [hu, hv, hw], by linarith only [hu, hv, hw], ?_⟩
  intro hr hT
  linarith only [hu, hv, hw, mul_pos hr (sub_pos.mpr hT)]

theorem pairwise : Statement_pairwise := by
  intro a b q r s x y X Y _ _ hq hr hs hx hy
  have h₁ : a*(x-X) = q*(x-y) := by rw [hx, ← hr]; ring
  have h₂ : b*(Y-y) = q*(x-y) := by rw [hy, ← hs]; ring
  exact ⟨h₁, h₂, by linarith only [h₁, h₂], by rw [hx, hy]; ring,
    fun h => mul_pos hq (sub_pos.mpr h)⟩

theorem ordering : Statement_ordering := by
  intro a b q r s x y X Y ha hb hq hr hs hxy hx hy
  have hd := sub_pos.mpr hxy
  have rat : Y ≤ X ↔ r+s ≤ 1 := by
    constructor
    · intro h
      apply le_of_not_gt
      intro bad
      linarith only [hx, hy, h, mul_lt_mul_of_pos_right bad hd]
    · intro h
      linarith only [hx, hy, mul_le_mul_of_nonneg_right h hd.le]
  have rel : (r+s)*(a*b) = q*(a+b) := by
    calc
      _ = (a*r)*b+(b*s)*a := by ring
      _ = q*(a+b) := by rw [hr, hs]; ring
  have pos := mul_pos ha hb
  have h₁ : a*(x-X) = q*(x-y) := by rw [hx, ← hr]; ring
  have h₂ : b*(Y-y) = q*(x-y) := by rw [hy, ← hs]; ring
  refine ⟨rat, ?_, ?_⟩
  · rw [rat]
    constructor
    · intro h
      linarith only [rel, mul_le_mul_of_nonneg_right h pos.le]
    · intro h
      apply le_of_not_gt
      intro bad
      linarith only [rel, h, mul_lt_mul_of_pos_right bad pos]
  · constructor
    · intro h
      constructor
      · apply le_of_not_gt
        intro bad
        linarith only [h₁, mul_le_mul_of_nonneg_left h.1 ha.le, mul_lt_mul_of_pos_right bad hd]
      · apply le_of_not_gt
        intro bad
        linarith only [h₂, mul_le_mul_of_nonneg_left h.2.2.2 hb.le, mul_lt_mul_of_pos_right bad hd]
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply le_of_not_gt
        intro bad
        linarith only [h₁, mul_le_mul_of_nonneg_right h.1 hd.le, mul_lt_mul_of_pos_left bad ha]
      · apply le_of_not_gt
        intro bad
        linarith only [h₁, mul_nonneg hq hd.le, mul_lt_mul_of_pos_left bad ha]
      · apply le_of_not_gt
        intro bad
        linarith only [h₂, mul_nonneg hq hd.le, mul_lt_mul_of_pos_left bad hb]
      · apply le_of_not_gt
        intro bad
        linarith only [h₂, mul_le_mul_of_nonneg_right h.2 hd.le, mul_lt_mul_of_pos_left bad hb]

theorem dissipation : Statement_dissipation := by
  intro a b x y X Y m t V W ha hb hxy ht hm he hd hv hw
  have iden : ∀ u v : ℚ, a*u+b*v = (a+b)*m →
      (a+b)*(a*(u-m)^2+b*(v-m)^2) = a*b*(u-v)^2 := by
    intro u v h
    calc
      _ = a*b*(u-v)^2+(a*u+b*v-(a+b)*m)^2 := by ring
      _ = a*b*(u-v)^2 := by rw [h, sub_self]; ring
  have h₁ : (a+b)*V = a*b*(x-y)^2 := by rw [hv]; exact iden x y hm.symm
  have h₂ : (a+b)*W = a*b*(X-Y)^2 := by rw [hw]; exact iden X Y (he.trans hm.symm)
  have hp := add_pos ha hb
  have hpos : 0 < V := by
    have hu : V = a*b*(x-y)^2/(a+b) := (eq_div_iff hp.ne').2 (by linarith only [h₁])
    rw [hu]
    exact div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) hp
  have err : W-V = -t*(2-t)*V := by
    apply mul_left_cancel₀ hp.ne'
    calc
      _ = (a+b)*W-(a+b)*V := by ring
      _ = -t*(2-t)*((a+b)*V) := by rw [h₂, h₁, hd]; ring
      _ = (a+b)*(-t*(2-t)*V) := by ring
  have weak : W ≤ V ↔ t ≤ 2 := by
    constructor
    · intro h
      apply le_of_not_gt
      intro bad
      have ht' : 0 < t := by linarith only [bad]
      linarith only [err, h, mul_pos (mul_pos ht' (sub_pos.mpr bad)) hpos]
    · intro h
      linarith only [err, mul_nonneg (mul_nonneg ht (sub_nonneg.mpr h)) hpos.le]
  refine ⟨hpos, err, weak, ?_⟩
  constructor
  · intro h
    have hh := weak.mp h.le
    constructor
    · apply lt_of_not_ge
      intro bad
      have h₀ : t = 0 := by linarith only [bad, ht]
      rw [h₀] at err
      linarith only [err, h]
    · apply lt_of_not_ge
      intro bad
      have h₀ : t = 2 := by linarith only [bad, hh]
      rw [h₀] at err
      linarith only [err, h]
  · intro h
    linarith only [err, mul_pos (mul_pos h.1 (sub_pos.mpr h.2)) hpos]

theorem «interface» : Statement_interface := by
  intro a b L R I Q ha hb hl hr
  have hp := add_pos ha hb
  have h : Q = a*b*(L-R)/(a+b) := by
    apply (eq_div_iff hp.ne').2
    calc
      _ = Q*b+Q*a := by ring
      _ = (a*(L-I))*b+Q*a := by rw [hl]
      _ = a*b*(L-R) := by rw [hr]; ring
  refine ⟨(eq_div_iff hp.ne').2 (by linarith only [hl, hr]), h, ?_⟩
  intro hu
  have hq : 0 < Q := by rw [h]; exact div_pos (mul_pos (mul_pos ha hb) (sub_pos.mpr hu)) hp
  refine ⟨?_, ?_, hq⟩
  · apply lt_of_not_ge
    intro bad
    linarith only [hr, hq, mul_le_mul_of_nonneg_left bad hb.le]
  · apply lt_of_not_ge
    intro bad
    linarith only [hl, hq, mul_le_mul_of_nonneg_left bad ha.le]

theorem harmonic : Statement_harmonic := by
  intro a b ha hb
  have h := add_pos ha hb
  have hd : 0 < 2*(a+b) := by linarith only [h]
  have hc : 2*a*b/(a+b)*(a+b) = 2*a*b := (eq_div_iff h.ne').1 rfl
  have err : (a+b)/2-2*a*b/(a+b) = (a-b)^2/(2*(a+b)) :=
    (eq_div_iff hd.ne').2 (by linarith only [hc])
  refine ⟨err, sub_nonneg.mp ?_, ?_⟩
  · rw [err]
    exact div_nonneg (sq_nonneg (a-b)) hd.le
  · constructor
    · intro hlt he
      rw [he] at err
      have hz : (b-b)^2/(2*(b+b)) = 0 := by rw [sub_self]; norm_num
      rw [hz] at err
      rw [he] at hlt
      linarith only [err, hlt]
    · intro hne
      apply sub_pos.mp
      rw [err]
      exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hd

theorem resistance : Statement_resistance := by
  intro a b D u v J ha hb hd hu hv hj
  have h := add_pos_of_pos_of_nonneg ha hb
  have hp : 0 < v := by rw [(eq_div_iff h.ne').2 hv]; exact div_pos hd h
  have he : u-v = D*b/(a*(a+b)) := by
    apply (eq_div_iff (mul_pos ha h).ne').2
    calc
      _ = u*a*(a+b)-v*(a+b)*a := by ring
      _ = D*b := by rw [hu, hv]; ring
  refine ⟨hp, by rw [hj]; exact mul_nonneg hp.le hb, he, ?_⟩
  constructor
  · intro hpos
    refine ⟨sub_pos.mp ?_, by rw [hj]; exact mul_pos hp hpos⟩
    rw [he]
    exact div_pos (mul_pos hd hpos) (mul_pos ha h)
  · intro hx
    apply lt_of_not_ge
    intro bad
    linarith only [hx.2, hj, mul_le_mul_of_nonneg_left bad hp.le]

theorem mesh : Statement_mesh := by
  intro h D d e n m hh hD hd hn hr
  have hs : 0 < h/2 := by linarith only [hh]
  have h₁ := pow_pos hs 2
  have h₂ := pow_pos hh 2
  have he : e = d/4 := by
    apply mul_left_cancel₀ (mul_pos hD h₂).ne'
    rw [div_eq_div_iff h₁.ne' h₂.ne'] at hr
    linarith only [hr]
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [he]
    constructor
    · intro h
      apply mul_right_cancel₀ hd.ne'
      linarith only [h]
    · intro h
      rw [h]
      ring
  · exact mul_lt_mul_of_pos_left (by linarith only [he, hd]) hn
  · have hc : D*d/h^2*h^2 = D*d := (eq_div_iff h₂.ne').1 rfl
    apply (div_eq_iff h₁.ne').2
    linarith only [hc]

theorem wave : Statement_wave := by
  intro r a L C R U _ _ h hu
  have he : U = (1-4*r*a)*C := by
    calc
      _ = C+r*((L+R)-2*C) := by rw [hu]; ring
      _ = (1-4*r*a)*C := by rw [h]; ring
  exact ⟨he, fun h₀ => by rw [he, h₀]; ring, fun h₁ => by rw [he, h₁]; ring⟩

theorem endpoint : Statement_endpoint := by
  intro r
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have hu := abs_le.mp (h 1 (by norm_num) (by norm_num))
    exact ⟨by linarith only [hu.2], by linarith only [hu.1]⟩
  · intro h a ha hu
    exact abs_le.mpr ⟨by linarith only [h.2, mul_le_mul_of_nonneg_left hu h.1],
      by linarith only [mul_nonneg h.1 ha]⟩
  · intro hl hr a ha hu
    exact abs_lt.mpr ⟨by linarith only [hr, mul_le_mul_of_nonneg_left hu hl.le],
      by linarith only [mul_pos hl ha]⟩
  · intro hr
    rw [hr]
    norm_num

theorem damping : Statement_damping := by
  intro r hr
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    linarith only [h 1 (by norm_num) (by norm_num)]
  · intro h a _ hu
    linarith only [h, mul_le_mul_of_nonneg_left hu hr]
  · intro hl hu
    exact ⟨by linarith only [hu], by linarith only [hl]⟩
  · intro h
    linarith only [h]

theorem «backward» : Statement_backward := by
  intro x y B C hx hxy hb hc
  have hp : 0 < 1+x := by linarith only [hx]
  have hq : 0 < 1+y := by linarith only [hxy, hx]
  have hh : B = 1/(1+x) := (eq_div_iff hp.ne').2 (by linarith only [hb])
  have he : C = 1/(1+y) := (eq_div_iff hq.ne').2 (by linarith only [hc])
  refine ⟨hh, by rw [he]; exact div_pos (by norm_num) hq, ?_, ?_, ?_⟩
  · rw [he, hh, div_lt_div_iff₀ hq hp]
    linarith only [hxy]
  · rw [hh, div_le_iff₀ hp]
    linarith only [hx]
  · rw [hh, div_eq_iff hp.ne']
    constructor <;> intro h <;> linarith only [h]

theorem trapezoid : Statement_trapezoid := by
  intro x T hx ht
  have hp : 0 < 2+x := by linarith only [hx]
  have he : T = (2-x)/(2+x) := (eq_div_iff hp.ne').2 (by linarith only [ht])
  refine ⟨he, abs_le.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [he, le_div_iff₀ hp]
    linarith only [hx]
  · rw [he, div_le_iff₀ hp]
    linarith only [hx]
  · intro h
    rw [he]
    exact abs_lt.mpr ⟨(lt_div_iff₀ hp).2 (by linarith only [h]),
      (div_lt_iff₀ hp).2 (by linarith only [h])⟩
  · rw [he, div_lt_iff₀ hp]
    constructor <;> intro h <;> linarith only [h]
  · intro h
    rw [he, h]
    norm_num

theorem gaps : Statement_gaps := by
  intro x F B T hx hf hb ht
  have hp : 0 < 1+x := by linarith only [hx]
  have hq : 0 < 2+x := by linarith only [hx]
  have hr := mul_pos hp hq
  have h₁ : B-F = x^2/(1+x) := by
    apply (eq_div_iff hp.ne').2
    rw [hf]
    linarith only [hb]
  have h₂ : T-F = x^2/(2+x) := by
    apply (eq_div_iff hq.ne').2
    rw [hf]
    linarith only [ht]
  have h₃ : B-T = x^2/((1+x)*(2+x)) := by
    apply (eq_div_iff hr.ne').2
    calc
      _ = B*(1+x)*(2+x)-T*(2+x)*(1+x) := by ring
      _ = x^2 := by rw [hb, ht]; ring
  have hs := pow_pos hx 2
  refine ⟨h₁, h₂, h₃, sub_pos.mp ?_, sub_pos.mp ?_, ?_⟩
  · rw [h₂]
    exact div_pos hs hq
  · rw [h₃]
    exact div_pos hs hr
  · intro hu
    have h : (1+x)*(2+x) ≤ 6 := by
      linarith only [hu, mul_le_mul_of_nonneg_left hu hx.le]
    rw [h₃, h₂, h₁]
    refine ⟨(le_div_iff₀ hr).2 ?_, (le_div_iff₀ hq).2 ?_, (div_le_iff₀ hp).2 ?_⟩
    · linarith only [mul_le_mul_of_nonneg_left h hs.le]
    · linarith only [mul_le_mul_of_nonneg_left hu hs.le, hs]
    · linarith only [mul_pos hs hx]

theorem twosteps : Statement_twosteps := by
  intro x C F H _ hf hh
  have he : H-F = x^2*C/4 := by rw [hh, hf]; ring
  refine ⟨he, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have hz : x^2*C = 0 := by linarith only [he, h]
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ((mul_eq_zero.mp hz).resolve_left (sq_pos_of_ne_zero hx).ne')
  · intro h
    rcases h with hx | hc
    · rw [hx] at he
      linarith only [he]
    · rw [hc] at he
      linarith only [he]
  · intro M hM
    refine ⟨M+1, by ring, ?_⟩
    have hp : 0 ≤ F+(M+1)-F := by linarith only [hM]
    rw [abs_of_nonneg hp]
    linarith only [hM]

theorem manufactured : Statement_manufactured := by
  intro p q v x t D h d r L C R _ _ _ hr hl hc hu
  have hs : L-2*C+R = 2*v*h^2 := by rw [hl, hc, hu]; ring
  refine ⟨hs, ?_⟩
  calc
    _ = C+2*v*(r*h^2) := by rw [hs]; ring
    _ = p+q*x+v*(x^2+2*D*(t+d)) := by rw [hr, hc]; ring

theorem quartic : Statement_quartic := by
  intro v h D d r U T hv hh _ _ hr he hu ht
  have h₁ : U = 2*v*r*h^4 := by rw [hu]; ring
  have h₂ : T = 12*v*r^2*h^4 := by
    calc
      _ = 12*v*(D*d)^2 := by rw [ht]; ring
      _ = 12*v*r^2*h^4 := by rw [he]; ring
  have h₃ : U-T = 2*v*h^4*r*(1-6*r) := by rw [h₁, h₂]; ring
  have hp := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℚ) < 2) hv) (pow_pos hh 4)) hr
  refine ⟨h₁, h₂, h₃, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have hz := (mul_eq_zero.mp (h₃.symm.trans (sub_eq_zero.mpr h))).resolve_left hp.ne'
    linarith only [hz]
  · intro h
    rw [h] at h₃
    linarith only [h₃]
  · intro h
    rw [h₃]
    exact mul_pos hp (by linarith only [h])

theorem identification : Statement_identification := by
  intro h d D Z C U e hh hd _ hu
  constructor
  · intro hz
    rw [hz, mul_zero] at hu
    have hc := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right (pow_pos hh 2).ne')
    refine ⟨hc, ?_⟩
    intro B _
    rw [hc, hz]
    ring
  · intro hz
    have hn := mul_ne_zero hd.ne' hz
    have he : D = (U-C)*h^2/(d*Z) := (eq_div_iff hn).2 (by linarith only [hu])
    have hc : (U+e-C)*h^2/(d*Z)*(d*Z) = (U+e-C)*h^2 := (eq_div_iff hn).1 rfl
    have hf : e*h^2/(d*Z)*(d*Z) = e*h^2 := (eq_div_iff hn).1 rfl
    refine ⟨he, (eq_div_iff hn).2 (by linarith only [hu, hc]), ?_⟩
    have hp : d*(Z/2) ≠ 0 := by
      intro bad
      apply hn
      linarith only [bad]
    apply (div_eq_iff hp).2
    linarith only [hf]

end
end LeapLib.Source.diffusion429
