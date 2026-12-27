import LeapLib.Research.Source.Generated.capillary415

namespace LeapLib.Source.capillary415
noncomputable section

theorem laplace : Statement_laplace := by
  intro a r W P B ha hr hw hp hb
  have h : P*r = 2*W := by
    apply mul_right_cancel₀ (mul_pos ha hr).ne'
    linarith only [hp]
  have he : B = W/r := (eq_div_iff hr.ne').2 (by linarith only [hb])
  refine ⟨(eq_div_iff hr.ne').2 h, by rw [he]; exact div_pos hw hr, ?_⟩
  apply mul_right_cancel₀ hr.ne'
  linarith only [hb, h]

theorem balance : Statement_balance := by
  intro r s W D H J z hr hrs hw hd hh hj
  have hs := hr.trans hrs
  have h₁ : H = 2*W/(D*r) := by
    apply (eq_div_iff (mul_pos hd hr).ne').2
    apply mul_right_cancel₀ hr.ne'
    linarith only [hh]
  have h₂ : J = 2*W/(D*s) := by
    apply (eq_div_iff (mul_pos hd hs).ne').2
    apply mul_right_cancel₀ hs.ne'
    linarith only [hj]
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [h₁, h₂, div_lt_div_iff₀ (mul_pos hd hs) (mul_pos hd hr)]
    linarith only [mul_pos (mul_pos hw hd) (sub_pos.mpr hrs)]
  · have h : 2*W/s < 2*W/r :=
      (div_lt_div_iff₀ hs hr).2 (by linarith only [mul_pos hw (sub_pos.mpr hrs)])
    linarith only [h]

theorem contact : Statement_contact := by
  intro k c d H J hk hh hj
  rw [hh, hj]
  exact ⟨by ring, ⟨fun h => (mul_eq_zero.mp h).resolve_left hk.ne',
    fun h => by rw [h, mul_zero]⟩, fun hc hd => ⟨mul_neg_of_pos_of_neg hk hc, mul_pos hk hd⟩⟩

theorem inclined : Statement_inclined := by
  intro H s x hh hs hu h
  have he := (eq_div_iff hs.ne').2 h
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [he, le_div_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_left hu hh.le]
  · constructor
    · intro hx
      rw [hx] at h
      apply mul_left_cancel₀ hh.ne'
      linarith only [h]
    · intro ho
      rw [ho, mul_one] at h
      exact h
  · intro hf
    rw [hf] at h
    exact ⟨by linarith only [h], by linarith only [h]⟩

theorem coupled : Statement_coupled := by
  intro r W D m H S _ _ hd hm hh hs
  constructor
  · apply (eq_div_iff (mul_pos hd hm).ne').2
    calc
      _ = H*D*(2*m*S)/2 := by ring
      _ = H*D*r*W/2 := by rw [hs]; ring
      _ = W^2 := by rw [hh]; ring
  · intro k _
    constructor
    · calc
        _ = H*D*r*k := by ring
        _ = 2*(k*W) := by rw [hh]; ring
    · calc
        _ = 2*m*S*k^2 := by ring
        _ = (k*W)*(k*r) := by rw [hs]; ring

theorem separation : Statement_separation := by
  intro E m S r W he _ _ hr hw hs
  have h : E*r^2 = 4*m*S := by
    calc
      _ = E*r*r := by ring
      _ = 4*m*S := by rw [hw]; linarith only [hs]
  refine ⟨(eq_div_iff he.ne').2 (by linarith only [h]), by linarith only [hw], ?_⟩
  intro x
  have iff₁ : E*x^2 = 4*m*S ↔ x = r ∨ x = -r := by
    constructor
    · intro hx
      have hf : (x-r)*(x+r) = 0 := by
        apply mul_left_cancel₀ he.ne'
        linarith only [h, hx]
      rcases mul_eq_zero.mp hf with hl | hu
      · exact Or.inl (by linarith only [hl])
      · exact Or.inr (by linarith only [hu])
    · intro hx
      rcases hx with hx | hx
      · rw [hx, h]
      · rw [hx]
        linarith only [h]
  exact ⟨iff₁, fun hp hx => (iff₁.mp hx).resolve_right (by intro hu; linarith only [hp, hr, hu])⟩

theorem flux : Statement_flux := by
  intro a r m W L P Q v S ha hr hm hw _ hp hq hv hs
  have h : L*v*(4*m) = W*r := by
    apply mul_right_cancel₀ (mul_pos ha (pow_pos hr 2)).ne'
    calc
      _ = 8*m*L*Q/2 := by rw [hv]; ring
      _ = a*r^3*(P*r)/2 := by rw [hq]; ring
      _ = W*r*(a*r^2) := by rw [hp]; ring
  have hd : 0 < 4*m := by linarith only [hm]
  have he := (eq_div_iff hd.ne').2 h
  have hpos : 0 < L*v := by rw [he]; exact div_pos (mul_pos hw hr) hd
  refine ⟨he, (eq_div_iff (by linarith only [hm] : 2*m ≠ 0)).2 ?_, ?_⟩
  · rw [hs]
    linarith only [h]
  · linarith only [hs, hpos]

theorem concave : Statement_concave := by
  intro x y z a hx hy hz ha h₁ h₂
  have hxy : x < y := by
    apply lt_of_not_ge
    intro bad
    linarith only [h₁, ha, mul_nonneg (sub_nonneg.mpr bad) (add_nonneg hx hy)]
  have hyz : y < z := by
    apply lt_of_not_ge
    intro bad
    linarith only [h₂, ha, mul_nonneg (sub_nonneg.mpr bad) (add_nonneg hy hz)]
  refine ⟨hxy, hyz, ?_⟩
  apply lt_of_not_ge
  intro bad
  have h : 0 ≤ x+z-2*y := by linarith only [bad]
  have k : 0 ≤ x+z+2*y := by linarith only [hx, hy, hz]
  linarith only [h₁, h₂, mul_nonneg h k, sq_pos_of_ne_zero (sub_pos.mpr (hxy.trans hyz)).ne']

theorem baseline : Statement_baseline := by
  intro t u S b x y ht htu hx hy
  have hp := sub_pos.mpr htu
  have hq := add_pos_of_pos_of_nonneg (pow_pos ht 2) (sq_nonneg u)
  have h₁ : x/t*t = x := (eq_div_iff ht.ne').1 rfl
  have h₂ : (t*x+u*y)/(t^2+u^2)*(t^2+u^2) = t*x+u*y := (eq_div_iff hq.ne').1 rfl
  refine ⟨(div_eq_iff hp.ne').2 ?_, (div_eq_iff hp.ne').2 ?_,
    (eq_div_iff ht.ne').2 ?_, (eq_div_iff hq.ne').2 ?_⟩
  · rw [hx, hy]
    ring
  · rw [hx, hy]
    ring
  · linarith only [h₁, hx]
  · calc
      _ = (t*x+u*y)/(t^2+u^2)*(t^2+u^2)-S*(t^2+u^2) := by ring
      _ = b*(t+u) := by rw [h₂, hx, hy]; ring

theorem timing : Statement_timing := by
  intro t u d S x y hs _ hdt _ hx hy
  constructor
  · intro htu
    have hp := sub_pos.mpr htu
    have hq : 0 < y-x := by
      rw [hx, hy]
      linarith only [mul_pos hs hp]
    refine ⟨(eq_div_iff hp.ne').2 ?_, (eq_div_iff hq.ne').2 ?_⟩ <;> rw [hx, hy] <;> ring
  · intro he
    refine ⟨by linarith only [hdt], by linarith only [hdt], ?_, ?_⟩
    · rw [hx]
      ring
    · rw [hy, he]
      ring

theorem offset : Statement_offset := by
  intro x y t u e d S _ hxy htu h
  have hp := sub_pos.mpr htu
  have hh : (u+d)-(t+d) = u-t := by ring
  rw [hh]
  have hc : ((y+e)^2-(x+e)^2)/(u-t)*(u-t) = (y+e)^2-(x+e)^2 :=
    (eq_div_iff hp.ne').1 rfl
  refine ⟨(eq_div_iff hp.ne').2 (by linarith only [h, hc]), ?_⟩
  rw [div_eq_iff hp.ne']
  constructor
  · intro he
    have hz : e*(y-x) = 0 := by linarith only [h, he]
    exact (mul_eq_zero.mp hz).resolve_right (sub_pos.mpr hxy).ne'
  · intro he
    rw [he]
    linarith only [h]

theorem viscosity : Statement_viscosity := by
  intro k t X m n a b u v hk ht hX hm hmn ha hb hu hv
  have hn := hm.trans hmn
  have hh : b = k*t/n := (eq_div_iff hn.ne').2 (by linarith only [hb])
  have hg : u = m*X/k := (eq_div_iff hk.ne').2 (by linarith only [hu])
  have hbp : 0 < b := by rw [hh]; exact div_pos (mul_pos hk ht) hn
  have hup : 0 < u := by rw [hg]; exact div_pos (mul_pos hm hX) hk
  have h : v*m = n*u := by
    apply mul_left_cancel₀ hk.ne'
    calc
      _ = k*v*m := by ring
      _ = n*(k*u) := by rw [hv, hu]; ring
      _ = k*(n*u) := by ring
  refine ⟨(div_eq_div_iff hbp.ne' hm.ne').2 (by linarith only [ha, hb]),
    (div_eq_div_iff hup.ne' hm.ne').2 h, ?_, ?_⟩
  · apply lt_of_not_ge
    intro bad
    linarith only [ha, hb, mul_le_mul_of_nonneg_left bad hm.le, mul_lt_mul_of_pos_right hmn hbp]
  · apply lt_of_not_ge
    intro bad
    linarith only [hu, hv, mul_le_mul_of_nonneg_left bad hk.le, mul_lt_mul_of_pos_right hmn hX]

theorem limits : Statement_limits := by
  intro a x b c y d l t h ha hax hxb hbc hcy hyd hl hlt hth
  have hx := ha.trans hax
  have hb := hx.trans hxb
  have hc := lt_of_le_of_lt hb hbc
  have hy := hc.le.trans hcy
  have ht := lt_of_lt_of_le hl hlt
  have hh := lt_of_lt_of_le ht hth
  have mon : ∀ u v : ℚ, 0 ≤ u → u ≤ v → u^2 ≤ v^2 := by
    intro u v hu huv
    linarith only [mul_nonneg (sub_nonneg.mpr huv) (add_nonneg hu (hu.trans huv))]
  have hp : 0 < c^2-b^2 := by
    have k : 0 < c+b := by linarith only [hc, hb]
    linarith only [mul_pos (sub_pos.mpr hbc) k]
  have h₁ : c^2-b^2 ≤ y^2-x^2 := by linarith only [mon x b hx hxb, mon c y hc.le hcy]
  have h₂ : y^2-x^2 ≤ d^2-a^2 := by linarith only [mon a x ha hax, mon y d hy hyd]
  have lo : (c^2-b^2)/h ≤ (y^2-x^2)/t := by
    apply (div_le_div_iff₀ hh ht).2
    linarith only [mul_le_mul_of_nonneg_right h₁ hh.le, mul_le_mul_of_nonneg_left hth hp.le]
  have hi : (y^2-x^2)/t ≤ (d^2-a^2)/l := by
    apply (div_le_div_iff₀ ht hl).2
    linarith only [mul_le_mul_of_nonneg_right h₂ ht.le,
      mul_le_mul_of_nonneg_left hlt (hp.le.trans h₁)]
  have rev : (x^2-y^2)/t = -((y^2-x^2)/t) := by rw [← neg_div]; ring
  exact ⟨lo, hi, by rw [rev]; exact neg_le_neg hi, by rw [rev]; exact neg_le_neg lo, div_pos hp hh⟩

theorem criterion : Statement_criterion := by
  intro q e b hq he hb
  have hh : |(q+e)-q| ≤ e :=
    abs_le.mpr ⟨by linarith only [he], by linarith only [he]⟩
  have hl : |(q-e)-q| ≤ e :=
    abs_le.mpr ⟨by linarith only [he], by linarith only [he]⟩
  have h₀ : q-e < 0 → |0-q| ≤ e := by
    intro h
    exact abs_le.mpr ⟨by linarith only [h], by linarith only [hq, he]⟩
  have hu := add_nonneg hq he
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h
    by_cases hpos : 0 ≤ q-e
    · exact h (q-e) hpos hl
    · have bad := h 0 (le_refl 0) (h₀ (lt_of_not_ge hpos))
      linarith only [bad, hb]
  · intro h x _ hx
    linarith only [h, (abs_le.mp hx).1]
  · intro h
    exact h (q+e) hu hh
  · intro h x _ hx
    linarith only [h, (abs_le.mp hx).2]
  · intro h₁ h₂
    by_cases hpos : 0 ≤ q-e
    · exact ⟨q-e, q+e, hpos, hl, h₁, hu, hh, h₂⟩
    · exact ⟨0, q+e, le_refl 0, h₀ (lt_of_not_ge hpos), hb, hu, hh, h₂⟩

theorem scaling : Statement_scaling := by
  intro t x y z ht hx hy hz
  constructor
  · intro h
    rcases h with ⟨S, _, ha, hb, hc⟩
    have h₁ : (y-2*x)*(y+2*x) = 0 := by linarith only [ha, hb]
    have h₂ : (z-3*x)*(z+3*x) = 0 := by linarith only [ha, hc]
    have h₃ : 0 < y+2*x := by linarith only [hx, hy]
    have h₄ : 0 < z+3*x := by linarith only [hx, hz]
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right h₃.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right h₄.ne')⟩
  · intro h
    have he : x^2/t*t = x^2 := (eq_div_iff ht.ne').1 rfl
    refine ⟨x^2/t, div_pos (pow_pos hx 2) ht, he.symm, ?_, ?_⟩
    · rw [h.1]
      linarith only [he]
    · rw [h.2]
      linarith only [he]

theorem fixedstep : Statement_fixedstep := by
  intro x a u v hx ha hu hv
  have hh : u^2 = a^2/x^2 := by
    apply (eq_div_iff (pow_pos hx 2).ne').2
    rw [← hu]
    ring
  have he : v = 2*u := by
    apply mul_right_cancel₀ hx.ne'
    linarith only [hu, hv]
  refine ⟨by linarith only [hu, hh], div_pos (pow_pos ha 2) (pow_pos hx 2), ?_⟩
  rw [he]
  linarith only [hu, hh]

theorem splitstep : Statement_splitstep := by
  intro x a u v w hx ha hu hv hw
  have half : 0 < a/2 := by linarith only [ha]
  have hp : 0 < v := by rw [(eq_div_iff hx.ne').2 hv]; exact div_pos half hx
  have hq : 0 < w := by
    rw [(eq_div_iff (add_pos hx hp).ne').2 hw]
    exact div_pos half (add_pos hx hp)
  have hs : w < v := by
    apply lt_of_not_ge
    intro bad
    linarith only [hv, hw, mul_pos hq hp, mul_le_mul_of_nonneg_right bad hx.le]
  have he : u = 2*v := by
    apply mul_right_cancel₀ hx.ne'
    linarith only [hu, hv]
  have herr : (x+v+w)^2-(x^2+2*a) = v^2+w^2 := by linarith only [hv, hw]
  refine ⟨hq, hs, herr, by rw [herr]; exact add_pos (pow_pos hp 2) (pow_pos hq 2), ?_⟩
  rw [herr, he]
  linarith only [hv, mul_pos (sub_pos.mpr hs) (add_pos hp hq), pow_pos hp 2]

theorem invariant : Statement_invariant := by
  intro x S h k b _ hs _ _ hxb
  have he : (b-x)/S*S = b-x := (eq_div_iff hs.ne').1 rfl
  refine ⟨by ring, div_nonneg (sub_nonneg.mpr hxb) hs.le, by linarith only [he], ?_⟩
  rw [div_le_iff₀ hs]
  constructor <;> intro ht <;> linarith only [ht]

theorem gravity : Statement_gravity := by
  intro P D H B L u v hd hh hb hl hp hu hv
  have h := mul_pos hb hl
  have h₁ : u = P/(B*L) := (eq_div_iff h.ne').2 (by linarith only [hu])
  have h₂ : v = (P-D*L)/(B*L) := (eq_div_iff h.ne').2 (by linarith only [hv])
  have hpos : 0 < u := by rw [h₁, hp]; exact div_pos (mul_pos hd hh) h
  refine ⟨hpos, (div_eq_div_iff hpos.ne' hh.ne').2 ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ h.ne'
    calc
      _ = B*L*v*H := by ring
      _ = (H-L)*(B*L*u) := by rw [hv, hu, hp]; ring
      _ = B*L*((H-L)*u) := by ring
  · constructor
    · intro hz
      rw [hz, hp] at hv
      apply mul_left_cancel₀ hd.ne'
      linarith only [hv]
    · intro hz
      rw [hz, hp] at h₂
      rw [h₂, sub_self, zero_div]
  · intro hs
    refine ⟨?_, ?_⟩
    · rw [h₂, hp]
      exact div_pos (sub_pos.mpr (mul_lt_mul_of_pos_left hs hd)) h
    · apply lt_of_not_ge
      intro bad
      linarith only [hu, hv, mul_le_mul_of_nonneg_left bad h.le, mul_pos hd hl]
  · intro hs
    apply lt_of_not_ge
    intro bad
    linarith only [hp, hv, mul_lt_mul_of_pos_left hs hd, mul_nonneg h.le bad]

theorem porous : Statement_porous := by
  intro k m f L P q v S hk hm hf _ _ hp hq hv hs
  have h := mul_pos hm hf
  have hh : S*(m*f) = 2*k*P := by
    rw [hv] at hq
    rw [hs]
    linarith only [hq]
  have he := (eq_div_iff h.ne').2 hh
  have hpos : 0 < S := by
    rw [he]
    exact div_pos (mul_pos (mul_pos (by norm_num) hk) hp) h
  refine ⟨he, ?_, ?_⟩
  · intro h₁
    linarith only [mul_lt_mul_of_pos_right h₁ hpos]
  · intro r W _ h₁ h₂
    apply (eq_div_iff (by linarith only [hm] : 2*m ≠ 0)).2
    apply mul_right_cancel₀ hf.ne'
    calc
      _ = 2*(S*(m*f)) := by ring
      _ = 8*k*P/2 := by rw [hh]; ring
      _ = f*r*(P*r)/2 := by rw [h₁]; ring
      _ = W*r*f := by rw [h₂]; ring

theorem bundle : Statement_bundle := by
  intro r s k x y E M hr hrs hk hx hy he hm
  have hs := hr.trans hrs
  have h := add_pos (pow_pos hr 2) (pow_pos hs 2)
  have hne : x-y ≠ 0 := by
    intro hd
    have hu := sub_eq_zero.mp hd
    rw [hu] at hx
    linarith only [hx, hy, mul_lt_mul_of_pos_left hrs hk]
  have hgap : E-M^2 = r^2*s^2*(x-y)^2/(r^2+s^2)^2 := by
    apply (eq_div_iff (pow_pos h 2).ne').2
    calc
      _ = E*(r^2+s^2)*(r^2+s^2)-(M*(r^2+s^2))^2 := by ring
      _ = r^2*s^2*(x-y)^2 := by rw [he, hm]; ring
  refine ⟨(eq_div_iff h.ne').2 ?_, hgap, ?_⟩
  · rw [he, hx, hy]
    ring
  · apply sub_pos.mp
    rw [hgap]
    exact div_pos (mul_pos (mul_pos (pow_pos hr 2) (pow_pos hs 2)) (sq_pos_of_ne_zero hne))
      (pow_pos h 2)

theorem stepped : Statement_stepped := by
  intro A B P Q q ha hb hp hQ hq
  have hh := add_pos ha hb
  have hu : 0 < Q := by rw [(eq_div_iff hh.ne').2 hQ]; exact div_pos hp hh
  have he : q-Q = Q*A/B := (eq_div_iff hb.ne').2 (by linarith only [hQ, hq])
  refine ⟨hu, sub_pos.mp ?_, he, ?_⟩
  · rw [he]
    exact div_pos (mul_pos hu ha) hb
  · intro h
    rw [h] at hQ
    apply mul_right_cancel₀ hb.ne'
    linarith only [hQ, hq]

theorem evaporate : Statement_evaporate := by
  intro K b L v _ hb hl h
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff hb.ne']
    constructor
    · intro hz
      rw [hz] at h
      linarith only [h]
    · intro hz
      apply mul_right_cancel₀ hl.ne'
      linarith only [h, hz]
  · rw [lt_div_iff₀ hb]
    constructor
    · intro hu
      linarith only [mul_pos hu hl, h]
    · intro hu
      apply lt_of_not_ge
      intro bad
      linarith only [hu, h, mul_nonpos_of_nonpos_of_nonneg bad hl.le]
  · rw [div_lt_iff₀ hb]
    constructor
    · intro hu
      linarith only [mul_neg_of_neg_of_pos hu hl, h]
    · intro hu
      apply lt_of_not_ge
      intro bad
      linarith only [hu, h, mul_nonneg bad hl.le]

theorem streak : Statement_streak := by
  intro p w f h g k A B hp hw hf hf1 hh _ _ _ ha hb
  have hu := mul_pos hp hw
  have ha' : A = p*w*(f*h) := by rw [ha]; ring
  have hb' : B = p*w*(g*k) := by rw [hb]; ring
  refine ⟨(div_eq_iff hu.ne').2 (by rw [ha]; ring), ?_, by linarith only [hf],
    by linarith only [hf], by linarith only [hf, hf1], by linarith only [hh], by rw [ha]; ring⟩
  rw [ha', hb']
  exact ⟨mul_left_cancel₀ hu.ne', fun he => by rw [he]⟩

end
end LeapLib.Source.capillary415
