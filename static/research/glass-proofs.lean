import LeapLib.Research.Source.Generated.glass321

namespace LeapLib.Source.glass321
noncomputable section

theorem phase : Statement_phase := by
  intro c l n h v hc hl hln hnh he
  have hn := lt_of_lt_of_le hl hln
  have hv : v = c / n := (eq_div_iff hn.ne').2 (by rw [mul_comm v n, he])
  rw [hv]
  exact ⟨rfl, div_pos hc hn, div_le_div_of_nonneg_left hc.le hn hnh,
    div_le_div_of_nonneg_left hc.le hl hln⟩

theorem bend : Statement_bend := by
  intro a b s t ha hb hs _ he
  have ht : t = a * s / b := (eq_div_iff hb.ne').2 (by rw [mul_comm t b, he])
  rw [ht]
  refine ⟨rfl, div_nonneg (mul_nonneg ha.le hs) hb.le, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hb, one_mul]
  · intro hp h
    rw [div_lt_iff₀ hb, mul_comm s b]
    exact mul_lt_mul_of_pos_right h hp
  · intro hp h
    rw [lt_div_iff₀ hb, mul_comm s b]
    exact mul_lt_mul_of_pos_right h hp
  · intro h
    rw [h, mul_zero, zero_div]

theorem critical : Statement_critical := by
  intro a b s t ha hb _ hs ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, div_lt_iff₀ hb, lt_div_iff₀ ha, one_mul, mul_comm s a]
  · rw [ht, div_eq_iff hb.ne', eq_div_iff ha.ne', one_mul, mul_comm s a]
  · rw [ht, lt_div_iff₀ hb, div_lt_iff₀ ha, one_mul, mul_comm s a]
  · intro h
    refine ⟨div_pos hb ha, ?_⟩
    rw [div_lt_iff₀ ha, one_mul]
    exact h
  · intro hab
    have hp := mul_le_mul_of_nonneg_left hs ha.le
    rw [mul_one] at hp
    constructor
    · rw [ht, div_le_iff₀ hb, one_mul]
      exact le_trans hp hab
    · constructor
      · intro h
        rw [ht, div_eq_iff hb.ne', one_mul] at h
        have he : a = b := by linarith only [hp, h, hab]
        refine ⟨he, ?_⟩
        apply mul_left_cancel₀ ha.ne'
        rw [h, mul_one, he]
      · intro h
        rw [ht, h.1, h.2, mul_one, div_self hb.ne']

theorem reciprocal : Statement_reciprocal := by
  intro a b s t z ha hb hs hs' hab ht hz
  have h : t = a * s / b := (eq_div_iff hb.ne').2 (by rw [mul_comm t b, ht])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h]
    exact div_nonneg (mul_nonneg ha.le hs) hb.le
  · rw [h, div_lt_iff₀ hb, one_mul]
    exact hab
  · have hm := mul_lt_mul_of_pos_left hs' ha
    rw [mul_one] at hm
    rw [ht]
    exact hm
  · apply mul_left_cancel₀ ha.ne'
    rw [hz, ht]

theorem stack : Statement_stack := by
  intro n a b s x y t hn ha hb hs _ hna hnb hx hy ht
  have hu : x = n * s / a := (eq_div_iff ha.ne').2 (by rw [mul_comm x a, hx])
  have hv : y = n * s / b := (eq_div_iff hb.ne').2 (by rw [mul_comm y b, hy, hx])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact div_nonneg (mul_nonneg hn.le hs) ha.le
  · rw [hu, div_lt_iff₀ ha, one_mul]
    exact hna
  · rw [hv]
    exact div_nonneg (mul_nonneg hn.le hs) hb.le
  · rw [hv, div_lt_iff₀ hb, one_mul]
    exact hnb
  · apply mul_left_cancel₀ hn.ne'
    rw [ht, hy, hx]

theorem turn : Statement_turn := by
  intro a b c s x y ha hb hc _ _ _ _ hx hy
  have he : y - x = a * s * (b - c) / (b * c) := by
    apply (eq_div_iff (mul_pos hb hc).ne').2
    calc
      _ = b * (c * y) - c * (b * x) := by ring
      _ = _ := by rw [hy, hx]; ring
  refine ⟨he, ?_, ?_⟩
  · intro hs h
    apply sub_pos.mp
    rw [he]
    exact div_pos (mul_pos (mul_pos ha hs) (sub_pos.mpr h)) (mul_pos hb hc)
  · intro h
    apply sub_eq_zero.mp
    rw [he, h, mul_zero, zero_mul, zero_div]

theorem indexband : Statement_indexband := by
  intro l a h u b w s t hl hla hah hu hub hbw hs _ ht
  have ha := lt_of_lt_of_le hl hla
  have hb := lt_of_lt_of_le hu hub
  have hw := lt_of_lt_of_le hb hbw
  have hlow : l * s / w ≤ t := by
    rw [ht]
    calc
      _ ≤ l * s / b := div_le_div_of_nonneg_left (mul_nonneg hl.le hs) hb hbw
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hla hs) hb.le
  have hhigh : t ≤ h * s / u := by
    rw [ht]
    calc
      _ ≤ a * s / u := div_le_div_of_nonneg_left (mul_nonneg ha.le hs) hu hub
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hah hs) hu.le
  refine ⟨hlow, hhigh, ?_, ?_⟩
  · intro h'
    apply lt_of_le_of_lt hhigh
    rw [div_lt_iff₀ hu, one_mul]
    exact h'
  · intro h'
    refine lt_of_lt_of_le ?_ hlow
    rw [lt_div_iff₀ hw, one_mul]
    exact h'

theorem estimate : Statement_estimate := by
  intro a b s t ha _ hs _ _ _ he
  constructor
  · intro hz
    have h : a * s = 0 := by rw [he, hz, mul_zero]
    constructor
    · apply mul_left_cancel₀ ha.ne'
      rw [h, mul_zero]
    · intro k _
      rw [h, hz, mul_zero]
  · intro ht
    have hr : b / a = s / t := (div_eq_div_iff ha.ne' ht.ne').2 (by rw [mul_comm s a, he])
    refine ⟨hr, ?_⟩
    intro S T u v m hm hT hS hV
    have hp := lt_of_lt_of_le hm hT
    have hr' := (eq_div_iff ht.ne').1 hr
    have hu : S / T * T = S := (eq_div_iff hp.ne').1 rfl
    have hdiff : (S / T - b / a) * (T * t) = t * (S - s) - s * (T - t) := by
      calc
        _ = (S / T * T) * t - (b / a * t) * T := by ring
        _ = _ := by rw [hu, hr']; ring
    obtain ⟨hl, hh⟩ := abs_le.mp hS
    obtain ⟨hn, hx⟩ := abs_le.mp hV
    have hk : |t * (S - s) - s * (T - t)| ≤ t * u + s * v := by
      apply abs_le.mpr
      constructor
      · have hl' := mul_le_mul_of_nonneg_left hl ht.le
        have hx' := mul_le_mul_of_nonneg_left hx hs
        rw [mul_neg] at hl'
        linarith only [hl', hx']
      · have hh' := mul_le_mul_of_nonneg_left hh ht.le
        have hn' := mul_le_mul_of_nonneg_left hn hs
        rw [mul_neg] at hn'
        linarith only [hh', hn']
    apply (le_div_iff₀ (mul_pos hm ht)).2
    calc
      _ ≤ |S / T - b / a| * (T * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT ht.le) (abs_nonneg _)
      _ = |(S / T - b / a) * (T * t)| := by rw [abs_mul, abs_of_pos (mul_pos hp ht)]
      _ ≤ _ := by rw [hdiff]; exact hk

theorem parallelpath : Statement_parallelpath := by
  intro s c d e x y hs hc _ _ _ hx hy
  have h : (y - x) * c = e * s := by rw [sub_mul, hx, hy]; ring
  have he : |y - x| * c = |e| * s := by
    calc
      _ = |(y - x) * c| := by rw [abs_mul, abs_of_pos hc]
      _ = _ := by rw [h, abs_mul, abs_of_nonneg hs]
  refine ⟨(eq_div_iff hc.ne').2 hx, (eq_div_iff hc.ne').2 h, he, ?_⟩
  intro hcs hn
  apply lt_of_not_ge
  intro bad
  have hm := mul_le_mul_of_nonneg_right bad hc.le
  have hv := mul_lt_mul_of_pos_left hcs (abs_pos.mpr hn)
  rw [he] at hm
  exact (not_le_of_gt hv) hm

theorem power : Statement_power := by
  intro I x y P hI hx _ hP
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have hsq : x ^ 2 ≤ 1 := by
    have hm := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + x by linarith only [hl])
    ring_nf at hm
    linarith only [hm]
  rw [hP]
  refine ⟨mul_nonneg hI.le (sq_nonneg x), ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hsq hI.le
    rw [mul_one] at h
    exact h
  · constructor
    · intro h
      have he := mul_left_cancel₀ hI.ne' h
      have hz : (x - y) * (x + y) = 0 := by
        calc
          _ = x ^ 2 - y ^ 2 := by ring
          _ = 0 := by rw [he, sub_self]
      rcases mul_eq_zero.mp hz with h₁ | h₂
      · exact Or.inl (sub_eq_zero.mp h₁)
      · exact Or.inr (by linarith only [h₂])
    · intro h
      rcases h with h₁ | h₂
      · rw [h₁]
      · rw [h₂]; ring

theorem analyzer : Statement_analyzer := by
  intro I q x y g e X Y hI hq hq' _ hx hy hX hY
  have hs : x + y = I := by rw [hx, hy]; ring
  have hd : x - y = I * (2 * q - 1) := by rw [hx, hy]; ring
  have hsum : X + Y = g * I + e * (x - y) := by rw [hX, hY, hx, hy]; ring
  have hdiff : X - Y = g * (x - y) + e * I := by rw [hX, hY, hx, hy]; ring
  have hb : |x - y| ≤ I := by
    have hx' : 0 ≤ x := by rw [hx]; exact mul_nonneg hI hq
    have hy' : 0 ≤ y := by rw [hy]; exact mul_nonneg hI (sub_nonneg.mpr hq')
    apply abs_le.mpr
    constructor <;> linarith only [hx', hy', hs]
  refine ⟨hs, hd, hsum, hdiff, ?_⟩
  have herr : X + Y - g * I = e * (x - y) := by rw [hsum]; ring
  rw [herr, abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem threefilters : Statement_threefilters := by
  intro I x y M P Z hI hxy hM hP hZ
  have hz : Z = 0 := by rw [hZ]; ring
  have hy : y ^ 2 = 1 - x ^ 2 := by linarith only [hxy]
  have he : P = I * x ^ 2 * (1 - x ^ 2) := by rw [hP, hM, hy]
  refine ⟨hz, he, ?_, ?_⟩
  · have hgap : I / 4 - P = I * (x ^ 2 - 1 / 2) ^ 2 := by rw [he]; ring
    apply sub_nonneg.mp
    rw [hgap]
    exact mul_nonneg hI.le (sq_nonneg _)
  · intro h₁ h₂
    have hv : P = 144 / 625 * I := by rw [hP, hM, h₁, h₂]; ring
    refine ⟨hv, ?_⟩
    rw [hz, hv]
    exact mul_pos (by norm_num) hI

theorem brewster : Statement_brewster := by
  intro a b S C T U ha hb hsum he hT hU
  have hd := add_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  have hs : S * (a ^ 2 + b ^ 2) = b ^ 2 := by
    calc
      _ = a ^ 2 * S + b ^ 2 * S := by ring
      _ = b ^ 2 * (S + C) := by rw [he]; ring
      _ = _ := by rw [hsum, mul_one]
  have hc : C * (a ^ 2 + b ^ 2) = a ^ 2 := by
    calc
      _ = a ^ 2 * C + b ^ 2 * C := by ring
      _ = a ^ 2 * (S + C) := by rw [← he]; ring
      _ = _ := by rw [hsum, mul_one]
  have hs' := (eq_div_iff hd.ne').2 hs
  have hc' := (eq_div_iff hd.ne').2 hc
  have hgap : S - 1 / 2 = (b ^ 2 - a ^ 2) / (2 * (a ^ 2 + b ^ 2)) := by
    have htwo : (0 : ℚ) < 2 := by norm_num
    apply (eq_div_iff (mul_pos htwo hd).ne').2
    calc
      _ = 2 * (S * (a ^ 2 + b ^ 2)) - (a ^ 2 + b ^ 2) := by ring
      _ = _ := by rw [hs]; ring
  refine ⟨hs', hc', hT.trans hc', hU.trans hs', hgap, ?_⟩
  intro h
  rw [h, sub_self, zero_div] at hgap
  have h₁ := sub_eq_zero.mp hgap
  have h₂ : C = 1 / 2 := by linarith only [hsum, h₁]
  exact ⟨h₁, h₂, hT.trans h₂, hU.trans h₁⟩

theorem abbe : Statement_abbe := by
  intro D F C z hD _ _
  have h : F + z - (C + z) = F - C := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    refine ⟨div_pos (sub_pos.mpr hD) (sub_pos.mpr hc), ?_, ?_⟩
    · rw [h]
    · rw [h]; ring
  · intro hf
    apply lt_of_not_ge
    intro bad
    have hn := mul_nonpos_of_nonneg_of_nonpos bad (sub_nonpos.mpr hf.le)
    have hd : (D - 1) / (F - C) * (F - C) = D - 1 :=
      (eq_div_iff (sub_ne_zero.mpr hf.ne)).1 rfl
    rw [hd] at hn
    linarith only [hn, hD]
  · intro hf v bad
    rw [hf, sub_self, mul_zero] at bad
    linarith only [hD, bad]

theorem calibration : Statement_calibration := by
  intro A B u w n m hB hu hw hn hm
  have hp : 0 < w := by rw [hw]; exact mul_pos (by norm_num) hu
  have he : B / u ^ 2 = 1000000 * B / w ^ 2 := by
    apply (div_eq_div_iff (sq_pos_of_pos hu).ne' (sq_pos_of_pos hp).ne').2
    rw [hw]
    ring
  have h : n = A + 1000000 * B / w ^ 2 := by rw [hn, he]
  have hc : n - A = 1000000 * (m - A) := by rw [h, hm]; ring
  refine ⟨h, hc, ?_⟩
  have hpos : 0 < m - A := by
    rw [hm, add_sub_cancel_left]
    exact div_pos hB (sq_pos_of_pos hp)
  linarith only [hc, hpos]

theorem printed : Statement_printed := by
  intro x y h k p q hh _
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · intro h'
      constructor <;> linarith only [h'.1, h'.2]
    · intro h'
      constructor <;> linarith only [h'.1, h'.2]
  · intro hp hq
    obtain ⟨lp, up⟩ := abs_le.mp hp
    obtain ⟨lq, uq⟩ := abs_le.mp hq
    obtain ⟨ld, ud⟩ := abs_le.mp (show |x - y| ≤ |x - y| from le_rfl)
    apply abs_le.mpr
    constructor <;> linarith only [lp, up, lq, uq, ld, ud]
  · refine ⟨x - h / 4, x + h / 4, ?_, abs_lt.mpr ?_, abs_lt.mpr ?_⟩
    · intro bad
      linarith only [hh, bad]
    · constructor <;> linarith only [hh]
    · constructor <;> linarith only [hh]

end
end LeapLib.Source.glass321
