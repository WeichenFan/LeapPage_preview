import LeapLib.Research.Source.Generated.heat267

namespace LeapLib.Source.heat267
noncomputable section

theorem area : Statement_area := by
  intro k A d h l hd
  unfold slabPower
  constructor
  · ring
  · apply (div_eq_iff (mul_pos (show (0 : ℝ) < 1000 by norm_num) hd).ne').2
    calc
      k * A * (h - l) = k * A * (h - l) / d * d := (div_mul_cancel₀ _ hd.ne').symm
      _ = k * A * (h - l) / d / 1000 * (1000 * d) := by ring

theorem equal : Statement_equal := by
  intro G h l t hG
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro he
    have hp : 0 < 2 * G := mul_pos (by norm_num) hG
    have hx : h - t = t - l := mul_left_cancel₀ hp.ne' he
    linarith only [hx]
  · intro he
    rw [he]
    ring
  · ring

theorem series : Statement_series := by
  intro u v h l t hu hv
  rw [eq_div_iff (add_pos hu hv).ne']
  constructor <;> intro he <;> linarith only [he]

theorem parallel : Statement_parallel := by
  intro u v k A B d h l _
  unfold slabPower
  constructor <;> ring

theorem linear_k : Statement_linear_k := by
  intro a b h l
  have he : affinePrimitive a b h - affinePrimitive a b l =
      affineLaw a b ((h + l) / 2) * (h - l) := by
    unfold affinePrimitive affineLaw
    ring
  exact ⟨he, fun hne => (div_eq_iff (sub_ne_zero.mpr hne)).2 he⟩

theorem quadratic_k : Statement_quadratic_k := by
  intro G a b c h l
  unfold quadraticPrimitive affinePrimitive quadraticLaw
  ring

theorem segment : Statement_segment := by
  intro G k xs ys
  have he : midpointSum k (xs ++ ys) = midpointSum k xs + midpointSum k ys := by
    induction xs with
    | nil => simp [midpointSum]
    | cons p ps ih => simp only [List.cons_append, midpointSum, ih, add_assoc]
  rw [he, mul_add]

theorem bound : Statement_bound := by
  intro G x y z lo hi u v hG _ hxy hyz hlu huh hlv hvh
  have ha := sub_nonneg.mpr hxy
  have hb := sub_nonneg.mpr hyz
  rw [show z - x = (y - x) + (z - y) by ring, mul_add lo, mul_add hi]
  constructor
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hlu ha) (mul_le_mul_of_nonneg_right hlv hb)) hG.le
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right huh ha) (mul_le_mul_of_nonneg_right hvh hb)) hG.le

theorem enthalpy : Statement_enthalpy := by
  intro m a b x y z hm
  constructor
  · unfold affineLaw affinePrimitive
    ring
  · intro hzx hk
    rw [(linear_k a b z x).1]
    exact mul_neg_of_pos_of_neg hm (mul_neg_of_pos_of_neg hk (sub_neg.mpr hzx))

theorem calorimeter : Statement_calorimeter := by
  intro u v x y t hu hv
  rw [eq_div_iff (add_pos hu hv).ne']
  constructor <;> intro he <;> linarith only [he]

theorem threshold : Statement_threshold := by
  intro m c q x y hm hc
  rw [add_comm x, ← sub_le_iff_le_add, le_div_iff₀ (mul_pos hm hc), mul_comm (y - x)]

theorem branch : Statement_branch := by
  intro a b c d x j z s
  constructor
  · constructor <;> intro he <;> linarith only [he]
  · ring

theorem expansion : Statement_expansion := by
  intro b c x
  constructor <;> ring

theorem reference : Statement_reference := by
  intro L M N e f hL _ hM hN
  rw [hN, hM]
  constructor
  · apply (div_eq_iff hL.ne').2
    ring
  · rw [sub_eq_iff_eq_add]
    apply (div_eq_iff hL.ne').2
    ring

theorem residual : Statement_residual := by
  intro L r τ hL
  constructor
  · ring
  · rw [abs_mul, abs_of_pos hL, le_div_iff₀ hL, mul_comm]

theorem uncertainty : Statement_uncertainty := by
  intro r u τ _ _ hgap e he
  apply lt_of_not_ge
  intro hsmall
  have hr : |r| ≤ τ + u := by
    obtain ⟨he₁, he₂⟩ := abs_le.mp he
    obtain ⟨hr₁, hr₂⟩ := abs_le.mp hsmall
    apply abs_le.mpr
    constructor <;> linarith
  exact (not_lt_of_ge hr) hgap

end
end LeapLib.Source.heat267
