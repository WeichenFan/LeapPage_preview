import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite lifting-line coefficients. k represents π times aspect ratio.
   The first coefficient a fixes CL = k*a. The list [A₂, ..., Aₙ]
   starts at weight 2, with one slot per order including any zeros. -/
namespace LeapLib.Source.wingDrag
noncomputable section

def weighted : List ℝ → ℝ → ℝ
  | [], _ => 0
  | b :: rest, n => n*b^2 + weighted rest (n+1)

def Statement_modes : Prop :=
  ∀ rest : List ℝ, ∀ n : ℝ, 0 < n →
    0 ≤ weighted rest n ∧ (weighted rest n = 0 ↔ ∀ b ∈ rest, b = 0)

def Statement_excess : Prop :=
  ∀ (k a : ℝ) (rest : List ℝ), 0 < k →
    k*(a^2 + weighted rest 2) - (k*a)^2/k = k*weighted rest 2

def Statement_minimum : Prop :=
  ∀ (k a : ℝ) (rest : List ℝ), 0 < k →
    (k*a)^2/k ≤ k*(a^2 + weighted rest 2) ∧
    (k*(a^2 + weighted rest 2) = (k*a)^2/k ↔ ∀ b ∈ rest, b = 0)

def Statement_strict : Prop :=
  ∀ (k a : ℝ) (rest : List ℝ), 0 < k → (∃ b ∈ rest, b ≠ 0) →
    (k*a)^2/k < k*(a^2 + weighted rest 2)

def Statement_zeroLift : Prop :=
  ∀ k b : ℝ, 0 < k → b ≠ 0 →
    k*0 = 0 ∧ k*(0^2 + weighted [0, b] 2) = 3*k*b^2 ∧
    0 < k*(0^2 + weighted [0, b] 2)

theorem modes : Statement_modes := by
  intro rest
  induction rest with
  | nil =>
    intro n hn
    simp [weighted]
  | cons b rest ih =>
    intro n hn
    have tail := ih (n+1) (add_pos hn zero_lt_one)
    have term := mul_nonneg hn.le (sq_nonneg b)
    rw [weighted]
    refine ⟨add_nonneg term tail.1, ?_⟩
    constructor
    · intro h
      have hz : n*b^2 = 0 := by
        refine le_antisymm ?_ term
        calc
          n*b^2 ≤ n*b^2 + weighted rest (n+1) := le_add_of_nonneg_right tail.1
          _ = 0 := h
      have hs := (mul_eq_zero.mp hz).resolve_left hn.ne'
      rw [pow_two] at hs
      have hb : b = 0 := (mul_eq_zero.mp hs).elim id id
      rw [hz, zero_add] at h
      intro c hc
      rcases List.mem_cons.mp hc with he | hm
      · exact he.trans hb
      · exact tail.2.mp h c hm
    · intro hall
      have hb := hall b (List.mem_cons.mpr (Or.inl rfl))
      have ht := tail.2.mpr (fun c hc => hall c (List.mem_cons.mpr (Or.inr hc)))
      simp only [hb, ht, pow_two, mul_zero, add_zero]

theorem excess : Statement_excess := by
  intro k a rest hk
  have first : (k*a)^2/k = k*a^2 := by
    apply (div_eq_iff hk.ne').2
    ring
  rw [first]
  ring

theorem minimum : Statement_minimum := by
  intro k a rest hk
  have tail := modes rest 2 (by norm_num)
  have gap := excess k a rest hk
  constructor
  · apply sub_nonneg.mp
    rw [gap]
    exact mul_nonneg hk.le tail.1
  · constructor
    · intro he
      have hz := sub_eq_zero.mpr he
      rw [gap] at hz
      exact tail.2.mp ((mul_eq_zero.mp hz).resolve_left hk.ne')
    · intro ha
      apply sub_eq_zero.mp
      rw [gap, tail.2.mpr ha, mul_zero]

theorem strict : Statement_strict := by
  intro k a rest hk h
  obtain ⟨b, hm, hb⟩ := h
  have bound := minimum k a rest hk
  apply lt_of_le_of_ne bound.1
  intro he
  exact hb (bound.2.mp he.symm b hm)

theorem zeroLift : Statement_zeroLift := by
  intro k b hk hb
  refine ⟨mul_zero k, ?_, ?_⟩
  · simp only [weighted]
    ring
  · calc
      0 = (k*0)^2/k := by rw [mul_zero, pow_two, mul_zero, zero_div]
      _ < _ := strict k 0 [0, b] hk ⟨b, by simp, hb⟩

end
end LeapLib.Source.wingDrag
