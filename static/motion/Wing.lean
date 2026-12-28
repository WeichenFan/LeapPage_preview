import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- A single outward/up section, relative to its translating core.
   C and S depend on squared radius at a fixed age. The speed law
   uses the positive factor p = 2π and circulation magnitude G. -/
namespace LeapLib.Source.wingMotion
noncomputable section

def Statement_radius : Prop :=
  ∀ u v c s : ℝ, c^2 + s^2 = 1 →
    let x := u*c - v*s
    let y := u*s + v*c
    x^2 + y^2 = u^2 + v^2

def Statement_unwind : Prop :=
  ∀ C S : ℝ → ℝ, (∀ q : ℝ, 0 ≤ q → C q ^ 2 + S q ^ 2 = 1) →
    ∀ u v : ℝ,
      let q := u^2 + v^2
      let x := u*C q - v*S q
      let y := u*S q + v*C q
      let d := x^2 + y^2
      let m := u*C q + v*S q
      let n := v*C q - u*S q
      let e := m^2 + n^2
      x*C d + y*S d = u ∧ y*C d - x*S d = v ∧
      m*C e - n*S e = u ∧ m*S e + n*C e = v

def Statement_peak : Prop :=
  ∀ G p a r : ℝ, 0 < G → 0 < p → 0 < a → 0 ≤ r →
    let speed := fun x : ℝ => x * (G / (p*(a^2+x^2)))
    0 ≤ speed r ∧ speed r ≤ speed a ∧ (speed r = speed a ↔ r = a)

def Statement_enclosed : Prop :=
  ∀ G p a : ℝ, 0 < p → 0 < a →
    let speed := fun r : ℝ => r * (G / (p*(a^2+r^2)))
    let around := fun r : ℝ => p*r * speed r
    around a = G/2 ∧ around (3*a) = 9*G/10

def Statement_descent : Prop :=
  ∀ G p a b : ℝ, 0 < G → 0 < p → 0 < a → 0 < b →
    let sink := b * (G / (p*(a^2+b^2)))
    0 < sink ∧ sink < G / (p*b)

theorem radius : Statement_radius := by
  intro u v c s h
  dsimp only
  calc
    _ = (u^2 + v^2)*(c^2 + s^2) := by ring
    _ = _ := by rw [h, mul_one]

theorem unwind : Statement_unwind := by
  intro C S h u v
  dsimp only
  have hq := h (u^2 + v^2) (add_nonneg (sq_nonneg u) (sq_nonneg v))
  have norms (c s : ℝ) (hu : c^2 + s^2 = 1) :
      (u*c - v*s)^2 + (u*s + v*c)^2 = u^2 + v^2 ∧
      (u*c + v*s)^2 + (v*c - u*s)^2 = u^2 + v^2 := by
    constructor
    · calc
        _ = (u^2 + v^2)*(c^2 + s^2) := by ring
        _ = _ := by rw [hu, mul_one]
    · calc
        _ = (u^2 + v^2)*(c^2 + s^2) := by ring
        _ = _ := by rw [hu, mul_one]
  have compositions (c s : ℝ) (hu : c^2 + s^2 = 1) :
      (u*c - v*s)*c + (u*s + v*c)*s = u ∧
      (u*s + v*c)*c - (u*c - v*s)*s = v ∧
      (u*c + v*s)*c - (v*c - u*s)*s = u ∧
      (u*c + v*s)*s + (v*c - u*s)*c = v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        _ = u*(c^2 + s^2) := by ring
        _ = _ := by rw [hu, mul_one]
    · calc
        _ = v*(c^2 + s^2) := by ring
        _ = _ := by rw [hu, mul_one]
    · calc
        _ = u*(c^2 + s^2) := by ring
        _ = _ := by rw [hu, mul_one]
    · calc
        _ = v*(c^2 + s^2) := by ring
        _ = _ := by rw [hu, mul_one]
  have hnorm := norms _ _ hq
  rw [hnorm.1, hnorm.2]
  exact compositions _ _ hq

theorem peak : Statement_peak := by
  intro G p a r hG hp ha hr
  dsimp only
  have ha2 : 0 < a^2 := by
    rw [pow_two]
    exact mul_pos ha ha
  have hR := mul_pos hp (add_pos_of_pos_of_nonneg ha2 (sq_nonneg r))
  have hA := mul_pos hp (add_pos ha2 ha2)
  have hP := mul_pos (mul_pos ha hG) hp
  have gap : a*G*(p*(a^2+r^2)) - r*G*(p*(a^2+a^2)) = a*G*p*(r-a)^2 := by ring
  refine ⟨mul_nonneg hr (div_nonneg hG.le hR.le), ?_⟩
  rw [← mul_div_assoc r G, ← mul_div_assoc a G]
  constructor
  · apply (div_le_div_iff₀ hR hA).2
    apply sub_nonneg.mp
    rw [gap]
    exact mul_nonneg hP.le (sq_nonneg _)
  constructor
  · intro he
    have hc := (div_eq_div_iff hR.ne' hA.ne').mp he
    have hz : a*G*p*(r-a)^2 = 0 := by rw [← gap, hc, sub_self]
    have hs := (mul_eq_zero.mp hz).resolve_left hP.ne'
    rw [pow_two] at hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).elim id id)
  · intro he
    rw [he]

theorem enclosed : Statement_enclosed := by
  intro G p a hp ha
  dsimp only
  have ha2 : 0 < a^2 := by
    rw [pow_two]
    exact mul_pos ha ha
  have den (r : ℝ) : 0 < p*(a^2+r^2) :=
    mul_pos hp (add_pos_of_pos_of_nonneg ha2 (sq_nonneg r))
  constructor
  · rw [← mul_div_assoc, ← mul_div_assoc]
    apply (div_eq_iff (den a).ne').2
    ring
  · rw [← mul_div_assoc, ← mul_div_assoc]
    apply (div_eq_iff (den (3*a)).ne').2
    ring

theorem descent : Statement_descent := by
  intro G p a b hG hp ha hb
  dsimp only
  have ha2 : 0 < a^2 := by
    rw [pow_two]
    exact mul_pos ha ha
  have hd := mul_pos hp (add_pos_of_pos_of_nonneg ha2 (sq_nonneg b))
  refine ⟨mul_pos hb (div_pos hG hd), ?_⟩
  rw [← mul_div_assoc]
  apply (div_lt_div_iff₀ hd (mul_pos hp hb)).2
  apply sub_pos.mp
  have gap : G*(p*(a^2+b^2)) - b*G*(p*b) = G*p*a^2 := by ring
  rw [gap]
  exact mul_pos (mul_pos hG hp) ha2

end
end LeapLib.Source.wingMotion
