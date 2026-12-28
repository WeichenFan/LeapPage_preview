import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Three displacements from equally spaced rest sites, increasing to the
   right. Two identical harmonic bonds form one reduced span. The final
   result concerns one body and one fully resolved atom in a single kick. -/
namespace LeapLib.Source.column888
noncomputable section

def Statement_series : Prop :=
  ∀ k x y z : ℝ, 0 < k →
    let f := k*(z-y) - k*(y-x)
    let p := (k/2)*(z-x)
    k*(y-x) + f/2 = p ∧ k*(y-z) + f/2 = -p ∧
    (f = 0 ↔ y = (x+z)/2)

def Statement_residual : Prop :=
  ∀ k x y z : ℝ, 0 < k →
    let r := y - (x+z)/2
    let U := (k/2)*((y-x)^2 + (z-y)^2)
    let V := ((k/2)/2)*(z-x)^2
    U = V + k*r^2 ∧ V ≤ U ∧ (U = V ↔ r = 0)

def Statement_carry : Prop :=
  ∀ k x y z dx dz : ℝ,
    let U := fun a b c : ℝ => (k/2)*((b-a)^2 + (c-b)^2)
    let X := x + dx
    let Y := y + (dx+dz)/2
    let Z := z + dz
    Y - (X+Z)/2 = y - (x+z)/2 ∧
    U X Y Z - U x y z = ((k/2)/2)*((Z-X)^2 - (z-x)^2)

def Statement_kick : Prop :=
  ∀ M m v w k q x t : ℝ, 0 < M → 0 < m →
    let J := t*k*(q-x)
    let v₁ := v + J/M
    let w₁ := w - J/m
    M*(v₁-v) = J ∧ m*(w₁-w) = -J ∧ M*v₁ + m*w₁ = M*v + m*w

theorem series : Statement_series := by
  intro k x y z hk
  dsimp only
  refine ⟨by ring, by ring, ?_⟩
  constructor
  · intro h
    have e : z-y = y-x := mul_left_cancel₀ hk.ne' (sub_eq_zero.mp h)
    linarith only [e]
  · intro h
    rw [h]
    ring

theorem residual : Statement_residual := by
  intro k x y z hk
  dsimp only
  have he : (k/2)*((y-x)^2 + (z-y)^2) =
      ((k/2)/2)*(z-x)^2 + k*(y-(x+z)/2)^2 := by ring
  refine ⟨he, ?_, ?_⟩
  · linarith only [he, mul_nonneg hk.le (sq_nonneg (y-(x+z)/2))]
  constructor
  · intro h
    have hz : k*(y-(x+z)/2)^2 = 0 := by linarith only [he,h]
    have hs := (mul_eq_zero.mp hz).resolve_left hk.ne'
    rw [pow_two] at hs
    exact (mul_eq_zero.mp hs).elim id id
  · intro h
    rw [he,h]
    ring

theorem carry : Statement_carry := by
  intro k x y z dx dz
  dsimp only
  exact ⟨by ring, by ring⟩

theorem kick : Statement_kick := by
  intro M m v w k q x t hM hm
  dsimp only
  have hv : M*(v + t*k*(q-x)/M) = M*v + t*k*(q-x) := by
    rw [mul_add, mul_comm M (t*k*(q-x)/M), div_mul_cancel₀ _ hM.ne']
  have hw : m*(w - t*k*(q-x)/m) = m*w - t*k*(q-x) := by
    rw [mul_sub, mul_comm m (t*k*(q-x)/m), div_mul_cancel₀ _ hm.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_sub,hv]
    ring
  · rw [mul_sub,hw]
    ring
  · rw [hv,hw]
    ring

end
end LeapLib.Source.column888
