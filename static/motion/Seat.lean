import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Translating slide q, forward pitch θ from the upward vertical.
   The base acceleration a is prescribed. The sine and cosine values
   are s and c. The last identity uses specified instantaneous rates. -/
namespace LeapLib.Source.seatMotion
noncomputable section

def Statement_determinant : Prop :=
  ∀ M m L I s c : ℝ, s^2 + c^2 = 1 →
    let A := M+m
    let B := m*L
    let J := I+m*L*L
    let b := B*c
    A*J - b*b = (M+m)*I + M*m*L^2 + B^2*s^2

def Statement_positive : Prop :=
  ∀ M m L I s c : ℝ, 0 < M → 0 < m → 0 < L → 0 ≤ I → s^2 + c^2 = 1 →
    let D := (M+m)*(I+m*L*L) - (m*L*c)*(m*L*c)
    let base := (M+m)*I + M*m*L^2
    0 < base ∧ base ≤ D ∧ 0 < D

def Statement_inverse : Prop :=
  ∀ A b J F T a : ℝ, A*J - b*b ≠ 0 →
    let D := A*J - b*b
    let dv := (J*F - b*T)/D - a
    let dw := (A*T - b*F)/D
    A*(dv+a) + b*dw = F ∧ b*(dv+a) + J*dw = T

def Statement_power : Prop :=
  ∀ A B J s c K C KT CT G q v θ w a : ℝ, A*J - (B*c)*(B*c) ≠ 0 →
    let b := B*c
    let F := -K*q - C*v + B*s*w*w
    let T := B*G*s - KT*θ - CT*w
    let D := A*J - b*b
    let dq := v
    let dθ := w
    let dc := -s*dθ
    let db := B*dc
    let dv := (J*F - b*T)/D - a
    let dw := (A*T - b*F)/D
    let dE := A*v*dv + J*w*dw + db*v*w + b*(dv*w + v*dw) +
      K*q*dq + KT*θ*dθ + B*G*dc
    dE + (C*v*v + CT*w*w) = -a*(A*v + b*w)

theorem determinant : Statement_determinant := by
  intro M m L I s c h
  dsimp only
  have hs : s^2 = 1 - c^2 := by linarith only [h]
  rw [hs]
  ring

theorem positive : Statement_positive := by
  intro M m L I s c hM hm hL hI h
  dsimp only
  have hp : 0 < (M+m)*I + M*m*L^2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (add_pos hM hm).le hI)
      (mul_pos (mul_pos hM hm) (pow_pos hL 2))
  have he : (M+m)*(I+m*L*L) - (m*L*c)*(m*L*c) =
      (M+m)*I + M*m*L^2 + (m*L)^2*s^2 := determinant M m L I s c h
  rw [he]
  have hlo : (M+m)*I + M*m*L^2 ≤ (M+m)*I + M*m*L^2 + (m*L)^2*s^2 :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg (m*L)) (sq_nonneg s))
  exact ⟨hp, hlo, hp.trans_le hlo⟩

theorem inverse : Statement_inverse := by
  intro A b J F T a hD
  dsimp only
  rw [sub_add_cancel]
  constructor
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hD]
    ring
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hD]
    ring

theorem power : Statement_power := by
  intro A B J s c K C KT CT G q v θ w a hD
  let b := B*c
  let F := -K*q - C*v + B*s*w*w
  let T := B*G*s - KT*θ - CT*w
  let D := A*J - b*b
  let dv := (J*F - b*T)/D - a
  let dw := (A*T - b*F)/D
  have h : A*(dv+a) + b*dw = F ∧ b*(dv+a) + J*dw = T :=
    inverse A b J F T a hD
  change A*v*dv + J*w*dw + B*(-s*w)*v*w + b*(dv*w + v*dw) +
    K*q*v + KT*θ*w + B*G*(-s*w) + (C*v*v + CT*w*w) = -a*(A*v + b*w)
  calc
    _ = v*(A*(dv+a) + b*dw - F) + w*(b*(dv+a) + J*dw - T) -
        a*(A*v + b*w) := by
      dsimp only [F, T]
      ring
    _ = _ := by
      rw [h.1, h.2]
      ring

end
end LeapLib.Source.seatMotion
