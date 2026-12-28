import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Base speed U is positive forward. The fixture exerts R on the
   translating base. F is the drive, Q the external compensator.
   Rates are supplied as real values. In matchedStep the four
   reactions come only from the coupled trajectory. -/
namespace LeapLib.Source.baseDrive
noncomputable section

def Statement_reaction : Prop :=
  ∀ H a₀ K C q v : ℝ, 0 < H →
    let R := K*q + C*v
    let F := H*a₀
    let a := a₀ + R/H
    let Q := -R
    H*a = F + R ∧ H*a₀ = F + R + Q ∧ H*(a-a₀) = R

def Statement_momentum : Prop :=
  ∀ H A B c s w a dv dw R F Q : ℝ,
    H*a = F + R + Q →
    A*(dv+a) + (B*c)*dw = B*s*w*w - R →
    let dp := A*dv + B*(-s*w)*w + (B*c)*dw
    A*a + dp = -R ∧ (H+A)*a + dp = F + Q

def Statement_externalPower : Prop :=
  ∀ H A U a p dp dRel loss R F Q : ℝ,
    H*a = F + R + Q → A*a + dp = -R → dRel + loss = -a*p →
    let dBase := H*U*a
    let dFixture := A*U*a + a*p + U*dp + dRel
    dBase = (F+Q)*U + R*U ∧ dFixture + loss = -(R*U) ∧
    dBase + dFixture + loss = (F+Q)*U

def Statement_matchedStep : Prop :=
  ∀ H dt u v I a₀ aMid a₁ r₁ r₂ r₃ r₄ : ℝ, 0 < H →
    let inc := fun d₁ d₂ d₃ d₄ : ℝ => dt*(d₁ + 2*d₂ + 2*d₃ + d₄)/6
    let x := u + inc (a₀+r₁/H) (aMid+r₂/H) (aMid+r₃/H) (a₁+r₄/H)
    let y := v + inc a₀ aMid aMid a₁
    let J := I + inc r₁ r₂ r₃ r₄
    H*(x-y) - J = H*(u-v) - I ∧ (H*(u-v) = I → x-y = J/H)

def Statement_audit : Prop :=
  ∀ H A U₀ g p Erel D Id Ih Ir Wd Wh Wr : ℝ,
    let k := g*(U₀+g/2)
    let Eb := H*k
    let Ef := A*k + (U₀+g)*p + Erel
    k = ((U₀+g)^2 - U₀^2)/2 ∧
    (H*g-Id-Ih-Ir) + (A*g+p+Ir) = (H+A)*g + p - Id - Ih ∧
    (Eb-Wd-Wh-Wr) + (Ef+D+Wr) = Eb + Ef + D - Wd - Wh

theorem reaction : Statement_reaction := by
  intro H a₀ K C q v hH
  dsimp only
  have h : H*((K*q + C*v)/H) = K*q + C*v := by
    rw [mul_comm, div_mul_cancel₀ _ hH.ne']
  refine ⟨?_, by ring, ?_⟩
  · rw [mul_add, h]
  · calc
      _ = H*((K*q + C*v)/H) := by ring
      _ = _ := h

theorem momentum : Statement_momentum := by
  intro H A B c s w a dv dw R F Q hb hf
  dsimp only
  have h : A*a + (A*dv + B*(-s*w)*w + (B*c)*dw) = -R := by
    calc
      _ = (A*(dv+a) + (B*c)*dw) - B*s*w*w := by ring
      _ = _ := by rw [hf]; ring
  refine ⟨h, ?_⟩
  rw [add_mul, add_assoc, h, hb]
  ring

theorem externalPower : Statement_externalPower := by
  intro H A U a p dp dRel loss R F Q hb hf he
  dsimp only
  have h₁ : H*U*a = (F+Q)*U + R*U := by
    calc
      _ = (H*a)*U := by ring
      _ = _ := by rw [hb]; ring
  have h₂ : A*U*a + a*p + U*dp + dRel + loss = -(R*U) := by
    calc
      _ = U*(A*a + dp) + a*p + (dRel + loss) := by ring
      _ = _ := by rw [hf, he]; ring
  refine ⟨h₁, h₂, ?_⟩
  rw [add_assoc, h₂, h₁]
  ring

theorem matchedStep : Statement_matchedStep := by
  intro H dt u v I a₀ aMid a₁ r₁ r₂ r₃ r₄ hH
  let inc := fun d₁ d₂ d₃ d₄ : ℝ => dt*(d₁ + 2*d₂ + 2*d₃ + d₄)/6
  let x := u + inc (a₀+r₁/H) (aMid+r₂/H) (aMid+r₃/H) (a₁+r₄/H)
  let y := v + inc a₀ aMid aMid a₁
  let J := I + inc r₁ r₂ r₃ r₄
  have hc (r : ℝ) : H*(r/H) = r := by
    rw [mul_comm, div_mul_cancel₀ _ hH.ne']
  have hstep : H*(x-y) - J = H*(u-v) - I := by
    calc
      _ = H*(u-v) - I + inc (H*(r₁/H)-r₁) (H*(r₂/H)-r₂)
          (H*(r₃/H)-r₃) (H*(r₄/H)-r₄) := by
        dsimp only [x, y, J, inc]
        ring
      _ = _ := by
        rw [hc r₁, hc r₂, hc r₃, hc r₄]
        dsimp only [inc]
        ring
  change H*(x-y) - J = H*(u-v) - I ∧ (H*(u-v) = I → x-y = J/H)
  refine ⟨hstep, ?_⟩
  intro prior
  apply (eq_div_iff hH.ne').2
  rw [mul_comm]
  exact sub_eq_zero.mp (hstep.trans (sub_eq_zero.mpr prior))

theorem audit : Statement_audit := by
  intro H A U₀ g p Erel D Id Ih Ir Wd Wh Wr
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

end
end LeapLib.Source.baseDrive
