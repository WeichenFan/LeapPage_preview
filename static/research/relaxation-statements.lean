import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Conditional scalar algebra for small-strain linear viscoelasticity.
   Tension is positive. E is equilibrium stiffness, k an arm stiffness.
   Exact decay factors, phase integrals and constitutive laws are inputs. -/
namespace LeapLib.Source.visco379
noncomputable section

def Statement_initial : Prop :=
  ∀ E k e S P : ℚ, 0 ≤ E → 0 < k → 0 < e → S = E*e + k*e → P = E*e →
    S/e = E+k ∧ P/e = E ∧ S/e - P/e = k ∧ (k < S/e ↔ 0 < E)

def Statement_monotone : Prop :=
  ∀ E k e r s : ℚ, 0 ≤ E → 0 < k → 0 < e → 0 ≤ r → r ≤ s → s ≤ 1 →
    0 ≤ E*e ∧ E*e ≤ (E+k*r)*e ∧ (E+k*r)*e ≤ (E+k*s)*e ∧
    (E+k*s)*e ≤ (E+k)*e ∧ (E+k*s)*(-e) ≤ (E+k*r)*(-e) ∧
    (E+k*r)*(-e) ≤ E*(-e) ∧ (r < s → (E+k*r)*e < (E+k*s)*e)

def Statement_clock : Prop :=
  ∀ k q a b r s t τ c x y : ℚ, 0 < k → 0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 →
    0 < t → 0 < τ → 0 < c → x = r*(q+k*a) → y = s*(x+k*b) →
    y = (r*s)*(q+k*a) + s*k*b ∧ 0 ≤ r*s ∧ r*s ≤ 1 ∧
    (c*t)/(c*τ) = t/τ ∧ (1 < c → t/(c*τ) < t/τ)

def Statement_ramp : Prop :=
  ∀ E k e x r S : ℚ, 0 ≤ E → 0 < k → 0 < e → 0 < x → 0 < r →
    (1+x)*r < 1 → 1-r < x → S = E*e + k*e*((1-r)/x) →
    S/e = E + k*((1-r)/x) ∧ E+k*r < S/e ∧ S/e < E+k

def Statement_return : Prop :=
  ∀ E k e r s q S : ℚ, 0 ≤ E → 0 < k → 0 < e → 0 ≤ r → r < 1 →
    0 ≤ s → s ≤ 1 → q = r*(k*e) → S = E*(e-e) + q - k*e →
    S = -(k*e*(1-r)) ∧ S < 0 ∧ S ≤ s*S ∧ s*S ≤ 0

def Statement_history : Prop :=
  ∀ E k e a r q p X Y : ℚ, 0 ≤ E → 0 < k → 0 < r → r ≤ 1 →
    X = E*(e+a) + r*(q+k*a) → Y = E*(e+a) + r*(p+k*a) →
    (E*e+q = E*e+p ↔ q = p) ∧ X-Y = r*(q-p) ∧ (X = Y ↔ q = p)

def Statement_parallel : Prop :=
  ∀ P A B r s X Y Z : ℚ, 0 < A → 0 < B → 0 < r → r < 1 → 0 < s → s < 1 → r ≠ s →
    X = P+A+B → Y = P+A*r+B*s → Z = P+A*r^2+B*s^2 →
    (X-P)*(Z-P)-(Y-P)^2 = A*B*(r-s)^2 ∧ (Y-P)^2 < (X-P)*(Z-P)

def Statement_series : Prop :=
  ∀ k η t x r S e : ℚ, 0 < k → 0 < η → 0 < t → 0 < S → 0 < r →
    x*η = t*k → (1+x)*r < 1 → e = S/k + S*t/η →
    e/S = (1+x)/k ∧ e/S < 1/(k*r)

def Statement_retard : Prop :=
  ∀ E k τ T r C D J : ℚ, 0 < E → 0 < k → 0 < τ → 0 ≤ r → r ≤ 1 →
    E*T = (E+k)*τ → C = 1/(E+k) → D = 1/E → J = D - r*(D-C) →
    T = τ + τ*k/E ∧ τ < T ∧ C < D ∧ C ≤ J ∧ J ≤ D ∧ J-C = (1-r)*(D-C)

def Statement_storage : Prop :=
  ∀ k η q w v r : ℚ, 0 < k → 0 < η → 0 ≤ r → r ≤ 1 → v = w/k + q/η →
    q*v = q*w/k + q^2/η ∧ 0 ≤ q^2/η ∧
    q^2/(2*k) - (r*q)^2/(2*k) = q^2*(1-r^2)/(2*k) ∧
    0 ≤ q^2/(2*k) - (r*q)^2/(2*k)

def Statement_explicit : Prop :=
  ∀ a q w : ℚ, 0 < a → 0 < q → w = (1-a)*q →
    (w < 0 ↔ 1 < a) ∧ w^2-q^2 = a*(a-2)*q^2 ∧
    (w^2 ≤ q^2 ↔ a ≤ 2) ∧ (w^2 = q^2 ↔ a = 2)

def Statement_implicit : Prop :=
  ∀ a q w z : ℚ, 0 < a → 0 < q → (1+a)*w = q → (1+a/2)^2*z = q →
    w = q/(1+a) ∧ z = q/(1+a/2)^2 ∧
    (1+a/2)^2 - (1+a) = a^2/4 ∧ 0 < z ∧ z < w ∧ w < q

def Statement_trapezoid : Prop :=
  ∀ a r : ℚ, 0 < a → (2+a)*r = 2-a →
    r = (2-a)/(2+a) ∧ (0 ≤ r ↔ a ≤ 2) ∧
    1-r^2 = 8*a/(2+a)^2 ∧ r^2 < 1

def Statement_detect : Prop :=
  ∀ P A r X Y Z : ℚ, 0 ≤ P → 0 < A → 0 < r → r < 1 →
    X = P+A → Y = P+A*r → Z = P+A*r^2 →
    X-Y = A*(1-r) ∧ X-2*Y+Z = A*(1-r)^2 ∧ 0 < X-Y ∧ 0 < X-2*Y+Z ∧
    r = (Y-Z)/(X-Y) ∧ P = (X*Z-Y^2)/(X-2*Y+Z)

def Statement_predict : Prop :=
  ∀ X Y Z W r T : ℚ, Y < X → 0 < r → r < 1 → Y-Z = r*(X-Y) → Z-W = r*(Y-Z) →
    W = Z - (Y-Z)^2/(X-Y) ∧
    (X-Y)*(Z-T)-(Y-Z)^2 = (X-Y)*(W-T) ∧
    ((X-Y)*(Z-T)-(Y-Z)^2 = 0 ↔ T = W)

def Statement_scaling : Prop :=
  ∀ E k η e r c D : ℚ, 0 ≤ E → 0 < k → 0 < η → 0 < e → 0 ≤ r → r < 1 →
    0 < c → D = (E+k*r)/(E+k) →
    (c*η)/(c*k) = η/k ∧ ((c*E+c*k*r)*e)/((c*E+c*k)*e) = D ∧
    (D-r)/(1-r) = E/(E+k) ∧ (c ≠ 1 → (c*E+c*k)*e ≠ (E+k)*e)

def Statement_deform : Prop :=
  ∀ E k a b r X Y d : ℚ, 0 ≤ E → 0 < k → a ≠ 0 → b ≠ 0 → 0 ≤ r → r ≤ 1 →
    X = (E+k*r)*a → Y = (E+k*r)*b →
    X/a = Y/b ∧ X/((E+k)*a) = Y/((E+k)*b) ∧
    a*(Y+d)-b*X = a*d ∧ (a*(Y+d) = b*X ↔ d = 0)

def Statement_relaxfit : Prop :=
  ∀ P q r R X Y : ℚ, 0 < q → 0 < r → r ≤ R → R < 1 →
    X = P+q → Y = P+r*q →
    P < Y ∧ Y < X ∧ Y-P = (X-Y)*r/(1-r) ∧ Y-P ≤ (X-Y)*R/(1-R)

def Statement_delay : Prop :=
  ∀ P A d r X Y : ℚ, 0 < A → 0 < d → d < 1 → 0 < r → r < 1 →
    X = P+A*d → Y = P+A*d*r →
    0 < X-P ∧ X-P < A ∧ (Y-P)/(X-P) = r ∧
    ∀ c : ℚ, 0 < c → c ≤ 1 → ∃ B : ℚ, 0 < B ∧ X = P+B*c ∧ Y = P+B*c*r

def Statement_modulus : Prop :=
  ∀ E k x u v : ℚ, 0 ≤ E → 0 < k → 0 ≤ x → u-x*v = 0 → v+x*u = k*x →
    E+u = E+k*x^2/(1+x^2) ∧ v = k*x/(1+x^2) ∧
    E ≤ E+u ∧ E+u < E+k ∧ 0 ≤ v ∧ u^2+v^2 = k*u

def Statement_cycle : Prop :=
  ∀ E k A x y u L M : ℚ, 0 ≤ E → 0 < k → 0 < A → 0 < x → 0 < y → x*y = 1 →
    L*(1+x^2) = k*x → M*(1+y^2) = k*y → u^2 + L^2 = k*u →
    L = M ∧ L*A^2 = M*A^2 ∧ 0 < L*A^2 ∧
    (E+u)*A^2/2 - (E*A^2/2 + (u*A)^2/(2*k)) = (L*A)^2/(2*k) ∧
    E*A^2/2 + (u*A)^2/(2*k) < (E+u)*A^2/2

def Statement_confidence : Prop :=
  ∀ F A p q f a : ℚ, 0 ≤ p → p ≤ F → 0 ≤ q →
    (q < A ↔ ∀ z : ℚ, |z-A| ≤ q → 0 < z) ∧
    (q < A → |f-F| ≤ p → |a-A| ≤ q →
      0 < a ∧ (F-p)/(A+q) ≤ f/a ∧ f/a ≤ (F+p)/(A-q))

def Statement_transverse : Prop :=
  ∀ F A B s : ℚ, 0 < A → 0 < B → 0 < s → B*s = A →
    F/B = s*(F/A) ∧ F/B - F/A = (s-1)*(F/A) ∧
    (0 < F → 1 < s → F/A < F/B)

def Statement_replicate : Prop :=
  ∀ P A r d b Y Z W : ℚ, 0 ≤ P → 0 < A → 0 < r → r < 1 → 0 < d → 0 ≤ b →
    Y = P+A*r → Z = P+A*r^2 → W = (P+d)+(A+b)*r^2 →
    P + r*(Y-P) = Z ∧ W-(P+r*(Y-P)) = d+b*r^2 ∧
    d ≤ W-Z ∧ 0 < (W-(P+r*(Y-P)))^2

end
end LeapLib.Source.visco379
