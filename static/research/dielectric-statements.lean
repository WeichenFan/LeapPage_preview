import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Ideal dielectric relaxation in a positive-loss convention.
   E is storage, H its high-frequency plateau, D the nonnegative step,
   s the storage excess E-H and L the loss. x denotes angular frequency
   times relaxation time. Calibration and data are outside this model. -/
namespace LeapLib.Source.dielectrics491
noncomputable section

def Statement_static : Prop :=
  ∀ H D x E L : ℚ, 0 < H → 0 ≤ D → 0 ≤ x →
    (E-H)*(1+x^2) = D → L = x*(E-H) →
    (x = 0 → E = H+D ∧ L = 0) ∧ (E-H)^2+L^2 = D*(E-H) ∧
    x^2*((E-H)^2+L^2) ≤ D^2

def Statement_storage : Prop :=
  ∀ H D x E : ℚ, 0 < H → 0 ≤ D → 0 ≤ x → (E-H)*(1+x^2) = D →
    H ≤ E ∧ E ≤ H+D ∧ (E = H ↔ D = 0) ∧ (E = H+D ↔ D = 0 ∨ x = 0)

def Statement_passive : Prop :=
  ∀ D x L : ℚ, 0 ≤ D → 0 ≤ x → L*(1+x^2) = D*x →
    0 ≤ L ∧ (L = 0 ↔ D = 0 ∨ x = 0) ∧ (0 < D → 0 < x → 0 < L)

def Statement_contrast : Prop :=
  ∀ D x y s t : ℚ, 0 ≤ D → 0 ≤ x → x ≤ y →
    s*(1+x^2) = D → t*(1+y^2) = D →
    (s-t)*((1+x^2)*(1+y^2)) = D*(y-x)*(y+x) ∧ t ≤ s ∧ (s = t ↔ D = 0 ∨ x = y)

def Statement_peak : Prop :=
  ∀ D x L : ℚ, 0 ≤ D → 0 ≤ x → L*(1+x^2) = D*x →
    (D-2*L)*(1+x^2) = D*(x-1)^2 ∧ L ≤ D/2 ∧ (L = D/2 ↔ D = 0 ∨ x = 1)

def Statement_rising : Prop :=
  ∀ D x y L M : ℚ, 0 < D → 0 ≤ x → x < y → x*y < 1 →
    L*(1+x^2) = D*x → M*(1+y^2) = D*y →
    (M-L)*((1+x^2)*(1+y^2)) = D*(y-x)*(1-x*y) ∧ L < M

def Statement_falling : Prop :=
  ∀ D x y L M : ℚ, 0 < D → 0 ≤ x → x < y →
    L*(1+x^2) = D*x → M*(1+y^2) = D*y →
    (L-M)*((1+x^2)*(1+y^2)) = D*(y-x)*(x*y-1) ∧ (1 < x*y → M < L) ∧
    (L = M ↔ x*y = 1)

def Statement_dual : Prop :=
  ∀ D x y s t : ℚ, 0 ≤ D → 0 < x → 0 < y → x*y = 1 →
    s*(1+x^2) = D → t*(1+y^2) = D →
    t = x^2*s ∧ s+t = D ∧ x*s = y*t

def Statement_circle : Prop :=
  ∀ H D x E L : ℚ, 0 < H → 0 ≤ D → 0 ≤ x →
    (E-H)*(1+x^2) = D → L = x*(E-H) →
    (E-(2*H+D)/2)^2+L^2 = (D/2)^2 ∧ L^2 = (E-H)*(H+D-E) ∧ 0 ≤ L

def Statement_phase : Prop :=
  ∀ D w t s L : ℚ, 0 < D → 0 < w → 0 < t →
    s*(1+(w*t)^2) = D → L*(1+(w*t)^2) = D*(w*t) →
    0 < s ∧ L/s = w*t ∧ L/(w*s) = t

def Statement_ratio : Prop :=
  ∀ s L D u : ℚ, 0 < s → s ≤ u → L^2 = s*(D-s) →
    D = s+L^2/s ∧ L^2/u ≤ D-s ∧ (L ≠ 0 → s < D)

def Statement_limit : Prop :=
  ∀ D x s L : ℚ, 0 ≤ D → 0 < x → s*(1+x^2) = D → L = x*s →
    0 ≤ s ∧ s ≤ D/x^2 ∧ 0 ≤ L ∧ L ≤ D/x ∧ D/x^2-s = s/x^2 ∧ D/x-L = s/x

def Statement_tangent : Prop :=
  ∀ H D S x y s L p q : ℚ, 0 < H → 0 < D → S = H+D → 0 ≤ x → x < y →
    s*(1+x^2) = D → L = x*s → p*(H+s) = L → q*(S+H*y^2) = D*y →
    p = D*x/(S+H*x^2) ∧ (q-p)*((S+H*x^2)*(S+H*y^2)) = D*(y-x)*(S-H*x*y) ∧
    (p < q ↔ H*x*y < S) ∧ (p = q ↔ H*x*y = S) ∧ (q < p ↔ S < H*x*y)

def Statement_units : Prop :=
  ∀ H D w t c x y : ℚ, 0 < H → 0 ≤ D → 0 ≤ w → 0 < t → 0 < c →
    x = w*t → y = (c*w)*(t/c) →
    x = y ∧ H+D/(1+x^2) = H+D/(1+y^2) ∧ D*x/(1+x^2) = D*y/(1+y^2) ∧
    (0 < D → 0 < x → 1 < c → D/(1+(c*x)^2) < D/(1+x^2))

def Statement_zero : Prop :=
  ∀ H S x E L b : ℚ, 0 < H → H ≤ S → 0 ≤ x → 0 < E → 0 < b →
    (E-H)*(1+x^2) = S-H → L = x*(E-H) →
    ((E+b)-(H+b))*(1+x^2) = S+b-(H+b) ∧ L = x*((E+b)-(H+b)) ∧
    (L/E-L/(E+b))*(E*(E+b)) = L*b ∧ (0 < L → L/(E+b) < L/E)

def Statement_ohmic : Prop :=
  ∀ x y L M a b : ℚ, 0 < x → 0 < y → 0 ≤ L → 0 ≤ M →
    ((∃ k : ℚ, 0 ≤ k ∧ a = L+k/x ∧ b = M+k/y) ↔ L ≤ a ∧ x*(a-L) = y*(b-M))

def Statement_mixture : Prop :=
  ∀ A B x y L M : ℚ, 0 < A → 0 < B → 0 ≤ x → x < y →
    L*(1+x^2) = A*x → M*(1+y^2) = B*y →
    0 ≤ L+M ∧ L+M < (A+B)/2

def Statement_inside : Prop :=
  ∀ H s t x y E S L : ℚ, 0 < H → 0 ≤ s → 0 ≤ t → 0 ≤ x → 0 ≤ y →
    E = H+s+t → S = H+s*(1+x^2)+t*(1+y^2) → L = s*x+t*y →
    (E-H)*(S-E)-L^2 = s*t*(x-y)^2 ∧ L^2 ≤ (E-H)*(S-E) ∧
    (L^2 = (E-H)*(S-E) ↔ s = 0 ∨ t = 0 ∨ x = y)

def Statement_weight : Prop :=
  ∀ s t x y R : ℚ, 0 < s → 0 < t → 0 ≤ x → x < y → (s+t)*R = s*x+t*y →
    R = (s*x+t*y)/(s+t) ∧ x < R ∧ R < y ∧ (R-x)/(y-x) = t/(s+t)

def Statement_work : Prop :=
  ∀ k L F c W V : ℚ, 0 < k → 0 ≤ L → 0 ≤ F → 0 < c →
    W = k*L*F^2 → V = k*L*(c*F)^2 →
    V = c^2*W ∧ 0 ≤ W ∧ (0 < W ↔ 0 < L ∧ 0 < F)

def Statement_difference : Prop :=
  ∀ y m : ℚ, 0 ≤ m →
    max (-y) 0 ≤ |y-m| ∧ (|y-m| = max (-y) 0 ↔ m = max y 0) ∧ (y < 0 → y-m < 0)

def Statement_offset : Prop :=
  ∀ E F L M b p q r s : ℚ, 0 < E → 0 < F → 0 < E+b → 0 < F+b →
    p*E = L → q*F = M → r*(E+b) = L → s*(F+b) = M →
    (r-p)*E*(E+b) = -L*b ∧ (s-q)*F*(F+b) = -M*b ∧
    (r-s)*(E+b)*(F+b) = L*F-M*E+b*(L-M) ∧ (s < r ↔ M*(E+b) < L*(F+b))

def Statement_bracket : Prop :=
  ∀ a b c d E L : ℚ, 0 < a → a ≤ E → E ≤ b → 0 ≤ c → c ≤ L → L ≤ d →
    c/b ≤ L/E ∧ L/E ≤ d/a ∧ d/a-c/b = (b*(d-c)+c*(b-a))/(a*b)

def Statement_paired : Prop :=
  ∀ r D x s t L M : ℚ, 0 < r → 0 ≤ D → 0 ≤ x →
    s*(1+x^2) = D → t*(1+(r*x)^2) = D → L = x*s → M = r*x*t →
    M*s = r*L*t ∧ s*(t^2+M^2) = t*(s^2+L^2) ∧
    (s-t)*((1+x^2)*(1+(r*x)^2)) = D*x^2*(r-1)*(r+1)

end
end LeapLib.Source.dielectrics491
