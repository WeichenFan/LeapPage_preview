import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Normal incidence at one frequency. r,x are normalized specific
   resistance and reactance. p,q are the real and imaginary parts of
   the pressure reflection coefficient, under the stated sign convention.
   Series combinations, transmission bounds, band weights and humidity
   forecasts are separate hypotheses or teaching examples. -/
namespace LeapLib.Source.acoustics524
noncomputable section

def Statement_balance : Prop :=
  ∀ r x : ℚ, 0 ≤ r →
    0 < (r+1)^2+x^2 ∧ 1-((r-1)^2+x^2)/((r+1)^2+x^2) = 4*r/((r+1)^2+x^2)

def Statement_passivity : Prop :=
  ∀ r x a : ℚ, 0 ≤ r → a = 4*r/((r+1)^2+x^2) →
    0 ≤ a ∧ a ≤ 1 ∧ (a = 0 ↔ r = 0)

def Statement_matching : Prop :=
  ∀ r x a : ℚ, 0 ≤ r → a = 4*r/((r+1)^2+x^2) →
    (a = 1 ↔ r = 1 ∧ x = 0) ∧
    (4 : ℚ)*410*410/((410+410)^2+0^2) = 1

def Statement_reflection : Prop :=
  ∀ r x p q : ℚ, 0 ≤ r → (r+1)*p-x*q = r-1 → x*p+(r+1)*q = x →
    p = (r^2+x^2-1)/((r+1)^2+x^2) ∧ q = 2*x/((r+1)^2+x^2) ∧
    p^2+q^2 = ((r-1)^2+x^2)/((r+1)^2+x^2)

def Statement_phase : Prop :=
  ∀ r x : ℚ, 0 ≤ r → x ≠ 0 →
    4*r/((r+1)^2+(-x)^2) = 4*r/((r+1)^2+x^2) ∧
    (r^2+(-x)^2-1)/((r+1)^2+(-x)^2) = (r^2+x^2-1)/((r+1)^2+x^2) ∧
    2*(-x)/((r+1)^2+(-x)^2) = -(2*x/((r+1)^2+x^2)) ∧
    2*x/((r+1)^2+x^2) ≠ 0

def Statement_ambiguity : Prop :=
  ∀ r s : ℚ, 0 < r → 0 < s → r*s = 1 →
    4*r/(r+1)^2 = 4*s/(s+1)^2 ∧
    (r-1)/(r+1) = -((s-1)/(s+1)) ∧
    (4 : ℚ)*2/(2+1)^2 = 8/9 ∧ (4 : ℚ)*(1/2)/(1/2+1)^2 = 8/9

def Statement_circle : Prop :=
  ∀ r x a h : ℚ, 0 ≤ r → 0 < a → h = 2/a-1 →
    (a = 4*r/((r+1)^2+x^2) ↔ (r-h)^2+x^2 = h^2-1) ∧
    (4 : ℚ)/((1+1)^2+1^2) = 4/5 ∧
    (4 : ℚ)*(1/2)/((1/2+1)^2+(1/2)^2) = 4/5

def Statement_inverse : Prop :=
  ∀ p q r x : ℚ, p^2+q^2 < 1 →
    r = (1-p^2-q^2)/((1-p)^2+q^2) → x = 2*q/((1-p)^2+q^2) →
    0 < (1-p)^2+q^2 ∧ 0 < r ∧ (r+1)*p-x*q = r-1 ∧ x*p+(r+1)*q = x

def Statement_extreme : Prop :=
  ∀ r x y : ℚ, 0 ≤ r → x^2 ≤ y^2 →
    4*r/((r+1)^2+y^2) ≤ 4*r/((r+1)^2+x^2) ∧
    (4*r/((r+1)^2+y^2) < 4*r/((r+1)^2+x^2) ↔ 0 < r ∧ x^2 < y^2)

def Statement_optimum : Prop :=
  ∀ m x : ℚ, 0 < m →
    ((∀ r : ℚ, 0 < r → 4*r/((r+1)^2+x^2) ≤ 4*m/((m+1)^2+x^2)) ↔ m^2 = 1+x^2) ∧
    (m^2 = 1+x^2 → ∀ r : ℚ, 0 < r → r ≠ m →
      4*r/((r+1)^2+x^2) < 4*m/((m+1)^2+x^2))

def Statement_conductance : Prop :=
  ∀ r x d u v : ℚ, 0 ≤ r → 0 < d → d = r^2+x^2 → u = r/d → v = -x/d →
    0 ≤ u ∧ d*((u+1)^2+v^2) = (r+1)^2+x^2 ∧
    4*u/((u+1)^2+v^2) = 4*r/((r+1)^2+x^2)

def Statement_lossless : Prop :=
  ∀ r x : ℚ, 0 < r → x ≠ 0 →
    4*r/((r+1)^2+x^2) < 4*r/((r+1)^2+(x+(-x))^2) ∧
    4*r/((r+1)^2+(x+(-x))^2) = 4*r/(r+1)^2

def Statement_layer : Prop :=
  ∀ r x t : ℚ, 0 ≤ r → 0 < t →
    (4*(r+t)/((r+t+1)^2+x^2) < 4*r/((r+1)^2+x^2) ↔ 1+x^2 < r*(r+t)) ∧
    ((4 : ℚ)*3/(3+1)^2 = 3/4 ∧ (4 : ℚ)*2/(2+1)^2 = 8/9 ∧ (3 : ℚ)/4 < 8/9)

def Statement_plenum : Prop :=
  ∀ r x s y : ℚ, 0 ≤ r → 0 ≤ s → r+s = 1 → x+y = 0 → x ≠ 0 →
    4*r/((r+1)^2+x^2) < 1 ∧ 4*s/((s+1)^2+y^2) < 1 ∧
    4*(r+s)/((r+s+1)^2+(x+y)^2) = 1

def Statement_scaling : Prop :=
  ∀ R X Z c : ℚ, 0 ≤ R → 0 < Z → 0 < c →
    (c*R+c*Z)^2+(c*X)^2 = c^2*((R+Z)^2+X^2) ∧
    4*(c*R)*(c*Z)/((c*R+c*Z)^2+(c*X)^2) = 4*R*Z/((R+Z)^2+X^2)

def Statement_air : Prop :=
  ∀ R X z w : ℚ, 0 < R → 0 < z → z < w →
    (4*R*z/((R+z)^2+X^2) < 4*R*w/((R+w)^2+X^2) ↔ z*w < R^2+X^2) ∧
    (4*R*z/((R+z)^2+X^2) = 4*R*w/((R+w)^2+X^2) ↔ z*w = R^2+X^2)

def Statement_leakage : Prop :=
  ∀ p t a b : ℚ, 0 ≤ p → p ≤ 1 → 0 ≤ a → a ≤ t → t ≤ b → b ≤ 1-p →
    0 ≤ 1-p-t ∧ (1-p-t < 1-p ↔ 0 < t) ∧
    (∀ d : ℚ, (∃ u : ℚ, a ≤ u ∧ u ≤ b ∧ d = 1-p-u) ↔ 1-p-b ≤ d ∧ d ≤ 1-p-a)

def Statement_standing : Prop :=
  ∀ A B t : ℚ, 0 < A → 0 ≤ B → B ≤ A → t = (A-B)/(A+B) →
    0 ≤ t ∧ t ≤ 1 ∧ 1-t^2 = 4*A*B/(A+B)^2 ∧
    (B = 0 → 1-t^2 = 0) ∧ (A = B → 1-t^2 = 1)

def Statement_drift : Prop :=
  ∀ u v : ℚ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    |(1-u^2)-(1-v^2)| ≤ 2 * |u-v| ∧
    (1 : ℚ)-(99/100)^2 = 199/10000 ∧ (199 : ℚ)/10000 = (199/100)*(1-99/100)

def Statement_averaging : Prop :=
  ∀ p q u v : ℚ, p^2+q^2 ≤ 1 → u^2+v^2 ≤ 1 →
    (let gap := (1-((p+u)/2)^2-((q+v)/2)^2)-((1-p^2-q^2)+(1-u^2-v^2))/2
     gap = ((p-u)^2+(q-v)^2)/4 ∧ 0 ≤ gap ∧ (gap = 0 ↔ p = u ∧ q = v))

def Statement_bandpower : Prop :=
  ∀ a b c d x y : ℚ, 0 ≤ c → c < a → a ≤ 1 → 0 ≤ b → b < d → d ≤ 1 →
    d-b < a-c → 0 < x → 0 < y →
    (c+d)/2 < (a+b)/2 ∧
    ((x*a+y*b)/(x+y) < (x*c+y*d)/(x+y) ↔ x*(a-c) < y*(d-b)) ∧
    (((9 : ℚ)/10+1/5)/2 > (2/5+3/5)/2 ∧ ((9 : ℚ)/10+3*(1/5))/4 < (2/5+3*(3/5))/4)

def Statement_extrapolation : Prop :=
  ∀ a b c : ℚ, 0 ≤ a → a < b → b ≤ 1 → c = 3*b-2*a → c ≤ 1 →
    c-b = 2*(b-a) ∧ (∀ z : ℚ, b-a ≤ max (|z-b|) (|z-c|)) ∧
    max (|(2*b-a)-b|) (|(2*b-a)-c|) = b-a ∧
    ((3 : ℚ)*(2/5)-2*(3/10) = 3/5 ∧ (3 : ℚ)/5-2/5 = 1/5)

def Statement_weights : Prop :=
  ∀ a b n : ℚ, 0 < n →
    (3*n*a+n*b)/(3*n+n)-(a+b)/2 = (a-b)/4 ∧
    ((3*n*a+n*b)/(3*n+n) = (a+b)/2 ↔ a = b)

def Statement_bins : Prop :=
  ∀ a b s m t : ℚ, m = s/2561 → t = (s-(a+b)/2)/2560 →
    (250 : ℚ)+2560*(25/16) = 4250 ∧ t-m = (m-(a+b)/2)/2560 ∧
    (t = m ↔ a+b = 2*m) ∧ (0 ≤ m → m ≤ 1 → 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      |t-m| ≤ 1/2560)

end
end LeapLib.Source.acoustics524
