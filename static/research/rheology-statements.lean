import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Simple shear. g,h denote shear rates and t,u often denote stresses.
   Apparent viscosity is defined at positive rate. Fractional powers
   enter as supplied ratios or through a squared consistency coefficient.
   The two-path bounds compare observations at a common rate only. -/
namespace LeapLib.Source.rheology537
noncomputable section

def Statement_ratio : Prop :=
  ∀ g t e : ℚ, 0 < g →
    (e = t/g ↔ t = g*e) ∧ (∀ a b : ℚ, 0*a = 0*b) ∧
    ((0 : ℚ)*1 = 0 ∧ (0 : ℚ)*2 = 0 ∧ (1 : ℚ) ≠ 2)

def Statement_newton : Prop :=
  ∀ g h t u : ℚ, 0 < g → 0 < h → 0 ≤ t → 0 ≤ u →
    ((∃ m : ℚ, 0 ≤ m ∧ t = m*g ∧ u = m*h) ↔ t*h = u*g) ∧
    (∀ m n : ℚ, t = m*g → t = n*g → m = n)

def Statement_secant : Prop :=
  ∀ g h t u : ℚ, 0 < g → g < h → 0 < t → t < u →
    (u/h < t/g ↔ u*g < t*h) ∧ (u/h < t/g ↔ u/t < h/g) ∧
    ((2 : ℚ) < 4 ∧ (4 : ℚ)/4 < 2/1)

def Statement_half : Prop :=
  ∀ g t s h u : ℚ, 0 < g → 0 < t → 0 < s → h = g*s^2 → u = t*s →
    0 < h ∧ u/t = s ∧ (u/h)/(t/g) = 1/s ∧
    (1 < s → t < u ∧ u/h < t/g)

def Statement_double : Prop :=
  ∀ g K : ℚ, 0 < g → 0 < K →
    K*(2*g)^2 = 4*(K*g^2) ∧ K*(2*g)^2/(2*g) = 2*(K*g^2/g) ∧
    K*g^2/g < K*(2*g)^2/(2*g)

def Statement_third : Prop :=
  ∀ g t h u : ℚ, 0 < g → 0 < t → h = 2^3*g → u = 2*t →
    h/g = 8 ∧ u/h = (t/g)/4 ∧ u/h < t/g ∧
    ((6 : ℚ)/8 = 3/4 ∧ (6 : ℚ)/8 < 3/1)

def Statement_zero : Prop :=
  ∀ t g h : ℚ, 0 < t → 0 < g → g < h →
    0 < t/h ∧ t/h < t/g ∧ ¬ (∃ m : ℚ, t = m*g ∧ t = m*h)

def Statement_flux : Prop :=
  ∀ g m : ℚ, 0 < m →
    m*g*g = m*g^2 ∧ 0 ≤ m*g*g ∧ (m*g*g = 0 ↔ g = 0) ∧
    m*(-g)*(-g) = m*g*g ∧ m*(-g) = -(m*g)

def Statement_energy : Prop :=
  ∀ g t h u s : ℚ, 0 < g → 0 < t → 0 < s → h = g*s^2 → u = t*s →
    u*h/(t*g) = s^3 ∧ (1 < s → t*g < u*h)

def Statement_average : Prop :=
  ∀ g h m : ℚ, 0 < m →
    (m*g^2+m*h^2)/2-m*((g+h)/2)^2 = m*(g-h)^2/4 ∧
    m*((g+h)/2)^2 ≤ (m*g^2+m*h^2)/2 ∧
    (m*((g+h)/2)^2 = (m*g^2+m*h^2)/2 ↔ g = h)

def Statement_apparent : Prop :=
  ∀ g h t u a b : ℚ, 0 < g → 0 < h → t = a*g → u = b*h →
    (t+u)/(g+h) = (g*a+h*b)/(g+h) ∧
    (t+u)/(g+h)-(a+b)/2 = (g-h)*(a-b)/(2*(g+h)) ∧
    (((3 : ℚ)+3)/(1+3) = 3/2 ∧ ((3 : ℚ)/1+3/3)/2 = 2)

def Statement_bias : Prop :=
  ∀ g h m c : ℚ, 0 < g → g < h → 0 < m → 0 < c →
    (m*h+c)/h < (m*g+c)/g ∧
    ((m*g+c)/g-(m*h+c)/h)*(g*h) = c*(h-g) ∧ m*g/g = m*h/h

def Statement_scale : Prop :=
  ∀ g h t u c d : ℚ, 0 < g → 0 < h → 0 < c → 0 < d →
    c*t/(d*g) = (c/d)*(t/g) ∧ (t/g < u/h ↔ c*t/(d*g) < c*u/(d*h)) ∧
    (t/g = u/h ↔ c*t/(d*g) = c*u/(d*h))

def Statement_error : Prop :=
  ∀ l h a b g t : ℚ, 0 < l → l ≤ g → g ≤ h → 0 < a → a ≤ t → t ≤ b →
    0 < a/h ∧ a/h ≤ t/g ∧ t/g ≤ b/l ∧
    (g = h → t = a → t/g = a/h) ∧ (g = l → t = b → t/g = b/l)

def Statement_sweep : Prop :=
  ∀ u v z : ℚ,
    |u-v| / 2 ≤ (|z-u| + |z-v|)/2 ∧
    (|((u+v)/2)-u| + |((u+v)/2)-v|)/2 = |u-v| / 2 ∧
    (|v-u| + |v-v|)/2 = |u-v| / 2

def Statement_loop : Prop :=
  ∀ h a b : ℚ, 0 < h → b < a →
    (let p := h*((a-b)+0)/2
     let q := h*(0+(b-a))/2
     p+q = 0 ∧ |p| + |q| = h*(a-b) ∧ 0 < |p| + |q|)

def Statement_area : Prop :=
  ∀ g h a b c d : ℚ, 0 < g → g < h →
    (h-g)*(a+b)/2+(g-h)*(c+d)/2 = (h-g)*((a-c)+(b-d))/2 ∧
    ((h-g)*(a+b)/2+(g-h)*(c+d)/2 = 0 ↔ a-c = -(b-d))

def Statement_step : Prop :=
  ∀ g a b : ℚ, 0 < g → 0 < a → 0 < b →
    ((∃ C : ℚ, 0 < C ∧ a^2 = C*g ∧ b^2 = C*(4*g)) ↔ b = 2*a) ∧
    (b = 2*a ↔ b/(4*g) = (a/g)/2)

def Statement_triple : Prop :=
  ∀ a b c r : ℚ, 0 < a → 0 < r → b = r*a → c = r*b →
    b^2 = a*c ∧ ((3 : ℚ)^2 ≠ 2*5 ∧ (4 : ℚ)^2 = 2*8)

def Statement_inverse : Prop :=
  ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c → b^2 = a*c →
    0 < b/a ∧ b = (b/a)*a ∧ c = (b/a)*b ∧
    (∀ r : ℚ, b = r*a → c = r*b → r = b/a)

def Statement_window : Prop :=
  ∀ m n a b : ℚ, 0 < n → n < m →
    (m*a+n*b)/(m+n)-(a+b)/2 = (m-n)*(a-b)/(2*(m+n)) ∧
    ((a+b)/2 < (m*a+n*b)/(m+n) ↔ b < a) ∧
    ((a+b)/2 = (m*a+n*b)/(m+n) ↔ a = b)

def Statement_bound : Prop :=
  ∀ g t u e : ℚ, 0 < g → 0 ≤ e →
    (|u/g-t/g| ≤ e/g ↔ |u-t| ≤ e) ∧
    (|u/g-t/g| = e/g ↔ |u-t| = e) ∧
    (u = t+e → |u/g-t/g| = e/g)

def Statement_retention : Prop :=
  ∀ g a b : ℚ, 0 < g →
    (a/g ≠ 0 ↔ a ≠ 0) ∧ (a ≠ 0 → (b/g)/(a/g) = b/a) ∧
    (a = 0 → a/g = 0)

def Statement_drift : Prop :=
  ∀ a b c h k : ℚ, 0 < h →
    ((∃ m : ℚ, b-a = m*h ∧ c-b = m*h) ↔ c-2*b+a = 0) ∧
    (c+k)-2*(b+k)+(a+k) = c-2*b+a ∧ b-(a+c)/2 = -(c-2*b+a)/2

end
end LeapLib.Source.rheology537
