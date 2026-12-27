import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Rational statements about enthalpy increments and finite observations.
   Single-phase examples take fixed pressure and composition.
   The integral reductions, calibration models and reading bounds are inputs.
   Units and exceptional cases are given in the accompanying SI map. -/
namespace LeapLib.Source.thermal395
noncomputable section

def Statement_origin : Prop :=
  ∀ x y r s : ℚ,
    (x-r) - (s-r) = x-s ∧ (y-r)-(x-r) = (y-s)-(x-s) ∧
    ((x-r)-(x-s) = 0 ↔ r = s)

def Statement_units : Prop :=
  ∀ C M n d c m : ℚ, 0 < C → 0 < M → 0 < n → c*(M/1000) = C → m = n*M/1000 →
    c = 1000*C/M ∧ c = 1000*(C/M) ∧ C/M < c ∧ m*c*d = n*C*d

def Statement_affine : Prop :=
  ∀ a b t x y H : ℚ, 0 < x → 0 < y →
    H = a*(y-x) + b*((y-t)^2-(x-t)^2)/2 →
    H = (a+b*((x+y)/2-t))*(y-x) ∧
    H = ((a+b*(x-t)) + (a+b*(y-t)))*(y-x)/2

def Statement_bias : Prop :=
  ∀ a b d H : ℚ, 0 < b → d ≠ 0 → 0 < a → 0 < a+b*d →
    H = a*d + b*d^2/2 →
    H-a*d = b*d^2/2 ∧ a*d < H ∧ H-(a+b*d)*d = -b*d^2/2 ∧ H < (a+b*d)*d

def Statement_midpoint : Prop :=
  ∀ c b d u : ℚ, 0 < b → 0 < d → b*d^2 < 3*c →
    0 < c+b*(u^2-d^2/3) ∧ c-b*d^2/3 < c ∧
    (c*d + b*(d^3-d^2*d)/3) - (c*(-d) + b*((-d)^3-d^2*(-d))/3) = 2*c*d ∧
    (c*(d/2) + b*((d/2)^3-d^2*(d/2))/3) - (c*(-d) + b*((-d)^3-d^2*(-d))/3)
      = 3*c*d/2 - b*d^3/8 ∧ 3*c*d/2 - b*d^3/8 < 3*c*d/2

def Statement_secant : Prop :=
  ∀ a b w u H L : ℚ, 0 ≤ b → 0 < w → 0 ≤ u → u ≤ w →
    H = a*u+b*u^2/2 → L*w = u*(a*w+b*w^2/2) →
    L-H = b*u*(w-u)/2 ∧ 0 ≤ L-H ∧ L-H ≤ b*w^2/8 ∧
    (u = w/2 → L-H = b*w^2/8)

def Statement_averaging : Prop :=
  ∀ d e A B M : ℚ, 0 < d → 0 < e → M*(d+e) = d*A+e*B →
    M = (d*A+e*B)/(d+e) ∧ 2*(d+e)*(M-(A+B)/2) = (d-e)*(A-B) ∧
    (M = (A+B)/2 ↔ d = e ∨ A = B)

def Statement_derivative : Prop :=
  ∀ X Y c u v p q w D : ℚ, 0 < w → 0 ≤ p → 0 ≤ q → |u| ≤ p → |v| ≤ q →
    D*w = (Y+c+v)-(X+c+u) →
    D-(Y-X)/w = (v-u)/w ∧ |D-(Y-X)/w| ≤ (p+q)/w ∧
    (u = v → D = (Y-X)/w)

def Statement_inverse : Prop :=
  ∀ x y H A B : ℚ, 0 < x → 0 < H → 0 < A → A ≤ B →
    A*(y-x) ≤ H → H ≤ B*(y-x) →
    x < y ∧ x+H/B ≤ y ∧ y ≤ x+H/A

def Statement_plateau : Prop :=
  ∀ x t y A B L u v H : ℚ, 0 < x → x < t → t < y →
    0 < A → 0 < B → 0 < L → 0 ≤ u → u < v → v ≤ 1 →
    H = A*(t-x)+L+B*(y-t) →
    H - (A*(t-x)+B*(y-t)) = L ∧
    A*(t-x)+u*L < A*(t-x)+v*L ∧ 0 < (v-u)*L ∧ A*(t-t) = 0

def Statement_balance : Prop :=
  ∀ A B x y t : ℚ, 0 < A → 0 < B → 0 < x → x < y →
    A*(t-x)+B*(t-y) = 0 →
    t = (A*x+B*y)/(A+B) ∧ x < t ∧ t < y ∧
    (∀ z : ℚ, A*(z-x)+B*(z-y) = 0 → z = t)

def Statement_vessel : Prop :=
  ∀ n h C e r F D : ℚ, 0 < n → 0 < C → 0 ≤ r → |e| ≤ r →
    F = n*h+C → D = C+e →
    F/n-h = C/n ∧ h < F/n ∧ (F-C)/n = h ∧
    (F-D)/n-h = -e/n ∧ |(F-D)/n-h| ≤ r/n

def Statement_pairs : Prop :=
  ∀ h c e X Y : ℚ, X = h+c-e → Y = h+c+e →
    (X+Y)/2-h = c ∧ (X-Y)^2/4 = e^2 ∧ (e = 0 → X = Y) ∧
    (∀ r : ℚ, 0 < r → ∃ z : ℚ, (z-z)^2/4 = 0 ∧ r < (z+z)/2-h)

def Statement_scale : Prop :=
  ∀ x y H k c : ℚ, 0 < x → x < y → 0 < H → 0 < k →
    (k*y+c)-(k*x+c) = k*(y-x) ∧
    H/((k*y+c)-(k*x+c)) = H/(y-x)/k ∧
    (1 < k → H/((k*y+c)-(k*x+c)) < H/(y-x))

def Statement_isolate : Prop :=
  ∀ h w e r : ℚ, 0 < h → 0 < w → 0 < e → r = w*e/(h*w+e) →
    0 < r ∧ r < w ∧ h*r/2+h*r/2 = h*r ∧ 0 < h*r ∧ h*r < e

def Statement_entropy : Prop :=
  ∀ x y u v A B : ℚ, 0 < x → x < y → x ≤ u → u ≤ y → x ≤ v → v ≤ y →
    0 ≤ A → 0 ≤ B →
    (A+B)/y ≤ A/u+B/v ∧ A/u+B/v ≤ (A+B)/x

def Statement_sweep : Prop :=
  ∀ a b h k F R : ℚ, 0 < a → 0 < b → 0 < h → 0 < k →
    F = a*h+(a+b*h)*k → R = -(a+b*(h+k))*k-(a+b*h)*h →
    F+R = -b*(h^2+k^2) ∧ F+R < 0 ∧
    (a+b*(h+k)/2)*(h+k) + (a+b*(h+k)-b*(h+k)/2)*(-(h+k)) = 0

def Statement_reproduce : Prop :=
  ∀ h d e c : ℚ, 0 ≤ d → d < e → e ≤ c →
    ((h-d)+(h+d))/2 = ((h-e)+(h+e))/2 ∧
    ((h-d)-(h+d))^2/4 < ((h-e)-(h+e))^2/4 ∧
    ((h-d+c)-(h+d+c))^2/4 = d^2 ∧
    (|(h-d)-h| + |(h+d)-h|)/2 = d ∧ (|(h-d+c)-h| + |(h+d+c)-h|)/2 = c ∧ d < c

def Statement_domain : Prop :=
  ∀ x w A B C : ℚ, 0 < x → 0 < w → 0 < B → 2*B < A →
    (C-A)*w = (B-A)*((x+2*w)-x) →
    0 < A ∧ C = 2*B-A ∧ C < 0

def Statement_correction : Prop :=
  ∀ X c k n r H J : ℚ, 0 < k → 0 < n →
    H = k*(X+c)/n-r → J = (k*X+c)/n-r →
    H-J = (k-1)*c/n ∧ (H = J ↔ k = 1 ∨ c = 0) ∧ H+r = k*(X+c)/n

def Statement_conditioning : Prop :=
  ∀ a b m n d e X Y : ℚ, 0 < d → 0 < e → X = a+b*m → Y = a+b*n →
    (m+d ≤ n-e → m < n) ∧
    (m ≠ n → b = (Y-X)/(n-m) ∧ a = (n*X-m*Y)/(n-m)) ∧
    (m = n → X = Y ∧ ∀ k : ℚ, X = (X-k*m)+k*m ∧ Y = (X-k*m)+k*n)

def Statement_defect : Prop :=
  ∀ X Y d e p q : ℚ, 0 ≤ p → 0 ≤ q →
    ((∃ M : ℚ, |(X-d)-M| ≤ p+q ∧ |(Y-e)-M| ≤ p+q) ↔
      |(X-d)-(Y-e)| ≤ 2*(p+q))

def Statement_closure : Prop :=
  ∀ x y z u v w p q r : ℚ, 0 ≤ p → 0 ≤ q → 0 ≤ r →
    |u| ≤ p → |v| ≤ q → |w| ≤ r →
    (y-x)+(z-y) = z-x ∧ ((y-x)+u)+((z-y)+v)-((z-x)+w) = u+v-w ∧
    |((y-x)+u)+((z-y)+v)-((z-x)+w)| ≤ p+q+r

def Statement_model : Prop :=
  ∀ d e a b : ℚ, 0 < d → 0 < e → 0 < a →
    (d*a+e*b = 0 ↔ b = -(d*a)/e) ∧
    (d*a+e*b = 0 → b < 0 ∧ 0 < d*a ∧ |d*a| + |e*b| = 2*d*a)

end
end LeapLib.Source.thermal395
