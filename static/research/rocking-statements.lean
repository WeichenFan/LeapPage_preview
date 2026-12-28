import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- A planar rectangular block has width 2b, height 2h and semi-diagonal d.
   P denotes the squared rocking parameter, not the squared frequency of a
   sinusoidal motion. The signed velocity map uses e. At equal pivot inertia
   its kinetic energy ratio is e². Impacts and free arcs are separate models.
   The numerical examples and conditional identities use rational scalars. -/
namespace LeapLib.Source.rocking565
noncomputable section

def Statement_balance : Prop :=
  ∀ m g b h F N x : ℚ, 0 < m → 0 < g → 0 < b → b < h → 0 ≤ F →
    N = m*g → N*x = F*h →
    0 ≤ x ∧ 0 < m*g*b/h ∧
    (x ≤ b ↔ F ≤ m*g*b/h) ∧ (x = b ↔ F = m*g*b/h)

def Statement_slide : Prop :=
  ∀ m g b h u : ℚ, 0 < m → 0 < g → 0 < b → b < h → 0 ≤ u →
    0 ≤ u*(m*g) ∧ (u*(m*g) < m*g*b/h ↔ u < b/h) ∧
    (u*(m*g) = m*g*b/h ↔ u = b/h) ∧ (m*g*b/h < u*(m*g) ↔ b/h < u)

def Statement_uplift : Prop :=
  ∀ m n g a b h s : ℚ, 0 < m → 0 < n → 0 < g → 0 ≤ a → 0 < b → b < h → 0 < s →
    (m*a*h ≤ m*g*b ↔ a ≤ g*b/h) ∧
    (n*a*(s*h) ≤ n*g*(s*b) ↔ a ≤ g*b/h) ∧
    g*(s*b)/(s*h) = g*b/h ∧ 0 < g*b/h ∧ 0 ≤ m*a

def Statement_pivot : Prop :=
  ∀ m g b h d J I : ℚ, 0 < m → 0 < g → 0 < b → b < h → 0 < d →
    d^2 = b^2+h^2 → J = m*((2*b)^2+(2*h)^2)/12 → I = J+m*d^2 →
    h < d ∧ J = m*d^2/3 ∧ I = 4*m*d^2/3 ∧ 0 < I ∧
    m*g*d/I = 3*g/(4*d) ∧ 0 < m*g*d/I

def Statement_frequency : Prop :=
  ∀ d g s P Q : ℚ, 0 < d → 0 < g → 0 < s →
    P = 3*g/(4*d) → Q = 3*g/(4*(s*d)) →
    0 < P ∧ 0 < Q ∧ Q = P/s ∧ (Q < P ↔ 1 < s) ∧ (Q = P ↔ s = 1)

def Statement_angle : Prop :=
  ∀ b h g : ℚ, 0 < b → b < h → 0 < g →
    0 < b/h ∧ b/h < 1 ∧ 1 < h/b ∧ (b/h)*(h/b) = 1 ∧
    g*b/h < g ∧ g < g*h/b ∧ ((3 : ℚ)/4 < 1 ∧ 1 < (4 : ℚ)/3)

def Statement_direction : Prop :=
  ∀ P a x y : ℚ, 0 < P → 0 < a → 0 < x → x < a → -a < y → y < 0 →
    P*(x-a) < 0 ∧ 0 < P*(y+a) ∧ x*(P*(x-a)) < 0 ∧ y*(P*(y+a)) < 0 ∧
    P*(0-a) < 0 ∧ 0 < P*(0+a) ∧ P*(0-a) ≠ P*(0+a)

def Statement_reflection : Prop :=
  ∀ P a x v w u : ℚ, 0 < x → x < a →
    -a < -x ∧ -x < 0 ∧
    ((v = w ∧ u = P*(x-a)) ↔ (-v = -w ∧ -u = P*(-x+a))) ∧
    -u-P*(-x+a) = -(u-P*(x-a))

def Statement_translation : Prop :=
  ∀ P a x y u v : ℚ, 0 < P → 0 < x → 0 < y →
    (u-P*(x-a))-(v-P*(y-a)) = (u-v)-P*(x-y) ∧
    (u-P*(x-a) = v-P*(y-a) ↔ u-v = P*(x-y)) ∧
    (u = P*(x-a) → v = P*(y-a) → (u < v ↔ x < y))

def Statement_restoration : Prop :=
  ∀ m b h d I u v e : ℚ, 0 < m → 0 < b → b < h → d^2 = b^2+h^2 →
    I = 4*m*d^2/3 → I*v = (I-2*m*b^2)*u → e = 1-3*b^2/(2*d^2) →
    0 < I ∧ v = e*u ∧ (u ≠ 0 → v/u = e) ∧ (u = 0 → v = 0)

def Statement_retain : Prop :=
  ∀ b h e : ℚ, 0 < b → b < h → e = 1-3*b^2/(2*(b^2+h^2)) →
    1/4 < e ∧ e < 1 ∧ 1/16 < e^2 ∧ e^2 < e ∧
    ((1 : ℚ)-3*1^2/(2*(1^2+1^2)) = 1/4)

def Statement_squash : Prop :=
  ∀ b c h e f : ℚ, 0 < b → b < c → c < h →
    e = 1-3*b^2/(2*(b^2+h^2)) → f = 1-3*c^2/(2*(c^2+h^2)) →
    e-f = 3*h^2*(c^2-b^2)/(2*(b^2+h^2)*(c^2+h^2)) ∧ f < e

def Statement_ratio : Prop :=
  ∀ b h d g s : ℚ, 0 < b → b < h → d^2 = b^2+h^2 → 0 < d → 0 < g → 0 < s →
    (s*d)^2 = (s*b)^2+(s*h)^2 ∧
    1-3*(s*b)^2/(2*(s*d)^2) = 1-3*b^2/(2*d^2) ∧
    (3*g/(4*(s*d)))/(3*g/(4*d)) = 1/s ∧ 0 < s*b ∧ s*b < s*h

def Statement_energy : Prop :=
  ∀ I e u v : ℚ, 0 < I → 0 ≤ e → e ≤ 1 → v = e*u →
    I*v^2/2 = e^2*(I*u^2/2) ∧
    I*u^2/2-I*v^2/2 = (1-e)*(1+e)*(I*u^2/2) ∧
    I*v^2/2 ≤ I*u^2/2 ∧ (I*v^2/2 = I*u^2/2 ↔ u = 0 ∨ e = 1)

def Statement_confusion : Prop :=
  ∀ I e u : ℚ, 0 < I → 0 < e → e < 1 → u ≠ 0 →
    I*(e^2*u)^2/2 = e^4*(I*u^2/2) ∧
    I*(e*u)^2/2-I*(e^2*u)^2/2 = e^2*(1-e^2)*(I*u^2/2) ∧
    I*u^2/2-I*(e*u)^2/2 < I*u^2/2-I*(e^2*u)^2/2

def Statement_twice : Prop :=
  ∀ I e f u v w z : ℚ, 0 < I → u ≠ 0 → v = e*u → w^2 = v^2 → z = f*w →
    I*z^2/2 = (e*f)^2*(I*u^2/2) ∧
    (I*z^2/2)/(I*u^2/2) = (e*f)^2 ∧ (f = e → I*z^2/2 = e^4*(I*u^2/2))

def Statement_work : Prop :=
  ∀ m g I H w : ℚ, 0 < m → 0 < g → 0 < I → 0 ≤ H → I*w^2/2 = m*g*H →
    w^2 = 2*m*g*H/I ∧ (w = 0 ↔ H = 0) ∧
    (∀ d : ℚ, 0 < d → I = 4*m*d^2/3 → w^2 = 3*g*H/(2*d^2))

def Statement_loss : Prop :=
  ∀ m g I H K u v e : ℚ, 0 < m → 0 < g → 0 < I → 0 < H → 0 < e → e < 1 →
    m*g*H = I*u^2/2 → v = e*u → m*g*K = I*v^2/2 →
    u ≠ 0 ∧ K = e^2*H ∧ K/H = e^2 ∧ 0 < K ∧ K/H < e ∧ K < H

def Statement_peak : Prop :=
  ∀ b h d c s z : ℚ, 0 < b → b < h → 0 < d → d^2 = b^2+h^2 →
    c^2+s^2 = 1 → z = h*c+b*s → h ≤ z →
    z^2+(b*c-h*s)^2 = d^2 ∧
    d-z = (b*c-h*s)^2/(d+z) ∧ z ≤ d ∧ (z = d ↔ b*c = h*s)

def Statement_threshold : Prop :=
  ∀ I m g d h w : ℚ, 0 < I → 0 < m → 0 < g → 0 < h → h < d →
    0 < m*g*(d-h) ∧ 0 < 2*m*g*(d-h)/I ∧
    (I*w^2/2 < m*g*(d-h) ↔ w^2 < 2*m*g*(d-h)/I) ∧
    (I*w^2/2 = m*g*(d-h) ↔ w^2 = 2*m*g*(d-h)/I) ∧
    (m*g*(d-h) < I*w^2/2 ↔ 2*m*g*(d-h)/I < w^2)

def Statement_support : Prop :=
  ∀ h d z r : ℚ, 0 < h → h < d → r = (z-h)/(d-h) →
    ((0 ≤ r ∧ r ≤ 1) ↔ (h ≤ z ∧ z ≤ d)) ∧
    (r = 0 ↔ z = h) ∧ (r = 1 ↔ z = d) ∧ z = (1-r)*h+r*d ∧ (0 ≤ r → 0 < z)

def Statement_product : Prop :=
  ∀ x y r s : ℚ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 →
    0 ≤ r*x ∧ r*x ≤ 1 ∧ 0 ≤ s*y ∧ s*y ≤ 1 ∧
    r*x-s*y = r*(x-y)+(r-s)*y ∧
    |r*x-s*y| ≤ r * |x-y| + |r-s| * y ∧
    r * |x-y| + |r-s| * y ≤ |x-y| + |r-s|

def Statement_crossing : Prop :=
  ∀ a b u v : ℚ, a < b → 0 < u → v < 0 →
    (let r := u/(u-v)
     let t := a+r*(b-a)
     0 < r ∧ r < 1 ∧ a < t ∧ t < b ∧ (1-r)*u+r*v = 0 ∧
     (∀ x : ℚ, (1-x)*u+x*v = 0 → x = r))

def Statement_bias : Prop :=
  ∀ r : ℚ, r ≠ 0 →
    (r+(-r))/2 = 0 ∧ (|r| + |(-r)|)/2 = |r| ∧ 0 < (|r| + |(-r)|)/2 ∧
    (((1 : ℚ)/100+(-1)/100)/2 = 0 ∧ (|(1 : ℚ)/100| + |(-1 : ℚ)/100|)/2 = 1/100)

end
end LeapLib.Source.rocking565
