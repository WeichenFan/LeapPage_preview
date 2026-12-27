import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Scalar consequences of ideal bending, censored observations and
   separate fracture-energy models. Direction cosines and positive
   geometric constants are inputs. A rational p represents a free
   section or crack factor. Actual pi is used only in real formulas.
   No measured forces are asserted as equations of the beam model. -/
namespace LeapLib.Source.flexure452
noncomputable section

def Statement_moment : Prop :=
  ∀ p d L c F S I M : ℚ, 0 < p → 0 < d → 0 < L → 0 < c →
    I = p*d^4/64 → M = F*L*c →
    (S*I = M*(d/2) ↔ p*S*d^3 = 32*F*L*c)

def Statement_angle : Prop :=
  ∀ F c s : ℚ, 0 < F → 0 < s → s < c → c^2+s^2 = 1 →
    (F*c)^2+(F*s)^2 = F^2 ∧ F*s < F*c ∧
    (F*c-F*s)/(F*c) = (c-s)/c ∧ (F*c)/(F*s) = c/s

def Statement_length : Prop :=
  ∀ a b u v : ℚ, 0 < a → a < b → 0 < u → u*a = v*b →
    v = u*a/b ∧ u-v = u*(b-a)/b ∧ 0 < v ∧ v < u

def Statement_size : Prop :=
  ∀ r d L c C F G : ℚ, 0 < r → 0 < d → 0 < L → 0 < c →
    F*(L*c) = C*d^3 →
    (G*(r*L*c) = C*(r*d)^3 ↔ G = r^2*F) ∧
    (G*(L*c) = C*(r*d)^3 ↔ G = r^3*F)

def Statement_curvature : Prop :=
  ∀ E H I d k h M u v : ℚ, 0 < E → E < H → 0 < I → 0 < d → 0 < k →
    E*I*k = M → H*I*h = M → u = E*k*d/2 → v = H*h*d/2 →
    u*I = M*d/2 ∧ u = v ∧ h < k ∧ u < H*k*d/2

def Statement_energy : Prop :=
  ∀ p d L E S P I W : ℚ, 0 < p → 0 < d → 0 < L → 0 < E → 0 < S →
    I = p*d^4/64 → 32*P*L = p*S*d^3 → 6*E*I*W = P^2*L^3 →
    96*E*W = p*S^2*d^2*L ∧ 0 < W

def Statement_contact : Prop :=
  ∀ F c s m T : ℚ, 0 < F → 0 < c → 0 < s → 0 ≤ m → |T| ≤ m*F →
    F*(c-m*s) ≤ F*c+T*s ∧ F*c+T*s ≤ F*(c+m*s) ∧
    (m*s < c → (F*c+T*s)/(c+m*s) ≤ F ∧ F ≤ (F*c+T*s)/(c-m*s)) ∧
    (c ≤ m*s → ∃ t : ℚ, |t| ≤ m*F ∧ F*c+t*s = 0)

def Statement_axial : Prop :=
  ∀ F C d L c s : ℚ, 0 < C → 0 < d → 0 < L → 0 < c → 0 < s → d*s/8 < L*c →
    F*L*c-F*d*s/8 = C*d^3 →
    F = C*d^3/(L*c-d*s/8) ∧ C*d^3/(L*c) < F

def Statement_neutral : Prop :=
  ∀ d L c s z : ℚ, 0 < d → 0 < L → 0 < c → 0 ≤ s →
    (-s*d^2-16*L*c*z = 0 ↔ z = -s*d^2/(16*L*c)) ∧
    ((∀ y : ℚ, -d/2 ≤ y → y ≤ d/2 → -s*d^2-16*L*c*y ≤ 0) ↔ 8*L*c ≤ s*d)

def Statement_offset : Prop :=
  ∀ a b u v h : ℚ, 0 < a → a < b → 0 < v → v < u → 0 < a+h →
    u*(a+h) = v*(b+h) →
    h = (v*b-u*a)/(u-v) ∧ (0 ≤ h ↔ u*a ≤ v*b) ∧
    1/v-1/u = (b-a)/(u*(a+h))

def Statement_fit : Prop :=
  ∀ x y z u v w d b t : ℚ, 0 < x → 0 < y → 0 < z →
    d = x^2+y^2+z^2 → d*b = x*u+y*v+z*w →
    (u-x*t)^2+(v-y*t)^2+(w-z*t)^2 =
      ((u-x*b)^2+(v-y*b)^2+(w-z*b)^2)+d*(t-b)^2 ∧
    (t ≠ b → (u-x*b)^2+(v-y*b)^2+(w-z*b)^2 < (u-x*t)^2+(v-y*t)^2+(w-z*t)^2)

def Statement_leverage : Prop :=
  ∀ q x y k b a h : ℚ, 0 < x → x^2 < q →
    q*b = k → (q-x^2)*a = k-x*y → h = x^2/q →
    0 < h ∧ h < 1 ∧ y-x*a = (y-x*b)/(1-h)

def Statement_censor : Prop :=
  ∀ p y : ℚ, 5 < y →
    max (5-p) 0 ≤ |y-p| ∧
    (∀ e : ℚ, 0 < e → ∃ z : ℚ, 5 < z ∧ |z-p| < max (5-p) 0 + e) ∧
    (p ≤ 5 → max (5-p) 0 < |y-p|) ∧
    (5 < p → ∃ z : ℚ, 5 < z ∧ |z-p| = 0)

def Statement_uncertainty : Prop :=
  ∀ f F g l L m b c a h d k : ℚ,
    0 < f → f ≤ F → F ≤ g → 0 < l → l ≤ L → L ≤ m →
    0 < b → b ≤ c → c ≤ a → 0 < h → h ≤ d → d ≤ k →
    f*l*b/k^3 ≤ F*L*c/d^3 ∧ F*L*c/d^3 ≤ g*m*a/h^3

def Statement_bias : Prop :=
  ∀ x y u v : ℚ, 0 < x → 0 < y → x*u = 1 → y*v = 1 →
    (u+v)/2 - 2/(x+y) = (x-y)^2/(2*x*y*(x+y)) ∧
    (x ≠ y → 2/(x+y) < (u+v)/2)

def Statement_limits : Prop :=
  ∀ a b c d : ℚ, 0 ≤ a → a ≤ b → 0 ≤ c → c ≤ d →
    ((∃ k : ℚ, 0 ≤ k ∧ a ≤ k ∧ k ≤ b ∧ c ≤ k ∧ k ≤ d) ↔ a ≤ d ∧ c ≤ b)

def Statement_threshold : Prop :=
  ∀ h : ℚ, 0 < h → h ≤ 1/4 →
    5 < 5+h ∧ |(5+h)-4| / 2 < 3/4 ∧ 3/4 < (1/2+ |(5+h)-7|)/2 ∧
    3/4 < |(7 : ℚ)-4| / 2 ∧ (1/2+ |(7 : ℚ)-7|)/2 < 3/4

def Statement_release : Prop :=
  ∀ R B a h u v : ℚ, 0 < R → 0 < B → 0 ≤ a → 0 < h →
    u = R*a-B*a^2/2 → v = R*(a+h)-B*(a+h)^2/2 →
    (v-u)/h = R-B*(a+h/2) ∧ (v-u)/h < R-B*a ∧
    (v < u ↔ R < B*(a+h/2)) ∧ (v = u ↔ R = B*(a+h/2))

def Statement_barrier : Prop :=
  ∀ R B a t : ℚ, 0 < R → 0 < B → 0 ≤ a → B*t = R →
    0 < t ∧ t = R/B ∧
    (R*t-B*t^2/2)-(R*a-B*a^2/2) = B*(a-t)^2/2 ∧
    (a ≠ t → R*a-B*a^2/2 < R*t-B*t^2/2)

def Statement_notch : Prop :=
  ∀ p a E g u v : ℚ, 0 < p → 0 < a → 0 < E → 0 < g → 0 < u → 0 < v →
    p*a*u^2 = E*g → p*(4*a)*v^2 = E*g → v = u/2

def Statement_detection : Prop :=
  ∀ a b t h : ℚ, ∀ f : ℚ → ℚ, a < b → (∀ x y : ℚ, x ≤ y → f x ≤ f y) →
    f a < h → h ≤ f b → f t = h → (∀ x : ℚ, x < t → f x < h) →
    a < t ∧ t ≤ b ∧
    ((f t-f a)*(b-a) = (f b-f a)*(t-a) → t = a+(h-f a)*(b-a)/(f b-f a))

def Statement_sampling : Prop :=
  ∀ b h a t : ℚ, b < h → h < b+a →
    b+4*a*0*(1-0) < h ∧ b+4*a*1*(1-1) < h ∧
    h < b+4*a*(1/2)*(1-1/2) ∧
    b+4*a*t*(1-t) ≤ b+a ∧ (b+4*a*t*(1-t) = b+a ↔ t = 1/2)

def Statement_fragment : Prop :=
  ∀ x y a p : ℚ, 0 < x → 0 < y → 0 < a → 0 < p →
    a*x+a*y = a*(x+y) ∧
    (p*x+2*a)+(p*y+2*a) = (p*(x+y)+2*a)+2*a ∧
    p*(x+y)+2*a < (p*x+2*a)+(p*y+2*a)

def Statement_balance : Prop :=
  ∀ m n u v w g a H : ℚ, 0 < m → 0 < n → 0 < g → 0 < a →
    (m+n)*w = m*u+n*v →
    (m*u^2+n*v^2)/2 = (m+n)*w^2/2 + m*n*(u-v)^2/(2*(m+n)) ∧
    ((m*u^2+n*v^2)/2 + 2*g*a ≤ H →
      (m+n)*w^2/2 + 2*g*a ≤ H ∧
      m*n*(u-v)^2 ≤ 2*(m+n)*(H-2*g*a-(m+n)*w^2/2))

end
end LeapLib.Source.flexure452
