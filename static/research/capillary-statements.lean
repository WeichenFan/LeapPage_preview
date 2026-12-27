import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite rational consequences of the displayed balances and observation rules.
   W = surface tension times the contact-angle cosine, D = density times gravity,
   m = dynamic viscosity, S = slope of squared length. The geometry, constitutive
   equations, constant coefficients and derivatives are external assumptions. -/
namespace LeapLib.Source.capillary415
noncomputable section

def Statement_laplace : Prop :=
  ∀ a r W P B : ℚ, 0 < a → 0 < r → 0 < W →
    P*(a*r^2) = 2*a*r*W → B*(2*r) = 2*W →
    P = 2*W/r ∧ 0 < B ∧ P = 2*B

def Statement_balance : Prop :=
  ∀ r s W D H J z : ℚ, 0 < r → r < s → 0 < W → 0 < D →
    D*H*r^2 = 2*r*W → D*J*s^2 = 2*s*W →
    H = 2*W/(D*r) ∧ J = 2*W/(D*s) ∧ J < H ∧
    2*W/s-D*z < 2*W/r-D*z

def Statement_contact : Prop :=
  ∀ k c d H J : ℚ, 0 < k → H = k*c → J = k*d →
    H-J = k*(c-d) ∧ (H = 0 ↔ c = 0) ∧
    (c < 0 → 0 < d → H < 0 ∧ 0 < J)

def Statement_inclined : Prop :=
  ∀ H s x : ℚ, 0 < H → 0 < s → s ≤ 1 → x*s = H →
    x = H/s ∧ H ≤ x ∧ (x = H ↔ s = 1) ∧
    (s = 4/5 → x = 5*H/4 ∧ x-H = H/4)

def Statement_coupled : Prop :=
  ∀ r W D m H S : ℚ, 0 < r → 0 < W → 0 < D → 0 < m →
    H*D*r = 2*W → 2*m*S = W*r →
    H*S = W^2/(D*m) ∧
    ∀ k : ℚ, 0 < k →
      H*D*(k*r) = 2*(k*W) ∧ 2*(k^2*m)*S = (k*W)*(k*r)

def Statement_separation : Prop :=
  ∀ E m S r W : ℚ, 0 < E → 0 < m → 0 < S → 0 < r →
    E*r = 2*W → 2*m*S = W*r →
    r^2 = 4*m*S/E ∧ W = E*r/2 ∧
    ∀ x : ℚ, (E*x^2 = 4*m*S ↔ x = r ∨ x = -r) ∧
      (0 < x → E*x^2 = 4*m*S → x = r)

def Statement_flux : Prop :=
  ∀ a r m W L P Q v S : ℚ, 0 < a → 0 < r → 0 < m → 0 < W → 0 < L →
    P*r = 2*W → 8*m*L*Q = a*r^4*P → Q = a*r^2*v → S = 2*L*v →
    L*v = W*r/(4*m) ∧ S = W*r/(2*m) ∧ L*v < S

def Statement_concave : Prop :=
  ∀ x y z a : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 < a →
    y^2 = x^2+a → z^2 = y^2+a →
    x < y ∧ y < z ∧ z-y < y-x

def Statement_baseline : Prop :=
  ∀ t u S b x y : ℚ, 0 < t → t < u → x = S*t+b → y = S*u+b →
    (y-x)/(u-t) = S ∧ (u*x-t*y)/(u-t) = b ∧ x/t-S = b/t ∧
    (t*x+u*y)/(t^2+u^2)-S = b*(t+u)/(t^2+u^2)

def Statement_timing : Prop :=
  ∀ t u d S x y : ℚ, 0 < S → 0 ≤ d → d < t → t ≤ u →
    x = S*(t-d) → y = S*(u-d) →
    (t < u → S = (y-x)/(u-t) ∧ d = (t*y-u*x)/(y-x)) ∧
    (t = u → d < (t+d)/2 ∧ (t+d)/2 < t ∧
      x = (2*S)*(t-(t+d)/2) ∧ y = (2*S)*(u-(t+d)/2))

def Statement_offset : Prop :=
  ∀ x y t u e d S : ℚ, 0 ≤ x → x < y → t < u → y^2-x^2 = S*(u-t) →
    ((y+e)^2-(x+e)^2)/((u+d)-(t+d))-S = 2*e*(y-x)/(u-t) ∧
    (((y+e)^2-(x+e)^2)/((u+d)-(t+d)) = S ↔ e = 0)

def Statement_viscosity : Prop :=
  ∀ k t X m n a b u v : ℚ, 0 < k → 0 < t → 0 < X → 0 < m → m < n →
    m*a = k*t → n*b = k*t → k*u = m*X → k*v = n*X →
    a/b = n/m ∧ v/u = n/m ∧ b < a ∧ u < v

def Statement_limits : Prop :=
  ∀ a x b c y d l t h : ℚ, 0 ≤ a → a ≤ x → x ≤ b → b < c →
    c ≤ y → y ≤ d → 0 < l → l ≤ t → t ≤ h →
    (c^2-b^2)/h ≤ (y^2-x^2)/t ∧ (y^2-x^2)/t ≤ (d^2-a^2)/l ∧
    -((d^2-a^2)/l) ≤ (x^2-y^2)/t ∧ (x^2-y^2)/t ≤ -((c^2-b^2)/h) ∧
    0 < (c^2-b^2)/h

def Statement_criterion : Prop :=
  ∀ q e b : ℚ, 0 ≤ q → 0 ≤ e → 0 < b →
    ((∀ x : ℚ, 0 ≤ x → |x-q| ≤ e → b ≤ x) ↔ b ≤ q-e) ∧
    ((∀ x : ℚ, 0 ≤ x → |x-q| ≤ e → x < b) ↔ q+e < b) ∧
    (q-e < b → b ≤ q+e →
      ∃ x y : ℚ, 0 ≤ x ∧ |x-q| ≤ e ∧ x < b ∧
        0 ≤ y ∧ |y-q| ≤ e ∧ b ≤ y)

def Statement_scaling : Prop :=
  ∀ t x y z : ℚ, 0 < t → 0 < x → 0 ≤ y → 0 ≤ z →
    ((∃ S : ℚ, 0 < S ∧ x^2 = S*t ∧ y^2 = S*(4*t) ∧ z^2 = S*(9*t)) ↔
      y = 2*x ∧ z = 3*x)

def Statement_fixedstep : Prop :=
  ∀ x a u v : ℚ, 0 < x → 0 < a → u*x = a → v*(x/2) = a →
    (x+u)^2-(x^2+2*a) = a^2/x^2 ∧ 0 < a^2/x^2 ∧
    (x/2+v)^2-((x/2)^2+2*a) = 4*(a^2/x^2)

def Statement_splitstep : Prop :=
  ∀ x a u v w : ℚ, 0 < x → 0 < a →
    u*x = a → v*x = a/2 → w*(x+v) = a/2 →
    0 < w ∧ w < v ∧
    (x+v+w)^2-(x^2+2*a) = v^2+w^2 ∧
    0 < (x+v+w)^2-(x^2+2*a) ∧
    (x+v+w)^2-(x^2+2*a) < (x+u)^2-(x^2+2*a)

def Statement_invariant : Prop :=
  ∀ x S h k b : ℚ, 0 ≤ x → 0 < S → 0 ≤ h → 0 ≤ k → x ≤ b →
    x+S*h+S*k = x+S*(h+k) ∧ 0 ≤ (b-x)/S ∧
    x+S*((b-x)/S) = b ∧ (b ≤ x+S*h ↔ (b-x)/S ≤ h)

def Statement_gravity : Prop :=
  ∀ P D H B L u v : ℚ, 0 < D → 0 < H → 0 < B → 0 < L →
    P = D*H → B*L*u = P → B*L*v = P-D*L →
    0 < u ∧ v/u = (H-L)/H ∧ (v = 0 ↔ L = H) ∧
    (L < H → 0 < v ∧ v < u) ∧ (H < L → v < 0)

def Statement_porous : Prop :=
  ∀ k m f L P q v S : ℚ, 0 < k → 0 < m → 0 < f → f ≤ 1 → 0 < L → 0 < P →
    m*L*q = k*P → q = f*v → S = 2*L*v →
    S = 2*k*P/(m*f) ∧ (f < 1 → f*S < S) ∧
    ∀ r W : ℚ, 0 < r → 8*k = f*r^2 → P*r = 2*W → S = W*r/(2*m)

def Statement_bundle : Prop :=
  ∀ r s k x y E M : ℚ, 0 < r → r < s → 0 < k →
    x^2 = k*r → y^2 = k*s →
    E*(r^2+s^2) = r^2*x^2+s^2*y^2 → M*(r^2+s^2) = r^2*x+s^2*y →
    E = k*(r^3+s^3)/(r^2+s^2) ∧
    E-M^2 = r^2*s^2*(x-y)^2/(r^2+s^2)^2 ∧ M^2 < E

def Statement_stepped : Prop :=
  ∀ A B P Q q : ℚ, 0 < A → 0 < B → 0 < P → Q*(A+B) = P → q*B = P →
    0 < Q ∧ Q < q ∧ q-Q = Q*A/B ∧ (A = 16*B → q = 17*Q)

def Statement_evaporate : Prop :=
  ∀ K b L v : ℚ, 0 < K → 0 < b → 0 < L → v*L = K-b*L^2 →
    (v = 0 ↔ L^2 = K/b) ∧ (0 < v ↔ L^2 < K/b) ∧ (v < 0 ↔ K/b < L^2)

def Statement_streak : Prop :=
  ∀ p w f h g k A B : ℚ, 0 < p → 0 < w → 0 < f → f ≤ 1 → 0 < h →
    0 < g → g ≤ 1 → 0 < k → A = p*w*f*h → B = p*w*g*k →
    A/(p*w) = f*h ∧ (A = B ↔ f*h = g*k) ∧
    0 < f/2 ∧ f/2 < f ∧ f/2 ≤ 1 ∧ h < 2*h ∧ A = p*w*(f/2)*(2*h)

end
end LeapLib.Source.capillary415
