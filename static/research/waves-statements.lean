import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Homogeneous isotropic body-wave speeds, conditional algebra only.
   r is density, K and G are bulk and shear moduli. p,s denote positive
   speeds. Bounds on observations, interpolation, pressure-response laws,
   travel segments and clock offsets require their stated extra premises. -/
namespace LeapLib.Source.rocks501
noncomputable section

def Statement_velocity : Prop :=
  ∀ r K G p s : ℚ, 0 < r → 0 < K → 0 < G → 0 < p → 0 < s →
    3*r*p^2 = 3*K+4*G → r*s^2 = G →
    3*p^2-4*s^2 = 3*K/r ∧ 4*s^2 < 3*p^2 ∧ s < p

def Statement_recover : Prop :=
  ∀ r p s K G H J : ℚ, 0 < r → 0 < p → 0 < s →
    3*r*p^2 = 3*K+4*G → r*s^2 = G → 3*r*p^2 = 3*H+4*J → r*s^2 = J →
    K = r*(3*p^2-4*s^2)/3 ∧ K = H ∧ G = J

def Statement_density : Prop :=
  ∀ r K G p s c : ℚ, 0 < r → 0 < K → 0 < G → 0 < p → 0 < s → 0 < c →
    3*r*p^2 = 3*K+4*G → r*s^2 = G →
    0 < c*r ∧ 0 < c*K ∧ 0 < c*G ∧ 3*(c*r)*p^2 = 3*(c*K)+4*(c*G) ∧
    (c*r)*s^2 = c*G ∧ (c ≠ 1 → c*K ≠ K ∧ c*G ≠ G)

def Statement_admissible : Prop :=
  ∀ r p s : ℚ, 0 < r → 0 < p → 0 < s →
    ((∃ K G : ℚ, 0 < K ∧ 0 < G ∧ 3*r*p^2 = 3*K+4*G ∧ r*s^2 = G) ↔ 4*s^2 < 3*p^2)

def Statement_ratio : Prop :=
  ∀ r K G p s : ℚ, 0 < r → 0 < K → 0 < G → 0 < p → 0 < s →
    3*r*p^2 = 3*K+4*G → r*s^2 = G →
    K/G = p^2/s^2-4/3 ∧ 4/3 < p^2/s^2

def Statement_difference : Prop :=
  ∀ r K G H J p s P S : ℚ, 0 < r →
    3*r*p^2 = 3*K+4*G → r*s^2 = G → 3*r*P^2 = 3*H+4*J → r*S^2 = J →
    3*(H-K) = r*(3*(P-p)*(P+p)-4*(S-s)*(S+s)) ∧
    (H < K ↔ 3*(P-p)*(P+p) < 4*(S-s)*(S+s))

def Statement_shear : Prop :=
  ∀ r s G J e : ℚ, 0 < r → 0 < s → -1 < e → G = r*s^2 → J = r*((1+e)*s)^2 →
    (J-G)/G = 2*e+e^2 ∧ 2*e ≤ (J-G)/G ∧ (J < G ↔ e < 0)

def Statement_isotropy : Prop :=
  ∀ r K G p P a b m : ℚ, 0 < r → 0 < p → 0 < P →
    3*r*p^2 = 3*K+4*G → 3*r*P^2 = 3*K+4*G →
    p = P ∧ |a-b| ≤ 2*max |m-a| |m-b| ∧
    max |(a+b)/2-a| |(a+b)/2-b| = |a-b| / 2

def Statement_polarized : Prop :=
  ∀ a b m E : ℚ, 2*E = (m-a)^2+(m-b)^2 →
    E = (m-(a+b)/2)^2+(a-b)^2/4 ∧ (a-b)^2/4 ≤ E ∧ (E = (a-b)^2/4 ↔ 2*m = a+b)

def Statement_variance : Prop :=
  ∀ a b c d u m S T : ℚ, 4*u = a+b+c+d →
    S = (a-u)^2+(b-u)^2+(c-u)^2+(d-u)^2 →
    T = (a-m)^2+(b-m)^2+(c-m)^2+(d-m)^2 →
    T = S+4*(m-u)^2 ∧ S ≤ T ∧ (S = T ↔ m = u)

def Statement_split : Prop :=
  ∀ r s t G J : ℚ, 0 < r → 0 < s → 0 < t → G = r*s^2 → J = r*t^2 →
    |G-J| = r*(s+t) * |s-t| ∧ (G = J ↔ s = t)

def Statement_worst : Prop :=
  ∀ a b x y : ℚ, 0 < a → 0 < b → 0 ≤ x → 0 ≤ y →
    ((∃ v : ℚ, 0 < v ∧ |v-a| ≤ x ∧ |v-b| ≤ y) ↔ |a-b| ≤ x+y)

def Statement_uncertain : Prop :=
  ∀ r a b c d p s K : ℚ, 0 < r → 0 < a → a ≤ p → p ≤ b → 0 < c → c ≤ s → s ≤ d →
    3*K = r*(3*p^2-4*s^2) →
    r*(3*a^2-4*d^2)/3 ≤ K ∧ K ≤ r*(3*b^2-4*c^2)/3 ∧
    (0 < r*(3*a^2-4*d^2)/3 ↔ 4*d^2 < 3*a^2)

def Statement_scaling : Prop :=
  ∀ r R p s K G H J : ℚ, 0 < r → 0 < R → 0 < p → 0 < s → 0 < K →
    3*r*p^2 = 3*K+4*G → r*s^2 = G → 3*R*p^2 = 3*H+4*J → R*s^2 = J →
    R*K = r*H ∧ R*G = r*J ∧ (r < R → K < H ∧ G < J)

def Statement_monotone : Prop :=
  ∀ r p P K G H J : ℚ, 0 < r → 0 < p → 0 < P → K ≤ H → G ≤ J →
    (K < H ∨ G < J) → 3*r*p^2 = 3*K+4*G → 3*r*P^2 = 3*H+4*J →
    3*r*(P-p)*(P+p) = 3*(H-K)+4*(J-G) ∧ p < P

def Statement_degrade : Prop :=
  ∀ r K G p P a b : ℚ, 0 < r → 0 < K → 0 < G → 0 < p → 0 < P →
    0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
    3*r*p^2 = 3*K+4*G → 3*r*P^2 = 3*a*K+4*b*G →
    P^2/p^2 = (3*a*K+4*b*G)/(3*K+4*G) ∧ min a b ≤ P^2/p^2 ∧ P^2/p^2 ≤ max a b

def Statement_interpolate : Prop :=
  ∀ r a b x y z t : ℚ, 0 < r → 0 < x → 0 < y → 0 < z → 0 ≤ t → t ≤ 1 →
    r*x^2 = a → r*y^2 = b → r*z^2 = (1-t)*a+t*b →
    z^2 = (1-t)*x^2+t*y^2 ∧ z^2-((1-t)*x+t*y)^2 = t*(1-t)*(x-y)^2 ∧
    (1-t)*x+t*y ≤ z

def Statement_plateau : Prop :=
  ∀ A B C q h X Y Z : ℚ, 0 ≤ B → 0 < C → 0 ≤ q → 0 < h →
    (X-A)*(C+q) = B*q → (Y-A)*(C+q+h) = B*(q+h) → (Z-A)*(C+q+2*h) = B*(q+2*h) →
    (Y-X)*((C+q)*(C+q+h)) = B*C*h ∧
    ((Y-X)-(Z-Y))*((C+q)*(C+q+h)*(C+q+2*h)) = 2*B*C*h^2 ∧
    0 ≤ Z-Y ∧ Z-Y ≤ Y-X ∧ (0 < B → Z-Y < Y-X)

def Statement_history : Prop :=
  ∀ a b m : ℚ, 0 < a → a < b →
    b-a ≤ |m-a| + |m-b| ∧ (|m-a| + |m-b| = b-a ↔ a ≤ m ∧ m ≤ b) ∧
    (m = a → |m-b| = b-a)

def Statement_arrival : Prop :=
  ∀ L p s a b : ℚ, 0 < L → 0 < s → s < p → p*a = L → s*b = L →
    0 < a ∧ b-a = L*(p-s)/(p*s) ∧ a < b ∧ b/a = p/s

def Statement_delay : Prop :=
  ∀ a b d : ℚ, 0 < a → a < b → 0 < d →
    1 < (b+d)/(a+d) ∧ (b+d)/(a+d) < b/a ∧
    b/a-(b+d)/(a+d) = d*(b-a)/(a*(a+d))

def Statement_horizon : Prop :=
  ∀ x y p s T U : ℚ, 0 < x → 0 < y → 0 < p → 0 < s →
    T = x/p+y/s → U*T = x+y →
    0 < T ∧ U = (x+y)*p*s/(x*s+y*p) ∧
    (x = y → U = 2*p*s/(p+s) ∧ (p+s)/2-U = (p-s)^2/(2*(p+s)) ∧ U ≤ (p+s)/2)

def Statement_pressure : Prop :=
  ∀ a b q Q t : ℚ, q ≠ Q →
    (a-t*q)+(b+t)*q = a+b*q ∧
    (a-t*q)+(b+t)*Q-(a+b*Q) = t*(Q-q) ∧
    (∀ A B : ℚ, A+B*q = a+b*q → A+B*Q = a+b*Q → A = a ∧ B = b)

def Statement_path : Prop :=
  ∀ a b c u v w t x y X Y : ℚ, (v ≠ 0 ∨ w ≠ 0) → t ≠ 0 →
    u+v*x+w*y = 0 → u+v*X+w*Y ≠ 0 →
    (b+t*v ≠ b ∨ c+t*w ≠ c) ∧
    (a+t*u)+(b+t*v)*x+(c+t*w)*y = a+b*x+c*y ∧
    (a+t*u)+(b+t*v)*X+(c+t*w)*Y-(a+b*X+c*Y) = t*(u+v*X+w*Y) ∧
    (a+t*u)+(b+t*v)*X+(c+t*w)*Y ≠ a+b*X+c*Y

end
end LeapLib.Source.rocks501
