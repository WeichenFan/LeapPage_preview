import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Rational consequences of one-dimensional conduction balances and finite
   updates. Positive conductivity and constant heat capacity are constitutive
   inputs. The mode relation and manufactured temperature values are given.
   No limit, continuum solution or material parameter is inferred here. -/
namespace LeapLib.Source.diffusion429
noncomputable section

def Statement_flux : Prop :=
  ∀ k A h d L R f P E : ℚ, 0 < k → 0 < A → 0 < h → 0 < d →
    f*h = -k*(R-L) → P = A*f → E = d*P →
    E = k*A*d*(L-R)/h ∧ (0 < E ↔ R < L) ∧ (E = 0 ↔ L = R) ∧ (E < 0 ↔ L < R)

def Statement_balance : Prop :=
  ∀ k A h d n D G B r L C R U : ℚ, 0 < k → 0 < A → 0 < h → 0 < d → 0 < n →
    D*n = k → G*h = k*A → B = n*A*h → r*h^2 = D*d →
    B*(U-C) = d*(G*(L-C)+G*(R-C)) →
    B*r = d*G ∧ U = C+r*(L-2*C+R) ∧ U = r*L+(1-2*r)*C+r*R

def Statement_constant : Prop :=
  ∀ r L C R z : ℚ,
    (C+z)+r*((L+z)-2*(C+z)+(R+z)) = C+r*(L-2*C+R)+z ∧
    C+r*(C-2*C+C) = C ∧
    (C+r*(L-C+R))-(C+r*(L-2*C+R)) = r*C ∧
    ((C+z)+r*((L+z)-(C+z)+(R+z)))-(C+r*(L-C+R)+z) = r*z

def Statement_convexity : Prop :=
  ∀ m M L C R r U : ℚ, m ≤ L → L ≤ M → m ≤ C → C ≤ M → m ≤ R → R ≤ M →
    0 ≤ r → r ≤ 1/2 → U = C+r*(L-2*C+R) →
    m ≤ U ∧ U ≤ M

def Statement_necessary : Prop :=
  ∀ r : ℚ,
    ((∀ L C R : ℚ, 0 ≤ L → 0 ≤ C → 0 ≤ R → 0 ≤ C+r*(L-2*C+R)) ↔
      0 ≤ r ∧ r ≤ 1/2) ∧
    (r < 0 → 0+r*(1-2*0+0) < 0) ∧ (1/2 < r → 1+r*(0-2*1+0) < 0)

def Statement_sensitivity : Prop :=
  ∀ r e B : ℚ, 0 ≤ e → B = (2*|r|+|1-2*r|)*e →
    (∀ x y z : ℚ, |x| ≤ e → |y| ≤ e → |z| ≤ e → |r*x+(1-2*r)*y+r*z| ≤ B) ∧
    (∃ x y : ℚ, |x| ≤ e ∧ |y| ≤ e ∧ r*x+(1-2*r)*y+r*x = B) ∧
    (0 ≤ r → r ≤ 1/2 → B = e) ∧ (0 < e → (r < 0 ∨ 1/2 < r) → e < B)

def Statement_insulated : Prop :=
  ∀ L C R r U V W T : ℚ, U = L+r*(C-L) → V = C+r*(L-2*C+R) → W = R+r*(C-R) →
    U+V+W = L+C+R ∧ (U+r*(T-L))+V+W-(L+C+R) = r*(T-L) ∧
    (0 < r → L < T → L+C+R < (U+r*(T-L))+V+W)

def Statement_pairwise : Prop :=
  ∀ a b q r s x y X Y : ℚ, 0 < a → 0 < b → 0 < q → a*r = q → b*s = q →
    X = x-r*(x-y) → Y = y+s*(x-y) →
    a*(x-X) = q*(x-y) ∧ b*(Y-y) = q*(x-y) ∧ a*X+b*Y = a*x+b*y ∧
    X-Y = (1-(r+s))*(x-y) ∧ (y < x → 0 < q*(x-y))

def Statement_ordering : Prop :=
  ∀ a b q r s x y X Y : ℚ, 0 < a → 0 < b → 0 ≤ q → a*r = q → b*s = q →
    y < x → X = x-r*(x-y) → Y = y+s*(x-y) →
    (Y ≤ X ↔ r+s ≤ 1) ∧ (Y ≤ X ↔ q*(a+b) ≤ a*b) ∧
    ((y ≤ X ∧ X ≤ x ∧ y ≤ Y ∧ Y ≤ x) ↔ q ≤ a ∧ q ≤ b)

def Statement_dissipation : Prop :=
  ∀ a b x y X Y m t V W : ℚ, 0 < a → 0 < b → x ≠ y → 0 ≤ t →
    (a+b)*m = a*x+b*y → a*X+b*Y = a*x+b*y → X-Y = (1-t)*(x-y) →
    V = a*(x-m)^2+b*(y-m)^2 → W = a*(X-m)^2+b*(Y-m)^2 →
    0 < V ∧ W-V = -t*(2-t)*V ∧ (W ≤ V ↔ t ≤ 2) ∧ (W < V ↔ 0 < t ∧ t < 2)

def Statement_interface : Prop :=
  ∀ a b L R I Q : ℚ, 0 < a → 0 < b → Q = a*(L-I) → Q = b*(I-R) →
    I = (a*L+b*R)/(a+b) ∧ Q = a*b*(L-R)/(a+b) ∧
    (R < L → R < I ∧ I < L ∧ 0 < Q)

def Statement_harmonic : Prop :=
  ∀ a b : ℚ, 0 < a → 0 < b →
    (a+b)/2-2*a*b/(a+b) = (a-b)^2/(2*(a+b)) ∧
    2*a*b/(a+b) ≤ (a+b)/2 ∧ (2*a*b/(a+b) < (a+b)/2 ↔ a ≠ b)

def Statement_resistance : Prop :=
  ∀ a b D u v J : ℚ, 0 < a → 0 ≤ b → 0 < D → u*a = D → v*(a+b) = D → J = v*b →
    0 < v ∧ 0 ≤ J ∧ u-v = D*b/(a*(a+b)) ∧ (0 < b ↔ v < u ∧ 0 < J)

def Statement_mesh : Prop :=
  ∀ h D d e n m : ℚ, 0 < h → 0 < D → 0 < d → 0 < n →
    D*e/(h/2)^2 = D*d/h^2 →
    e = d/4 ∧ (m*e = n*d ↔ m = 4*n) ∧ n*e < n*d ∧
    D*d/(h/2)^2 = 4*(D*d/h^2)

def Statement_wave : Prop :=
  ∀ r a L C R U : ℚ, 0 ≤ a → a ≤ 1 → L+R = 2*(1-2*a)*C → U = C+r*(L-2*C+R) →
    U = (1-4*r*a)*C ∧ (a = 0 → U = C) ∧ (a = 1 → U = (1-4*r)*C)

def Statement_endpoint : Prop :=
  ∀ r : ℚ,
    ((∀ a : ℚ, 0 ≤ a → a ≤ 1 → |1-4*r*a| ≤ 1) ↔ 0 ≤ r ∧ r ≤ 1/2) ∧
    (0 < r → r < 1/2 → ∀ a : ℚ, 0 < a → a ≤ 1 → |1-4*r*a| < 1) ∧
    (r = 1/2 → 1-4*r*1 = -1 ∧ (1-4*r*1)^2 = 1)

def Statement_damping : Prop :=
  ∀ r : ℚ, 0 ≤ r →
    ((∀ a : ℚ, 0 ≤ a → a ≤ 1 → 0 ≤ 1-4*r*a) ↔ r ≤ 1/4) ∧
    (1/4 < r → r ≤ 1/2 → -1 ≤ 1-4*r ∧ 1-4*r < 0) ∧
    (r = 3/8 → 1-4*r = -1/2)

def Statement_backward : Prop :=
  ∀ x y B C : ℚ, 0 ≤ x → x < y → B-1 = -x*B → C-1 = -y*C →
    B = 1/(1+x) ∧ 0 < C ∧ C < B ∧ B ≤ 1 ∧ (B = 1 ↔ x = 0)

def Statement_trapezoid : Prop :=
  ∀ x T : ℚ, 0 ≤ x → 2*(T-1) = -x*(1+T) →
    T = (2-x)/(2+x) ∧ |T| ≤ 1 ∧ (0 < x → |T| < 1) ∧
    (T < 0 ↔ 2 < x) ∧ (x = 4 → T = -1/3)

def Statement_gaps : Prop :=
  ∀ x F B T : ℚ, 0 < x → F = 1-x → B*(1+x) = 1 → T*(2+x) = 2-x →
    B-F = x^2/(1+x) ∧ T-F = x^2/(2+x) ∧ B-T = x^2/((1+x)*(2+x)) ∧
    F < T ∧ T < B ∧
    (x ≤ 1 → x^2/6 ≤ B-T ∧ x^2/6 ≤ T-F ∧ B-F ≤ x^2)

def Statement_twosteps : Prop :=
  ∀ x C F H : ℚ, 0 ≤ x → F = (1-x)*C → H = (1-x/2)^2*C →
    H-F = x^2*C/4 ∧ (H = F ↔ x = 0 ∨ C = 0) ∧
    ∀ M : ℚ, 0 ≤ M → ∃ z : ℚ, (H+z)-(F+z) = H-F ∧ M < |(F+z)-F|

def Statement_manufactured : Prop :=
  ∀ p q v x t D h d r L C R : ℚ, 0 < h → 0 < d → 0 < D → r*h^2 = D*d →
    L = p+q*(x-h)+v*((x-h)^2+2*D*t) → C = p+q*x+v*(x^2+2*D*t) →
    R = p+q*(x+h)+v*((x+h)^2+2*D*t) →
    L-2*C+R = 2*v*h^2 ∧ C+r*(L-2*C+R) = p+q*x+v*(x^2+2*D*(t+d))

def Statement_quartic : Prop :=
  ∀ v h D d r U T : ℚ, 0 < v → 0 < h → 0 < D → 0 < d → 0 < r →
    D*d = r*h^2 → U = r*(v*(-h)^4+v*h^4) → T = 12*v*D^2*d^2 →
    U = 2*v*r*h^4 ∧ T = 12*v*r^2*h^4 ∧
    U-T = 2*v*h^4*r*(1-6*r) ∧ (U = T ↔ r = 1/6) ∧ (r < 1/6 → 0 < U-T)

def Statement_identification : Prop :=
  ∀ h d D Z C U e : ℚ, 0 < h → 0 < d → 0 < D → (U-C)*h^2 = D*d*Z →
    (Z = 0 → U = C ∧ ∀ B : ℚ, 0 < B → (U-C)*h^2 = B*d*Z) ∧
    (Z ≠ 0 → D = (U-C)*h^2/(d*Z) ∧
      (U+e-C)*h^2/(d*Z)-D = e*h^2/(d*Z) ∧
      e*h^2/(d*(Z/2)) = 2*(e*h^2/(d*Z)))

end
end LeapLib.Source.diffusion429
