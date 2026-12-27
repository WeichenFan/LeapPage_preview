import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Conditional rational algebra for toy probability models.
   S denotes survival. F = 1 - S. H denotes cumulative hazard, not its derivative.
   Stress ratios and probability coordinates are dimensionless.
   Distribution laws, independence, counting and log transforms are external inputs. -/
namespace LeapLib.Source.ceramic401
noncomputable section

def Statement_ratio : Prop :=
  ∀ x s c : ℚ, 0 ≤ x → 0 < s → 0 < c →
    (c*x)/(c*s) = x/s ∧ (c*x)/s = c*(x/s) ∧
    ((c*x)/s)^2 = c^2*(x/s)^2 ∧ (0 < x → 1 < c → x/s < (c*x)/s)

def Statement_modulus : Prop :=
  ∀ x : ℚ, 0 ≤ x →
    x^4-x^2 = x^2*(x-1)*(x+1) ∧
    (0 < x → x < 1 → x^4 < x^2) ∧ (x = 1 → x^4 = x^2) ∧
    (1 < x → x^2 < x^4) ∧
    4*x^3-2*x = 2*x*(2*x^2-1) ∧ (0 < x → (2*x < 4*x^3 ↔ 1 < 2*x^2))

def Statement_chain : Prop :=
  ∀ p q r F : ℚ, 0 ≤ r → r ≤ p → r ≤ q → p+q-r ≤ 1 → F = p+q-r →
    p ≤ F ∧ q ≤ F ∧ F ≤ 1 ∧ p+q-F = r ∧ F ≤ p+q ∧
    (r = p*q → 1-F = (1-p)*(1-q))

def Statement_correlated : Prop :=
  ∀ p J : ℚ, 0 < p → p < 1 → J = p →
    J-p^2 = p*(1-p) ∧ p^2 < J ∧ J/p = 1 ∧ p < J/p

def Statement_parallelpaths : Prop :=
  ∀ p q S P : ℚ, 0 < p → p < 1 → 0 < q → q < 1 →
    S = p*q → P = 1-(1-p)*(1-q) →
    P-S = p*(1-q)+q*(1-p) ∧ S < p ∧ p < P ∧ S < q ∧ q < P

def Statement_conditional : Prop :=
  ∀ a b j : ℚ, 0 < a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    0 ≤ j → j ≤ a → j ≤ b → a+b-j ≤ 1 →
    0 ≤ j/a ∧ j/a ≤ 1 ∧ max 0 (a+b-1)/a ≤ j/a ∧ j/a ≤ min a b/a ∧
    (j = a*b ↔ j/a = b)

def Statement_location : Prop :=
  ∀ x t s c : ℚ, 0 ≤ t → t < x → 0 < s →
    0 < (x-t)/s ∧ ((x+c)-(t+c))/s = (x-t)/s ∧
    (x+c-t)/s - (x-t)/s = c/s ∧ x/s - (x-t)/s = t/s ∧
    (0 < t → (x-t)/s < x/s)

def Statement_weighting : Prop :=
  ∀ k A B V : ℚ, 0 < k → 0 ≤ A → 0 ≤ B → 0 < V → A+B = V →
    k*A + k*B = k*V ∧ k*A/V + k*B/V = k ∧ k*V < k*V+k*V

def Statement_gradient : Prop :=
  ∀ w x d : ℚ, 0 < w → 0 ≤ d → d ≤ x →
    ((x+d)+(x-d))/2 = x ∧
    w*(x+d)^2+w*(x-d)^2-2*w*x^2 = 2*w*d^2 ∧
    2*w*x^2 ≤ w*(x+d)^2+w*(x-d)^2 ∧
    (w*(x+d)^2+w*(x-d)^2 = 2*w*x^2 ↔ d = 0)

def Statement_surface : Prop :=
  ∀ a b x : ℚ, 0 < a → 0 < b → 0 < x →
    a*(2*x)^2 = 4*(a*x^2) ∧ b*(2*x)^3 = 8*(b*x^3) ∧
    (a*x^2)/(b*x^3) = a/(b*x) ∧
    (a*(2*x)^2)/(b*(2*x)^3) = ((a*x^2)/(b*x^3))/2

def Statement_unequal : Prop :=
  ∀ u v a b l h H : ℚ, 0 ≤ u → 0 ≤ v → 0 ≤ l → l ≤ a → a ≤ h →
    l ≤ b → b ≤ h → H = u*a+v*b →
    (u+v)*l ≤ H ∧ H ≤ (u+v)*h ∧
    (H = (u+v)*l ↔ u*(a-l) = 0 ∧ v*(b-l) = 0) ∧
    (H = (u+v)*h ↔ u*(h-a) = 0 ∧ v*(h-b) = 0)

def Statement_superpose : Prop :=
  ∀ a b x P Q R : ℚ, 0 < a → 0 < b → 0 < x →
    P = a*x^2+b*x^4 → Q = a*(2*x)^2+b*(2*x)^4 → R = a*(4*x)^2+b*(4*x)^4 →
    0 < P ∧ 4*P < Q ∧ Q < 16*P ∧ R*P-Q^2 = 144*a*b*x^6 ∧ Q^2 < R*P

def Statement_scatter : Prop :=
  ∀ t p q S J : ℚ, 0 < t → t < 1 → 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
    S = t*p+(1-t)*q → J = t*p^2+(1-t)*q^2 →
    J-S^2 = t*(1-t)*(p-q)^2 ∧ S^2 ≤ J ∧ (S^2 = J ↔ p = q)

def Statement_separation : Prop :=
  ∀ n m a b E P : ℚ, 0 < n → 0 < m → E = (a+b)/2 → P*(n+m) = n*a+m*b →
    2*(n+m)*(E-P) = (m-n)*(a-b) ∧ (E = P ↔ n = m ∨ a = b)

def Statement_quantiles : Prop :=
  ∀ k V W s t H G : ℚ, 0 < k → 0 < V → 0 < W → 0 < s → 0 < t →
    H = k*V*s^2 → G = k*W*t^2 →
    0 < G ∧ s^2/t^2 = (H*W)/(G*V) ∧
    (H = G → V*s^2 = W*t^2 ∧ (V < W → t < s))

def Statement_linearity : Prop :=
  ∀ x y z A B C : ℚ, x < y → y < z → A < B →
    ((B-A)*(z-x) = (C-A)*(y-x) ↔
      ∃ m r : ℚ, 0 < m ∧ A = m*x+r ∧ B = m*y+r ∧ C = m*z+r)

def Statement_midrank : Prop :=
  ∀ n : ℚ, 1 < n →
    0 < (1-1/2)/n ∧ (1-1/2)/n < 1/(n+1) ∧ 1/(n+1) < 1 ∧
    0 < n/(n+1) ∧ n/(n+1) < (n-1/2)/n ∧ (n-1/2)/n < 1

def Statement_ties : Prop :=
  ∀ n a r : ℚ, 0 < n → 0 ≤ a → 0 ≤ r → a+r ≤ n →
    0 ≤ a/n ∧ a/n ≤ (a+r)/n ∧ (a+r)/n ≤ 1 ∧
    (a+r)/n-a/n = r/n ∧ (a/n = (a+r)/n ↔ r = 0)

def Statement_brier : Prop :=
  ∀ f p L : ℚ, 0 ≤ f → f ≤ 1 → 0 ≤ p → p ≤ 1 →
    L = f*(1-p)^2+(1-f)*p^2 →
    L = f*(1-f)+(p-f)^2 ∧ f*(1-f) ≤ L ∧ (L = f*(1-f) ↔ p = f)

def Statement_scoregap : Prop :=
  ∀ p q y : ℚ, 0 ≤ p → p < q → q ≤ 1 → (y = 0 ∨ y = 1) →
    (p-y)^2-(q-y)^2 = (p-q)*(p+q-2*y) ∧
    ((p-y)^2 < (q-y)^2 ↔ y = 0) ∧ ((q-y)^2 < (p-y)^2 ↔ y = 1)

def Statement_pooling : Prop :=
  ∀ a b m U V : ℚ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    m = (a+b)/2 → U = m*(1-m) → V = (a*(1-a)+b*(1-b))/2 →
    U-V = ((a-m)^2+(b-m)^2)/2 ∧ U-V = (a-b)^2/4 ∧ V ≤ U ∧
    (a ≠ b → V < U)

def Statement_bracket : Prop :=
  ∀ A B p q u v : ℚ, 0 ≤ A → A ≤ B → B ≤ 1 → 0 ≤ p → 0 ≤ q →
    |u| ≤ p → |v| ≤ q →
    0 ≤ B-A ∧ B-A ≤ 1 ∧ B-A = (1-A)-(1-B) ∧
    |((B+v)-(A+u))-(B-A)| ≤ p+q

def Statement_tailcount : Prop :=
  ∀ a b c d p q E V : ℚ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a+b+c+d = 1 →
    p = b+d → q = c+d → E = b+c+2*d → V = b+c+4*d-E^2 →
    E = p+q ∧ V = p*(1-p)+q*(1-q)+2*(d-p*q) ∧
    (V = p*(1-p)+q*(1-q) ↔ d = p*q) ∧ (p*q < d → p*(1-p)+q*(1-q) < V)

def Statement_stability : Prop :=
  ∀ N n M A L : ℚ, 0 < n → n < N → L*(N-n) = N*M-n*A →
    L-M = n*(M-A)/(N-n) ∧ (L = M ↔ A = M) ∧ (M < L ↔ A < M)

end
end LeapLib.Source.ceramic401
