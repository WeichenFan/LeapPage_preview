import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite rational consequences of specified homogeneous stretch models.
   In the free uniaxial model x > 0, g x = x - 1 / x^2 and μ > 0.
   S = μ * g x is nominal stress. T = x * S is Cauchy stress.
   Equivalent crossed equations use S * x^2 = μ * (x^3 - 1). -/
namespace LeapLib.Source.elastic384
noncomputable section

def Statement_volume : Prop :=
  ∀ A B x t S T : ℚ, 0 < A → 0 < x → x*t = 1 → B = A*t →
    t = 1/x ∧ B = A/x ∧ 0 < B ∧ (T*B = S*A ↔ T = x*S)

def Statement_pressure : Prop :=
  ∀ μ x a b p : ℚ, 0 < μ → 0 < x → x*a = 1 → x*b = 1 → p = μ*a →
    -p + μ*a = 0 ∧ -p + μ*b = 0 ∧ p = μ/x ∧
    -p + μ*x^2 = μ*(x^2 - 1/x) ∧ (-μ + μ*a = 0 ↔ x = 1)

def Statement_translation : Prop :=
  ∀ L u v c x μ S : ℚ, 0 < L → 0 < x → 0 < μ → x*L = L + v - u →
    S = μ*(x - 1/x^2) →
    (L + (v+c) - (u+c))/L = x ∧ x - 1 = (v-u)/L ∧
    (u = v → x = 1 ∧ S = 0)

def Statement_measure : Prop :=
  ∀ μ x g S T : ℚ, 0 < μ → 0 < x → x ≠ 1 → g*x^2 = x^3 - 1 →
    S = μ*g → T*x = μ*(x^3 - 1) →
    g ≠ 0 ∧ T = x*S ∧ T/g = x*μ ∧ S/(x*g) = μ/x

def Statement_units : Prop :=
  ∀ p x A μ S F : ℚ, 0 < A → 0 < μ → 0 < x → x = 1 + p/100 →
    S = μ*(x - 1/x^2) → F = S*A →
    F = (1000000*S)*(A/1000000) ∧ S = F/A ∧
    F = μ*(1 + p/100 - 1/(1 + p/100)^2)*A ∧ (1+p) - x = 99*p/100

def Statement_secant : Prop :=
  ∀ μ x S C : ℚ, 0 < μ → 0 < x → x ≠ 1 → S*x^2 = μ*(x^3 - 1) →
    C*(x-1) = S →
    C*x^2 = μ*(x^2 + x + 1) ∧ (C-3*μ)*x^2 = μ*(1-x)*(2*x+1) ∧
    (1 < x → C < 3*μ) ∧ (x < 1 → 3*μ < C)

def Statement_growth : Prop :=
  ∀ μ a b X Y : ℚ, 0 < μ → 0 < a → a < b →
    X*a^2 = μ*(a^3 - 1) → Y*b^2 = μ*(b^3 - 1) →
    (Y-X-μ*(b-a))*(a^2*b^2) = μ*(b-a)*(a+b) ∧
    X < Y ∧ b-a < (Y-X)/μ

def Statement_strain : Prop :=
  ∀ μ e P Q : ℚ, 0 < μ → 0 < e → e < 1 →
    P*(1+e)^2 = μ*((1+e)^3 - 1) → Q*(1-e)^2 = μ*((1-e)^3 - 1) →
    (P+Q)*(1-e^2)^2 = -2*μ*e^2*(3-e^2) ∧ P+Q < 0

def Statement_energy : Prop :=
  ∀ μ x W : ℚ, 0 < μ → 0 < x → W = μ*(x^2 + 2/x - 3)/2 →
    W = μ*(x-1)^2*(x+2)/(2*x) ∧ 0 ≤ W ∧ (W = 0 ↔ x = 1)

def Statement_area : Prop :=
  ∀ A B μ M g c : ℚ, 0 < A → 0 < B → 0 < μ → 0 < M → g ≠ 0 → 0 < c →
    (A*μ*g = B*M*g ↔ A*μ = B*M) ∧
    (c*A)*(μ/c)*g = A*μ*g ∧ (c ≠ 1 → c*A ≠ A ∧ μ/c ≠ μ)

def Statement_invert : Prop :=
  ∀ μ g h S T d : ℚ, 0 < μ → g ≠ 0 → S = μ*g →
    μ = S/g ∧ S*h/g = μ*h ∧ (T = μ*h ↔ g*T = h*S) ∧
    (S+d)/g - μ = d/g

def Statement_baseline : Prop :=
  ∀ μ c a b h X Y T : ℚ, 0 < μ → a ≠ 0 → a ≠ b → X = c + μ*a → Y = c + μ*b →
    μ = (Y-X)/(b-a) ∧ c = (b*X-a*Y)/(b-a) ∧ X/a - μ = c/a ∧
    (T-X)*(b-a) - (Y-X)*(h-a) = (T-c-μ*h)*(b-a)

def Statement_average : Prop :=
  ∀ A B X Y P Q : ℚ, 0 < A → 0 < B → P = (X+Y)/2 → Q*(A+B) = A*X+B*Y →
    2*(A+B)*(P-Q) = (B-A)*(X-Y) ∧ (P = Q ↔ A = B ∨ X = Y)

def Statement_slope : Prop :=
  ∀ μ a b X Y C : ℚ, 0 < μ → 0 < a → a < b →
    X*a^2 = μ*(a^3 - 1) → Y*b^2 = μ*(b^3 - 1) → C*(b-a) = Y-X →
    C = μ*(a^2*b^2+a+b)/(a^2*b^2) ∧
    (3*μ < C ↔ 2*a^2*b^2 < a+b) ∧ (C < 3*μ ↔ a+b < 2*a^2*b^2)

def Statement_calibration : Prop :=
  ∀ A B C u : ℚ, 0 ≤ A → (A = 0 → B = 0) → 0 ≤ u →
    (0 < A →
      (A*u^2 - 2*B*u + C) - (A*(B/A)^2 - 2*B*(B/A) + C) = A*(u-B/A)^2 ∧
      (u ≠ B/A → A*(B/A)^2 - 2*B*(B/A) + C < A*u^2 - 2*B*u + C)) ∧
    (B ≤ 0 → C ≤ A*u^2 - 2*B*u + C) ∧
    (A = 0 → A*u^2 - 2*B*u + C = C)

def Statement_residual : Prop :=
  ∀ a b p : ℚ, b-p = (a-p) + (b-a) ∧
    ((a-p)^2+(b-p)^2)/2 = ((a+b)/2-p)^2 + (a-b)^2/4 ∧
    (a ≠ b → ((a+b)/2-p)^2 < ((a-p)^2+(b-p)^2)/2)

def Statement_law : Prop :=
  ∀ μ a b X Y : ℚ, 0 < μ → 1 < a → a < b →
    X*a^2 = μ*(a^3 - 1) → Y*b^2 = μ*(b^3 - 1) →
    (Y*(a-1)-X*(b-1))*(a^2*b^2) = -μ*(a-1)*(b-1)*(b-a)*(a*b+a+b) ∧
    0 < X ∧ Y/X < (b-1)/(a-1)

def Statement_mesh : Prop :=
  ∀ μ a b x A B X L : ℚ, 0 < μ → 0 < a → a < b → 0 < x →
    A*a^2 = μ*(a^3 - 1) → B*b^2 = μ*(b^3 - 1) →
    X*x^2 = μ*(x^3 - 1) → L*(b-a) = A*(b-x) + B*(x-a) →
    (X-L)*(a^2*b^2*x^2) = μ*(x-a)*(b-x)*((a+b)*x+a*b) ∧
    (a < x → x < b → L < X) ∧ (b < x → X < L)

def Statement_path : Prop :=
  ∀ a b c P Q R d U V : ℚ, 0 < a → a < b → b < c →
    U = (P+Q)*(b-a)/2 + (Q+R)*(c-b)/2 →
    V = (R+Q+d)*(b-c)/2 + (Q+d+P)*(a-b)/2 →
    U+V = -d*(c-a)/2 ∧ (U+V = 0 ↔ d = 0)

def Statement_confinement : Prop :=
  ∀ μ x t q p S Z A : ℚ, 0 < μ → 0 < x → x*t = 1 → 0 ≤ q → 0 < A →
    -p + μ*t = -q → x*S = -p + μ*x^2 → x*Z = μ*(x^2-t) →
    p = μ/x + q ∧ S = Z-q/x ∧ A*S-A*Z = -(A*q)/x ∧ (0 < q → S < Z)

def Statement_bound : Prop :=
  ∀ l f h a A b : ℚ, 0 ≤ l → l ≤ f → f ≤ h → 0 < a → a ≤ A → A ≤ b →
    l/b ≤ f/A ∧ f/A ≤ h/a ∧ -(h/a) ≤ (-f)/A ∧ (-f)/A ≤ -(l/b)

def Statement_reciprocal : Prop :=
  ∀ μ x y S T C D : ℚ, 0 < μ → 1 < x → x*y = 1 →
    S = μ*(x-y^2) → T = μ*(x^2-y) → C = μ*(y-x^2) → D = μ*(y^2-x) →
    y = 1/x ∧ C = -T ∧ D = -S ∧ T = x*S ∧ 0 < T ∧ C < 0

def Statement_damage : Prop :=
  ∀ a b p q : ℚ, 0 ≤ p → 0 ≤ q →
    ((∃ X Y : ℚ, |X-a| ≤ p ∧ |Y-b| ≤ q ∧ X < Y) ↔ a-b < p+q)

def Statement_zero : Prop :=
  ∀ L d δ x y μ S T : ℚ, 0 < L → 0 < L+δ → 0 < x → 0 < y → 0 < μ →
    x*L = L+d → y*(L+δ) = L+d → S*x^2 = μ*(x^3-1) → T*y^2 = μ*(y^3-1) →
    x-y = δ*y/L ∧ x-(1+(d-δ)/L) = δ/L ∧
    (S-T)*(x^2*y^2) = μ*(x-y)*(x^2*y^2+x+y) ∧ (0 < δ → T < S)

end
end LeapLib.Source.elastic384
