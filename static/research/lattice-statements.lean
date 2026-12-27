import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Conditional algebra for a synthetic harmonic ring and saved coordinates.
   ν stands for squared angular frequency. Force indices wrap around the ring.
   Position statistics use population normalization unless stated otherwise. -/
namespace LeapLib.Source.lattice367
noncomputable section

def Statement_uniform : Prop :=
  ∀ κ x v t h : ℚ, 0 < κ → 0 < h →
    κ * ((x + v * t) - 2 * (x + v * t) + (x + v * t)) = 0 ∧
    (x + v * (t + h)) - 2 * (x + v * t) + (x + v * (t - h)) = 0 ∧
    (x + v * (t + h) = x + v * t ↔ v = 0)

def Statement_restore : Prop :=
  ∀ κ x y z w Q : ℚ, 0 < κ →
    Q = κ * (x * (y - 2*x + w) + y * (z - 2*y + x) +
             z * (w - 2*z + y) + w * (x - 2*w + z)) →
    Q = -κ * ((y-x)^2 + (z-y)^2 + (w-z)^2 + (x-w)^2) ∧
    Q ≤ 0 ∧ (Q = 0 ↔ x = y ∧ y = z ∧ z = w)

def Statement_edge : Prop :=
  ∀ κ m A ν : ℚ, 0 < κ → 0 < m → A ≠ 0 → ν = 2 * κ * (1 - (-1)) / m →
    κ * (-A - 2*A + -A) = -(m * ν * A) ∧
    κ * (A - 2*(-A) + A) = m * ν * A ∧
    ν = 4 * κ / m ∧ 4 * κ / (2 * m) = ν / 2

def Statement_quarter : Prop :=
  ∀ κ m A ν : ℚ, 0 < κ → 0 < m → A ≠ 0 → ν = 2 * κ * (1 - 0) / m →
    κ * (0 - 2*A + 0) = -(m * ν * A) ∧ κ * (-A - 2*0 + A) = 0 ∧
    κ * (0 - 2*(-A) + 0) = m * ν * A ∧ κ * (A - 2*0 + -A) = 0 ∧
    2 * ν = 4 * κ / m

def Statement_defect : Prop :=
  ∀ κ m M A ν : ℚ, 0 < κ → 0 < m → m < M → A ≠ 0 →
    -4 * κ * A + m * ν * A = 0 →
    ν = 4 * κ / m ∧
    -4 * κ * A + M * ν * A = (M - m) * ν * A ∧
    -4 * κ * A + M * ν * A ≠ 0

def Statement_bond : Prop :=
  ∀ κ K A c F G : ℚ, 0 < κ → 0 < K → K ≠ κ → A ≠ 0 →
    F = κ * (-A - A) + K * (-A - A) → G = K * (A - -A) + κ * (A - -A) →
    F + G = 0 ∧ κ * ((-A+c) - (A+c)) + K * ((-A+c) - (A+c)) = F ∧
    F - (-4 * κ * A) = 2 * (κ - K) * A ∧ F ≠ -4 * κ * A

def Statement_scale : Prop :=
  ∀ m M κ K d c : ℚ, 0 < m → 0 < M → 0 < κ → 0 < K → 0 < d → 0 < c →
    d * (c * κ) / (c * m) = d * κ / m ∧
    (d * K / M = d * κ / m ↔ K * m = κ * M) ∧
    κ = (d * κ / m) * m / d

def Statement_coarse : Prop :=
  ∀ κ A a b c d e x y z u v : ℚ, 0 < κ → A ≠ 0 →
    a = A/2 → b = a-A → c = b-a → d = c-b → e = d-c →
    x = -A/2 → y = -x-A → z = -y-x → u = -z-y → v = -u-z →
    e-d = A ∧ -v-u = A ∧ b = y ∧ d = u ∧ a ≠ x ∧ c = -z ∧ e = -v ∧
    κ * (a - 2*A + e) = -(κ * A) ∧ κ * (x - 2*A + v) = -(3 * κ * A)

def Statement_branch : Prop :=
  ∀ a q s c p : ℚ, 0 < a → 0 < q → s^2 + c^2 = 1 → 2 < p →
    (a*q*c)^2 + (a*(2*q*s)/2)^2 = (a*q)^2 ∧
    a*q*0 = 0 ∧ 0 < a*q*1 ∧
    (a*q*(p/a) - 2*q) / (2*q) = (p - 2) / 2 ∧ 2*q < a*q*(p/a)

def Statement_clock : Prop :=
  ∀ h ν A c B D : ℚ, 0 < h → 0 < ν → 0 < A →
    B = (A*c - 2*A + A*c) / h^2 → D = A * (1 - ν*h^2/2) →
    B - (-(ν*A)) = A * (ν*h^2 - 2*(1-c)) / h^2 ∧
    (-(ν*A) < B ↔ 2*(1-c) < ν*h^2) ∧
    (D - 2*A + D) / h^2 = -(ν*A)

def Statement_resonance : Prop :=
  ∀ ν h A B n s : ℚ, 0 < ν → 0 < h → ν*h^2 = 4 → s^2 = 1 →
    (2 - ν*h^2) * (s * (A+n*B)) - (-s * (A+(n-1)*B)) = -s * (A+(n+1)*B) ∧
    (s*(A+n*B))^2 = (A+n*B)^2 ∧
    ((A+(n+1)*B) - (A+n*B) = 0 ↔ B = 0) ∧
    (0 < B → 0 ≤ A → 0 ≤ n → (n*B)^2 ≤ (s*(A+n*B))^2)

def Statement_finite : Prop :=
  ∀ A x y z u v : ℚ, A ≠ 0 →
    x = -(0 : ℚ) → y = -A → z = -x → u = -y → v = -z →
    x = 0 ∧ z = 0 ∧ v = 0 ∧ u = A ∧
    ((0 : ℚ)^2 + x^2 + z^2 + v^2)/4 = 0 ∧
    ((0 : ℚ)^2 + A^2 + x^2 + y^2)/4 = A^2/2 ∧ 0 < A^2/2

def Statement_reference : Prop :=
  ∀ x y z b V : ℚ, b = (x+y+z)/3 → V = ((x-b)^2 + (y-b)^2 + (z-b)^2)/3 →
    ((x-x)^2 + (y-x)^2 + (z-x)^2)/3 = V + (b-x)^2 ∧
    (((x-x)^2 + (y-x)^2 + (z-x)^2)/3 = V ↔ b = x)

def Statement_rigid : Prop :=
  ∀ x d c p g b : ℚ, 0 < d → b = x+c+3*p/2 →
    ((x+c-b)^2 + (x+c+p-b)^2 + (x+c+2*p-b)^2 + (x+c+3*p-b)^2)/4 = 5*p^2/4 ∧
    ((x+d+c-(b+d))^2 + (x+d+c+p-(b+d))^2 +
      (x+d+c+2*p-(b+d))^2 + (x+d+c+3*p-(b+d))^2)/4 = 5*p^2/4 ∧
    x+g - ((x+g)+(x+d+g))/2 = -d/2 ∧ x+d+g - ((x+g)+(x+d+g))/2 = d/2

def Statement_unwrap : Prop :=
  ∀ L d : ℚ, 0 < d → 4*d < L →
    d - (L-d) + L = 2*d ∧
    (d - (L-d))^2/4 - (2*d)^2/4 = L*(L-4*d)/4 ∧ (2*d)^2/4 < (d - (L-d))^2/4 ∧
    L/2 - L = -(L/2) ∧ (L/2)^2 = (L/2-L)^2

def Statement_index : Prop :=
  ∀ x y c : ℚ, x ≠ y → c = (x+y)/2 →
    (x-y)^2 = (y-x)^2 ∧ ((x-c)^2+(y-c)^2)/2 = (x-y)^2/4 ∧
    ((y-c)^2+(x-c)^2)/2 = (x-y)^2/4 ∧ 0 < (x-y)^2/4 ∧
    ((x-x)^2+(x-x)^2)/2 = 0 ∧ ((y-y)^2+(y-y)^2)/2 = 0

def Statement_variance : Prop :=
  ∀ x y z a b c X Y Z P Q D : ℚ, X = (x+a)/2 → Y = (y+b)/2 → Z = (z+c)/2 →
    P = (x-X)^2 + (y-Y)^2 + (z-Z)^2 → Q = (a-X)^2 + (b-Y)^2 + (c-Z)^2 →
    D = (x-a)^2 + (y-b)^2 + (z-c)^2 →
    P = D/4 ∧ Q = D/4 ∧ (P+Q)/2 = D/4 ∧ P+Q = D/2

def Statement_block : Prop :=
  ∀ a b P Q V W U : ℚ, 0 ≤ V → 0 ≤ W → P = V + a^2 → Q = W + b^2 →
    U = (P+Q)/2 - ((a+b)/2)^2 →
    U = (V+W)/2 + (a-b)^2/4 ∧ (V+W)/2 ≤ U ∧ (U = (V+W)/2 ↔ a = b)

def Statement_sampling : Prop :=
  ∀ A a b p R T : ℚ, A ≠ 0 → 0 < b → b < a → p = b/(a+b) →
    R = ((0-A/2)^2 + (A-A/2)^2)/2 →
    T = (a*(0-p*A)^2+b*(A-p*A)^2)/(a+b) →
    R = A^2/4 ∧ T = p*(1-p)*A^2 ∧ R-T = (p-1/2)^2*A^2 ∧ T < R

def Statement_covariance : Prop :=
  ∀ x y C V : ℚ, C = (x*y + (-x)*(-y))/2 →
    V = ((y-x)^2 + ((-y)-(-x))^2)/2 →
    C = x*y ∧ V = x^2+y^2-2*C ∧
    (y = x → C = x^2 ∧ V = 0) ∧ (y = -x → C = -(x^2) ∧ V = 4*x^2)

def Statement_anisotropy : Prop :=
  ∀ x y z p q : ℚ, y^2 < x^2 →
    (x^2+y^2+z^2) = (y^2+x^2+z^2) ∧
    (p*x+q*y)^2-(p*y+q*x)^2 = (p^2-q^2)*(x^2-y^2) ∧
    (1*y+0*x)^2 < (1*x+0*y)^2

def Statement_units : Prop :=
  ∀ x y z b c V : ℚ, 0 < c → b = (x+y+z)/3 → V = ((x-b)^2+(y-b)^2+(z-b)^2)/3 →
    (c*x+c*y+c*z)/3 = c*b ∧
    ((c*x-c*b)^2+(c*y-c*b)^2+(c*z-c*b)^2)/3 = c^2*V ∧
    ∀ r : ℚ, 0 ≤ r → 0 ≤ c*r ∧ (c*r)^2 = c^2*r^2

def Statement_phase : Prop :=
  ∀ x y A : ℚ, 0 < A → x^2+y^2 = A^2 →
    (x+y+(-x)+(-y))/4 = 0 ∧ (x^2+y^2+(-x)^2+(-y)^2)/4 = A^2/2 ∧
    A^2/2 - ((x-(x+y)/2)^2+(y-(x+y)/2)^2)/2 = (x+y)^2/4 ∧
    ((x-(x+y)/2)^2+(y-(x+y)/2)^2)/2 ≤ A^2/2

def Statement_motion : Prop :=
  ∀ m κ A B V U K : ℚ, 0 < m → 0 < κ → 0 < A → m*B^2 = 4*κ*A^2 →
    V = (A^2+0^2+(-A)^2+0^2)/4 →
    U = κ*((-A-A)^2+(A- -A)^2+(-A-A)^2+(A- -A)^2)/2 →
    K = 4*m*B^2/2 →
    V = A^2/2 ∧ U = 8*κ*A^2 ∧ U = K ∧ U = 16*κ*V ∧
    (U + 0 + U + 0)/4 = 8*κ*V ∧ (0 + K + 0 + K)/4 = 8*κ*V

end
end LeapLib.Source.lattice367
