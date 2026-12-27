import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Numerical values in SI units. The propositions are rational identities
   and order statements. The differential equations, laboratory assumptions
   and interpretation of measurements are external to these propositions. -/
namespace LeapLib.Source.mechanics280
noncomputable section

def lineWork (x y f g : ℚ) : ℚ := (f + g) * (y - x) / 2

def oscEnergy (m k x v : ℚ) : ℚ := (k * x ^ 2 + m * v ^ 2) / 2

def driveDen (m b k s : ℚ) : ℚ := (k - m * s) ^ 2 + b ^ 2 * s

/- Positive applied force lengthens the bar. The internal reaction is −F. -/
def Statement_bar : Prop :=
  ∀ Y A L x F : ℚ, 0 < Y → 0 < A → 0 < L →
    (F / A = Y * (x / L) ↔ F = Y * A / L * x) ∧
    (0 < x → F = Y * A / L * x → -F < 0)

def Statement_seriesbar : Prop :=
  ∀ u v x y f g : ℚ, 0 < u → 0 < v → f = u * x → g = v * y → f - g = 0 →
    f = g ∧ f = u * v * (x + y) / (u + v)

def Statement_parallelbar : Prop :=
  ∀ u v x F : ℚ, 0 < u → 0 < v → F = u * x + v * x →
    x = F / (u + v) ∧ u * x = u * F / (u + v) ∧ v * x = v * F / (u + v)

def Statement_modulus : Prop :=
  ∀ Y A L P x y f g : ℚ, 0 < Y → 0 < A → 0 < L → x < y →
    (f - P) * L = Y * A * x → (g - P) * L = Y * A * y →
    Y = (g - f) * L / (A * (y - x))

def Statement_compliance : Prop :=
  ∀ Y A C L H u v : ℚ, 0 < Y → 0 < A → 0 ≤ C → 0 < L → L < H →
    A * Y * (u - C) = L → A * Y * (v - C) = H →
    u < v ∧ Y = (H - L) / (A * (v - u)) ∧ C = (u * H - v * L) / (H - L)

def Statement_lateral : Prop :=
  ∀ S A L Y B H F x : ℚ, 0 < S → 0 < A → 0 < L → 0 < Y → 0 < B → 0 < H →
    F * L = S * A * x →
    x = F * L / (S * A) ∧ (S * A / L = Y * B / H ↔ S * A * H = Y * B * L)

def Statement_volume : Prop :=
  ∀ B V p d : ℚ, 0 < B → 0 < V → 0 < p → B * d = -(p * V) →
    d < 0 ∧ (0 < V + d ↔ p < B)

def Statement_energy : Prop :=
  ∀ Y A L e x k : ℚ, 0 < Y → 0 < A → 0 < L → x = e * L → k * L = Y * A →
    k * x ^ 2 / 2 = Y * e ^ 2 / 2 * (A * L)

/- Equal endpoint forces on the two branches and one internal node. -/
def Statement_work : Prop :=
  ∀ x y z f g h q : ℚ, x < y → y < z →
    let W := lineWork x y f g + lineWork y z g h + lineWork z y h q + lineWork y x q f
    W = (g - q) * (z - x) / 2 ∧ (q < g → 0 < W)

def Statement_uncertain : Prop :=
  ∀ A f₀ f f₁ L₀ L L₁ x₀ x x₁ : ℚ, 0 < A →
    0 < f₀ → f₀ ≤ f → f ≤ f₁ → 0 < L₀ → L₀ ≤ L → L ≤ L₁ →
    0 < x₀ → x₀ ≤ x → x ≤ x₁ →
    f₀ * L₀ / (A * x₁) ≤ f * L / (A * x) ∧ f * L / (A * x) ≤ f₁ * L₁ / (A * x₀)

/- u and v are squared angular frequencies at the two added masses. -/
def Statement_frequency : Prop :=
  ∀ M a d k u v : ℚ, 0 ≤ M → 0 ≤ a → a < d → 0 < M + a → 0 < k → 0 < v →
    (M + a) * u = k → (M + d) * v = k →
    v < u ∧ M = (d * v - a * u) / (u - v) ∧ k = (d - a) * u * v / (u - v)

def Statement_addedmass : Prop :=
  ∀ M a k u v : ℚ, 0 < M → 0 < a → 0 < k → 0 < u →
    (M + a) * u = k → (M + 2 * a) * v = k →
    u / 2 < v ∧ v < u

/- α is the exponential decay rate. s is signed and can be nonpositive. -/
def Statement_decay : Prop :=
  ∀ m b k α s : ℚ, 0 < m → 0 ≤ b → 0 < k →
    2 * m * α = b → m * (s + α ^ 2) = k →
    4 * m ^ 2 * s = 4 * m * k - b ^ 2 ∧
    (0 < s ↔ b ^ 2 < 4 * m * k) ∧ (s = 0 ↔ b ^ 2 = 4 * m * k)

/- Decrement d and squared angular frequency s are supplied externally. -/
def Statement_envelope : Prop :=
  ∀ m b k α s T d : ℚ, 0 < m → 0 ≤ α → 0 < s → 0 < T →
    d = α * T → b = 2 * m * α → k = m * (s + α ^ 2) →
    b = 2 * m * d / T ∧ k = m * (s + (d / T) ^ 2)

def Statement_forward : Prop :=
  ∀ m k h x v a : ℚ, 0 < m → 0 < k → 0 < h → m * a = -(k * x) →
    oscEnergy m k (x + h * v) (v + h * a) - oscEnergy m k x v =
      h ^ 2 * (k * v ^ 2 + m * a ^ 2) / 2 ∧
    oscEnergy m k x v ≤ oscEnergy m k (x + h * v) (v + h * a)

def Statement_midpoint : Prop :=
  ∀ m k b h x y v w u : ℚ, 0 < m → 0 < k → 0 ≤ b → 0 < h →
    y - x = h * u → v + w = 2 * u →
    m * (w - v) = -h * (k * (x + y) / 2 + b * u) →
    oscEnergy m k y w - oscEnergy m k x v = -(h * b * u ^ 2) ∧
    oscEnergy m k y w ≤ oscEnergy m k x v ∧
    (b = 0 → oscEnergy m k y w = oscEnergy m k x v)

/- x = u sin(ωt) + v cos(ωt), applied force F sin(ωt). -/
def Statement_response : Prop :=
  ∀ m b k ω F u v : ℚ, 0 < m → 0 < b → 0 < k → 0 < ω → 0 ≤ F →
    (k - m * ω ^ 2) * u - b * ω * v = F →
    b * ω * u + (k - m * ω ^ 2) * v = 0 →
    u ^ 2 + v ^ 2 = F ^ 2 / driveDen m b k (ω ^ 2)

/- R = k − mω², Z = bω. The coefficient v is signed. -/
def Statement_phase : Prop :=
  ∀ R Z F u v : ℚ, 0 < Z → 0 < F → R * u - Z * v = F → Z * u + R * v = 0 →
    (R ^ 2 + Z ^ 2) * u = R * F ∧ (R ^ 2 + Z ^ 2) * v = -(Z * F) ∧
    v < 0 ∧ (R = 0 → u = 0 ∧ v = -F / Z)

/- c is the unconstrained vertex in s = ω². -/
def Statement_peak : Prop :=
  ∀ m b k c s : ℚ, 0 < m → 0 < b → 0 < k → 0 ≤ s →
    2 * m ^ 2 * c = 2 * m * k - b ^ 2 →
    driveDen m b k s - driveDen m b k c = m ^ 2 * (s - c) ^ 2 ∧
    (0 < c ↔ b ^ 2 < 2 * m * k) ∧
    (c ≤ 0 → 0 < s → driveDen m b k 0 < driveDen m b k s)

def Statement_power : Prop :=
  ∀ R b ω F u v : ℚ, 0 < b → 0 < ω → 0 ≤ F →
    R * u - b * ω * v = F → b * ω * u + R * v = 0 →
    -(F * ω * v) / 2 = b * ω ^ 2 * (u ^ 2 + v ^ 2) / 2 ∧ 0 ≤ -(F * ω * v) / 2

def Statement_heldout : Prop :=
  ∀ Y A B L H F x y r : ℚ, 0 < Y → 0 < A → 0 < B → 0 < L → 0 < H →
    Y * A * x = F * L → r = F * H / (Y * B) - y →
    B * L * r = A * H * x - B * L * y

/- Signed residual r, possible true value r + e. The tolerance is inclusive. -/
def Statement_decision : Prop :=
  ∀ r u t : ℚ, 0 ≤ u → 0 ≤ t →
    ((∀ e : ℚ, |e| ≤ u → |r + e| ≤ t) ↔ |r| + u ≤ t) ∧
    ((∀ e : ℚ, |e| ≤ u → t < |r + e|) ↔ t + u < |r|)

end
end LeapLib.Source.mechanics280
