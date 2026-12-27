import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Conditional rational algebra for passive Newtonian fluids.
   A positive rational κ is an area factor. The physical circle uses real π.
   The numerical Reynolds cuts are conventions for screening premises. -/
namespace LeapLib.Source.fluid331
noncomputable section

def Statement_shear : Prop :=
  ∀ A L η v F : ℚ, 0 < A → 0 < L → 0 < η → F * L = η * v * A →
    (v ≠ 0 → η = F * L / (v * A) ∧ 0 < F * v) ∧
    (v = 0 → F = 0 ∧ ∀ z : ℚ, 0 < z → F * L = z * v * A)

def Statement_slip : Prop :=
  ∀ L H b c η x y : ℚ, 0 < L → L < H → 0 < b → 0 < c → 0 < η →
    η * x = L + b + c → η * y = H + b + c →
    0 < L / x ∧ L / x < η ∧ η = (H - L) / (y - x) ∧
    b + c = (H * x - L * y) / (y - x) ∧
    ∀ t : ℚ, 0 < t → t < b + c →
      η * x = L + t + (b + c - t) ∧ η * y = H + t + (b + c - t)

def Statement_sheets : Prop :=
  ∀ a b x y u v z τ : ℚ, 0 < a → 0 < b → 0 < x → 0 < y →
    a * u = τ * x → b * v = τ * y → z = u + v →
    τ = a * b * z / (x * b + y * a) ∧
    (τ ≠ 0 → a * z - τ * x ≠ 0 ∧ b = a * y * τ / (a * z - τ * x))

def Statement_loss : Prop :=
  ∀ η A L F v : ℚ, 0 < η → 0 < A → 0 < L → F * L = η * A * v →
    F * v = η * A * v ^ 2 / L ∧ 0 ≤ F * v ∧
    (-F) * v = -(F * v) ∧ (-F) * (-v) = F * v

def Statement_viscometer : Prop :=
  ∀ d c x y F G : ℚ, 0 < d → F = d * x + c → G = d * y + c →
    (y ≠ x → d = (G - F) / (y - x) ∧ c = (y * F - x * G) / (y - x)) ∧
    (y = x → F = G ∧ ∀ k : ℚ, 0 < k →
      k * x + (F - k * x) = F ∧ k * y + (F - k * x) = G) ∧
    ∀ t : ℚ, 0 < t → t < d → ∃ k : ℚ, 0 < k ∧
      (t + k) * x + c = F ∧ (t + k) * y + c = G

def Statement_kinematic : Prop :=
  ∀ η ρ ν l h r s : ℚ, 0 < l → l ≤ η → η ≤ h → 0 < r → r ≤ ρ → ρ ≤ s →
    ν * ρ = η → 0 < l / s ∧ l / s ≤ ν ∧ ν ≤ h / r ∧ (r < s → η / s < η / r)

def Statement_hydraulic : Prop :=
  ∀ κ η L r p q u : ℚ, 0 < κ → 0 < η → 0 < L → 0 < r → 0 < p →
    q * (8 * η * L) = κ * p * r ^ 4 → u * (8 * η * L) = κ * p * (2 * r) ^ 4 →
    u = 16 * q ∧ ∀ e z : ℚ, 0 < 1 + e →
      z * (8 * η * L) = κ * p * (r * (1 + e)) ^ 4 →
      z - q = q * (4 * e + 6 * e ^ 2 + 4 * e ^ 3 + e ^ 4)

def Statement_obstruction : Prop :=
  ∀ q z d : ℚ, 0 < q → 0 < d → d < 1 → z = q * (1 - d) ^ 4 →
    (q - z) / q = 1 - (1 - d) ^ 4 ∧ 0 < (q - z) / q ∧ (q - z) / q < 4 * d

def Statement_lengths : Prop :=
  ∀ a b p u z q : ℚ, 0 < a → 0 < b → p - u = a * q → u - z = b * q →
    q = (p - z) / (a + b) ∧ u = (b * p + a * z) / (a + b)

def Statement_branches : Prop :=
  ∀ a b x y q R : ℚ, 0 < a → a < b → a * x = b * y → q = x + y →
    R * (a + b) = a * b →
    x = b * q / (a + b) ∧ y = a * q / (a + b) ∧
    a / 2 < R ∧ R < a ∧ a * x = R * q

def Statement_balance : Prop :=
  ∀ a b x y q P : ℚ, 0 < a → 0 < b → 0 ≤ x → 0 ≤ y →
    q = x + y → P = a * x ^ 2 + b * y ^ 2 →
    (a + b) * P - a * b * q ^ 2 = (a * x - b * y) ^ 2 ∧
    a * b * q ^ 2 / (a + b) ≤ P ∧
    (P = a * b * q ^ 2 / (a + b) ↔ a * x = b * y)

def Statement_reynolds : Prop :=
  ∀ κ r L η ρ p q v N : ℚ, 0 < κ → 0 < r → 0 < L → 0 < η → 0 < ρ → 0 ≤ p →
    q * (8 * η * L) = κ * p * r ^ 4 → v * (κ * r ^ 2) = q → N * η = 2 * ρ * v * r →
    v = r ^ 2 * p / (8 * η * L) ∧ N = ρ * p * r ^ 3 / (4 * η ^ 2 * L) ∧
    2 * ρ * (2 * v) * r / η = 2 * N

def Statement_regime : Prop :=
  ∀ κ r q l ρ h u η w N : ℚ, 0 < κ → 0 < r → 0 < q →
    0 < l → l ≤ ρ → ρ ≤ h → 0 < u → u ≤ η → η ≤ w → N = 2 * q * ρ / (κ * r * η) →
    2 * q * l / (κ * r * w) ≤ N ∧ N ≤ 2 * q * h / (κ * r * u) ∧
    (2 * q * h < 2000 * (κ * r * u) → N < 2000) ∧
    (3000 * (κ * r * w) < 2 * q * l → 3000 < N)

def Statement_pressure : Prop :=
  ∀ R c x y p q : ℚ, 0 < R → y ≠ x → p = c + R * x → q = c + R * y →
    R = (q - p) / (y - x) ∧ c = (y * p - x * q) / (y - x) ∧
    (y = -x → (p + q) / 2 = c ∧ (p - q) / (2 * x) = R)

def Statement_unknowns : Prop :=
  ∀ κ p L r η s q : ℚ, 0 < κ → 0 < p → 0 < L → 0 < r → 0 < η → 0 < s →
    q * (8 * η * L) = κ * p * r ^ 4 →
    q * (8 * (s ^ 4 * η) * L) = κ * p * (s * r) ^ 4 ∧ (s ≠ 1 → s * r ≠ r)

def Statement_sensitivity : Prop :=
  ∀ C a p b x q y η : ℚ, 0 < C → 0 < a → a ≤ p → p ≤ b →
    0 < x → x ≤ q → q ≤ y → η * q = C * p →
    0 < η ∧ C * a / y ≤ η ∧ η ≤ C * b / x ∧
    x / (C * b) ≤ 1 / η ∧ 1 / η ≤ y / (C * a)

def Statement_headloss : Prop :=
  ∀ p L H T c k x y z : ℚ, 0 < p → 0 < L → L < H → 0 < T → 0 ≤ c → 0 < k →
    0 < x → 0 < y → 0 < z → p / x = c + k * L → p / y = c + k * H → p / z = c + k * T →
    k = (p / y - p / x) / (H - L) ∧ c = (H * (p / x) - L * (p / y)) / (H - L) ∧
    z = p * (H - L) / ((H - T) * (p / x) + (T - L) * (p / y))

def Statement_compound : Prop :=
  ∀ η e C p q z W U : ℚ, 0 < η → 0 < 1 + e → 0 < C → 0 < p → 0 < q →
    q * η = C → z * (η * (1 + e)) = C → W = p * q → U = p * z →
    (z - q) / q = -e / (1 + e) ∧ (U - W) / W = -e / (1 + e) ∧
    (0 < e → z < q) ∧ (e < 0 → q < z)

def Statement_dilution : Prop :=
  ∀ m n ρ σ w φ : ℚ, 0 ≤ m → 0 ≤ n → 0 < m + n → 0 < ρ → 0 < σ →
    w * (m + n) = m → φ * (m * σ + n * ρ) = m * σ →
    0 ≤ w ∧ w ≤ 1 ∧ (0 < n → m / n = w / (1 - w)) ∧
    (φ - w) * (m + n) * (m * σ + n * ρ) = m * n * (σ - ρ) ∧
    (0 < m → 0 < n → (φ = w ↔ ρ = σ))

def Statement_brackets : Prop :=
  ∀ a b w A H : ℚ, 0 < a → 0 < b → 0 ≤ w → w ≤ 1 →
    A = w * a + (1 - w) * b → H * (w * b + (1 - w) * a) = a * b →
    A - H = w * (1 - w) * (a - b) ^ 2 / (w * b + (1 - w) * a) ∧
    H ≤ A ∧ (H = A ↔ w = 0 ∨ w = 1 ∨ a = b)

end
end LeapLib.Source.fluid331
