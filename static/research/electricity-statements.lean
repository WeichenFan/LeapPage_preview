import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Rational SI values. Uniform fields, geometry, constitutive laws, error
   budgets and the choice of distinct data are physical assumptions. -/
namespace LeapLib.Source.electricity313
noncomputable section

/- I and V use the same oriented axis. B is the larger area. -/
def Statement_cylinder : Prop :=
  ∀ ρ L A B J E V I R : ℚ, 0 < ρ → 0 < L → 0 < A → A < B → I ≠ 0 →
    J * A = I → E = ρ * J → V = E * L → V = I * R →
    R = ρ * L / A ∧ R - ρ * L / B = ρ * L * (B - A) / (A * B) ∧ ρ * L / B < R

/- c is common to both readings. z shifts the fitted resistance per length. -/
def Statement_slope : Prop :=
  ∀ A L H ρ c x y : ℚ, 0 < A → 0 < L → 0 < H → 0 < ρ →
    A * (x - c) = ρ * L → A * (y - c) = ρ * H →
    (H ≠ L → ρ = A * (y - x) / (H - L) ∧ c = (x * H - y * L) / (H - L)) ∧
    (H = L → x = y ∧ ∀ z : ℚ,
      A * (x - (c + z * L)) = (ρ - A * z) * L ∧ A * (y - (c + z * L)) = (ρ - A * z) * H)

/- Area is k times diameter squared. C is the prefactor R k / L. -/
def Statement_diameter : Prop :=
  ∀ R k L C d e x : ℚ, 0 < R → 0 < k → 0 < L → C * L = R * k →
    0 ≤ e → e < d → |x - d| ≤ e →
    0 < x ∧ C * (d - e) ^ 2 ≤ C * x ^ 2 ∧ C * x ^ 2 ≤ C * (d + e) ^ 2 ∧
    |C * x ^ 2 - C * d ^ 2| ≤ C * (2 * d * e + e ^ 2)

/- s scales length, s² scales area. a and g are material and length coefficients. -/
def Statement_isotropic : Prop :=
  ∀ r R a g d s : ℚ, 0 < r → d ≠ 0 → 0 < 1 + a * d →
    s = 1 + g * d → 0 < s → R * s ^ 2 = r * (1 + a * d) * s →
    R * s = r * (1 + a * d) ∧ (R - r) / (r * d) = (a - g) / s ∧
    (0 < g → (R - r) / (r * d) < a)

/- d shifts the reference and z is the increment from the new reference. -/
def Statement_reference : Prop :=
  ∀ r a d u b z : ℚ, 0 < r → 0 < 1 + a * d →
    u = r * (1 + a * d) → b = a / (1 + a * d) →
    u * b = r * a ∧ u * (1 + b * z) = r * (1 + a * (d + z))

def Statement_inversion : Prop :=
  ∀ r a d R M e : ℚ, 0 < r → a ≠ 0 → 0 < R → R = r * (1 + a * d) → M = R + e →
    d = (R - r) / (r * a) ∧ (M - r) / (r * a) - d = e / (r * a) ∧
    |(M - r) / (r * a) - d| * |r * a| = |e|

/- u and v are the two section resistances at the common reference. -/
def Statement_series : Prop :=
  ∀ A p q L H u v a b d g : ℚ, 0 < A → 0 < p → 0 < q → 0 < L → 0 < H →
    0 < u → 0 < v → u * A = p * L → v * A = q * H → g * (u + v) = u * a + v * b →
    g = (p * L * a + q * H * b) / (p * L + q * H) ∧
    u * (1 + a * d) + v * (1 + b * d) = (u + v) * (1 + g * d) ∧
    (a ≤ b → a ≤ g ∧ g ≤ b)

def Statement_parallel : Prop :=
  ∀ x y r V i j : ℚ, 0 < x → x ≤ y → V ≠ 0 →
    r * (x + y) = x * y → i * x = V → j * y = V →
    x / 2 ≤ r ∧ r < x ∧ j ≠ 0 ∧ i / j = y / x

def Statement_parallelheat : Prop :=
  ∀ x y r V : ℚ, 0 < x → 0 < y → 0 < r → 1 / r = 1 / x + 1 / y →
    r = x * y / (x + y) ∧ V ^ 2 / x + V ^ 2 / y = V ^ 2 / r

/- B is the new area at scaled length sL. Volume and resistivity stay fixed. -/
def Statement_short : Prop :=
  ∀ ρ L A B s R S : ℚ, 0 < ρ → 0 < L → 0 < A → 0 < B → 0 < s →
    B * (s * L) = A * L → R * A = ρ * L → S * B = ρ * (s * L) →
    B = A / s ∧ S = s ^ 2 * R

/- Static heat balance only. p is the reference Joule power at fixed current. -/
def Statement_feedback : Prop :=
  ∀ I r a G p : ℚ, I ≠ 0 → 0 < r → 0 ≤ a → 0 < G → p = I ^ 2 * r →
    ((∃ x : ℚ, 0 ≤ x ∧ G * x = p * (1 + a * x)) ↔ p * a < G) ∧
    (∀ x : ℚ, 0 ≤ x → G * x = p * (1 + a * x) → x = p / (G - p * a))

/- At most one nonnegative stationary rise at fixed voltage. -/
def Statement_voltage : Prop :=
  ∀ V r a G x y : ℚ, 0 < r → 0 < a → 0 < G → 0 ≤ x → 0 ≤ y →
    G * x = V ^ 2 / (r * (1 + a * x)) → G * y = V ^ 2 / (r * (1 + a * y)) → x = y

/- A cell of fixed R sees two constant currents for durations x and y. -/
def Statement_equipower : Prop :=
  ∀ R x y i j m Q : ℚ, 0 < R → 0 < x → 0 < y →
    m * (x + y) = x * i + y * j → Q = R * (x * i ^ 2 + y * j ^ 2) →
    Q - R * (x + y) * m ^ 2 = R * x * y * (i - j) ^ 2 / (x + y) ∧
    (i ≠ j → R * (x + y) * m ^ 2 < Q)

def Statement_powerbalance : Prop :=
  ∀ ε V I R r : ℚ, 0 < R → 0 ≤ r → 0 ≤ I → V = ε - I * r → V = I * R →
    ε * I = I ^ 2 * R + I ^ 2 * r ∧ V * I ≤ ε * I

/- d is the second offset minus the first offset. -/
def Statement_zerooffset : Prop :=
  ∀ I R b d P N : ℚ, I ≠ 0 → 0 < R → P = b + R * I → N = b + d - R * I →
    (P - N) / (2 * I) = R - d / (2 * I) ∧ (P + N) / 2 = b + d / 2 ∧
    (d = 0 → (P - N) / (2 * I) = R ∧ (P + N) / 2 = b)

/- Readings are on a common resistivity scale. a,b are specimen residuals,
   u,v are constant wire offsets. Each specimen may have its own increment. -/
def Statement_residual : Prop :=
  ∀ a b u v f₀ f₁ g₀ g₁ x₀ x₁ y₀ y₁ : ℚ,
    x₀ = a + u + f₀ → x₁ = a + u + f₁ → y₀ = b + v + g₀ → y₁ = b + v + g₁ →
    x₁ - x₀ = f₁ - f₀ ∧ y₁ - y₀ = g₁ - g₀ ∧
    (x₁ - x₀) - (y₁ - y₀) = (f₁ - f₀) - (g₁ - g₀) ∧
    ((x₁ - x₀) - (y₁ - y₀) = 0 ↔ f₁ - f₀ = g₁ - g₀)

/- a and b are the specimen-specific resistivities at 273 K. -/
def Statement_normalization : Prop :=
  ∀ a b x y q : ℚ, 0 < a → 0 < b → 0 < q → x / a = q → y / b = q →
    y = x * b / a ∧ (x = y ↔ a = b) ∧
    (∀ z e : ℚ, |z - b| ≤ e → |q * z - y| ≤ q * e)

/- Ratios x and y refer to the same temperature. A and B are the totals at
   the first anchor, x₀ and y₀ the ratios at the second anchor. -/
def Statement_rescale : Prop :=
  ∀ a b f g h A B x₀ y₀ x y : ℚ, a ≠ b → f ≠ g → 0 < A → 0 < B →
    A = a + f → B = b + f → A * x₀ = a + g → B * y₀ = b + g →
    A * x = a + h → B * y = b + h →
    A ≠ B ∧ 1 - x₀ ≠ 0 ∧ 1 - y₀ ≠ 0 ∧ y - 1 = A * (x - 1) / B ∧
    (x - x₀) / (1 - x₀) = (y - y₀) / (1 - y₀)

/- Only order at three temperatures is assumed. w is the fractional position. -/
def Statement_bracket : Prop :=
  ∀ c u x v w : ℚ, 0 ≤ c → 0 ≤ u → u ≤ x → x ≤ v → 0 ≤ w → w ≤ 1 →
    c + u ≤ c + x ∧ c + x ≤ c + v ∧
    |c + x - (c + ((1 - w) * u + w * v))| ≤ max (w * (v - u)) ((1 - w) * (v - u))

/- Source true values u,v and new-specimen true values a,b at anchor then
   target. U,V,A,B are the corresponding readings. d is a common offset.
   δ₀ and δ₁ bound departures from that offset separately. -/
def Statement_transfer : Prop :=
  ∀ u v a b U V A B d δ₀ δ₁ eU eV eA eB p : ℚ,
    |a - u - d| ≤ δ₀ → |b - v - d| ≤ δ₁ →
    |U - u| ≤ eU → |V - v| ≤ eV → |A - a| ≤ eA → |B - b| ≤ eB →
    p = A + (V - U) →
    |p - b| ≤ δ₀ + δ₁ + eU + eV + eA ∧ |p - B| ≤ δ₀ + δ₁ + eU + eV + eA + eB

end
end LeapLib.Source.electricity313
