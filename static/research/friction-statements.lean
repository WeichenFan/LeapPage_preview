import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Conditional scalar algebra. Tangential axes have unit length.
   Compression is positive. Sliding laws stop at zero relative speed.
   Disk spin is positive counterclockwise, so bottom velocity is v + rω. -/
namespace LeapLib.Source.friction357
noncomputable section

def Statement_stick : Prop :=
  ∀ T μ N : ℚ, 0 ≤ μ → 0 < N →
    ((∃ f : ℚ, T + f = 0 ∧ |f| ≤ μ * N) ↔ |T| ≤ μ * N) ∧
    ∀ f : ℚ, T + f = 0 → f = -T ∧ (|T| < μ * N → |f| < μ * N)

def Statement_incline : Prop :=
  ∀ g a b μ : ℚ, 0 < g → 0 ≤ a → a ≤ b → 0 ≤ μ →
    g * a ≤ g * μ → g * μ ≤ g * b →
    a ≤ μ ∧ μ ≤ b ∧ (g * μ < g * b → μ < b) ∧ (g * μ = g * b ↔ μ = b)

def Statement_slide : Prop :=
  ∀ g s c v μ a : ℚ, 0 < g → 0 ≤ s → 0 < c → s ^ 2 + c ^ 2 = 1 →
    0 < v → 0 ≤ μ → a = g * (s - μ * c) →
    μ = (g * s - a) / (g * c) ∧ (a < 0 ↔ s / c < μ) ∧ -μ * g * c * v ≤ 0

def Statement_push : Prop :=
  ∀ m a N D μ s v T U : ℚ, 0 < m → 0 < N → 0 ≤ D → 0 ≤ μ → s ^ 2 = 1 →
    0 < s * v → T = m * a + s * μ * N → U = m * a + s * μ * (N + D) →
    U - T = s * μ * D ∧ s * (U - T) = μ * D ∧
    U * v - T * v = μ * D * (s * v) ∧ 0 ≤ U * v - T * v

def Statement_twoload : Prop :=
  ∀ N M F G μ b : ℚ, 0 < N → 0 < M → M ≠ N → 0 ≤ μ →
    F = μ * N + b → G = μ * M + b →
    μ = (G - F) / (M - N) ∧ b = (M * F - N * G) / (M - N) ∧
    F / N - μ = b / N ∧ ∀ p q : ℚ, ((G + q) - (F + p)) / (M - N) - μ = (q - p) / (M - N)

def Statement_flip : Prop :=
  ∀ N μ b d x y : ℚ, 0 < N → 0 ≤ μ → x = b - μ * N → y = b + d + μ * N →
    (x + y) / 2 = b + d / 2 ∧ (y - x) / 2 = μ * N + d / 2 ∧
    (y - x) / (2 * N) - μ = d / (2 * N)

def Statement_ratio : Prop :=
  ∀ N M F G r s : ℚ, 0 < N → 0 < M → r * N = F → s * M = G →
    (r + s) / 2 - (F + G) / (N + M) = (M - N) * (r - s) / (2 * (N + M)) ∧
    ((r + s) / 2 = (F + G) / (N + M) ↔ N = M ∨ r = s)

def Statement_interval : Prop :=
  ∀ l h L H μ : ℚ, 0 < l → l ≤ h → 0 < L → L ≤ H →
    ((0 < μ ∧ ∃ F N : ℚ, l ≤ F ∧ F ≤ h ∧ L ≤ N ∧ N ≤ H ∧ F = μ * N) ↔
      l / H ≤ μ ∧ μ ≤ h / L)

def Statement_lost : Prop :=
  ∀ g N μ b X Y : ℚ, 0 < g → 0 < N → 0 ≤ μ → X = g * N → Y = g * (μ * N) + b →
    (Y - b) / X = μ ∧ Y / X - μ = b / X ∧
    ∀ a G : ℚ, 0 ≤ a → 0 < G → ∃ n c : ℚ, 0 < n ∧ X = G * n ∧ Y = G * (a * n) + c

def Statement_projection : Prop :=
  ∀ m B v j k : ℚ, 0 < m → 0 ≤ B → |j| ≤ B → k = max (-B) (min B (-m * v)) →
    |k| ≤ B ∧ (j - k) ^ 2 ≤ (m * v + j) ^ 2 - (m * v + k) ^ 2 ∧
    (m * v + k) ^ 2 ≤ (m * v + j) ^ 2 ∧
    ((m * v + j) ^ 2 = (m * v + k) ^ 2 ↔ j = k)

def Statement_stopping : Prop :=
  ∀ m N μ u a T d : ℚ, 0 < m → 0 < N → 0 < μ → 0 < u → 0 < a →
    m * a = μ * N → a * T = u → 2 * a * d = u ^ 2 →
    T = m * u / (μ * N) ∧ d = m * u ^ 2 / (2 * μ * N) ∧
    -(μ * N) * d = -(m * u ^ 2 / 2) ∧
    ∀ t : ℚ, 0 ≤ t → t ≤ T → 0 ≤ u - a * t

def Statement_substep : Prop :=
  ∀ u a h w v : ℚ, 0 < u → 0 < a → 0 < h → w = u - a * h → v = max 0 w →
    (w < 0 ↔ u < a * h) ∧ (u ^ 2 < w ^ 2 ↔ 2 * u < a * h) ∧
    0 ≤ v ∧ v ≤ u ∧ (v = 0 ↔ u ≤ a * h)

def Statement_contactstep : Prop :=
  ∀ u a h t d : ℚ, 0 < u → 0 < a → 0 < h → u ≤ a * h →
    t = u / a → d = u * t - a * t ^ 2 / 2 →
    0 < t ∧ t ≤ h ∧ d = u ^ 2 / (2 * a) ∧
    max 0 (u - a * h) * h - d = -d ∧
    (u - a * h) * h - d = -((u - a * h) ^ 2 + (a * h) ^ 2) / (2 * a)

def Statement_disks : Prop :=
  ∀ m g s c k μ a F : ℚ, 0 < m → 0 < g → 0 ≤ s → 0 < c → s ^ 2 + c ^ 2 = 1 →
    0 < k → 0 ≤ μ → m * a = m * g * s - F → F = k * m * a →
    a = g * s / (1 + k) ∧ F = k * m * g * s / (1 + k) ∧ 0 ≤ F ∧
    (F ≤ μ * m * g * c ↔ k * s ≤ μ * c * (1 + k))

def Statement_rollenergy : Prop :=
  ∀ m g h r k v ω : ℚ, 0 < m → 0 < g → 0 < h → 0 < r → 0 < k → v = -(r * ω) →
    2 * m * g * h = m * v ^ 2 + k * m * r ^ 2 * ω ^ 2 →
    v ^ 2 = 2 * g * h / (1 + k) ∧
    (k * m * r ^ 2 * ω ^ 2) / (2 * m * g * h) = k / (1 + k) ∧
    k * m * (2 * r) ^ 2 * (ω / 2) ^ 2 = k * m * r ^ 2 * ω ^ 2

def Statement_inertia : Prop :=
  ∀ D a b k : ℚ, 0 < D → 0 < a → 0 < a + b → 0 < k → D = (1 + k) * a →
    k = D / a - 1 ∧ D / (a + b) - 1 - k = -((1 + k) * b) / (a + b) ∧
    (0 < b → D / (a + b) - 1 < k)

def Statement_rotations : Prop :=
  ∀ r v ω F τ : ℚ, 0 < r → v + r * ω = 0 → τ = r * F →
    v = -r * ω ∧ v - r * ω = 2 * v ∧ F * v + τ * ω = 0 ∧ τ * ω = -(F * v)

def Statement_relative : Prop :=
  ∀ m I r v ω u z J : ℚ, 0 < m → 0 < I → 0 < r →
    m * (u - v) = J → I * (z - ω) = r * J → u + r * z = 0 →
    I * z - m * r * u = I * ω - m * r * v ∧
    J = -(m * I * (v + r * ω)) / (I + m * r ^ 2) ∧
    u = (m * r ^ 2 * v - r * I * ω) / (I + m * r ^ 2) ∧
    z = (I * ω - m * r * v) / (I + m * r ^ 2)

def Statement_thermalwork : Prop :=
  ∀ m I r v ω u z J D : ℚ, 0 < m → 0 < I → 0 < r →
    m * (u - v) = J → I * (z - ω) = r * J → u + r * z = 0 →
    D = (m * v ^ 2 + I * ω ^ 2) / 2 - (m * u ^ 2 + I * z ^ 2) / 2 →
    D = -(J * (v + r * ω)) / 2 ∧
    D = m * I * (v + r * ω) ^ 2 / (2 * (I + m * r ^ 2)) ∧
    0 ≤ D ∧ (D = 0 ↔ v + r * ω = 0)

def Statement_sampling : Prop :=
  ∀ n m a b F G R T : ℚ, 0 < n → 0 < m → 0 < a → 0 < b → 0 ≤ F → 0 ≤ G →
    R * (n + m) = n * F + m * G → T * (n * a + m * b) = n * a * F + m * b * G →
    R - T = n * m * (b - a) * (F - G) / ((n + m) * (n * a + m * b)) ∧
    ∀ u v : ℚ, 0 ≤ u → 0 ≤ v →
      n * a * F * u + m * b * G * v - T * (n * a + m * b) * u = m * b * G * (v - u)

end
end LeapLib.Source.friction357
