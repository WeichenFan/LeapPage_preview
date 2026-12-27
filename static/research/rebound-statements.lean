import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Conditional rational algebra for passive normal impacts.
   Heights are centre displacements from the contact level.
   Positive approach speed is a magnitude. Relative velocities are signed.
   Fixed supports and two freely translating masses are different models. -/
namespace LeapLib.Source.rebound351
noncomputable section

def Statement_bound : Prop :=
  ∀ m u e v : ℚ, 0 < m → 0 < u → 0 ≤ e → e ≤ 1 → v = -e * (-u) →
    0 ≤ v ∧ v ≤ u ∧ m * v ^ 2 / 2 = e ^ 2 * (m * u ^ 2 / 2) ∧
    (0 < e → 0 < v ∧ -e * v < 0)

def Statement_heights : Prop :=
  ∀ g h k l u v w e f : ℚ, 0 < g → 0 < h → 0 < u → 0 < e → e ≤ 1 → 0 ≤ f → f ≤ 1 →
    u ^ 2 = 2 * g * h → v = e * u → v ^ 2 = 2 * g * k → w = f * v → w ^ 2 = 2 * g * l →
    k / h = e ^ 2 ∧ l / k = f ^ 2 ∧ w ^ 2 = (f * e) ^ 2 * u ^ 2

def Statement_timings : Prop :=
  ∀ g u T U a b e : ℚ, 0 < g → 0 < u → 0 < T → 0 ≤ a → 0 ≤ b → 0 ≤ e → e ≤ 1 →
    g * T = 2 * u → g * U = 2 * e * u →
    U / T = e ∧ (U + b) / (T + a) - e = (b - e * a) / (T + a) ∧
    ((U + b) / (T + a) = e ↔ b = e * a)

def Statement_impulse : Prop :=
  ∀ m g u e t J : ℚ, 0 < m → 0 < g → 0 < u → 0 ≤ e → e ≤ 1 → 0 ≤ t →
    J - m * g * t = m * (e * u - (-u)) →
    J = m * ((1 + e) * u + g * t) ∧ m * (1 + e) * u - J = -(m * g * t) ∧
    (0 < t → m * (1 + e) * u < J)

def Statement_tails : Prop :=
  ∀ h e : ℚ, 0 < h → 0 ≤ e → e < 1 →
    (∀ n : ℕ, 0 ≤ 2 * h * (e ^ 2) ^ (n + 1) / (1 - e ^ 2) ∧
      h + 2 * h * e ^ 2 * (1 - (e ^ 2) ^ n) / (1 - e ^ 2) +
        2 * h * (e ^ 2) ^ (n + 1) / (1 - e ^ 2) = h * (1 + e ^ 2) / (1 - e ^ 2)) ∧
    ∀ z : ℚ, z * (1 - (1 : ℚ) ^ 2) ≠ 2 * h

def Statement_elapsed : Prop :=
  ∀ T e d : ℚ, 0 < T → 0 ≤ e → e < 1 → 0 < d →
    ∀ n : ℕ, 0 ≤ 2 * T * e ^ (n + 1) / (1 - e) ∧
      T + 2 * T * e * (1 - e ^ n) / (1 - e) +
        2 * T * e ^ (n + 1) / (1 - e) = T * (1 + e) / (1 - e) ∧
      (∀ r : ℚ, 2 * T * e ^ (n + 1) / (1 - e) ≤ r ↔ 2 * T * e ^ (n + 1) ≤ r * (1 - e)) ∧
      ∀ F C : ℚ, 0 ≤ F → (n : ℚ) * d ≤ C → (n : ℚ) * d ≤ F + C

def Statement_twobody : Prop :=
  ∀ m n u v a b J e : ℚ, 0 < m → 0 < n → v < u → 0 ≤ e → e ≤ 1 →
    m * (u - a) = J → n * (b - v) = J → b - a = e * (u - v) →
    J = m * n * (1 + e) * (u - v) / (m + n) ∧ 0 < J ∧
    (m * a + n * b) / (m + n) = (m * u + n * v) / (m + n)

def Statement_relative : Prop :=
  ∀ m n u v a b e D : ℚ, 0 < m → 0 < n → v < u → 0 ≤ e → e ≤ 1 →
    m * u + n * v = m * a + n * b → b - a = e * (u - v) →
    D = (m * u ^ 2 + n * v ^ 2) / 2 - (m * a ^ 2 + n * b ^ 2) / 2 →
    D = m * n * (1 - e ^ 2) * (u - v) ^ 2 / (2 * (m + n)) ∧
    0 ≤ D ∧ (D = 0 ↔ e = 1)

def Statement_base : Prop :=
  ∀ U v w e : ℚ, v < U → 0 ≤ e → e ≤ 1 → w - U = -e * (v - U) →
    w = (1 + e) * U - e * v ∧ (w - U) / (U - v) = e ∧
    (v = -1 → U = 1 → e = 1 / 2 → w = 2 ∧ 1 < -w / v)

def Statement_normal : Prop :=
  ∀ n t e R : ℚ, 0 ≤ n → 0 ≤ e → e ≤ 1 → 0 < n ^ 2 + t ^ 2 →
    R * (n ^ 2 + t ^ 2) = (e * n) ^ 2 + t ^ 2 →
    n ^ 2 + t ^ 2 - ((e * n) ^ 2 + t ^ 2) = (1 - e ^ 2) * n ^ 2 ∧
    e ^ 2 ≤ R ∧ R ≤ 1 ∧ (n = 0 → R = 1) ∧ (t ≠ 0 → e < 1 → e ^ 2 < R)

def Statement_box : Prop :=
  ∀ h H k K x y e : ℚ, 0 < h → h ≤ x → x ≤ H → 0 ≤ k → k ≤ y → y ≤ K →
    0 ≤ e → e ≤ 1 → y = e ^ 2 * x →
    k / H ≤ e ^ 2 ∧ e ^ 2 ≤ K / h ∧ e ^ 2 ≤ 1 ∧ k ≤ H

def Statement_offset : Prop :=
  ∀ x y z b q : ℚ, 0 < x → 0 ≤ q → q ≤ 1 → 0 < x + b → y = q * x → z = q * y →
    (y + b) / (x + b) - q = b * (1 - q) / (x + b) ∧
    (q < 1 → 0 < (x + b) - (y + b) ∧
      ((y + b) - (z + b)) / ((x + b) - (y + b)) = q) ∧
    (q = 1 → x + b = y + b ∧ y + b = z + b)

def Statement_timestamps : Prop :=
  ∀ A B d a b c : ℚ, 0 ≤ d → 2 * d < A → 2 * d < B →
    |a| ≤ d → |b| ≤ d → |c| ≤ d →
    0 < A + b - a ∧ (B - 2 * d) / (A + 2 * d) ≤ (B + c - b) / (A + b - a) ∧
    (B + c - b) / (A + b - a) ≤ (B + 2 * d) / (A - 2 * d)

def Statement_fit : Prop :=
  ∀ A B C k t : ℚ, 0 < A → k * A = B →
    (A * t ^ 2 - 2 * B * t + C) - (A * k ^ 2 - 2 * B * k + C) = A * (t - k) ^ 2 ∧
    (A * t ^ 2 - 2 * B * t + C = A * k ^ 2 - 2 * B * k + C ↔ t = k) ∧
    (0 ≤ B → B ≤ A → 0 ≤ k ∧ k ≤ 1) ∧ (A < B → 1 < k)

def Statement_dependence : Prop :=
  ∀ u h : ℚ, 2 ≤ u → u ≤ 6 → 0 < h →
    1 / 4 ≤ 1 - u / 8 ∧ 1 - u / 8 ≤ 3 / 4 ∧
    (u = 4 → 1 - u / 8 = 1 / 2) ∧
    (u = 6 → (1 / 2 : ℚ) ^ 2 * h - (1 - u / 8) ^ 2 * h = 3 * h / 16 ∧ 0 < 3 * h / 16)

def Statement_drag : Prop :=
  ∀ E D R e d u : ℚ, 0 < E → 0 ≤ e → e ≤ 1 → 0 ≤ d → d < 1 → 0 ≤ u → u ≤ 1 →
    D = (1 - d) * E → R = (1 - u) * e ^ 2 * D →
    R / E = (1 - d) * (1 - u) * e ^ 2 ∧ 0 ≤ R / E ∧ R / E ≤ e ^ 2 ∧
    (1 / 2 : ℚ) ^ 2 = (1 - 1 / 4) * (1 - 1 / 4) * (2 / 3) ^ 2

def Statement_eventstep : Prop :=
  ∀ g t d e u v : ℚ, 0 < g → 0 < t → 0 ≤ d → 0 ≤ e → e ≤ 1 →
    u = g * t → v = g * (t + d) →
    v - u = g * d ∧ e * v - e * u = e * g * d ∧
    (e * v) ^ 2 / (2 * g) - (e * u) ^ 2 / (2 * g) = e ^ 2 * g * d * (2 * t + d) / 2 ∧
    e * u / v - e = -e * d / (t + d)

def Statement_compliance : Prop :=
  ∀ J T P Q : ℚ, 0 < J → 0 < T → P * T = 2 * J → 3 * Q * T = 4 * J →
    P * T / 2 = J ∧ Q * (T / 4) / 2 + Q * (T / 2) + Q * (T / 4) / 2 = J ∧
    0 < Q ∧ Q < P

def Statement_censor : Prop :=
  ∀ H a b t p w s k : ℚ, 0 < H → 0 ≤ a → a < b → b ≤ 1 → 0 < p → p < 1 →
    a ^ 2 * H < t → t ≤ b ^ 2 * H →
    w = (if t ≤ a ^ 2 * H then p else 0) → s = (if t ≤ b ^ 2 * H then 1 - p else 0) →
    k * (w + s) = w * a + s * b →
    w = 0 ∧ s = 1 - p ∧ k = b ∧
    k - (p * a + (1 - p) * b) = p * (b - a) ∧ 0 < p * (b - a)

def Statement_slope : Prop :=
  ∀ u v x a b y : ℚ, 0 < u → u < v → 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    y * (v - u) = a * (v - x) + b * (x - u) →
    (u ≤ x → x ≤ v → 0 ≤ y ∧ y ≤ 1) ∧ (x = u → y = a) ∧ (x = v → y = b) ∧
    (b < a → b * (v - u) < (a - b) * (x - v) → y < 0)

end
end LeapLib.Source.rebound351
