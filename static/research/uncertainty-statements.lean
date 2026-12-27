import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Rational implications for scalar comparisons. Deterministic envelopes,
   supplied variance models and finite observations have distinct meanings.
   Grid levels run from coarse to fine. The fitted ratio is fine over coarse. -/
namespace LeapLib.Source.uncertainty342
noncomputable section

def Statement_signed : Prop :=
  ∀ f g p m S R : ℚ, 0 ≤ S → 0 ≤ R → |p - f| ≤ S → |m - g| ≤ R →
    p - m = (f - g) + (p - f) - (m - g) ∧ |(f - g) - (p - m)| ≤ S + R ∧
    ∀ e : ℚ, |e - (p - m)| ≤ S + R ↔
      ∃ s r : ℚ, |s| ≤ S ∧ |r| ≤ R ∧ p - m = e + s - r

def Statement_passes : Prop :=
  ∀ a b t : ℚ, a ≤ b → 0 ≤ t →
    ((∀ z : ℚ, a ≤ z → z ≤ b → |z| ≤ t) ↔ -t ≤ a ∧ b ≤ t) ∧
    ((∀ z : ℚ, a ≤ z → z ≤ b → t < |z|) ↔ b < -t ∨ t < a) ∧
    ((∃ z : ℚ, a ≤ z ∧ z ≤ b ∧ |z| ≤ t) ↔ a ≤ t ∧ -t ≤ b) ∧
    ((∃ z : ℚ, a ≤ z ∧ z ≤ b ∧ t < |z|) ↔ a < -t ∨ t < b)

def Statement_threshold : Prop :=
  ∀ a b c d t : ℚ, a ≤ b → c ≤ d →
    ((∀ x : ℚ, a ≤ x → x ≤ b → t ≤ x) ↔ t ≤ a) ∧
    ((∀ x : ℚ, a ≤ x → x ≤ b → x < t) ↔ b < t) ∧
    ((∀ x y : ℚ, a ≤ x → x ≤ b → c ≤ y → y ≤ d → ¬ (t ≤ x ↔ t ≤ y)) ↔
      (t ≤ a ∧ d < t) ∨ (b < t ∧ t ≤ c))

def Statement_sparse : Prop :=
  ∀ a b D : ℚ, a < b →
    ∃ k : ℚ, (∀ x : ℚ, x ≤ a ∨ b ≤ x →
      (if a < x ∧ x < b then k * (x - a) * (b - x) else 0) = 0) ∧
      (if a < (a + b) / 2 ∧ (a + b) / 2 < b then
        k * ((a + b) / 2 - a) * (b - (a + b) / 2) else 0) = D

def Statement_lipschitz : Prop :=
  ∀ A B h L t f : ℚ, 0 < h → 0 ≤ L → |B - A| ≤ L * h → 0 ≤ t → t ≤ h →
    |f - A| ≤ L * t → |f - B| ≤ L * (h - t) →
    (A + B - L * h) / 2 ≤ f ∧ f ≤ (A + B + L * h) / 2 ∧
    2 * |f| ≤ |A + B| + L * h ∧
    (0 < L → ∃ x : ℚ, 0 ≤ x ∧ x ≤ h ∧
      A + L * x = B + L * (h - x) ∧ A + L * x = (A + B + L * h) / 2 ∧
      A - L * (h - x) = B - L * x ∧ A - L * (h - x) = (A + B - L * h) / 2)

def Statement_sensor : Prop :=
  ∀ x y c a b M N B : ℚ, |c| ≤ B → |a| ≤ M → |b| ≤ N →
    (y + c + b) - (x + c + a) = y - x + (b - a) ∧
    |((y + c + b) - (x + c + a)) - (y - x)| ≤ M + N ∧
    (B + M) + (B + N) - (M + N) = 2 * B ∧
    ∀ u v : ℚ, |u| ≤ B → |v| ≤ B →
      |((y + v + b) - (x + u + a)) - (y - x)| ≤ M + N + 2 * B

def Statement_covariant : Prop :=
  ∀ u v ρ W : ℚ, 0 ≤ u → 0 ≤ v → -1 ≤ ρ → ρ ≤ 1 →
    W = u ^ 2 + v ^ 2 - 2 * ρ * u * v →
    W = (u - v) ^ 2 + 2 * u * v * (1 - ρ) ∧ 0 ≤ W ∧
    (u - v) ^ 2 ≤ W ∧ W ≤ (u + v) ^ 2 ∧
    (0 < ρ → 0 < u → 0 < v → W < u ^ 2 + v ^ 2)

def Statement_meanerror : Prop :=
  ∀ n v ρ W : ℚ, 1 ≤ n → 0 ≤ v → -1 ≤ ρ → ρ ≤ 1 → 0 ≤ 1 + (n - 1) * ρ →
    W * n ^ 2 = n * v + n * (n - 1) * ρ * v →
    W = ρ * v + (1 - ρ) * v / n ∧ 0 ≤ W ∧ ρ * v ≤ W ∧ W ≤ v ∧
    (ρ = 0 → W = v / n) ∧ (ρ = 1 → W = v)

def Statement_unknown : Prop :=
  ∀ u : ℚ, 0 < u →
    (9 * (-u) + 9 * u) / 18 = 0 ∧ ((-3 * u) + 16 * 0 + 3 * u) / 18 = 0 ∧
    (9 * (-u) ^ 2 + 9 * u ^ 2) / 18 = u ^ 2 ∧
    ((-3 * u) ^ 2 + 16 * 0 ^ 2 + (3 * u) ^ 2) / 18 = u ^ 2 ∧
    (if 2 * u < |-u| then (9 : ℚ) else 0) + (if 2 * u < |u| then (9 : ℚ) else 0) = 0 ∧
    (if 2 * u < |-3 * u| then (1 : ℚ) else 0) + (if 2 * u < |(0 : ℚ)| then (16 : ℚ) else 0) +
      (if 2 * u < |3 * u| then (1 : ℚ) else 0) = 2

def Statement_scales : Prop :=
  ∀ x y a b B : ℚ, a ≠ 0 → 0 ≤ B →
    (a * x + b) - (a * y + b) = a * (x - y) ∧
    (|(a * x + b) - (a * y + b)| ≤ |a| * B ↔ |x - y| ≤ B) ∧
    (x ≠ y → ∃ c : ℚ, a * y + c = 0 ∧ a * x + c ≠ 0) ∧
    ∀ d : ℚ, d ≠ 0 →
      ((a * x + (d - a * y)) - (a * y + (d - a * y))) / (a * y + (d - a * y)) =
        a * (x - y) / d

def Statement_paired : Prop :=
  ∀ a b l h : ℚ, l ≤ h →
    ((∀ x : ℚ, l ≤ x → x ≤ h → (a - x) ^ 2 < (b - x) ^ 2) ↔
      (a < b ∧ 2 * h < a + b) ∨ (b < a ∧ a + b < 2 * l))

def Statement_separate : Prop :=
  ∀ s n : ℚ, 0 < s → 0 < n →
    (2 * s + 2 * s) / 2 < (0 + 5 * s) / 2 ∧
    ((n * 0 + 5 * s) / (n + 1) < (n * (2 * s) + 2 * s) / (n + 1) ↔ 3 < 2 * n) ∧
    (3 * 0 + 5 * s) / (3 + 1) < (3 * (2 * s) + 2 * s) / (3 + 1)

def Statement_consistent : Prop :=
  ∀ u e q x y z : ℚ, 0 < q → q < 1 → x = u + e → y = u + q * e → z = u + q ^ 2 * e →
    z - y = q * (y - x) ∧ u - z = q * (z - y) / (1 - q) ∧ u = (z - q * y) / (1 - q)

def Statement_order : Prop :=
  ∀ x y z q t : ℚ, y - x ≠ 0 → q = (z - y) / (y - x) → 0 < q → q < 1 →
    t = (z - q * y) / (1 - q) →
    q * (y - x) = z - y ∧ y - t = q * (x - t) ∧ z - t = q * (y - t) ∧
    t - z = (z - y) ^ 2 / ((y - x) - (z - y))

def Statement_misleading : Prop :=
  ∀ u c x y z T : ℚ, 0 < c → x = u + 16 * c → y = u + 4 * c → z = u + c →
    z < y ∧ y < x ∧ (z - y) / (y - x) = 1 / 4 ∧ (4 * z - y) / 3 = u ∧
    T + (z - T) / 4 - (z + (z - y) / 4) = 3 * (T - u) / 4 ∧
    T + (z - T) * (1 / 4) ^ (0 : ℕ) = z ∧
    ∀ n : ℕ, T + (z - T) * (1 / 4) ^ (n + 1) - T =
      (T + (z - T) * (1 / 4) ^ n - T) / 4

def Statement_contraction : Prop :=
  ∀ c f t q : ℚ, 0 ≤ q → q < 1 → |f - t| ≤ q * |c - t| →
    |f - t| ≤ q * |f - c| / (1 - q)

def Statement_fourlevel : Prop :=
  ∀ x y z w q : ℚ, y - x ≠ 0 → q = (z - y) / (y - x) → 0 < q → q < 1 →
    (z - y) / (q * (q - 1)) = (y - x) / (q - 1) ∧
    (y - q * x) / (1 - q) = (z - q * y) / (1 - q) ∧
    w - (z + q * (z - y)) = w - z - (z - y) ^ 2 / (y - x) ∧
    (w - (z + q * (z - y)) = 0 ↔ (w - z) * (y - x) = (z - y) ^ 2)

def Statement_refinement : Prop :=
  ∀ c f y s g : ℚ, s = f - c → g = |c - y| - |f - y| →
    |g| ≤ |s| ∧ |g - s| ≤ 2 * |s| ∧
    (c ≤ y → f ≤ y → g = s) ∧ (y ≤ c → y ≤ f → g = -s) ∧
    (c ≤ y → y ≤ f → g = 2 * y - c - f) ∧ (f ≤ y → y ≤ c → g = c + f - 2 * y)

end
end LeapLib.Source.uncertainty342
