import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Rational consequences of optical models. Angles to the normal enter
   through supplied projections. A formal sine above one is inadmissible.
   Incidence and exit media in the slab calculation are identical. -/
namespace LeapLib.Source.glass321
noncomputable section

def Statement_phase : Prop :=
  ∀ c l n h v : ℚ, 0 < c → 0 < l → l ≤ n → n ≤ h → n * v = c →
    v = c / n ∧ 0 < v ∧ c / h ≤ v ∧ v ≤ c / l

def Statement_bend : Prop :=
  ∀ a b s t : ℚ, 0 < a → 0 < b → 0 ≤ s → s ≤ 1 → b * t = a * s →
    t = a * s / b ∧ 0 ≤ t ∧ (t < 1 ↔ a * s < b) ∧
    (0 < s → a < b → t < s) ∧ (0 < s → b < a → s < t) ∧ (s = 0 → t = 0)

/- The three comparisons classify the candidate t even above threshold. -/
def Statement_critical : Prop :=
  ∀ a b s t : ℚ, 0 < a → 0 < b → 0 ≤ s → s ≤ 1 → t = a * s / b →
    (t < 1 ↔ s < b / a) ∧ (t = 1 ↔ s = b / a) ∧ (1 < t ↔ b / a < s) ∧
    (b < a → 0 < b / a ∧ b / a < 1) ∧
    (a ≤ b → t ≤ 1 ∧ (t = 1 ↔ a = b ∧ s = 1))

def Statement_reciprocal : Prop :=
  ∀ a b s t z : ℚ, 0 < a → 0 < b → 0 ≤ s → s < 1 → a * s < b →
    b * t = a * s → a * z = b * t →
    0 ≤ t ∧ t < 1 ∧ b * t < a ∧ z = s

def Statement_stack : Prop :=
  ∀ n a b s x y t : ℚ, 0 < n → 0 < a → 0 < b → 0 ≤ s → s < 1 →
    n * s < a → n * s < b → a * x = n * s → b * y = a * x → n * t = b * y →
    0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1 ∧ t = s

/- b is the shorter-wavelength index and c the longer-wavelength index. -/
def Statement_turn : Prop :=
  ∀ a b c s x y : ℚ, 0 < a → 0 < b → 0 < c → 0 ≤ s → s < 1 →
    a * s < b → a * s < c → b * x = a * s → c * y = a * s →
    y - x = a * s * (b - c) / (b * c) ∧ (0 < s → c < b → x < y) ∧ (s = 0 → y = x)

def Statement_indexband : Prop :=
  ∀ l a h u b w s t : ℚ, 0 < l → l ≤ a → a ≤ h → 0 < u → u ≤ b → b ≤ w →
    0 ≤ s → s < 1 → t = a * s / b →
    l * s / w ≤ t ∧ t ≤ h * s / u ∧
    (h * s < u → t < 1) ∧ (w < l * s → 1 < t)

/- S and T are readings. m is a strictly positive floor on T. -/
def Statement_estimate : Prop :=
  ∀ a b s t : ℚ, 0 < a → 0 < b → 0 ≤ s → s < 1 → 0 ≤ t → t < 1 → a * s = b * t →
    (t = 0 → s = 0 ∧ ∀ k : ℚ, 0 < k → a * s = k * t) ∧
    (0 < t → b / a = s / t ∧ ∀ S T u v m : ℚ, 0 < m → m ≤ T →
      |S - s| ≤ u → |T - t| ≤ v → |S / T - b / a| ≤ (t * u + s * v) / (m * t))

/- Fixed direction (s,c), slab depths d and d+e, transverse distances x and y. -/
def Statement_parallelpath : Prop :=
  ∀ s c d e x y : ℚ, 0 ≤ s → 0 < c → s ^ 2 + c ^ 2 = 1 → 0 < d → 0 < d + e →
    x * c = d * s → y * c = (d + e) * s →
    x = d * s / c ∧ y - x = e * s / c ∧ |y - x| * c = |e| * s ∧
    (c < s → e ≠ 0 → |e| < |y - x|)

def Statement_power : Prop :=
  ∀ I x y P : ℚ, 0 < I → |x| ≤ 1 → |y| ≤ 1 → P = I * x ^ 2 →
    0 ≤ P ∧ P ≤ I ∧ (P = I * y ^ 2 ↔ x = y ∨ x = -y)

/- q is a squared projection. The gains are g+e and g−e. -/
def Statement_analyzer : Prop :=
  ∀ I q x y g e X Y : ℚ, 0 ≤ I → 0 ≤ q → q ≤ 1 → |e| ≤ g →
    x = I * q → y = I * (1 - q) → X = (g + e) * x → Y = (g - e) * y →
    x + y = I ∧ x - y = I * (2 * q - 1) ∧ X + Y = g * I + e * (x - y) ∧
    X - Y = g * (x - y) + e * I ∧ |X + Y - g * I| ≤ |e| * I

/- I is already polarized by the first element. The outer axes are crossed. -/
def Statement_threefilters : Prop :=
  ∀ I x y M P Z : ℚ, 0 < I → x ^ 2 + y ^ 2 = 1 →
    M = I * x ^ 2 → P = M * y ^ 2 → Z = I * 0 ^ 2 →
    Z = 0 ∧ P = I * x ^ 2 * (1 - x ^ 2) ∧ P ≤ I / 4 ∧
    (x = 3 / 5 → y = 4 / 5 → P = 144 / 625 * I ∧ Z < P)

/- S,C and T,U are squared sines and cosines. Squaring the positive
   Brewster tangent avoids requiring irrational projections in ℚ. -/
def Statement_brewster : Prop :=
  ∀ a b S C T U : ℚ, 0 < a → 0 < b → S + C = 1 →
    a ^ 2 * S = b ^ 2 * C → T = C → U = S →
    S = b ^ 2 / (a ^ 2 + b ^ 2) ∧ C = a ^ 2 / (a ^ 2 + b ^ 2) ∧
    T = a ^ 2 / (a ^ 2 + b ^ 2) ∧ U = b ^ 2 / (a ^ 2 + b ^ 2) ∧
    S - 1 / 2 = (b ^ 2 - a ^ 2) / (2 * (a ^ 2 + b ^ 2)) ∧
    (a = b → S = 1 / 2 ∧ C = 1 / 2 ∧ T = 1 / 2 ∧ U = 1 / 2)

/- D is the sodium D-line index, F and C are hydrogen-line indices. -/
def Statement_abbe : Prop :=
  ∀ D F C z : ℚ, 1 < D → 0 < F → 0 < C →
    (C < F → 0 < (D - 1) / (F - C) ∧
      (D - 1) / ((F + z) - (C + z)) = (D - 1) / (F - C) ∧
      (D + z - 1) / ((F + z) - (C + z)) = (D - 1) / (F - C) + z / (F - C)) ∧
    (F < C → (D - 1) / (F - C) < 0) ∧ (F = C → ∀ v : ℚ, v * (F - C) ≠ D - 1)

/- u and w are numerical wavelengths in µm and nm. The inverse-square
   illustration is deliberately separate from any fitted glass formula. -/
def Statement_calibration : Prop :=
  ∀ A B u w n m : ℚ, 0 < B → 0 < u → w = 1000 * u →
    n = A + B / u ^ 2 → m = A + B / w ^ 2 →
    n = A + (1000000 * B) / w ^ 2 ∧ n - A = 1000000 * (m - A) ∧ m < n

/- x,y are printed centers. Halfway values are included as a compatibility
   convention. The existential witnesses lie strictly inside the first cell. -/
def Statement_printed : Prop :=
  ∀ x y h k p q : ℚ, 0 < h → 0 < k →
    (|p - x| ≤ h / 2 ↔ x - h / 2 ≤ p ∧ p ≤ x + h / 2) ∧
    (|p - x| ≤ h / 2 → |q - y| ≤ k / 2 → |p - q| ≤ |x - y| + (h + k) / 2) ∧
    (∃ u v : ℚ, u ≠ v ∧ |u - x| < h / 2 ∧ |v - x| < h / 2)

end
end LeapLib.Source.glass321
