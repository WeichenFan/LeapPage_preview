import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Scalar consequences of ideal thermal models. All quantities are numerical
   values in the units specified by the accompanying correspondence notes. -/
namespace LeapLib.Source.heat267
noncomputable section

def slabPower (k A d h l : ℝ) : ℝ := k * A * (h - l) / d

def affineLaw (a b t : ℝ) : ℝ := a + b * t

def affinePrimitive (a b t : ℝ) : ℝ := a * t + b * t ^ 2 / 2

def quadraticLaw (a b c t : ℝ) : ℝ := a + b * t + c * t ^ 2

def quadraticPrimitive (a b c t : ℝ) : ℝ :=
  affinePrimitive a b t + c * t ^ 3 / 3

/- Each pair gives the endpoints of one oriented temperature interval. -/
def midpointSum (k : ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => k ((p.1 + p.2) / 2) * (p.2 - p.1) + midpointSum k ps

/- Doubling area and misreading a numerical length in mm as metres. -/
def Statement_area : Prop :=
  ∀ k A d h l : ℝ, 0 < d →
    slabPower k (2 * A) d h l = 2 * slabPower k A d h l ∧
    slabPower k A (1000 * d) h l = slabPower k A d h l / 1000

/- G is conductance of the original slab. Each half has conductance 2G. -/
def Statement_equal : Prop :=
  ∀ G h l t : ℝ, 0 < G →
    (2 * G * (h - t) = 2 * G * (t - l) ↔ t = (h + l) / 2) ∧
    2 * G * (h - (h + l) / 2) = G * (h - l)

def Statement_series : Prop :=
  ∀ u v h l t : ℝ, 0 < u → 0 < v →
    (u * (h - t) = v * (t - l) ↔ t = (u * h + v * l) / (u + v))

/- Adding two independent paths and splitting one uniform cross-section. -/
def Statement_parallel : Prop :=
  ∀ u v k A B d h l : ℝ, 0 < d →
    u * (h - l) + v * (h - l) = (u + v) * (h - l) ∧
    slabPower k B d h l + slabPower k (A - B) d h l = slabPower k A d h l

def Statement_linear_k : Prop :=
  ∀ a b h l : ℝ,
    affinePrimitive a b h - affinePrimitive a b l =
      affineLaw a b ((h + l) / 2) * (h - l) ∧
    (h ≠ l → (affinePrimitive a b h - affinePrimitive a b l) / (h - l) =
      affineLaw a b ((h + l) / 2))

/- The signed difference is primitive-based power minus midpoint power. -/
def Statement_quadratic_k : Prop :=
  ∀ G a b c h l : ℝ,
    G * (quadraticPrimitive a b c h - quadraticPrimitive a b c l) -
      G * quadraticLaw a b c ((h + l) / 2) * (h - l) = G * c * (h - l) ^ 3 / 12

def Statement_segment : Prop :=
  ∀ (G : ℝ) (k : ℝ → ℝ) (xs ys : List (ℝ × ℝ)),
    G * midpointSum k (xs ++ ys) = G * midpointSum k xs + G * midpointSum k ys

/- Temperatures x, y, z delimit adjacent cells. u and v are supplied conductivities. -/
def Statement_bound : Prop :=
  ∀ G x y z lo hi u v : ℝ, 0 < G → 0 < x → x ≤ y → y ≤ z →
    lo ≤ u → u ≤ hi → lo ≤ v → v ≤ hi →
    G * (lo * (z - x)) ≤ G * (u * (y - x) + v * (z - y)) ∧
    G * (u * (y - x) + v * (z - y)) ≤ G * (hi * (z - x))

def Statement_enthalpy : Prop :=
  ∀ m a b x y z : ℝ, 0 < m →
    m * affineLaw a b ((x + y) / 2) * (y - x) +
      m * affineLaw a b ((y + z) / 2) * (z - y) =
      m * (affinePrimitive a b z - affinePrimitive a b x) ∧
    (z < x → 0 < affineLaw a b ((z + x) / 2) →
      m * (affinePrimitive a b z - affinePrimitive a b x) < 0)

/- u and v are total heat capacities here. -/
def Statement_calorimeter : Prop :=
  ∀ u v x y t : ℝ, 0 < u → 0 < v →
    (u * (t - x) + v * (t - y) = 0 ↔ t = (u * x + v * y) / (u + v))

def Statement_threshold : Prop :=
  ∀ m c q x y : ℝ, 0 < m → 0 < c →
    (y ≤ x + q / (m * c) ↔ m * c * (y - x) ≤ q)

/- Shift the right primitive by s, then split a change across the join j. -/
def Statement_branch : Prop :=
  ∀ a b c d x j z s : ℝ,
    (affinePrimitive a b j = affinePrimitive c d j + s ↔
      s = affinePrimitive a b j - affinePrimitive c d j) ∧
    ((affinePrimitive c d z + (affinePrimitive a b j - affinePrimitive c d j)) -
      affinePrimitive a b x =
      (affinePrimitive a b j - affinePrimitive a b x) +
      (affinePrimitive c d z - affinePrimitive c d j))

/- x is measured from the reference temperature. The stored response is in ppm. -/
def Statement_expansion : Prop :=
  ∀ b c x : ℝ,
    ((b + c * x) / 1000000) * x = (b * x + c * x ^ 2) / 1000000 ∧
    ((b + 2 * c * x) / 1000000) * x - (b * x + c * x ^ 2) / 1000000 =
      c * x ^ 2 / 1000000

def Statement_reference : Prop :=
  ∀ L M N e f : ℝ, 0 < L → 0 < M → M = L * (1 + e) → N = M * (1 + f) →
    N / L = (1 + e) * (1 + f) ∧ (N - L) / L - (e + f) = e * f

/- L in metres, r in ppm, the resulting length residual and tolerance in micrometres. -/
def Statement_residual : Prop :=
  ∀ L r τ : ℝ, 0 < L →
    L * (r / 1000000) * 1000000 = L * r ∧ (|L * r| ≤ τ ↔ |r| ≤ τ / L)

/- A reading shift e changes the residual from r to r − e. -/
def Statement_uncertainty : Prop :=
  ∀ r u τ : ℝ, 0 ≤ u → 0 ≤ τ → τ + u < |r| →
    ∀ e : ℝ, |e| ≤ u → τ < |r - e|

end
end LeapLib.Source.heat267
