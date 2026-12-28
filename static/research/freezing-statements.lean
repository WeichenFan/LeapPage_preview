import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Conditional one-phase planar growth. k is conductivity, H latent
   energy per volume, R area-specific external thermal resistance,
   a = kR, b = 2k/H and D the integral of the freezing temperature
   minus the cold-side temperature over time. B denotes bD.
   A supplied opposing heat flux is a separate extension. -/
namespace LeapLib.Source.freezing532
noncomputable section

def Statement_flux : Prop :=
  ∀ k x R q u v : ℚ, 0 < k → 0 ≤ x → 0 ≤ R → (0 < x ∨ 0 < R) →
    u = q*R → v = q*(x/k) →
    0 < R+x/k ∧ q = (u+v)/(R+x/k) ∧ q = k*(u+v)/(x+k*R) ∧
    (x = 0 → 0 < R ∧ v = 0)

def Statement_latent : Prop :=
  ∀ A H q v : ℚ, 0 < A → 0 < H → A*q = H*A*v →
    q = H*v ∧ v = q/H ∧ (0 < q ↔ 0 < v) ∧ (q = 0 ↔ v = 0)

def Statement_square : Prop :=
  ∀ x y a k H D : ℚ, 0 < k → 0 < H →
    (H*(y-x)*(x+y+2*a) = 2*k*D ↔ (y+a)^2 = (x+a)^2+2*k*D/H)

def Statement_unique : Prop :=
  ∀ x y z a B : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ a →
    (y+a)^2 = (x+a)^2+B → (z+a)^2 = (x+a)^2+B → y = z

def Statement_slope : Prop :=
  ∀ x y z a b D E : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ a → 0 < b →
    (y+a)^2 = (x+a)^2+b*D → (z+a)^2 = (x+a)^2+b*E →
    (D < E ↔ y < z)

def Statement_memory : Prop :=
  ∀ x y z a b d e t s : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ a → 0 < b →
    0 ≤ t → 0 ≤ s →
    (y+a)^2 = (x+a)^2+b*(d*t) → (z+a)^2 = (y+a)^2+b*(e*s) →
    (z+a)^2 = (x+a)^2+b*(d*t+e*s) ∧
    (0 < t+s → (z+a)^2 = (x+a)^2+b*((d*t+e*s)/(t+s))*(t+s))

def Statement_duration : Prop :=
  ∀ x y u v a B : ℚ, 0 ≤ x → x < y → 0 ≤ u → 0 ≤ v → 0 ≤ a → 0 < B →
    (u+a)^2 = (x+a)^2+B → (v+a)^2 = (y+a)^2+B →
    0 < v-y ∧ v-y < u-x

def Statement_scale : Prop :=
  ∀ x y b D n : ℚ, 0 ≤ x → 0 ≤ y → 0 < b → 0 ≤ D → 0 ≤ n →
    x^2 = b*D → y^2 = b*(n^2*D) → y = n*x

def Statement_finite : Prop :=
  ∀ x y z a B : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ a → 0 ≤ B →
    y^2 = x^2+B → (z+a)^2 = (x+a)^2+B →
    x ≤ z ∧ z ≤ y ∧ (0 < a → 0 < B → z < y)

def Statement_clock : Prop :=
  ∀ x y m a b D : ℚ, 0 ≤ x → 0 ≤ y → x ≤ m → 0 ≤ a → 0 < b →
    (y+a)^2 = (x+a)^2+b*D →
    0 ≤ (m-x)*(m+x+2*a)/b ∧ (m ≤ y ↔ (m-x)*(m+x+2*a)/b ≤ D)

def Statement_linear : Prop :=
  ∀ x y R k H D : ℚ, 0 ≤ x → 0 ≤ y → 0 < R → 0 < k → 0 < H → 0 ≤ D →
    H*(y-x)*(x+y+2*k*R) = 2*k*D →
    0 ≤ y-x ∧ y-x ≤ D/(H*R) ∧ (0 < D → y-x < D/(H*R))

def Statement_offset : Prop :=
  ∀ u v w b f c e t : ℚ, 0 < b → 0 < t →
    v = u+b*(f-c)*t → w = u+b*(f-(c+e))*t →
    w-v = -(b*e*t) ∧ (w < v ↔ 0 < e)

def Statement_intercept : Prop :=
  ∀ u v b r s : ℚ, 0 ≤ u → 0 ≤ v → 0 < b →
    ((∀ t : ℚ, r ≤ t → s ≤ t → u+b*(t-r) = v+b*(t-s)) ↔ u-b*r = v-b*s) ∧
    (∀ t : ℚ, 3 ≤ t → 1^2+1*(t-0) = 2^2+1*(t-3))

def Statement_stable : Prop :=
  ∀ x y a b D : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 < b →
    0 < x+y+2*a → (y+a)^2 = (x+a)^2+b*D →
    y-x = b*D/(x+y+2*a) ∧ (y = x ↔ D = 0)

def Statement_density : Prop :=
  ∀ r l s m k D a x y : ℚ, 0 < r → 0 < l → 0 < s → 0 < m → 0 < k → r*l = s*m →
    ((y+a)^2 = (x+a)^2+2*k*D/(r*l) ↔ (y+a)^2 = (x+a)^2+2*k*D/(s*m)) ∧
    ((900 : ℚ)*300000 = 1000*270000 ∧ (900 : ℚ) ≠ 1000 ∧ (300000 : ℚ) ≠ 270000)

def Statement_mobility : Prop :=
  ∀ k H j L D x y z : ℚ, 0 < k → 0 < H → 0 < j → 0 < L → k/H = j/L →
    0 ≤ x → 0 ≤ y → 0 ≤ z → y^2 = x^2+2*k*D/H → z^2 = x^2+2*j*D/L →
    y = z ∧ ((2 : ℚ)/300000000 = 3/450000000 ∧ (2 : ℚ) ≠ 3)

def Statement_inversion : Prop :=
  ∀ x y B : ℚ, 0 ≤ x → x < y →
    ((∃ a : ℚ, 0 ≤ a ∧ (y+a)^2 = (x+a)^2+B) ↔ y^2-x^2 ≤ B) ∧
    (∀ a : ℚ, (y+a)^2 = (x+a)^2+B → a = (B-(y^2-x^2))/(2*(y-x)))

def Statement_curvature : Prop :=
  ∀ x y z a B : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ a →
    (y+a)^2 = (x+a)^2+B → (z+a)^2 = (y+a)^2+B →
    (z+a)^2-2*(y+a)^2+(x+a)^2 = 0 ∧ x+z ≤ 2*y ∧
    (3+a)^2-2*(2+a)^2+(1+a)^2 = 2

def Statement_convection : Prop :=
  ∀ H v w d P : ℚ, 0 < H → 0 < w → 0 < P → H*v = d/P-w →
    (0 < v ↔ w*P < d) ∧ (v = 0 ↔ w*P = d) ∧ (v < 0 ↔ d < w*P)

def Statement_stall : Prop :=
  ∀ k R w d z : ℚ, 0 < k → 0 ≤ R → 0 < w → z = k*(d/w-R) →
    (0 < z ↔ w*R < d) ∧
    (∀ x : ℚ, 0 < x → (d/(R+x/k) = w ↔ x = z)) ∧
    (0 < z → d/(R+z/k) = w)

def Statement_tendency : Prop :=
  ∀ H v w k d a x z : ℚ, 0 < H → 0 < w → 0 < k → 0 ≤ a → 0 ≤ x →
    0 < x+a → 0 < z → H*v*(x+a) = k*d-w*(x+a) → k*d = w*(z+a) →
    (0 < v ↔ x < z) ∧ (v < 0 ↔ z < x) ∧ (v = 0 ↔ x = z) ∧
    (x-z)*v ≤ 0

def Statement_perturb : Prop :=
  ∀ x y e a : ℚ, 0 < e → e ≤ x → 0 ≤ a → x-e ≤ y → y ≤ x+e →
    (x-e+a)^2 ≤ (y+a)^2 ∧ (y+a)^2 ≤ (x+e+a)^2 ∧
    ((x+e+a)^2-(x+a)^2)-((x+a)^2-(x-e+a)^2) = 2*e^2 ∧
    ((3 : ℚ)-1+1)^2 = 9 ∧ ((3 : ℚ)+1)^2 = 16 ∧ ((3 : ℚ)+1+1)^2 = 25

def Statement_averaging : Prop :=
  ∀ x y a : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ a →
    ((x+a)^2+(y+a)^2)/2-((x+y)/2+a)^2 = (x-y)^2/4 ∧
    ((x+y)/2+a)^2 ≤ ((x+a)^2+(y+a)^2)/2 ∧
    (((x+y)/2+a)^2 = ((x+a)^2+(y+a)^2)/2 ↔ x = y)

def Statement_units : Prop :=
  ∀ x y a b D c : ℚ, 0 < c →
    ((c*y+c*a)^2 = (c*x+c*a)^2+(c^2*b)*D ↔ (y+a)^2 = (x+a)^2+b*D) ∧
    (∀ k R : ℚ, k/c*(c^2*R) = c*(k*R)) ∧
    ((1000 : ℚ)*(3/1000) = 3 ∧ (1000 : ℚ)^2*(9/1000000) = 9)

end
end LeapLib.Source.freezing532
