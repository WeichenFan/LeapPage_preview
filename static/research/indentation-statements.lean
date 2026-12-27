import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Rational checks for ideal, reversible normal contact. Use R for
   curvature radius, a for contact radius, d for approach, M for
   reduced modulus and F for force. A scaled peak pressure absorbs pi.
   Derivatives and radial integrals are supplied analytically.
   The last three statements concern separate post-test observations. -/
namespace LeapLib.Source.hertz459
noncomputable section

def Statement_effective : Prop :=
  ∀ E v M : ℚ, 0 < E → -1 < v → v < 1/2 → M*(1-v^2) = E →
    0 < M ∧ E ≤ M ∧ (0 ≤ v → M < 4*E/3) ∧ (v < -1/2 → 4*E/3 < M)

def Statement_scales : Prop :=
  ∀ R M d a F x y : ℚ, 0 < R → 0 < M → 0 ≤ d → 0 ≤ a →
    a^2 = R*d → 3*F = 4*M*a*d → x*R = d → y*(M*R^2) = F →
    0 ≤ x ∧ 0 ≤ y ∧ 9*y^2 = 16*x^3

def Statement_radius : Prop :=
  ∀ R M d a F : ℚ, 0 < R → 0 < M → 0 < F → 0 ≤ a →
    a^2 = R*d → 3*F = 4*M*a*d →
    3*F*R = 4*M*a^3 ∧ 0 < a ∧ (∀ b : ℚ, 0 ≤ b → 3*F*R = 4*M*b^3 → b = a)

def Statement_depth : Prop :=
  ∀ R M d a b F G p q : ℚ, 0 < R → 0 < M → 0 < d → 0 < a → 0 ≤ b →
    a^2 = R*d → b^2 = R*(4*d) →
    3*F = 4*M*a*d → 3*G = 4*M*b*(4*d) →
    2*a^2*p = 3*F → 2*b^2*q = 3*G →
    b = 2*a ∧ G = 8*F ∧ q = 2*p ∧ 4*F < G

def Statement_pressure : Prop :=
  ∀ A F p t : ℚ, 0 < A → 0 < F → 2*A*p = 3*F →
    0 ≤ t → t^2 = 1-(12/13)^2 →
    F/A = 2*p/3 ∧ 0 < p ∧ t = 5/13 ∧ t < 1/2

def Statement_ring : Prop :=
  ∀ x t : ℚ, 0 < x → x < 1 → 0 ≤ t → t^2 = 1-x^2 →
    0 < t^3 ∧ t^3 < 1-x^2 ∧
    (x = 3/5 → t^3 = 64/125 ∧ 1-x^2 = 16/25 ∧ 1/2 < t^3)

def Statement_limitload : Prop :=
  ∀ M N R p a F G : ℚ, 0 < M → M < N → 0 < R → 0 < p →
    2*M*a = R*p → 3*F*R = 4*M*a^3 → 6*N^2*G = R^2*p^3 →
    6*M^2*F = R^2*p^3 ∧ 0 < G ∧ G < F ∧ G/F = M^2/N^2

def Statement_stiffness : Prop :=
  ∀ M a d F t : ℚ, 0 < M → 0 < a → 0 < d →
    3*F = 4*M*a*d → 2*t*d = 3*F →
    t = 2*M*a ∧ 0 < F/d ∧ t/(F/d) = 3/2

def Statement_chord : Prop :=
  ∀ M a b k : ℚ, 0 < M → 0 ≤ a → a < b →
    3*k*(b^2-a^2) = 4*M*(b^3-a^3) →
    3*k*(a+b) = 4*M*(a^2+a*b+b^2) ∧ 2*M*a < k ∧ k < 2*M*b

def Statement_spring : Prop :=
  ∀ M R a b d t F G : ℚ, 0 < M → 0 < R → 0 ≤ a → 0 < b →
    a^2 = R*d → b^2 = R*t → 3*R*F = 4*M*a^3 → 3*R*G = 4*M*b^3 →
    3*R*(F-G-2*M*b*(d-t)) = 2*M*(a-b)^2*(2*a+b) ∧
    G+2*M*b*(d-t) ≤ F ∧ (G+2*M*b*(d-t) = F ↔ a = b)

def Statement_work : Prop :=
  ∀ F d u v : ℚ, 0 < F → 0 < d → 5*u = 2*F*d → 2*v = F*d →
    0 < u ∧ u < v ∧ u/v = 4/5 ∧ v-u = F*d/10

def Statement_release : Prop :=
  ∀ x y f g : ℚ,
    (f+g)*(y-x)/2 + (g+f)*(x-y)/2 = 0 ∧
    (∀ steps : List (ℚ × ℚ × ℚ × ℚ),
      List.foldr (fun (z : ℚ × ℚ × ℚ × ℚ) (w : ℚ) =>
        (z.2.2.1+z.2.2.2)*(z.2.1-z.1)/2 + w) 0 steps +
      List.foldr (fun (z : ℚ × ℚ × ℚ × ℚ) (w : ℚ) =>
        w + (z.2.2.2+z.2.2.1)*(z.1-z.2.1)/2) 0 steps = 0)

def Statement_impact : Prop :=
  ∀ K v w d D q : ℚ, 0 < K → 0 < v → 0 < d → 0 < D → 0 < q →
    K*d^5 = v^4 → K*D^5 = w^4 → w = q^5*v →
    D = q^4*d ∧ D/d = q^4

def Statement_radii : Prop :=
  ∀ R a h d : ℚ, 0 < R → 0 < h → h < R →
    a^2 = h*(2*R-h) → a^2 = R*d →
    h < d ∧ d < 2*h ∧ h-d/2 = h^2/(2*R) ∧
    d^2/(8*R) < h-d/2 ∧ h-d/2 < d^2/(2*R)

def Statement_pair : Prop :=
  ∀ M N P A : ℚ, 0 < M → 0 < N → 0 < A → P*(M+N) = M*N →
    P = M*N/(M+N) ∧ 0 < P ∧ P < M ∧ P < N ∧ A*P < A*N

def Statement_recover : Prop :=
  ∀ M N R S d F G : ℚ, 0 < M → 0 < N → 0 < R → 0 < S → 0 < d → 0 < F → 0 < G →
    9*F^2 = 16*M^2*R*d^3 → 9*G^2 = 16*N^2*S*d^3 →
    (F = G ↔ M^2*R = N^2*S) ∧
    (S = 4*R → N = M/2 → F = G) ∧
    (F = G → R*d = S*d → R = S ∧ M = N)

def Statement_offset : Prop :=
  ∀ d D M N : ℚ, 0 < d → 0 < D → 0 < M → 0 < N → N^2*D^3 = M^2*d^3 →
    (D < d → M < N) ∧ (d < D → N < M) ∧ (D = 4*d/9 → N = 27*M/8)

def Statement_interval : Prop :=
  ∀ R f F g b a c : ℚ, 0 < R → 0 < f → f ≤ F → F ≤ g → 0 < b → b ≤ a → a ≤ c →
    (3*f*R/4)/c^3 ≤ (3*F*R/4)/a^3 ∧ (3*F*R/4)/a^3 ≤ (3*g*R/4)/b^3

def Statement_mesh : Prop :=
  ∀ z t : ℚ, 0 < z → 0 ≤ t → t^2 = max (1-z) 0 →
    t < 1 ∧ (t = 0 ↔ 1 ≤ z) ∧
    (z ≤ 1 → (1-t)*(1+t) = z ∧ z/2 ≤ 1-t ∧ 1-t ≤ z) ∧
    (z = 8/9 → t = 1/3)

def Statement_penalty : Prop :=
  ∀ k H K e : ℚ, 0 < k → 0 < H → 0 < e → e < 1 → K*(k+H) = k*H →
    K = k*H/(k+H) ∧ 0 < K ∧ K < H ∧ (H-K)/H = H/(k+H) ∧
    ((H-K)/H < e ↔ H*(1-e) < k*e)

def Statement_compatibility : Prop :=
  ∀ k l a b x y F G : ℚ, 0 ≤ k → 0 ≤ l → x ≤ y →
    F = k*max (x-a) 0+l*max (x-b) 0 → G = k*max (y-a) 0+l*max (y-b) 0 →
    0 ≤ F ∧ F ≤ G ∧ 0 ≤ (F+G)*(y-x)/2 ∧ (y ≤ a → y ≤ b → F = 0 ∧ G = 0)

def Statement_residue : Prop :=
  ∀ z a b : ℚ, 0 ≤ a → 0 ≤ b →
    ((∃ e f : ℚ, |e| ≤ a ∧ |f| ≤ b ∧ z = e+f) ↔ |z| ≤ a+b) ∧
    (∀ h e f : ℚ, |e| ≤ a → |f| ≤ b → z = h+e+f → a+b < z → 0 < h)

def Statement_tilt : Prop :=
  ∀ A B C e r x y z : ℚ, 0 < r →
    x = A+B*(e+r)+C*(e+r)^2 → y = A+B*(e-r)+C*(e-r)^2 →
    z = A+B*e+C*e^2 →
    (x+y)/2-(A+C*r^2) = B*e+C*e^2 ∧
    (x+y)/2-z = C*r^2 ∧ (e = 0 → (x+y)/2 = A+C*r^2)

def Statement_replicates : Prop :=
  ∀ a b q : ℚ, a ≤ b →
    (b-a)/2 ≤ (|q-a| + |q-b|)/2 ∧
    ((|q-a| + |q-b|)/2 = (b-a)/2 ↔ a ≤ q ∧ q ≤ b)

end
end LeapLib.Source.hertz459
