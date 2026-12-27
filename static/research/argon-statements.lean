import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite consequences for a three-dimensional monatomic pair model.
   z = (σ/r)^6 and p = (r/σ)^6 are free power variables with p z = 1.
   Calculus, expectations, bin assignments and phase inputs are external.
   Counts use distinct unordered pairs unless explicitly corrected. -/
namespace LeapLib.Source.structure469
noncomputable section

def Statement_well : Prop :=
  ∀ e p z u : ℚ, 0 < e → 0 < p → p*z = 1 → u = 4*e*(z^2-z) →
    u+e = e*(2*z-1)^2 ∧ -e ≤ u ∧ (u = -e ↔ p = 2)

def Statement_radial : Prop :=
  ∀ e r z u F : ℚ, 0 < e → 0 < r → 0 < z → u = 4*e*(z^2-z) →
    r*F = 24*e*z*(2*z-1) →
    r*F = 12*u+24*e*z ∧ (0 < F ↔ 1/2 < z) ∧ (F = 0 ↔ z = 1/2) ∧ (F < 0 ↔ z < 1/2)

def Statement_curvature : Prop :=
  ∀ e r z K : ℚ, 0 < e → 0 < r → 0 < z → r^2*K = 24*e*(26*z^2-7*z) →
    (0 < K ↔ 7/26 < z) ∧ (K = 0 ↔ z = 7/26) ∧ (z = 1/2 → K = 72*e/r^2)

def Statement_lattice : Prop :=
  ∀ a d n : ℚ, 0 < a → 0 < d → 0 < n → n*a^3 = 4 → 2*d = a^2 →
    n^2*d^3 = 2 ∧ (2 < d^3 ↔ n < 1) ∧ (d^3 = 2 ↔ n = 1)

def Statement_reduced : Prop :=
  ∀ n s : ℚ, 0 < n → 0 < s →
    (n*10^30)*(s/10^10)^3 = n*s^3 ∧
    (n = 213/10000 → s = 681/200 → n*s^3 = 67269924333/80000000000 ∧ n*s^3 < 1)

def Statement_forces : Prop :=
  ∀ x y L i d k F : ℚ, 0 < L → d = x-y-i*L → F = k*d →
    x*F+y*(-F) = k*d^2+i*L*F ∧ (x*F+y*(-F) = k*d^2 ↔ i = 0 ∨ F = 0)

def Statement_cutoff : Prop :=
  ∀ r R u U F G E S f : ℚ, 0 < r → 0 < R → E = u-U → S = u-U+(r-R)*G → f = F-G →
    S-E = (R-r)*(f-F) ∧ r*F-r*f = r*G ∧
    (r = R → u = U → F = G → E = 0 ∧ S = 0 ∧ f = 0 ∧ (F = 0 ↔ G = 0))

def Statement_tail : Prop :=
  ∀ A s x y T : ℚ, 0 < A → 0 < s → s ≤ 1 → 9*x = A*s^3 → 3*y = A*s → T = x-y →
    T = A*s*(s^2-3)/9 ∧ -A*s/3 < T ∧ T ≤ -2*A*s/9 ∧ T < 0

def Statement_pressure : Prop :=
  ∀ V e K A B R U P : ℚ, 0 < V → 0 < e → 0 ≤ K →
    R = 24*e*(2*A-B) → U = 4*e*(A-B) → 3*V*P = 2*K+R →
    P-2*K/(3*V) = 8*e*(2*A-B)/V ∧ 3*V*P = 2*K+12*U+24*e*B ∧
    (2*K < 3*V*P ↔ B < 2*A)

def Statement_images : Prop :=
  ∀ x L i j a b : ℚ, 0 < L → a = x-i*L → b = x-j*L →
    (i = j ∨ i+1 ≤ j ∨ j+1 ≤ i) → -L/2 ≤ a → a < L/2 → -L/2 ≤ b → b < L/2 →
    i = j ∧ a = b ∧ (a = -L/2 → x-(i-1)*L = L/2)

def Statement_radius : Prop :=
  ∀ a b D M : ℚ, 0 ≤ a → a < b → D = (b^3-a^3)/3 → M = (b-a)*((a+b)/2)^2 →
    D-M = (b-a)^3/12 ∧ 0 < D-M ∧ D-M ≤ D/4 ∧ (D-M = D/4 ↔ a = 0)

def Statement_uniform : Prop :=
  ∀ V D F N C : ℚ, 0 < V → 0 < D → 0 < F → 1 < N → 2*V*C = F*N*(N-1)*D →
    2*V*C/(F*N*(N-1)*D) = 1 ∧ 1-2*V*C/(F*N^2*D) = 1/N ∧ 0 < 1/N

def Statement_diagonal : Prop :=
  ∀ V D F N C O : ℚ, 0 < V → 0 < D → 0 < F → 1 < N → O = 2*C+F*N →
    V*O/(F*N*(N-1)*D)-2*V*C/(F*N*(N-1)*D) = V/((N-1)*D) ∧
    (C = 0 → 0 < V*O/(F*N*(N-1)*D) ∧ V*(O-2*F*N)/(F*N*(N-1)*D) < 0)

def Statement_merge : Prop :=
  ∀ a b k x y g h : ℚ, 0 < a → 0 < b → 0 < k → a*g = k*x → b*h = k*y →
    k*(x+y)/(a+b) = (a*g+b*h)/(a+b) ∧
    (k*(x+y)/(a+b) = (g+h)/2 ↔ a = b ∨ g = h)

def Statement_degree : Prop :=
  ∀ V D F N C g S : ℚ, 0 < V → 0 < D → 0 < F → 1 < N →
    F*N*(N-1)*D*g = 2*V*C → S = 2*C →
    (N-1)*D*g/V = S/(F*N) ∧ (N-1)*D*g/V = 2*C/(F*N) ∧
    (C = 0 ↔ g = 0)

def Statement_mixture : Prop :=
  ∀ m n A B C x y z g l u : ℚ, 1 < m → 1 < n →
    A = m*(m-1)*x → B = n*(n-1)*y → C = m*n*z →
    (m+n)*(m+n-1)*g = A+B+2*C →
    l ≤ x → x ≤ u → l ≤ y → y ≤ u → l ≤ z → z ≤ u →
    g = (m*(m-1)*x+n*(n-1)*y+2*m*n*z)/((m+n)*(m+n-1)) ∧ l ≤ g ∧ g ≤ u

def Statement_frames : Prop :=
  ∀ a b k x y g h p : ℚ, 0 < a → 0 < b → 0 < k →
    a*g = k*x → b*h = k*y → (a+b)*p = k*(x+y) →
    p = (a*g+b*h)/(a+b) ∧
    a*(g-p)^2+b*(h-p)^2 = a*b*(g-h)^2/(a+b)

def Statement_varying : Prop :=
  ∀ k V W x y : ℚ, 0 < k → 0 < V → 0 < W →
    k*(V*x+W*y)/2-k*((V+W)/2)*((x+y)/2) = k*(V-W)*(x-y)/4 ∧
    (k*(V*x+W*y)/2 = k*((V+W)/2)*((x+y)/2) ↔ V = W ∨ x = y)

def Statement_coordination : Prop :=
  ∀ a b r p q : ℚ, 0 ≤ a → a < b → 4*r*(b^3-a^3) = 3*(b^4-a^4) →
    r-(a+b)/2 = (a+b)*(b-a)^2/(4*(a^2+a*b+b^2)) ∧ (a+b)/2 < r ∧
    (p+q*r = p+q*((a+b)/2) ↔ q = 0)

def Statement_energy : Prop :=
  ∀ l h : ℚ, l ≤ h →
    ∀ es : List ℚ, (∀ e ∈ es, l ≤ e ∧ e ≤ h) →
      let E := List.foldr (fun (e s : ℚ) => e+s) 0 es
      let n := List.foldr (fun (_ : ℚ) (s : ℚ) => 1+s) 0 es
      n*l ≤ E ∧ E ≤ n*h ∧ |E-n*((l+h)/2)| ≤ n*(h-l)/2

def Statement_block : Prop :=
  ∀ a b c d w m v : ℚ, 0 ≤ w → 4*m = a+b+c+d →
    v = w+((a-m)^2+(b-m)^2+(c-m)^2+(d-m)^2)/4 →
    v = w+((a-b)^2+(c-d)^2)/8+(a+b-c-d)^2/16 ∧
    w ≤ v ∧ (v = w ↔ a = b ∧ b = c ∧ c = d)

def Statement_scatter : Prop :=
  ∀ X Y N C c s : ℚ, 0 ≤ N → X^2+Y^2 = N+2*C → X^2+Y^2 ≤ N^2 → c^2+s^2 = 1 →
    (X+c)^2+(Y+s)^2 = N+1+2*(C+X*c+Y*s) ∧
    0 ≤ (X+c)^2+(Y+s)^2 ∧ (X+c)^2+(Y+s)^2 ≤ (N+1)^2

def Statement_zero : Prop :=
  ∀ u v w C k : ℚ, 0 < u → u < v → 0 < w → 0 ≤ C → 0 < k →
    u-v < k*C ∧ w*max (u-v) 0-w*(u-v) = w*(v-u) ∧ 0 < w*(v-u)

def Statement_crystal : Prop :=
  ∀ x y z A : ℚ, x^2 = 1 → y^2 = 1 → z^2 = 1 → A = 1+x*y+x*z+y*z →
    A^2 = 4*A ∧ (A = 4 ↔ x = y ∧ y = z) ∧ (x ≠ y ∨ y ≠ z → A = 0) ∧
    0 ≤ A^2/16 ∧ A^2/16 ≤ 1

end
end LeapLib.Source.structure469
