import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Planar sliding. Forces are loads on the support. For a point (x,y)
   the local velocity is (u-y*w,v+x*w), with positive counterclockwise w.
   The centered ellipsoid is a separate model. Statistics at the end
   concern synthetic translation summaries and angle conventions. -/
namespace LeapLib.Source.sliding480
noncomputable section

def Statement_sign : Prop :=
  ∀ x y a b u v w f g : ℚ,
    f*(u-y*w)+g*(v+x*w) = f*u+g*v+(x*g-y*f)*w ∧
    f*(u-b*w)+g*(v+a*w)+((x-a)*g-(y-b)*f)*w = f*u+g*v+(x*g-y*f)*w

def Statement_disk : Prop :=
  ∀ c s u v x y : ℚ, 0 ≤ c → 0 ≤ s → u^2+v^2 = 1 → x^2+y^2 ≤ c^2 →
    s*(u*x+v*y) ≤ s*c ∧
    (s*(u*x+v*y) = s*c ↔ s = 0 ∨ x = c*u ∧ y = c*v)

def Statement_support : Prop :=
  ∀ x y X Y a b c d u v w P Q T : ℚ,
    a*(u-y*w)+b*(v+x*w) ≤ P → c*(u-Y*w)+d*(v+X*w) ≤ Q →
    T = (a+c)*u+(b+d)*v+(x*b-y*a+X*d-Y*c)*w →
    T ≤ P+Q ∧ (T = P+Q ↔ a*(u-y*w)+b*(v+x*w) = P ∧ c*(u-Y*w)+d*(v+X*w) = Q)

def Statement_rest : Prop :=
  ∀ a h M : ℚ, 0 < a → 0 ≤ h →
    (|M| ≤ 2*a*h ↔ ∃ f g : ℚ, f^2+g^2 ≤ h^2 ∧ M = a*g+(-a)*(-g))

def Statement_centroid : Prop :=
  ∀ m n a b x y p q T : ℚ, 0 < m → 0 < n → 0 ≤ a → 0 ≤ b → 0 < T →
    T = m*a+n*b → T*p = m*a*x+n*b*y → (m+n)*q = m*x+n*y →
    T*(m+n)*(p-q) = m*n*(a-b)*(x-y) ∧ (p = q ↔ a = b ∨ x = y) ∧
    T/(m+n)-b = m*(a-b)/(m+n)

def Statement_barbell : Prop :=
  ∀ a h x y F M v w : ℚ, 0 < a → 0 ≤ h → F = x+y → M = a*(x-y) →
    F*v+M*w = x*(v+a*w)+y*(v-a*w) ∧
    (|x| ≤ h ∧ |y| ≤ h ↔ a * |F| + |M| ≤ 2*a*h) ∧
    ((v+a*w)*(v-a*w) = 0 ↔ v = -a*w ∨ v = a*w)

def Statement_spin : Prop :=
  ∀ a b r u R : ℚ, 0 ≤ a → a < b → 3*r*(b^2-a^2) = 2*(b^3-a^3) →
    3*u*a^2 = 2*a^3 → R*b^2 = u*a^2+r*(b^2-a^2) →
    r-(a+b)/2 = (b-a)^2/(6*(a+b)) ∧ (a+b)/2 < r ∧ R = 2*b/3

def Statement_moment : Prop :=
  ∀ a b m n T U V : ℚ, 0 < a → a < b → 0 < m → 0 < n →
    T = 2*m*n → U = m*(n*a+n*a) → V = m*(n*b+n*b) →
    0 < T ∧ U/T = a ∧ V/T = b ∧ V-U = T*(b-a) ∧ U < V

def Statement_polarity : Prop :=
  ∀ x y z a b c D P : ℚ, a^2+b^2+c^2 ≤ 1 → 0 ≤ D →
    D^2 = x^2+y^2+z^2 → P = a*x+b*y+c*z →
    D^2-P^2 = D^2*(1-a^2-b^2-c^2)+(a*y-b*x)^2+(a*z-c*x)^2+(b*z-c*y)^2 ∧
    |P| ≤ D

def Statement_maximum : Prop :=
  ∀ x y z D a b c u v w P : ℚ, 0 < D → D^2 = x^2+y^2+z^2 →
    D*a = x → D*b = y → D*c = z → u^2+v^2+w^2 ≤ 1 → P = x*u+y*v+z*w →
    a^2+b^2+c^2 = 1 ∧ x*a+y*b+z*c = D ∧
    D*((u-a)^2+(v-b)^2+(w-c)^2) ≤ 2*(D-P) ∧ P ≤ D ∧
    (P = D ↔ u = a ∧ v = b ∧ w = c)

def Statement_normal : Prop :=
  ∀ A C F M u w D t : ℚ, 0 < A → 0 < C → F ≠ 0 → u ≠ 0 → 0 < D → 0 < t →
    D*F = A^2*u → D*M = C^2*w →
    w/u = A^2*M/(C^2*F) ∧ (t*A)^2*(t*M)/((t*C)^2*(t*F)) = w/u

def Statement_ratio : Prop :=
  ∀ A B x y u v X Y U V D E : ℚ, 0 < A → 0 < B →
    y*u ≠ 0 → Y*U ≠ 0 → 0 < D → 0 < E →
    D*x = A^2*u → D*y = B^2*v → E*X = A^2*U → E*Y = B^2*V →
    x*v/(y*u) = A^2/B^2 ∧ X*V/(Y*U) = A^2/B^2 ∧ (x*v)*(Y*U) = (X*V)*(y*u)

def Statement_elliptic : Prop :=
  ∀ A B D u v x y : ℚ, 0 < B → B < A → 0 < D → 0 < u → 0 < v →
    D*x = A^2*u → D*y = B^2*v →
    D*(u*y-v*x) = -u*v*(A-B)*(A+B) ∧ u*y-v*x < 0

def Statement_patch : Prop :=
  ∀ a b p q x y : ℚ, 0 < a → 0 < b → a ≠ b → x ≤ p → y ≤ q →
    x+y ≤ p+q ∧ (x+y = p+q ↔ x = p ∧ y = q) ∧
    8*(a^2+b^2)-4*(a+b)^2 = 4*(a-b)^2 ∧ 4*(a+b)^2 < 8*(a^2+b^2)

def Statement_damping : Prop :=
  ∀ a b c x y z u v w r s t : ℚ,
    x*u+y*v+z*w ≤ a*u+b*v+c*w → a*r+b*s+c*t ≤ x*r+y*s+z*t →
    0 ≤ (a-x)*(u-r)+(b-y)*(v-s)+(c-z)*(w-t) ∧
    ((a-x)*(u-r)+(b-y)*(v-s)+(c-z)*(w-t) = 0 ↔
      x*u+y*v+z*w = a*u+b*v+c*w ∧ a*r+b*s+c*t = x*r+y*s+z*t)

def Statement_witness : Prop :=
  ∀ a b t : ℚ, 0 < a → b ≠ 0 → a^2+b^2 = 1 → 1 < t →
    0 < (a-1)*(1-t) ∧ a*t ≤ t ∧ ¬(1 ≤ a ∧ a*t ≤ t)

def Statement_preload : Prop :=
  ∀ a b n m d k : ℚ, 0 ≤ a → a < b → 0 ≤ m → 0 < d → d ≤ n → 0 < k →
    0 ≤ n-d ∧ 0 ≤ m+d ∧ k*((n-d)+(m+d)) = k*(n+m) ∧
    k*(a*(n-d)+b*(m+d))-k*(a*n+b*m) = k*d*(b-a) ∧
    k*(a*n+b*m) < k*(a*(n-d)+b*(m+d))

def Statement_quadrature : Prop :=
  ∀ x y a b s t w h k : ℚ, 0 ≤ s → 0 ≤ t → 0 ≤ h → 0 ≤ k →
    s^2 = x^2+y^2 → t^2 = (x-b*w)^2+(y+a*w)^2 → a^2+b^2 ≤ h^2 →
    (t-s)^2 ≤ w^2*(a^2+b^2) ∧ |k*t-k*s| ≤ k*h * |w|

def Statement_offaxis : Prop :=
  ∀ a b x y d c : ℚ, 0 ≤ d → 0 ≤ c → a^2+b^2 = d^2 → x^2+y^2 ≤ c^2 →
    |a*y-b*x| ≤ d*c ∧
    ((a*y-b*x)^2 = (d*c)^2 ↔ d = 0 ∨ x^2+y^2 = c^2 ∧ a*x+b*y = 0)

def Statement_deviation : Prop :=
  ∀ a b c d x y P Q L : ℚ,
    P = (x-a)^2+(y-b)^2 → Q = (x-c)^2+(y-d)^2 → L = (a-c)^2+(b-d)^2 →
    L ≤ 4*max P Q ∧ (L = 4*max P Q ↔ 2*x = a+c ∧ 2*y = b+d)

def Statement_centering : Prop :=
  ∀ a b c d e f u v x y g h : ℚ,
    3*u = a+c+e → 3*v = b+d+f →
    3*g = (x-a)^2+(y-b)^2+(x-c)^2+(y-d)^2+(x-e)^2+(y-f)^2 →
    3*h = (u-a)^2+(v-b)^2+(u-c)^2+(v-d)^2+(u-e)^2+(v-f)^2 →
    g-h = (x-u)^2+(y-v)^2 ∧ h ≤ g ∧ (h = g ↔ x = u ∧ y = v)

def Statement_mixture : Prop :=
  ∀ a b p t : ℚ, 0 < a → a ≤ t → t < b → 0 < p → p < 1/3 → 2*p*b^2 = a^2 →
    p < 1-2*p ∧ (-a)/2+a/2 = p*(-b)+(1-2*p)*0+p*b ∧
    ((-a)^2+a^2)/2 = p*(-b)^2+p*b^2 ∧
    (if |a| ≤ t then (1 : ℚ) else 0)-(if |b| ≤ t then (1 : ℚ) else 1-2*p) = 2*p

def Statement_angle : Prop :=
  ∀ x y u v c s E F : ℚ, c^2+s^2 = 1 →
    E = (x-u)^2+(y-v)^2 → F = (c*x-s*y-u)^2+(s*x+c*y-v)^2 →
    (1-c)^2+s^2 = 2*(1-c) ∧
    ((c-1)*x-s*y)^2+(s*x+(c-1)*y)^2 = 2*(1-c)*(x^2+y^2) ∧
    (F-E)^2 ≤ 8*(1-c)*(x^2+y^2)*(u^2+v^2)

def Statement_interval : Prop :=
  ∀ a b x : ℚ, a ≤ x → x ≤ b →
    let l := if 0 ≤ a then a else if b ≤ 0 then b else 0
    let h := if a^2 ≤ b^2 then b else a
    a ≤ l ∧ l ≤ b ∧ a ≤ h ∧ h ≤ b ∧ l^2 ≤ x^2 ∧ x^2 ≤ h^2

end
end LeapLib.Source.sliding480
