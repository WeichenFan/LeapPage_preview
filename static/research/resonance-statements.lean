import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Rational balances for one passive linear oscillator. Time derivatives,
   sinusoidal decomposition, logarithms and period averages are inputs.
   P,Q multiply sine and cosine respectively for a sine drive. The peak
   comparisons use squared angular frequency and fixed force amplitude. -/
namespace LeapLib.Source.resonance434
noncomputable section

def Statement_work : Prop :=
  ∀ m b k x v a f : ℚ, 0 < m → 0 ≤ b → 0 < k → m*a+b*v+k*x = f →
    m*v*a+k*x*v = f*v-b*v^2 ∧ m*v*a+k*x*v ≤ f*v ∧
    (f*v < 0 → m*v*a+k*x*v < 0) ∧ (0 < b → v ≠ 0 → m*v*a+k*x*v < f*v)

def Statement_loss : Prop :=
  ∀ m b k h x v X V z w f E : ℚ, 0 < m → 0 ≤ b → 0 < k → 0 < h →
    2*z = x+X → 2*w = v+V → X-x = h*w → m*(V-v) = h*(f-b*w-k*z) →
    E = (m*(V^2-v^2)+k*(X^2-x^2))/2 →
    E = h*(f*w-b*w^2) ∧ E ≤ h*f*w ∧ (f = 0 → E ≤ 0) ∧
    (w ≠ 0 → f = E/(h*w)+b*w)

def Statement_stepbias : Prop :=
  ∀ m b k h x v X V E : ℚ, 0 < m → 0 ≤ b → 0 < k → 0 < h →
    X = x+h*v → m*(V-v) = -h*(k*x+b*v) →
    E = (m*(V^2-v^2)+k*(X^2-x^2))/2 →
    2*m*E = -2*m*h*b*v^2+h^2*((k*x+b*v)^2+m*k*v^2) ∧
    (b = 0 → 2*m*E = h^2*k*(k*x^2+m*v^2)) ∧
    (v = 0 → x ≠ 0 → 0 < E)

def Statement_modified : Prop :=
  ∀ k h x v X V J : ℚ, 0 < k → 0 < h → V = v-h*k*x → X = x+h*V →
    J = v^2+k*x^2-h*k*x*v →
    V^2+k*X^2-h*k*X*V = J ∧ 4*J = (2*v-h*k*x)^2+k*(4-h^2*k)*x^2 ∧
    (h^2*k < 4 → (x ≠ 0 ∨ v ≠ 0) → 0 < J)

def Statement_decay : Prop :=
  ∀ m b k a w X Y v : ℚ, 0 < m → 0 ≤ b → 0 < k → 0 < w →
    2*m*a = b → m*(w^2+a^2) = k → v = w*Y-a*X →
    m*(a^2-w^2)-b*a+k = 0 ∧ 2*m*a*w-b*w = 0 ∧
    (Y = 0 ↔ v = -a*X) ∧ b^2 < 4*m*k

def Statement_critical : Prop :=
  ∀ m b k u : ℚ, 0 < m → 0 < b → 0 < k →
    4*m*(m*u^2+b*u+k) = (2*m*u+b)^2+4*m*k-b^2 ∧
    ((m*u^2+b*u+k = 0 ∧ 2*m*u+b = 0) ↔ b^2 = 4*m*k ∧ u = -b/(2*m)) ∧
    (2*u^2+5*u+2 = 0 ↔ u = -2 ∨ u = -1/2)

def Statement_logdrop : Prop :=
  ∀ m b k a w T l q : ℚ, 0 < m → 0 ≤ b → 0 < k → 0 < w → 0 < T →
    2*m*a = b → m*(w^2+a^2) = k → l = a*T → q = w*T →
    b/m = 2*l/T ∧ k/m = (q^2+l^2)/T^2 ∧
    ∀ s : ℚ, 0 < s → (s*b)/(s*m) = b/m ∧ (s*k)/(s*m) = k/m

def Statement_forced : Prop :=
  ∀ A B F D P Q : ℚ, (A ≠ 0 ∨ B ≠ 0) → D = A^2+B^2 →
    P*D = A*F → Q*D = -B*F →
    0 < D ∧ A*P-B*Q = F ∧ B*P+A*Q = 0 ∧
    ∀ p q : ℚ, A*p-B*q = F → B*p+A*q = 0 → p = P ∧ q = Q

def Statement_norm : Prop :=
  ∀ A B F D P Q S : ℚ, D = A^2+B^2 → A*P-B*Q = F → B*P+A*Q = 0 → S = P^2+Q^2 →
    D*S = F^2 ∧ (D = 0 ↔ A = 0 ∧ B = 0) ∧ (D = 0 → F = 0) ∧
    (0 < D → S = F^2/D ∧ (S = 0 ↔ F = 0))

def Statement_phase : Prop :=
  ∀ m b k w F P Q : ℚ, 0 < m → 0 < b → 0 < w → 0 < F → k = m*w^2 →
    (k-m*w^2)*P-b*w*Q = F → b*w*P+(k-m*w^2)*Q = 0 →
    P = 0 ∧ Q = -F/(b*w) ∧ -w*Q = F/b ∧ 0 < -w*Q

def Statement_peak : Prop :=
  ∀ m b k p y : ℚ, 0 < m → 0 < b → 0 < k → 2*m^2*p = 2*m*k-b^2 →
    ((k-m*y)^2+b^2*y)-((k-m*p)^2+b^2*p) = m^2*(y-p)^2 ∧
    (0 < p ↔ b^2 < 2*m*k) ∧
    (0 < p → 0 < (k-m*p)^2+b^2*p ∧ (y ≠ p → (k-m*p)^2+b^2*p < (k-m*y)^2+b^2*y))

def Statement_edge : Prop :=
  ∀ m b k F y : ℚ, 0 < m → 0 < k → 0 < F → 0 < y → 2*m*k ≤ b^2 →
    ((k-m*y)^2+b^2*y)-k^2 = m^2*y^2+(b^2-2*m*k)*y ∧
    k^2 < (k-m*y)^2+b^2*y ∧ F^2/((k-m*y)^2+b^2*y) < F^2/k^2

def Statement_conflict : Prop :=
  ∀ w X Y : ℚ, w = 9/10 → X*((1-w^2)^2+(1/2)^2*w^2) = 1 →
    Y*((1-1^2)^2+(1/2)^2*1^2) = 1 →
    X = 5000/1193 ∧ Y = 4 ∧ Y < X ∧ w^2*X = 4050/1193 ∧ w^2*X < Y

def Statement_ranking : Prop :=
  ∀ m b k n d p : ℚ, 0 < m → 0 < b → 0 < k → m*n = k →
    4*m^2*d = 4*m*k-b^2 → 2*m^2*p = 2*m*k-b^2 →
    p < d ∧ d < n ∧ d-p = n-d ∧
    (0 < p ↔ b^2 < 2*m*k) ∧ (0 < d ↔ b^2 < 4*m*k)

def Statement_power : Prop :=
  ∀ m b k F y D S P : ℚ, 0 < m → 0 < b → 0 < k → 0 < F → 0 < y →
    D = (k-m*y)^2+b^2*y → S*D = F^2 → 2*P = b*y*S →
    P = b*y*F^2/(2*D) ∧ P ≤ F^2/(2*b) ∧ (P = F^2/(2*b) ↔ m*y = k)

def Statement_width : Prop :=
  ∀ m b k p q : ℚ, 0 < m → 0 < b → 0 < k → 0 < p → 0 < q →
    k-m*p^2 = b*p → m*q^2-k = b*q →
    (k-m*p^2)^2+b^2*p^2 = 2*b^2*p^2 ∧
    (k-m*q^2)^2+b^2*q^2 = 2*b^2*q^2 ∧
    p < q ∧ p*q = k/m ∧ q-p = b/m

def Statement_displacement : Prop :=
  ∀ z s M : ℚ, 0 < z → z < 1/2 → s = 1-2*z → M*((1-s)^2+4*z*s) = 1 →
    M = 1/(4*z*(1-z)) ∧ M-1 = (1-2*z)^2/(4*z*(1-z)) ∧ 1 < M

def Statement_inverse : Prop :=
  ∀ m k b w F P Q S : ℚ, 0 < m → 0 < w → 0 < F → 0 < S →
    (k-m*w^2)*P-b*w*Q = F → b*w*P+(k-m*w^2)*Q = 0 → S = P^2+Q^2 →
    k-m*w^2 = F*P/S ∧ b = -F*Q/(w*S) ∧ k = m*w^2+F*P/S ∧ (0 < b ↔ Q < 0)

def Statement_pair : Prop :=
  ∀ m k y z A B e f : ℚ, 0 < y → y < z → A = k-m*y → B = k-m*z →
    m = (A-B)/(z-y) ∧ k = (z*A-y*B)/(z-y) ∧
    ((A+e)-(B+f))/(z-y)-m = (e-f)/(z-y) ∧
    (e-f)/((z-y)/2) = 2*((e-f)/(z-y))

def Statement_sample : Prop :=
  ∀ m b k F p y z A B X Y : ℚ, 0 < m → 0 < F → 0 < y → y < z →
    2*m^2*p = 2*m*k-b^2 → A = (k-m*y)^2+b^2*y → B = (k-m*z)^2+b^2*z →
    0 < A → 0 < B → X*A = F^2 → Y*B = F^2 →
    X-Y = F^2*m^2*(z-y)*(y+z-2*p)/(A*B) ∧ (Y < X ↔ 2*p < y+z)

def Statement_scaling : Prop :=
  ∀ m b k F w x v a s D : ℚ, 0 < s → 0 < D → D = (k-m*w^2)^2+b^2*w^2 →
    ((s*m)*a+(s*b)*v+(s*k)*x = s*F ↔ m*a+b*v+k*x = F) ∧
    (s*F)^2/(((s*k)-(s*m)*w^2)^2+(s*b)^2*w^2) = F^2/D ∧
    ((s*m)*v^2+(s*k)*x^2)/2 = s*((m*v^2+k*x^2)/2)

def Statement_units : Prop :=
  ∀ q f w : ℚ, 0 < f → 628/100 ≤ q → q ≤ 629/100 → w = q*f →
    w^2 = q^2*f^2 ∧ 39*f^2 < w^2 ∧ w^2 < 40*f^2

def Statement_nopeak : Prop :=
  ∀ m k b d p : ℚ, 0 < m → 0 < k → 0 ≤ b → 2*m*k ≤ b^2 → b^2 < 4*m*k →
    4*m^2*d = 4*m*k-b^2 → 2*m^2*p = 2*m*k-b^2 →
    0 < d ∧ p ≤ 0 ∧ (m = 1 → k = 1 → b = 3/2 → d = 7/16 ∧ p = -1/8)

def Statement_tolerance : Prop :=
  ∀ l u K : ℚ, 0 ≤ l → l ≤ u → 0 < K →
    ((∀ b : ℚ, l ≤ b → b ≤ u → 0 < b ∧ b^2 < K) ↔ 0 < l ∧ u^2 < K) ∧
    ((∀ b : ℚ, l ≤ b → b ≤ u → ¬(0 < b ∧ b^2 < K)) ↔ u = 0 ∨ K ≤ l^2) ∧
    (0 < u → l^2 < K → (l = 0 ∨ K ≤ u^2) →
      ∃ a b : ℚ, l ≤ a ∧ a ≤ u ∧ 0 < a ∧ a^2 < K ∧
        l ≤ b ∧ b ≤ u ∧ ¬(0 < b ∧ b^2 < K))

end
end LeapLib.Source.resonance434
