import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Conditional identities for isotropic infinitesimal strain, positive tension.
   E, G, L and K stand for Young, shear, first Lamé and bulk moduli. n is
   Poisson's ratio. Tensor shear and engineering shear differ by a factor two.
   The final block treats affine fits to scalar values, without a temperature
   law or any assertion about the physical origin of the observations. -/
namespace LeapLib.Source.stiffness546
noncomputable section

def Statement_shear : Prop :=
  ∀ E n G : ℚ, 0 < E → -1 < n → n < 1/2 →
    (G = E/(2*(1+n)) ↔ E = 2*G*(1+n)) ∧
    0 < E/(2*(1+n)) ∧ 0 < 1-2*n ∧
    (∀ L : ℚ, 2*G+L*(1-2*n) = E → -2*G*n+L*(1-2*n) = 0 →
      G = E/(2*(1+n))) ∧
    ((10 : ℚ)/(2*(1+1/4)) = 4 ∧ (10 : ℚ)/(2*(1-1/4)) ≠ 4)

def Statement_poisson : Prop :=
  ∀ E G n : ℚ, 0 < E → 0 < G → E = 2*G*(1+n) →
    n = E/(2*G)-1 ∧ -1 < n ∧
    (n < 1/2 ↔ E < 3*G) ∧ (n = 1/2 ↔ E = 3*G)

def Statement_bound : Prop :=
  ∀ G l h n E : ℚ, 0 < G → -1 < l → l ≤ h → h < 1/2 → E = 2*G*(1+n) →
    ((l ≤ n ∧ n ≤ h) ↔ (2*G*(1+l) ≤ E ∧ E ≤ 2*G*(1+h))) ∧
    2*G*(1+h)-2*G*(1+l) = 2*G*(h-l) ∧
    (2*G*(1+l) = 2*G*(1+h) ↔ l = h) ∧
    0 < 2*G*(1+l) ∧ 2*G*(1+l) ≤ 2*G*(1+h) ∧ 2*G*(1+h) < 3*G

def Statement_ratio : Prop :=
  ∀ E F G H : ℚ, 0 < E → 0 < F → 0 < G → 0 < H →
    (E/(2*G)-1 = F/(2*H)-1 ↔ E/G = F/H) ∧
    (E/G = F/H ↔ E*H = F*G) ∧ 0 < E/G ∧ 0 < F/H

def Statement_lambda : Prop :=
  ∀ E n G L : ℚ, 0 < E → -1 < n → n < 1/2 →
    G = E/(2*(1+n)) → L = E*n/((1+n)*(1-2*n)) →
    L = 2*G*n/(1-2*n) ∧ (L < 0 ↔ n < 0) ∧
    ((-1 : ℚ) < -1/2 ∧ (-1 : ℚ)/2 < 1/2 ∧
     (6 : ℚ)*(-1/2)/((1-1/2)*(1-2*(-1/2))) = -3)

def Statement_bulk : Prop :=
  ∀ E n G L K : ℚ, 0 < E → n < 1/2 → E = 2*G*(1+n) →
    L*(1-2*n) = 2*G*n → K = L+2*G/3 →
    K = E/(3*(1-2*n)) ∧ 0 < K ∧ (3*K)*(1-2*n) = E

def Statement_hydro : Prop :=
  ∀ G L K x y z e p : ℚ, 0 < K → K = L+2*G/3 → x = e → y = e → z = e →
    -p = (2*G*x+2*G*y+2*G*z+3*L*(x+y+z))/3 →
    2*G*x+L*(x+y+z) = 3*K*e ∧ 2*G*y+L*(x+y+z) = 3*K*e ∧
    2*G*z+L*(x+y+z) = 3*K*e ∧ -p = K*(x+y+z) ∧ (0 < p ↔ e < 0)

def Statement_deviator : Prop :=
  ∀ G L x y z a b c : ℚ,
    a = 2*G*x+L*(x+y+z) → b = 2*G*y+L*(x+y+z) → c = 2*G*z+L*(x+y+z) →
    a-(a+b+c)/3 = 2*G*(x-(x+y+z)/3) ∧
    b-(a+b+c)/3 = 2*G*(y-(x+y+z)/3) ∧
    c-(a+b+c)/3 = 2*G*(z-(x+y+z)/3) ∧
    (y = -x → z = 0 → a = 2*G*x ∧ b = -a ∧ c = 0)

def Statement_axis : Prop :=
  ∀ E n G L x : ℚ, -1 < n → n < 1/2 →
    G = E/(2*(1+n)) → L = 2*G*n/(1-2*n) →
    2*G*x+L*(x-n*x-n*x) = E*x ∧
    2*G*(-n*x)+L*(x-n*x-n*x) = 0 ∧
    (x ≠ 0 → (E*x)/x = E ∧ -(-n*x)/x = n)

def Statement_constrained : Prop :=
  ∀ G n E L M x : ℚ, 0 < G → n < 1/2 → E = 2*G*(1+n) →
    L*(1-2*n) = 2*G*n → M = 2*G+L →
    2*G*x+L*(x+0+0) = M*x ∧ (M-E)*(1-2*n) = 4*G*n^2 ∧
    E ≤ M ∧ (M = E ↔ n = 0)

def Statement_engineering : Prop :=
  ∀ G e g t : ℚ, 0 < G → e ≠ 0 → g = 2*e → t = 2*G*e →
    g ≠ 0 ∧ t/g = G ∧ t/e = 2*G ∧ t/(2*g) = G/2 ∧ t/g < t/e

def Statement_sign : Prop :=
  ∀ G L x y z : ℚ,
    2*G*(-x)+L*(-x-y-z) = -(2*G*x+L*(x+y+z)) ∧
    2*G*(-y)+L*(-x-y-z) = -(2*G*y+L*(x+y+z)) ∧
    2*G*(-z)+L*(-x-y-z) = -(2*G*z+L*(x+y+z)) ∧
    (∀ r : ℚ, 2*G*(-r) = -(2*G*r)) ∧
    (2*G*(-x)+L*(-x-y-z))*(-x)/2 = (2*G*x+L*(x+y+z))*x/2

def Statement_energy : Prop :=
  ∀ E x t : ℚ, 0 < E → t = E*x →
    t*x/2 = E*x^2/2 ∧ t*x/2 = t^2/(2*E) ∧
    0 ≤ t*x/2 ∧ (0 < t*x/2 ↔ x ≠ 0)

def Statement_load : Prop :=
  ∀ E F t : ℚ, 0 < E → 0 < F →
    t/F-t/E = t*(E-F)/(F*E) ∧
    (0 < t → ((t/F-t/E < 0 ↔ E < F) ∧ (0 < t/F-t/E ↔ F < E))) ∧
    (t = 0 → t/F = t/E)

def Statement_displacement : Prop :=
  ∀ E F x : ℚ, x ≠ 0 →
    F*x-E*x = (F-E)*x ∧ |F*x-E*x| = |F-E| * |x| ∧
    (F*x = E*x ↔ F = E) ∧
    1000*(F*x-E*x) = (1000*F-1000*E)*x ∧
    ((1000 : ℚ)*(120/1000-100/1000) = 20)

def Statement_secant : Prop :=
  ∀ a b x y : ℚ, a ≠ b →
    (let m := (y-x)/(b-a)
     x+m*(a-a) = x ∧ x+m*(b-a) = y ∧
     (∀ k : ℚ, x+k*(b-a) = y → k = m) ∧
     (∀ t q : ℚ, q ≠ 0 → (x+m*(t-a)+q*(t-a)*(t-b) = x+m*(t-a) ↔ t = a ∨ t = b)))

def Statement_offset : Prop :=
  ∀ a b x y t m c : ℚ, a ≠ b →
    (let d : ℚ := 27315/100
     (b+d)-(a+d) ≠ 0 ∧
     (y-x)/((b+d)-(a+d)) = (y-x)/(b-a) ∧
     m*(t+d)+(c-m*d) = m*t+c ∧
     (m*(t+d)+c = m*t+c ↔ m = 0))

def Statement_mean : Prop :=
  ∀ a b c d e f t : ℚ,
    ((a*t+b)+(c*t+d)+(e*t+f))/3 = ((a+c+e)/3)*t+(b+d+f)/3 ∧
    (((1 : ℚ)/2+1/3+1/4)/3 ≠ 1/((2+3+4)/3))

def Statement_slope : Prop :=
  ∀ a b t x y d : ℚ, a < b → d ≠ 0 →
    (let w := (t-a)/(b-a)
     ((1-w)*x+w*(y+d))-((1-w)*x+w*y) = w*d ∧
     ((1-w)*(x+d)+w*y)-((1-w)*x+w*y) = (1-w)*d ∧
     (b < t → 1 < w ∧ |d| < |w*d|) ∧
     (t < a → 1 < 1-w ∧ |d| < |(1-w)*d|) ∧
     (((30 : ℚ)-10)/(20-10)*3 = 6))

def Statement_unknown : Prop :=
  ∀ a E m n : ℚ, 0 < E → m ≠ n →
    0 < E+m*(a-a) ∧ E+m*(a-a) = E+n*(a-a) ∧
    (∀ t : ℚ, E+m*(t-a) = E+n*(t-a) ↔ t = a) ∧
    ((100 : ℚ)-1/10*50 = 95 ∧ (100 : ℚ)-1/5*50 = 90)

def Statement_calibration : Prop :=
  ∀ a b x y u v p q : ℚ, a < b → |u-x| ≤ p → |v-y| ≤ q →
    |(v-u)/(b-a)-(y-x)/(b-a)| ≤ (p+q)/(b-a) ∧
    (u = x-p → v = y+q → (v-u)/(b-a)-(y-x)/(b-a) = (p+q)/(b-a)) ∧
    (u-x = v-y → (v-u)/(b-a) = (y-x)/(b-a))

def Statement_residual : Prop :=
  ∀ a h x y z : ℚ, 0 < h →
    x+((z-x)/(2*h))*((a+h)-a)-y = (z-2*y+x)/2 ∧
    ((x+z)/2 = y ↔ z-y = y-x) ∧
    (∀ m c : ℚ, x = m*a+c → y = m*(a+h)+c → z = m*(a+2*h)+c →
      z-2*y+x = 0)

def Statement_constant : Prop :=
  ∀ a t m c : ℚ,
    (m*a+c)-(m*t+c) = m*(a-t) ∧
    |(m*a+c)-(m*t+c)| = |m| * |a-t| ∧
    (m*a+c = m*t+c ↔ m = 0 ∨ a = t) ∧
    (m*a+c = c ↔ m = 0 ∨ a = 0)

def Statement_influence : Prop :=
  ∀ x y z d : ℚ,
    ((x+d)+y+z)/3-(x+y+z)/3 = d/3 ∧
    |((x+d)+y+z)/3-(x+y+z)/3| = |d| / 3 ∧
    (d ≠ 0 → |d| / 3 < |d|) ∧
    (∀ r : ℚ, (|(x+d)-x| ≤ r ∧ |y-y| ≤ r ∧ |z-z| ≤ r) ↔ |d| ≤ r) ∧
    ((x+d)+(y-d)+z)/3 = (x+y+z)/3

end
end LeapLib.Source.stiffness546
