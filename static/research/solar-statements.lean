import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Conditional photovoltaic I–V algebra. Terminal current is positive
   on delivery. Internal voltage u = v + R*i, light current L, shunt
   conductance G, diode current D u. E denotes irradiance. Monotonicity,
   differentiation, error bounds and peak selection are supplied premises.
   Rational witnesses do not model the exponential itself. -/
namespace LeapLib.Source.solar519
noncomputable section

def Statement_balance : Prop :=
  ∀ L d u G i : ℚ, 0 ≤ u → 0 ≤ G → i+d+G*u = L →
    i = L-d-G*u ∧ (L-d)-i = G*u ∧ i ≤ L-d ∧
    (i = L-d ↔ G = 0 ∨ u = 0)

def Statement_loss : Prop :=
  ∀ L d u G i v R : ℚ, 0 ≤ v → 0 ≤ i → 0 ≤ R → 0 ≤ d → 0 ≤ G →
    u = v+R*i → L = i+d+G*u →
    u*L = v*i+R*i^2+u*d+G*u^2 ∧ v*i ≤ u*L ∧
    (v*i = u*L ↔ R*i^2 = 0 ∧ u*d = 0 ∧ G*u^2 = 0)

def Statement_unique : Prop :=
  ∀ L v G R i j : ℚ, 0 ≤ v → 0 ≤ G → 0 ≤ R → 0 ≤ i → 0 ≤ j →
    ∀ D : ℚ → ℚ, (∀ a b : ℚ, 0 ≤ a → a ≤ b → D a ≤ D b) →
    i+D (v+R*i)+G*(v+R*i) = L → j+D (v+R*j)+G*(v+R*j) = L → i = j

def Statement_decline : Prop :=
  ∀ L v w G R i j : ℚ, 0 ≤ v → v < w → 0 ≤ G → 0 ≤ R → 0 ≤ i → 0 ≤ j →
    ∀ D : ℚ → ℚ, (∀ a b : ℚ, 0 ≤ a → a ≤ b → D a ≤ D b) →
    i+D (v+R*i)+G*(v+R*i) = L → j+D (w+R*j)+G*(w+R*j) = L →
    j ≤ i ∧ ((0 < G ∨ (∀ a b : ℚ, 0 ≤ a → a < b → D a < D b)) → j < i)

def Statement_leakage : Prop :=
  ∀ L v G H R i j : ℚ, 0 ≤ v → 0 ≤ G → G ≤ H → 0 ≤ R → 0 ≤ i → 0 ≤ j →
    ∀ D : ℚ → ℚ, (∀ a b : ℚ, 0 ≤ a → a ≤ b → D a ≤ D b) →
    i+D (v+R*i)+G*(v+R*i) = L → j+D (v+R*j)+H*(v+R*j) = L →
    j ≤ i ∧ (G < H → 0 < v+R*i → j < i)

def Statement_series : Prop :=
  ∀ L v G R S i j : ℚ, 0 ≤ v → 0 ≤ G → 0 ≤ R → R ≤ S → 0 ≤ i → 0 ≤ j →
    ∀ D : ℚ → ℚ, (∀ a b : ℚ, 0 ≤ a → a ≤ b → D a ≤ D b) →
    i+D (v+R*i)+G*(v+R*i) = L → j+D (v+S*j)+G*(v+S*j) = L →
    j ≤ i ∧ (i = 0 → j = 0) ∧ (R < S → 0 < G → 0 < i → j < i)

def Statement_short : Prop :=
  ∀ L i d R G : ℚ, 0 ≤ i → 0 ≤ d → 0 ≤ R → 0 ≤ G →
    i+d+G*(R*i) = L →
    i ≤ L/(1+G*R) ∧ L/(1+G*R) ≤ L ∧
    (i = L ↔ d = 0 ∧ G*(R*i) = 0)

def Statement_openload : Prop :=
  ∀ L v G : ℚ, 0 ≤ v → 0 ≤ G → ∀ D : ℚ → ℚ,
    (∀ R : ℚ, 0 ≤ R → (0+D (v+R*0)+G*(v+R*0) = L ↔ D v+G*v = L)) ∧
    (D v+G*v = L →
      0+D (v+0*0)+G*(v+0*0) = L ∧ 0+D (v+2*0)+G*(v+2*0) = L)

def Statement_fill : Prop :=
  ∀ v i a b : ℚ, 0 < a → 0 < b → 0 ≤ v → v ≤ a → 0 ≤ i → i ≤ b →
    0 ≤ v*i/(a*b) ∧ v*i/(a*b) ≤ 1 ∧
    (v*i/(a*b) = 0 ↔ v = 0 ∨ i = 0) ∧ (v*i/(a*b) = 1 ↔ v = a ∧ i = b)

def Statement_unit : Prop :=
  ∀ v i a b : ℚ, 0 < a → 0 < b →
    (v/1000)*(i/1000) = v*i/1000000 ∧
    ((v/1000)*(i/1000))/((a/1000)*(b/1000)) = v*i/(a*b)

def Statement_impedance : Prop :=
  ∀ v i a b c : ℚ, 0 < v → 0 < i → 0 < a → 0 < b → 0 < c →
    0 < v/i ∧ (∀ R : ℚ, R*i = v ↔ R = v/i) ∧
    v/(c*i) = (v/i)/c ∧ v*(c*i)/(a*(c*b)) = v*i/(a*b)

def Statement_matching : Prop :=
  ∀ A B m v : ℚ, 0 < A → 0 < B → 2*B*m = A →
    0 < m ∧ A-B*m = A/2 ∧ m/(A-B*m) = 1/B ∧
    m*(A-B*m)-v*(A-B*v) = B*(v-m)^2 ∧
    (v ≠ m → v*(A-B*v) < m*(A-B*m))

def Statement_stationary : Prop :=
  ∀ v i s : ℚ, 0 < v → 0 < i → i+v*s = 0 →
    s < 0 ∧ v/i = -1/s ∧
    (let J := fun x : ℚ => 2-x+3*(x-1)^2/2
     J 1+1*(-1) = 0 ∧ (5/4)*J (5/4) > 1*J 1)

def Statement_slope : Prop :=
  ∀ d G R s : ℚ, 0 < d → 0 ≤ G → 0 ≤ R → s = -(d+G)*(1+R*s) →
    s = -(d+G)/(1+R*(d+G)) ∧ s < 0 ∧ 1+R*s = 1/(1+R*(d+G)) ∧ 0 < 1+R*s

def Statement_tangent : Prop :=
  ∀ v i d G R s : ℚ, 0 < v → 0 < i → 0 < d → 0 ≤ G → 0 ≤ R →
    i+v*s = 0 → s = -(d+G)*(1+R*s) →
    v/i = R+1/(d+G) ∧
    ((2 : ℚ)+3*(-2/3) = 0 ∧ (-2 : ℚ)/3 = -(3/4+1/4)*(1+1/2*(-2/3)) ∧
      (3 : ℚ)/2 = 1/2+1/(3/4+1/4))

def Statement_efficiency : Prop :=
  ∀ E A a b P F : ℚ, 0 < E → 0 < A → 0 < a → 0 < b → 0 ≤ P →
    F = P/(a*b) →
    P/(E*A) = F*a*b/(E*A) ∧ 0 ≤ P/(E*A) ∧ (P/(E*A) ≤ 1 ↔ P ≤ E*A)

def Statement_normalise : Prop :=
  ∀ E H v i a b j c : ℚ, 0 < E → 0 < H → 0 < a → 0 < b → 0 ≤ v → 0 ≤ i →
    j = (H/E)*i → c = (H/E)*b →
    v*j = (H/E)*(v*i) ∧ v*j/H = v*i/E ∧ v*j/(a*c) = v*i/(a*b)

def Statement_thermal : Prop :=
  ∀ v i a b t : ℚ, a < 0 → 0 < b →
    (v+a*t)*(i+b*t) = v*i+(v*b+i*a)*t+a*b*t^2 ∧
    (t ≠ 0 → (v+a*t)*(i+b*t) < v*i+(v*b+i*a)*t)

def Statement_interpolate : Prop :=
  ∀ v w i j t : ℚ, v < w → j ≤ i → 0 ≤ t → t ≤ 1 →
    (let gap := ((1-t)*v+t*w)*((1-t)*i+t*j)-((1-t)*(v*i)+t*(w*j))
     gap = t*(1-t)*(w-v)*(i-j) ∧ 0 ≤ gap ∧ (0 < t → t < 1 → j < i → 0 < gap))

def Statement_sampling : Prop :=
  ∀ p q s x y L h : ℚ, 0 ≤ L → 0 ≤ h → q ≤ p → s ≤ q →
    |p-s| ≤ L * |x-y| → |x-y| ≤ h →
    0 ≤ p-q ∧ p-q ≤ L*h ∧
    (let P := fun v : ℚ => L*(h - |v-h|)
     P 0 = 0 ∧ P (2*h) = 0 ∧ P h = L*h ∧
     (∀ v : ℚ, 0 ≤ v → v ≤ 2*h → 0 ≤ P v ∧ P v ≤ P h ∧ (v ≤ h ∨ 2*h-v ≤ h)) ∧
     (∀ v w : ℚ, |P v-P w| ≤ L * |v-w|))

def Statement_tolerance : Prop :=
  ∀ v i x y a b : ℚ, 0 ≤ v → 0 ≤ i → |x| ≤ a → |y| ≤ b →
    |(v+x)*(i+y)-v*i| ≤ v*b+i*a+a*b ∧
    (v+a)*(i+b)-v*i = v*b+i*a+a*b

def Statement_ranking : Prop :=
  ∀ p q e f : ℚ, 0 ≤ e → 0 ≤ f →
    ((∀ u v : ℚ, |u-p| ≤ e → |v-q| ≤ f → v < u) ↔ e+f < p-q) ∧
    (p-q = e+f → p-e = q+f)

def Statement_spectrum : Prop :=
  ∀ a b : ℚ, 0 < a → a < b → b < 1 →
    (let I := fun w v : ℚ => (1-w)*(1-v)+w*(1-v^2)
     I a 0 = 1 ∧ I b 0 = 1 ∧ I a 1 = 0 ∧ I b 1 = 0 ∧
     (∀ v : ℚ, 0 < v → v < 1 →
       v*I b v-v*I a v = (b-a)*v^2*(1-v) ∧ v*I a v < v*I b v) ∧
     (∀ m p q : ℚ, 0 < m → m < 1 → p = m*I a m → m*I b m ≤ q → p < q))

def Statement_condition : Prop :=
  ∀ u w i j d e L G : ℚ, i+d+G*u = L → j+e+G*w = L →
    (u ≠ w → G = ((i+d)-(j+e))/(w-u) ∧ L = ((i+d)*w-(j+e)*u)/(w-u)) ∧
    (u = w → i+d = j+e ∧ (∀ H : ℚ, i+d+H*u = j+e+H*w))

end
end LeapLib.Source.solar519
