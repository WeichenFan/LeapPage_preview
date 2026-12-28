import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Harmonic amplitudes and mode scalings for a uniform beam.
   m is linear density, B is bending rigidity, q is spatial wavenumber.
   In the wave relations s and t denote squared angular frequencies.
   Derivative multipliers, a fixed mode and any geometric or statistical
   models are supplied hypotheses. All identities are over rationals. -/
namespace LeapLib.Source.flexure557
noncomputable section

def Statement_sign : Prop :=
  ∀ m B k q s A P a d : ℚ, a = -s*A → d = q^4*A →
    (m*a+B*d+k*A = -P ↔ (B*q^4+k-m*s)*A+P = 0) ∧
    (m*s ≠ B*q^4+k → (m*a+B*d+k*A = -P ↔ A = P/(m*s-(B*q^4+k)))) ∧
    (m*s = B*q^4+k → (m*a+B*d+k*A = -P ↔ P = 0))

def Statement_rotary : Prop :=
  ∀ m J q s B k : ℚ, 0 < m → 0 ≤ J →
    m ≤ m*(1+J*q^2) ∧ 0 < m*(1+J*q^2) ∧
    (m*(-s-J*(q^2*s))+B*q^4+k = 0 ↔ s = (B*q^4+k)/(m*(1+J*q^2))) ∧
    (m*(1+J*q^2) = m ↔ J = 0 ∨ q = 0)

def Statement_dispersion : Prop :=
  ∀ m B q s : ℚ, 0 < m → 0 < B →
    (m*(-s)+B*q^4 = 0 ↔ s = B*q^4/m) ∧
    0 ≤ B*q^4/m ∧ (0 < B*q^4/m ↔ q ≠ 0) ∧
    B*(2*q)^4/m = 16*(B*q^4/m)

def Statement_foundation : Prop :=
  ∀ m B q k s t : ℚ, 0 < m → 0 ≤ k →
    m*s = B*q^4 → m*t = B*q^4+k →
    t-s = k/m ∧ s ≤ t ∧ (t = s ↔ k = 0)

def Statement_free : Prop :=
  ∀ a b c d : ℚ,
    ((2*c = 0 ∧ 6*d = 0) ↔ (c = 0 ∧ d = 0)) ∧
    ((2*c = 0 ∧ 6*d = 0) ↔ (∀ x : ℚ, a+b*x+c*x^2+d*x^3 = a+b*x))

def Statement_clamped : Prop :=
  ∀ a b c d e : ℚ,
    (let y : ℚ → ℚ := fun x => a+b*x+c*x^2+d*x^3+e*x^4
     let v : ℚ → ℚ := fun x => b+2*c*x+3*d*x^2+4*e*x^3
     let w : ℚ → ℚ := fun x => 2*c+6*d*x+12*e*x^2
     ((y 0 = 0 ∧ v 0 = 0) ↔ (a = 0 ∧ b = 0)) ∧
     ((y 0 = 0 ∧ w 0 = 0) ↔ (a = 0 ∧ c = 0)) ∧
     (a = 0 → b = 0 → c ≠ 0 → y 0 = 0 ∧ v 0 = 0 ∧ w 0 ≠ 0) ∧
     (a = 0 → b ≠ 0 → c = 0 → y 0 = 0 ∧ v 0 ≠ 0 ∧ w 0 = 0))

def Statement_length : Prop :=
  ∀ m L a H s t : ℚ, 0 < m → 0 < L → 0 < a → 0 < H →
    m*L^4*s = H → m*(a*L)^4*t = H →
    0 < s ∧ 0 < t ∧ t = s/a^4 ∧ t/s = 1/a^4 ∧
    ((1 : ℚ)/2^4 = 1/16)

def Statement_mass : Prop :=
  ∀ m L H s t : ℚ, 0 < m → 0 < L → 0 < H →
    m*L^4*s = H → (2*m)*L^4*t = H →
    0 < s ∧ t = s/2 ∧ 0 < t ∧ t < s

def Statement_modulus : Prop :=
  ∀ A C E F s t : ℚ, 0 < A → 0 < C → 0 < E → 0 < F →
    A*s = E*C → A*t = F*C →
    0 < s ∧ 0 < t ∧ t/s = F/E ∧ (s < t ↔ E < F)

def Statement_moment : Prop :=
  ∀ b h a : ℚ, 0 < b → 0 < h → 0 < a →
    0 < b*h^3/12 ∧ (a*b)*(a*h)^3/12 = a^4*(b*h^3/12) ∧
    ((a*b)*(a*h)^3/12)/(b*h^3/12) = a^4 ∧
    (a*h)^2/12 = a^2*(h^2/12) ∧ 0 < (a*h)^2/12

def Statement_direction : Prop :=
  ∀ b h C s t : ℚ, 0 < b → 0 < h → 0 < C →
    s = C*(b*h^3/12) → t = C*(b^3*h/12) →
    0 < s ∧ 0 < t ∧ s/t = (h/b)^2 ∧ (s = t ↔ h = b)

def Statement_thermal : Prop :=
  ∀ a m M L E F C s t : ℚ, 0 < a → 0 < M → 0 < L → 0 < E → 0 < F → 0 < C →
    M*a = m → m*L^4*s = E*C → M*(a*L)^4*t = F*(a^4*C) →
    M*(a*L) = m*L ∧ 0 < s ∧ 0 < t ∧ t/s = (F/E)*a ∧
    (a = 1 → t/s = F/E)

def Statement_angular : Prop :=
  ∀ c f g : ℚ, 0 < c → 0 < f → 0 < g →
    (c*f)/(c*g) = f/g ∧ ((c*f)/(c*g))^2 = (f/g)^2 ∧
    (c*f)^2/(c*g)^2 = f^2/g^2 ∧ 0 < f/g

def Statement_inverse : Prop :=
  ∀ a R S : ℚ, 0 < a →
    (S = R*a ↔ R = S/a) ∧ (0 < S → 0 < S/a) ∧
    ((1 : ℚ)*0 = 2*0 ∧ (1 : ℚ) ≠ 2) ∧
    (∀ K p q u v E F : ℚ, 0 < K → 0 < p → 0 < q → 0 < u → 0 < v →
       E = K*p*u → F*a = K*q*v →
       q/p = (F/E)*a*(u/v) ∧ (q/p = (F/E)*a ↔ u = v))

def Statement_ambiguity : Prop :=
  ∀ S a b : ℚ, 0 < S → 0 < a → 0 < b → a ≠ b →
    0 < S/a ∧ 0 < S/b ∧ S/a ≠ S/b ∧ (S/a)*a = S ∧ (S/b)*b = S ∧
    ((9 : ℚ)/10*1 = (3/4)*(6/5) ∧ (9 : ℚ)/10 ≠ 3/4)

def Statement_bounds : Prop :=
  ∀ l h a b R d : ℚ, 0 ≤ l → l ≤ R → R ≤ h → 0 < a → a ≤ d → d ≤ b →
    0 ≤ l*a ∧ l*a ≤ R*d ∧ R*d ≤ h*b ∧
    (R = l → d = a → R*d = l*a) ∧ (R = h → d = b → R*d = h*b) ∧
    (l*a = h*b ↔ l = h ∧ (l = 0 ∨ a = b))

def Statement_cooling : Prop :=
  ∀ f g a R : ℚ, 0 < f → 0 < g → 0 < a → f^2 = R*a*g^2 →
    (f < g ↔ R < 1/a) ∧ (f = g ↔ R = 1/a) ∧ (g < f ↔ 1/a < R)

def Statement_firstorder : Prop :=
  ∀ x y : ℚ, 0 ≤ y → y^2 = 1+x →
    -1 ≤ x ∧ 1+x/2-y = (y-1)^2/2 ∧
    1+x/2-y = x^2/(2*(y+1)^2) ∧
    y ≤ 1+x/2 ∧ (y = 1+x/2 ↔ x = 0)

def Statement_error : Prop :=
  ∀ f g : ℚ, 0 ≤ f → 0 ≤ g →
    f^2-g^2 = (f-g)*(f+g) ∧
    (0 < f+g → f-g = (f^2-g^2)/(f+g) ∧ |f-g| = |f^2-g^2| / (f+g)) ∧
    (f+g = 0 ↔ f = 0 ∧ g = 0) ∧ (f+g = 0 → |f-g| = 0)

def Statement_estimate : Prop :=
  ∀ f g d : ℚ, 0 ≤ f → 0 < g → 0 ≤ d → d ≤ 1 →
    (|(f-g)/g| ≤ d ↔ (1-d)^2 ≤ (f/g)^2 ∧ (f/g)^2 ≤ (1+d)^2) ∧
    (|(1 : ℚ)/2-1| ≤ 2 ∧ ((1 : ℚ)/2)^2 < (1-2)^2)

def Statement_anchored : Prop :=
  ∀ h S m : ℚ,
    (h ≠ 0 → (1+m*h = S ↔ m = (S-1)/h) ∧
             (∀ n : ℚ, 1+m*h = S → 1+n*h = S → m = n)) ∧
    (h = 0 → (1+m*h = S ↔ S = 1)) ∧
    (0 < 1+m*h ↔ -1 < m*h) ∧
    (0 < h → (0 < 1+m*h ↔ -1/h < m)) ∧
    (h < 0 → (0 < 1+m*h ↔ m < -1/h))

def Statement_residual : Prop :=
  ∀ f g d : ℚ, 0 < g → 0 < g+d →
    (f+d)/(g+d)-f/g = d*(g-f)/(g*(g+d)) ∧
    ((f+d)/(g+d) = f/g ↔ d = 0 ∨ f = g) ∧
    (0 < d → f < g → f/g < (f+d)/(g+d))

def Statement_normal : Prop :=
  ∀ h k A B : ℚ,
    (let D := h^2+k^2
     let m := (h*(A-1)+k*(B-1))/D
     let J : ℚ → ℚ := fun s => (1+s*h-A)^2+(1+s*k-B)^2
     (D = 0 ↔ h = 0 ∧ k = 0) ∧
     (0 < D → (∀ s : ℚ, J s-J m = D*(s-m)^2 ∧ J m ≤ J s ∧ (J s = J m ↔ s = m))) ∧
     (D = 0 → ∀ s t : ℚ, J s = J t))

def Statement_transfer : Prop :=
  ∀ A B z : ℚ, 0 < A → 0 < B → A ≠ B →
    0 < |A-B| / 2 ∧
    |A-B| / 2 ≤ (|z-A| + |z-B|)/2 ∧
    (|A-B| / 2 ≤ |z-A| ∨ |A-B| / 2 ≤ |z-B|) ∧
    |((A+B)/2)-A| = |A-B| / 2 ∧ |((A+B)/2)-B| = |A-B| / 2 ∧
    0 < (A+B)/2 ∧
    ((z-A)^2+(z-B)^2)/2 = (z-(A+B)/2)^2+(A-B)^2/4

end
end LeapLib.Source.flexure557
