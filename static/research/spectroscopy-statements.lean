import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- A sine strain drives a linear Maxwell spectrum in steady state.
   u and v denote storage and loss in the sine and cosine channels.
   x is angular frequency times relaxation time. A common denominator
   can be absorbed in a positive weight p. The ODE, harmonic integrals
   and instrument models are inputs to the rational statements. -/
namespace LeapLib.Source.spectroscopy442
noncomputable section

def Statement_balance : Prop :=
  ∀ k x a b : ℚ, 0 < k → 0 < x →
    (a = x*b ∧ x*a+b = k*x ↔
     a = k*x^2/(1+x^2) ∧ b = k*x/(1+x^2))

def Statement_elastic : Prop :=
  ∀ k x y : ℚ, 0 < k → 0 < x → x < y →
    k-k*x^2/(1+x^2) = k/(1+x^2) ∧
    0 < k/(1+y^2) ∧ k/(1+y^2) < k/(1+x^2)

def Statement_peak : Prop :=
  ∀ k x : ℚ, 0 < k → 0 < x →
    k*x/(1+x^2) ≤ k/2 ∧ (k*x/(1+x^2) = k/2 ↔ x = 1)

def Statement_symmetry : Prop :=
  ∀ k x y v w : ℚ, 0 < k → 0 < x → 0 < y →
    v*(1+x^2) = k*x → w*(1+y^2) = k*y →
    (v = w ↔ x = y ∨ x*y = 1) ∧ (x*y = 1 → x*v+y*w = k)

def Statement_arc : Prop :=
  ∀ e k x u v : ℚ, 0 ≤ e → 0 < k → 0 < x →
    u-e = x*v → v*(1+x^2) = k*x →
    0 < v ∧ (u-e-k/2)^2+v^2 = (k/2)^2

def Statement_spectrum : Prop :=
  ∀ p q x y k l a v : ℚ, 0 < p → 0 < q → 0 < x → 0 < y → x ≠ y →
    k = p*(1+x^2) → l = q*(1+y^2) →
    a = p*x^2+q*y^2 → v = p*x+q*y →
    (k+l)*a-a^2-v^2 = p*q*(x-y)^2 ∧ a^2+v^2 < (k+l)*a

def Statement_phasor : Prop :=
  ∀ e p x u v : ℚ, 0 ≤ e → 0 < p → 0 < x →
    u = e+p*x^2 → v = p*x →
    u^2+v^2 = e^2+(2*e+p*(1+x^2))*(u-e) ∧ e^2 < u^2+v^2

def Statement_angle : Prop :=
  ∀ e k x z : ℚ, 0 < e → 0 < k → 0 < x → 0 < z → (e+k)*z^2 = e →
    k*z*(e+(e+k)*x^2)-k*x*(e+(e+k)*z^2) = k*(e+k)*z*(x-z)^2 ∧
    (x ≠ z → k*x/(e+(e+k)*x^2) < k*z/(e+(e+k)*z^2))

def Statement_damping : Prop :=
  ∀ x y a b e u v : ℚ, 0 < x → x ≤ y → 0 < a → 0 < b → 0 ≤ e →
    u = e+x*a+y*b → v = a+b →
    1/y ≤ v/(u-e) ∧ v/(u-e) ≤ 1/x ∧
    0 < v/u ∧ v/u ≤ v/(u-e) ∧ (0 < e → v/u < v/(u-e))

def Statement_passivity : Prop :=
  ∀ k l x y t c v w : ℚ, 0 ≤ k → 0 ≤ l → 0 < x → 0 < y →
    v = k*x/(1+x^2) → w = l*y/(1+y^2) →
    0 ≤ v+w ∧ 0 ≤ t^2*(v+w) ∧ t^2*(v+w) = t^2*v+t^2*w ∧
    (c*t)^2*(v+w) = c^2*(t^2*(v+w))

def Statement_compliance : Prop :=
  ∀ u v d p q : ℚ, 0 ≤ v → d = u^2+v^2 → 0 < d →
    p = u/d → q = -v/d →
    u*p-v*q = 1 ∧ u*q+v*p = 0 ∧ q ≤ 0 ∧ (0 < v → q < 0)

def Statement_coupling : Prop :=
  ∀ x y p v w : ℚ, 0 < x → x < y → 0 < p →
    v = p*x*(1+y^2) → w = p*y*(1+x^2) →
    x*y*((y*w-x*v)^2+(w-v)^2) = (y-x)^2*v*w ∧
    x*y*(y*w-x*v)^2 ≤ (y-x)^2*v*w ∧
    (x*y*(y*w-x*v)^2 = (y-x)^2*v*w ↔ x*y = 1)

def Statement_inversion : Prop :=
  ∀ a v x k : ℚ, 0 < a → 0 < v →
    (a = x*v ∧ x*a+v = k*x ↔ x = a/v ∧ k = (a^2+v^2)/a)

def Statement_ambiguous : Prop :=
  ∀ h : ℚ, 0 < h →
    2*h*1^2/(1+1^2) = 2*h/3+(10*h/3)*(1/3)^2/(1+(1/3)^2) ∧
    2*h*1/(1+1^2) = (10*h/3)*(1/3)/(1+(1/3)^2) ∧
    2*h*2/(1+2^2) < (10*h/3)*(2/3)/(1+(2/3)^2)

def Statement_recover : Prop :=
  ∀ k t a b v w : ℚ, 0 < k → 0 < t → 0 < a → a < b → 0 < v → 0 < w →
    v*(1+(a*t)^2) = k*a*t → w*(1+(b*t)^2) = k*b*t →
    0 < b*w-a*v ∧ 0 < b*v-a*w ∧ t^2 = (b*v-a*w)/(a*b*(b*w-a*v))

def Statement_frequency : Prop :=
  ∀ x c p v w : ℚ, 0 < x → 1 < c → 0 < p →
    v = p*x*(1+(c*x)^2) → w = p*(c*x)*(1+x^2) →
    x*v < c*x*w ∧ w-v = p*x*(c-1)*(1-c*x^2) ∧
    (c*x^2 < 1 → v < w) ∧ (c*x^2 = 1 → v = w) ∧ (1 < c*x^2 → w < v)

def Statement_offset : Prop :=
  ∀ u v a d b r s t z : ℚ, 0 < a →
    r = b+a*v → s = b+a*u → t = b-a*v → z = b-a*u →
    ((d+a)-(d-a))/2 = a ∧ (r-t)/(2*a) = v ∧ (s-z)/(2*a) = u ∧
    r/a-v = b/a ∧ s/a-u = b/a

def Statement_phase : Prop :=
  ∀ u v c s : ℚ, c^2+s^2 = 1 →
    (u*c+v*s)^2+(-u*s+v*c)^2 = u^2+v^2 ∧
    (0 < v → 3*v < 4*u → (3/5 : ℚ)^2+(4/5)^2 = 1 ∧ -u*(4/5)+v*(3/5) < 0)

def Statement_mixing : Prop :=
  ∀ u v j h r s t z : ℚ, r = v+h → s = u-j → t = -v-h → z = -u+j →
    (r+t)/2 = 0 ∧ (s+z)/2 = 0 ∧ (r-t)/2 = v+h ∧ (s-z)/2 = u-j ∧
    (h ≠ 0 → (r-t)/2 ≠ v)

def Statement_dwell : Prop :=
  ∀ a z b e f d r s : ℚ, 0 < a → a < 1 → 0 ≤ d → |e| ≤ d → |f| ≤ d →
    r = z+b+e → s = z+a*b+f →
    (s-a*r)/(1-a)-z = (f-a*e)/(1-a) ∧
    |(s-a*r)/(1-a)-z| ≤ (1+a)*d/(1-a)

def Statement_jitter : Prop :=
  ∀ u v a b e f r q : ℚ, 0 ≤ v → 0 ≤ a → a < u → 0 ≤ b →
    |e| ≤ a → |f| ≤ b → r = (v+f)/(u+e) → q = v/u →
    0 < u+e ∧ (r-q)*(u+e) = f-q*e ∧ |r-q| ≤ (b+q*a)/(u-a)

def Statement_shift : Prop :=
  ∀ a c w t : ℚ, 0 < a → 0 < c → c ≠ 1 → 0 < w → 0 < t →
    c*a ≠ a ∧ t/c ≠ t ∧ (c*a)*w*(t/c) = a*w*t ∧
    ((c*a)*w*(t/c))/(1+((c*a)*w*(t/c))^2) = (a*w*t)/(1+(a*w*t)^2) ∧
    ((c*a)*w*(t/c))^2/(1+((c*a)*w*(t/c))^2) = (a*w*t)^2/(1+(a*w*t)^2)

def Statement_identifiability : Prop :=
  ∀ a b x y p q r s d : ℚ, 0 < a → a < b → 0 < x → x < y →
    p*(1+(a*x)^2) = a*x → q*(1+(a*y)^2) = a*y →
    r*(1+(b*x)^2) = b*x → s*(1+(b*y)^2) = b*y →
    d = (1+(a*x)^2)*(1+(b*y)^2)*(1+(a*y)^2)*(1+(b*x)^2) →
    (q*r-p*s)*d = a*b*x*y*(b^2-a^2)*(y^2-x^2) ∧ p*s < q*r

def Statement_transfer : Prop :=
  ∀ u v a b c : ℚ, 0 < u → 0 ≤ v → 0 < a → 0 < b → 1 < c →
    (c*v)/(c*u) = v/u ∧
    ((v+(c-1)*b)/(u+(c-1)*a) = v/u ↔ b*u = a*v)

end
end LeapLib.Source.spectroscopy442
