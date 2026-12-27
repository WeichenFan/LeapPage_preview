import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Algebra of a planar shearable cell and separate linear beam tests.
   Coordinates q=(x,y) use reference length h. The supplied orthonormal
   directions are (c,s) and (-s,c). C,H,B are positive reference
   rigidities. Derivatives, interpolation and time-stepping rules are
   inputs. A model identity is independent of any numerical trajectory. -/
namespace LeapLib.Source.beams464
noncomputable section

def Statement_frame : Prop :=
  ∀ x y c s e g : ℚ, c^2+s^2 = 1 → e = x*c+y*s-1 → g = y*c-x*s →
    x = (1+e)*c-g*s ∧ y = (1+e)*s+g*c ∧ x^2+y^2 = (1+e)^2+g^2

def Statement_power : Prop :=
  ∀ C H e g c s u v a b : ℚ, 0 < C → 0 < H → a = c*u+s*v → b = c*v-s*u →
    (C*e*c-H*g*s)*u+(C*e*s+H*g*c)*v = C*e*a+H*g*b ∧
    C*((e+a)^2-e^2)/2+H*((g+b)^2-g^2)/2-(C*e*a+H*g*b) =
      (C*a^2+H*b^2)/2 ∧ 0 ≤ C*a^2+H*b^2

def Statement_spin : Prop :=
  ∀ x y c s a b : ℚ, c^2+s^2 = 1 → a^2+b^2 = 1 →
    (a*x-b*y)*(a*c-b*s)+(b*x+a*y)*(b*c+a*s)-1 = x*c+y*s-1 ∧
    (b*x+a*y)*(a*c-b*s)-(a*x-b*y)*(b*c+a*s) = y*c-x*s ∧
    (a*c-b*s)^2+(b*c+a*s)^2 = 1

def Statement_torque : Prop :=
  ∀ h C H x y c s e g : ℚ, 0 < h → 0 < C → 0 < H →
    e = x*c+y*s-1 → g = y*c-x*s →
    h*(C*e*g-H*g*(1+e)) = -(h*x*(C*e*s+H*g*c)-h*y*(C*e*c-H*g*s))

def Statement_couple : Prop :=
  ∀ x y X Y u v G m r t : ℚ, G = -((X-x)*v-(Y-y)*u) →
    r = m-G/2 → t = -m-G/2 →
    r+t = -G ∧ x*v-y*u+X*(-v)-Y*(-u)+r+t = 0

def Statement_balance : Prop :=
  ∀ C H P h c s e g X : ℚ, 0 < H → H ≤ C → 0 < P → 0 < h →
    0 ≤ c → 0 ≤ s → c^2+s^2 = 1 →
    C*e*c-H*g*s = 0 → C*e*s+H*g*c = -P → X = h*((1+e)*c-g*s) →
    e = -P*s/C ∧ g = -P*c/H ∧ (X-h*c)*(C*H) = h*P*c*s*(C-H) ∧ h*c ≤ X

def Statement_energy : Prop :=
  ∀ C H h c s J : ℚ, 0 < H → H ≤ C → 0 < h → c^2+s^2 = 1 →
    J*C*H = h*(s^2*H+c^2*C) →
    h/C ≤ J ∧ J ≤ h/H ∧ (c = 0 → J = h/C) ∧ (s = 0 → J = h/H) ∧
    (H = C → J = h/C)

def Statement_isotropic : Prop :=
  ∀ C x y c s e g : ℚ, 0 < C → c^2+s^2 = 1 → e = x*c+y*s-1 → g = y*c-x*s →
    C*(e^2+g^2) = C*((x-c)^2+(y-s)^2) ∧
    (C*(e^2+g^2) = 0 ↔ x = c ∧ y = s)

def Statement_slope : Prop :=
  ∀ H h u v : ℚ, 0 < H → 0 < h →
    H*h*(u^2+u*v+v^2)/6-H*h*((u+v)/2)^2/2 = H*h*(u-v)^2/24 ∧
    (u ≠ v → H*h*((u+v)/2)^2/2 < H*h*(u^2+u*v+v^2)/6)

def Statement_locking : Prop :=
  ∀ H B h t u v r : ℚ, 0 < H → 0 < B → 0 < h → t ≠ 0 → 0 < r →
    24*u = H*h*t^2 → 2*h*v = B*t^2 →
    0 < v ∧ u/v = H*h^2/(12*B) ∧
    r^2*((r^2*H)*h^2/(12*(r^4*B))) = u/v

def Statement_tip : Prop :=
  ∀ L H B P u t w z : ℚ, 0 < L → 0 < H → 0 < B →
    H*(u-L*t/2) = P*L → 2*B*t = P*L^2 →
    t = P*L^2/(2*B) ∧ u = P*L/H+P*L^3/(4*B) ∧
    (H*(w-L*z/2)^2+B*z^2-2*P*L*w)-(H*(u-L*t/2)^2+B*t^2-2*P*L*u) =
      H*((w-u)-L*(z-t)/2)^2+B*(z-t)^2 ∧
    (w ≠ u ∨ z ≠ t →
      H*(u-L*t/2)^2+B*t^2-2*P*L*u < H*(w-L*z/2)^2+B*z^2-2*P*L*w)

def Statement_exact : Prop :=
  ∀ P L B H u w : ℚ, 0 < P → 0 < L → 0 < B → 0 < H →
    12*B*H*u = P*L*(12*B+3*H*L^2) → 12*B*H*w = P*L*(12*B+4*H*L^2) →
    w-u = P*L^3/(12*B) ∧ 0 < w ∧
    (w-u)/w = H*L^2/(12*B+4*H*L^2) ∧ 0 < (w-u)/w ∧ (w-u)/w < 1/4

def Statement_mesh : Prop :=
  ∀ n S T u v : ℚ, 0 < n → 0 < S → 0 < T →
    12*n^2*(u-S) = T*(4*n^2-1) → 12*(2*n)^2*(v-S) = T*(4*(2*n)^2-1) →
    (n+1)*(4*(n+1)^2-1)/12 - n*(4*n^2-1)/12 = (n+1/2)^2 ∧
    S+T/3-u = T/(12*n^2) ∧ S+T/3-v = (S+T/3-u)/4

def Statement_patch : Prop :=
  ∀ H a b g t u v w : ℚ, 0 < H → 0 < a → 0 < b →
    v-u = a*(t+g) → w-v = b*(t+g) →
    H*((v-u)/a-t)-H*((w-v)/b-t) = 0 ∧
    -H*(a*((v-u)/a-t)+b*((w-v)/b-t))/2 = -H*(a+b)*g/2 ∧
    (-H*(a+b)*g/2 = 0 ↔ g = 0)

def Statement_lumping : Prop :=
  ∀ m J a b u v : ℚ, 0 < m → 0 < J →
    (m*(a^2+b^2)+J*(u^2+v^2))/4 -
      (m*(a^2+a*b+b^2)+J*(u^2+u*v+v^2))/6 =
      (m*(a-b)^2+J*(u-v)^2)/12 ∧
    (0 = m*(a-b)^2+J*(u-v)^2 ↔ a = b ∧ u = v)

def Statement_recoil : Prop :=
  ∀ m n x y v K : ℚ, 0 < m → 0 < n →
    (m+n)*v = m*x+n*y → 2*K = m*x^2+n*y^2 →
    v^2 ≤ 2*K/(m+n) ∧ (v^2 = 2*K/(m+n) ↔ x = y)

def Statement_kick : Prop :=
  ∀ m n a b u v x y F G t : ℚ, 0 < m → 0 < n → 0 < t →
    2*m*(u-a) = t*F → 2*n*(v-b) = -t*F →
    2*m*(x-u) = t*G → 2*n*(y-v) = -t*G →
    m*u+n*v = m*a+n*b ∧ m*x+n*y = m*u+n*v ∧ m*x+n*y = m*a+n*b

def Statement_shadow : Prop :=
  ∀ k t x v X V : ℚ, 0 < k → 0 < t → t^2*k < 4 →
    X = (1-t^2*k/2)*x+t*v → V = (1-t^2*k/2)*v-t*k*(1-t^2*k/4)*x →
    V^2+k*(1-t^2*k/4)*X^2 = v^2+k*(1-t^2*k/4)*x^2 ∧
    (x ≠ 0 ∨ v ≠ 0 → 0 < v^2+k*(1-t^2*k/4)*x^2) ∧
    V^2+k*X^2-(v^2+k*x^2) = t^2*k^2*(X^2-x^2)/4

def Statement_contact : Prop :=
  ∀ k K P d u m b : ℚ, 0 < k → k < K → 0 < P → 0 < m → 0 ≤ b →
    k*max d 0 = P → 2*u = k*(max d 0)^2 →
    d = P/k ∧ u = P^2/(2*k) ∧ P^2/(2*K) < u ∧ (b+k)/m < (b+K)/m

def Statement_switching : Prop :=
  ∀ K a b : ℚ, 0 < K → a ≤ 0 → 0 < b → a+b ≤ 0 →
    K*((max b 0)^2-(max a 0)^2)/2 - K*max ((a+b)/2) 0*(b-a) = K*b^2/2 ∧
    0 < K*b^2/2

def Statement_rim : Prop :=
  ∀ K r d t a b : ℚ, 0 < K → 0 < r →
    a = K*max (d+r*t) 0 → b = K*max (d-r*t) 0 →
    (|r*t| ≤ d → a+b = 2*K*d ∧ -r*(a-b) = -2*K*r^2*t) ∧
    (d = 0 → 0 < t → a+b = K*r*t ∧ -r*(a-b) = -K*r^2*t ∧ 0 < a+b)

def Statement_units : Prop :=
  ∀ m J x y u v a b Fx Fy : ℚ,
    m/10^9*(10^9*a) = m*a ∧ J/10^15*(10^12*b) = J*b/1000 ∧
    x/1000*Fy-y/1000*Fx = (x*Fy-y*Fx)/1000 ∧
    (m/10^9*(1000*u)^2+J/10^15*(10^6*v)^2)/2 = (m*u^2+J*v^2)/2000

def Statement_residual : Prop :=
  ∀ k x a r u b : ℚ, 0 < k → r = k*(x-a) → u = b+k*(x-a)^2/2 →
    u-b = r^2/(2*k) ∧ b ≤ u ∧ (u = b ↔ r = 0)

def Statement_refine : Prop :=
  ∀ h C u a x y r s : ℚ, 0 < h → 0 ≤ C →
    x = u+a*h^2+r → y = u+a*(h/2)^2+s →
    |r| ≤ C*h^4 → |s| ≤ C*(h/2)^4 →
    (4*y-x)/3-u = (4*s-r)/3 ∧ |(4*y-x)/3-u| ≤ 5*C*h^4/12

end
end LeapLib.Source.beams464
