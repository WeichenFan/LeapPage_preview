import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Drying-branch algebra for two idealized retention functions.
   h is a nonnegative magnitude of matric head. The products a*h and h/b
   use a consistent length unit. Content and saturation are volume ratios.
   The post-entry Brooks-Corey examples take lambda = 1/2. The van Genuchten
   examples take n = 2 and m = 1/2. Squared saturations can be rational even
   when the positive square root is not. No measurements enter these claims. -/
namespace LeapLib.Source.soil585
noncomputable section

def Statement_effective : Prop :=
  ∀ r s x t : ℚ, 0 ≤ r → r < s → s ≤ 1 → t = r+(s-r)*x →
    x = (t-r)/(s-r) ∧ ((0 ≤ x ∧ x ≤ 1) ↔ r ≤ t ∧ t ≤ s) ∧
    (0 ≤ x → x ≤ 1 → 0 ≤ t ∧ t ≤ 1) ∧ (t = r ↔ x = 0) ∧ (t = s ↔ x = 1) ∧
    (∀ y : ℚ, r+(r-r)*x = r+(r-r)*y)

def Statement_span : Prop :=
  ∀ r s x y : ℚ, r < s →
    |(r+(s-r)*x)-(r+(s-r)*y)| = (s-r)* |x-y| ∧
    |x-y| = |(r+(s-r)*x)-(r+(s-r)*y)| / (s-r) ∧
    ((1 : ℚ)/10 < 1/5 ∧ (2 : ℚ)/5*(1/10) > (1 : ℚ)/10*(1/5))

def Statement_mixing : Prop :=
  ∀ u v r s a b x y : ℚ, 0 < u → 0 < v → r < s → a < b →
    0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (let R := u*r+v*a
     let B := u*s+v*b
     let W := u*(r+(s-r)*x)+v*(a+(b-a)*y)
     let z := (W-R)/(B-R)
     R < B ∧ R ≤ W ∧ W ≤ B ∧ 0 ≤ z ∧ z ≤ 1 ∧
     W/(u+v) = (R+(B-R)*z)/(u+v) ∧
     z = (u*(s-r)*x+v*(b-a)*y)/(u*(s-r)+v*(b-a)) ∧ (z = x ↔ x = y))

def Statement_shift : Prop :=
  ∀ r s x a b d : ℚ, 0 ≤ x → x ≤ 1 → |a| ≤ d → |b| ≤ d →
    (let T := r+(s-r)*x
     let U := (r+a)+((s+b)-(r+a))*x
     0 ≤ d ∧ U-T = (1-x)*a+x*b ∧ |U-T| ≤ d ∧ (a = d → b = d → |U-T| = d))

def Statement_units : Prop :=
  ∀ h b a k : ℚ, 0 ≤ h → 0 < b → 0 < a → 0 < k →
    0 ≤ k*h ∧ 0 < k*b ∧ 0 < a/k ∧
    (k*h ≤ k*b ↔ h ≤ b) ∧ (a/k)*(k*h) = a*h ∧ (0 < h → (k*b)/(k*h) = b/h) ∧
    (((1 : ℚ)/100)*100 = 1 ∧ ((1 : ℚ)/100)*1 ≠ 1 ∧
      (1 : ℚ)/4 < 1 ∧ (1 : ℚ) < 25)

def Statement_entry : Prop :=
  ∀ b h S : ℚ, 0 < b → 0 ≤ h → (h ≤ b → S = 1) → (b ≤ h → 0 < S ∧ h*S^2 = b) →
    0 ≤ h/b ∧ 0 < S ∧ S ≤ 1 ∧ (S = 1 ↔ h ≤ b) ∧ b*(1-S) ≤ |h-b| ∧
    (h < b → (S-1)/(h-b) = 0) ∧
    (b < h → (S-1)/(h-b) = -1/(h*(1+S)) ∧ (S-1)/(h-b) < 0)

def Statement_bcdecay : Prop :=
  ∀ b h k S T : ℚ, 0 < b → b ≤ h → b ≤ k → 0 < S → 0 < T →
    h*S^2 = b → k*T^2 = b →
    S^2 = b/h ∧ T^2 = b/k ∧ h*(S-T)*(S+T) = (k-h)*T^2 ∧
    (S < T ↔ k < h) ∧ (S = T ↔ h = k)

def Statement_halving : Prop :=
  ∀ b h k S T : ℚ, 0 < b → 0 < S → 0 < T →
    max b h*S^2 = b → max b k*T^2 = b →
    (T = S/2 ↔ k = 4*max b h) ∧
    (h ≤ b → (T = S/2 ↔ k = 4*b)) ∧
    (b ≤ h → (T = S/2 ↔ k = 4*h))

def Statement_drain : Prop :=
  ∀ V r s x y z : ℚ, 0 < V → r < s → 0 ≤ z → z ≤ y → y ≤ x → x ≤ 1 →
    (let A := fun u : ℚ => V*(r+(s-r)*u)
     0 ≤ A x-A y ∧ 0 ≤ A y-A z ∧
     (A x-A y)+(A y-A z) = A x-A z ∧ A x-A z = V*(s-r)*(x-z) ∧
     A x-A z ≤ V*(s-r))

def Statement_squaring : Prop :=
  ∀ x S : ℚ, S^2*(1+x^2) = 1 →
    0 < S^2 ∧ S^2 ≤ 1 ∧ (-S)^2*(1+x^2) = 1 ∧
    (0 < S → S ≤ 1 ∧ (∀ T : ℚ, 0 < T → T^2*(1+x^2) = 1 → T = S)) ∧
    (((-4 : ℚ)/5)^2*(1+(3/4)^2) = 1 ∧ (-4 : ℚ)/5 < 0)

def Statement_vgorder : Prop :=
  ∀ a h k S T : ℚ, 0 < a → 0 ≤ h → h < k → 0 < S → 0 < T →
    S^2*(1+(a*h)^2) = 1 → T^2*(1+(a*k)^2) = 1 →
    (1+(a*h)^2)*(S-T)*(S+T) = a^2*(k-h)*(k+h)*T^2 ∧ T < S ∧ S ≤ 1

def Statement_inversion : Prop :=
  ∀ h S a : ℚ, 0 < h → 0 < S → S < 1 → 0 < a → S^2*(1+(a*h)^2) = 1 →
    0 < 1-S^2 ∧ a^2 = (1-S^2)/(h^2*S^2) ∧
    (∀ c : ℚ, 0 < c → S^2*(1+(c*h)^2) = 1 → c = a) ∧
    (∀ c : ℚ, (1 : ℚ)^2*(1+(c*0)^2) = 1)

def Statement_transfer : Prop :=
  ∀ h k S T a : ℚ, 0 < h → 0 < S →
    (let X := h^2*S^2
     let Y := k^2*T^2
     let P := S^2*(1+(a*h)^2)-1
     let Q := T^2*(1+(a*k)^2)-1
     let D := Y*(1-S^2)-X*(1-T^2)
     X*Q-Y*P = D ∧ (P = 0 → (Q = 0 ↔ D = 0)) ∧
     (∀ d : ℚ, |P| ≤ d → |Q| ≤ d → |D| ≤ (X+Y)*d))

def Statement_singular : Prop :=
  ∀ S T : ℚ, 0 < S → S < T → T ≤ 1 →
    (let X := (1-S^2)/S^2
     let Y := (1-T^2)/T^2
     0 < X ∧ 0 ≤ Y ∧ X-Y = (T-S)*(T+S)/(S^2*T^2) ∧ Y < X ∧
     (X-Y)/X = (T-S)*(T+S)/(T^2*(1-S^2)) ∧ (T = 1 → (X-Y)/X = 1))

def Statement_drytail : Prop :=
  ∀ x S : ℚ, 1 ≤ x → 0 < S → S^2*(1+x^2) = 1 →
    1/(2*x^2) ≤ S^2 ∧ S^2 < 1/x^2 ∧ 0 < x*S ∧ x*S < 1 ∧
    1-x*S = S^2/(1+x*S) ∧ S^2/2 < 1-x*S ∧ 1-x*S ≤ S^2

def Statement_wetlimit : Prop :=
  ∀ x S : ℚ, 0 ≤ x → x ≤ 1 → 0 < S → S^2*(1+x^2) = 1 →
    1-S = x^2*S^2/(1+S) ∧ x^2/4 ≤ 1-S ∧ 1-S ≤ x^2/2 ∧ (S = 1 ↔ x = 0)

def Statement_midpoint : Prop :=
  ∀ a b h U : ℚ, 0 < a → b = 1/a → 0 ≤ h → U*(1+(a*h)^2) = 1 →
    0 < b ∧ 0 < U ∧ (U = 1/2 ↔ h = b) ∧ (1/2 < U ↔ h < b) ∧
    (h = b → b/(max b h) = 1 ∧ U = 1/2)

def Statement_cross : Prop :=
  ∀ x U V : ℚ, 0 ≤ x → U*(1+x^2) = 1 → V*max 1 x = 1 →
    0 < U ∧ U ≤ V ∧ V ≤ 1 ∧ (U = V ↔ x = 0) ∧ (U < V ↔ 0 < x) ∧
    (x = 1 → U = 1/2 ∧ V = 1)

def Statement_sandwich : Prop :=
  ∀ u v d e y : ℚ, 0 ≤ d → 0 ≤ e →
    ((∃ x z : ℚ, |x-u| ≤ d ∧ |z-v| ≤ e ∧ z ≤ y ∧ y ≤ x) ↔ v-e ≤ y ∧ y ≤ u+d) ∧
    (v-u > d+e → ¬ (v-e ≤ y ∧ y ≤ u+d))

def Statement_counter : Prop :=
  ∀ h b c : ℚ, 0 < b → 0 < c → h ≤ b → h ≤ c →
    b/(max b h) = 1 ∧ c/(max c h) = 1 ∧
    ((1 : ℚ)/(max (1 : ℚ) 16) = (1/4)^2 ∧ (4 : ℚ)/(max (4 : ℚ) 16) = (1/2)^2 ∧
      (1 : ℚ)/16 < 1/4 ∧ (1 : ℚ)/4 < 1/2)

def Statement_isotone : Prop :=
  ∀ u v x y : ℚ, 0 ≤ u → u < v → v ≤ 1 → y ≤ x →
    (let m := (u+v)/2
     let d := (v-u)/2
     let J := max (|x-u|) (|y-v|)
     0 ≤ m ∧ m ≤ 1 ∧ 0 < d ∧ |m-u| = d ∧ |m-v| = d ∧ d ≤ J ∧
     (J = d ↔ x = m ∧ y = m))

def Statement_weight : Prop :=
  ∀ n m a b : ℚ, 0 < m → m < n → 0 ≤ b → b < a →
    0 ≤ m*a/(n+m) ∧ 0 ≤ n*b/(n+m) ∧ b/2 < a/2 ∧
    (m*a/(n+m) < n*b/(n+m) ↔ m*a < n*b) ∧
    (let A : ℚ := |(11 : ℚ)/20-2/5|
     let B : ℚ := |(23 : ℚ)/50-2/5|
     A = 3/20 ∧ B = 3/50 ∧ A/4 < 3*B/4 ∧ B/2 < A/2)

def Statement_boundary : Prop :=
  ∀ p H M : ℚ, 0 < H → H = 100*M →
    0 < M ∧ (21/5 < p ↔ 21 < 5*p) ∧
    ((10 : ℚ)^21 < H^5 ↔ (10 : ℚ)^11 < M^5) ∧
    (¬ (21 : ℚ)/5 < 21/5) ∧
    ((15848 : ℚ)^5 < 10^21 ∧ (10 : ℚ)^21 < 15849^5) ∧
    ((21 : ℚ)/5 < 420001/100000 ∧ ¬ (21 : ℚ)/5 < 419999/100000)

def Statement_separation : Prop :=
  ∀ p : ℚ, ∀ H W : Prop,
    (let F := H ∧ p ≤ 3
     let D := W ∧ 21/5 < p
     ¬ (F ∧ D) ∧ (3 < p → p ≤ 21/5 → ¬ F ∧ ¬ D) ∧
     (¬ H → ¬ W → ¬ F ∧ ¬ D) ∧ (p = 3 → (F ↔ H)) ∧
     (p = 21/5 → ¬ D) ∧ (21/5 < p → (D ↔ W)))

end
end LeapLib.Source.soil585
