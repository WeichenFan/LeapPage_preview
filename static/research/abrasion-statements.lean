import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Bedload abrasion and isolated impact accounting use different scales.
   In the channel model S and C are sediment mass flux and transport capacity.
   The supply parabola holds with the other factors fixed.
   The impact calculations assume equal mass before and after a collision.
   A kinetic energy difference alone does not measure detachment work.
   The fits below are algebraic comparisons on two arbitrary groups. -/
namespace LeapLib.Source.abrasion570
noncomputable section

def Statement_product : Prop :=
  ∀ V I F E : ℚ, 0 ≤ V → 0 ≤ I → 0 ≤ F → F ≤ 1 → E = V*I*F →
    0 ≤ E ∧ E ≤ V*I ∧ (0 < E ↔ 0 < V ∧ 0 < I ∧ 0 < F) ∧
    (E = 0 ↔ V = 0 ∨ I = 0 ∨ F = 0)

def Statement_supply : Prop :=
  ∀ S C F : ℚ, 0 < C → 0 ≤ S → S ≤ C → F = 1-S/C →
    0 ≤ F ∧ F ≤ 1 ∧ S = C*(1-F) ∧ (F = 0 ↔ S = C) ∧ (F = 1 ↔ S = 0)

def Statement_clipping : Prop :=
  ∀ S C V I : ℚ, 0 < C → C < S → 0 < V → 0 < I →
    1-S/C < 0 ∧ V*I*(1-S/C) < 0 ∧
    (1-(3 : ℚ)/2 = -1/2 ∧ max 0 (1-(3 : ℚ)/2) = 0)

def Statement_normal : Prop :=
  ∀ S C v a W L x A E : ℚ, 0 < C → 0 ≤ S → S ≤ C → 0 < v → 0 < a → 0 < W → 0 < L →
    x = S/C → A = v^2*C/(2*a*W*L) → E = v^2*S*(1-S/C)/(2*a*W*L) →
    0 ≤ x ∧ x ≤ 1 ∧ 0 < A ∧ E = A*x*(1-x) ∧ 0 ≤ E ∧ E/A = x*(1-x)

def Statement_peak : Prop :=
  ∀ x : ℚ, 0 ≤ x → x ≤ 1 →
    0 ≤ x*(1-x) ∧ 1/4-x*(1-x) = (x-1/2)^2 ∧ x*(1-x) ≤ 1/4 ∧
    (x*(1-x) = 1/4 ↔ x = 1/2) ∧ (x*(1-x) = 0 ↔ x = 0 ∨ x = 1)

def Statement_symmetry : Prop :=
  ∀ x y : ℚ, x ≠ y →
    x*(1-x)-y*(1-y) = (x-y)*(1-x-y) ∧
    (x*(1-x) = y*(1-y) ↔ x+y = 1) ∧
    ((1 : ℚ)/4*(1-1/4) = 3/16 ∧ (3 : ℚ)/4*(1-3/4) = 3/16)

def Statement_slope : Prop :=
  ∀ x y : ℚ, x < y →
    y*(1-y)-x*(1-x) = (y-x)*(1-x-y) ∧
    (y ≤ 1/2 → x*(1-x) < y*(1-y)) ∧
    (1/2 ≤ x → y*(1-y) < x*(1-x)) ∧
    (x*(1-x) < y*(1-y) ↔ x+y < 1)

def Statement_sensitivity : Prop :=
  ∀ x t : ℚ, (x+t)*(1-(x+t))-x*(1-x) = t*(1-2*x)-t^2 ∧
    (x = 1/2 → (x+t)*(1-(x+t))-x*(1-x) = -t^2 ∧
      ((x+t)*(1-(x+t)) < x*(1-x) ↔ t ≠ 0))

def Statement_trade : Prop :=
  ∀ V I F : ℚ, 0 ≤ V → 0 ≤ I → 0 ≤ F → F ≤ 1 →
    0 ≤ 2*I ∧ 0 ≤ F/2 ∧ F/2 ≤ 1 ∧ 0 ≤ V*I*F ∧
    V*(2*I)*(F/2) = V*I*F ∧ V*(I/2)*(2*F) = V*I*F ∧
    ((0 ≤ 2*F ∧ 2*F ≤ 1) ↔ F ≤ 1/2)

def Statement_velocity : Prop :=
  ∀ c v w : ℚ, 0 < c → 0 < v → v < w →
    0 < c*v^2 ∧ c*v^2 < c*w^2 ∧ (c*w^2)/(c*v^2) = (w/v)^2 ∧
    c*(-v)^2 = c*v^2 ∧ -v ≠ v

def Statement_partition : Prop :=
  ∀ m v e : ℚ, 0 < m → 0 < v → 0 ≤ e → e ≤ 1 →
    (let K := m*v^2/2
     let R := m*(e*v)^2/2
     0 < K ∧ 0 ≤ e*v ∧ e*v ≤ v ∧ R = e^2*K ∧
     R/K = e^2 ∧ (K-R)/K = 1-e^2 ∧ R/K+(K-R)/K = 1)

def Statement_bound : Prop :=
  ∀ K e : ℚ, 0 < K → 0 ≤ e → e ≤ 1 →
    (let D := K*(1-e^2)
     0 ≤ D ∧ D ≤ K ∧ (D = 0 ↔ e = 1) ∧ (D = K ↔ e = 0))

def Statement_difference : Prop :=
  ∀ K e f : ℚ, 0 < K → 0 ≤ e → e < f → f ≤ 1 →
    K*(1-e^2)-K*(1-f^2) = K*(f-e)*(f+e) ∧
    0 ≤ K*(1-f^2) ∧ K*(1-f^2) < K*(1-e^2) ∧ K*(1-e^2) ≤ K

def Statement_quantity : Prop :=
  ∀ K V e : ℚ, 0 < K → 0 ≤ V → 0 ≤ e → e ≤ 1 →
    (let D := K*(1-e^2)
     0 ≤ V/K ∧ (D = 0 ↔ e = 1) ∧
     (e < 1 → 0 < D ∧ V/K = (V/D)*(1-e^2) ∧ V/K ≤ V/D) ∧
     (e = 1 → 0 < V → ∀ t : ℚ, t*D ≠ V))

def Statement_units : Prop :=
  ∀ K V B : ℚ, 0 < K → 0 < V → B = 1000000000*V →
    0 < B ∧ B/K = 1000000000*(V/K) ∧ K/B = (K/V)/1000000000 ∧
    (B/K)*(K/B) = 1 ∧ (1000000000 : ℚ)*(2/1000000000) = 2

def Statement_count : Prop :=
  ∀ n m V W x y : ℚ, 0 < n → 0 < m → x = V/n → y = W/m →
    (V+W)/(n+m) = (n*x+m*y)/(n+m) ∧
    ((V+W)/(n+m) = (x+y)/2 ↔ n = m ∨ x = y)

def Statement_repetition : Prop :=
  ∀ u v : ℚ, u^2+v^2 = 2*((u+v)/2)^2+(u-v)^2/2 ∧
    2*((u+v)/2)^2 ≤ u^2+v^2 ∧ (2*((u+v)/2)^2 = u^2+v^2 ↔ u = v) ∧
    (((1 : ℚ)+3)/2 = (2+2)/2 ∧ (1 : ℚ)^2+3^2 > 2^2+2^2)

def Statement_volume : Prop :=
  ∀ N T t K : ℚ, 0 < N → 0 < T → 0 < t → 0 < K → T = N*t*K →
    0 < T/N ∧ t = T/(N*K) ∧ K = T/(N*t) ∧ t*K = T/N ∧
    (∀ s : ℚ, 0 < s → 0 < s*t ∧ 0 < K/s ∧ T = N*(s*t)*(K/s) ∧
      (s ≠ 1 → s*t ≠ t))

def Statement_fit : Prop :=
  ∀ K L V W : ℚ, 0 < K → 0 < L →
    (let D := K^2+L^2
     let t := (K*V+L*W)/D
     let J := fun s : ℚ => (s*K-V)^2+(s*L-W)^2
     0 < D ∧ t*D = K*V+L*W ∧
     ∀ s : ℚ, J s-J t = D*(s-t)^2 ∧ J t ≤ J s ∧ (J t = J s ↔ s = t))

def Statement_ratio : Prop :=
  ∀ K L V W : ℚ, 0 < K → 0 < L →
    (let a := V/K
     let b := W/L
     let t := (V+W)/(K+L)
     2*(K+L)*((a+b)/2-t) = (L-K)*(a-b) ∧
     ((a+b)/2 = t ↔ K = L ∨ a = b))

def Statement_quadratic : Prop :=
  ∀ A K L : ℚ, 0 < A → 0 < K → K < L →
    (let t := (A*K^2)/K
     t = A*K ∧ t*K = A*K^2 ∧
     t*L-A*L^2 = -A*L*(L-K) ∧ t*L-A*L^2 < 0 ∧ t < (A*L^2)/L)

def Statement_bias : Prop :=
  ∀ K L V W : ℚ, 0 < K → 0 < L → 0 < V → 0 < W →
    0 < V/K ∧ 0 < W/L ∧
    ((∃ t : ℚ, 0 < t ∧ t*K = V ∧ t*L = W) ↔ V*L = W*K) ∧
    (∀ t : ℚ, t*K = V → t*L = W → t = V/K ∧ t = W/L)

def Statement_limits : Prop :=
  ∀ K L V W t d : ℚ, 0 < K → 0 < L → |t*K-V| ≤ d → |t*L-W| ≤ d →
    0 ≤ d ∧ |V*L-W*K| ≤ d*(K+L) ∧
    (|V*L-W*K| = d*(K+L) ↔
      (t*K-V = -d ∧ t*L-W = d) ∨ (t*K-V = d ∧ t*L-W = -d))

def Statement_crossover : Prop :=
  ∀ K L V W : ℚ, 0 < K → 0 < L →
    (let t := (V+W)/(K+L)
     let z := (K*W-L*V)/(K+L)
     let J := fun s : ℚ => max (|s*K-V|) (|s*L-W|)
     t*K-V = z ∧ t*L-W = -z ∧ J t = |z| ∧
     (J t = 0 ↔ V*L = W*K) ∧
     ∀ s : ℚ, J t ≤ J s ∧ (J s = J t ↔ s = t))

end
end LeapLib.Source.abrasion570
