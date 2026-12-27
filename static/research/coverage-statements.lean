import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Conditional arithmetic of endpoint scores and finite panels.
   Counts may be supplied as rational numbers. Rank brackets interpret
   consecutive integers. The mass tables and ordered panels are examples.
   Neither exchangeability nor any empirical hit rate is assumed here. -/
namespace LeapLib.Source.coverage511
noncomputable section

def Statement_rank : Prop :=
  ∀ p : ℚ, p = 9/10 →
    450 < 501*p ∧ 501*p ≤ 451 ∧ 450/501 < p ∧ p ≤ 451/501 ∧
    (450 : ℕ)+1 = 451 ∧ (451 : ℕ) ≤ 500

def Statement_infinite : Prop :=
  ∀ n : ℚ, 0 ≤ n →
    (9*(n+1)/10 ≤ n ↔ 9 ≤ n) ∧
    ((8 : ℚ) < 9*(8+1)/10 ∧ (9 : ℚ)*(8+1)/10 ≤ 9) ∧
    (9 : ℚ)*(9+1)/10 = 9

def Statement_fraction : Prop :=
  ∀ n k p : ℚ, 0 < n → 0 < p → p ≤ 1 → k ≤ n →
    k-1 < (n+1)*p → (n+1)*p ≤ k →
    0 ≤ k/(n+1)-p ∧ k/(n+1)-p < 1/(n+1)

def Statement_closed : Prop :=
  ∀ n l t k : ℚ, 0 < n → 0 ≤ l → 0 ≤ t → l+t ≤ n → l < k → k ≤ l+t →
    l/n < k/n ∧ k/n ≤ (l+t)/n ∧ (l+t)/n-l/n = t/n ∧
    (let scores : List ℚ := [1,2,2,3]
     (scores.filter (fun x => decide (x < 2))).length = 1 ∧
     (scores.filter (fun x => decide (x ≤ 2))).length = 3)

def Statement_weighted : Prop :=
  ∀ a b x y r s : ℚ, 0 < a → 0 < b → 0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 →
    x = a*r → y = b*s →
    (x+y)/(a+b) = (a*r+b*s)/(a+b) ∧
    (s ≤ r → s ≤ (x+y)/(a+b) ∧ (x+y)/(a+b) ≤ r) ∧
    ((950 : ℚ)*1+50*0)/(950+50) = 19/20

def Statement_pooled : Prop :=
  ∀ a b c d : ℚ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    0 ≤ c → c ≤ 1 → 0 ≤ d → d ≤ 1 → (a+b+c+d)/4 = 9/10 →
    3/5 ≤ min a (min b (min c d)) ∧
    ((300 : ℚ)+500+500+500)/2000 = 9/10 ∧ (300 : ℚ)/500 = 3/5

def Statement_misses : Prop :=
  ∀ n p x y a b u v : ℚ, 0 < n → 0 < p → 0 ≤ x → 0 ≤ y →
    x ≤ u → u ≤ x+a → x+a ≤ n → y ≤ v → v ≤ y+b → y+b ≤ p →
    (u/n ≤ v/p ↔ u*p ≤ v*n) ∧
    (x/n ≤ u/n ∧ u/n ≤ (x+a)/n) ∧ (y/p ≤ v/p ∧ v/p ≤ (y+b)/p) ∧
    (n*(y+b) < x*p → v/p < u/n)

def Statement_overlap : Prop :=
  ∀ n a b c : ℚ, 0 < n → 0 ≤ c → c ≤ a → c ≤ b → a+b-c ≤ n →
    max 0 (a+b-n) ≤ c ∧
    (9*n/10 ≤ a → 9*n/10 ≤ b → 4/5 ≤ c/n) ∧
    ((80 : ℚ)+10+10+0 = 100 ∧ ((80 : ℚ)+10)/100 = 9/10 ∧ (80 : ℚ)/100 = 4/5)

def Statement_simultaneous : Prop :=
  ∀ n u v c a b : ℚ, 0 < n → 0 ≤ c → c ≤ u → c ≤ v → u+v-c ≤ n →
    0 ≤ a → 0 ≤ b → u ≤ a*n → v ≤ b*n →
    1-a-b ≤ (n-u-v+c)/n ∧ (9/10 ≤ 1-a-b ↔ a+b ≤ 1/10) ∧
    (a+b ≤ 1/10 → 9/10 ≤ (n-u-v+c)/n)

def Statement_dependence : Prop :=
  ∀ t : ℚ, 0 ≤ t → t ≤ 1/10 →
    (let hit := 4/5+t
     let one := 1/10-t
     0 ≤ hit ∧ 0 ≤ one ∧ hit+one+one+t = 1 ∧ one+t = 1/10 ∧
     4/5 ≤ hit ∧ hit ≤ 9/10 ∧ (t = 0 → hit = 4/5) ∧ (t = 1/10 → hit = 9/10))

def Statement_bonferroni : Prop :=
  ∀ p : ℚ, p = 19/20 →
    475 < 501*p ∧ 501*p ≤ 476 ∧ (476 : ℕ) ≤ 500 ∧
    (2 : ℚ)*(476/501)-1 = 451/501 ∧ (9 : ℚ)/10 ≤ 451/501 ∧
    (2 : ℚ)*(475/501)-1 < 9/10

def Statement_drift : Prop :=
  ∀ a b w v : ℚ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    0 ≤ w → w ≤ 1 → 0 ≤ v → v ≤ 1 →
    (w*a+(1-w)*b)-(v*a+(1-v)*b) = (w-v)*(a-b) ∧
    ((4 : ℚ)/5*1+1/5*(3/5) > 4/5) ∧ ((1 : ℚ)/5*1+4/5*(3/5) < 4/5)

def Statement_shift : Prop :=
  ∀ r h R : ℚ, 0 ≤ r → 0 ≤ h →
    ((∀ x y : ℚ, 0 ≤ x → x ≤ r → 0 ≤ y → |y-x| ≤ h → y ≤ R) ↔ r+h ≤ R)

def Statement_scale : Prop :=
  ∀ c x y r : ℚ, 0 < c →
    (x ≤ r ↔ c*x ≤ c*r) ∧ (x < y ↔ c*x < c*y) ∧
    ((1 : ℚ) ≤ 2 ∧ (2 : ℚ)/1000 < 1 ∧ (1 : ℚ)/1000 ≤ 2/1000)

def Statement_rescale : Prop :=
  ∀ a b x y r : ℚ, 0 < a → 0 < b → 0 ≤ x → 0 ≤ y → 0 ≤ r →
    (max (x/a) (y/b) ≤ r ↔ x ≤ r*a ∧ y ≤ r*b) ∧
    (max (x/a) (y/b) ≤ 0 ↔ x = 0 ∧ y = 0)

def Statement_twod : Prop :=
  ∀ x y s r : ℚ, 0 ≤ s → 0 ≤ r → s^2 = x^2+y^2 →
    (s ≤ r ↔ x^2+y^2 ≤ r^2) ∧
    (s ≤ r → |x| ≤ r ∧ |y| ≤ r) ∧
    ((3 : ℚ) ≤ 4 ∧ (4 : ℚ) ≤ 4 ∧ (4 : ℚ)^2 < 3^2+4^2)

def Statement_yaw : Prop :=
  ∀ d r : ℚ, 0 ≤ d → d ≤ 360 → 0 ≤ r → r ≤ 180 →
    (min d (360-d) ≤ r ↔ d ≤ r ∨ 360-r ≤ d) ∧
    ((179 : ℚ)-(-179) = 358 ∧ (3 : ℚ) < 358 ∧ min (358 : ℚ) (360-358) = 2 ∧ (2 : ℚ) ≤ 3)

def Statement_translation : Prop :=
  ∀ d a b R : ℚ, 0 ≤ a → 0 ≤ b →
    (∀ i f : ℚ, |i| ≤ a → |f| ≤ b → d-(a+b) ≤ d+f-i ∧ d+f-i ≤ d+(a+b)) ∧
    ((∀ i f : ℚ, |i| ≤ a → |f| ≤ b → |d+f-i| ≤ R) ↔ |d|+a+b ≤ R)

def Statement_bias : Prop :=
  ∀ a b x y u v : ℚ, 0 < a → 0 < b → 0 ≤ u → 0 ≤ v →
    (a+b)*(u+v+a*x^2+b*y^2) = (a+b)*(u+v)+(a*x+b*y)^2+a*b*(x-y)^2 ∧
    (a*x+b*y = 0 → x ≠ y → (u+v)/(a+b) < (u+v+a*x^2+b*y^2)/(a+b)) ∧
    ((2 : ℚ)+(-2) = 0 ∧ ((2 : ℚ)^2+(-2)^2)/2 = 4)

def Statement_tight : Prop :=
  ∀ r c P : ℚ, 0 < r → 1 < c → 0 < P →
    r < c*r ∧ P*(c*r)^2/(P*r^2) = c^2 ∧ 1 < c^2 ∧
    (((6 : ℚ)/5)^2 = 36/25 ∧ (4 : ℚ) ≤ 5 ∧ (5 : ℚ) ≤ 6 ∧ (6 : ℚ) < 7)

def Statement_trivial : Prop :=
  ∀ a b h : ℚ, a ≤ b → 0 < h →
    (∀ x : ℚ, a ≤ x → x ≤ b → a-h < x ∧ x < b+h) ∧
    (b+h)-(a-h) = (b-a)+2*h ∧ b-a < (b+h)-(a-h)

def Statement_temporal : Prop :=
  let xs : List ℕ := [1,1,1,0,0,0,0,0,0,0]
  let ys := xs.drop 1 ++ xs.take 1
  let misses := fun (l : List ℕ) => l.foldl (fun s x => s+x) 0
  let longest := fun (l : List ℕ) =>
    (l.foldl (fun (s : ℕ × ℕ) (x : ℕ) =>
      if x = 0 then (0,s.2) else (s.1+1,max (s.1+1) s.2)) (0,0)).2
  xs.length = 10 ∧ ys.length = 10 ∧ misses xs = 3 ∧ misses ys = 3 ∧
    longest xs = 3 ∧ longest ys = 2

def Statement_exchange : Prop :=
  ∀ w z : ℚ, 0 ≤ w → 0 ≤ z → 451*w+50*z = 1 →
    (9/10 ≤ 451*w ↔ 50*z ≤ 1/10) ∧ (w = z → 451*w = 451/501) ∧
    ((451 : ℚ)*(1/902)+50*(1/100) = 1 ∧ (451 : ℚ)*(1/902) = 1/2 ∧ (1 : ℚ)/2 < 9/10)

def Statement_poison : Prop :=
  ∀ n h k m : ℕ, h ≤ n → 1 ≤ k → k ≤ h → m ≤ h →
    (h-m < k ↔ h-k+1 ≤ m) ∧ h-(h-k) = k ∧ h-(h-k+1) = k-1 ∧
    ((460 : ℕ) ≤ 500 ∧ (460 : ℕ)-451+1 = 10)

end
end LeapLib.Source.coverage511
