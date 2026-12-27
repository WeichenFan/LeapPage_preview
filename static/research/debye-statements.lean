import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Rational implications under explicit continuum or finite measurement assumptions.
   Temperatures use K. Frequencies are angular. The density-of-states integrals,
   positive real constants and asymptotic reductions are analytical inputs.
   The coefficient enclosure takes a rational argument in a stated interval. -/
namespace LeapLib.Source.debye408
noncomputable section

def Statement_limitfactor : Prop :=
  ∀ p : ℚ, 31415926/10000000 ≤ p → p ≤ 31415927/10000000 →
    2337817/10000 < 12*p^4/5 ∧ 12*p^4/5 < 2337819/10000 ∧ 12*p^4/5 < 324

def Statement_countmodes : Prop :=
  ∀ a A D N : ℚ, 0 < D → 0 < N → A = 3*a → A*D^3/3 = 3*N →
    A = 9*N/D^3 ∧ a = 3*N/D^3 ∧ a*D^3/3 = N

def Statement_cutoff : Prop :=
  ∀ A D N : ℚ, 0 < D → 0 < N → A*D^3/3 = 3*N →
    (A*(D/2)^3/3)/(3*N) = 1/8 ∧ ((A*D^3/3)-(A*(D/2)^3/3))/(3*N) = 7/8

def Statement_polarizations : Prop :=
  ∀ u v K L T : ℚ, 0 < v → 0 < K → u = 2*v → L*u^3 = K → T*v^3 = K →
    0 < T ∧ T = 8*L ∧ (3*T)/(L+2*T) = 24/17 ∧ (3*T-(L+2*T))/(L+2*T) = 7/17

def Statement_speedmean : Prop :=
  ∀ u v E : ℚ, 0 < u → 0 < v → 3*E = 1/u^3+2/v^3 →
    E = (v^3+2*u^3)/(3*u^3*v^3) ∧
    (u = 2*v → E = 17/(24*v^3) ∧ 1/((u+2*v)/3)^3 < E)

def Statement_density : Prop :=
  ∀ X Y V W A B : ℚ, 0 < X → 0 < Y → 0 < V → 0 < W → 0 < A →
    X*V = Y*W → A*X = B*Y →
    B/A = W/V ∧ (V < W → A < B)

def Statement_similarity : Prop :=
  ∀ T D c : ℚ, 0 < T → 0 < D → 0 < c →
    ∀ I : ℚ → ℚ, (c*T)/(c*D) = T/D ∧
      9*((c*T)/(c*D))^3*I ((c*D)/(c*T)) = 9*(T/D)^3*I (D/T)

def Statement_molar : Prop :=
  ∀ R M C A B : ℚ, 0 < R → 0 < M → C = 5*(3*R) →
    A*M = C → B*(M/5) = C →
    C = 15*R ∧ C/5 = 3*R ∧ A = 15*R/M ∧ B = 5*A ∧ A < B

def Statement_lowslope : Prop :=
  ∀ x y A B : ℚ, 0 < x → 0 < y → 0 < A → 0 < B →
    (B*x^3 = A*y^3 ↔ ∃ b : ℚ, 0 < b ∧ A = b*x^3 ∧ B = b*y^3) ∧
    (B*x^3 = A*y^3 → B/A = (y/x)^3 ∧ (y = 2*x → B = 8*A))

def Statement_linearterm : Prop :=
  ∀ x y A B g b : ℚ, 0 < x → 0 < y → A = g+b*x^2 → B = g+b*y^2 →
    (x ≠ y → b = (B-A)/(y^2-x^2) ∧ g = (y^2*A-x^2*B)/(y^2-x^2)) ∧
    (x = y → A = B ∧ ∀ k : ℚ, A = (A-k*x^2)+k*x^2 ∧ B = (A-k*x^2)+k*y^2)

def Statement_thirdpoint : Prop :=
  ∀ x y z g b u v w e A B C D : ℚ, 0 < x → x < y → y < z → 0 ≤ e →
    |u| ≤ e → |v| ≤ e → |w| ≤ e →
    A = g+b*x+u → B = g+b*y+v → C = g+b*z+w →
    D = (C-A)*(y-x)-(B-A)*(z-x) →
    D = (z-y)*u-(z-x)*v+(y-x)*w ∧ |D| ≤ 2*e*(z-x) ∧
    (u = 0 → v = 0 → (D = 0 ↔ w = 0))

def Statement_missingheat : Prop :=
  ∀ x b c A B : ℚ, 0 < x → 0 < b → A = b*x^3+c → B = b*(2*x)^3+c →
    A/x^3-b = c/x^3 ∧ A/x^3-b = 8*(B/(2*x)^3-b) ∧
    (A/x^3 = B/(2*x)^3 ↔ c = 0)

def Statement_offsettemp : Prop :=
  ∀ T d P Q : ℚ, 0 < T → 0 < d → d < T →
    P*T^3 = (T+d)^3-T^3 → Q*T^3 = (T-d)^3-T^3 →
    P*T^3 = d*(3*T^2+3*T*d+d^2) ∧ Q*T^3 = -d*(3*T^2-3*T*d+d^2) ∧
    (P+Q)*T^2 = 6*d^2 ∧ Q < 0 ∧ -Q < P

def Statement_admissible : Prop :=
  ∀ l T h p C q b : ℚ, 0 < l → l ≤ T → T ≤ h → 0 ≤ p → p ≤ C → C ≤ q →
    0 < b → C = b*T^3 →
    p/h^3 ≤ b ∧ b ≤ q/l^3

def Statement_clamp : Prop :=
  ∀ K r : ℚ, 0 < K → 0 < r →
    (3 < K*r^3 ↔ 3/K < r^3) ∧ (230 < K → r = 1/4 → 3 < K*r^3)

def Statement_energyinc : Prop :=
  ∀ b x y U : ℚ, 0 < b → 0 < x → x < y → U = b*(y^4-x^4)/4 →
    U = b*(y-x)*(x+y)*(x^2+y^2)/4 ∧ 0 < U

def Statement_entropyinc : Prop :=
  ∀ b x y A B S : ℚ, 0 < b → 0 < x → x < y →
    A = b*x^3 → B = b*y^3 → S = b*(y^3-x^3)/3 →
    S = (B-A)/3 ∧ S = b*(y-x)*(x^2+x*y+y^2)/3 ∧ 0 < S

def Statement_quadrature : Prop :=
  ∀ b x y U L : ℚ, 0 < b → 0 < x → x < y →
    U = b*(y^4-x^4)/4 → L = (y-x)*(b*x^3+b*y^3)/2 →
    L-U = b*(y-x)^3*(x+y)/4 ∧ 0 < L-U ∧ L-U ≤ b*(y-x)^3*y/2

def Statement_simpson : Prop :=
  ∀ x y b c : ℚ, 0 < x → x < y → 0 < b → 0 < c →
    (y-x)*(b*x^3+4*b*((x+y)/2)^3+b*y^3)/6 = b*(y^4-x^4)/4 ∧
    (y-x)*(c*x^4+4*c*((x+y)/2)^4+c*y^4)/6-c*(y^5-x^5)/5 = c*(y-x)^5/120 ∧
    0 < c*(y-x)^5/120

def Statement_cpdiff : Prop :=
  ∀ T V k a D W : ℚ, 0 < T → 0 < V → 0 < k → D*k = T*V*(3*a)^2 → W*k = T*V*a^2 →
    D = 9*W ∧ 0 ≤ W ∧ W ≤ D ∧ (W = D ↔ a = 0)

def Statement_optical : Prop :=
  ∀ n A B : ℚ, 1 ≤ n → A = 3/(3*n) → B = (3*n-3)/(3*n) →
    A = 1/n ∧ A+B = 1 ∧ 0 < A ∧ 0 ≤ B ∧ (B = 0 ↔ n = 1)

def Statement_thinfilm : Prop :=
  ∀ a b x y : ℚ, 0 < a → 0 < b → 0 < x → x < y → a*x^2 = b*x^3 →
    (a*y^2)/(a*x^2) = (y/x)^2 ∧ (b*y^3)/(b*x^3) = (y/x)^3 ∧ a*y^2 < b*y^3

def Statement_finitering : Prop :=
  ∀ L k q Q D : ℚ, 0 < L → 0 < k → 0 < q → q < D →
    q*L = k → Q*(2*L) = k →
    L^3*q^3 = k^3 ∧ Q = q/2 ∧ (Q/D)^3 = (q/D)^3/8 ∧ 0 < (q/D)^3 ∧ (q/D)^3 < 1

def Statement_mixture : Prop :=
  ∀ a b w M E : ℚ, 0 < a → a < b → 0 < w → w < 1 →
    M = w*a+(1-w)*b → E = w/a^3+(1-w)/b^3 →
    0 < M ∧ E*a^3*b^3 = w*b^3+(1-w)*a^3 ∧ 1/M^3 < E

end
end LeapLib.Source.debye408
