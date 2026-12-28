import LeapLib.Research.Source.Generated.abrasion570

namespace LeapLib.Source.abrasion570
noncomputable section

theorem product : Statement_product := by
  intro V I F E hv hi hf hb he
  rw [he]
  have hvI := mul_nonneg hv hi
  have hz : V*I*F = 0 ↔ V = 0 ∨ I = 0 ∨ F = 0 := by
    rw [mul_eq_zero,mul_eq_zero,or_assoc]
  refine ⟨mul_nonneg hvI hf,?_,?_,hz⟩
  · linarith only [mul_le_mul_of_nonneg_left hb hvI]
  · constructor
    · intro hp
      have hn : ¬ (V = 0 ∨ I = 0 ∨ F = 0) := fun h => hp.ne' (hz.mpr h)
      exact ⟨lt_of_le_of_ne hv (fun h => hn (Or.inl h.symm)),
             lt_of_le_of_ne hi (fun h => hn (Or.inr (Or.inl h.symm))),
             lt_of_le_of_ne hf (fun h => hn (Or.inr (Or.inr h.symm)))⟩
    · rintro ⟨a,b,c⟩
      exact mul_pos (mul_pos a b) c

theorem supply : Statement_supply := by
  intro S C F hc hs hl hf
  have hu : S/C ≤ 1 := (div_le_iff₀ hc).2 (by linarith only [hl])
  have he : S = C*(1-F) := by
    rw [hf]
    have h : S/C*C = S := (eq_div_iff hc.ne').1 rfl
    linarith only [h]
  refine ⟨by linarith only [hf,hu],by linarith only [hf,div_nonneg hs hc.le],he,?_,?_⟩
  · constructor
    · intro h
      rw [h] at he
      linarith only [he]
    · intro h
      rw [hf,h,div_self hc.ne',sub_self]
  · constructor
    · intro h
      rw [h] at he
      linarith only [he]
    · intro h
      rw [hf,h,zero_div,sub_zero]

theorem clipping : Statement_clipping := by
  intro S C V I hc hs hv hi
  have h : 1 < S/C := (lt_div_iff₀ hc).2 (by linarith only [hs])
  have ht := sub_neg.mpr h
  refine ⟨ht,mul_neg_of_pos_of_neg (mul_pos hv hi) ht,by norm_num,?_⟩
  apply max_eq_left
  norm_num

theorem normal : Statement_normal := by
  intro S C v a W L x A E hc hs hl hv ha hw hL hx hA he
  have hd : 0 < 2*a*W*L := mul_pos (mul_pos (mul_pos (by norm_num) ha) hw) hL
  have hp : 0 < A := by
    rw [hA]
    exact div_pos (mul_pos (pow_pos hv 2) hc) hd
  have h0 : 0 ≤ x := by
    rw [hx]
    exact div_nonneg hs hc.le
  have h1 : x ≤ 1 := by
    rw [hx,div_le_iff₀ hc]
    linarith only [hl]
  have eq : E = A*x*(1-x) := by
    have he' := (eq_div_iff hd.ne').1 he
    have ha' := (eq_div_iff hd.ne').1 hA
    have hx' := (eq_div_iff hc.ne').1 hx
    rw [← hx,← hx'] at he'
    apply mul_right_cancel₀ hd.ne'
    linarith only [he',congrArg (fun z : ℚ => z*x*(1-x)) ha']
  refine ⟨h0,h1,hp,eq,?_,?_⟩
  · rw [eq]
    exact mul_nonneg (mul_nonneg hp.le h0) (sub_nonneg.mpr h1)
  · apply (div_eq_iff hp.ne').2
    linarith only [eq]

theorem peak : Statement_peak := by
  intro x hx hu
  have he : 1/4-x*(1-x) = (x-1/2)^2 := by ring
  refine ⟨mul_nonneg hx (sub_nonneg.mpr hu),he,?_,?_,?_⟩
  · linarith only [he,sq_nonneg (x-1/2)]
  · constructor
    · intro h
      by_contra bad
      linarith only [h,he,sq_pos_of_ne_zero (sub_ne_zero.mpr bad)]
    · intro h
      rw [h]
      norm_num
  · rw [mul_eq_zero,sub_eq_zero,show (1 = x) ↔ x = 1 from eq_comm]

theorem symmetry : Statement_symmetry := by
  intro x y hn
  have he : x*(1-x)-y*(1-y) = (x-y)*(1-x-y) := by ring
  refine ⟨he,?_,by norm_num⟩
  constructor
  · intro h
    have hz : (x-y)*(1-x-y) = 0 := by linarith only [h,he]
    linarith only [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)]
  · intro h
    rw [show 1-x-y = 0 by linarith only [h],mul_zero] at he
    exact sub_eq_zero.mp he

theorem slope : Statement_slope := by
  intro x y h
  have he : y*(1-y)-x*(1-x) = (y-x)*(1-x-y) := by ring
  have hp := sub_pos.mpr h
  have up : x+y < 1 → x*(1-x) < y*(1-y) := by
    intro h1
    have ha : 0 < 1-x-y := by linarith only [h1]
    linarith only [he,mul_pos hp ha]
  refine ⟨he,?_,?_,⟨?_,up⟩⟩
  · intro h1
    exact up (by linarith only [h,h1])
  · intro h1
    have ha : 1-x-y < 0 := by linarith only [h,h1]
    linarith only [he,mul_neg_of_pos_of_neg hp ha]
  · intro h1
    by_contra bad
    have ha : 0 ≤ -(1-x-y) := by linarith only [le_of_not_gt bad]
    linarith only [h1,he,mul_nonneg hp.le ha]

theorem sensitivity : Statement_sensitivity := by
  intro x t
  refine ⟨by ring,?_⟩
  intro hx
  rw [hx]
  have he : (1/2+t)*(1-(1/2+t))-1/2*(1-1/2) = -t^2 := by ring
  refine ⟨he,?_⟩
  constructor
  · intro h hn
    rw [hn] at h
    linarith only [h]
  · intro hn
    linarith only [he,sq_pos_of_ne_zero hn]

theorem trade : Statement_trade := by
  intro V I F hv hi hf hb
  refine ⟨by linarith only [hi],by linarith only [hf],by linarith only [hb],
          mul_nonneg (mul_nonneg hv hi) hf,by ring,by ring,?_⟩
  constructor
  · rintro ⟨_,h⟩
    linarith only [h]
  · intro h
    exact ⟨by linarith only [hf],by linarith only [h]⟩

theorem velocity : Statement_velocity := by
  intro c v w hc hv hw
  have hp := mul_pos hc (pow_pos hv 2)
  have hd := mul_pos hc (mul_pos (sub_pos.mpr hw) (add_pos (lt_trans hv hw) hv))
  refine ⟨hp,by linarith only [hd],?_,by ring,by linarith only [hv]⟩
  rw [div_pow]
  exact (div_eq_div_iff hp.ne' (pow_pos hv 2).ne').2 (by ring)

theorem partition : Statement_partition := by
  intro m v e hm hv he hu
  let K := m*v^2/2
  let R := m*(e*v)^2/2
  have hp : 0 < K := div_pos (mul_pos hm (pow_pos hv 2)) (by norm_num)
  have h : R = e^2*K := by
    dsimp only [R,K]
    ring
  have hr : R/K = e^2 := (div_eq_iff hp.ne').2 h
  have hd : (K-R)/K = 1-e^2 := by
    apply (div_eq_iff hp.ne').2
    linarith only [h]
  refine ⟨hp,mul_nonneg he hv.le,?_,h,hr,hd,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hu hv.le]
  · change R/K+(K-R)/K = 1
    linarith only [hr,hd]

theorem bound : Statement_bound := by
  intro K e hk he hu
  let D := K*(1-e^2)
  have hf : D = K*(1-e)*(1+e) := by
    dsimp only [D]
    ring
  have hp : 0 < 1+e := by linarith only [he]
  change 0 ≤ D ∧ D ≤ K ∧ (D = 0 ↔ e = 1) ∧ (D = K ↔ e = 0)
  refine ⟨?_,?_,?_,?_⟩
  · rw [hf]
    exact mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hu)) hp.le
  · linarith only [hf,mul_nonneg hk.le (sq_nonneg e)]
  · constructor
    · intro hz
      by_contra bad
      have hh := sub_pos.mpr (lt_of_le_of_ne hu bad)
      linarith only [hz,hf,mul_pos (mul_pos hk hh) hp]
    · intro h1
      rw [hf,h1]
      ring
  · constructor
    · intro h
      by_contra bad
      linarith only [h,hf,mul_pos hk (sq_pos_of_ne_zero bad)]
    · intro h
      rw [hf,h]
      ring

theorem difference : Statement_difference := by
  intro K e f hk he h hf
  have hp : 0 < f+e := by linarith only [he,h]
  have hh : 0 ≤ 1-f^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ 1+f by linarith only [he,h])]
  refine ⟨by ring,mul_nonneg hk.le hh,?_,?_⟩
  · linarith only [mul_pos (mul_pos hk (sub_pos.mpr h)) hp]
  · linarith only [mul_nonneg hk.le (sq_nonneg e)]

theorem quantity : Statement_quantity := by
  intro K V e hk hv he hu
  let D := K*(1-e^2)
  have ep : 0 < 1+e := by linarith only [he]
  have hd : D = K*(1-e)*(1+e) := by
    dsimp only [D]
    ring
  have pos : e < 1 → 0 < D := by
    intro h
    rw [hd]
    exact mul_pos (mul_pos hk (sub_pos.mpr h)) ep
  have zero : e = 1 → D = 0 := by
    intro h
    rw [hd,h]
    ring
  refine ⟨div_nonneg hv hk.le,⟨?_,zero⟩,?_,?_⟩
  · intro hz
    by_contra bad
    exact (pos (lt_of_le_of_ne hu bad)).ne' hz
  · intro h
    have hp := pos h
    have hx : V/D*D = V := (eq_div_iff hp.ne').1 rfl
    have ha : V/K = (V/D)*(1-e^2) := by
      apply (div_eq_iff hk.ne').2
      calc
        V = V/D*D := hx.symm
        _ = V/D*(1-e^2)*K := by
          rw [hd]
          ring
    refine ⟨hp,ha,?_⟩
    change V/K ≤ V/D
    linarith only [ha,mul_nonneg (div_nonneg hv hp.le) (sq_nonneg e)]
  · intro h hv' t
    change t*D ≠ V
    rw [zero h,mul_zero]
    exact hv'.ne

theorem units : Statement_units := by
  intro K V B hk hv hb
  have hp : 0 < B := by
    rw [hb]
    exact mul_pos (by norm_num) hv
  have hc : (0 : ℚ) < 1000000000 := by norm_num
  have hx : V/K*K = V := (eq_div_iff hk.ne').1 rfl
  have hy : K/V*V = K := (eq_div_iff hv.ne').1 rfl
  refine ⟨hp,?_,?_,?_,by norm_num⟩
  · apply (div_eq_iff hk.ne').2
    linarith only [hb,hx]
  · apply (div_eq_div_iff hp.ne' hc.ne').2
    rw [hb]
    linarith only [hy]
  · have hx' : B/K*K = B := (eq_div_iff hk.ne').1 rfl
    have hy' : K/B*B = K := (eq_div_iff hp.ne').1 rfl
    apply mul_right_cancel₀ hp.ne'
    linarith only [hx',congrArg (fun z : ℚ => B/K*z) hy']

theorem count : Statement_count := by
  intro n m V W x y hn hm hx hy
  have hx' := (eq_div_iff hn.ne').1 hx
  have hy' := (eq_div_iff hm.ne').1 hy
  refine ⟨?_,?_⟩
  · rw [← hx',← hy',mul_comm x n,mul_comm y m]
  · rw [div_eq_iff (add_pos hn hm).ne']
    constructor
    · intro h
      have h0 : (n-m)*(x-y) = 0 := by linarith only [hx',hy',h]
      rcases mul_eq_zero.mp h0 with h1|h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (sub_eq_zero.mp h2)
    · rintro (h1|h2)
      · rw [← hx',← hy',h1]
        ring
      · rw [← hx',← hy',h2]
        ring

theorem repetition : Statement_repetition := by
  intro u v
  have h : u^2+v^2 = 2*((u+v)/2)^2+(u-v)^2/2 := by ring
  refine ⟨h,by linarith only [h,sq_nonneg (u-v)],?_,by norm_num⟩
  constructor
  · intro he
    by_contra bad
    linarith only [he,h,sq_pos_of_ne_zero (sub_ne_zero.mpr bad)]
  · intro he
    rw [he]
    ring

theorem volume : Statement_volume := by
  intro N T t K hn ht hp hk he
  have hprod := mul_pos hn hp
  refine ⟨div_pos ht hn,(eq_div_iff (mul_pos hn hk).ne').2 (by linarith only [he]),
          (eq_div_iff hprod.ne').2 (by linarith only [he]),
          (eq_div_iff hn.ne').2 (by linarith only [he]),?_⟩
  intro s hs
  refine ⟨mul_pos hs hp,div_pos hk hs,?_,?_⟩
  · have h : K/s*s = K := (eq_div_iff hs.ne').1 rfl
    linarith only [he,congrArg (fun z : ℚ => N*t*z) h]
  · intro h1 h
    apply h1
    exact mul_right_cancel₀ hp.ne' (by linarith only [h])

theorem fit : Statement_fit := by
  intro K L V W hk hl
  let D := K^2+L^2
  let t := (K*V+L*W)/D
  let J : ℚ → ℚ := fun s => (s*K-V)^2+(s*L-W)^2
  have hd : 0 < D := add_pos (pow_pos hk 2) (pow_pos hl 2)
  have ht : t*D = K*V+L*W := (eq_div_iff hd.ne').1 rfl
  refine ⟨hd,ht,?_⟩
  intro s
  have h : J s-J t = D*(s-t)^2 := by
    have hx := congrArg (fun z : ℚ => z*(s-t)) ht
    dsimp only [J,D] at hx ⊢
    linarith only [hx]
  change J s-J t = D*(s-t)^2 ∧ J t ≤ J s ∧ (J t = J s ↔ s = t)
  refine ⟨h,?_,?_⟩
  · linarith only [h,mul_nonneg hd.le (sq_nonneg (s-t))]
  · constructor
    · intro he
      by_contra bad
      linarith only [he,h,mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))]
    · intro he
      rw [he]

theorem ratio : Statement_ratio := by
  intro K L V W hk hl
  let a := V/K
  let b := W/L
  let t := (V+W)/(K+L)
  have ha : a*K = V := (eq_div_iff hk.ne').1 rfl
  have hb : b*L = W := (eq_div_iff hl.ne').1 rfl
  have ht : t*(K+L) = V+W := (eq_div_iff (add_pos hk hl).ne').1 rfl
  have he : 2*(K+L)*((a+b)/2-t) = (L-K)*(a-b) := by
    linarith only [ha,hb,ht]
  refine ⟨he,?_⟩
  change (a+b)/2 = t ↔ K = L ∨ a = b
  constructor
  · intro h
    rw [h,sub_self,mul_zero] at he
    rcases mul_eq_zero.mp he.symm with h1|h2
    · exact Or.inl (sub_eq_zero.mp h1).symm
    · exact Or.inr (sub_eq_zero.mp h2)
  · intro h
    have hx : (L-K)*(a-b) = 0 := by
      rcases h with h1|h2
      · rw [h1,sub_self,zero_mul]
      · rw [h2,sub_self,mul_zero]
    have hp := mul_pos (show (0 : ℚ) < 2 by norm_num) (add_pos hk hl)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (he.trans hx)).resolve_left hp.ne')

theorem quadratic : Statement_quadratic := by
  intro A K L ha hk hkl
  let t := (A*K^2)/K
  have hl := lt_trans hk hkl
  have ht : t = A*K := (div_eq_iff hk.ne').2 (by ring)
  change t = A*K ∧ t*K = A*K^2 ∧ t*L-A*L^2 = -A*L*(L-K) ∧
    t*L-A*L^2 < 0 ∧ t < (A*L^2)/L
  rw [ht]
  refine ⟨rfl,by ring,by ring,?_,?_⟩
  · linarith only [mul_pos (mul_pos ha hl) (sub_pos.mpr hkl)]
  · rw [lt_div_iff₀ hl]
    linarith only [mul_pos (mul_pos ha hl) (sub_pos.mpr hkl)]

theorem bias : Statement_bias := by
  intro K L V W hk hl hv hw
  have hp := div_pos hv hk
  refine ⟨hp,div_pos hw hl,?_,?_⟩
  · constructor
    · rintro ⟨t,_,h1,h2⟩
      rw [← h1,← h2]
      ring
    · intro h
      have ha : V/K*K = V := (eq_div_iff hk.ne').1 rfl
      have hb : V/K = W/L := (div_eq_div_iff hk.ne' hl.ne').2 h
      exact ⟨V/K,hp,ha,(eq_div_iff hl.ne').1 hb⟩
  · intro t h1 h2
    exact ⟨(eq_div_iff hk.ne').2 h1,(eq_div_iff hl.ne').2 h2⟩

theorem limits : Statement_limits := by
  intro K L V W t d hk hl hx hy
  let x := t*K-V
  let y := t*L-W
  let q := V*L-W*K
  have he : q = K*y-L*x := by
    dsimp only [x,y,q]
    ring
  obtain ⟨xa,xb⟩ := abs_le.mp hx
  obtain ⟨ya,yb⟩ := abs_le.mp hy
  have x0 : -d ≤ x := xa
  have x1 : x ≤ d := xb
  have y0 : -d ≤ y := ya
  have y1 : y ≤ d := yb
  have xx := mul_le_mul_of_nonneg_left x0 hl.le
  have xy := mul_le_mul_of_nonneg_left x1 hl.le
  have yx := mul_le_mul_of_nonneg_left y0 hk.le
  have yy := mul_le_mul_of_nonneg_left y1 hk.le
  change 0 ≤ d ∧ |q| ≤ d*(K+L) ∧
    (|q| = d*(K+L) ↔ (x = -d ∧ y = d) ∨ (x = d ∧ y = -d))
  refine ⟨by linarith only [x0,x1],?_,?_⟩
  · apply abs_le.mpr
    exact ⟨by linarith only [he,xy,yx],by linarith only [he,xx,yy]⟩
  · constructor
    · intro h
      by_cases hq : 0 ≤ q
      · rw [abs_of_nonneg hq] at h
        left
        constructor
        · by_contra bad
          have hp := mul_lt_mul_of_pos_left (lt_of_le_of_ne x0 (Ne.symm bad)) hl
          linarith only [h,he,hp,yy]
        · by_contra bad
          have hp := mul_lt_mul_of_pos_left (lt_of_le_of_ne y1 bad) hk
          linarith only [h,he,hp,xx]
      · rw [abs_of_neg (lt_of_not_ge hq)] at h
        right
        constructor
        · by_contra bad
          have hp := mul_lt_mul_of_pos_left (lt_of_le_of_ne x1 bad) hl
          linarith only [h,he,hp,yx]
        · by_contra bad
          have hp := mul_lt_mul_of_pos_left (lt_of_le_of_ne y0 (Ne.symm bad)) hk
          linarith only [h,he,hp,xy]
    · have hp := mul_nonneg (show 0 ≤ d by linarith only [x0,x1]) (add_pos hk hl).le
      rintro (⟨hx',hy'⟩|⟨hx',hy'⟩)
      · rw [hx',hy'] at he
        rw [show q = d*(K+L) by linarith only [he],abs_of_nonneg hp]
      · rw [hx',hy'] at he
        rw [show q = -(d*(K+L)) by linarith only [he],abs_neg,abs_of_nonneg hp]

theorem crossover : Statement_crossover := by
  intro K L V W hk hl
  let t := (V+W)/(K+L)
  let z := (K*W-L*V)/(K+L)
  let J : ℚ → ℚ := fun s => max (|s*K-V|) (|s*L-W|)
  have hd := add_pos hk hl
  have ht : t*(K+L) = V+W := (eq_div_iff hd.ne').1 rfl
  have hx : t*K-V = z := by
    apply (eq_div_iff hd.ne').2
    linarith only [congrArg (fun w : ℚ => K*w) ht]
  have hy : t*L-W = -z := by linarith only [ht,hx]
  have hj : J t = |z| := by
    dsimp only [J]
    rw [hx,hy,abs_neg,max_self]
  refine ⟨hx,hy,hj,?_,?_⟩
  · change J t = 0 ↔ V*L = W*K
    rw [hj,abs_eq_zero]
    have hz : z*(K+L) = K*W-L*V := (eq_div_iff hd.ne').1 rfl
    constructor
    · intro h
      rw [h] at hz
      linarith only [hz]
    · intro h
      exact (mul_eq_zero.mp (show z*(K+L) = 0 by linarith only [hz,h])).resolve_right hd.ne'
  · intro s
    change J t ≤ J s ∧ (J s = J t ↔ s = t)
    have ha : |s*K-V| ≤ J s := le_max_left _ _
    have hb : |s*L-W| ≤ J s := le_max_right _ _
    have strict : s ≠ t → J t < J s := by
      intro hn
      rw [hj]
      rcases lt_or_gt_of_ne hn with h|h
      · by_cases hz : 0 ≤ z
        · rw [abs_of_nonneg hz]
          linarith only [hy,mul_lt_mul_of_pos_right h hl,neg_le_abs (s*L-W),hb]
        · rw [abs_of_neg (lt_of_not_ge hz)]
          linarith only [hx,mul_lt_mul_of_pos_right h hk,neg_le_abs (s*K-V),ha]
      · by_cases hz : 0 ≤ z
        · rw [abs_of_nonneg hz]
          linarith only [hx,mul_lt_mul_of_pos_right h hk,le_abs_self (s*K-V),ha]
        · rw [abs_of_neg (lt_of_not_ge hz)]
          linarith only [hy,mul_lt_mul_of_pos_right h hl,le_abs_self (s*L-W),hb]
    by_cases he : s = t
    · rw [he]
      exact ⟨le_rfl,⟨fun _ => rfl,fun _ => rfl⟩⟩
    · exact ⟨(strict he).le,⟨fun eq => False.elim ((strict he).ne' eq),fun eq => False.elim (he eq)⟩⟩

end
end LeapLib.Source.abrasion570
