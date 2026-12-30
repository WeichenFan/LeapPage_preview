import LeapLib.Compiler.LawGraph

/-!
# Validation of one explicit KernelIR step

The source has an independent value namespace. Each term, including a leaf, gets a
source index. Operands point backwards. A certificate proposes an absolute target
slot for each source index. The checker verifies the complete source computation,
ordered outputs and guard sequence. No topological numbering agreement is assumed.
The theorem concerns real values after expansion to the primitives below.
-/

namespace LeapLib.Law.KernelIR

inductive Term where
  | state (i : Nat)
  | inp (i : Nat)
  | act (i : Nat)
  | lit (bits : Nat) (p : Int) (q : Nat)
  | una (o : Una) (i : Nat)
  | bin (o : Bin) (i j : Nat)
  | ite (c : Cmp) (i j x y : Nat)
  deriving Repr

structure Source where
  nState : Nat
  nInp : Nat
  nAct : Nat
  terms : List Term
  outs : List Nat
  guards : List Guard
  deriving Repr

open Classical in
private noncomputable def selectR (c : Cmp) (a b x y : ℝ) : ℝ :=
  if c.onReal a b then x else y

noncomputable def evalTerm (p : Source) (s u : Nat → ℝ) (v : List ℝ) : Term → ℝ
  | .state i => s i
  | .inp i => u i
  | .act i => u (p.nInp + i)
  | .lit _ a b => (a : ℝ) / (b : ℝ)
  | .una op i => op.onReal (v.getD i 0)
  | .bin op i j => op.onReal (v.getD i 0) (v.getD j 0)
  | .ite c i j x y =>
      selectR c (v.getD i 0) (v.getD j 0) (v.getD x 0) (v.getD y 0)

noncomputable def evalFrom (p : Source) (s u : Nat → ℝ) : List Term → List ℝ → List ℝ
  | [], v => v
  | t :: ts, v => evalFrom p s u ts (v ++ [evalTerm p s u v t])

noncomputable def Source.values (p : Source) (s u : Nat → ℝ) : List ℝ :=
  evalFrom p s u p.terms []

noncomputable def Source.stepR (p : Source) (u s : Nat → ℝ) (j : Nat) : ℝ :=
  (p.values s u).getD (p.outs.getD j 0) 0

def Source.okR (p : Source) (u s : Nat → ℝ) : Prop :=
  ∀ t ∈ p.guards, t.c.onReal ((p.values s u).getD t.a 0) ((p.values s u).getD t.b 0)

private def atNode (g : Graph) (k : Nat) (n : Node) : Bool :=
  decide (g.base ≤ k) && decide (g.nodes[k - g.base]? = some n)

private def commutes : Bin → Bool
  | .sub => false
  | _ => true

private def checkTerm (p : Source) (g : Graph) (v : List Nat) (k : Nat) : Term → Bool
  | .state i => decide (i < p.nState) && decide (k = i)
  | .inp i => decide (i < p.nInp) && decide (k = g.nState + i)
  | .act i => decide (i < p.nAct) && decide (k = g.nState + (p.nInp + i))
  | .lit w a b =>
      (decide (0 < b) && decide (w < 2^64)) && atNode g k (.lit w a b)
  | .una op i => decide (i < v.length) && atNode g k (.una op (v.getD i 0))
  | .bin op i j =>
      (decide (i < v.length) && decide (j < v.length)) &&
        (atNode g k (.bin op (v.getD i 0) (v.getD j 0)) ||
          (commutes op && atNode g k (.bin op (v.getD j 0) (v.getD i 0))))
  | .ite c i j x y =>
      ((decide (i < v.length) && decide (j < v.length)) &&
       (decide (x < v.length) && decide (y < v.length))) &&
        atNode g k (.ite c (v.getD i 0) (v.getD j 0) (v.getD x 0) (v.getD y 0))

private def checkFrom (p : Source) (g : Graph) : List Term → List Nat → List Nat → Bool
  | [], [], _ => true
  | t :: ts, k :: ks, v => checkTerm p g v k t && checkFrom p g ts ks (v ++ [k])
  | _, _, _ => false

private def mapped (ids : List Nat) (c : Guard) : Guard :=
  ⟨c.c, ids.getD c.a 0, ids.getD c.b 0⟩

/-- Check a proposed source-to-graph correspondence without evaluating real numbers. -/
def check (p : Source) (g : Graph) (ids : List Nat) : Bool :=
  (g.wf && (decide (p.nState = g.nState) && decide (p.nInp + p.nAct = g.nInp))) &&
    ((decide (0 < p.nState) && checkFrom p g p.terms ids []) &&
      ((p.outs.all (fun i => decide (i < ids.length)) &&
        decide (p.outs.map (fun i => ids.getD i 0) = g.outs)) &&
       (p.guards.all (fun c => decide (c.a < ids.length) && decide (c.b < ids.length)) &&
        decide (p.guards.map (mapped ids) = g.guards))))

private theorem lookup (f : Nat → ℝ) (v : List Nat) {i : Nat} (h : i < v.length) :
    (v.map f).getD i 0 = f (v.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getD_eq_getElem _ _ h]

private theorem atNode_sound {g : Graph} (hw : g.wf = true) (s u : Nat → ℝ)
    {k : Nat} {n : Node} (h : atNode g k n = true) :
    g.valR s u k = nodeR (g.valR s u) n := by
  simp only [atNode, Bool.and_eq_true, decide_eq_true_eq] at h
  have e := Graph.valR_node hw s u h.2
  rw [Nat.add_sub_of_le h.1] at e
  exact e

private theorem swap_real {op : Bin} (h : commutes op = true) (a b : ℝ) :
    op.onReal a b = op.onReal b a := by
  cases op <;> simp_all [commutes, Bin.onReal, add_comm, mul_comm, max_comm, min_comm]

private theorem term_sound {p : Source} {g : Graph} (hw : g.wf = true)
    (hs : p.nState = g.nState) (hi : p.nInp + p.nAct = g.nInp)
    (s u : Nat → ℝ) {v : List Nat} {k : Nat} {t : Term}
    (h : checkTerm p g v k t = true) :
    evalTerm p s u (v.map (g.valR s u)) t = g.valR s u k := by
  cases t with
  | state i =>
      simp only [checkTerm, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [evalTerm, h.2, Graph.valR_state hw s u (show i < g.nState by omega)]
  | inp i =>
      simp only [checkTerm, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [evalTerm, h.2, Graph.valR_inp hw s u (show i < g.nInp by omega)]
  | act i =>
      simp only [checkTerm, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [evalTerm, h.2, Graph.valR_inp hw s u (show p.nInp + i < g.nInp by omega)]
  | lit w a b =>
      simp only [checkTerm, Bool.and_eq_true] at h
      rw [atNode_sound hw s u h.2, nodeR, evalTerm]
  | una op i =>
      simp only [checkTerm, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [atNode_sound hw s u h.2, nodeR, evalTerm, lookup _ _ h.1]
  | bin op i j =>
      simp only [checkTerm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rw [evalTerm, lookup _ _ h.1.1, lookup _ _ h.1.2]
      rcases h.2 with direct | swapped
      · rw [atNode_sound hw s u direct, nodeR]
      · rw [atNode_sound hw s u swapped.2, nodeR]
        exact swap_real swapped.1 _ _
  | ite c i j x y =>
      simp only [checkTerm, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [evalTerm, lookup _ _ h.1.1.1, lookup _ _ h.1.1.2, lookup _ _ h.1.2.1,
          lookup _ _ h.1.2.2, atNode_sound hw s u h.2, nodeR, selectR]

private theorem from_sound {p : Source} {g : Graph} (hw : g.wf = true)
    (hs : p.nState = g.nState) (hi : p.nInp + p.nAct = g.nInp)
    (s u : Nat → ℝ) (ts : List Term) (ks v : List Nat)
    (h : checkFrom p g ts ks v = true) :
    evalFrom p s u ts (v.map (g.valR s u)) = (v ++ ks).map (g.valR s u) := by
  induction ts generalizing ks v with
  | nil =>
      cases ks with
      | nil => simp [evalFrom]
      | cons => simp [checkFrom] at h
  | cons t ts ih =>
      cases ks with
      | nil => simp [checkFrom] at h
      | cons k ks =>
          simp only [checkFrom, Bool.and_eq_true] at h
          rw [evalFrom, term_sound hw hs hi s u h.1]
          simpa [List.append_assoc] using ih ks (v ++ [k]) h.2

/-- Intermediate values include all shared terms, whether or not an output uses them. -/
theorem values_eq (p : Source) (g : Graph) (ids : List Nat) (h : check p g ids = true)
    (s u : Nat → ℝ) : p.values s u = ids.map (g.valR s u) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa [Source.values] using from_sound h.1.1 h.1.2.1 h.1.2.2 s u p.terms ids [] h.2.1.2

structure Corresponds (p : Source) (g : Graph) : Prop where
  wf : g.wf = true
  states : p.nState = g.nState
  inputs : p.nInp + p.nAct = g.nInp
  outputs : p.outs.length = p.nState
  guards : p.guards.length = g.guards.length
  step : ∀ (s u : Nat → ℝ) (j : Nat), j < p.nState → p.stepR u s j = g.stepR u s j
  ok : ∀ s u : Nat → ℝ, p.okR u s ↔ g.okR u s

theorem sound (p : Source) (g : Graph) (ids : List Nat) (h : check p g ids = true) :
    Corresponds p g := by
  have val := values_eq p g ids h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hw, hs, hi⟩, _, ⟨ho, eo⟩, hg, eg⟩ := h
  have len : p.outs.length = p.nState := by
    have e := congrArg List.length eo
    rw [List.length_map, Graph.wf_outs hw, ← hs] at e
    exact e
  refine ⟨hw, hs, hi, len, ?_, ?_, ?_⟩
  · simpa only [List.length_map] using congrArg List.length eg
  · intro s u j hj
    have hj' : j < p.outs.length := by omega
    have key : p.outs.getD j 0 = p.outs[j] := List.getD_eq_getElem _ _ hj'
    have slot : g.outs.getD j 0 = ids.getD p.outs[j] 0 := by
      rw [← eo, List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
    unfold Source.stepR Graph.stepR
    rw [val s u, key, slot]
    exact lookup _ _ (ho _ (List.getElem_mem hj'))
  · intro s u
    unfold Source.okR Graph.okR
    rw [val s u, ← eg]
    constructor
    · intro hsrc t ht
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      have e := hsrc c hc
      rw [lookup _ _ (hg c hc).1, lookup _ _ (hg c hc).2] at e
      exact e
    · intro htgt c hc
      rw [lookup _ _ (hg c hc).1, lookup _ _ (hg c hc).2]
      exact htgt (mapped ids c) (List.mem_map.mpr ⟨c, hc, rfl⟩)

end LeapLib.Law.KernelIR
