module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Part I, Section 2. Spanning trees and the MWIST relaxation

Edge coordinates are indexed by unordered pairs. Coordinates outside the edge set are
zero throughout the spanning tree polytope. All graphs in the definition of a spanning
tree have the original vertex type, including isolated vertices.
-/

@[expose] public section
namespace MWISTMLST
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The actual edges of the simple graph. -/
def edges (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical exact G.edgeFinset

/-- Edge sets of the spanning trees of the graph. -/
def trees (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical exact (edges G).powerset.filter fun S =>
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsTree ∧ edges H = S

theorem mem_trees {G : SimpleGraph V} {T : Finset (Sym2 V)} :
    T ∈ trees G ↔ ∃ H : SimpleGraph V, H ≤ G ∧ H.IsTree ∧ edges H = T := by
  classical
  simp only [trees, mem_filter, mem_powerset]
  refine and_iff_right_of_imp ?_
  rintro ⟨H, hle, _, rfl⟩
  exact SimpleGraph.edgeFinset_mono hle

theorem trees_nonempty {G : SimpleGraph V} (hG : G.Connected) : (trees G).Nonempty := by
  obtain ⟨H, hle, ht⟩ := hG.exists_isTree_le
  exact ⟨edges H, mem_trees.mpr ⟨H, hle, ht, rfl⟩⟩

theorem tree_subset {G : SimpleGraph V} {T : Finset (Sym2 V)} (ht : T ∈ trees G) :
    T ⊆ edges G := by
  classical
  obtain ⟨H, hle, _, rfl⟩ := mem_trees.mp ht
  exact SimpleGraph.edgeFinset_mono hle

theorem tree_card {G : SimpleGraph V} {T : Finset (Sym2 V)} (ht : T ∈ trees G) :
    T.card = Fintype.card V - 1 := by
  classical
  obtain ⟨H, _, htree, rfl⟩ := mem_trees.mp ht
  change H.edgeFinset.card = _
  have := htree.card_edgeFinset
  omega

/-- Edges in a finite set incident to a vertex. -/
def incident (S : Finset (Sym2 V)) (v : V) := S.filter fun e => v ∈ e

def degree (S : Finset (Sym2 V)) (v : V) := (incident S v).card

theorem degree_edges (H : SimpleGraph V) (v : V) [DecidableRel H.Adj] :
    degree (edges H) v = H.degree v := by
  classical
  have h : incident (edges H) v = H.incidenceFinset v := by
    rw [H.incidenceFinset_eq_filter]
    ext e
    simp [incident, edges]
  rw [degree, h, H.card_incidenceFinset_eq_degree]

theorem tree_degree_pos {G : SimpleGraph V} {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (hn : 2 ≤ Fintype.card V) (v : V) : 0 < degree T v := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨H, _, htree, rfl⟩ := mem_trees.mp ht
  rw [degree_edges]
  exact htree.connected.preconnected.degree_pos_of_nontrivial v

def internal (T : Finset (Sym2 V)) : Finset V := univ.filter fun v => 2 ≤ degree T v

def leaves (T : Finset (Sym2 V)) : Finset V := univ.filter fun v => degree T v = 1

def internalWeight (w : V → ℝ) (T : Finset (Sym2 V)) := ∑ v ∈ internal T, w v

theorem internal_empty_of_small {G : SimpleGraph V} {T : Finset (Sym2 V)}
    (ht : T ∈ trees G) (hn : Fintype.card V ≤ 2) : internal T = ∅ := by
  classical
  obtain ⟨H, _, _, rfl⟩ := mem_trees.mp ht
  apply eq_empty_iff_forall_notMem.mpr
  intro v
  have hd := H.degree_lt_card_verts v
  simp only [internal, mem_filter, mem_univ, true_and, degree_edges]
  omega

/-- Tree edge incidence vector. -/
def chi (T : Finset (Sym2 V)) (e : Sym2 V) : ℝ := if e ∈ T then 1 else 0

/-- Explicit finite convex combinations of tree incidence vectors. -/
def InSTPoly (G : SimpleGraph V) (z : Sym2 V → ℝ) : Prop :=
  ∃ a : Finset (Sym2 V) → ℝ, (∀ T ∈ trees G, 0 ≤ a T) ∧ (∑ T ∈ trees G, a T) = 1 ∧
    ∀ e, z e = ∑ T ∈ trees G, a T * chi T e

theorem chi_inSTPoly {G : SimpleGraph V} {T : Finset (Sym2 V)} (ht : T ∈ trees G) :
    InSTPoly G (chi T) := by
  classical
  refine ⟨fun S => if T = S then 1 else 0, ?_, ?_, ?_⟩
  · intro S _
    by_cases h : T = S <;> simp [h]
  · simp [ht]
  · intro e
    simp [ite_mul, ht]

theorem sum_incident_chi {G : SimpleGraph V} {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (v : V) : (∑ e ∈ incident (edges G) v, chi T e) = degree T v := by
  classical
  have h : incident (edges G) v ∩ T = incident T v := by
    ext e
    simp only [incident, mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨tree_subset ht h.1, h.2⟩, h.1⟩⟩
  simp [chi, h, degree]

/-- Constraints of the fractional program in Section 2. -/
structure LPFeasible (G : SimpleGraph V) (z : Sym2 V → ℝ) (x : V → ℝ) : Prop where
  poly : InSTPoly G z
  degree_le : ∀ v, x v ≤ (∑ e ∈ incident (edges G) v, z e) - 1
  box : ∀ v, 0 ≤ x v ∧ x v ≤ 1

def obj (w x : V → ℝ) := ∑ v, w v * x v

def internalIndicator (T : Finset (Sym2 V)) (v : V) : ℝ := if 2 ≤ degree T v then 1 else 0

theorem obj_internalIndicator (w : V → ℝ) (T : Finset (Sym2 V)) :
    obj w (internalIndicator T) = internalWeight w T := by
  simp [obj, internalWeight, internal, internalIndicator, sum_filter, mul_ite]

theorem tree_lp_feasible {G : SimpleGraph V} {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (hn : 2 ≤ Fintype.card V) : LPFeasible G (chi T) (internalIndicator T) := by
  refine ⟨chi_inSTPoly ht, ?_, ?_⟩
  · intro v
    rw [sum_incident_chi ht]
    have hp : (1 : ℝ) ≤ degree T v := by exact_mod_cast tree_degree_pos ht hn v
    unfold internalIndicator
    split_ifs with hd
    · have : (2 : ℝ) ≤ degree T v := by exact_mod_cast hd
      linarith
    · linarith
  · intro v
    unfold internalIndicator
    split <;> norm_num

/-- Binary edge vectors are represented by their simple subgraph. These are the size and
induced-subset inequalities of (IP), with natural counts written without subtraction. -/
def IPForestConstraints (H : SimpleGraph V) : Prop :=
  H.edgeSet.ncard + 1 = Nat.card V ∧
  ∀ U : Set V, U.Nonempty → U ≠ Set.univ → (H.induce U).edgeSet.ncard + 1 ≤ U.ncard

omit [Fintype V] [DecidableEq V] in
theorem ipForestConstraints_iff [Finite V] (H : SimpleGraph V) :
    IPForestConstraints H ↔ H.IsTree := by
  classical
  refine ⟨fun ⟨hsize, hforest⟩ => ?_, fun ht => ⟨ht.ncard_edgeSet_add_one, ?_⟩⟩
  · apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨?_, hsize⟩
    have : Nonempty V := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card V)).1
    apply Classical.byContradiction
    intro hd
    let _ := Fintype.ofFinite H.ConnectedComponent
    have bound (c : H.ConnectedComponent) :
        c.toSimpleGraph.edgeSet.ncard + 1 ≤ c.supp.ncard := by
      apply hforest _ c.nonempty_supp
      intro hf
      exact hd { preconnected := fun a b => c.reachable_of_mem_supp (by simp [hf]) (by simp [hf]) }
    have hc := sum_le_sum (s := univ) (fun c _ => bound c)
    rw [sum_add_distrib, H.sum_connectedComponent_ncard_edgeSet,
      H.sum_connectedComponent_ncard_supp] at hc
    simp only [sum_const, card_univ, smul_eq_mul, mul_one] at hc
    have hcpos : 0 < Fintype.card H.ConnectedComponent := Fintype.card_pos
    exact hd (SimpleGraph.card_connectedComponent_eq_one_iff.mp (by
      rw [Nat.card_eq_fintype_card]
      omega))
  · intro U hU _
    have : Nonempty U := hU.to_subtype
    exact (ht.isAcyclic.induce U).ncard_edgeSet_add_one_le_card

/-- The vertex bits of (IP) are represented by a finite set. -/
def IPFeasible (G H : SimpleGraph V) (X : Finset V) : Prop :=
  H ≤ G ∧ IPForestConstraints H ∧
    ∀ v, (if v ∈ X then (1 : ℝ) else 0) ≤ (degree (edges H) v : ℝ) - 1

def optInt (G : SimpleGraph V) (w : V → ℝ) :=
  sSup ((internalWeight w) '' (↑(trees G) : Set (Finset (Sym2 V))))

def optIP (G : SimpleGraph V) (w : V → ℝ) :=
  sSup {r : ℝ | ∃ (H : SimpleGraph V) (X : Finset V),
    IPFeasible G H X ∧ r = ∑ v ∈ X, w v}

def optLP (G : SimpleGraph V) (w : V → ℝ) :=
  sSup {r : ℝ | ∃ z x, LPFeasible G z x ∧ obj w x = r}

theorem tree_weight_le_optInt {G : SimpleGraph V} {T : Finset (Sym2 V)}
    (w : V → ℝ) (ht : T ∈ trees G) : internalWeight w T ≤ optInt G w :=
  le_csSup (((trees G).finite_toSet.image (internalWeight w)).bddAbove) ⟨T, ht, rfl⟩

theorem obj_le_optLP {G : SimpleGraph V} {z : Sym2 V → ℝ} {w x : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hf : LPFeasible G z x) : obj w x ≤ optLP G w := by
  unfold optLP
  refine le_csSup ?_ ⟨z, x, hf, rfl⟩
  refine ⟨∑ v, w v, ?_⟩
  rintro r ⟨z', x', hf', rfl⟩
  exact sum_le_sum fun v _ => mul_le_of_le_one_right (hw v) (hf'.box v).2

theorem tree_weight_le_optLP {G : SimpleGraph V} {T : Finset (Sym2 V)} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hn : 2 ≤ Fintype.card V) (ht : T ∈ trees G) :
    internalWeight w T ≤ optLP G w := by
  rw [← obj_internalIndicator]
  exact obj_le_optLP hw (tree_lp_feasible ht hn)

theorem exists_internal_of_pos {G : SimpleGraph V} {z : Sym2 V → ℝ} {x : V → ℝ} {v : V}
    (hf : LPFeasible G z x) (hv : 0 < x v) : ∃ T ∈ trees G, 2 ≤ degree T v := by
  classical
  by_contra! h
  obtain ⟨a, ha, hsum, hz⟩ := hf.poly
  have he := hf.degree_le v
  have hdeg : (∑ e ∈ incident (edges G) v, z e) ≤ 1 := by
    simp_rw [hz]
    rw [sum_comm]
    calc
      _ = ∑ T ∈ trees G, a T * (degree T v : ℝ) := by
        apply sum_congr rfl
        intro T hT
        rw [← mul_sum, sum_incident_chi hT]
      _ ≤ ∑ T ∈ trees G, a T := by
        apply sum_le_sum
        intro T hT
        have hdeg : degree T v ≤ 1 := by have := h T hT; omega
        exact mul_le_of_le_one_right (ha T hT) (by exact_mod_cast hdeg)
      _ = 1 := hsum
  linarith

/-- Section 2, the small-graph branch. Connectivity guarantees that the sole
spanning tree is the graph itself when there are at most two vertices. -/
theorem tree_eq_edges_of_small {G : SimpleGraph V} {T : Finset (Sym2 V)}
    (ht : T ∈ trees G) (hn : Fintype.card V ≤ 2) : T = edges G := by
  classical
  apply eq_of_subset_of_card_le (tree_subset ht)
  apply le_trans (G.card_edgeFinset_le_card_choose_two)
  rw [tree_card ht]
  generalize Fintype.card V = n at *
  interval_cases n <;> decide

theorem optInt_eq_zero_of_small {G : SimpleGraph V} (w : V → ℝ) (hG : G.Connected)
    (hn : Fintype.card V ≤ 2) : optInt G w = 0 := by
  obtain ⟨T, ht⟩ := trees_nonempty hG
  have value {S : Finset (Sym2 V)} (hs : S ∈ trees G) : internalWeight w S = 0 := by
    simp [internalWeight, internal_empty_of_small hs hn]
  apply le_antisymm
  · apply csSup_le ((trees_nonempty hG).to_set.image _)
    rintro _ ⟨S, hs, rfl⟩
    exact (value hs).le
  · exact (value ht) ▸ tree_weight_le_optInt w ht

/-- With at most two vertices every *feasible* LP objective is zero.
For a single vertex the algorithm bypasses the degree row. -/
theorem obj_eq_zero_of_small {G : SimpleGraph V} {z : Sym2 V → ℝ} {x : V → ℝ}
    (w : V → ℝ) (hf : LPFeasible G z x) (hn : Fintype.card V ≤ 2) : obj w x = 0 := by
  have hx (v : V) : x v = 0 := by
    apply le_antisymm _ (hf.box v).1
    by_contra! h
    obtain ⟨T, ht, hv⟩ := exists_internal_of_pos hf h
    have hm : v ∈ internal T := by simpa [internal] using hv
    simp [internal_empty_of_small ht hn] at hm
  simp [obj, hx]

theorem weight_le_optLP_of_pos {G : SimpleGraph V} {z : Sym2 V → ℝ} {w x : V → ℝ} {v : V}
    (hw : ∀ v, 0 ≤ w v) (hn : 2 ≤ Fintype.card V) (hf : LPFeasible G z x) (hv : 0 < x v) :
    w v ≤ optLP G w := by
  obtain ⟨T, ht, hi⟩ := exists_internal_of_pos hf hv
  refine le_trans ?_ (tree_weight_le_optLP hw hn ht)
  exact single_le_sum (f := w) (fun i _ => hw i) (by simpa [internal] using hi)

theorem optInt_le_optLP {G : SimpleGraph V} {w : V → ℝ} (hG : G.Connected)
    (hw : ∀ v, 0 ≤ w v) (hn : 2 ≤ Fintype.card V) : optInt G w ≤ optLP G w := by
  apply csSup_le ((trees_nonempty hG).to_set.image _)
  rintro _ ⟨T, ht, rfl⟩
  exact tree_weight_le_optLP hw hn ht

omit [Fintype V] in
private theorem chi_injective : Function.Injective (@chi V _) := by
  classical
  intro A B heq
  ext e
  have h := congrFun heq e
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp_all [chi]

/-- The barycentric description is Mathlib's convex hull of tree incidences. -/
theorem inSTPoly_eq_convexHull (G : SimpleGraph V) :
    {z | InSTPoly G z} = convexHull ℝ (↑((trees G).image chi) : Set (Sym2 V → ℝ)) := by
  classical
  ext z
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨a, ha, hsum, hz⟩
    let b := fun y => a (Function.invFun (chi : Finset (Sym2 V) → Sym2 V → ℝ) y)
    have hb (T : Finset (Sym2 V)) : b (chi T) = a T :=
      congrArg a (Function.leftInverse_invFun chi_injective T)
    refine ⟨b, ?_, ?_, ?_⟩
    · rintro y hy
      obtain ⟨T, ht, rfl⟩ := mem_image.mp hy
      simpa only [hb] using ha T ht
    · rw [sum_image (fun _ _ _ _ h => chi_injective h)]
      simpa only [hb] using hsum
    · rw [sum_image (fun _ _ _ _ h => chi_injective h)]
      ext e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb] using (hz e).symm
  · rintro ⟨b, hb, hsum, hz⟩
    rw [sum_image (fun _ _ _ _ h => chi_injective h)] at hsum hz
    refine ⟨fun T => b (chi T), fun T ht => hb _ (mem_image_of_mem _ ht), hsum, ?_⟩
    intro e
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hz.symm e

/-- The relaxation attains its optimum. The degree inequalities cut a closed subset
out of the product of the spanning tree polytope and the unit cube. -/
theorem exists_optLP {G : SimpleGraph V} {w : V → ℝ} (hG : G.Connected)
    (hw : ∀ v, 0 ≤ w v) (hn : 2 ≤ Fintype.card V) :
    ∃ z x, LPFeasible G z x ∧ obj w x = optLP G w := by
  classical
  let P := {p : (Sym2 V → ℝ) × (V → ℝ) | LPFeasible G p.1 p.2}
  have hp : IsCompact {z | InSTPoly G z} := by
    rw [inSTPoly_eq_convexHull]
    exact ((trees G).image chi).finite_toSet.isCompact_convexHull ℝ
  have heq : P = ({z | InSTPoly G z} ×ˢ Set.Icc (0 : V → ℝ) 1) ∩
      (⋂ v, {p | p.2 v ≤ (∑ e ∈ incident (edges G) v, p.1 e) - 1}) := by
    ext ⟨z, x⟩
    simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
      Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.poly, fun v => (h.box v).1, fun v => (h.box v).2⟩, h.degree_le⟩,
      fun h => ⟨h.1.1, h.2, fun v => ⟨h.1.2.1 v, h.1.2.2 v⟩⟩⟩
  have hcompact : IsCompact P := by
    rw [heq]
    apply (hp.prod isCompact_Icc).inter_right
    exact isClosed_iInter fun v => isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨T, ht⟩ := trees_nonempty hG
  have hne : P.Nonempty := ⟨(chi T, internalIndicator T), tree_lp_feasible ht hn⟩
  obtain ⟨⟨z, x⟩, hf, hmax⟩ := hcompact.exists_isMaxOn hne
    (f := fun p => obj w p.2) (by unfold obj; fun_prop)
  refine ⟨z, x, hf, le_antisymm (obj_le_optLP hw hf) ?_⟩
  unfold optLP
  refine csSup_le ⟨obj w x, z, x, hf, rfl⟩ ?_
  rintro _ ⟨z', x', hf', rfl⟩
  exact hmax (show (z', x') ∈ P from hf')

/-- Proposition 1. The binary program has the tree optimum, and each spanning
tree lifts to an LP point with the same objective. -/
theorem prop_lp_exact_and_upper_bound {G : SimpleGraph V} {w : V → ℝ} (hG : G.Connected)
    (hw : ∀ v, 0 ≤ w v) (hn : 2 ≤ Fintype.card V) :
    optIP G w = optInt G w ∧
    (∀ T ∈ trees G, LPFeasible G (chi T) (internalIndicator T) ∧
      obj w (internalIndicator T) = internalWeight w T) ∧ optInt G w ≤ optLP G w := by
  classical
  refine ⟨?_, fun T ht => ⟨tree_lp_feasible ht hn, obj_internalIndicator w T⟩,
    optInt_le_optLP hG hw hn⟩
  have liftTree {T : Finset (Sym2 V)} (ht : T ∈ trees G) :
      ∃ H, IPFeasible G H (internal T) := by
    obtain ⟨H, hle, htree, heq⟩ := mem_trees.mp ht
    refine ⟨H, hle, (ipForestConstraints_iff H).mpr htree, ?_⟩
    intro v
    have hb := (tree_lp_feasible ht hn).degree_le v
    simpa [heq, internal, internalIndicator, sum_incident_chi ht] using hb
  have upper {r : ℝ} (hr : ∃ H X, IPFeasible G H X ∧ r = ∑ v ∈ X, w v) :
      r ≤ optInt G w := by
    obtain ⟨H, X, ⟨hle, hforest, hdeg⟩, rfl⟩ := hr
    have ht : edges H ∈ trees G :=
      mem_trees.mpr ⟨H, hle, (ipForestConstraints_iff H).mp hforest, rfl⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := internal (edges H)) ?_
      (fun v _ _ => hw v)) (tree_weight_le_optInt w ht)
    intro v hv
    have h := hdeg v
    simp only [hv, ite_true] at h
    simpa [internal] using (show 2 ≤ degree (edges H) v by
      have : (2 : ℝ) ≤ (degree (edges H) v : ℝ) := by linarith
      exact_mod_cast this)
  obtain ⟨T, ht⟩ := trees_nonempty hG
  obtain ⟨H, hh⟩ := liftTree ht
  apply le_antisymm
  · exact csSup_le ⟨internalWeight w T, H, internal T, hh, rfl⟩ (fun _ hr => upper hr)
  · apply csSup_le ((trees_nonempty hG).to_set.image _)
    rintro _ ⟨T, ht, rfl⟩
    obtain ⟨H, hh⟩ := liftTree ht
    exact le_csSup ⟨optInt G w, fun _ hr => upper hr⟩ ⟨H, internal T, hh, rfl⟩

end
end MWISTMLST
