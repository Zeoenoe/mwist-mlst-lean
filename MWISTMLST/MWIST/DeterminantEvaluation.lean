module

public import MWISTMLST.MWIST.Contraction
public import MWISTMLST.MWIST.Derandomization

/-! # Determinant evaluation of conditional expectations, Section 4.3 -/

@[expose] public section
namespace MWISTMLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

open Classical in
/-- Evaluate a conditional mass by contracting the forced forest. An
inconsistent forced set gives zero. A disconnected quotient has zero cofactor
by the weighted matrix–tree identity. -/
def determinantMass (G : SimpleGraph V) (l : Sym2 V → ℝ) (r : V) (F D : Finset (Sym2 V)) : ℝ :=
  if F ⊆ edges G ∧ Disjoint F D ∧ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic then
    treeWeight l F * (contractedGraph G F D).cofactorDet l
      ((SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).connectedComponentMk r)
  else 0

open Classical in
/-- A single cofactor suffices for every queried mass, including zero-mass
states. The tree correspondence and the forced-edge weight are proved
independently of the classical matrix–tree hypothesis. -/
theorem conditionalMass_eq_determinantMass (l : Sym2 V → ℝ) (r : V) (F D : Finset (Sym2 V))
    (hmt : WeightedMatrixTree (contractedGraph G F D) l) :
    conditionalMass (trees G) l F D = determinantMass G l r F D := by
  classical
  have : Nonempty V := ⟨r⟩
  unfold determinantMass
  split_ifs with h
  · rw [conditionalMass_contracted l h.1 h.2.1 h.2.2]
    exact congrArg (treeWeight l F * ·) (hmt.cofactor _)
  · have he : completions (trees G) F D = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro T ht
      obtain ⟨ht, hF, hD⟩ := Finset.mem_filter.mp ht
      apply h
      refine ⟨hF.trans (tree_subset ht), hD.mono_left hF, ?_⟩
      obtain ⟨K, _, hk, rfl⟩ := mem_trees.mp ht
      apply hk.isAcyclic.anti
      have hs : (F : Set (Sym2 V)) ⊆ K.edgeSet := by
        rw [← SimpleGraph.coe_edgeFinset K]
        exact hF
      simpa using SimpleGraph.fromEdgeSet_mono hs
    simp [conditionalMass, treeMass, he]

open Classical in
/-- Lemma 4 with the actual cofactor evaluator. There is a single shared
denominator and one numerator query per incident edge of each vertex. -/
theorem conditionalExpectation_determinants (hn : 2 ≤ Fintype.card V) (l : Sym2 V → ℝ)
    (w : V → ℝ) (r : V) (F D : Finset (Sym2 V)) (hm : 0 < conditionalMass (trees G) l F D)
    (hmt : ∀ A B, WeightedMatrixTree (contractedGraph G A B) l) :
    conditionalExpectation (trees G) l (internalWeight w) F D =
      ∑ v, w v * (1 - (∑ e ∈ incident (edges G) v,
        determinantMass G l r (insert e F) (D ∪ (incident (edges G) v).erase e)) /
        determinantMass G l r F D) ∧
      1 + (∑ v, (incident (edges G) v).card) = 1 + 2 * (edges G).card := by
  have heq (A B) := conditionalMass_eq_determinantMass l r A B (hmt A B)
  simpa only [heq] using conditionalExpectation_mass_queries hn l w F D hm

end
end MWISTMLST
