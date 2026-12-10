module

public import MWISTMLST.Vendor.Combinatorics.SimpleGraph.MatrixTree.Kirchhoff
public import MWISTMLST.MWIST.LP

/-! A weighted tree enumerator for the very same tree family as the LP. -/
@[expose] public section
namespace MWISTMLST.Upgrade.Internal

open Finset Matrix
open scoped SimpleGraph

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem coe_actualEdges (K : SimpleGraph V) : (edges K : Set (Sym2 V)) = K.edgeSet := by
  classical exact SimpleGraph.coe_edgeFinset K

private theorem recognized (T : Finset (Sym2 V)) :
    T ∈ trees G ↔ (↑T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).IsTree) := by
  classical
  constructor
  · rintro h
    obtain ⟨K, hle, ht, rfl⟩ := mem_trees.mp h
    rw [coe_actualEdges, SimpleGraph.fromEdgeSet_edgeSet]
    exact ⟨SimpleGraph.edgeSet_subset_edgeSet.mpr hle, ht⟩
  · rintro ⟨hs, ht⟩
    have he : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeSet = ↑T := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he hd =>
        G.not_isDiag_of_mem_edgeSet (hs he) hd)
    exact mem_trees.mpr ⟨_, SimpleGraph.edgeSet_subset_edgeSet.mp (he.subset.trans hs), ht,
      Finset.coe_injective ((coe_actualEdges _).trans he)⟩

/-- The diagonal weights may belong to any integral domain, including the complex
numbers; no positivity or connectedness assumption is needed for this identity. -/
theorem weighted_matrix_tree {R : Type*} [CommRing R] [IsDomain R] (r : V) (a : Sym2 V → R) :
    ((G.reducedIncMatrix R r * Matrix.diagonal a) * (G.reducedIncMatrix R r)ᵀ).det =
      ∑ T ∈ trees G, ∏ e ∈ T, a e := by
  classical
  let I := {v : V // v ≠ r}
  let D := G.reducedIncMatrix R r
  let K := {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ r}}
  rw [Matrix.det_mul_cauchyBinet]
  trans ∑ S : K, if S.val ∈ trees G then ∏ e ∈ S.val, a e else 0
  · refine Finset.sum_congr rfl fun S _ => ?_
    let c := S.val.orderEmbOfFin S.property
    let row := (Fintype.equivFin {v : V // v ≠ r}).symm
    let A := D.submatrix row c
    have hcol : (D * Matrix.diagonal a).submatrix row c =
        Matrix.of (fun i j => a (c j) * A i j) := by
      ext i j
      simp [A, Matrix.submatrix_apply, mul_comm]
    have htr : Dᵀ.submatrix c row = Aᵀ := rfl
    change ((D * Matrix.diagonal a).submatrix row c).det *
      (Dᵀ.submatrix c row).det = _
    rw [hcol, htr, Matrix.det_mul_row, Matrix.det_transpose, mul_assoc, ← sq]
    have hprod : (∏ i, a (c i)) = ∏ e ∈ S.val, a e := by
      rw [← Finset.prod_coe_sort S.val a]
      exact Fintype.prod_equiv (S.val.orderIsoOfFin S.property).toEquiv _ _ fun i => rfl
    rw [hprod]
    change _ * ((G.reducedIncMatrix R r).submatrix row c).det ^ 2 = _
    rw [SimpleGraph.sq_det_minor_eq_ite R G r S.val S.property]
    by_cases ht : S.val ∈ trees G
    · obtain ⟨hs, htree⟩ := (recognized G _).mp ht
      simp [ht, hs, htree.connected]
    · have hbad : ¬ (↑S.val ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet (S.val : Set (Sym2 V))).Connected) := by
        rintro ⟨hs, hc⟩
        exact ht ((recognized G _).mpr ⟨hs, (G.connected_fromEdgeSet_iff_isTree r _ S.property hs).mp hc⟩)
      simp [ht, hbad]
  · rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun (S : K) _ => S.val)
    · intro S h; exact (Finset.mem_filter.mp h).2
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro T ht
      have h := tree_card ht
      have h' := SimpleGraph.card_ne_root_add_one r
      exact ⟨⟨T, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
    · intro _ _; rfl

end MWISTMLST.Upgrade.Internal
