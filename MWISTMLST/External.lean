module

public import MWISTMLST.MWIST.LP
public import MWISTMLST.MWIST.SamplingMass
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# External results used in Part I

These records describe the data supplied by the cited theorems at a particular
graph and parameter vector. The rounding proofs take these records as arguments.
-/

@[expose] public section
namespace MWISTMLST
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma 2 (Borcea–Brändén–Liggett, 2009). For a connected graph on at
least three vertices and positive edge weights, real stability of the tree
polynomial gives independent Bernoulli factors for the excess degree.
The two identities below are the consequences used in Proposition 2. -/
structure BBLDegreeDecomposition (G : SimpleGraph V) (l : Sym2 V → ℝ) where
  p : V → Fin (Fintype.card V - 2) → ℝ
  bounds : ∀ v i, 0 ≤ p v i ∧ p v i ≤ 1
  mean : ∀ v, ∑ i, p v i =
    (∑ T ∈ trees G, treeProb (trees G) l T * (degree T v : ℝ)) - 1
  internal_prob : ∀ v,
    (∑ T ∈ trees G, if 2 ≤ degree T v then treeProb (trees G) l T else 0) =
      1 - ∏ i, (1 - p v i)

/-- Remark 1 (Cayley). Counts for the labelled complete graph on `Fin n`,
applied for `3 ≤ n`. The leaf count is the number of choices for the
neighbor of the leaf times the tree count after removing the leaf. -/
structure CayleyKnCounts (n : ℕ) : Prop where
  total : (trees (⊤ : SimpleGraph (Fin n))).card = n ^ (n - 2)
  leaf : ∀ v : Fin n,
    ((trees (⊤ : SimpleGraph (Fin n))).filter (fun T => degree T v = 1)).card =
      (n - 1) ^ (n - 2)

/-- A finite labelled multigraph. Distinct labels can have the same endpoints.
Contraction can send an edge to a loop; such labels do not contribute to the Laplacian. -/
structure LabelledMultigraph (V E : Type*) where
  labels : Finset E
  ends : E → Sym2 V

namespace LabelledMultigraph
variable {E : Type*}

/-- Adjacency of a label subset after forgetting multiplicities and loops. -/
def underlying (H : LabelledMultigraph V E) (T : Finset E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (H.ends '' (T : Set E))

/-- A connected label set of size one less than the number of vertices. Parallel choices
are kept distinct. A loop or a redundant parallel label cannot appear in such a tree. -/
noncomputable def spanningTrees (H : LabelledMultigraph V E) : Finset (Finset E) := by
  classical
  exact H.labels.powerset.filter (fun T =>
    (H.underlying T).Connected ∧ T.card + 1 = Fintype.card V)

omit [DecidableEq V] in
theorem mem_spanningTrees {H : LabelledMultigraph V E} {T : Finset E} :
    T ∈ H.spanningTrees ↔ T ⊆ H.labels ∧ (H.underlying T).Connected ∧
      T.card + 1 = Fintype.card V := by
  classical
  simp [spanningTrees]

/-- The diagonal sums incident nonloop labels. Off the diagonal, every parallel label
between the two vertices contributes its negative weight. -/
noncomputable def laplacian (H : LabelledMultigraph V E) (l : E → ℝ) : Matrix V V ℝ := by
  classical
  exact fun u v => if u = v then
    ∑ e ∈ H.labels.filter (fun e => u ∈ H.ends e ∧ ¬(H.ends e).IsDiag), l e
  else -(∑ e ∈ H.labels.filter (fun e => H.ends e = s(u,v)), l e)

/-- A simple graph as a multigraph, using the original unordered pairs as edge labels. -/
noncomputable def ofSimple (G : SimpleGraph V) : LabelledMultigraph V (Sym2 V) :=
  ⟨edges G, id⟩

omit [DecidableEq V] in
theorem underlying_ofSimple (G : SimpleGraph V) (T : Finset (Sym2 V)) :
    (ofSimple G).underlying T = SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) := by
  simp [underlying, ofSimple]

/-- The labelled definition specializes exactly to the spanning-tree family used by the LP. -/
theorem spanningTrees_ofSimple (G : SimpleGraph V) : (ofSimple G).spanningTrees = trees G := by
  classical
  have edge_coe (H : SimpleGraph V) : (edges H : Set (Sym2 V)) = H.edgeSet := by
    unfold edges
    exact H.coe_edgeFinset
  have edge_count (H : SimpleGraph V) : (edges H).card = Nat.card H.edgeSet := by
    unfold edges
    rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  ext T
  rw [mem_spanningTrees, underlying_ofSimple, mem_trees]
  constructor
  · rintro ⟨hsub, hc, hcard⟩
    let K := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
    have hset : K.edgeSet = (T : Set (Sym2 V)) := by
      apply (SimpleGraph.edgeSet_eq_iff _ _).mpr
      refine ⟨rfl, Set.disjoint_left.mpr ?_⟩
      exact fun e he => G.not_isDiag_of_mem_edgeFinset (hsub he)
    have hedge : edges K = T := by
      apply Finset.coe_injective
      exact (edge_coe K).trans hset
    have hle : K ≤ G := by
      apply SimpleGraph.edgeSet_subset_edgeSet.mp
      rw [hset, ← edge_coe G]
      exact hsub
    refine ⟨K, hle, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, ?_⟩, hedge⟩
    rw [← edge_count K, hedge, Nat.card_eq_fintype_card]
    exact hcard
  · rintro ⟨K, hle, htree, rfl⟩
    have hset : (edges K : Set (Sym2 V)) = K.edgeSet := SimpleGraph.coe_edgeFinset K
    rw [hset, SimpleGraph.fromEdgeSet_edgeSet]
    exact ⟨SimpleGraph.edgeFinset_mono hle, htree.connected, htree.card_edgeFinset⟩

/-- The determinant after deleting the row and column indexed by the root. -/
noncomputable def cofactorDet (H : LabelledMultigraph V E) (l : E → ℝ) (r : V) : ℝ :=
  ((H.laplacian l).submatrix (Subtype.val : {v : V // v ≠ r} → V)
    (Subtype.val : {v : V // v ≠ r} → V)).det

end LabelledMultigraph

/-- The simple-graph specialization of the weighted Laplacian. -/
noncomputable def weightedLaplacian (G : SimpleGraph V) (l : Sym2 V → ℝ) : Matrix V V ℝ :=
  (LabelledMultigraph.ofSimple G).laplacian l

/-- Weighted matrix–tree theorem (Kirchhoff; all-minors form, Chaiken 1982).
Deleting any row and the corresponding column gives the total product weight of
labelled spanning trees. This polynomial identity holds for arbitrary real weights,
including the positive parameters of Section 3. -/
structure WeightedMatrixTree {E : Type*} (H : LabelledMultigraph V E) (l : E → ℝ) : Prop where
  cofactor : ∀ r : V, treeMass H.spanningTrees l = H.cofactorDet l r

/-- Matrix–tree evaluation for the exact tree family used by the algorithm on its input graph. -/
theorem WeightedMatrixTree.simple_cofactor {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (h : WeightedMatrixTree (LabelledMultigraph.ofSimple G) l) (r : V) :
    treeMass (trees G) l =
      ((weightedLaplacian G l).submatrix (Subtype.val : {v : V // v ≠ r} → V)
        (Subtype.val : {v : V // v ≠ r} → V)).det := by
  simpa [LabelledMultigraph.spanningTrees_ofSimple, LabelledMultigraph.cofactorDet,
    weightedLaplacian] using h.cofactor r

end MWISTMLST
