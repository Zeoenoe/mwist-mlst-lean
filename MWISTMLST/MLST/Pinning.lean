module

public import MWISTMLST.MLST.Decomposition
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! # Orienting a spanning tree and pinning the global root's neighbors -/

@[expose] public section
namespace MWISTMLST.MLST
open Finset SimpleGraph Function
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {r : V}

omit [Fintype V] [DecidableEq V] in
private theorem closer {i : V} (ht : H.Connected) (hi : i ≠ r) :
    ∃ j, H.Adj j i ∧ H.dist j r < H.dist i r := by
  obtain ⟨p,hp⟩ := ht.exists_walk_length_eq_dist i r
  cases p with
  | nil => exact False.elim (hi rfl)
  | cons h q =>
    refine ⟨_,h.symm,?_⟩
    have := SimpleGraph.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

/-- A shortest path in the input tree specifies the original parent. If
the vertex is adjacent to the designated root in the ambient graph, its
new parent is the root. Only the root can acquire a new child. -/
theorem exists_pinned_orientation (hHG : H ≤ G) (ht : H.IsTree) (r : V) :
    ∃ o : Orientation G r, ∀ v i, v ≠ r → i ≠ r → o.parent i = v → 2 ≤ degree (edges H) v := by
  classical
  let p (i : V) := if h : i = r then r else Classical.choose (closer ht.connected h)
  have pgood {i : V} (hi : i ≠ r) : H.Adj (p i) i ∧ H.dist (p i) r < H.dist i r := by
    simpa [p,hi] using Classical.choose_spec (closer ht.connected hi)
  let q (i : V) := if G.Adj r i then r else p i
  let o : Orientation G r :=
    { parent := q
      depth := fun i => H.dist i r
      at_root := by simp [q,p]
      adj := fun i hi => by
        by_cases h : G.Adj r i
        · simp [q,h]
        · simpa [q,h] using hHG (pgood hi).1
      decreasing := fun i hi => by
        by_cases h : G.Adj r i
        · simpa [q,h] using
            (Nat.pos_of_ne_zero (fun hz => hi (ht.connected.dist_eq_zero_iff.mp hz)))
        · simpa [q,h] using (pgood hi).2
      pin := fun i h => by simp [q,h] }
  refine ⟨o,?_⟩
  intro v i hv hi hpar
  have hn : ¬ G.Adj r i := by
    intro h
    exact hv (by simpa [o,q,h] using hpar.symm)
  have hp : p i = v := by simpa [o,q,hn] using hpar
  have h₁ := pgood hv
  have h₂ := pgood hi
  rw [hp] at h₂
  have hne : p v ≠ i := fun he => by rw [he] at h₁; omega
  have hs : ({p v,i} : Finset V) ⊆ H.neighborFinset v := by
    simp [Finset.insert_subset_iff,h₁.1.symm,h₂.1]
  have hc := card_le_card hs
  simpa [degree_edges,hne] using hc

/-- The graph underlying a pinned parent map. -/
def Orientation.graph (o : Orientation G r) : SimpleGraph V :=
  fromEdgeSet (((univ.erase r).image (fun i => s(i,o.parent i))) : Finset (Sym2 V))

theorem Orientation.graph_isTree (o : Orientation G r) : o.graph.IsTree := by
  classical
  let S := (univ.erase r).image (fun i => s(i,o.parent i))
  have hs : (S : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (o.adj i (mem_erase.mp hi).1).symm
  have hes : o.graph.edgeSet = S := by
    change (fromEdgeSet (S : Set (Sym2 V))).edgeSet = _
    rw [edgeSet_fromEdgeSet]
    exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun _ he => G.not_isDiag_of_mem_edgeSet (hs he))
  have conn (i : V) : o.graph.Reachable i r := by
    have rec' (v : V) (k : ℕ) : o.graph.Reachable v (o.parent^[k] v) := by
      induction k generalizing v with
      | zero => rfl
      | succ k ih =>
        rw [iterate_succ_apply]
        apply Reachable.trans _ (ih _)
        by_cases h : v = r
        · rw [h,o.at_root]
        · apply Adj.reachable
          exact ⟨mem_image.mpr ⟨v,by simp [h],rfl⟩,(o.adj v h).ne.symm⟩
    obtain ⟨k,hk⟩ := o.reaches_root i
    simpa [hk] using rec' i k
  have : Nonempty V := ⟨r⟩
  have hc : o.graph.Connected := ⟨fun i j => (conn i).trans (conn j).symm⟩
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hc,?_⟩
  have hlo := hc.card_vert_le_card_edgeSet_add_one
  have hec : Nat.card o.graph.edgeSet = S.card := by
    change o.graph.edgeSet.ncard = _
    rw [hes,Set.ncard_coe_finset]
  rw [hec,Nat.card_eq_fintype_card] at hlo ⊢
  have hu := Finset.card_image_le (s := univ.erase r) (f := fun i => s(i,o.parent i))
  change S.card ≤ _ at hu
  simp at hu
  have := Fintype.card_pos (α := V)
  omega

end
end MWISTMLST.MLST

