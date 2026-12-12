module

public import MWISTMLST.MWIST.LP

/-! Graphic rank on unordered pairs. Pairs on the diagonal act as loops. -/
@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V]

def edgeGraph (J : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet J

def gRank (J : Finset (Sym2 V)) : ℕ :=
  Nat.card V - Nat.card (edgeGraph J).ConnectedComponent

theorem inEdges {G : SimpleGraph V} {e : Sym2 V} : e ∈ edges G ↔ e ∈ G.edgeSet := by
  classical exact SimpleGraph.mem_edgeFinset

theorem subEdges {A B : SimpleGraph V} (h : A ≤ B) : edges A ⊆ edges B :=
  fun _ he => inEdges.mpr (edgeSet_subset_edgeSet.mpr h (inEdges.mp he))

theorem graph_le_iff {F : SimpleGraph V} {J : Finset (Sym2 V)} :
    F ≤ edgeGraph J ↔ edges F ⊆ J := by
  rw [edgeGraph, le_fromEdgeSet_iff]
  exact ⟨fun h _ he => h (inEdges.mp he), fun h _ he => h (inEdges.mpr he)⟩

theorem graph_edges (G : SimpleGraph V) : edgeGraph (edges G) = G := by
  classical simp [edgeGraph, edges]

theorem edgeGraph_exact {G : SimpleGraph V} {J : Finset (Sym2 V)} (hj : J ⊆ edges G) :
    edges (edgeGraph J) = J := by
  refine Subset.antisymm (graph_le_iff.mp le_rfl) ?_
  intro e he
  rw [inEdges, edgeGraph, edgeSet_fromEdgeSet]
  exact ⟨he,G.not_isDiag_of_mem_edgeSet (inEdges.mp (hj he))⟩

theorem fullForest {J : Finset (Sym2 V)} {F : SimpleGraph V}
    (hf : F.IsAcyclic) (hs : edges F ⊆ J) :
    ∃ K : SimpleGraph V, F ≤ K ∧ edges K ⊆ J ∧ K.IsAcyclic ∧ (edges K).card = gRank J := by
  classical
  obtain ⟨K,hfK,hK,hac,hr⟩ := (edgeGraph J).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
    (graph_le_iff.mpr hs) hf
  refine ⟨K,hfK,graph_le_iff.mp hK,hac,?_⟩
  have hc : (edges K).card = K.edgeSet.ncard := by
    rw [edges, edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hc, gRank, ConnectedComponent, ← hr]
  have h := hac.ncard_edgeSet_add_card_connectedComponent
  unfold ConnectedComponent at h
  omega

theorem rank_witness (J : Finset (Sym2 V)) :
    ∃ K : SimpleGraph V, edges K ⊆ J ∧ K.IsAcyclic ∧ (edges K).card = gRank J := by
  obtain ⟨K,_,a,b,c⟩ := fullForest (J := J) isAcyclic_bot (graph_le_iff.mp bot_le)
  exact ⟨K,a,b,c⟩

theorem acyclic_le_rank {J : Finset (Sym2 V)} {F : SimpleGraph V}
    (hf : F.IsAcyclic) (hs : edges F ⊆ J) : (edges F).card ≤ gRank J := by
  obtain ⟨K,h,_,_,hk⟩ := fullForest hf hs
  exact (card_le_card (subEdges h)).trans_eq hk

omit [Fintype V] in
theorem gRank_mono [Finite V] : Monotone (gRank (V := V)) := by
  let _ := Fintype.ofFinite V
  intro A B h
  obtain ⟨K,hK,hf,he⟩ := rank_witness A
  exact he.symm.trans_le (acyclic_le_rank hf (hK.trans h))

variable [DecidableEq V]

theorem restrictForest {F : SimpleGraph V} (hf : F.IsAcyclic) (J : Finset (Sym2 V)) :
    ((edges F) ∩ J).card ≤ gRank J := by
  let I := edges F ∩ J
  have hi : I ⊆ edges F := inter_subset_left
  have hle : edgeGraph I ≤ F := by
    rw [← graph_edges F]
    exact fromEdgeSet_mono (show (I : Set (Sym2 V)) ⊆ (edges F : Set (Sym2 V)) from hi)
  have h := acyclic_le_rank (J := J) (hf.anti hle)
    (by rw [edgeGraph_exact hi]; exact inter_subset_right)
  rwa [edgeGraph_exact hi] at h

omit [Fintype V] in
theorem gRank_submod [Finite V] (A B : Finset (Sym2 V)) :
    gRank (A ∪ B) + gRank (A ∩ B) ≤ gRank A + gRank B := by
  let _ := Fintype.ofFinite V
  obtain ⟨F,hF,af,ef⟩ := rank_witness (A ∩ B)
  obtain ⟨K,h,hK,ak,ek⟩ := fullForest (J := A ∪ B) af
    (hF.trans (inter_subset_left.trans subset_union_left))
  have hl : edges F ⊆ (edges K ∩ A) ∩ (edges K ∩ B) := by
    intro e he
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨subEdges h he,(mem_inter.mp (hF he)).1⟩,
      mem_inter.mpr ⟨subEdges h he,(mem_inter.mp (hF he)).2⟩⟩
  have hu : edges K ⊆ (edges K ∩ A) ∪ (edges K ∩ B) := by
    rw [← inter_union_distrib_left]; exact subset_inter (Subset.refl _) hK
  rw [← ek, ← ef]
  exact (Nat.add_le_add (card_le_card hu) (card_le_card hl)).trans
    ((card_union_add_card_inter _ _).trans_le (Nat.add_le_add (restrictForest ak A)
      (restrictForest ak B)))

omit [DecidableEq V] in
theorem gRank_graph {G : SimpleGraph V} (hc : G.Connected) :
    gRank (edges G) = Fintype.card V - 1 := by
  rw [gRank,graph_edges,Nat.card_eq_fintype_card,card_connectedComponent_eq_one_iff.mpr hc]

theorem rank_ineq {G : SimpleGraph V} {z : Sym2 V → ℝ} (hz : InSTPoly G z)
    (J : Finset (Sym2 V)) : ∑ e ∈ J, z e ≤ (gRank J : ℝ) := by
  obtain ⟨a,ha,hs,hz⟩ := hz
  simp_rw [hz]; rw [sum_comm]
  calc
    _ ≤ ∑ T ∈ trees G, a T * gRank J := by
      apply sum_le_sum
      intro T hT
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (ha T hT)
      obtain ⟨F,_,ht,rfl⟩ := mem_trees.mp hT
      have h := restrictForest ht.isAcyclic J
      simpa [chi,inter_comm] using (show (((edges F) ∩ J).card : ℝ) ≤ gRank J by exact_mod_cast h)
    _ = _ := by rw [← sum_mul,hs,one_mul]

theorem rank_total {G : SimpleGraph V} {z : Sym2 V → ℝ} (hc : G.Connected)
    (hz : InSTPoly G z) : ∑ e ∈ edges G, z e = (gRank (edges G) : ℝ) := by
  obtain ⟨a,ha,hs,hz⟩ := hz
  simp_rw [hz]; rw [sum_comm,gRank_graph hc]
  conv_rhs => rw [← one_mul (↑(Fintype.card V - 1) : ℝ), ← hs, sum_mul]
  apply sum_congr rfl
  intro T hT
  rw [← mul_sum]
  simp [chi,inter_eq_right.mpr (tree_subset hT), tree_card hT]

end
end MWISTMLST.Upgrade.Internal
