module

public import MWISTMLST.Upgrade.Matched
import Mathlib.Combinatorics.SimpleGraph.Star

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A spanning tree can retain every edge at one prescribed vertex. -/
theorem fullDegreeTree {G : SimpleGraph V} (hc : G.Connected) (v : V) :
    ∃ T ∈ trees G, degree T v = degree (edges G) v := by
  classical
  let A := G ⊓ SimpleGraph.starGraph v
  have hf : A.IsAcyclic := SimpleGraph.IsAcyclic.anti inf_le_right (SimpleGraph.isAcyclic_starGraph v)
  obtain ⟨K,ha,hk,ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic (show A ≤ G from inf_le_left) hf
  refine ⟨edges K, mem_trees.mpr ⟨K,hk,ht,rfl⟩, ?_⟩
  rw [degree_edges, degree_edges]
  suffices K.neighborFinset v = G.neighborFinset v by simp only [SimpleGraph.degree, this]
  ext u; simp only [SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => hk h, fun h => ha (show A.Adj v u from ⟨h,SimpleGraph.starGraph_center_adj h.ne⟩)⟩

def eligibleWeight (G : SimpleGraph V) (w : V → ℝ) (v : V) :=
  if 2 ≤ degree (edges G) v then w v else 0

theorem eligibleWeight_eq {G : SimpleGraph V} {T : Finset (Sym2 V)} (hT : T ∈ trees G)
    (w : V → ℝ) : internalWeight (eligibleWeight G w) T = internalWeight w T := by
  apply sum_congr rfl
  intro v hv
  have hv' : 2 ≤ degree T v := (mem_filter.mp hv).2
  have hm : degree T v ≤ degree (edges G) v := card_le_card (filter_subset_filter _ (tree_subset hT))
  simp [eligibleWeight, hv'.trans hm]

/-- This is the input-independent lower bound used to choose the precision
after deleting ineligible weights and normalizing the others. -/
theorem normalizedOptLower {G : SimpleGraph V} (hc : G.Connected) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (active : eligibleWeight G w = w) (normal : ∑ v, w v = 1) :
    1/(Fintype.card V : ℝ) ≤ optInt G w := by
  classical
  have ho : 0 ≤ optInt G w := by
    obtain ⟨T,hT⟩ := trees_nonempty hc
    exact (sum_nonneg (fun v _ => hw v) : 0 ≤ internalWeight w T).trans (tree_weight_le_optInt w hT)
  have hv (v : V) : w v ≤ optInt G w := by
    by_cases h : 2 ≤ degree (edges G) v
    · obtain ⟨T,hT,he⟩ := fullDegreeTree hc v
      have hmem : v ∈ internal T := mem_filter.mpr ⟨mem_univ _, he.symm ▸ h⟩
      exact (single_le_sum (fun i _ => hw i) hmem).trans (tree_weight_le_optInt w hT)
    · have hz : 0 = w v := by simpa [eligibleWeight,h] using congrFun active v
      exact hz ▸ ho
  have bound := sum_le_sum (s := univ) (fun v _ => hv v)
  rw [normal, sum_const, card_univ, nsmul_eq_mul] at bound
  have : Nonempty V := hc.nonempty
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  simpa [mul_comm] using bound

end
end MWISTMLST.Upgrade.Internal
