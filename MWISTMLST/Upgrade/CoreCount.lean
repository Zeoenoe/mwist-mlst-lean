module

public import MWISTMLST.Upgrade.Candidates

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def coreSet (G : SimpleGraph V) := univ.filter fun v => 3 ≤ degree (edges G) v
def lowLeaves (G : SimpleGraph V) (T : Finset (Sym2 V)) := leaves T \ coreSet G
def coreTwos (G : SimpleGraph V) (T : Finset (Sym2 V)) :=
  (coreSet G).filter fun v => degree T v = 2
def branchExcess (T : Finset (Sym2 V)) := ∑ v, (degree T v - 3)

/-- Count on an actual tree, not on assumed aggregate statistics:
twice the leaves plus degree-two core vertices equals the core size,
two, the low-degree leaves, and the branching above degree three. -/
theorem core_identity {G : SimpleGraph V} {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (hn : 2 ≤ Fintype.card V) :
    2*(leaves T).card + (coreTwos G T).card =
      (coreSet G).card + 2 + (lowLeaves G T).card + branchExcess T := by
  classical
  have point (v : V) :
      (if v ∈ leaves T then 1 else 0) + (degree T v-2) + (if v ∈ coreTwos G T then 1 else 0) =
      (if v ∈ coreSet G then 1 else 0) + (if v ∈ lowLeaves G T then 1 else 0) + (degree T v-3) := by
    have hp := tree_degree_pos ht hn v
    have hm : degree T v ≤ degree (edges G) v :=
      card_le_card (filter_subset_filter _ (tree_subset ht))
    simp only [coreTwos, coreSet, lowLeaves, leaves, mem_sdiff, mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  have sum' := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => point v)
  have hcard (A : Finset V) : (∑ v : V, if v ∈ A then 1 else 0) = A.card := by simp
  simp only [sum_add_distrib, hcard] at sum'
  have hl := leaf_count_eq_two_add_sum_excess ht hn
  unfold branchExcess; omega

/-- The core-size lower bound required in GainData, now for any optimal
tree of the reduced graph without an assumed core comparison. -/
theorem opt_core_lower {G : SimpleGraph V} {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (hopt : (leaves T).card = optLeaf G) (hn : 2 ≤ Fintype.card V) :
    2*(optLeaf G : ℝ)-2-(lowLeaves G T).card-branchExcess T ≤ (coreSet G).card := by
  have h := core_identity ht hn
  rw [hopt] at h
  have hn' : 2*optLeaf G ≤ (coreSet G).card+2+(lowLeaves G T).card+branchExcess T := by omega
  have hr : (2:ℝ)*optLeaf G ≤ (coreSet G).card+2+(lowLeaves G T).card+branchExcess T := by exact_mod_cast hn'
  linarith

end
end MWISTMLST.Upgrade.Leaf
