module

public import MWISTMLST.MWIST.LP
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Maximum-leaf spanning trees and their degree sum (Section 5.1) -/

@[expose] public section
namespace MWISTMLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Maximum leaf count of a spanning tree. -/
def optLeaf (G : SimpleGraph V) : ℕ := (trees G).sup fun T => (leaves T).card

theorem leaf_count_le_optLeaf {T : Finset (Sym2 V)} (ht : T ∈ trees G) :
    (leaves T).card ≤ optLeaf G := Finset.le_sup (f := fun S => (leaves S).card) ht

theorem exists_optLeaf (hG : G.Connected) :
    ∃ T ∈ trees G, (leaves T).card = optLeaf G := by
  obtain ⟨T, ht, h⟩ := Finset.exists_mem_eq_sup (trees G) (trees_nonempty hG)
    (fun S => (leaves S).card)
  exact ⟨T, ht, h.symm⟩

/-- In a nontrivial tree each leaf compensates one unit of excess degree,
apart from the two units supplied by the tree edge count. -/
theorem leaf_count_eq_two_add_sum_excess {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (hn : 2 ≤ Fintype.card V) :
    (leaves T).card = 2 + ∑ v, (degree T v - 2) := by
  classical
  have hd (v : V) : degree T v + (if degree T v = 1 then 1 else 0) =
      2 + (degree T v - 2) := by
    have := tree_degree_pos ht hn v
    split <;> omega
  have hs := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hd v)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at hs
  have hl : (∑ v, if degree T v = 1 then 1 else 0) = (leaves T).card := by
    simp [leaves]
  rw [hl] at hs
  obtain ⟨H, _, htH, rfl⟩ := mem_trees.mp ht
  have hs' : (∑ v, degree (edges H) v) = 2 * (edges H).card := by
    simp_rw [degree_edges]
    exact H.sum_degrees_eq_twice_card_edges
  have hc : (edges H).card + 1 = Fintype.card V := htH.card_edgeFinset
  omega

end
end MWISTMLST
