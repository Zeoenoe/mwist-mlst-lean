module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
variable {E : Type*} [DecidableEq E]

/-- Tight sets of a fractional rank vector are closed under union and
intersection. The rank is natural-valued, but the vector is real. -/
theorem tight_union_inter (r : Finset E → ℕ) (z : E → ℝ)
    (submod : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (feas : ∀ A, ∑ e ∈ A, z e ≤ r A) {A B : Finset E}
    (hA : ∑ e ∈ A, z e = r A) (hB : ∑ e ∈ B, z e = r B) :
    (∑ e ∈ A ∪ B, z e) = r (A ∪ B) ∧ (∑ e ∈ A ∩ B, z e) = r (A ∩ B) := by
  have hm : (∑ e ∈ A ∪ B, z e) + (∑ e ∈ A ∩ B, z e) = (∑ e ∈ A, z e) + ∑ e ∈ B, z e := sum_union_inter
  have hs : (r (A ∪ B) : ℝ) + r (A ∩ B) ≤ r A + r B := by exact_mod_cast submod A B
  constructor <;> linarith [feas (A ∪ B), feas (A ∩ B)]

/-- Consecutive tight sets in a maximal chain cannot split another tight
set across their difference. This identifies the blocks of the tight rows. -/
theorem tight_block {tight : Finset E → Prop}
    (inter : ∀ {X Y}, tight X → tight Y → tight (X ∩ Y))
    (union : ∀ {X Y}, tight X → tight Y → tight (X ∪ Y))
    {A B S : Finset E} (hA : tight A) (hB : tight B) (hS : tight S) (hab : A ⊆ B)
    (gap : ∀ C, tight C → A ⊆ C → C ⊆ B → C = A ∨ C = B) :
    B \ A ⊆ S ∨ Disjoint (B \ A) S := by
  have h := gap (A ∪ (S ∩ B)) (union hA (inter hS hB)) subset_union_left
    (union_subset hab inter_subset_right)
  rcases h with h|h
  · right
    apply Finset.disjoint_left.mpr
    intro e he hs
    have hmem : e ∈ A ∪ (S ∩ B) := mem_union_right _ (mem_inter.mpr ⟨hs,(mem_sdiff.mp he).1⟩)
    exact (mem_sdiff.mp he).2 (h ▸ hmem)
  · left
    intro e he
    have hmem := (mem_sdiff.mp he).1
    rw [← h] at hmem
    exact (mem_inter.mp ((mem_union.mp hmem).resolve_left (mem_sdiff.mp he).2)).1

/-- On a restriction J each positive new edge of a tight chain forces one
unit of rank increase in that restriction. Thus at most r(J) different
blocks can be nonzero on the chosen columns. -/
theorem restricted_tight_block_count (r : Finset E → ℕ) (z : E → ℝ)
    (mono : Monotone r) (submod : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (feas : ∀ A, ∑ e ∈ A, z e ≤ r A)
    (J : Finset E) (pos : ∀ e ∈ J, 0 < z e) (F : ℕ → Finset E) (chain : Monotone F)
    (d : ℕ) (tight : ∀ i < d, ∑ e ∈ F i, z e = r (F i)) :
    ((range d).filter fun i => ((F (i+1) \ F i) ∩ J).Nonempty).card ≤ r J := by
  classical
  suffices h : ∀ k ≤ d, ((range k).filter fun i => ((F (i+1) \ F i) ∩ J).Nonempty).card ≤
      r (F k ∩ J) by exact (h d le_rfl).trans (mono inter_subset_right)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hi := ih (by omega)
    have hsub := chain (Nat.le_succ k)
    have hweak : r (F k ∩ J) ≤ r (F (k+1) ∩ J) := mono (inter_subset_inter hsub (Subset.refl J))
    rw [range_add_one, filter_insert]
    split
    · rename_i hit
      obtain ⟨e,he⟩ := hit
      obtain ⟨hgap,hJ⟩ := mem_inter.mp he
      obtain ⟨hnew,hold⟩ := mem_sdiff.mp hgap
      have hinc : r (F k) < r (insert e (F k)) := by
        have hf := feas (insert e (F k))
        rw [sum_insert hold, tight k (by omega)] at hf
        exact_mod_cast (show (r (F k):ℝ) < r (insert e (F k)) by linarith [pos e hJ])
      let C := insert e (F k ∩ J)
      have hu : F k ∪ C = insert e (F k) := by ext x; simp [C]
      have hc : F k ∩ C = F k ∩ J := by ext x; simp [C]; grind
      have hs := submod (F k) C
      rw [hu,hc] at hs
      have hm : r C ≤ r (F (k+1) ∩ J) := by
        apply mono
        exact insert_subset (mem_inter.mpr ⟨hnew,hJ⟩) (inter_subset_inter hsub (Subset.refl J))
      rw [card_insert_of_notMem (by simp)]
      omega
    · omega

end MWISTMLST.Upgrade.Internal
