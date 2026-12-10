module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset

/-- A node of the auxiliary tree carries one whole group of original edge
labels. The arity includes the possible continuation of the parent's chain. -/
inductive GroupTree (E : Type*) where
  | node (payload : Multiset E) (size : payload.card ≤ 16) (n : Fin 18)
      (child : Fin n.val → GroupTree E)

namespace GroupTree
variable {E : Type*}

def contents : GroupTree E → Multiset E
  | .node g _ _ c => g + ∑ i, (c i).contents

/-- Emit a piece once its pending edge count reaches B; only the residual
piece containing the current root is passed to its parent. -/
def cut (B : ℕ) : GroupTree E → Multiset (Multiset E) × Multiset E
  | .node g _ _ c =>
    let children := fun i => (c i).cut B
    let done := ∑ i, (children i).1
    let pending := g + ∑ i, (children i).2
    if B ≤ pending.card then (pending ::ₘ done, 0) else (done, pending)

theorem cut_spec {B : ℕ} (hB : 0 < B) (t : GroupTree E) :
    (t.cut B).1.sum + (t.cut B).2 = t.contents ∧
    (t.cut B).2.card < B ∧
    ∀ P ∈ (t.cut B).1, B ≤ P.card ∧ P.card ≤ 16+17*(B-1) := by
  induction t with
  | node g hg n c ih =>
    let done := ∑ i, ((c i).cut B).1
    let pending := g + ∑ i, ((c i).cut B).2
    have hdone : ∀ P ∈ done, B ≤ Multiset.card P ∧ Multiset.card P ≤ 16+17*(B-1) := by
      intro P hp
      obtain ⟨i,-,hi⟩ := Multiset.mem_sum.mp hp
      exact (ih i).2.2 P hi
    have mass : done.sum + pending = g + ∑ i, (c i).contents := by
      have hm : done.sum = ∑ i, ((c i).cut B).1.sum :=
        map_sum (Multiset.sumAddMonoidHom : Multiset (Multiset E) →+ Multiset E) _ _
      dsimp [pending]; rw [hm, add_left_comm, ← Finset.sum_add_distrib]
      exact congrArg (g + ·) (sum_congr rfl fun i _ => (ih i).1)
    have cap : pending.card ≤ 16+17*(B-1) := by
      have h := sum_le_sum (s := univ) (fun i _ => Nat.le_pred_of_lt (ih i).2.1)
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
      dsimp [pending]; rw [Multiset.card_add, Multiset.card_sum]
      exact Nat.add_le_add hg (h.trans (Nat.mul_le_mul_right _ (by omega : n.val ≤ 17)))
    let output : Multiset (Multiset E) × Multiset E :=
      if B ≤ pending.card then (pending ::ₘ done, 0) else (done,pending)
    change output.1.sum + output.2 = g + ∑ i, (c i).contents ∧
      output.2.card < B ∧ ∀ P ∈ output.1, B ≤ P.card ∧ P.card ≤ 16+17*(B-1)
    dsimp only [output]
    by_cases hb : B ≤ pending.card
    · rw [ite_eq_left hb]
      refine ⟨by simpa [add_comm] using mass,hB,?_⟩
      intro P hP
      rcases Multiset.mem_cons.mp hP with rfl | hp
      · exact ⟨hb,cap⟩
      · exact hdone _ hp
    · rw [ite_eq_right hb]; exact ⟨mass,lt_of_not_ge hb,hdone⟩

/-- At most one final residual piece is added to these full pieces. -/
theorem fullPieceCount {B : ℕ} (hB : 0 < B) (t : GroupTree E) :
    B * (t.cut B).1.card ≤ t.contents.card := by
  have count (s : Multiset (Multiset E)) (hs : ∀ P ∈ s, B ≤ P.card) :
      B*s.card ≤ s.sum.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons p s ih =>
      have h := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
      have hp := hs p (by simp)
      simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add, Nat.mul_succ]
      omega
  obtain ⟨h,-,hp⟩ := cut_spec hB t
  have hc := count (t.cut B).1 (fun p h => (hp p h).1)
  rw [← h, Multiset.card_add]; omega

end GroupTree
end MWISTMLST.Upgrade.Leaf
