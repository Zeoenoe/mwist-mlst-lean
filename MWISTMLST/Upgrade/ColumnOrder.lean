module

public import MWISTMLST.Upgrade.PieceExpected
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Convert a full order of the positive LP columns into the input of
the forest-repair algorithm. No extra neighbor condition at r. -/
theorem order_of_columns {r : V} {B : ℕ} {y : Col V → ℝ} (hn : 2 ≤ Fintype.card V)
    (feas : Feasible (columns G r B) r B y) {l : List (Col V)}
    (full : l.toFinset = support (columns G r B) y) :
    ∃ o : PieceOrder G r l.length,
      (∀ a, o.root a = (l.get a).1) ∧
      (∀ a v, o.covers a v ↔ v ∈ tails (l.get a)) ∧
      ∀ a v, o.covers a v → (v,o.parent a v) ∈ (l.get a).2 := by
  classical
  let S := support (columns G r B) y
  have cover (v : V) (nr : v ≠ r) : ∃ a : Fin l.length, v ∈ tails (l.get a) := by
    have one := cover_mass feas nr
    have ne : (covers S v).Nonempty := by
      by_contra! h
      change (∑ c ∈ covers S v, y c) = 1 at one
      rw [h,sum_empty] at one; norm_num at one
    obtain ⟨c,hc⟩ := ne
    obtain ⟨cs,cv⟩ := mem_filter.mp hc
    have cl : c ∈ l := List.mem_toFinset.mp (full ▸ cs)
    obtain ⟨a,ha,eq⟩ := List.mem_iff_getElem.mp cl
    exact ⟨⟨a,ha⟩,by simpa only [List.get_eq_getElem,eq] using cv⟩
  have nontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨v,nr⟩ := exists_ne r
  obtain ⟨a,_⟩ := cover v nr
  have : NeZero l.length := ⟨by have := a.isLt; omega⟩
  have legal (i : Fin l.length) := mem_columns.mp
    (mem_filter.mp (show l.get i ∈ support (columns G r B) y by
      rw [← full]; exact List.mem_toFinset.mpr (List.get_mem l i))).1
  have choice (i : Fin l.length) (v : V) (h : v ∈ tails (l.get i)) :
      ∃ u, (v,u) ∈ (l.get i).2 := by
    obtain ⟨⟨v',u⟩,edge,eq⟩ := mem_image.mp h
    exact ⟨u,eq ▸ edge⟩
  let p := fun i v => if h : v ∈ tails (l.get i) then (choice i v h).choose else r
  have edge (i v) (hv : v ∈ tails (l.get i)) : (v,p i v) ∈ (l.get i).2 := by
    simpa only [p,dif_pos hv] using (choice i v hv).choose_spec
  let o := PieceOrder.ofCover (G := G) (r := r) (fun i v => v ∈ tails (l.get i))
    (fun i => (l.get i).1) p (fun i => (legal i).1.2.2.2.2.2.1.choose) cover
    (fun i v hv => (mem_filter.mp ((legal i).2.1 (edge i v hv))).2)
    (fun i v hv => (legal i).1.2.2.2.2.1 _ (edge i v hv))
    (fun i v hv => (legal i).1.2.2.2.2.2.1.choose_spec _ (edge i v hv))
  exact ⟨o,fun _ => rfl,fun _ _ => Iff.rfl,fun i v hv => edge i v hv⟩

/-- For the actual weighted order and any payoff, there is a permutation
attaining its mean. First-cover choices on that very permutation can be
repaired in the input graph while retaining every unmarked proposal. -/
theorem attainable_repair {r : V} {B : ℕ} {y : Col V → ℝ} (hn : 2 ≤ Fintype.card V)
    (conn : G.Connected) (feas : Feasible (columns G r B) r B y)
    (pay : List (Col V) → ℝ) :
    let S := support (columns G r B) y
    ∃ l : List (Col V), l.Nodup ∧ l.toFinset = S ∧ PieceRace.mean y S pay ≤ pay l ∧
      ∃ o : PieceOrder G r l.length, (∀ a, o.root a = (l.get a).1) ∧
        (∀ a v, o.covers a v ↔ v ∈ tails (l.get a)) ∧
        (∀ a v, o.covers a v → (v,o.parent a v) ∈ (l.get a).2) ∧
        ∃ T ∈ trees G, (∀ v, v ≠ r → v ∉ o.marks → s(v,o.par v) ∈ T) ∧
        1 + ∑ v, ((o.children v).card - 1) ≤ (leaves T).card + 2*o.marks.card := by
  classical
  intro S
  obtain ⟨l,nd,full,score⟩ := PieceRace.exists_order y S (fun i hi => (mem_filter.mp hi).2) pay
  obtain ⟨o,hroot,hcov,hp⟩ := order_of_columns hn feas full
  obtain ⟨T,ht,keep,_,localBound⟩ := o.repair conn
  refine ⟨l,nd,full,score,o,hroot,hcov,hp,T,ht,keep,?_⟩
  have h := localBound univ
  have leavesEq := leaf_count_eq_two_add_sum_excess ht hn
  omega

end
end MWISTMLST.Upgrade.Leaf.PieceLP
