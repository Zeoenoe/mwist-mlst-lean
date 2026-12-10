module

public import MWISTMLST.MWIST.LP
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset Sym2

/-- Group a parent's ordered children, keeping at most one short block. -/
def childBlocks {V : Type*} (l : List V) : List (List V) :=
  if l.length = 0 then [] else if l.length ≤ 16 then [l] else
    l.take 16 :: childBlocks (l.drop 16)
termination_by l.length
decreasing_by simp; omega

theorem childBlocks_spec {V : Type*} (l : List V) :
    (childBlocks l).flatten = l ∧
    (∀ g ∈ childBlocks l, 0 < g.length ∧ g.length ≤ 16) ∧
    ((childBlocks l).filter fun g => g.length < 16).length ≤ 1 := by
  rw [childBlocks]
  split
  · rename_i h; simp [List.length_eq_zero_iff.mp h]
  · split
    · have hlen : 0 < l.length := by omega
      simp_all [List.filter_cons]; split <;> simp_all
    · have ih := childBlocks_spec (l.drop 16)
      have h16 : (l.take 16).length = 16 := by simp; omega
      simpa [ih.1, h16, ih.2.2] using ih.2.1
termination_by l.length
decreasing_by simp; omega

private theorem nearer {V : Type*} {K : SimpleGraph V} (ht : K.Connected)
    {u r : V} (h : u ≠ r) : ∃ p, K.Adj u p ∧ K.dist p r < K.dist u r := by
  obtain ⟨walk,hw⟩ := ht.exists_walk_length_eq_dist u r
  cases walk with
  | nil => exact (h rfl).elim
  | @cons _ p _ edge tail =>
    refine ⟨_,edge,?_⟩
    have hd := K.dist_le tail
    simp only [SimpleGraph.Walk.length_cons] at hw
    omega

/-- From an actual spanning tree obtain parent edges and groups of children.
The image equality covers *all* of T, not merely a forest contained in T. -/
theorem rootedGroups_of_tree {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hT : T ∈ trees G) (r : V) :
    ∃ (p : V → V) (depth : V → ℕ) (groups : V → List (List V)),
      (∀ u, u ≠ r → G.Adj u (p u) ∧ depth (p u) < depth u) ∧
      (({r}ᶜ : Finset V).image fun u => s(u,p u)) = T ∧
      ∀ v, (groups v).flatten.Nodup ∧
        (∀ u, u ∈ (groups v).flatten ↔ u ≠ r ∧ p u = v) ∧
        (∀ g ∈ groups v, 0 < g.length ∧ g.length ≤ 16) ∧
        ((groups v).filter fun g => g.length < 16).length ≤ 1 := by
  classical
  obtain ⟨K,hle,ht,rfl⟩ := mem_trees.mp hT
  let p := fun u => if h : u = r then r else (nearer ht.connected h).choose
  have spec (u) (h : u ≠ r) : K.Adj u (p u) ∧ K.dist (p u) r < K.dist u r := by
    simpa [p,h] using (nearer ht.connected h).choose_spec
  let children := fun v => (({r}ᶜ : Finset V).filter fun u => p u = v).toList
  refine ⟨p,(K.dist · r),fun v => childBlocks (children v),fun u h => ⟨hle (spec u h).1,(spec u h).2⟩,?_,?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
      exact SimpleGraph.mem_edgeFinset.mpr ((spec u (by simpa using hu)).1)
    · rw [Finset.card_image_of_injOn]
      · have hc := ht.card_edgeFinset
        change K.edgeFinset.card ≤ _
        simp only [Finset.card_compl, Finset.card_singleton]; omega
      · intro u hu v hv eq
        obtain (h|h) := Sym2.eq_iff.mp eq
        · exact h.1
        · have a := (spec u (by simpa using hu)).2
          have b := (spec v (by simpa using hv)).2
          rw [h.2] at a
          rw [← h.1] at b
          omega
  · intro v
    obtain ⟨hflat,hsize,hshort⟩ := childBlocks_spec (children v)
    rw [hflat]
    exact ⟨Finset.nodup_toList _,by simp [children],hsize,hshort⟩

end MWISTMLST.Upgrade.Leaf
