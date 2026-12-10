module

public import MWISTMLST.MLST.PieceBasic
import Mathlib.Tactic

/-! # Bottom-up decomposition of rooted trees into bounded pieces -/

@[expose] public section
namespace MWISTMLST.MLST
open Finset Function
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {r : V}

/-- An orientation toward the global root. Depth decreases strictly along every
nonroot parent arc and the pinning condition is already enforced. -/
structure Orientation (G : SimpleGraph V) (r : V) where
  parent : V → V
  depth : V → ℕ
  at_root : parent r = r
  decreasing : ∀ i, i ≠ r → depth (parent i) < depth i
  adj : ∀ i, i ≠ r → G.Adj (parent i) i
  pin : ∀ i, G.Adj r i → parent i = r

namespace Orientation
variable (o : Orientation G r)

theorem reaches_root (o : Orientation G r) (i : V) : ∃ k : ℕ, o.parent^[k] i = r := by
  by_cases hi : i = r
  · exact ⟨0,hi⟩
  · obtain ⟨k,hk⟩ := reaches_root o (o.parent i)
    exact ⟨k+1, by simpa [iterate_succ_apply] using hk⟩
termination_by o.depth i
decreasing_by exact o.decreasing i hi

private theorem iter_depth (u : V) (k : ℕ) : o.depth (o.parent^[k] u) ≤ o.depth u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    refine (ih _).trans ?_
    by_cases h : u = r
    · simp [h, o.at_root]
    · exact (o.decreasing _ h).le

/-- Restrict the orientation to a block closed toward its attachment vertex. -/
def toPiece {B : ℕ} (a : V) (C : Finset V) (hA : a ∉ C) (hr : r ∉ C)
    (hc : C.Nonempty) (hs : C.card ≤ 2 * B) (hpar : ∀ v ∈ C, o.parent v = a ∨ o.parent v ∈ C) :
    Piece G r B := by
  classical
  let p := fun v => if v ∈ C then o.parent v else v
  have go (v : V) (hv : v ∈ C) : ∃ k, p^[k] v = a := by
    induction nd : o.depth v using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      rcases hpar v hv with h | h
      · exact ⟨1, by simpa [p,hv] using h⟩
      · have hd := o.decreasing v (fun he => hr (he ▸ hv))
        obtain ⟨k,hk⟩ := ih _ (nd ▸ hd) (o.parent v) h rfl
        exact ⟨k+1, by simpa [iterate_succ_apply,p,hv] using hk⟩
  exact ⟨a, C, p, hA, fun v hv => by simp [p,hv], fun v hv => by simpa [p,hv] using hpar v hv,
    go, fun v hv => by simpa [p,hv] using o.adj v (fun he => hr (he ▸ hv)), hc, hs, hr,
    fun v hv ha => by simpa [p,hv] using o.pin v ha⟩

private def branch (S : Finset V) (q : V) : Finset V := by
  classical exact S.filter (fun u => ∃ k : ℕ, o.parent^[k] u = q)

private theorem mem_branch {S : Finset V} {q u : V} :
    u ∈ o.branch S q ↔ u ∈ S ∧ ∃ k : ℕ, o.parent^[k] u = q := by
  classical exact mem_filter

variable [DecidableEq V]

private def below (S : Finset V) (q : V) := (o.branch S q).erase q

omit [DecidableEq V] in
private theorem branch_up {S : Finset V} {q u : V} (hu : u ∈ S)
    (hp : o.parent u ∈ o.branch S q) : u ∈ o.branch S q := by
  obtain ⟨_,k,h⟩ := o.mem_branch.mp hp
  exact o.mem_branch.mpr ⟨hu, k+1, by simpa [iterate_succ_apply] using h⟩

/-- First prefix of a list of blocks whose union reaches the threshold.
The last block adds at most `B` vertices. -/
private theorem select_blocks {A : Finset V} {C : V → Finset V} {B : ℕ} (hB : 0 < B)
    (hbig : B ≤ (A.biUnion C).card) (hs : ∀ i ∈ A, (C i).card ≤ B) :
    ∃ Q ⊆ A, B ≤ (Q.biUnion C).card ∧ (Q.biUnion C).card ≤ 2 * B - 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at hbig; omega
  | @insert a A ha ih =>
    by_cases h : B ≤ (A.biUnion C).card
    · obtain ⟨Q,hQ,h₁,h₂⟩ := ih h (fun i hi => hs _ (mem_insert_of_mem hi))
      exact ⟨Q,hQ.trans (subset_insert ..),h₁,h₂⟩
    · refine ⟨_,Subset.rfl,hbig,?_⟩
      rw [biUnion_insert]
      have := card_union_le (C a) (A.biUnion C)
      have := hs a (mem_insert_self ..)
      omega

omit [DecidableEq V] in
private theorem iter_closed {S : Finset V} (hclosed : ∀ i ∈ S, o.parent i = r ∨ o.parent i ∈ S)
    {i : V} (hi : i ∈ S) (k : ℕ) : o.parent^[k] i = r ∨ o.parent^[k] i ∈ S := by
  induction k with
  | zero => exact Or.inr hi
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ih.elim (fun h => Or.inl (by rw [h,o.at_root])) (hclosed _)

/-- Remove a union of whole child branches at a deepest vertex whose
remaining strict descendant set reaches the threshold. -/
private theorem cut [Finite V] {S : Finset V} {B : ℕ} (hB : 0 < B) (hsize : B ≤ S.card)
    (hr : r ∉ S) (hclosed : ∀ i ∈ S, o.parent i = r ∨ o.parent i ∈ S) :
    ∃ (a : V) (C : Finset V), C ⊆ S ∧ a ∉ C ∧ B ≤ C.card ∧ C.card ≤ 2 * B - 1 ∧
      (∀ i ∈ C, o.parent i = a ∨ o.parent i ∈ C) ∧
      (∀ i ∈ S \ C, o.parent i = r ∨ o.parent i ∈ S \ C) := by
  classical
  let _ := Fintype.ofFinite V
  let A := univ.filter (fun v : V => B ≤ (o.below S v).card)
  have hroot : o.below S r = S := by
    ext u
    simp only [below,mem_erase,o.mem_branch]
    exact ⟨fun h => h.2.1,fun h => ⟨fun e => hr (e ▸ h), h,o.reaches_root _⟩⟩
  have hrA : r ∈ A := by simp [A,hroot,hsize]
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image A o.depth ⟨r,hrA⟩
  let kids := S.filter (fun q => o.parent q = v)
  have small (q : V) (hq : q ∈ kids) : (o.branch S q).card ≤ B := by
    obtain ⟨hqS,hp⟩ := mem_filter.mp hq
    have hqv := o.decreasing q (fun h => hr (h ▸ hqS))
    rw [hp] at hqv
    have hqA : q ∉ A := fun h => hqv.not_ge (hmax q h)
    have hlt : (o.below S q).card < B := by simpa [A] using hqA
    have hq' : q ∈ o.branch S q := o.mem_branch.mpr ⟨hqS,0,rfl⟩
    simp only [below,card_erase_of_mem hq'] at hlt
    omega
  have cover : o.below S v ⊆ kids.biUnion (o.branch S) := by
    intro u hu
    obtain ⟨huv,hu⟩ := mem_erase.mp hu
    obtain ⟨huS,hit⟩ := o.mem_branch.mp hu
    let k := Nat.find hit
    have hk : o.parent^[k] u = v := Nat.find_spec hit
    cases he : k with
    | zero => exact False.elim (huv (by simpa [he] using hk))
    | succ j =>
      let q := o.parent^[j] u
      have hp : o.parent q = v := by simpa [he,iterate_succ_apply',q] using hk
      have hne : q ≠ v := Nat.find_min hit (by change j < k; omega)
      have hqr : q ≠ r := fun h => hne (hp ▸ (by rw [h,o.at_root] : q = o.parent q))
      have hq : q ∈ S := (o.iter_closed hclosed huS j).resolve_left hqr
      exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,hp⟩,o.mem_branch.mpr ⟨huS,j,rfl⟩⟩
  have hBunion := (mem_filter.mp hv).2.trans (card_le_card cover)
  obtain ⟨Q,hQ,hlo,hhi⟩ := select_blocks hB hBunion small
  let C := Q.biUnion (o.branch S)
  have hsub : C ⊆ S := fun _ h => by
    obtain ⟨q,_,hu⟩ := mem_biUnion.mp h
    exact (o.mem_branch.mp hu).1
  refine ⟨v,C,hsub,?_,hlo,hhi,?_,?_⟩
  · intro h
    obtain ⟨q,hq,hvq⟩ := mem_biUnion.mp h
    obtain ⟨hqS,hp⟩ := mem_filter.mp (hQ hq)
    obtain ⟨_,j,hj⟩ := o.mem_branch.mp hvq
    have hj' := o.iter_depth v j
    rw [hj] at hj'
    have hd := o.decreasing q (fun he => hr (he ▸ hqS))
    rw [hp] at hd
    omega
  · intro i hi
    obtain ⟨q,hq,hi⟩ := mem_biUnion.mp hi
    obtain ⟨hqS,hp⟩ := mem_filter.mp (hQ hq)
    obtain ⟨hiS,j,hj⟩ := o.mem_branch.mp hi
    cases j with
    | zero => exact Or.inl ((congrArg o.parent hj).trans hp)
    | succ j =>
      rw [iterate_succ_apply] at hj
      have hnr : o.parent i ≠ r := by
        intro he
        rw [he, Function.IsFixedPt.iterate o.at_root j] at hj
        exact hr (hj.symm ▸ hqS)
      refine Or.inr (mem_biUnion.mpr ⟨q,hq,o.mem_branch.mpr ⟨?_,j,hj⟩⟩)
      exact (hclosed i hiS).resolve_left hnr
  · intro i hi
    obtain ⟨hiS,hiC⟩ := mem_sdiff.mp hi
    exact (hclosed i hiS).imp_right fun hp => mem_sdiff.mpr ⟨hp,fun h => by
      obtain ⟨q,hq,hpq⟩ := mem_biUnion.mp h
      exact hiC (mem_biUnion.mpr ⟨q,hq,o.branch_up hiS hpq⟩)⟩

/-- A partition into directed rooted pieces. Counts of zero or one in the
coverage equation express both disjointness and exhaustion of all parent arcs. -/
theorem partition [Finite V] (o : Orientation G r) {B : ℕ} (hB : 0 < B) (S : Finset V) (hr : r ∉ S)
    (hclosed : ∀ i ∈ S, o.parent i = r ∨ o.parent i ∈ S) :
    ∃ Q : Finset (Piece G r B),
      (∀ i, (Q.filter (fun f => i ∈ f.covered)).card = if i ∈ S then 1 else 0) ∧
      (∀ f ∈ Q, f.covered.card ≤ 2 * B - 1 ∧ ∀ i ∈ f.covered, f.parent i = o.parent i) ∧
      Q.card * B ≤ S.card + B := by
  classical
  by_cases hsize : B ≤ S.card
  · obtain ⟨a,C,hCs,ha,hlow,hhi,hp,hrest⟩ := o.cut hB hsize hr hclosed
    have hc : C.Nonempty := card_pos.mp (by omega)
    let f : Piece G r B := o.toPiece a C ha (fun h => hr (hCs h)) hc (by omega) hp
    obtain ⟨Q,hcov,hpar,hcount⟩ := partition o hB (S \ C) (fun h => hr (mem_sdiff.mp h).1) hrest
    have hf : f ∉ Q := by
      obtain ⟨i,hi⟩ := hc
      have hx := hcov i
      have hz : (Q.filter (fun t => i ∈ t.covered)) = ∅ := card_eq_zero.mp (by simpa [hi] using hx)
      intro h
      have hm : f ∈ Q.filter (fun t => i ∈ t.covered) := mem_filter.mpr ⟨h,hi⟩
      rw [hz] at hm
      exact notMem_empty _ hm
    refine ⟨insert f Q,?_,?_,?_⟩
    · intro i
      rw [filter_insert]
      by_cases h : i ∈ C
      · have hiS := hCs h
        simp [show f.covered = C from rfl, h,hiS,hcov, card_insert_of_notMem, hf]
      · simp [show f.covered = C from rfl,h,hcov]
    · intro g hg
      rcases mem_insert.mp hg with rfl | h
      · exact ⟨hhi,fun i hi => by change i ∈ C at hi; simp [f,toPiece,hi]⟩
      · exact hpar g h
    · rw [card_insert_of_notMem hf,Nat.add_mul,one_mul]
      have := Finset.card_le_card hCs
      rw [card_sdiff_of_subset hCs] at hcount
      omega
  · by_cases hs : S.Nonempty
    · let f : Piece G r B := o.toPiece r S hr hr hs (by omega) hclosed
      refine ⟨{f},?_,?_,?_⟩
      · intro i
        by_cases h : i ∈ S <;> simp [Finset.filter_singleton,show f.covered = S from rfl,h]
      · intro g hg
        obtain rfl := mem_singleton.mp hg
        exact ⟨by change S.card ≤ _; omega,fun i hi => by change i ∈ S at hi; simp [f,toPiece,hi]⟩
      · simp
    · exact ⟨∅,by simp [not_nonempty_iff_eq_empty.mp hs],by simp,by simp⟩
termination_by S.card
decreasing_by
  rw [card_sdiff_of_subset hCs]
  have := card_le_card hCs
  omega

end Orientation
end
end MWISTMLST.MLST

