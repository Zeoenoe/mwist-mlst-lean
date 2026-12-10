module

public import MWISTMLST.MLST.ColorTree
import Mathlib.Tactic

/-! # Accounting for coverage and parent activation in the binary rules of Appendix A.3 -/
@[expose] public section
namespace MWISTMLST.MLST.ColorTree
open Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : V}

/-- Sum of a rule statistic over all joins of the derivation. -/
noncomputable def joinScore (a : ColorTree V → ColorTree V → ℝ) : ColorTree V → ℝ
  | leaf _ => 0
  | join l u => a l u + joinScore a l + joinScore a u

/-- A vertex is covered exactly once, by the rule attaching it on the right. -/
theorem joinScore_coverage {t : ColorTree V} (ht : t.Valid G r) (v : V) :
    joinScore (fun _ R => if R.root = v then 1 else 0) t =
      if v ∈ t.vertices ∧ v ≠ t.root then 1 else 0 := by
  classical
  induction t with
  | leaf w => simp [joinScore,root,vertices]
  | join l u ihl ihu =>
    obtain ⟨hl,hu,hdis,_⟩ := ht
    rw [joinScore, ihl hl, ihu hu]
    have hne := Finset.disjoint_left.mp hdis
    by_cases hL : v ∈ l.vertices
    · have hU : v ∉ u.vertices := hne hL
      have hru : u.root ≠ v := fun eq => hU (eq ▸ u.root_mem)
      simp [vertices,root,hL,hU,hru]
    · have hrl : v ≠ l.root := fun eq => hL (eq ▸ l.root_mem)
      by_cases eq : u.root = v
      · subst v
        simp [vertices,root,hL,hrl,u.root_mem]
      · simp [vertices,root,hL,hrl,eq,Ne.symm eq]

private theorem parent_mem_of_arc {t : ColorTree V} {u v : V} (h : (u, v) ∈ t.arcs) :
    u ∈ t.vertices := by
  induction t with
  | leaf w => simp [arcs] at h
  | join l t il it =>
    rcases mem_insert.mp h with he | he
    · have he' : u = l.root := congrArg Prod.fst he
      exact mem_union_left _ (he' ▸ l.root_mem)
    · exact (mem_union.mp he).elim (fun hh => mem_union_left _ (il hh))
        (fun hh => mem_union_right _ (it hh))

private theorem root_has_arc {t : ColorTree V} (ht : t.Valid G r) :
    (∃ i, (t.root,i) ∈ t.arcs) ↔ t.vertices.card ≠ 1 := by
  cases t with
  | leaf w => simp [arcs,vertices]
  | join l u =>
    obtain ⟨_,_,hd,_⟩ := ht
    rw [vertices,card_union_of_disjoint hd]
    have hl := card_pos.mpr ⟨l.root,l.root_mem⟩
    have hu := card_pos.mpr ⟨u.root,u.root_mem⟩
    exact ⟨fun _ => by omega, fun _ => ⟨u.root,mem_insert_self ..⟩⟩

private theorem has_arc_join (l u : ColorTree V) (v : V) :
    (∃ i, (v,i) ∈ (join l u).arcs) ↔
      v = l.root ∨ (∃ i, (v,i) ∈ l.arcs) ∨ ∃ i, (v,i) ∈ u.arcs := by
  classical
  simp only [arcs,mem_insert,Prod.mk.injEq,mem_union,exists_or,exists_and_left,
    exists_eq, and_true]

open Classical in
/-- A rule charges a parent exactly when it adds its first child. This is
the unique join with a singleton left subtree rooted at that vertex. -/
theorem joinScore_active {t : ColorTree V} (ht : t.Valid G r) (v : V) :
    joinScore (fun L _ => if L.root = v ∧ L.vertices.card = 1 then 1 else 0) t =
      if ∃ i, (v,i) ∈ t.arcs then 1 else 0 := by
  classical
  induction t with
  | leaf w => simp [joinScore,arcs]
  | join l u ihl ihu =>
    obtain ⟨hl,hu,hd,_⟩ := ht
    rw [joinScore,ihl hl,ihu hu]
    simp only [has_arc_join]
    by_cases eq : l.root = v
    · subst v
      have hu' : ¬∃ i, (l.root,i) ∈ u.arcs := fun ⟨_,hi⟩ =>
        disjoint_left.mp hd l.root_mem (parent_mem_of_arc hi)
      by_cases hc : l.vertices.card = 1 <;> simp [root_has_arc hl,hu',hc]
    · by_cases hL : ∃ i, (v,i) ∈ l.arcs
      · obtain ⟨i,hi⟩ := hL
        have hU : ¬∃ j, (v,j) ∈ u.arcs := fun ⟨_,hj⟩ =>
          disjoint_left.mp hd (parent_mem_of_arc hi) (parent_mem_of_arc hj)
        simp [eq, show ∃ i, (v,i) ∈ l.arcs from ⟨_,hi⟩, hU]
      · simp [eq, Ne.symm eq,hL]

end MWISTMLST.MLST.ColorTree
