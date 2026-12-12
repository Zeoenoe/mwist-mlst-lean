module

public import MWISTMLST.Upgrade.QuadModels
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset
noncomputable section
variable {I K : Type*} [DecidableEq I] [DecidableEq K]

theorem max_pair (y : I → ℝ) (P : Finset K) (C : K → Finset I) (h : P.card = 4) :
    ∃ a b c d, P = {a,b,c,d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∀ i ∈ P, ∀ j ∈ P, i ≠ j → mass y (C i ∩ C j) ≤ mass y (C a ∩ C b) := by
  let D := (P ×ˢ P).filter (fun e => e.1 ≠ e.2)
  have ne : D.Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (P.erase i).card by rw [card_erase_of_mem hi]; omega)
    exact ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨(mem_erase.mp hj).2,hi⟩,(mem_erase.mp hj).1⟩⟩
  obtain ⟨⟨a,b⟩,hab,best⟩ := exists_max_image D (fun p => mass y (C p.1 ∩ C p.2)) ne
  obtain ⟨sub,ab⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp sub
  change a ≠ b at ab
  change a ∈ P at ha
  change b ∈ P at hb
  have hb' := mem_erase.mpr ⟨ab.symm,hb⟩
  have sz : ((P.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem hb',card_erase_of_mem ha,h]
  obtain ⟨c,d,cd,e⟩ := card_eq_two.mp sz
  have pick (i) (hi : i ∈ ({c,d} : Finset K)) : a ≠ i ∧ b ≠ i := by
    rw [← e] at hi
    exact ⟨(mem_erase.mp (mem_erase.mp hi).2).1.symm,(mem_erase.mp hi).1.symm⟩
  obtain ⟨ac,bc⟩ := pick c (by simp)
  obtain ⟨ad,bd⟩ := pick d (by simp)
  refine ⟨a,b,c,d,?_,ab,ac,ad,bc,bd,cd,?_⟩
  · rw [← e,insert_erase hb',insert_erase ha]
  · intro i hi j hj ij; exact best (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ij⟩)

set_option maxHeartbeats 800000 in
private theorem no_multi (P : Finset K) (C : K → Finset I) (F : Finset I) {a b c d : K}
    (eq : P = {a,b,c,d}) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    F \ multiMiss F P C = F ∩ atLeastThree (C a) (C b) (C c) (C d) := by
  ext i
  simp only [multiMiss,mem_sdiff,mem_filter,atLeastThree,mem_union,mem_inter]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi,?_⟩
    have pair {u v} (hu : u ∈ P) (hv : v ∈ P) (ne : u ≠ v) : i ∈ C u ∨ i ∈ C v := by
      by_contra! no; exact h ⟨hi,u,hu,v,hv,ne,no⟩
    have ma : a ∈ P := by simp [eq]
    have mb : b ∈ P := by simp [eq]
    have mc : c ∈ P := by simp [eq]
    have md : d ∈ P := by simp [eq]
    by_cases na : i ∈ C a
    · by_cases nb : i ∈ C b
      · rcases pair mc md cd with nc|nd
        · exact Or.inl (.inl (.inl ⟨⟨na,nb⟩,nc⟩))
        · exact Or.inl (.inl (.inr ⟨⟨na,nb⟩,nd⟩))
      · exact Or.inl (.inr ⟨⟨na,(pair mb mc bc).resolve_left nb⟩,(pair mb md bd).resolve_left nb⟩)
    · exact Or.inr ⟨⟨(pair ma mb ab).resolve_left na,(pair ma mc ac).resolve_left na⟩,
        (pair ma md ad).resolve_left na⟩
  · rintro ⟨hi,h⟩
    refine ⟨hi,?_⟩
    rintro ⟨_,u,hu,v,hv,ne,nu,nv⟩
    simp only [eq,mem_insert,mem_singleton] at hu hv
    grind

theorem four_targets {y : I → ℝ} {S F : Finset I} {f : I} {J : I → Finset I}
    (r : Race y S F f J) (P : Finset K) (C : K → Finset I) (sz : P.card = 4)
    (target : ∀ i ∈ P, Target y S f (P.image C) (C i)) :
    y f*(22/9+1/900) ≤ mean y S (inner C f P) +
      (∑ g ∈ F, earn y S F J f (P.image C) g) + y f/(9*mass y F) := by
  obtain ⟨a,b,c,d,eq,ab,ac,ad,bc,bd,cd,best⟩ := max_pair y P C sz
  have ta := target a (by simp [eq])
  have tb := target b (by simp [eq])
  have tc := target c (by simp [eq])
  have td := target d (by simp [eq])
  obtain ⟨common,h,p⟩ := r.four_models ta tb tc td
  have b0 : 0 ≤ mass y (C a ∩ C b) :=
    sum_nonneg fun i hi => (r.pos i (ta.2.1 (mem_inter.mp hi).1)).le
  have b1 : mass y (C a ∩ C b) ≤ 1 := (r.mono inter_subset_left ta.2.1).trans_eq ta.2.2.2
  have flip (M : Finset I) (sub : M ⊆ F) : mass y (F \ M) = mass y F - mass y M :=
    eq_sub_of_add_eq (sum_sdiff sub)
  have e : F \ missed F P C = F ∩ (C a ∩ C b ∩ C c ∩ C d) := by
    ext i; simp [missed,eq]; tauto
  have e1 := flip (missed F P C) (filter_subset _ _)
  have e2 := flip (multiMiss F P C) (filter_subset _ _)
  rw [e] at e1
  rw [no_multi P C F eq ab ac ad bc bd cd] at e2
  have id : inner C f P = withinFour (C a) (C b) (C c) (C d) f := by
    funext l
    have count : ((winners C f P l).card:ℝ) =
        ∑ e ∈ P, gate (C e) f (fun _ => 1) l := by
      simp_rw [first_gate,← first_won C]; simp [winners]
    unfold inner
    rw [count,eq]
    simp [withinFour,ab,ac,ad,bc,bd,cd,add_assoc]
  rw [e1] at common h p
  rw [e2,show mass y F - mass y (multiMiss F P C) - (mass y F - mass y (missed F P C)) =
    mass y (missed F P C)-mass y (multiMiss F P C) by ring] at h
  apply r.pay_four P C target b0 b1 best common
  · rwa [id]
  · rwa [id]

end
end MWISTMLST.Upgrade.Leaf.PieceRace
