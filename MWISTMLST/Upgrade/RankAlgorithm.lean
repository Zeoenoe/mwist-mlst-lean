module

public import MWISTMLST.Upgrade.OracleTrace
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open SimpleGraph
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

/-- Process the heavier prefix first. A new edge belongs to the greedy
basis precisely when the prefix rank increases. The second component
counts a scan of the remaining edges and two rank calls per level. -/
def rankTree (c : Sym2 V → ℝ) : ℕ → Finset (Sym2 V) → Finset (Sym2 V) × ℕ
  | 0,_ => (∅,0)
  | k+1,S =>
    match S.toList.argmin c with
    | none => (∅,0)
    | some a =>
      let p := rankTree c k (S.erase a)
      (if gRank (S.erase a) < gRank S then insert a p.1 else p.1,
        p.2 + (S.card+2))

private theorem extend_rank {S : Finset (Sym2 V)} {a : Sym2 V} {F : SimpleGraph V}
    (hf : edges F ⊆ S.erase a) (ha : F.IsAcyclic) (hc : (edges F).card = gRank (S.erase a)) :
    ∃ K : SimpleGraph V, F ≤ K ∧ edges K ⊆ S ∧ K.IsAcyclic ∧
      (edges K).card = gRank S ∧
      (if gRank (S.erase a) < gRank S then insert a (edges F) else edges F) = edges K := by
  obtain ⟨K,le,hs,ac,ck⟩ := fullForest ha (hf.trans (erase_subset ..))
  have sub := subEdges le
  have eq : edges F = edges K ∩ S.erase a :=
    eq_of_subset_of_card_le (subset_inter sub hf) ((restrictForest ac _).trans_eq hc.symm)
  refine ⟨K,le,hs,ac,ck,?_⟩
  split
  next h =>
    have mem : a ∈ edges K := by
      by_contra no
      have j : edges K ⊆ S.erase a := fun i hi =>
        mem_erase.mpr ⟨by rintro rfl; contradiction,hs hi⟩
      have b := acyclic_le_rank ac j
      omega
    apply Subset.antisymm (insert_subset mem sub)
    intro i hi
    by_cases he : i = a
    · exact mem_insert.mpr (.inl he)
    · rw [eq]
      exact mem_insert.mpr (.inr (mem_inter.mpr ⟨hi,mem_erase.mpr ⟨he,hs hi⟩⟩))
  next h => exact eq_of_subset_of_card_le sub (by omega)

theorem rankTree_spec (c : Sym2 V → ℝ) (k : ℕ) (S : Finset (Sym2 V)) (hk : S.card = k) :
    (rankTree c k S).2 ≤ k*(k+2) ∧
    ∃ F : SimpleGraph V, edges F = (rankTree c k S).1 ∧ edges F ⊆ S ∧
      F.IsAcyclic ∧ (edges F).card = gRank S ∧
      ∀ (z : Sym2 V → ℝ), (∀ J, ∑ e ∈ J, z e ≤ (gRank J : ℝ)) →
      ∀ b : ℝ, (∀ e ∈ S, b ≤ c e) →
        ∑ e ∈ S, (c e-b)*z e ≤ ∑ e ∈ edges F, (c e-b) := by
  induction k generalizing S with
  | zero =>
    rw [card_eq_zero.mp hk]
    obtain ⟨F,hf,ha,hc⟩ := rank_witness (∅ : Finset (Sym2 V))
    refine ⟨by simp [rankTree],F,subset_empty.mp hf,hf,ha,hc,?_⟩
    simp [subset_empty.mp hf]
  | succ k ih =>
    have ne : S.toList.argmin c ≠ none := by simp; intro h; simp [h] at hk
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ne
    have hm : a ∈ S.toList.argmin c := ha
    have mem : a ∈ S := mem_toList.mp (List.argmin_mem hm)
    have low (i) (hi : i ∈ S) : c a ≤ c i :=
      le_of_not_gt (List.not_lt_of_mem_argmin (mem_toList.mpr hi) hm)
    obtain ⟨bound,F,ef,hf,af,cf,best⟩ :=
      ih (S.erase a) (by rw [card_erase_of_mem mem,hk]; omega)
    obtain ⟨K,le,hs,ac,ck,eq⟩ := extend_rank hf af cf
    rw [rankTree,ha]
    simp only [← ef,eq]
    refine ⟨?_,K,rfl,hs,ac,ck,?_⟩
    · rw [hk]; nlinarith
    intro z hz b hb
    have h : (∑ e ∈ S, (c e-c a)*z e) ≤ ∑ e ∈ edges K, (c e-c a) := by
      have j := sum_erase_add S (fun e => (c e-c a)*z e) mem
      rw [sub_self,zero_mul,add_zero] at j
      rw [← j]
      exact (best z hz (c a) (fun i hi => low i (mem_of_mem_erase hi))).trans
        (sum_le_sum_of_subset_of_nonneg (subEdges le) (fun i hi _ =>
          sub_nonneg.mpr (low i (hs hi))))
    have hw := mul_le_mul_of_nonneg_left (hz S) (sub_nonneg.mpr (hb a mem))
    simp only [sub_mul,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,ck] at h ⊢
    linarith

theorem max_tree (hc : G.Connected) (c : Sym2 V → ℝ) :
    let k := (edges G).card
    let p := rankTree c k (edges G)
    p.2 ≤ k*(k+2) ∧ p.1 ∈ trees G ∧
      ∀ T ∈ trees G, (∑ e ∈ T, c e) ≤ ∑ e ∈ p.1, c e := by
  dsimp only
  obtain ⟨bound,F,eq,hf,af,cf,bst⟩ := rankTree_spec c _ (edges G) rfl
  have le := graph_le_iff.mpr hf
  rw [graph_edges] at le
  obtain ⟨K,hfk,hkg,hkt⟩ := hc.exists_isTree_le_of_le_of_isAcyclic le af
  have hk : edges K ∈ trees G := mem_trees.mpr ⟨K,hkg,hkt,rfl⟩
  rw [gRank_graph hc] at cf
  have identical := eq_of_subset_of_card_le (subEdges hfk) ((tree_card hk).trans_le cf.symm.le)
  refine ⟨bound,by rw [← eq,identical]; exact hk,?_⟩
  intro T ht
  obtain ⟨b,hb⟩ : ∃ b : ℝ, ∀ e ∈ edges G, b ≤ c e := by
    rcases (edges G).eq_empty_or_nonempty with he|he
    · exact ⟨0, by simp [he]⟩
    obtain ⟨i,_,lo⟩ := (edges G).exists_min_image c he
    exact ⟨c i, lo⟩
  have h := bst _ (rank_ineq (chi_inSTPoly ht)) b hb
  rw [← sum_subset (tree_subset ht) (fun e _ he => by simp [chi,he]),
    sum_congr rfl (show ∀ e ∈ T, (c e-b)*chi T e = c e-b from
      fun e he => by simp [chi,he])] at h
  simp only [sum_sub_distrib,sum_const,tree_card ht,cf] at h
  rw [← eq]
  linarith only [h]

def greedyOracle (hc : G.Connected) : TreeOracle G where
  solve c := (rankTree c (edges G).card (edges G)).1
  valid c := (max_tree hc c).2.1
  best c := (max_tree hc c).2.2

end
end MWISTMLST.Upgrade.Internal
