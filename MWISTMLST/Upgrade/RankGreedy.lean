module

public import MWISTMLST.Upgrade.GraphicRank
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Greedy comparison at successive weight levels. This proves both the
rank description needed for perturbations and the weighted half bound. -/
@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem greedyRank (S : Finset (Sym2 V)) (z c : Sym2 V → ℝ)
    (feas : ∀ J ⊆ S, ∑ e ∈ J, z e ≤ (gRank J : ℝ))
    (pos : ∀ e ∈ S, 0 ≤ c e) :
    ∃ F : SimpleGraph V, edges F ⊆ S ∧ F.IsAcyclic ∧ (edges F).card = gRank S ∧
      (∑ e ∈ S, c e * z e) ≤ ∑ e ∈ edges F, c e := by
  classical
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · obtain ⟨F,hf,ha,hc⟩ := rank_witness (∅ : Finset (Sym2 V))
      exact ⟨F,hf,ha,hc,by rw [subset_empty.mp hf]; simp⟩
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image c hne
    let J := S.erase a
    let b := fun e => c e - c a
    have hp : ∀ e ∈ S, 0 ≤ b e := fun e he => sub_nonneg.mpr (hmin e he)
    obtain ⟨F,hf,hac,_,hval⟩ := ih J (erase_ssubset ha) b
      (fun I hi => feas I (hi.trans (erase_subset ..))) (fun e he => hp e (mem_of_mem_erase he))
    obtain ⟨K,hfk,hk,ak,ck⟩ := fullForest hac (hf.trans (erase_subset ..))
    refine ⟨K,hk,ak,ck,?_⟩
    have hb : (∑ e ∈ S, b e * z e) ≤ ∑ e ∈ edges K, b e := by
      have hh := sum_erase_add _ (fun e => b e * z e) ha
      rw [show b a = 0 by simp [b],zero_mul,add_zero] at hh
      rw [← hh]
      exact hval.trans (sum_le_sum_of_subset_of_nonneg (subEdges hfk) fun e he _ => hp e (hk he))
    have hw := mul_le_mul_of_nonneg_left (feas S (Subset.refl _)) (pos a ha)
    simp only [b,sub_mul,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,ck] at hb
    linarith

theorem greedyTree {G : SimpleGraph V} (hc : G.Connected) (z c : Sym2 V → ℝ)
    (feas : ∀ J ⊆ edges G, ∑ e ∈ J, z e ≤ (gRank J : ℝ))
    (pos : ∀ e ∈ edges G, 0 ≤ c e) :
    ∃ T ∈ trees G, (∑ e ∈ edges G, c e * z e) ≤ ∑ e ∈ T, c e := by
  classical
  obtain ⟨F,hf,hac,_,hval⟩ := greedyRank (edges G) z c feas pos
  have hle := graph_le_iff.mpr hf
  rw [graph_edges] at hle
  obtain ⟨K,hfk,hkg,hkt⟩ := hc.exists_isTree_le_of_le_of_isAcyclic hle hac
  exact ⟨edges K,mem_trees.mpr ⟨K,hkg,hkt,rfl⟩,
    hval.trans (sum_le_sum_of_subset_of_nonneg (subEdges hfk)
      fun e he _ => pos e (subEdges hkg he))⟩

omit [Fintype V] in
private theorem eval_edges (f : StrongDual ℝ (Sym2 V → ℝ)) (S : Finset (Sym2 V))
    (z : Sym2 V → ℝ) (supp : ∀ e, e ∉ S → z e = 0) :
    f z = ∑ e ∈ S, f (Pi.single e 1) * z e := by
  have he : (∑ e ∈ S, z e • (Pi.single e (1:ℝ) : Sym2 V → ℝ)) = z := by
    ext i
    by_cases hi : i ∈ S <;> simp [Finset.sum_apply,Pi.single_apply,hi,mul_ite,
      show i ∉ S → z i = 0 from supp i]
  conv_lhs => rw [← he]
  simp [map_sum, mul_comm]

/-- The rank inequalities and total mass imply membership in the actual
convex hull of tree vectors, not just in a relaxation. -/
theorem inSTPoly_of_rank {G : SimpleGraph V} (hc : G.Connected) {z : Sym2 V → ℝ}
    (supp : ∀ e, e ∉ edges G → z e = 0)
    (size : ∑ e ∈ edges G, z e = (gRank (edges G) : ℝ))
    (feas : ∀ J ⊆ edges G, ∑ e ∈ J, z e ≤ (gRank J : ℝ)) : InSTPoly G z := by
  classical
  let P := {x | InSTPoly G x}
  have cv : Convex ℝ P := by
    unfold P; rw [inSTPoly_eq_convexHull]; exact convex_convexHull ..
  have cl : IsCompact P := by
    unfold P; rw [inSTPoly_eq_convexHull]
    exact ((trees G).image chi).finite_toSet.isCompact_convexHull ℝ
  by_contra hz
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point cv cl.isClosed (show z ∉ P from hz)
  let c : Sym2 V → ℝ := fun e => f (Pi.single e 1)
  let a := ∑ e ∈ edges G, |c e|
  have hn (e) (he : e ∈ edges G) : 0 ≤ c e + a := by
    have h : |c e| ≤ a := single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _) he
    linarith [neg_le_abs (c e)]
  obtain ⟨T,hT,hval⟩ := greedyTree hc z (fun e => c e + a) feas hn
  have ht : f (chi T) = ∑ e ∈ T, c e := by
    rw [eval_edges f T (chi T) (by intro e he; simp [chi, he])]
    exact sum_congr rfl fun e he => by simp [chi,he,c]
  have ht' := hf (chi T) (chi_inSTPoly hT)
  rw [ht] at ht'
  rw [eval_edges f (edges G) z supp] at hu
  change u < ∑ e ∈ edges G, c e * z e at hu
  simp only [add_mul,sum_add_distrib,← mul_sum,size,sum_const,nsmul_eq_mul,tree_card hT,
    gRank_graph hc] at hval
  linarith

end
end MWISTMLST.Upgrade.Internal
