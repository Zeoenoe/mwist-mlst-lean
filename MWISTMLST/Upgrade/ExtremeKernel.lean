module

public import MWISTMLST.Upgrade.RankGreedy
public import MWISTMLST.Upgrade.SparsePoint
public import MWISTMLST.Upgrade.TightRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Column independence on a degree-preserving slice. The inactive
inequalities are kept feasible on a common neighborhood of zero. -/
@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset Filter Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem edge_positive_iff {G : SimpleGraph V} {y : Sym2 V → ℝ} {e : Sym2 V} :
    e ∈ edges (positiveSupport G y) ↔ e ∈ edges G ∧ 0 < y e := by
  rw [inEdges,positiveSupport,SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h,G.not_isDiag_of_mem_edgeSet (inEdges.mp h.1)⟩⟩

/-- The common kernel of all tight rank rows and all vertex rows is trivial
on the edge coordinates. Nonnegativity is implicit in the full rank system. -/
theorem extreme_column_kernel {G : SimpleGraph V} (hc : G.Connected)
    {x y : Sym2 V → ℝ} (hy : y ∈ (degreeSlice G x).extremePoints ℝ)
    (d : Sym2 V → ℝ) (hs : ∀ e, e ∉ edges G → d e = 0)
    (ht : ∀ S ⊆ edges G, (∑ e ∈ S, y e) = gRank S → ∑ e ∈ S, d e = 0)
    (hv : ∀ v, ∑ e ∈ incident (edges G) v, d e = 0) : d = 0 := by
  classical
  have hx : y ∈ degreeSlice G x := hy.1
  let p (t : ℝ) (e : Sym2 V) := y e + t * d e
  have hsum (t) (S : Finset (Sym2 V)) :
      ∑ e ∈ S, p t e = (∑ e ∈ S, y e) + t * ∑ e ∈ S, d e := by
    simp only [p,sum_add_distrib,mul_sum]
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), ∀ S : Finset (Sym2 V), S ⊆ edges G →
      ∑ e ∈ S, p t e ≤ (gRank S : ℝ) := by
    apply eventually_all.mpr
    intro S
    by_cases h : S ⊆ edges G
    · rcases (rank_ineq hx.1 S).eq_or_lt with he|hl
      · exact Eventually.of_forall fun t _ => by rw [hsum,ht S h he,he,mul_zero,add_zero]
      have cn : Continuous (fun t : ℝ => (∑ e ∈ S, y e) + t * ∑ e ∈ S, d e) := by fun_prop
      have hp := cn.continuousAt.eventually (gt_mem_nhds (show
        (∑ e ∈ S, y e) + (0:ℝ) * (∑ e ∈ S, d e) < gRank S by simpa using hl))
      exact hp.mono fun t he _ => by rw [hsum]; exact le_of_lt he
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), p t ∈ degreeSlice G x := by
    filter_upwards [hf] with t h
    refine ⟨inSTPoly_of_rank hc ?_ ?_ h,?_⟩
    · intro e he
      obtain ⟨a,_,_,hsum'⟩ := hx.1
      have h0 : y e = 0 := by
        rw [hsum']
        exact sum_eq_zero fun T hT => by
          simp [chi,show e ∉ T from fun h' => he (tree_subset hT h')]
      simp [p,h0,hs e he]
    · have ht' := rank_total hc hx.1
      rw [hsum,ht _ (Subset.refl _) ht',mul_zero,add_zero,ht']
    · rw [← hx.2]; funext v
      unfold excess; rw [hsum,hv,mul_zero,add_zero]
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), p (-t) ∈ degreeSlice G x :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto).eventually hp
  obtain ⟨t,⟨h1,h2⟩,h3⟩ := ((hp.and hm).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds) |>.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := h3
  have he : p t = y := by
    apply hy.2 h1 h2
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext e; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,p]; ring
  funext e
  have hh : y e + t * d e = y e := congrFun he e
  exact (mul_eq_zero.mp (show t * d e = 0 by linarith)).resolve_left ht0.ne'

theorem restricted_tight_rows {G : SimpleGraph V} (hc : G.Connected)
    {y : Sym2 V → ℝ} (hy : InSTPoly G y) {J : Finset (Sym2 V)}
    (hj : J ⊆ edges (positiveSupport G y)) :
    ∃ P : Finset (Finset (Sym2 V)), P.card ≤ gRank J ∧
      ∀ d : Sym2 V → ℝ, (∀ e, e ∉ J → d e = 0) → (∀ I ∈ P, ∑ e ∈ I, d e = 0) →
        ∀ S ⊆ edges G, (∑ e ∈ S, y e) = gRank S → ∑ e ∈ S, d e = 0 := by
  have hr : gRank (∅ : Finset (Sym2 V)) = 0 := by
    obtain ⟨K,hK,_,he⟩ := rank_witness (∅ : Finset (Sym2 V))
    rw [← he,subset_empty.mp hK,card_empty]
  obtain ⟨P,h,k⟩ := tight_rows_interval gRank y gRank_mono gRank_submod (rank_ineq hy)
    J (fun _ he => (edge_positive_iff.mp (hj he)).2) ∅ (edges G)
    (empty_subset _) (by simp [hr]) (rank_total hc hy)
  refine ⟨P,(Nat.le_add_right _ _).trans (h.trans (gRank_mono inter_subset_right)),?_⟩
  intro d hd hP S hs he
  simpa [inter_eq_right.mpr hs] using k d hd hP S he

end
end MWISTMLST.Upgrade.Internal
