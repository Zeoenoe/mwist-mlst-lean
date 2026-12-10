module

public import MWISTMLST.Upgrade.Stationary
public import Mathlib.Analysis.Convex.KreinMilman

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def degreeSlice (G : SimpleGraph V) (x : Sym2 V → ℝ) :=
  {y | InSTPoly G y ∧ excess G y = excess G x}

theorem exists_extreme_stationary {G : SimpleGraph V} (hc : G.Connected) (w : V → ℝ) :
    ∃ x y, InSTPoly G x ∧ y ∈ (degreeSlice G x).extremePoints ℝ ∧
      InSTPoly G y ∧ excess G y = excess G x ∧ Stationary G w (excess G y) 0 := by
  obtain ⟨x,hx,hst⟩ := exists_stationary_point hc w
  have hP : IsCompact {z | InSTPoly G z} := by
    rw [inSTPoly_eq_convexHull]; exact ((trees G).image chi).finite_toSet.isCompact_convexHull ℝ
  have hclosed : IsClosed {y | excess G y = excess G x} := by
    apply isClosed_eq _ continuous_const
    unfold excess; fun_prop
  have hK : IsCompact (degreeSlice G x) := hP.inter_right hclosed
  obtain ⟨y,hy⟩ := hK.extremePoints_nonempty ⟨x,hx,rfl⟩
  have hh : y ∈ degreeSlice G x := hy.1
  exact ⟨x,y,hx,hy,hh.1,hh.2,hh.2.symm ▸ hst⟩

def positiveSupport (G : SimpleGraph V) (x : Sym2 V → ℝ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ edges G ∧ 0 < x e}

omit [DecidableEq V] in
private theorem edge_coe (G : SimpleGraph V) : (edges G : Set (Sym2 V)) = G.edgeSet := by
  classical unfold edges; exact SimpleGraph.coe_edgeFinset G

theorem positiveSupport_spec {G : SimpleGraph V} {x : Sym2 V → ℝ} (hx : InSTPoly G x) :
    (positiveSupport G x).Connected ∧ positiveSupport G x ≤ G ∧
    InSTPoly (positiveSupport G x) x ∧ excess (positiveSupport G x) x = excess G x := by
  classical
  let H := positiveSupport G x
  have he : H.edgeSet = {e | e ∈ edges G ∧ 0 < x e} := by
    apply (SimpleGraph.edgeSet_eq_iff _ _).mpr
    exact ⟨rfl, Set.disjoint_left.mpr (fun e h => G.not_isDiag_of_mem_edgeFinset h.1)⟩
  have hHG : H ≤ G := SimpleGraph.edgeSet_subset_edgeSet.mp (by
    rw [he, ← edge_coe G]; exact fun e h => h.1)
  have htSub : trees H ⊆ trees G := by
    intro T ht; obtain ⟨K,hK,htr,rfl⟩ := mem_trees.mp ht
    exact mem_trees.mpr ⟨K,hK.trans hHG,htr,rfl⟩
  obtain ⟨a,ha,h1,hs⟩ := hx
  have hn (T) (ht : T ∈ trees G) (e) : 0 ≤ a T * chi T e :=
    mul_nonneg (ha T ht) (by unfold chi; split <;> norm_num)
  have hpos {T} (ht : T ∈ trees G) (hp : 0 < a T) : T ∈ trees H := by
    obtain ⟨K,hK,htree,hE⟩ := mem_trees.mp ht
    refine mem_trees.mpr ⟨K, SimpleGraph.edgeSet_subset_edgeSet.mp ?_,htree,hE⟩
    rw [he, ← edge_coe K, hE]
    intro e h
    have ee : e ∈ T := h
    have hb := single_le_sum (f := fun S => a S * chi S e) (fun S hS => hn S hS e) ht
    rw [← hs e] at hb
    exact ⟨tree_subset ht ee, hp.trans_le (by simpa [chi,ee] using hb)⟩
  have out {T} (ht : T ∈ trees G) (h : T ∉ trees H) : a T = 0 :=
    le_antisymm (not_lt.mp (fun hp => h (hpos ht hp))) (ha T ht)
  have h1' : ∑ T ∈ trees H, a T = 1 :=
    (sum_subset htSub (fun S hS h => out hS h)).trans h1
  have hH : H.Connected := by
    obtain ⟨T,hT⟩ : (trees H).Nonempty := by
      by_contra! hh; simp [hh] at h1'
    obtain ⟨K,hK,htr,-⟩ := mem_trees.mp hT
    exact htr.connected.mono hK
  refine ⟨hH,hHG,⟨a,fun T ht => ha T (htSub ht),h1',?_⟩,?_⟩
  · intro e; rw [hs e]
    exact (sum_subset htSub (fun T hT h => by simp [out hT h])).symm
  · funext v; unfold excess
    apply congrArg (· - 1)
    apply sum_subset (filter_subset_filter _ (SimpleGraph.edgeFinset_mono hHG))
    intro e hG hH'
    have h0 : 0 ≤ x e := (hs e) ▸ sum_nonneg (fun T ht => hn T ht e)
    apply le_antisymm _ h0; by_contra! hp
    have hin : e ∈ edges H := by
      change e ∈ (edges H : Set (Sym2 V)); rw [edge_coe, he]
      exact ⟨(mem_filter.mp hG).1,hp⟩
    exact hH' (mem_filter.mpr ⟨hin,(mem_filter.mp hG).2⟩)

end
end MWISTMLST.Upgrade.Internal
