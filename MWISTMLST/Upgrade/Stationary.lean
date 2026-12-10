module

public import MWISTMLST.Upgrade.Matched
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Existence on the original graph, before support sparsification.
This compactness proof does not assert a running time. -/
theorem exists_stationary_point {G : SimpleGraph V} (hG : G.Connected) (w : V → ℝ) :
    ∃ x, InSTPoly G x ∧ Stationary G w (excess G x) 0 := by
  classical
  let P := {x | InSTPoly G x}
  have hPc : IsCompact P := by
    dsimp [P]; rw [inSTPoly_eq_convexHull]
    exact ((trees G).image chi).finite_toSet.isCompact_convexHull ℝ
  have hPv : Convex ℝ P := by
    dsimp [P]; rw [inSTPoly_eq_convexHull]; exact convex_convexHull ..
  obtain ⟨U, hU⟩ := trees_nonempty hG
  let F := fun x : Sym2 V → ℝ => ∑ v, w v * phi (excess G x v)
  obtain ⟨x, hx, hm⟩ := hPc.exists_isMaxOn (show P.Nonempty from ⟨_, chi_inSTPoly hU⟩)
    (f := F) (by unfold F excess phi; fun_prop)
  refine ⟨x, hx, ?_⟩
  intro T hT
  let a := excess G x
  let b := fun v => (degree T v : ℝ) - 1 - a v
  let f := fun t : ℝ => ∑ v, w v * phi (a v + t * b v)
  have hseg : IsMaxOn f (Set.Icc 0 1) 0 := by
    intro t ht
    have hc := hPv hx (show chi T ∈ P from chi_inSTPoly hT)
      (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
    have he (v : V) : excess G ((1-t) • x + t • chi T) v = a v+t*b v := by
      simp only [a, b, excess, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sum_add_distrib, ← mul_sum, sum_incident_chi hT]
      ring
    change f t ≤ f 0
    have hcmp : F ((1-t) • x + t • chi T) ≤ F x := hm hc
    simpa only [F, he, f, zero_mul, add_zero, a] using hcmp
  have hd : HasDerivAt f (∑ v, w v * (slope (a v) * b v)) 0 := by
    apply HasDerivAt.fun_sum
    intro v _
    have h := ((hasDerivAt_id (0:ℝ)).mul_const (b v)).const_add (a v)
    simpa [Function.comp_def] using
      (((derivPhi (a v + 0*b v)).comp 0 h).const_mul (w v))
  have hc : (1 : ℝ) ∈ posTangentConeAt (Set.Icc (0:ℝ) 1) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    simp [segment_eq_Icc]
  simpa using hseg.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasDerivWithinAt.hasFDerivWithinAt hc

/-- The two forest classes may overlap after extension to spanning trees. -/
theorem twoTreeCover_of_forests {H A B : SimpleGraph V} (hH : H.Connected)
    (ha : A ≤ H) (hb : B ≤ H) (fa : A.IsAcyclic) (fb : B.IsAcyclic)
    (cover : edges H ⊆ edges A ∪ edges B) :
    ∃ S ∈ trees H, ∃ T ∈ trees H, edges H ⊆ S ∪ T := by
  classical
  obtain ⟨S, hAS, hSH, hS⟩ := hH.exists_isTree_le_of_le_of_isAcyclic ha fa
  obtain ⟨T, hBT, hTH, hT⟩ := hH.exists_isTree_le_of_le_of_isAcyclic hb fb
  exact ⟨_, mem_trees.mpr ⟨S, hSH, hS, rfl⟩, _, mem_trees.mpr ⟨T, hTH, hT, rfl⟩,
    cover.trans (union_subset_union (SimpleGraph.edgeFinset_mono hAS)
      (SimpleGraph.edgeFinset_mono hBT))⟩

end
end MWISTMLST.Upgrade.Internal
