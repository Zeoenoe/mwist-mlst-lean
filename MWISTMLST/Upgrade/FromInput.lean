module

public import MWISTMLST.Upgrade.DegreePolynomial
public import MWISTMLST.Upgrade.Preprocess
public import MWISTMLST.Upgrade.SparsePoint

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Existence of a successful run on a normalized input, conditional only
on the two remaining structural implications. Choosing the extreme point
here uses compactness; this is not a complexity theorem. -/
theorem rounding_of_forest_partition_and_real_roots {G : SimpleGraph V} (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (active : eligibleWeight G w = w) (normal : ∑ v, w v = 1)
    (forest : ∀ x y, InSTPoly G x → y ∈ (degreeSlice G x).extremePoints ℝ →
      let H := positiveSupport G y
      ∃ A B : SimpleGraph V, A ≤ H ∧ B ≤ H ∧ A.IsAcyclic ∧ B.IsAcyclic ∧
        edges H ⊆ edges A ∪ edges B)
    (roots : ∀ (H : SimpleGraph V), H ≤ G → H.Connected → ∀ l : Sym2 V → ℝ,
      (∀ e, 0 < l e) → ∀ v, (excessPGF H l v).Splits) :
    ∃ x y, y ∈ (degreeSlice G x).extremePoints ℝ ∧
      let H := positiveSupport G y
      let τ := (1 / (Fintype.card V : ℝ) / 100000) / ((edges H).card + 1)
      roundMatched H y w τ ∈ trees G ∧ 7/10*optInt G w ≤ internalWeight w (roundMatched H y w τ) := by
  classical
  obtain ⟨x,y,hx,hy,hyP,-,st⟩ := exists_extreme_stationary hc w
  refine ⟨x,y,hy,?_⟩
  let H := positiveSupport G y
  let δ := 1 / (Fintype.card V : ℝ) / 100000
  let τ := δ / ((edges H).card + 1)
  have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have ht1 : τ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (edges H).card+1)).mpr
    have h : 1/(Fintype.card V:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    dsimp [δ]; linarith [Nat.cast_nonneg (α := ℝ) (edges H).card]
  obtain ⟨hH,hle,hyH,he⟩ := positiveSupport_spec hyP
  obtain ⟨A,B,hA,hB,fA,fB,union⟩ := forest x y hx hy
  have hh := (matchTreeMarginals_spec hyH hτ ht1).1
  obtain ⟨law⟩ := degreeLaw_of_splits hH hn hh (roots H hle hH _ hh)
  apply roundMatched_guarantee hc hH hle hn w hw normal y hyH hτ ht1 (δ := δ)
  · have heq : τ*((edges H).card+1) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith only [heq,hτ]
  · exact div_le_div_of_nonneg_right (normalizedOptLower hc w hw active normal) (by norm_num)
  · rw [he]; intro T hT; exact (st T hT).trans hδ.le
  · exact twoTreeCover_of_forests hH hA hB fA fB union
  · exact law

end
end MWISTMLST.Upgrade.Internal
