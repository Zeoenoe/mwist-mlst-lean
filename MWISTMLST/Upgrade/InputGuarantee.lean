module

public import MWISTMLST.Upgrade.SparseRounding
public import MWISTMLST.Upgrade.Preprocess

/-! The rounding map for nonnegative input weights uses compactness to
select the stationary and extreme points. It does not select an optimal
tree. No running-time bound is asserted. -/
@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def normalizedRun (G : SimpleGraph V) (hc : G.Connected) (w : V → ℝ) :=
  let y := (exists_extreme_stationary hc w).choose_spec.choose
  let H := positiveSupport G y
  let τ := (1 / (Fintype.card V : ℝ) / 100000) / ((edges H).card + 1)
  roundMatched H y w τ

theorem normalizedRun_spec {G : SimpleGraph V} (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (active : eligibleWeight G w = w) (normal : ∑ v, w v = 1) :
    normalizedRun G hc w ∈ trees G ∧
      7/10 * optInt G w ≤ internalWeight w (normalizedRun G hc w) := by
  let x := (exists_extreme_stationary hc w).choose
  let y := (exists_extreme_stationary hc w).choose_spec.choose
  obtain ⟨_,hy,_,he,st⟩ := (exists_extreme_stationary hc w).choose_spec.choose_spec
  let H := positiveSupport G y
  let δ := 1 / (Fintype.card V : ℝ) / 100000
  let τ := δ / ((edges H).card + 1)
  have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have ht1 : τ ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (edges H).card + 1)).mpr
    have h : 1/(Fintype.card V:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    dsimp [δ]; linarith [Nat.cast_nonneg (α := ℝ) (edges H).card]
  have st' : Stationary G w (excess G x) δ := by
    rw [he] at st
    exact fun T hT => (st T hT).trans hδ.le
  apply round_extreme hc hn w hw normal hy st' _ hτ ht1
  · have heq : τ*((edges H).card+1) = δ := div_mul_cancel₀ _ (by positivity)
    change (edges H).card * τ ≤ δ
    nlinarith only [heq,hτ]
  · exact div_le_div_of_nonneg_right (normalizedOptLower hc w hw active normal) (by norm_num)

def eligibleMass (G : SimpleGraph V) (w : V → ℝ) := ∑ v, eligibleWeight G w v

def normalizedWeight (G : SimpleGraph V) (w : V → ℝ) (v : V) :=
  eligibleWeight G w v / eligibleMass G w

theorem normalizedWeight_spec {G : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (h : 0 < eligibleMass G w) :
    (∀ v, 0 ≤ normalizedWeight G w v) ∧
    eligibleWeight G (normalizedWeight G w) = normalizedWeight G w ∧
    (∑ v, normalizedWeight G w v) = 1 := by
  refine ⟨fun v => div_nonneg ?_ h.le,?_,?_⟩
  · unfold eligibleWeight; split
    · exact hw v
    · exact le_rfl
  · funext v
    by_cases hv : 2 ≤ degree (edges G) v <;> simp [eligibleWeight,normalizedWeight,hv]
  · unfold normalizedWeight
    rw [← sum_div]
    exact div_self h.ne'

theorem rescale_internal {G : SimpleGraph V} {w : V → ℝ} {T} (ht : T ∈ trees G) :
    internalWeight (normalizedWeight G w) T = internalWeight w T / eligibleMass G w := by
  rw [← eligibleWeight_eq ht w]
  exact (Finset.sum_div ..).symm

private theorem opt_attained {G : SimpleGraph V} (hc : G.Connected) (w : V → ℝ) :
    ∃ T ∈ trees G, optInt G w = internalWeight w T := by
  obtain ⟨T,ht,hm⟩ := (trees G).exists_max_image (internalWeight w) (trees_nonempty hc)
  refine ⟨T,ht,le_antisymm ?_ (tree_weight_le_optInt w ht)⟩
  apply csSup_le ((trees_nonempty hc).to_set.image _)
  rintro _ ⟨U,hu,rfl⟩
  exact hm U hu

theorem rescale_opt {G : SimpleGraph V} (hc : G.Connected) {w : V → ℝ}
    (h : 0 < eligibleMass G w) :
    optInt G (normalizedWeight G w) = optInt G w / eligibleMass G w := by
  obtain ⟨S,hs,he⟩ := opt_attained hc w
  obtain ⟨T,ht,hf⟩ := opt_attained hc (normalizedWeight G w)
  apply le_antisymm
  · rw [hf,rescale_internal ht]
    exact div_le_div_of_nonneg_right (tree_weight_le_optInt w ht) h.le
  · rw [he,← rescale_internal hs]
    exact tree_weight_le_optInt _ hs

/-- On a trivial instance any spanning tree suffices. Otherwise normalize,
select a stationary degree vector and an extreme point, then fit and round. -/
def mwistTree (G : SimpleGraph V) (hc : G.Connected) (w : V → ℝ) :=
  if Fintype.card V ≤ 2 ∨ eligibleMass G w ≤ 0 then (trees_nonempty hc).choose
  else normalizedRun G hc (normalizedWeight G w)

/-- Every finite connected graph with nonnegative vertex weights:
the selected tree is feasible and earns at least 7/10 of the original optimum. -/
theorem mwist_seven_tenths {G : SimpleGraph V} (hc : G.Connected)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    mwistTree G hc w ∈ trees G ∧
      7/10 * optInt G w ≤ internalWeight w (mwistTree G hc w) := by
  classical
  unfold mwistTree
  split
  · rename_i h
    refine ⟨(trees_nonempty hc).choose_spec,?_⟩
    have ho : optInt G w ≤ 0 := by
      rcases h with hn|hm
      · exact (optInt_eq_zero_of_small w hc hn).le
      obtain ⟨T,ht,he⟩ := opt_attained hc w
      rw [he,← eligibleWeight_eq ht w]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (internal T)) ?_) hm
      intro v _ _
      unfold eligibleWeight
      split
      · exact hw v
      · exact le_rfl
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ho).trans (sum_nonneg fun v _ => hw v)
  · rename_i h
    push Not at h
    obtain ⟨hn,hm⟩ := h
    obtain ⟨hw',act,norm⟩ := normalizedWeight_spec hw hm
    obtain ⟨ht,bound⟩ := normalizedRun_spec hc (by omega) _ hw' act norm
    refine ⟨ht,?_⟩
    rw [rescale_opt hc hm,rescale_internal ht,← mul_div_assoc] at bound
    exact (div_le_div_iff_of_pos_right hm).mp bound

end
end MWISTMLST.Upgrade.Internal
