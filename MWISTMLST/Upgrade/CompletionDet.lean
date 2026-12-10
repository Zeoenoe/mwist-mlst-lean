module

public import MWISTMLST.Upgrade.WeightedMatrixTree
public import MWISTMLST.MWIST.Derandomization
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Matrix Finset Polynomial
noncomputable section

/-- Deletion sets an edge weight to zero. Marking forced edges by X lets a
single coefficient detect that *all* forced edges occur. This uses the
original simple graph throughout, including at later rounding steps. -/
def completionDet {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) (w : Sym2 V → ℝ)
    (F D : Finset (Sym2 V)) : ℝ :=
  let N := G.reducedIncMatrix (Polynomial ℝ) root
  let a := fun e => if e ∈ D then 0 else C (w e) * (if e ∈ F then X else 1)
  ((N * diagonal a) * Nᵀ).det.coeff F.card

theorem completionDet_eq {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) (w : Sym2 V → ℝ)
    (F D : Finset (Sym2 V)) :
    completionDet G root w F D = conditionalMass (trees G) w F D := by
  classical
  dsimp only [completionDet]
  rw [weighted_matrix_tree,Polynomial.finsetSum_coeff]
  simp only [conditionalMass,treeMass,completions,sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases hd : Disjoint T D
  · have hz (e) (he : e ∈ T) : e ∉ D := Finset.disjoint_left.mp hd he
    rw [prod_congr rfl (fun e he => ite_eq_right (hz e he)),prod_mul_distrib,← map_prod]
    have factor : (∏ e ∈ T, (if e ∈ F then (X : Polynomial ℝ) else 1)) = X ^ (T ∩ F).card := by
      rw [← prod_filter]; simp [filter_mem_eq_inter]
    rw [factor,C_mul_X_pow_eq_monomial,coeff_monomial_apply]
    have hiff : (T ∩ F).card = F.card ↔ F ⊆ T := by
      constructor
      · intro h
        exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right h.ge)
      · intro h; rw [inter_eq_right.mpr h]
    simp [hiff,hd,treeWeight]
  · obtain ⟨e,he,hd'⟩ := Finset.not_disjoint_iff.mp hd
    rw [prod_eq_zero he (by simp [hd'])]
    simp [hd]

/-- A positive-mass conditional expectation can be evaluated with one shared
denominator and two marked determinant queries per graph edge. -/
theorem conditionalExpectation_det_queries {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) (hn : 2 ≤ Fintype.card V)
    (l : Sym2 V → ℝ) (w : V → ℝ) (F D : Finset (Sym2 V))
    (hm : 0 < conditionalMass (trees G) l F D) :
    conditionalExpectation (trees G) l (internalWeight w) F D =
      ∑ v, w v * (1 - (∑ e ∈ incident (edges G) v, completionDet G root l (insert e F)
          (D ∪ (incident (edges G) v).erase e)) / completionDet G root l F D) ∧
      1 + (∑ v, (incident (edges G) v).card) = 1 + 2 * (edges G).card := by
  simpa only [completionDet_eq] using conditionalExpectation_mass_queries hn l w F D hm

end
end MWISTMLST.Upgrade.Internal
