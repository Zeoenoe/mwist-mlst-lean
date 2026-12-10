module

public import MWISTMLST.MLST.OrderLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-! # The finite probability space of piece permutations (Section 6) -/

@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {P : Type*} [DecidableEq P] {y : P → ℝ} {S : Finset P}

theorem orderWeight_nonneg_on (hy : ∀ i ∈ S, 0 < y i) {π : List P}
    (hπ : π ∈ orders S) : 0 ≤ orderWeight y π :=
  (orderWeight_pos fun i hi =>
    hy i ((mem_orders.mp hπ).2 ▸ List.mem_toFinset.mpr hi)).le

/-- Plackett–Luce sampling as a Mathlib probability mass function on the
finite type of permutations of the positive support. -/
def orderPMF (hy : ∀ i ∈ S, 0 < y i) : PMF (↥(orders S)) := by
  classical
  refine PMF.ofFintype (fun π => ENNReal.ofReal (orderWeight y π.val)) ?_
  rw [Finset.sum_coe_sort (orders S) (fun π => ENNReal.ofReal (orderWeight y π)),
    ← ENNReal.ofReal_sum_of_nonneg (fun π hπ => orderWeight_nonneg_on hy hπ),
    pl_normalized hy, ENNReal.ofReal_one]

@[simp] theorem orderPMF_apply (hy : ∀ i ∈ S, 0 < y i) (π : ↥(orders S)) :
    orderPMF hy π = ENNReal.ofReal (orderWeight y π.val) := rfl

/-- Every event probability obtained by the finite ordering formulas is
exactly the mass of that event in the permutation probability space. -/
theorem orderPMF_event (hy : ∀ i ∈ S, 0 < y i) (E : List P → Prop) :
    (orderPMF hy).toOuterMeasure {π | E π.val} = ENNReal.ofReal (plProb y S E) := by
  classical
  change (orderPMF hy).toOuterMeasure {π | E π.val} =
    ENNReal.ofReal (∑ π ∈ orders S, orderWeight y π * (if E π then 1 else 0))
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.ofReal_sum_of_nonneg]
  · rw [← Finset.sum_coe_sort (orders S)
      (fun π => ENNReal.ofReal (orderWeight y π * (if E π then 1 else 0)))]
    apply Finset.sum_congr rfl
    intro π _
    by_cases h : E π.val <;> simp [Set.indicator, h]
  · intro π hπ
    exact mul_nonneg (orderWeight_nonneg_on hy hπ) (by split <;> norm_num)

/-- The same identity for Mathlib's probability measure, on every measurable
event. The discrete sigma algebra makes every permutation event measurable. -/
theorem orderPMF_measure_event [MeasurableSpace (↥(orders S))] (hy : ∀ i ∈ S, 0 < y i)
    (E : List P → Prop) (hE : MeasurableSet {π : ↥(orders S) | E π.val}) :
    (orderPMF hy).toMeasure {π | E π.val} = ENNReal.ofReal (plProb y S E) :=
  ((orderPMF hy).toMeasure_apply_eq_toOuterMeasure_apply hE).trans (orderPMF_event hy E)

end
end MWISTMLST.MLST
