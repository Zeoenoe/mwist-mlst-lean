module

public import MWISTMLST.MLST.ClockPair
public import MWISTMLST.MLST.ClockPairIntegral
public import MWISTMLST.MLST.ClockSingleton
public import MWISTMLST.MLST.ClockSymmetric
public import MWISTMLST.MLST.ClockValues
public import MWISTMLST.MLST.CrossBounds

/-! # Section 7.1. Survival integrals, retained clocks, and witness bounds (31)–(36) -/

@[expose] public section
namespace MWISTMLST.MLST.Clock
open MeasureTheory

/-- Independent replacements preserving the covering rate at every child
can only decrease the integrated surplus. Positive rates on the nontrivial
child subsets give the finite integrals in the survival formula. -/
theorem split_surplus_integral {V E : Type*} [DecidableEq V] (L : List E) (J : Finset V)
    (clock : E → Finset V × ℝ) (refineClock : E → Family V)
    (hL : ∀ e ∈ L, 0 ≤ (clock e).2) (hM : ∀ e ∈ L, ∀ q ∈ refineClock e, 0 ≤ q.2)
    (hr : ∀ e ∈ L, ∀ i ∈ J, rate (refineClock e) {i} = if i ∈ (clock e).1 then (clock e).2 else 0)
    (original : ∀ I ∈ subsets J, 0 < rate (L.map clock) I)
    (refined : ∀ I ∈ subsets J, 0 < rate (L.flatMap refineClock) I) :
    (∫ t in Set.Ioi (0 : ℝ), mean t (L.flatMap refineClock) J surplus) ≤
      ∫ t in Set.Ioi (0 : ℝ), mean t (L.map clock) J surplus := by
  apply setIntegral_mono_on (integrable_surplus _ J refined)
    (integrable_surplus _ J original) measurableSet_Ioi
  exact fun t ht => split_family (le_of_lt ht) L J clock refineClock hL hM hr

end MWISTMLST.MLST.Clock
