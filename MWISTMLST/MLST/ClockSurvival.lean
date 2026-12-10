module

public import MWISTMLST.MLST.Within
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # Section 7.1. Survival of finite families of independent exponential clocks -/
@[expose] public section
namespace MWISTMLST.MLST.Clock
open Finset MeasureTheory
noncomputable section
variable {V : Type*} [DecidableEq V]

abbrev Family (V : Type*) := List (Finset V × ℝ)

/-- Total rate of the clocks meeting at least one member of a test set. -/
def rate (L : Family V) (I : Finset V) : ℝ :=
  (L.map fun e => if Disjoint I e.1 then 0 else e.2).sum

/-- Independent binary ring/no-ring trials up to time `t`. The state is the
set of children whose clocks have yet to ring. -/
def mean (t : ℝ) : Family V → Finset V → (Finset V → ℝ) → ℝ
  | [], U, F => F U
  | (D, c) :: L, U, F =>
      Real.exp (-c*t) * mean t L U F + (1 - Real.exp (-c*t)) * mean t L (U \ D) F

def surplus (U : Finset V) : ℝ := (U.card - 1 : ℕ)

theorem mean_const (t : ℝ) (L : Family V) (U : Finset V) (c : ℝ) :
    mean t L U (fun _ => c) = c := by
  induction L generalizing U with
  | nil => rfl
  | cons e l ih => simp only [mean, ih]; ring

theorem mean_on (t : ℝ) (L : Family V) {U : Finset V} {F H : Finset V → ℝ}
    (eq : ∀ A ⊆ U, F A = H A) : mean t L U F = mean t L U H := by
  induction L generalizing U with
  | nil => exact eq U Subset.rfl
  | cons e l ih =>
    simp only [mean, ih eq, ih (fun A h => eq A (h.trans sdiff_subset))]

theorem mean_add (t : ℝ) (L : Family V) (U : Finset V) (F H : Finset V → ℝ) :
    mean t L U (fun A => F A + H A) = mean t L U F + mean t L U H := by
  induction L generalizing U with
  | nil => rfl
  | cons e l ih => simp only [mean, ih]; ring

theorem mean_sum {ι : Type*} (t : ℝ) (L : Family V) (U : Finset V) (I : Finset ι)
    (F : ι → Finset V → ℝ) : mean t L U (fun A => ∑ i ∈ I, F i A) =
      ∑ i ∈ I, mean t L U (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [mean_const]
  | insert i I hi ih => simp [hi, mean_add, ih]

theorem mean_mul (t : ℝ) (L : Family V) (U : Finset V) (c : ℝ) (F : Finset V → ℝ) :
    mean t L U (fun A => c * F A) = c * mean t L U F := by
  induction L generalizing U with
  | nil => rfl
  | cons e l ih => simp only [mean, ih]; ring

theorem mean_mono {t : ℝ} (ht : 0 ≤ t) {L : Family V} (hL : ∀ e ∈ L, 0 ≤ e.2)
    {U : Finset V} {F H : Finset V → ℝ} (hle : ∀ A ⊆ U, F A ≤ H A) :
    mean t L U F ≤ mean t L U H := by
  induction L generalizing U with
  | nil => exact hle U Subset.rfl
  | cons e l ih =>
    have hl (i) (hi : i ∈ l) := hL i (List.mem_cons_of_mem _ hi)
    have he := hL e List.mem_cons_self
    have hq : Real.exp (-e.2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hl hle) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left (ih hl (fun A h => hle A (h.trans sdiff_subset))) (by linarith))

theorem mean_survival (t : ℝ) (L : Family V) (U I : Finset V) :
    mean t L U (fun A => if I ⊆ A then 1 else 0) =
      if I ⊆ U then Real.exp (-rate L I*t) else 0 := by
  induction L generalizing U with
  | nil => simp [mean, rate]
  | cons e l ih =>
    obtain ⟨D,c⟩ := e
    have hiff : I ⊆ U \ D ↔ I ⊆ U ∧ Disjoint I D := by
      simp [Finset.disjoint_left, subset_iff]
      aesop
    simp only [mean, ih, rate, List.map_cons, List.sum_cons]
    by_cases h : I ⊆ U <;> by_cases hd : Disjoint I D <;>
      simp [hiff, h, hd, add_mul, Real.exp_add] <;> ring

def subsets (J : Finset V) := J.powerset.filter (fun I => 2 ≤ I.card)

theorem surplus_expansion (J U : Finset V) (hu : U ⊆ J) :
    surplus U = ∑ I ∈ subsets J, (-1 : ℝ)^I.card * (if I ⊆ U then 1 else 0) := by
  classical
  simp only [surplus, surplus_alternating, mul_ite, mul_one, mul_zero, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext I
  simp only [subsets, mem_filter, mem_powerset]
  exact ⟨fun h => ⟨⟨h.1.trans hu, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem survival_expansion (t : ℝ) (L : Family V) (J : Finset V) :
    mean t L J surplus = ∑ I ∈ subsets J, (-1 : ℝ)^I.card * Real.exp (-rate L I*t) := by
  rw [mean_on t L (surplus_expansion J), mean_sum]
  apply sum_congr rfl
  intro I hi
  rw [mean_mul, mean_survival, ite_eq_left (mem_powerset.mp (mem_filter.mp hi).1)]

theorem integrable_surplus (L : Family V) (J : Finset V)
    (hp : ∀ I ∈ subsets J, 0 < rate L I) :
    IntegrableOn (fun t => mean t L J surplus) (Set.Ioi 0) := by
  simp_rw [survival_expansion]
  exact integrable_finsetSum _ (fun I hi => (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hp I hi))
    0).const_mul _)

theorem integral_surplus (L : Family V) (J : Finset V)
    (hp : ∀ I ∈ subsets J, 0 < rate L I) :
    ∫ t in Set.Ioi (0 : ℝ), mean t L J surplus =
      ∑ I ∈ subsets J, (-1 : ℝ)^I.card / rate L I := by
  simp_rw [survival_expansion]
  rw [integral_finsetSum _ (fun I hi => (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hp I hi))
    0).const_mul ((-1 : ℝ)^I.card))]
  apply sum_congr rfl
  intro I hi
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (hp I hi))]
  simp [div_eq_mul_inv]

end
end MWISTMLST.MLST.Clock
