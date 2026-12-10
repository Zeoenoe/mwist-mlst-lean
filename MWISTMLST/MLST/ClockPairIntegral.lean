module

public import MWISTMLST.MLST.ClockBoundsDefs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! # Section 7.1. The additional survival integral from retaining a pair -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset MeasureTheory
noncomputable section

private theorem exp_binomial (n : ℕ) (x u t : ℝ) :
    Real.exp (-x*t) * (1-Real.exp (-u*t))^n =
      ∑ l ∈ range (n+1), ((-1 : ℝ)^l * (n.choose l : ℝ)) * Real.exp (-(x + l*u)*t) := by
  rw [sub_eq_neg_add, add_pow, mul_sum]
  apply sum_congr rfl
  intro l _
  have he : -(x+(l : ℝ)*u)*t = -x*t + (l : ℝ)*(-u*t) := by ring
  have power : (-Real.exp (-u*t))^l = (-1 : ℝ)^l * Real.exp (-u*t)^l := by
    rw [← mul_pow, neg_one_mul]
  simp only [he, Real.exp_add, Real.exp_nat_mul, one_pow, mul_one, power]
  ring

private theorem exp_binomial_integrable (n : ℕ) {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    IntegrableOn (fun t => Real.exp (-x*t) * (1-Real.exp (-u*t))^n) (Set.Ioi 0) := by
  simp_rw [exp_binomial]
  apply integrable_finsetSum
  intro l _
  have h : -(x+(l:ℝ)*u) < 0 := neg_lt_zero.mpr (by positivity)
  exact (integrableOn_exp_mul_Ioi h 0).const_mul _

private theorem exp_binomial_integral (n : ℕ) {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-x*t) * (1-Real.exp (-u*t))^n) =
      ∑ l ∈ range (n+1), ((-1 : ℝ)^l * (n.choose l : ℝ)) / (x + l*u) := by
  simp_rw [exp_binomial]
  have neg (l : ℕ) : -(x+(l:ℝ)*u) < 0 := neg_lt_zero.mpr (by positivity)
  rw [integral_finsetSum (range (n+1)) (fun l _ =>
    (integrableOn_exp_mul_Ioi (neg l) 0).const_mul ((-1 : ℝ)^l * (n.choose l : ℝ)))]
  apply sum_congr rfl
  intro l _
  rw [integral_const_mul, integral_exp_mul_Ioi (neg l)]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, ← mul_div_assoc, mul_one]

/-- Equation (33). The finite reciprocal formula integrates precisely the
change in the probability of covering every child when a pair stays together. -/
theorem clockP_integral (k : ℕ) {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    clockP k a b = clockF k a + ∫ t in Set.Ioi (0 : ℝ),
      (Real.exp (-(2-b)*t) - Real.exp (-(2-a)*t)) * (1-Real.exp (-(1-a)*t))^(k-2) := by
  have hu : 0 ≤ 1-a := sub_nonneg.mpr ha
  have h₁ : 0 < 2-b := by linarith
  have h₂ : 0 < 2-a := by linarith
  simp only [clockP, sub_mul, integral_sub (exp_binomial_integrable _ h₁ hu)
    (exp_binomial_integrable _ h₂ hu), exp_binomial_integral _ h₁ hu,
    exp_binomial_integral _ h₂ hu, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

end
end MWISTMLST.MLST
