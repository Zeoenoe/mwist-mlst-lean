module

public import MWISTMLST.Upgrade.InputGuarantee
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

/-- Rational backward Euler approximation of the negative exponential. -/
def approxSlope {K : Type*} [Field K] (k : ℕ) (s : K) :=
  (1+s) * ((1+(s+s^2/2)/k)⁻¹)^k

def precision (n : ℕ) : ℝ := 1 / (n:ℝ) / 100000
def subdivisions (n : ℕ) := 1600000*n^2*(n+1)^5

theorem approxSlope_rat (k : ℕ) (s : ℚ) :
    ((approxSlope k s : ℚ):ℝ) = approxSlope k (s:ℝ) := by
  simp [approxSlope]

private theorem euler_power {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    |((1+x)⁻¹)^k - Real.exp (-x)^k| ≤ (k:ℝ)*x^2 := by
  have pos : 0 < 1+x := by linarith
  have hi : Real.exp (-x) ≤ (1+x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ pos (by linarith [Real.add_one_le_exp x])
  have lo : (1+x)⁻¹ ≤ Real.exp (-x)+x^2 := by
    rw [inv_le_iff_one_le_mul₀ pos]
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) pos.le,
      mul_nonneg hx (sq_nonneg x)]
  have h1 : (1+x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hp := (Real.exp_pos (-x)).le
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hp hi k))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have a := mul_le_mul_of_nonneg_right ih ((inv_pos.mpr pos).le)
    have b := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (k:ℝ)*x^2 by positivity)
    have c := mul_le_mul_of_nonneg_left lo (pow_nonneg hp k)
    have d := mul_le_mul_of_nonneg_right (pow_le_one₀ hp (hi.trans h1) (n := k)) (sq_nonneg x)
    linarith only [a,b,c,d]

theorem approxSlope_error (k : ℕ) (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s) :
    |approxSlope k s - slope s| ≤ (1+s)*(s+s^2/2)^2/k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let x := (s+s^2/2)/k
  have h := euler_power (show 0 ≤ x by unfold x; positivity) k
  rw [← Real.exp_nat_mul, mul_neg, show (k:ℝ)*x = s+s^2/2 by unfold x; field_simp] at h
  unfold slope approxSlope
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ 1+s by linarith)]
  refine (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1+s)).trans_eq ?_
  unfold x; field_simp

theorem gradient_accuracy {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) (le : s ≤ n) :
    |approxSlope (subdivisions n) s - slope s| ≤ precision n / (16*n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine (approxSlope_error _ (by unfold subdivisions; positivity) hs).trans ?_
  have a : s+s^2/2 ≤ ((n:ℝ)+1)^2 := by nlinarith
  have b : (1+s)*(s+s^2/2)^2 ≤ ((n:ℝ)+1)^5 := by
    rw [show ((n:ℝ)+1)^5 = ((n:ℝ)+1)*(((n:ℝ)+1)^2)^2 by ring]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) a 2)
      (sq_nonneg _) (by positivity)
  refine (div_le_div_of_nonneg_right b (Nat.cast_nonneg _)).trans_eq ?_
  unfold subdivisions precision
  push_cast
  field_simp
  <;> ring

end
end MWISTMLST.Upgrade.Internal
