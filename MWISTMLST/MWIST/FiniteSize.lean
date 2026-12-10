module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Tactic

/-! # MWIST approximation analysis (Sections 4.1–4.2 and Appendix A.2) -/

@[expose] public section

namespace MWISTMLST

open Finset Filter
open scoped Topology

private lemma log_one_sub_quadratic {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    Real.log (1 - y) + y + y ^ 2 / 2 ≤ 0 := by
  let f := fun x : ℝ => Real.log (1 - x) + x + x ^ 2 / 2
  have hd (x : ℝ) (hx : x < 1) :
      HasDerivAt f (-1 / (1 - x) + 1 + 2*x / 2) x := by
    dsimp [f]
    convert ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log
      (by dsimp; linarith)).add (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2) using 1
    · rfl
    · simp
  have ha : AntitoneOn f (Set.Icc 0 y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun x hx => ((hd x (hx.2.trans_lt hy')).continuousAt).continuousWithinAt
    · intro x hx
      exact (hd x ((interior_subset hx).2.trans_lt hy')).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := (interior_subset hx).2.trans_lt hy'
      rw [(hd x hx').deriv]
      have hxpos : 0 < 1-x := by linarith
      field_simp
      nlinarith [sq_nonneg x]
  simpa [f] using ha ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy

/-- Lemma 3, Appendix A.2, with `k = n - 2` Bernoulli factors. -/
lemma surplus_factors (k : ℕ) (hk : 1 ≤ k) :
    1 - Real.exp (-1) + 1/(9*(k : ℝ)) ≤ 1 - (1 - 1/(k : ℝ))^k := by
  have he := Real.exp_one_lt_three
  have hepos := Real.exp_pos 1
  rcases eq_or_lt_of_le hk with rfl | hk'
  · rw [Real.exp_neg]
    norm_num
    rw [inv_eq_one_div]
    have : 1/(9 : ℝ) ≤ 1/Real.exp 1 := one_div_le_one_div_of_le hepos (by linarith)
    linarith
  have hkR : 1 < (k : ℝ) := by exact_mod_cast hk'
  have hkpos : 0 < (k : ℝ) := by linarith
  have hy : 1/(k : ℝ) < 1 := (div_lt_one hkpos).2 hkR
  have hl := log_one_sub_quadratic (by positivity) hy
  have hpower : (1-1/(k : ℝ))^k ≤ Real.exp (-1 - 1/(2*(k : ℝ))) := by
    rw [← Real.exp_log (pow_pos (sub_pos.mpr hy) k), Real.log_pow, Real.exp_le_exp]
    convert mul_le_mul_of_nonneg_left (show Real.log (1-1/(k : ℝ)) ≤
      -(1/(k : ℝ)) - (1/(k : ℝ))^2 / 2 by linarith) hkpos.le using 1
    field_simp
  have hγ := Real.add_one_le_exp (1/(2*(k : ℝ)))
  have hr : 1/(2*(k : ℝ)) + 1 > 0 := by positivity
  have hi := one_div_le_one_div_of_le hr hγ
  rw [Real.exp_sub, Real.exp_neg, ← one_div] at hpower
  rw [Real.exp_neg, ← one_div]
  have hgap : 1/(9*(k : ℝ)) ≤ (1/Real.exp 1) *
      (1 - 1/(1/(2*(k : ℝ))+1)) := by
    have he' : Real.exp 1 * (2*(k : ℝ)+1) ≤ 9*k := calc
      _ ≤ 3 * (2*(k : ℝ)+1) := mul_le_mul_of_nonneg_right he.le (by positivity)
      _ ≤ _ := by linarith
    field_simp at ⊢
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1 / Real.exp 1)
  rw [mul_one_div] at hh
  linarith [show 1 / Real.exp 1 * (1 - 1 / (1 / (2 * (k : ℝ)) + 1)) =
      1 / Real.exp 1 - 1 / Real.exp 1 * (1 / (1 / (2 * (k : ℝ)) + 1)) by ring]

/-- Lemma 3 (finite-size lower bound) in the vertex-count notation of the paper. -/
theorem lem_surplus (n : ℕ) (hn : 3 ≤ n) :
    1 - Real.exp (-1) + 1/(9*((n-2 : ℕ) : ℝ)) ≤
      1 - (1-1/((n-2 : ℕ) : ℝ))^(n-2) :=
  surplus_factors _ (by omega)

/-- Finite AM–GM on the failure probabilities, followed by the concavity chord
from zero to one in Section 4.2. -/
theorem bernoulli_internal_chord {k : ℕ} (hk : 1 ≤ k) (p : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hbp : b ≤ ∑ i, p i) :
    (1-(1-1/(k : ℝ))^k)*b ≤ 1-∏ i, (1-p i) := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) := by linarith
  have hg := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin k))
    (fun _ => 1) (fun i => 1-p i) (by simp) (by simpa using hkpos)
    (fun i _ => sub_nonneg.2 (hp i).2)
  have hg' : (∏ i, (1-p i)) ^ (k : ℝ)⁻¹ ≤ ((k : ℝ) - ∑ i, p i)/(k : ℝ) := by
    simpa [Finset.sum_sub_distrib] using hg
  have hz : 0 ≤ ∏ i, (1 - p i) := Finset.prod_nonneg fun i _ => sub_nonneg.2 (hp i).2
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hz _) hg' k
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz, inv_mul_cancel₀ hkpos.ne', Real.rpow_one] at hpow
  have hm : ((k : ℝ) - ∑ i, p i)/(k : ℝ) ≤ 1-b/(k : ℝ) := by
    rw [sub_div, div_self hkpos.ne']
    gcongr
  have hm0 : 0 ≤ ((k : ℝ) - ∑ i, p i)/(k : ℝ) := by
    apply div_nonneg _ hkpos.le
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun i _ => (hp i).2)
    simpa using hsum
  have hc := (convexOn_pow (𝕜 := ℝ) k).2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show 1 - 1/(k : ℝ) ∈ Set.Ici 0 by
      exact sub_nonneg.2 ((div_le_one hkpos).2 hk1))
    (sub_nonneg.2 hb') hb (show (1-b)+b=1 by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at hc
  have heq : 1-b+b*(1-1/(k : ℝ)) = 1-b/(k : ℝ) := by ring
  rw [heq] at hc
  linarith [hpow.trans (pow_le_pow_left₀ hm0 hm k)]

/-- Remark 1, limit of the ratio for the symmetric complete-graph solution. -/
theorem rem_mwist_tightness :
    Tendsto (fun n : ℕ => (n : ℝ) / (n-2 : ℝ) *
      (1 - (1-1/(n : ℝ))^(n-2))) atTop (𝓝 (1-Real.exp (-1))) := by
  have hi : Tendsto (fun n : ℕ => (1 : ℝ)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hb : Tendsto (fun n : ℕ => 1-1/(n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  have hp : Tendsto (fun n : ℕ => (1-1/(n : ℝ))^n) atTop (𝓝 (Real.exp (-1))) := by
    simpa [sub_eq_add_neg, div_eq_mul_inv] using Real.tendsto_one_add_div_pow_exp (-1)
  have hpm := hp.div (hb.pow 2) (by norm_num)
  have hr := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hi.const_mul 2)) (by norm_num)
  have h := hr.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hpm)
  simp only [mul_zero, sub_zero, div_one, one_pow, one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) ≠ 0 := by linarith
  have hbne : 1-1/(n : ℝ) ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))
  have hp' : (1-1/(n : ℝ))^n =
      (1-1/(n : ℝ))^(n-2) * (1-1/(n : ℝ))^2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
  change 1/(1-2*(1/(n : ℝ))) * (1-(1-1/(n : ℝ))^n/(1-1/(n : ℝ))^2) = _
  rw [hp', mul_div_cancel_right₀ _ (pow_ne_zero _ hbne)]
  congr 1
  field_simp

end MWISTMLST
