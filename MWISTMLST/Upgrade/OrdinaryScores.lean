module

public import MWISTMLST.Upgrade.PieceHarmonic
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem pointCredit (k : ℕ) :
    (2/3 : ℝ)*credit 1 k + (credit 2 k : ℝ)/1800 +
      (8/9)*(if 0 < k then 1 else 0) ≤ (8/9)*k := by
  rcases k with _|k
  · norm_num [credit,GroupTree.credit]
  rcases k with _|k
  · norm_num [credit,GroupTree.credit]
  by_cases h : 16 ≤ k+2
  · simp [credit,GroupTree.credit,h]
    have hh : (16:ℝ) ≤ k+2 := by exact_mod_cast h
    linarith
  · simp [credit,GroupTree.credit,h]
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- At active mass at least one the actual signed child count, not a
separate witness score, pays the ordinary LP price. -/
theorem high_mass_score {r v : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y)
    (heavy : 1 ≤ total (columns G r B) y (fun c => if 0 < fan c v then 1 else 0)) :
    let D := columns G r B; let S := support D y
    (2/3 : ℝ)*total D y (fun c => credit 1 (fan c v)) +
      (total D y (fun c => fan c v)-1)/9 +
      total D y (fun c => credit 2 (fan c v))/1800 ≤
      mean y S (fun l => assigned S v l - 1) := by
  classical
  intro D S
  have h (c) (hc : c ∈ D) := mul_le_mul_of_nonneg_left (pointCredit (fan c v)) (feas.pos c hc)
  have row (c) (hc : c ∈ D) :
      y c*(credit 1 (fan c v) : ℝ)*(2/3) + y c*(credit 2 (fan c v) : ℝ)/1800 +
      (y c*(if 0 < fan c v then 1 else 0))*(8/9) ≤ (y c*fan c v)*(8/9) := by
    linarith only [h c hc]
  have add := sum_le_sum (s := D) row
  change (1:ℝ) ≤ ∑ c ∈ D, y c * (if 0 < fan c v then 1 else 0) at heavy
  simp only [sum_add_distrib,← sum_div,← sum_mul] at add
  have mean₁ : mean y S (fun l => assigned S v l - 1) = total D y (fun c => fan c v) - 1 := by
    simp only [sub_eq_add_neg]
    rw [mean_add,assigned_mean feas,mean_const y S (fun i hi => (mem_filter.mp hi).2) (-1)]
  rw [mean₁]
  unfold total
  linarith only [add,heavy]

/-- For medium arities 10--15 the harmonic bound and the offset already
suffice; no cross-piece event is needed for these arities. -/
theorem medium_harmonic (k : ℕ) (lo : 10 ≤ k) (hi : k ≤ 15) {d : ℝ}
    (pos : 0 < d) (one : d ≤ 1) :
    (7*(k:ℝ)-6)/9 + ((k:ℝ)-2)/1800 ≤ (k:ℝ)-harmonic k + 1/(9*d) := by
  have h : (1/9 : ℝ) ≤ 1/(9*d) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have c : (7*(k:ℝ)-6)/9 + ((k:ℝ)-2)/1800 ≤ (k:ℝ)-harmonic k + 1/9 := by
    interval_cases k <;> norm_num [harmonic]
  linarith

end
end MWISTMLST.Upgrade.Leaf.PieceLP
