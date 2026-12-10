module

public import MWISTMLST.MWIST.MatchAlgorithm
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

private theorem passes_encoding {E : Type*} [DecidableEq E] (order : List E)
    (S : Finset (Finset E)) (z : E → ℝ) {p d : ℕ} (hd : 0 < d) (hp : p ≤ d)
    (τ : ℝ) (step : τ/2 = (p:ℝ)/d) (k : ℕ) (l : E → ℝ) (u : E → ℕ)
    (D A : ℕ) (hD : 0 < D) (hl : ∀ e, l e = (u e : ℝ)/D) (hu : ∀ e, u e ≤ A) :
    ∀ e, ∃ a : ℕ, a ≤ A*(d+p)^k ∧
      matchingPasses order S z τ k l e = (a:ℝ)/(D*d^k : ℕ) := by
  induction k generalizing l u D A with
  | zero => intro e; exact ⟨u e, by simpa using hu e, by simpa [matchingPasses] using hl e⟩
  | succ k ih =>
    cases h : firstViolation order S z l τ with
    | none =>
      intro e
      refine ⟨u e * d^(k+1), Nat.mul_le_mul (hu e) (Nat.pow_le_pow_left (by omega) _), ?_⟩
      simp [matchingPasses, h, hl]
      field_simp [show (d : ℝ) ≠ 0 by positivity, show (D : ℝ) ≠ 0 by positivity]
    | some f =>
      let v := fun e => if f = e then
        (if marginal S l f < z f then d+p else d-p) * u e else d*u e
      have bound (e) : v e ≤ A*(d+p) := by
        dsimp [v]
        split_ifs <;> rw [Nat.mul_comm A] <;> exact Nat.mul_le_mul (by omega) (hu _)
      have form (e) : rescale l f (stepSize (marginal S l f) (z f) τ) e =
          (v e : ℝ)/(D*d : ℕ) := by
        have dn : (d:ℝ) ≠ 0 := by positivity
        have Dn : (D:ℝ) ≠ 0 := by positivity
        simp only [v, rescale, stepSize, hl, step, Nat.cast_mul]
        split_ifs <;> push_cast [Nat.cast_sub hp] <;> field_simp <;> ring
      intro e
      obtain ⟨a,ha,eq⟩ := ih _ v (D*d) (A*(d+p)) (Nat.mul_pos hD hd) form bound e
      refine ⟨a,by simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ha, ?_⟩
      simpa [matchingPasses,h,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using eq

/-- After at most k scans from unit parameters, both integers in an exact
rational representation of every coordinate use at most 1+k*b binary digits
when d+p fits in b bits, where the update multipliers are (d±p)/d. -/
theorem matchingPasses_parameter_bits {E : Type*} [DecidableEq E] (order : List E)
    (S : Finset (Finset E)) (z : E → ℝ) {p d b : ℕ} (hd : 0 < d) (hp : p ≤ d)
    (hb : d+p ≤ 2^b) (τ : ℝ) (step : τ/2 = (p:ℝ)/d) (k : ℕ) (e : E) :
    ∃ a : ℕ, matchingPasses order S z τ k (fun _ => 1) e = (a:ℝ)/(d^k : ℕ) ∧
      a.size ≤ 1+k*b ∧ (d^k).size ≤ 1+k*b := by
  obtain ⟨a,ha,h⟩ := passes_encoding order S z hd hp τ step k (fun _ => 1) (fun _ => 1)
    1 1 (by decide) (by simp) (by simp) e
  have bound {j : ℕ} (hj : j ≤ (d+p)^k) : j.size ≤ 1+k*b := by
    have hh := hj.trans (Nat.pow_le_pow_left hb k)
    rw [← pow_mul] at hh
    have hs := Nat.size_le_size hh
    simpa [Nat.size_pow, Nat.mul_comm, Nat.add_comm] using hs
  exact ⟨a,by simpa using h,bound (by simpa using ha),
    bound (Nat.pow_le_pow_left (by omega) _)⟩

end
end MWISTMLST.Upgrade.Internal
