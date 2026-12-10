module

public import MWISTMLST.MLST.ClockRepresentation
public import MWISTMLST.MLST.ChildDeletion
import Mathlib.Tactic

/-! # Section 7.2. Expected time with exactly one surviving child -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset MeasureTheory
noncomputable section
namespace Clock
variable {V : Type*} [DecidableEq V]

theorem mean_sub (t : ℝ) (L : Family V) (J : Finset V) (F H : Finset V → ℝ) :
    mean t L J (fun A => F A - H A) = mean t L J F - mean t L J H := by
  induction L generalizing J with
  | nil => rfl
  | cons e l ih => simp only [mean, ih]; ring

theorem mean_erase (t : ℝ) (L : Family V) (J : Finset V) (i : V) (F : Finset V → ℝ) :
    mean t L J (fun A => F (A.erase i)) = mean t L (J.erase i) F := by
  induction L generalizing J with
  | nil => rfl
  | cons e l ih =>
    have eq : (J \ e.1).erase i = J.erase i \ e.1 := by ext; simp; tauto
    simp only [mean, ih, eq]

theorem mean_count (t : ℝ) (L : Family V) (J : Finset V) :
    mean t L J (fun A => (A.card : ℝ)) = ∑ i ∈ J, Real.exp (-rate L {i} * t) := by
  have count (A : Finset V) (h : A ⊆ J) :
      (A.card : ℝ) = ∑ i ∈ J, if {i} ⊆ A then 1 else 0 := by simp [inter_eq_right.mpr h]
  rw [mean_on t L count, mean_sum]
  exact sum_congr rfl (fun i hi => by rw [mean_survival, ite_eq_left (singleton_subset_iff.mpr hi)])

/-- Deleting a uniformly chosen child loses one surplus unit exactly when
that child survived along with another. -/
theorem mean_one (t : ℝ) (L : Family V) (J : Finset V) :
    mean t L J (fun A => if A.card = 1 then 1 else 0) =
      (∑ i ∈ J, Real.exp (-rate L {i} * t)) -
        ∑ i ∈ J, (mean t L J surplus - mean t L (J.erase i) surplus) := by
  have point (A : Finset V) (ha : A ⊆ J) : (if A.card = 1 then (1 : ℝ) else 0) =
      A.card - ∑ i ∈ J, (surplus A - surplus (A.erase i)) := by
    rw [show (∑ i ∈ J, (surplus A - surplus (A.erase i))) = _ from erase_surplus_sum A J ha]
    ring
  rw [mean_on t L point, mean_sub, mean_count, mean_sum]
  simp only [mean_sub, mean_erase]

end Clock
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

/-- The expected total time with exactly one survivor is at most one. The
calculation uses the finite memoryless first-arrival law at unit covering rate. -/
theorem singleton_survival_integral_le_one {y : P → ℝ} {θ : V → ℝ} (feas : PieceFeasible y θ)
    {f : P} (hf : f ∈ positivePieces y) {J : Finset V} (hJ : J ⊆ f.covered) :
    let S := positivePieces y
    (∫ t in Set.Ioi (0 : ℝ),
      Clock.mean t (pieceClocks y S) J (fun A => if A.card = 1 then 1 else 0)) ≤ 1 := by
  classical
  let S := positivePieces y
  let L := pieceClocks y S
  have hy (g : P) (hg : g ∈ S) : 0 < y g := (mem_filter.mp hg).2
  have gate (i : V) (hi : i ∈ J) :
      covering S i ⊆ S ∧ f ∈ covering S i ∧ (∑ g ∈ covering S i, y g) = 1 :=
    ⟨filter_subset .., mem_filter.mpr ⟨hf,hJ hi⟩, (sum_positive_cover feas i).trans
      (feas.coverage i (fun he => f.no_root (he ▸ hJ hi)))⟩
  have unit (i : V) (hi : i ∈ J) : Clock.rate L {i} = 1 := by
    simpa [L, pieceClocks_rate, gateMass] using (gate i hi).2.2
  have integ (K : Finset V) (sub : K ⊆ J) :
      IntegrableOn (fun t => Clock.mean t L K Clock.surplus) (Set.Ioi 0) := by
    apply Clock.integrable_surplus
    intro I hi
    obtain ⟨hs,hn⟩ := mem_filter.mp hi
    exact pieceClocks_rate_pos hy hf (card_pos.mp (by omega)) ((mem_powerset.mp hs).trans
      (sub.trans hJ))
  have integ₁ (i : V) (hi : i ∈ J) :
      IntegrableOn (fun t => Real.exp (-Clock.rate L {i}*t)) (Set.Ioi 0) := by
    rw [unit i hi]; exact integrableOn_exp_mul_Ioi (by norm_num) 0
  have integ₂ (i : V) (_ : i ∈ J) : IntegrableOn (fun t =>
      Clock.mean t L J Clock.surplus - Clock.mean t L (J.erase i) Clock.surplus) (Set.Ioi 0) :=
    (integ J Subset.rfl).sub (integ (J.erase i) (erase_subset ..))
  have e₁ (i : V) (hi : i ∈ J) :
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-Clock.rate L {i}*t)) = 1 := by
    rw [unit i hi, integral_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0)]; norm_num
  have e₂ (K : Finset V) (hk : K ⊆ J) :
      (∫ t in Set.Ioi (0 : ℝ), Clock.mean t L K Clock.surplus) = withinScore y S f K :=
    (withinScore_integral hy hf K (hk.trans hJ)).symm
  have bound := withinScore_erase_gain feas hf hJ
  change (∫ t in Set.Ioi (0 : ℝ), Clock.mean t L J _) ≤ 1
  simp_rw [Clock.mean_one]
  rw [integral_sub (integrable_finsetSum J integ₁) (integrable_finsetSum J integ₂),
    integral_finsetSum J integ₁, integral_finsetSum J integ₂, sum_congr rfl e₁]
  have term (i : V) (_ : i ∈ J) :
      (∫ t in Set.Ioi (0 : ℝ), Clock.mean t L J Clock.surplus -
        Clock.mean t L (J.erase i) Clock.surplus) =
        withinScore y S f J - withinScore y S f (J.erase i) := by
    rw [integral_sub (integ J Subset.rfl) (integ _ (erase_subset ..)), e₂ _ Subset.rfl,
      e₂ _ (erase_subset ..)]
  rw [sum_congr rfl term]
  simpa using (show (J.card : ℝ) -
    ∑ i ∈ J, (withinScore y S f J - withinScore y S f (J.erase i)) ≤ 1 by linarith only [bound])

end
end MWISTMLST.MLST
