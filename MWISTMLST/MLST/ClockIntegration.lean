module

public import MWISTMLST.MLST.ClockAveraging
import Mathlib.Tactic

/-! # Integrating the symmetric one-miss clock bound, Section 7.1 -/
@[expose] public section
namespace MWISTMLST.MLST.Clock
open Finset MeasureTheory
noncomputable section
variable {V : Type*}

private theorem signed_sum (J : Finset V) (p : V → ℝ) :
    (∑ I ∈ subsets J, (-1 : ℝ)^I.card * ∏ i ∈ I, p i) =
      (∑ i ∈ J, p i) - 1 + ∏ i ∈ J, (1 - p i) := by
  classical
  let term (I : Finset V) := (-1 : ℝ)^I.card * ∏ i ∈ I, p i
  have allTerms : (∏ i ∈ J, (1-p i)) = ∑ I ∈ J.powerset, term I := by
    simp_rw [sub_eq_add_neg,prod_one_add]
    exact sum_congr rfl fun I _ => by simp [term,Finset.prod_neg]
  have part := sum_filter_add_sum_filter_not J.powerset (fun I => 2 ≤ I.card) term
  have low : J.powerset.filter (fun I => ¬2 ≤ I.card) =
      insert ∅ (J.image (fun i => {i})) := by
    ext I
    simp only [mem_filter,mem_powerset,mem_insert,mem_image]
    constructor
    · rintro ⟨hs,hc⟩
      by_cases empty : I = ∅
      · exact Or.inl empty
      · obtain ⟨i,rfl⟩ := card_eq_one.mp (show I.card = 1 by
          have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega)
        exact Or.inr ⟨i,hs (mem_singleton_self _),rfl⟩
    · rintro (rfl | ⟨i,hi,rfl⟩) <;> simp_all
  rw [low,sum_insert (by simp),sum_image (fun i _ j _ he => by simpa using he)] at part
  have small : (∑ i ∈ J, term {i}) = -(∑ i ∈ J, p i) := by simp [term]
  rw [small,show term ∅ = 1 by simp [term],← allTerms] at part
  change (∑ I ∈ J.powerset.filter (fun I => 2 ≤ I.card), term I) = _
  linarith

private def spectrum (J : Finset V) (c : ℝ) (u : V → ℝ) (t : ℝ) :=
  ∑ I ∈ subsets J, (-1 : ℝ)^I.card * Real.exp (-(c + ∑ i ∈ I, u i)*t)

private theorem spectrum_eval (J : Finset V) (c : ℝ) (u : V → ℝ) (t : ℝ) :
    spectrum J c u t = Real.exp (-c*t) *
      independentSurplus (fun i : ↥J => Real.exp (-u i.val*t)) := by
  classical
  unfold spectrum independentSurplus
  rw [Finset.sum_coe_sort J (fun i => Real.exp (-u i*t)),
    Finset.prod_coe_sort J (fun i => 1 - Real.exp (-u i*t)), ← signed_sum, mul_sum]
  apply sum_congr rfl
  intro I _
  have expSum : Real.exp (-(∑ i ∈ I, u i)*t) = ∏ i ∈ I, Real.exp (-u i*t) := by
    rw [neg_mul, sum_mul, ← sum_neg_distrib, Real.exp_sum]
    simp [neg_mul]
  rw [← expSum,show -(c + ∑ i ∈ I, u i)*t = -c*t + -(∑ i ∈ I, u i)*t by ring,Real.exp_add]
  ring

private theorem spectrum_integral (J : Finset V) {c : ℝ} (hc : 0 ≤ c) {u : V → ℝ}
    (hu : ∀ i ∈ J, 0 < u i) :
    IntegrableOn (spectrum J c u) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), spectrum J c u t) =
      ∑ I ∈ subsets J, (-1 : ℝ)^I.card / (c + ∑ i ∈ I, u i) := by
  have pos (I : Finset V) (hi : I ∈ subsets J) : 0 < c + ∑ i ∈ I, u i := by
    obtain ⟨sub,card⟩ := mem_filter.mp hi
    exact add_pos_of_nonneg_of_pos hc (sum_pos (fun i hh => hu _ (mem_powerset.mp sub hh))
      (card_pos.mp (by omega)))
  have int (I : Finset V) (hi : I ∈ subsets J) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (pos I hi)) 0).const_mul ((-1:ℝ)^I.card)
  refine ⟨integrable_finsetSum _ int,?_⟩
  unfold spectrum
  rw [integral_finsetSum _ int]
  apply sum_congr rfl
  intro I hi
  have basic (q : ℝ) (hq : 0 < q) :
      (∫ t in Set.Ioi (0:ℝ), Real.exp (-q*t)) = 1/q := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hq)]
    simp
  rw [integral_const_mul,basic _ (pos I hi),mul_one_div]

/-- Replacing singleton rates by their arithmetic mean minimizes the
integrated surplus. The retained clocks are silent with probability exp(-ct). -/
theorem averaged_rate_bound {J : Finset V} (hn : J.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    {u : V → ℝ} (hu : ∀ i ∈ J, 0 < u i) :
    let m := (∑ i ∈ J, u i) / (J.card : ℝ)
    (∑ I ∈ subsets J, (-1 : ℝ)^I.card / (c + I.card * m)) ≤
      ∑ I ∈ subsets J, (-1 : ℝ)^I.card / (c + ∑ i ∈ I, u i) := by
  classical
  let m := (∑ i ∈ J, u i) / (J.card : ℝ)
  have hcard : 0 < (J.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  have mpos : 0 < m := div_pos (sum_pos hu hn) hcard
  have : Nonempty (↥J) := hn.to_subtype
  obtain ⟨i₀,v₀⟩ := spectrum_integral J hc (u := fun _ => m) (fun _ _ => mpos)
  obtain ⟨i₁,v₁⟩ := spectrum_integral J hc hu
  have le : (∫ t in Set.Ioi (0:ℝ), spectrum J c (fun _ => m) t) ≤
      ∫ t in Set.Ioi (0:ℝ), spectrum J c u t := by
    apply setIntegral_mono_on i₀ i₁ measurableSet_Ioi
    intro t ht
    rw [spectrum_eval,spectrum_eval]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply geometric_averaging
    · intro i
      exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by nlinarith [hu i.val i.property,
        show 0 < t from ht])⟩
    · exact (Real.exp_pos _).le
    · rw [← Real.exp_sum, ← Real.exp_nat_mul, Finset.sum_coe_sort J (fun i => -u i*t),
        Fintype.card_coe]
      congr 1
      simp_rw [neg_mul]
      rw [sum_neg_distrib,← sum_mul]
      dsimp [m]
      field_simp
  simpa [v₀,v₁,m] using le

end
end MWISTMLST.MLST.Clock

