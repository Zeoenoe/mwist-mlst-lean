module

public import MWISTMLST.MLST.ClockSplitting
public import MWISTMLST.MLST.ClockRepresentation
import Mathlib.Tactic

/-! # Section 7.1. Retaining one block of each original covering clock -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset MeasureTheory
noncomputable section
namespace Clock
variable {V E : Type*} [DecidableEq V]

def block (c : ℝ) (D K : Finset V) : Family V :=
  (K,c) :: (D \ K).toList.map (fun i => ({i},c))

def correction (I K : Finset V) : ℝ :=
  (if Disjoint I K then 0 else 1) - ∑ i ∈ I, if i ∈ K then 1 else 0

theorem rate_block (c : ℝ) (D K I : Finset V) (hk : K ⊆ D) :
    rate (block c D K) I =
      (∑ i ∈ I, if i ∈ D then c else 0) + c * correction I K := by
  classical
  unfold block rate correction
  simp only [List.map_cons, List.sum_cons, List.map_map, Finset.sum_map_toList]
  have eq : (∑ i ∈ D \ K, if Disjoint I {i} then (0 : ℝ) else c) =
      ∑ i ∈ I, if i ∈ D ∧ i ∉ K then c else 0 := by
    simp only [disjoint_singleton_right, ite_not, ← sum_filter]
    congr 1
    ext x; simp; tauto
  change (if Disjoint I K then 0 else c) + (∑ i ∈ D \ K, if Disjoint I {i} then 0 else c) = _
  rw [eq, mul_sub, mul_sum]
  have hs : (∑ i ∈ I, if i ∈ D ∧ i ∉ K then c else 0) =
      (∑ i ∈ I, if i ∈ D then c else 0) - ∑ i ∈ I, c * (if i ∈ K then 1 else 0) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ K
    · simp [hi, hk hi]
    · simp [hi]
  rw [hs]
  split <;> ring

theorem rate_flatMap (L : List E) (b : E → Family V) (I : Finset V) :
    rate (L.flatMap b) I = (L.map fun g => rate (b g) I).sum := by
  induction L with
  | nil => rfl
  | cons g l ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, rate_append, ih]

theorem rate_mono {L : Family V} (hl : ∀ e ∈ L, 0 ≤ e.2) {I J : Finset V} (h : I ⊆ J) :
    rate L I ≤ rate L J := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    simp only [rate, List.map_cons, List.sum_cons]
    apply add_le_add _ (ih (fun _ he => hl _ (List.mem_cons_of_mem _ he)))
    by_cases hd : Disjoint J e.1
    · simp [hd, hd.mono_left h]
    · by_cases hi : Disjoint I e.1 <;> simp [hi, hd, hl _ List.mem_cons_self]

theorem block_nonneg {c : ℝ} (hc : 0 ≤ c) (D K : Finset V) : ∀ e ∈ block c D K, 0 ≤ e.2 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | h
  · exact hc
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h; exact hc

theorem correction_single (i : V) (K : Finset V) : correction {i} K = 0 := by
  by_cases h : i ∈ K <;> simp [correction, h]

end Clock

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

/-- Integrating any retained-block refinement gives a lower bound for the
real piece score. Degree-one rates are preserved by construction. -/
theorem withinScore_block {y : P → ℝ} {θ : V → ℝ} (feas : PieceFeasible y θ)
    {f : P} (hf : f ∈ positivePieces y) {J : Finset V} (hJ : J ⊆ f.covered)
    (K : P → Finset V) (hk : ∀ g, K g ⊆ g.covered) {R : Finset V → ℝ}
    (rate_eq : ∀ I ∈ Clock.subsets J, R I = I.card +
      ∑ g ∈ positivePieces y, y g * Clock.correction I (K g)) :
    (∑ I ∈ Clock.subsets J, (-1 : ℝ)^I.card / R I) ≤ withinScore y (positivePieces y) f J := by
  classical
  let S := positivePieces y
  let splitg (g : P) := Clock.block (y g) g.covered (K g)
  let L := S.toList.flatMap splitg
  have hy (g : P) (hg : g ∈ S) := (mem_filter.mp hg).2
  have he (I : Finset V) (hi : I ∈ Clock.subsets J) : Clock.rate L I = R I := by
    rw [rate_eq I hi, show Clock.rate L I = ∑ g ∈ S, Clock.rate (splitg g) I by
      simp only [L, Clock.rate_flatMap, Finset.sum_map_toList]]
    simp only [splitg, Clock.rate_block _ _ _ _ (hk _), sum_add_distrib]
    congr 1
    rw [sum_comm]
    have unit (i : V) (hi' : i ∈ I) : (∑ g ∈ S, if i ∈ g.covered then y g else 0) = 1 := by
      have hmem := hJ (mem_powerset.mp (mem_filter.mp hi).1 hi')
      have hir : i ≠ r := fun he => f.no_root (he ▸ hmem)
      simpa [covering, sum_filter] using (sum_positive_cover feas i).trans (feas.coverage i hir)
    rw [sum_congr rfl unit]; simp
  have hpos (I : Finset V) (hi : I ∈ Clock.subsets J) : 0 < Clock.rate L I := by
    obtain ⟨hs,hsize⟩ := mem_filter.mp hi
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < I.card)
    have hc := hJ (mem_powerset.mp hs hi)
    have hir : i ≠ r := fun eq => f.no_root (eq ▸ hc)
    have unit : Clock.rate L {i} = 1 := by
      simp only [L, Clock.rate_flatMap, Finset.sum_map_toList, splitg,
        Clock.rate_block _ _ _ _ (hk _), Clock.correction_single, mul_zero, add_zero, sum_singleton]
      simpa only [covering, sum_filter]
        using (sum_positive_cover feas i).trans (feas.coverage i hir)
    apply lt_of_lt_of_le (unit ▸ zero_lt_one) (Clock.rate_mono _ (singleton_subset_iff.mpr hi))
    intro e he
    obtain ⟨g,hg,hg'⟩ := List.mem_flatMap.mp he
    exact Clock.block_nonneg (hy g (mem_toList.mp hg)).le _ _ e hg'
  have hpos' (I : Finset V) (hi : I ∈ Clock.subsets J) : 0 < Clock.rate (pieceClocks y S) I := by
    obtain ⟨hs,hsize⟩ := mem_filter.mp hi
    exact pieceClocks_rate_pos hy hf (card_pos.mp (by omega)) ((mem_powerset.mp hs).trans hJ)
  rw [withinScore_integral hy hf J hJ, ← sum_congr rfl (fun I hi =>
    congrArg (fun u => (-1 : ℝ)^I.card / u) (he I hi)), ← Clock.integral_surplus L J hpos]
  apply setIntegral_mono_on (Clock.integrable_surplus L J hpos)
    (Clock.integrable_surplus _ J hpos') measurableSet_Ioi
  intro t ht
  apply Clock.split_family (le_of_lt ht) S.toList J (fun g => (g.covered, y g)) splitg
  · intro g hg; exact (hy g (mem_toList.mp hg)).le
  · intro g hg; exact Clock.block_nonneg (hy g (mem_toList.mp hg)).le _ _
  · intro g _ i _
    simp only [splitg, Clock.rate_block _ _ _ _ (hk g), Clock.correction_single,
      mul_zero, add_zero, sum_singleton]

end
end MWISTMLST.MLST
