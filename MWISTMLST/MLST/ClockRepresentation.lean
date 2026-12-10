module

public import MWISTMLST.MLST.ClockSurvival
public import MWISTMLST.MLST.LocalScoreBasic
import Mathlib.Tactic

/-! # Section 7.1. Clock survival and first claims represent the same within-piece score -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset MeasureTheory
noncomputable section
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

def pieceClocks (y : P → ℝ) (S : Finset P) : Clock.Family V :=
  S.toList.map (fun g => (g.covered, y g))

theorem pieceClocks_rate (y : P → ℝ) (S : Finset P) (I : Finset V) :
    Clock.rate (pieceClocks y S) I = gateMass y (I.biUnion (covering S)) := by
  classical
  have eq : I.biUnion (covering S) = S.filter (fun g => ¬ Disjoint I g.covered) := by
    ext g
    simp [covering, Finset.not_disjoint_iff]
    grind
  rw [eq]
  simp only [Clock.rate, pieceClocks, List.map_map, gateMass, sum_filter, Finset.sum_map_toList]
  apply sum_congr rfl
  intro g _
  simp

open Classical in
private theorem wins_surplus (S : Finset P) (f : P) (J : Finset V)
    (hf : f ∈ S) (hJ : J ⊆ f.covered) (π : List P) :
    Clock.surplus (J.filter (fun i => claimant π S i = some f)) =
      ∑ I ∈ Clock.subsets J, (-1 : ℝ)^I.card *
        (if firstIn π (I.biUnion (covering S)) f then 1 else 0) := by
  classical
  rw [Clock.surplus_expansion J _ (filter_subset ..)]
  apply sum_congr rfl
  intro I hi
  have hs := mem_powerset.mp (mem_filter.mp hi).1
  have hn : I.Nonempty := card_pos.mp (by have := (mem_filter.mp hi).2; omega)
  have eq := firstIn_biUnion (covering S) I f π hn (fun i h => mem_filter.mpr ⟨hf,hJ (hs h)⟩)
  have iff : firstIn π (I.biUnion (covering S)) f ↔
      I ⊆ J.filter (fun i => claimant π S i = some f) :=
    eq.trans ⟨fun h i hi => mem_filter.mpr ⟨hs hi,h i hi⟩, fun h i hi => (mem_filter.mp (h hi)).2⟩
  simp only [iff]

/-- Finite reciprocal inclusion–exclusion, on exactly the positive support
used in the original piece ordering. -/
theorem withinScore_reciprocal {y : P → ℝ} {S : Finset P} (hy : ∀ g ∈ S, 0 < y g)
    {f : P} (hf : f ∈ S) (J : Finset V) (hJ : J ⊆ f.covered) :
    withinScore y S f J =
      ∑ I ∈ Clock.subsets J, (-1 : ℝ)^I.card / Clock.rate (pieceClocks y S) I := by
  classical
  have first (I : Finset V) (hi : I ∈ Clock.subsets J) :
      plProb y S (fun π => firstIn π (I.biUnion (covering S)) f) =
        y f / Clock.rate (pieceClocks y S) I := by
    obtain ⟨hsub,hn⟩ := mem_filter.mp hi
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < I.card)
    rw [pieceClocks_rate]
    exact pl_first hy (biUnion_subset.mpr (fun _ _ => filter_subset ..))
      (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hf,hJ (mem_powerset.mp hsub hi)⟩⟩)
  change (plMean y S (fun π => Clock.surplus _) / _) = _
  simp_rw [wins_surplus S f J hf hJ]
  rw [show plMean y S (fun π => ∑ I ∈ Clock.subsets J, (-1 : ℝ)^I.card *
      (if firstIn π (I.biUnion (covering S)) f then 1 else 0)) =
      ∑ I ∈ Clock.subsets J, (-1 : ℝ)^I.card * plProb y S
        (fun π => firstIn π (I.biUnion (covering S)) f) by
      simp only [plMean, plProb, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro I _
      exact sum_congr rfl (fun _ _ => by ring)]
  rw [sum_div]
  apply sum_congr rfl
  intro I hI
  rw [first I hI]
  field_simp [(hy f hf).ne']

theorem pieceClocks_rate_pos {y : P → ℝ} {S : Finset P} (hy : ∀ g ∈ S, 0 < y g)
    {f : P} (hf : f ∈ S) {I : Finset V} (hI : I.Nonempty) (hsub : I ⊆ f.covered) :
    0 < Clock.rate (pieceClocks y S) I := by
  classical
  obtain ⟨i,hi⟩ := hI
  rw [pieceClocks_rate, gateMass]
  apply sum_pos'
  · intro g hg
    obtain ⟨_,_,hc⟩ := mem_biUnion.mp hg
    exact (hy g (mem_filter.mp hc).1).le
  · exact ⟨f, mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hf, hsub hi⟩⟩, hy f hf⟩

/-- Equation (30), integrating over nonnegative time. The integrand is the
actual expected surplus of the surviving children in the finite clock system. -/
theorem withinScore_integral {y : P → ℝ} {S : Finset P} (hy : ∀ g ∈ S, 0 < y g)
    {f : P} (hf : f ∈ S) (J : Finset V) (hJ : J ⊆ f.covered) :
    withinScore y S f J =
      ∫ t in Set.Ioi (0 : ℝ), Clock.mean t (pieceClocks y S) J Clock.surplus := by
  rw [withinScore_reciprocal hy hf J hJ, Clock.integral_surplus]
  intro I hi
  obtain ⟨hsub,hs⟩ := mem_filter.mp hi
  exact pieceClocks_rate_pos hy hf (card_pos.mp (by omega)) ((mem_powerset.mp hsub).trans hJ)

end
end MWISTMLST.MLST
