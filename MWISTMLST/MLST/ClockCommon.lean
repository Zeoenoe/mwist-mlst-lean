module

public import MWISTMLST.MLST.ClockBlocks
public import MWISTMLST.MLST.ClockBoundsDefs
import Mathlib.Tactic

/-! # Section 7.1. Keeping the common covering clock -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem sum_clock_subsets (J : Finset V) (F : ℕ → ℝ) :
    (∑ I ∈ Clock.subsets J, F I.card) =
      ∑ j ∈ (range (J.card+1)).filter (fun j => 2 ≤ j), (J.card.choose j : ℝ) * F j := by
  rw [Clock.subsets, sum_filter, sum_powerset, sum_filter]
  apply sum_congr rfl
  intro j _
  have := sum_powersetCard j J (fun n => if 2 ≤ n then F n else 0)
  by_cases h : 2 ≤ j <;> simpa [h] using this

theorem correction_of_subset {I D : Finset V} (hi : I.Nonempty) (hs : I ⊆ D) :
    Clock.correction I D = 1 - I.card := by
  have hd : ¬ Disjoint I D := by obtain ⟨i,hh⟩ := hi; exact not_disjoint_iff.mpr ⟨i,hh,hs hh⟩
  simp only [Clock.correction, hd, ite_false]
  rw [sum_congr rfl (fun i h => ite_eq_left (hs h) : ∀ i ∈ I,
    (if i ∈ D then (1 : ℝ) else 0) = 1)]
  simp

@[simp] theorem correction_empty (I : Finset V) : Clock.correction I ∅ = 0 := by
  simp [Clock.correction]

variable [Fintype V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

omit [Fintype V] in
theorem common_weight (y : P → ℝ) (S : Finset P) (v : V) (J : Finset V) :
    commonAt y S v J = ∑ g ∈ S, if g ∈ activePieces S v ∧ J ⊆ g.covered then y g else 0 := by
  unfold commonAt gateMass
  have he : (activePieces S v).filter (fun g => J ⊆ g.covered) =
      S.filter (fun g => g ∈ activePieces S v ∧ J ⊆ g.covered) := by
    ext g; simp [activePieces]; tauto
  rw [he, sum_filter]

omit [Fintype V] [DecidableEq V] in
theorem clockF_subsets (J : Finset V) (a : ℝ) :
    clockF J.card a = ∑ I ∈ Clock.subsets J,
      (-1 : ℝ)^I.card / ((I.card : ℝ) - (I.card-1 : ℝ)*a) := by
  rw [clockF, sum_clock_subsets J (fun n => (-1 : ℝ)^n / ((n : ℝ) - (n-1 : ℝ)*a))]
  exact sum_congr rfl (fun j _ => by ring)

theorem withinScore_F {y : P → ℝ} {θ : V → ℝ} (feas : PieceFeasible y θ)
    {f : P} (hf : f ∈ positivePieces y) {J : Finset V} (hJ : J ⊆ f.covered) (v : V) :
    clockF J.card (commonAt y (positivePieces y) v J) ≤ withinScore y (positivePieces y) f J := by
  classical
  let S := positivePieces y
  let Q (g : P) := g ∈ activePieces S v ∧ J ⊆ g.covered
  let K (g : P) := if Q g then J else ∅
  rw [clockF_subsets]
  apply withinScore_block feas hf hJ K
  · intro g
    by_cases h : Q g
    · simpa [K,h] using h.2
    · simp [K,h]
  · intro I hi
    obtain ⟨hs,hsize⟩ := mem_filter.mp hi
    have hn : I.Nonempty := card_pos.mp (by omega)
    rw [common_weight]
    change _ - _ * (∑ g ∈ S, if Q g then y g else 0) = _
    rw [mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro g _
    by_cases h : Q g <;> simp [K,h,correction_of_subset hn (mem_powerset.mp hs)]
    ring

end
end MWISTMLST.MLST
