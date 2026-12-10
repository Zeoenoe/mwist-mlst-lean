module

public import MWISTMLST.MLST.SmallScoreCases
public import MWISTMLST.MLST.ClockPair
public import MWISTMLST.MLST.ClockSymmetric
public import MWISTMLST.MLST.ClockValues

/-! # Three- and four-child cases of Lemma 10 on actual pieces -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
variable {y : Piece G r B → ℝ} {θ : V → ℝ} {f : Piece G r B} {v : V} {J : Finset V}
local notation "F" => positivePieces y

/-- Three proposed children. The maximizing overlap determines which
of the two Appendix A.4 estimates applies. -/
theorem score_three (h : PieceFeasible y θ) (h0 : 0 < activeMass y v) (h1 : activeMass y v < 1)
    (hf : f ∈ activePieces F v) (hJ : J ⊆ f.children v) (card : J.card = 3) :
    5 / 3 ≤ normalizedScore y F v f J + 1 / (9 * activeMass y v) := by
  have sub : J ⊆ f.covered := hJ.trans (filter_subset ..)
  apply score_three_of_within h h0 h1 hf hJ card
  · intro i hi j hj ne
    simpa only [card,clockP_three] using withinScore_P h (mem_filter.mp hf).1 sub v hi hj ne
  · exact withinScore_unaveraged_three h (mem_filter.mp hf).1 sub v

/-- Four proposed children. Both retained-clock estimates and the
two-witness improvement apply to the same normalized score. -/
theorem score_four (h : PieceFeasible y θ) (h0 : 0 < activeMass y v) (h1 : activeMass y v < 1)
    (hf : f ∈ activePieces F v) (hJ : J ⊆ f.children v) (card : J.card = 4) :
    22 / 9 ≤ normalizedScore y F v f J + 1 / (9 * activeMass y v) := by
  have sub : J ⊆ f.covered := hJ.trans (filter_subset ..)
  apply score_four_of_within h h0 h1 hf hJ card
  · intro i hi j hj ne
    simpa only [card,clockP_four] using withinScore_P h (mem_filter.mp hf).1 sub v hi hj ne
  · simpa only [card,clockH_four] using withinScore_H h hf hJ (by omega) h1

end
end MWISTMLST.MLST
