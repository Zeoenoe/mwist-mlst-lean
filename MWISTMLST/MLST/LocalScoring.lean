module

public import MWISTMLST.MLST.LocalInduction
public import MWISTMLST.MLST.LocalPair
public import MWISTMLST.MLST.LocalScoringAlgebra
public import MWISTMLST.MLST.TightExample
import Mathlib.Tactic

/-! # Lemma 10 and its tight six-vertex example, Section 7.2 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

/-- Lemma 10. Every nonempty subset of the proposed children of a positive
active piece earns the normalized score asserted in the paper. -/
theorem lem_mlst_local_scoring {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) {v : V} {f : P}
    (h0 : 0 < activeMass y v) (h1 : activeMass y v < 1)
    (hf : f ∈ activePieces (positivePieces y) v) {J : Finset V} (sub : J ⊆ f.children v)
    (hne : J.Nonempty) : (7 * (J.card : ℝ) - 6) / 9 ≤
      normalizedScore y (positivePieces y) v f J + 1 / (9 * activeMass y v) := by
  apply local_induction h (mem_filter.mp hf).1 _ J sub hne
  intro K inc ne hK
  have hp := card_pos.mpr ne
  rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 by omega) with h1'|h2|h3|h4
  · have hn := normalizedScore_nonneg (S := positivePieces y) (fun _ hg => (mem_filter.mp hg).2)
      v (mem_filter.mp hf).1 K
    have cost : (1:ℝ)/9 ≤ 1/(9*activeMass y v) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [h1']
    push_cast
    linarith
  · simpa only [h2, Nat.cast_ofNat, show (7 * (2:ℝ) - 6) / 9 = 8/9 by norm_num] using
      score_two h h0 h1 hf inc h2
  · simpa only [h3, Nat.cast_ofNat, show (7 * (3:ℝ) - 6) / 9 = 5/3 by norm_num] using
      score_three h h0 h1 hf inc h3
  · simpa only [h4, Nat.cast_ofNat, show (7 * (4:ℝ) - 6) / 9 = 22/9 by norm_num] using
      score_four h h0 h1 hf inc h4

end
end MWISTMLST.MLST

