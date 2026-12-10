module

public import MWISTMLST.MLST.ChildDeletion
public import MWISTMLST.MLST.LocalScoreFull
import Mathlib.Tactic

/-! # The child-deletion induction of Lemma 10, Section 7.2 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

/-- The increase in normalized surplus under uniform deletion, expressed
without division by the number of children. -/
theorem score_erase_gain {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) {v : V}
    {f : P} (hf : f ∈ positivePieces y) {J : Finset V} (hJ : J ⊆ f.children v) :
    let S := positivePieces y
    (J.card : ℝ) - 1 ≤
      ∑ i ∈ J, (normalizedScore y S v f J - normalizedScore y S v f (J.erase i)) := by
  classical
  let S := positivePieces y
  have hy (g : P) (hg : g ∈ S) : 0 < y g := (mem_filter.mp hg).2
  apply (withinScore_erase_gain h hf (hJ.trans (filter_subset ..))).trans
  apply sum_le_sum
  intro i _
  have cross := crossScore_mono (v := v) hy hf (erase_subset i J)
  unfold normalizedScore
  linarith

/-- The numerator increases by seven ninths per child after the four-child
case. The uniform-deletion gain is at least four fifths for five or more. -/
theorem local_induction {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) {v : V} {f : P}
    (hf : f ∈ positivePieces y)
    (base : ∀ J ⊆ f.children v, J.Nonempty → J.card ≤ 4 →
      (7 * (J.card : ℝ) - 6) / 9 ≤ normalizedScore y (positivePieces y) v f J +
        1 / (9 * activeMass y v)) (J : Finset V) (hJ : J ⊆ f.children v) (ne : J.Nonempty) :
    (7 * (J.card : ℝ) - 6) / 9 ≤ normalizedScore y (positivePieces y) v f J +
      1 / (9 * activeMass y v) := by
  classical
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases small : J.card ≤ 4
    · exact base J hJ ne small
    let S := positivePieces y
    let K : ℝ := J.card
    let cost := 1 / (9 * activeMass y v)
    have hk : (5 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast (by omega : 5 ≤ J.card)
    have gain := score_erase_gain h hf hJ
    have each (i : V) (hi : i ∈ J) :
        (7 * (K - 1) - 6) / 9 ≤ normalizedScore y S v f (J.erase i) + cost := by
      have hc := card_erase_of_mem hi
      have hn : (J.erase i).Nonempty := card_pos.mp (by omega)
      have e := ih (J.erase i) (erase_ssubset hi) ((erase_subset i J).trans hJ) hn
      rw [hc,Nat.cast_sub (by omega),Nat.cast_one] at e
      exact e
    have summed := sum_le_sum (s := J) each
    dsimp only at gain
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at gain
    rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at summed
    change K - 1 ≤ K * normalizedScore y S v f J - _ at gain
    change K * _ ≤ _ + K * cost at summed
    change (7 * K - 6) / 9 ≤ normalizedScore y S v f J + cost
    apply le_of_mul_le_mul_left (a := K) _ (by linarith)
    nlinarith only [gain,summed,hk]

end
end MWISTMLST.MLST

