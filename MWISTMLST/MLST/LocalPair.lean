module

public import MWISTMLST.MLST.ClockCommon
public import MWISTMLST.MLST.ClockValues
public import MWISTMLST.MLST.CrossBounds
import Mathlib.Tactic

/-! # Two children in the local scoring inequality, Section 7.2 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

theorem score_two {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) {v : V} {f : P}
    (h0 : 0 < activeMass y v) (h1 : activeMass y v < 1)
    (hf : f ∈ activePieces (positivePieces y) v) {J : Finset V} (sub : J ⊆ f.children v)
    (card : J.card = 2) :
    8/9 ≤ normalizedScore y (positivePieces y) v f J + 1/(9 * activeMass y v) := by
  let S := positivePieces y
  let a := commonAt y S v J
  let d := activeMass y v
  have had : a ≤ d := (gateMass_mono (filter_subset ..) fun g _ => h.nonneg g).trans_eq
    (active_gate_mass h v)
  have w := withinScore_F h (mem_filter.mp hf).1 (sub.trans (filter_subset ..)) v
  rw [card,clockF_two] at w
  have c := crossScore_single h hf sub
  let u := 2-a
  have hu : 0 < u := by dsimp [u]; linarith only [had,h1]
  have hd : 0 < d := h0
  have hq : 0 < u+d := by positivity
  have cs : 16/(9*(u+d)) ≤ 1/u + 1/(9*d) := by
    field_simp
    nlinarith only [sq_nonneg (u-3*d)]
  have fin : 8/9 ≤ 16/(9*(u+d)) + (d-a)/(u+d) := by
    field_simp
    dsimp [u]
    linarith only [had]
  change 1/u ≤ withinScore y S f J at w
  change (d-a)/(2+d-a) ≤ crossScore y S v f J at c
  rw [show 2+d-a=u+d by dsimp [u]; ring] at c
  change _ ≤ withinScore y S f J + crossScore y S v f J + 1/(9*d)
  linarith

end
end MWISTMLST.MLST

