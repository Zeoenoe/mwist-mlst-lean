module

public import MWISTMLST.MLST.Rounding
import Mathlib.Tactic

/-! # Algorithm 4. Deterministic repair and arbitrary spanning extension -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

structure RepairSelection (y : P → ℝ) (π : List P) where
  cut : Finset V
  tree : Finset (Sym2 V)
  isTree : tree ∈ trees G
  repaired :
    let S := positivePieces y
    let p := assignedParent π S
    cut.card = (parentCycles p r).card ∧ cut ⊆ marks S π ∧
      (∀ C ∈ parentCycles p r, (C ∩ cut).card = 1) ∧
      (arcGraph p (univ.erase r \ cut)).IsAcyclic ∧
      arcEdges p (univ.erase r \ cut) ⊆ tree ∧
      1 + repairScore y π ≤ (leaves tree).card

/-- The score certificate works for any spanning extension of a fixed
cycle cut. Its hypotheses describe only the cut and the surviving arcs. -/
theorem repair_extension_score {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (hn : 2 ≤ Fintype.card V) (π : List P) (hord : ∀ f ∈ positivePieces y, f ∈ π)
    {cut : Finset V} {T : Finset (Sym2 V)}
    (hc : cut.card = (parentCycles (assignedParent π (positivePieces y)) r).card)
    (hm : cut ⊆ marks (positivePieces y) π) (hr : cut ⊆ univ.erase r)
    (hd : ∀ C ⊆ univ.erase r \ cut, C.Nonempty →
      ¬ParentClosed (assignedParent π (positivePieces y)) C)
    (ht : T ∈ trees G)
    (inc : arcEdges (assignedParent π (positivePieces y)) (univ.erase r \ cut) ⊆ T) :
    1 + repairScore y π ≤ (leaves T).card := by
  have lower := parent_extension_leaves hn hr hd ht inc
  rw [hc] at lower
  have score := repaired_score_bound hf π hord (hc ▸ card_le_card hm) lower
  change 1 + (totalScore y (positivePieces y) π - _) ≤ _
  linarith only [score]

/-- Fix the marked tail of each cycle, cut its outgoing arc, and choose a
spanning tree containing the surviving forest. The leaf estimate applies to
every tree eligible for the last selection. -/
def selectRepair {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ) (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (π : List P) (hord : ∀ f ∈ positivePieces y, f ∈ π) :
    RepairSelection y π := by
  classical
  let S := positivePieces y
  let p := assignedParent π S
  let M := marks S π
  have marked (C : Finset V) (hc : C ∈ parentCycles p r) : (C ∩ M).Nonempty :=
    cycle_mark hord (fun _ hi => covering_nonempty hf hi) hc
  let cut := selectCycleTails p r M marked
  have spec := selectCycleTails_spec p r M marked
  have forest := parent_extension_exists hG p r cut (assignedParent_adj hf π hord) spec.2.2.2.2
  let T := forest.2.choose
  have ht : T ∈ trees G := forest.2.choose_spec.1
  have inc : arcEdges p (univ.erase r \ cut) ⊆ T := forest.2.choose_spec.2
  refine ⟨cut, T, ht, spec.1, spec.2.1, spec.2.2.1, forest.1, inc, ?_⟩
  exact repair_extension_score hf hn π hord spec.1 spec.2.1 spec.2.2.2.1 spec.2.2.2.2 ht inc

end
end MWISTMLST.MLST
