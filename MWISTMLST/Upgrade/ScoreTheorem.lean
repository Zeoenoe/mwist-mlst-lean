module

public import MWISTMLST.Upgrade.FourTargets
public import MWISTMLST.Upgrade.StarSystem
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {B : ℕ} {r : V} {y : Col V → ℝ}

theorem pay_four (feas : Feasible (columns G r B) r B y) :
    FourCases (columns G r B) y := by
  intro v light f hf _ P sub sz
  let S := support (columns G r B) y
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  obtain ⟨J,race,wins,target⟩ := column_race feas hf light.le P sub
  have h := four_targets race P (claim S) sz target
  refine h.trans (add_le_add_left ?_ _)
  unfold earn
  rw [← mean_sum y S pos,← mean_add]
  exact mean_mono pos (net_prize S v f P J wins)

theorem base_all (feas : Feasible (columns G r B) r B y) :
    BaseCases (columns G r B) y := base_of_four feas (pay_four feas)

/-- Full ordinary expected score on any feasible solution of the
graph LP, including the loss from marking and repairing. -/
theorem expected_score (feas : Feasible (columns G r B) r B y) :
    let S := support (columns G r B) y
    ordinary r (columns G r B) y ≤ mean y S (realizedScore r S) :=
  ordinary_expected feas (base_all feas)

theorem repaired_score (conn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (feas : Feasible (columns G r B) r B y) :
    ∃ U ∈ trees G, ordinary r (columns G r B) y ≤ (leaves U).card :=
  ordinary_tree conn hn feas (base_all feas)

/-- A maximizer and a repaired tree for the same root. The comparison
is with the graph optimum, not with a supplied decomposition. -/
theorem graph_lp_gain (conn : G.Connected) (hn : 3 ≤ Fintype.card V) (hb : 0 < B) :
    ∃ T ∈ trees G, (leaves T).card = optLeaf G ∧
      ∃ r y, Feasible (columns G r B) r B y ∧
      (∀ q, Feasible (columns G r B) r B q →
        ordinary r (columns G r B) q ≤ ordinary r (columns G r B) y) ∧
      ∃ U ∈ trees G, (2/3:ℝ)*optLeaf G + 2/9 + (branchExcess T:ℝ)/1800 -
        2*(T.card:ℝ)/B ≤ ordinary r (columns G r B) y ∧
        ordinary r (columns G r B) y ≤ (leaves U).card := by
  obtain ⟨T,hT,opt,r,q,fq,le⟩ := ordinary_opt_comparison conn hn hb
  obtain ⟨y,fy,best⟩ := exists_ordinary_max fq
  obtain ⟨U,hU,out⟩ := repaired_score conn (by omega) fy
  exact ⟨T,hT,opt,r,y,fy,best,U,hU,le.trans (best q fq),out⟩

theorem Runs.check {p : Profile V} (a : Runs G B p) : a.checked :=
  fun v => base_all (a.feas v)

theorem Portfolio.check {P : StarSystem G} (a : Portfolio G P) : a.checked :=
  ⟨a.core.check,a.stars.check,a.neighbors.check⟩

end
end MWISTMLST.Upgrade.Leaf.PieceLP
