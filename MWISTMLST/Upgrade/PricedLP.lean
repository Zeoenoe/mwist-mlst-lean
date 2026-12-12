module

public import MWISTMLST.Upgrade.CyclePrice
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {B : ℕ} {r : V} {y : Col V → ℝ}

def activeMass (D : Finset (Col V)) (v : V) (y : Col V → ℝ) :=
  total D y (fun c => if 0 < fan c v then 1 else 0)

theorem activeMass_eq {D : Finset (Col V)} (feas : Feasible D r B y) (v : V) :
    activeMass D v y = mass y (active (support D y) v) := by
  unfold activeMass
  rw [← active_total (v := v) feas (fun k => if 0 < k then 1 else 0) (by simp)]
  exact sum_congr rfl fun c hc => by
    have k : 0 < fan c v := card_pos.mpr (mem_filter.mp hc).2
    simp [k]

def priced (G : SimpleGraph V) (r : V) (B : ℕ) (P : Finset V) (y : Col V → ℝ) :=
  ordinary r (columns G r B) y +
    ∑ v ∈ P.erase r, price*(1/2-1/150-activeMass (columns G r B) v y)

theorem priced_expected (feas : Feasible (columns G r B) r B y)
    {P : Finset V} (cubic : ∀ v ∈ P, G.degree v = 3) :
    let S := support (columns G r B) y
    priced G r B P y ≤ mean y S (realizedScore r S) := by
  intro S
  let D := columns G r B
  let Z := fun l => ∑ v ∈ ({r}ᶜ : Finset V), mark S v l
  have mz : mean y S Z ≤ total D y (away r) := mark_total feas
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  have eq : realizedScore r S = fun l => (1+∑ v, surplus S v l)+(-2)*Z l := by
    funext l; unfold realizedScore Z; ring
  rw [eq,mean_add,mean_add,mean_const y S pos,mean_sum y S pos,mean_scale]
  have row (v) : localValue D v y +
      (if v ∈ P.erase r then price*(1/2-1/150-activeMass D v y) else 0) ≤
        mean y S (surplus S v) := by
    split
    next hv =>
      rw [activeMass_eq feas]
      exact cycle_local feas (mem_erase.mp hv).1 (cubic _ (mem_erase.mp hv).2)
    · rw [add_zero]; exact local_expected feas (base_all feas)
  have group := sum_le_sum (s := univ) fun v _ => row v
  rw [sum_add_distrib,← sum_filter,show univ.filter (fun v => v ∈ P.erase r) = P.erase r by ext; simp] at group
  change (1-2*total D y (away r)+(∑ v, localValue D v y))+
    (∑ v ∈ P.erase r, price*(1/2-1/150-activeMass D v y)) ≤ _
  linarith only [mz,group]

/-- The cycle-price LP is maximized over the entire graph cover domain.
All comparison vectors are dominated by the same repaired output. -/
theorem priced_run (conn : G.Connected) (hn : 2 ≤ Fintype.card V) (hb : 0 < B)
    (r : V) {P : Finset V} (cubic : ∀ v ∈ P, G.degree v = 3) :
    ∃ y, Feasible (columns G r B) r B y ∧
      (∀ q, Feasible (columns G r B) r B q → priced G r B P q ≤ priced G r B P y) ∧
      ∃ U ∈ trees G, priced G r B P y ≤ (leaves U).card := by
  obtain ⟨T,ht⟩ := trees_nonempty conn
  obtain ⟨_,_,feas,_⟩ := comparisonCover ht r hb
  obtain ⟨y,fy,best⟩ := exists_piece_max feas (priced G r B P)
    (by unfold priced ordinary activeMass total; fun_prop)
    (by intro y p h; unfold priced ordinary activeMass; simp_rw [h])
  obtain ⟨U,hU,le⟩ := repair_payoff conn hn fy
    (realizedScore r (support (columns G r B) y)) (fun _ => le_rfl)
  exact ⟨y,fy,best,U,hU,(priced_expected fy cubic).trans le⟩

end
end MWISTMLST.Upgrade.Leaf.PieceLP
