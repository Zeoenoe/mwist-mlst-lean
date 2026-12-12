module

public import MWISTMLST.Upgrade.LowScore
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

inductive CenterRule where
  | harmonicFan
  | minusOne

def modified (rule : CenterRule) (C : Finset V) (D : Finset (Col V)) (v : V)
    (y : Col V → ℝ) : ℝ :=
  if v ∈ C then
    match rule with
    | .harmonicFan => total D y (fun c => (fan c v : ℝ) - harmonic (fan c v))
    | .minusOne => total D y (fun c => fan c v) - 1
  else localValue D v y

def mixed (G : SimpleGraph V) (r : V) (B : ℕ) (rule : CenterRule) (C : Finset V)
    (y : Col V → ℝ) :=
  1 - 2 * total (columns G r B) y (away r) + ∑ v, modified rule C (columns G r B) v y

theorem modified_expected {r v : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) (base : BaseCases (columns G r B) y)
    (rule : CenterRule) (C : Finset V) :
    let D := columns G r B; let S := support D y
    modified rule C D v y ≤ mean y S (surplus S v) := by
  intro D S
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  unfold modified
  split
  · cases rule with
    | harmonicFan =>
      change total D y (fun c => (fan c v : ℝ) - harmonic (fan c v)) ≤ _
      rw [← active_total (v := v) feas (fun k => (k:ℝ)-harmonic k) (by simp [harmonic])]
      refine (sum_le_sum (s := active S v) (fun c hc =>
        column_harmonic (v := v) feas (mem_filter.mp hc).1)).trans ?_
      rw [← mean_sum y S pos]
      exact mean_mono pos (paid_sum S v)
    | minusOne =>
      change total D y (fun c => fan c v) - 1 ≤ _
      rw [← assigned_mean (v := v) feas,sub_eq_add_neg,← mean_const y S pos (-1),← mean_add]
      apply mean_mono pos
      intro l
      rw [assigned_eq]
      unfold surplus
      generalize (∑ c ∈ S, count S v l c) = k
      cases k <;> simp
  · exact local_expected feas base

theorem mixed_expected {r : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) (base : BaseCases (columns G r B) y)
    (rule : CenterRule) (C : Finset V) :
    let S := support (columns G r B) y
    mixed G r B rule C y ≤ mean y S (realizedScore r S) := by
  intro S
  let D := columns G r B
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  let Z := fun l => ∑ v ∈ ({r}ᶜ : Finset V), mark S v l
  have mz : mean y S Z ≤ total D y (away r) := mark_total feas
  have eq : realizedScore r S = fun l => (1+∑ v, surplus S v l)+(-2)*Z l := by
    funext l; unfold realizedScore Z; ring
  rw [eq,mean_add,mean_add,mean_const y S pos,mean_sum y S pos,mean_scale]
  have le : ∑ v, modified rule C D v y ≤ ∑ v, mean y S (surplus S v) :=
    sum_le_sum fun v _ => modified_expected feas base rule C
  change 1-2*total D y (away r) + (∑ v, modified rule C D v y) ≤ _
  linarith only [le,mz]

/-- A penalty of 4/9 is needed only when the fan is nonempty and small.
Using the *difference* of two LP moments charges at most one such penalty
per internal vertex of the comparison tree. -/
theorem harmonic_price (k : ℕ) :
    (11:ℝ)/9 * credit 1 k - 4/9*k ≤ (k:ℝ)-harmonic k := by
  by_cases h : 16 ≤ k
  · simp only [GroupTree.credit,h,ite_true]
    induction k, h using Nat.le_induction with
    | base => norm_num [harmonic]
    | succ k hk ih =>
      have k' : (16:ℝ) ≤ k := by exact_mod_cast hk
      have hi : 1/((k:ℝ)+1) ≤ 1/17 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      rw [harmonic,Nat.cast_succ]; linarith
  · have h' : k < 16 := by omega
    interval_cases k <;> norm_num [GroupTree.credit,harmonic]

/-- Unit coverage at each nonroot vertex gives exact total fan mass. -/
theorem total_fan {r : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) :
    (∑ v, total (columns G r B) y (fun c => fan c v)) =
      ((Fintype.card V - 1 : ℕ) : ℝ) := by
  let D := columns G r B
  have card (c) (hc : c ∈ D) :
      (∑ v, (fan c v:ℝ)) = ∑ u : V, if u ∈ tails c then (1:ℝ) else 0 := by
    have inj : Set.InjOn Prod.fst (c.2 : Set (V × V)) := by
      rintro ⟨u,v⟩ huv ⟨w,a⟩ hwa e
      change u = w at e; subst w
      exact Prod.ext rfl ((mem_columns.mp hc).1.2.2.2.1 u v a huv hwa)
    have arc (v) : (fan c v:ℝ) = ∑ e ∈ c.2, if e.2 = v then (1:ℝ) else 0 := by
      simp [fan]
    simp_rw [arc]
    rw [sum_comm]
    have eq : univ.filter (fun u => u ∈ tails c) = tails c := by ext; simp
    rw [sum_boole,eq,show (tails c).card = c.2.card from card_image_of_injOn inj]
    simp
  have cv (u) : total D y (fun c => if u ∈ tails c then 1 else 0) =
      if u ≠ r then 1 else 0 := by
    by_cases ur : u = r
    · subst u; simp only [ne_eq,not_true_eq_false,ite_false]
      exact sum_eq_zero fun c hc => by simp [(mem_columns.mp hc).1.2.1]
    · simpa [ur] using feas.cover u ur
  calc
    _ = ∑ u : V, total D y (fun c => if u ∈ tails c then 1 else 0) := by
      unfold total
      rw [sum_comm,sum_comm (s := univ) (t := D)]
      exact sum_congr rfl fun c hc => by rw [← mul_sum,← mul_sum,card c hc]
    _ = _ := by
      simp_rw [cv]
      have eq : univ.filter (fun u => u ≠ r) = ({r}ᶜ : Finset V) := by ext; simp
      rw [sum_boole,eq,card_compl,card_singleton]

end
end MWISTMLST.Upgrade.Leaf.PieceLP
