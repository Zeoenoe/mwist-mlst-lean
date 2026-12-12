module

public import MWISTMLST.Upgrade.PricedLP
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {B : ℕ} {r v : V} {T : Finset (Sym2 V)}

theorem cubic_mass {y : Col V → ℝ} (vr : v ≠ r) (cubic : G.degree v = 3) :
    let D := columns G r B
    activeMass D v y = total D y (fun c => fan c v) -
      total D y (fun c => credit 1 (fan c v)) := by
  intro D
  unfold activeMass total
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c hc => ?_
  have le : fan c v ≤ 2 := by
    by_cases h : (offers v c).Nonempty
    · have := fan_lt_degree hc vr h; omega
    · have z : fan c v = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      omega
  rcases (show fan c v = 0 ∨ fan c v = 1 ∨ fan c v = 2 by omega) with h|h|h <;>
    norm_num [h,GroupTree.credit] <;> ring

/-- Preserve the actual fan moments of the grouped comparison while
adding the cycle price. The root costs at most one unit before scaling. -/
theorem priced_comparison (ht : T ∈ trees G) (hn : 2 ≤ Fintype.card V)
    (hr : 2 ≤ degree T r) (hb : 0 < B) {P : Finset V} (cubic : ∀ v ∈ P, G.degree v = 3) :
    ∃ y, Feasible (columns G r B) r B y ∧
      2/3*((leaves T).card:ℝ)+2/9-2*(T.card:ℝ)/B +
        price*((1/2-1/150)*P.card-((P \ leaves T).card:ℝ)-1) ≤ priced G r B P y := by
  obtain ⟨y,fy,moment,lo⟩ := mixed_moments ht hn hr hb .harmonicFan ∅ (by simp)
  let D := columns G r B
  have lower : 2/3*((leaves T).card:ℝ)+2/9-2*(T.card:ℝ)/B ≤ ordinary r D y := by
    simpa [mixed,modified,ordinary,localValue,D] using lo
  have row (u) (hu : u ∈ P.erase r) :
      activeMass D u y ≤ if u ∉ leaves T then (1:ℝ) else 0 := by
    obtain ⟨nr,up⟩ := mem_erase.mp hu
    have h := moment u
    have hp := tree_degree_pos ht hn u
    dsimp only at h
    rw [cubic_mass nr (cubic _ up),h.1]
    refine (sub_le_sub_left h.2 _).trans ?_
    simp only [if_neg nr,leaves,mem_filter,mem_univ,true_and]
    by_cases he : degree T u = 1
    · simp [he]
    · simp only [he,not_false_eq_true,ite_true,
        Nat.cast_sub (show 1 ≤ degree T u - 1 by omega),Nat.cast_one]
      linarith
  have bound := sum_le_sum (s := P.erase r) row
  have sub : (P.erase r).filter (fun u => u ∉ leaves T) ⊆ P \ leaves T := by
    intro i hi; obtain ⟨h,l⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨(mem_erase.mp h).2,l⟩
  rw [sum_boole] at bound
  have b := bound.trans (Nat.cast_le.mpr (card_le_card sub))
  have size : (P.card:ℝ) ≤ (P.erase r).card + (1:ℝ) := by
    exact_mod_cast (show P.card ≤ (P.erase r).card+1 by
      by_cases h : r ∈ P
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h]; omega)
  refine ⟨y,fy,add_le_add lower ?_⟩
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [price])
  linarith only [size,b]

/-- Compare one fixed maximizing output with every internally rooted
spanning tree of the same graph. -/
theorem priced_dominates (conn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (hb : 0 < B) (r : V) {P : Finset V} (cubic : ∀ v ∈ P, G.degree v = 3) :
    ∃ U ∈ trees G, ∀ T ∈ trees G, 2 ≤ degree T r →
      2/3*((leaves T).card:ℝ)+2/9-2*(T.card:ℝ)/B +
        price*((1/2-1/150)*P.card-((P \ leaves T).card:ℝ)-1) ≤ (leaves U).card := by
  obtain ⟨y,_,best,U,hU,le⟩ := priced_run conn hn hb r cubic
  refine ⟨U,hU,?_⟩
  intro T ht hr
  obtain ⟨q,fq,low⟩ := priced_comparison ht hn hr hb cubic
  exact low.trans ((best q fq).trans le)

end
end MWISTMLST.Upgrade.Leaf.PieceLP
