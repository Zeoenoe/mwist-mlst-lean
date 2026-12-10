module

public import MWISTMLST.MLST.ClockSurvival
import Mathlib.Tactic

/-! # Section 7.1. Independent clock splitting -/
@[expose] public section
namespace MWISTMLST.MLST.Clock
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem rate_append (L M : Family V) (I : Finset V) :
    rate (L ++ M) I = rate L I + rate M I := by simp [rate]

theorem mean_append (t : ℝ) (L M : Family V) (U : Finset V) (F : Finset V → ℝ) :
    mean t (L ++ M) U F = mean t L U (fun A => mean t M A F) := by
  induction L generalizing U with
  | nil => rfl
  | cons e l ih => simp only [List.cons_append, mean, ih]

theorem mean_surplus_congr (t : ℝ) {L M : Family V} {J : Finset V}
    (h : ∀ I ∈ subsets J, rate L I = rate M I) :
    mean t L J surplus = mean t M J surplus := by
  simp only [survival_expansion]
  exact sum_congr rfl (fun I hi => by rw [h I hi])

theorem mean_surplus_comm (t : ℝ) (L M : Family V) (U : Finset V) :
    mean t (L ++ M) U surplus = mean t (M ++ L) U surplus :=
  mean_surplus_congr t fun I _ => by simp only [rate_append, add_comm]

theorem surplus_card (U : Finset V) :
    surplus U = (U.card : ℝ) + (-1 + if U = ∅ then 1 else 0) := by
  rcases U.eq_empty_or_nonempty with rfl | h
  · simp [surplus]
  · simp [surplus, h.ne_empty, Nat.cast_sub (card_pos.mpr h), sub_eq_add_neg]

theorem mean_surplus_card (t : ℝ) (L : Family V) (U : Finset V) :
    mean t L U surplus = (∑ i ∈ U, Real.exp (-rate L {i} * t)) +
      (-1 + mean t L U (fun A => if A = ∅ then 1 else 0)) := by
  have card (A : Finset V) (ha : A ⊆ U) :
      (A.card : ℝ) = ∑ i ∈ U, if {i} ⊆ A then 1 else 0 := by
    simp [inter_eq_right.mpr ha]
  rw [mean_on t L (fun A ha => (surplus_card A).trans (by rw [card A ha]))]
  rw [mean_add, mean_sum, mean_add, mean_const]
  congr 1
  exact sum_congr rfl (fun _ hi => by rw [mean_survival, ite_eq_left (singleton_subset_iff.mpr hi)])

/-- Split a single clock into independent clocks preserving the covering
rate of each child. Every subset of the initial children has smaller or equal
surplus. No independence assumption on different children is needed. -/
theorem split_one {t : ℝ} (ht : 0 ≤ t) {M : Family V} (hM : ∀ e ∈ M, 0 ≤ e.2)
    (D : Finset V) (c : ℝ) (U : Finset V)
    (hr : ∀ i ∈ U, rate M {i} = if i ∈ D then c else 0) :
    mean t M U surplus ≤ mean t [(D, c)] U surplus := by
  have rate₁ (i : V) : rate [(D,c)] {i} = if i ∈ D then c else 0 := by
    by_cases hi : i ∈ D <;> simp [rate, hi]
  have same : (∑ i ∈ U, Real.exp (-rate M {i} * t)) =
      ∑ i ∈ U, Real.exp (-rate [(D,c)] {i} * t) :=
    sum_congr rfl (fun i hi => by rw [hr i hi, rate₁])
  rw [mean_surplus_card, mean_surplus_card, same]
  apply add_le_add le_rfl
  apply add_le_add le_rfl
  rcases U.eq_empty_or_nonempty with hu | hne
  · subst U
    have he := mean_on t M (U := (∅ : Finset V)) (F := fun A => if A = ∅ then 1 else 0)
      (H := fun _ => 1) (fun A h => by simp [subset_empty.mp h])
    rw [he, mean_const]
    simp [mean]
  have cover_one (i : V) (hi : i ∈ U) :
      mean t M U (fun A => if A = ∅ then 1 else 0) ≤ 1 - Real.exp (-rate M {i} * t) := by
    calc
      _ ≤ mean t M U (fun A => 1 + (-1) * (if {i} ⊆ A then 1 else 0)) := by
        apply mean_mono ht hM
        intro A _
        by_cases h : A = ∅ <;> by_cases h' : i ∈ A <;> simp_all
      _ = _ := by
        rw [mean_add, mean_mul, mean_const, mean_survival,
          ite_eq_left (singleton_subset_iff.mpr hi)]
        ring
  by_cases h : U ⊆ D
  · have hu := hne.ne_empty
    obtain ⟨i,hi⟩ := hne
    simpa [mean, hu, sdiff_eq_empty_iff_subset.mpr h, hr i hi, h hi] using cover_one i hi
  · obtain ⟨i,hi,hid⟩ := not_subset.mp h
    simpa [mean, hne.ne_empty, sdiff_eq_empty_iff_subset, h, hr i hi, hid] using cover_one i hi

/-- Splitting each clock separately can only reduce the survival integral's
integrand. The replacement may depend on the original piece. -/
theorem split_family {E : Type*} {t : ℝ} (ht : 0 ≤ t) (L : List E) (J : Finset V)
    (clock : E → Finset V × ℝ) (refineClock : E → Family V)
    (hL : ∀ e ∈ L, 0 ≤ (clock e).2)
    (hM : ∀ e ∈ L, ∀ q ∈ refineClock e, 0 ≤ q.2)
    (hr : ∀ e ∈ L, ∀ i ∈ J, rate (refineClock e) {i} =
      if i ∈ (clock e).1 then (clock e).2 else 0) :
    mean t (L.flatMap refineClock) J surplus ≤ mean t (L.map clock) J surplus := by
  induction L generalizing J with
  | nil => rfl
  | cons e l ih =>
    have hm (u) (hu : u ∈ l) := hM u (List.mem_cons_of_mem _ hu)
    have hpos (u) (hu : u ∈ l) := hL u (List.mem_cons_of_mem _ hu)
    have step (U : Finset V) (hU : U ⊆ J) := ih U hpos hm
      (fun u hu i hi => hr u (List.mem_cons_of_mem _ hu) i (hU hi))
    let M := l.flatMap refineClock
    calc
      _ = mean t (M ++ refineClock e) J surplus := mean_surplus_comm .. 
      _ ≤ mean t (M ++ [clock e]) J surplus := by
        rw [mean_append, mean_append]
        apply mean_mono ht
        · intro u hu
          obtain ⟨x,hx,hu⟩ := List.mem_flatMap.mp hu
          exact hm x hx u hu
        · intro U hU
          exact split_one ht (hM e List.mem_cons_self) (clock e).1 (clock e).2 U
            (fun i hi => hr e List.mem_cons_self i (hU hi))
      _ = mean t (clock e :: M) J surplus := mean_surplus_comm .. 
      _ ≤ _ := by
        have he := hL e List.mem_cons_self
        have hq : Real.exp (-(clock e).2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        exact add_le_add (mul_le_mul_of_nonneg_left (step J Subset.rfl) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left (step _ sdiff_subset) (by linarith))

end
end MWISTMLST.MLST.Clock
