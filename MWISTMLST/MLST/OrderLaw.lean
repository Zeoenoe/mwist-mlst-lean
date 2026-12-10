module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Section 6. The finite Plackett–Luce law -/

@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {P : Type*} [DecidableEq P]

/-- Sample space of duplicate-free orderings of the finite support. -/
def orders (S : Finset P) : Finset (List P) := S.toList.permutations.toFinset

theorem mem_orders {S : Finset P} {π : List P} :
    π ∈ orders S ↔ π.Nodup ∧ π.toFinset = S := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr S.nodup_toList, by simpa using List.toFinset_eq_of_perm _ _ h⟩
  · rintro ⟨hd, he⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hd S.nodup_toList (by simpa using he)

/-- Probability of an individual permutation: each next element is drawn
proportionally to its weight among the remaining elements. -/
def orderWeight (y : P → ℝ) : List P → ℝ
  | [] => 1
  | a :: t => y a / (∑ e ∈ (a :: t).toFinset, y e) * orderWeight y t

def plMean (y : P → ℝ) (S : Finset P) (F : List P → ℝ) : ℝ :=
  ∑ π ∈ orders S, orderWeight y π * F π

open Classical in
def plProb (y : P → ℝ) (S : Finset P) (event : List P → Prop) : ℝ :=
  plMean y S (fun π => if event π then 1 else 0)

def firstIn (π : List P) (A : Finset P) (g : P) : Prop :=
  π.find? (fun e => decide (e ∈ A)) = some g

theorem orders_empty : orders (∅ : Finset P) = {[]} := by
  simp [orders, List.permutations]

@[simp] theorem plMean_empty (y : P → ℝ) (F : List P → ℝ) :
    plMean y ∅ F = F [] := by simp [plMean, orders_empty, orderWeight]

private theorem orders_split {S : Finset P} (h : S.Nonempty) :
    orders S = (S.sigma (fun a => orders (S.erase a))).image
      (fun t : Sigma (fun _ : P => List P) => t.1 :: t.2) := by
  classical
  ext π
  rw [mem_orders, mem_image]
  constructor
  · rintro ⟨hd, he⟩
    cases π with
    | nil => exact (h.ne_empty (by simpa using he.symm)).elim
    | cons a t =>
      have ha := (List.nodup_cons.mp hd).1
      have haS : a ∈ S := he ▸ List.mem_toFinset.mpr List.mem_cons_self
      refine ⟨⟨a, t⟩, mem_sigma.mpr ⟨haS, mem_orders.mpr ⟨(List.nodup_cons.mp hd).2, ?_⟩⟩, rfl⟩
      simp [← he, ha]
  · rintro ⟨⟨a,t⟩, ht, rfl⟩
    obtain ⟨ha, ht⟩ := mem_sigma.mp ht
    obtain ⟨hd, he⟩ := mem_orders.mp ht
    have hnot : a ∉ t := by simp [← List.mem_toFinset, he]
    exact ⟨List.nodup_cons.mpr ⟨hnot, hd⟩, by simp [he, insert_erase ha]⟩

theorem plMean_step (y : P → ℝ) {S : Finset P} (h : S.Nonempty) (F : List P → ℝ) :
    plMean y S F = ∑ a ∈ S, y a / (∑ e ∈ S, y e) *
      plMean y (S.erase a) (fun t => F (a :: t)) := by
  classical
  unfold plMean
  rw [orders_split h, sum_image, sum_sigma]
  · apply sum_congr rfl
    intro a ha
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    simp only [orderWeight, List.toFinset_cons, (mem_orders.mp ht).2, insert_erase ha, mul_assoc]
  · rintro ⟨a,t⟩ _ ⟨b,u⟩ _ he
    cases he
    rfl

theorem orderWeight_pos {y : P → ℝ} {π : List P} (h : ∀ a ∈ π, 0 < y a) :
    0 < orderWeight y π := by
  induction π with
  | nil => exact zero_lt_one
  | cons a t ih =>
    apply mul_pos (div_pos (h a List.mem_cons_self) _) (ih (fun b hb => h b (.tail a hb)))
    exact sum_pos (fun b hb => h b (List.mem_toFinset.mp hb))
      ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩

theorem plMean_const {y : P → ℝ} {S : Finset P} (hy : ∀ a ∈ S, 0 < y a) (c : ℝ) :
    plMean y S (fun _ => c) = c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    rw [plMean_step y hs]
    have hsum : 0 < ∑ a ∈ S, y a := sum_pos hy hs
    calc
      _ = ∑ a ∈ S, y a / (∑ e ∈ S, y e) * c := sum_congr rfl fun a ha => by
        rw [ih (S.erase a) (erase_ssubset ha) (fun b hb => hy b (mem_of_mem_erase hb))]
      _ = c := by rw [← sum_mul, ← Finset.sum_div, div_self hsum.ne', one_mul]

theorem pl_normalized {y : P → ℝ} {S : Finset P} (hy : ∀ a ∈ S, 0 < y a) :
    ∑ π ∈ orders S, orderWeight y π = 1 := by simpa [plMean] using plMean_const hy 1

private theorem weighted_stop {S A : Finset P} {y t : P → ℝ} {c : ℝ} (h : A ⊆ S)
    (hs : (∑ e ∈ S, y e) ≠ 0) (ht : (∑ e ∈ A, y e * t e) = (∑ e ∈ A, y e) * c) :
    (∑ e ∈ S, y e / (∑ i ∈ S, y i) * (if e ∈ A then t e else c)) = c := by
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_eq_iff hs, ← sum_sdiff h]
  have h1 : (∑ e ∈ S \ A, y e * (if e ∈ A then t e else c)) = (∑ e ∈ S \ A, y e) * c := by
    rw [sum_mul]
    apply sum_congr rfl
    intro e he
    simp [(mem_sdiff.mp he).2]
  have h2 : (∑ e ∈ A, y e * (if e ∈ A then t e else c)) = (∑ e ∈ A, y e) * c := by
    convert ht using 1
    exact sum_congr rfl (fun e he => by simp [he])
  rw [h1, h2, ← add_mul, sum_sdiff h, mul_comm]

@[simp] theorem firstIn_cons (a : P) (t : List P) (A : Finset P) (g : P) :
    firstIn (a :: t) A g ↔ if a ∈ A then a = g else firstIn t A g := by
  by_cases h : a ∈ A <;> simp [firstIn, h]

/-- Restricting the race to a subfamily preserves its proportional first choice. -/
theorem pl_first {y : P → ℝ} {S A : Finset P} {g : P} (hy : ∀ a ∈ S, 0 < y a)
    (hAS : A ⊆ S) (hg : g ∈ A) :
    plProb y S (fun π => firstIn π A g) = y g / (∑ i ∈ A, y i) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hS : S.Nonempty := ⟨g, hAS hg⟩
    have hA : 0 < ∑ i ∈ A, y i := sum_pos (fun i hi => hy i (hAS hi)) ⟨g,hg⟩
    rw [plProb, plMean_step y hS]
    trans ∑ e ∈ S, y e / (∑ i ∈ S, y i) * (if e ∈ A then
      (if e = g then (1 : ℝ) else 0) else y g / (∑ i ∈ A, y i))
    · apply sum_congr rfl
      intro e he
      congr 1
      have hp := fun a (ha : a ∈ S.erase e) => hy a (mem_of_mem_erase ha)
      by_cases h : e ∈ A
      · simp only [firstIn_cons, h, ite_true]
        exact plMean_const hp _
      · simp only [firstIn_cons, h, ite_false]
        exact ih _ (erase_ssubset he) hp (fun i hi => mem_erase.mpr ⟨fun eq => h (eq ▸ hi), hAS hi⟩)
    · apply weighted_stop hAS (sum_pos hy hS).ne'
      simp [mul_ite, hg]
      field_simp

/-- The two first occurrences use the same order. Since g lies outside H,
the first occurrence from H is subsequent to g. -/
def twoStage (π : List P) (A H : Finset P) (g f : P) :=
  firstIn π A g ∧ firstIn π H f

theorem pl_twoStage {y : P → ℝ} {S A H : Finset P} {g f : P} (hy : ∀ a ∈ S, 0 < y a)
    (hAS : A ⊆ S) (hHA : H ⊆ A) (hg : g ∈ A \ H) (hf : f ∈ H) :
    plProb y S (fun π => twoStage π A H g f) =
      y g / (∑ i ∈ A, y i) * (y f / (∑ i ∈ H, y i)) := by
  classical
  obtain ⟨hgA,hgH⟩ := mem_sdiff.mp hg
  let q := y f / (∑ i ∈ H, y i)
  let p := y g / (∑ i ∈ A, y i) * q
  change _ = p
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hS : S.Nonempty := ⟨g, hAS hgA⟩
    have hA : 0 < ∑ i ∈ A, y i := sum_pos (fun i hi => hy i (hAS hi)) ⟨g,hgA⟩
    rw [plProb, plMean_step y hS]
    trans ∑ e ∈ S, y e / (∑ i ∈ S, y i) * (if e ∈ A then
      (if e = g then q else 0) else p)
    · apply sum_congr rfl
      intro e he
      congr 1
      have hp := fun a (ha : a ∈ S.erase e) => hy a (mem_of_mem_erase ha)
      by_cases h : e ∈ A
      · by_cases heq : e = g
        · subst e
          simp only [twoStage, firstIn_cons, hgA, hgH, ite_false, ite_true, true_and]
          exact pl_first hp (fun i hi => mem_erase.mpr ⟨fun eq => hgH (eq ▸ hi), hAS (hHA hi)⟩) hf
        · simp only [twoStage, firstIn_cons, h, heq, ite_true, ite_false, false_and]
          exact plMean_const hp 0
      · have heH : e ∉ H := fun h' => h (hHA h')
        simp only [twoStage, firstIn_cons, h, heH, ite_false]
        trans plProb y (S.erase e) (fun π => twoStage π A H g f)
        · unfold plProb
          apply congrArg (plMean y (S.erase e))
          funext π
          by_cases both : firstIn π A g ∧ firstIn π H f <;> simp [twoStage, both]
        · exact ih _ (erase_ssubset he) hp
            (fun i hi => mem_erase.mpr ⟨fun eq => h (eq ▸ hi), hAS hi⟩)
    · apply weighted_stop hAS (sum_pos hy hS).ne'
      simp only [mul_ite, mul_zero, sum_ite_eq', hgA, ite_true]
      unfold p
      field_simp

end
end MWISTMLST.MLST
