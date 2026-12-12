module

public import MWISTMLST.Upgrade.HarmonicTree
public import MWISTMLST.Upgrade.TwoClaims
public import MWISTMLST.Upgrade.OrdinaryScores
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset
noncomputable section
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

theorem mean_mono {w : I → ℝ} {S : Finset I} (pos : ∀ i ∈ S, 0 < w i)
    {f g : List I → ℝ} (h : ∀ l, f l ≤ g l) : mean w S f ≤ mean w S g := by
  induction S using Finset.strongInductionOn generalizing f g with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · rw [mean,mean]; simp [h]
    rw [step w ne,step w ne]
    apply div_le_div_of_nonneg_right _ (sum_pos pos ne).le
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih _ (erase_ssubset hi)
      (fun k hk => pos k (mem_of_mem_erase hk)) (fun l => h (i::l))) (pos i hi).le

def firstIn (A : Finset I) : List I → Option I
  | [] => none
  | i::l => if i ∈ A then some i else firstIn A l

theorem first_gate (A : Finset I) (i : I) (l : List I) :
    gate A i (fun _ => 1) l = if firstIn A l = some i then 1 else 0 := by
  induction l with
  | nil => simp [firstIn,gate]
  | cons j l ih =>
    by_cases hj : j ∈ A
    · by_cases h : i = j
      · subst i; simp [firstIn,gate,hj]
      · simp [firstIn,gate,hj,Ne.symm h]
    · simp [firstIn,gate,hj,ih]

theorem first_won (C : J → Finset I) (f : I) (j : J) (l : List I) :
    won C f j l = true ↔ firstIn (C j) l = some f := by
  induction l with
  | nil => simp [won,firstIn]
  | cons i l ih => by_cases h : i ∈ C j <;> simp [won,firstIn,h,ih]

theorem first_restrict {A B : Finset I} {f : I} {l : List I}
    (h : firstIn A l = some f) (sub : B ⊆ A) (hf : f ∈ B) :
    firstIn B l = some f := by
  induction l with
  | nil => simp [firstIn] at h
  | cons i l ih =>
    by_cases hi : i ∈ A
    · have e : i = f := by simpa [firstIn,hi] using h
      subst i; simp [firstIn,hf]
    · have ni : i ∉ B := fun x => hi (sub x)
      simp [firstIn,hi] at h
      simp [firstIn,ni,ih h]

theorem chain_gate {D A H : Finset I} {g f : I} (gd : g ∈ D) (ga : g ∈ A) (gh : g ∉ H)
    (l : List I) :
    gate (D ∪ A ∪ H) g (gate H f (fun _ => 1)) l = 0 ∨
      (gate (D ∪ A ∪ H) g (gate H f (fun _ => 1)) l = 1 ∧
        firstIn D l = some g ∧ firstIn A l = some g ∧ firstIn H l = some f) := by
  induction l with
  | nil => simp [gate]
  | cons i l ih =>
    by_cases h : i ∈ D ∪ A ∪ H
    · by_cases eq : i = g
      · subst i
        by_cases b : firstIn H l = some f <;>
          simp [gate,h,gd,ga,gh,firstIn,first_gate,b]
      · left; rw [gate,if_pos h,if_neg eq]
    · have no : i ∉ D ∧ i ∉ A ∧ i ∉ H := by simpa [not_or,and_assoc] using h
      rw [gate,if_neg h]
      simpa only [firstIn,if_neg no.1,if_neg no.2.1,if_neg no.2.2] using ih

/-- Reserve one child for the first active piece if it wins. If it loses
all children, each other winner reserves a child. All remaining children
are counted as branching. -/
def joint (D : Finset I) (m : I → ℕ) (l : List I) (f : I) : ℕ :=
  if ∃ g ∈ D, firstIn D l = some g ∧ 0 < m g ∧ g ≠ f then m f else m f - 1

theorem joint_low (D : Finset I) (m : I → ℕ) (l : List I) (f : I) :
    m f - 1 ≤ joint D m l f := by unfold joint; split <;> omega

theorem joint_sum (D : Finset I) (m : I → ℕ) (l : List I) :
    (∑ f ∈ D, joint D m l f) ≤ (∑ f ∈ D, m f) - 1 := by
  classical
  by_cases h : ∃ g ∈ D, firstIn D l = some g ∧ 0 < m g
  · obtain ⟨g,hg,fg,mg⟩ := h
    have row (f : I) : joint D m l f + (if f = g then 1 else 0) = m f := by
      by_cases e : f = g
      · subst f; simp [joint,fg]; omega
      · rw [joint,if_pos ⟨g,hg,fg,mg,Ne.symm e⟩,if_neg e,add_zero]
    have eq := sum_congr (s₁ := D) rfl (fun f _ => row f)
    simp [sum_add_distrib,hg] at eq
    rw [← eq,Nat.add_sub_cancel]
  · have eq (f) : joint D m l f = m f-1 :=
      if_neg (fun ⟨g,hg,fg,mg,_⟩ => h ⟨g,hg,fg,mg⟩)
    simp_rw [eq]
    clear h eq
    induction D using Finset.induction_on with
    | empty => simp
    | insert i D hi ih => simp only [sum_insert hi]; omega

/-- Individual witness bonuses cannot be counted twice: all successes
must use the unique first active piece, and none has second member g. -/
theorem twoPay_le_joint (D A B : Finset I) (J' : I → Finset I) (f : I) (l : List I)
    (m : I → ℕ) (fa : f ∈ A) (fb : f ∈ B)
    (both : firstIn A l = some f → firstIn B l = some f → 2 ≤ m f)
    (one : firstIn A l = some f ∨ firstIn B l = some f → 0 < m f)
    (wit : ∀ g ∈ D, g ∈ J' g ∧ (firstIn (J' g) l = some g → 0 < m g)) :
    twoPay D A B J' f l ≤ (joint D m l f : ℝ) := by
  classical
  let X := D \ (A ∩ B)
  let H := fun g => if g ∈ A then B else A
  let cross := fun g => gate (D ∪ J' g ∪ H g) g (gate (H g) f (fun _ => 1)) l
  have inside : gate (A ∪ B) f (fun _ => 1) l ≤ ((m f - 1 : ℕ) : ℝ) := by
    rw [first_gate]
    split
    next hit =>
      have h := both (first_restrict hit subset_union_left fa) (first_restrict hit subset_union_right fb)
      exact_mod_cast (show 1 ≤ m f-1 by omega)
    · positivity
  change _ + ∑ g ∈ X, cross g ≤ _
  by_cases h : ∃ g ∈ X, cross g ≠ 0
  · obtain ⟨g,hg,good⟩ := h
    have event (i) (hi : i ∈ X) (ne : cross i ≠ 0) :
        cross i = 1 ∧ firstIn D l = some i ∧ 0 < m i ∧ 0 < m f := by
      have ⟨hD,miss⟩ := mem_sdiff.mp hi
      have n : i ∉ H i := by
        by_cases h : i ∈ A
        · simpa [H,h] using (show i ∉ B from fun hb => miss (mem_inter.mpr ⟨h,hb⟩))
        · simp [H,h]
      obtain ⟨e,p,q,t⟩ := (chain_gate (f := f) hD (wit i hD).1 n l).resolve_left ne
      refine ⟨e,p,(wit i hD).2 q,one ?_⟩
      by_cases b : i ∈ A
      · exact Or.inr (by simpa [H,b] using t)
      · exact Or.inl (by simpa [H,b] using t)
    obtain ⟨val,fg,mg,mf⟩ := event g hg good
    have ge : g ≠ f := by
      rintro rfl; exact (mem_sdiff.mp hg).2 (mem_inter.mpr ⟨fa,fb⟩)
    have sum : (∑ i ∈ X, cross i) = 1 := by
      rw [sum_eq_single_of_mem g hg _]; exact val
      intro i hi ne; by_contra bad
      exact ne (Option.some.inj ((event _ hi bad).2.1.symm.trans fg))
    rw [sum,joint,if_pos ⟨g,(mem_sdiff.mp hg).1,fg,mg,ge⟩]
    rw [Nat.cast_sub mf,Nat.cast_one] at inside
    linarith
  · push Not at h
    rw [sum_eq_zero h,add_zero]
    exact inside.trans (Nat.cast_le.mpr (joint_low ..))

end
end MWISTMLST.Upgrade.Leaf.PieceRace
