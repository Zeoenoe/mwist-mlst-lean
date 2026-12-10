module

public import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset
variable {I : Type*} [DecidableEq I]
noncomputable section

/-- The finite weighted-without-replacement law, applied to a payoff on
complete orders. Zero-mass pieces are discarded before calling this function. -/
def mean (w : I → ℝ) (S : Finset I) (f : List I → ℝ) : ℝ :=
  if S = ∅ then f [] else
    (∑ i ∈ S, if h : i ∈ S then w i * mean w (S.erase i) (fun l => f (i::l)) else 0) /
    (∑ i ∈ S, w i)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem h

theorem step (w : I → ℝ) {S : Finset I} (ne : S.Nonempty) (f : List I → ℝ) :
    mean w S f = (∑ i ∈ S, w i * mean w (S.erase i) (fun l => f (i::l))) /
      (∑ i ∈ S, w i) := by
  rw [mean,ite_eq_right_iff.mpr (fun h => (ne.ne_empty h).elim)]
  congr 1
  exact sum_congr rfl fun i hi => dif_pos hi

private theorem denom {w : I → ℝ} {S : Finset I}
    (pos : ∀ i ∈ S, 0 < w i) (ne : S.Nonempty) : 0 < ∑ i ∈ S, w i :=
  Finset.sum_pos pos ne

theorem mean_const (w : I → ℝ) (S : Finset I) (pos : ∀ i ∈ S, 0 < w i) (a : ℝ) :
    mean w S (fun _ => a) = a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · rw [mean]; simp
    rw [step w ne]
    apply (div_eq_iff (denom pos ne).ne').mpr
    rw [mul_comm a, sum_mul]
    exact sum_congr rfl fun i hi => congrArg (w i * ·)
      (ih _ (erase_ssubset hi) (fun j hj => pos _ (mem_of_mem_erase hj)))

theorem mean_add (w : I → ℝ) (S : Finset I) (f g : List I → ℝ) :
    mean w S (fun l => f l + g l) = mean w S f + mean w S g := by
  induction S using Finset.strongInductionOn generalizing f g with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp [mean]
    simp only [step w ne,← add_div,← sum_add_distrib,← mul_add]
    congr 1
    exact sum_congr rfl fun i hi => congrArg (w i * ·)
      (ih _ (erase_ssubset hi) (fun l => f (i::l)) (fun l => g (i::l)))

/-- The finite law is supported on permutations and some actual order
attains its mean. This statement does not enumerate trees or assume that
an order attaining a particular score is supplied. -/
theorem exists_order (w : I → ℝ) (S : Finset I) (pos : ∀ i ∈ S, 0 < w i)
    (f : List I → ℝ) : ∃ l, l.Nodup ∧ l.toFinset = S ∧ mean w S f ≤ f l := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨[],by simp,by simp,by simp [mean]⟩
    let score := fun i => mean w (S.erase i) (fun l => f (i::l))
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image score ne
    obtain ⟨l,hn,hs,hscore⟩ := ih _ (erase_ssubset hi)
      (fun j hj => pos _ (mem_of_mem_erase hj)) (fun l => f (i::l))
    refine ⟨i::l,List.nodup_cons.mpr ⟨?_,hn⟩,by simp [hs,hi],?_⟩
    · intro h; have h' : i ∈ l.toFinset := by simpa using h
      rw [hs] at h'; exact notMem_erase _ _ h'
    · apply le_trans _ hscore
      rw [step w ne]
      apply (div_le_iff₀ (denom pos ne)).mpr
      rw [mul_comm, sum_mul]
      exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hmax _ hj) (pos _ hj).le)

/-- First member of A must be g; only then evaluate the suffix payoff. -/
def gate (A : Finset I) (g : I) (tail : List I → ℝ) : List I → ℝ
  | [] => 0
  | i::l => if i ∈ A then if i = g then tail l else 0 else gate A g tail l

private theorem gate_cons {A : Finset I} {i g : I} (tail : List I → ℝ) :
    (fun l => gate A g tail (i::l)) =
      if i ∈ A then (if i = g then tail else fun _ => 0) else gate A g tail := by
  funext l
  by_cases eq : i = g
  · subst i; by_cases h : g ∈ A <;> simp [gate,h]
  · by_cases h : i ∈ A <;> simp [gate,h,eq]

/-- Ignore draws outside A. The continuation need only have constant mean
on the possible remaining sets, not be independent of the first draw. -/
theorem gate_mean (w : I → ℝ) (S A : Finset I) {g : I} (hg : g ∈ A)
    (sub : A ⊆ S) (pos : ∀ i ∈ S, 0 < w i) (tail : List I → ℝ) (b : ℝ)
    (after : ∀ R, A.erase g ⊆ R → R ⊆ S.erase g → mean w R tail = b) :
    mean w S (gate A g tail) = w g * b / ∑ i ∈ A, w i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let a := ∑ i ∈ A, w i
    let ans := w g * b / a
    have ha := denom (fun i hi => pos i (sub hi)) (show A.Nonempty from ⟨g,hg⟩)
    have ne : S.Nonempty := ⟨g,sub hg⟩
    rw [step w ne]
    apply (div_eq_iff (denom pos ne).ne').mpr
    change _ = ans * _
    have single (i) (hi : i ∈ S) :
        w i * mean w (S.erase i) (fun l => gate A g tail (i::l)) =
          (if i ∈ A then (if i = g then w g * b else 0) else w i * ans) := by
      rw [gate_cons]
      by_cases mem : i ∈ A
      · by_cases eq : i = g
        · subst i
          simp [hg,after _ (erase_subset_erase _ sub) Subset.rfl]
        · simp [mem,eq,mean_const w _ (fun j hj => pos j (mem_of_mem_erase hj))]
      · have sub' : A ⊆ S.erase i := fun j hj => mem_erase.mpr
          ⟨fun eq => mem (eq ▸ hj),sub hj⟩
        have rec' := ih _ (erase_ssubset hi) sub' (fun j hj => pos _ (mem_of_mem_erase hj))
          (fun R h1 h2 => after _ h1 (h2.trans (erase_subset_erase _ (erase_subset _ _))))
        simp [mem,rec',ans,a]
    rw [sum_congr rfl single,← sum_sdiff sub (f := w)]
    rw [← sum_sdiff sub (f := fun i => if i ∈ A then
      (if i = g then w g*b else 0) else w i*ans)]
    have outside : (∑ i ∈ S \ A, if i ∈ A then
        (if i = g then w g*b else 0) else w i*ans) = (∑ i ∈ S \ A, w i)*ans := by
      rw [sum_mul]; exact sum_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
    have inside : (∑ i ∈ A, if i ∈ A then (if i = g then w g*b else 0) else w i*ans)
        = w g*b := by
      rw [sum_congr rfl (fun i hi => if_pos hi)]
      simp [hg]
    rw [outside,inside,mul_add,mul_comm ans,show ans * (∑ i ∈ A,w i) = w g*b from
      div_mul_cancel₀ _ ha.ne']

theorem first_probability (w : I → ℝ) (S A : Finset I) {f : I} (hf : f ∈ A)
    (sub : A ⊆ S) (pos : ∀ i ∈ S, 0 < w i) :
    mean w S (gate A f (fun _ => 1)) = w f / ∑ i ∈ A, w i := by
  simpa using gate_mean w S A hf sub pos _ 1 (fun R _ hr =>
    mean_const w R (fun j hj => pos _ (mem_of_mem_erase (hr hj))) 1)

theorem two_stage (w : I → ℝ) (S A H : Finset I) {g f : I} (hg : g ∈ A)
    (ng : g ∉ H) (hf : f ∈ H) (hs : H ⊆ A) (sub : A ⊆ S) (pos : ∀ i ∈ S, 0 < w i) :
    mean w S (gate A g (gate H f (fun _ => 1))) =
      (w g / ∑ i ∈ A, w i) * (w f / ∑ i ∈ H, w i) := by
  rw [gate_mean w S A hg sub pos _ (w f / ∑ i ∈ H,w i)]
  · ring
  · intro R ha hr
    exact first_probability w R H hf (fun j hj => ha (mem_erase.mpr
      ⟨fun eq => ng (eq ▸ hj),hs hj⟩)) (fun i hi => pos _ (mem_of_mem_erase (hr hi)))

end
end MWISTMLST.Upgrade.Leaf.PieceRace
