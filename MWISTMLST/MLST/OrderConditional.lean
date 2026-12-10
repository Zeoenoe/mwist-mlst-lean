module

public import MWISTMLST.MLST.OrderLaw
import Mathlib.Tactic

/-! # Lemma 9. Conditioning the finite race and choosing a deterministic order -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {P : Type*} [DecidableEq P]

theorem firstIn_union {π : List P} {A B : Finset P} {g : P} (ha : g ∈ A) (hb : g ∈ B) :
    firstIn π (A ∪ B) g ↔ firstIn π A g ∧ firstIn π B g := by
  induction π with
  | nil => simp [firstIn]
  | cons e t ih =>
    by_cases h : e = g
    · subst e; simp [ha,hb]
    · by_cases ea : e ∈ A <;> by_cases eb : e ∈ B <;> simp [h,ea,eb,ih]

/-- Both selected witnesses must have the same first and second pieces. -/
theorem twoStage_inter {A B H J : Finset P} {g f : P} (ga : g ∈ A) (gb : g ∈ B)
    (fh : f ∈ H) (fj : f ∈ J) (π : List P) :
    twoStage π A H g f ∧ twoStage π B J g f ↔ twoStage π (A ∪ B) (H ∪ J) g f := by
  simp only [twoStage, firstIn_union ga gb, firstIn_union fh fj]
  tauto

/-- Probability of the displayed prefix when all remaining labels are in R. -/
def prefixWeight (y : P → ℝ) (R : Finset P) : List P → ℝ
  | [] => 1
  | a :: t => y a / (∑ i ∈ (a::t).toFinset ∪ R, y i) * prefixWeight y R t

/-- Factoring the joint probability of a prefix and an event gives the law
of the remaining order used in Table 1. -/
theorem pl_prefix_factor (y : P → ℝ) (R : Finset P) (σ : List P)
    (hd : σ.Nodup) (hdis : Disjoint σ.toFinset R) (E : List P → Prop) :
    plProb y (σ.toFinset ∪ R) (fun π => σ <+: π ∧ E π) =
      prefixWeight y R σ * plProb y R (fun t => E (σ ++ t)) := by
  classical
  induction σ generalizing E with
  | nil => simp [plProb, prefixWeight]
  | cons a t ih =>
    have hat := (List.nodup_cons.mp hd).1
    have haR : a ∉ R := fun h => disjoint_left.mp hdis (by simp) h
    let S := (a::t).toFinset ∪ R
    have haS : a ∈ S := by simp [S]
    have he : S.erase a = t.toFinset ∪ R := by
      simp [S, Finset.insert_union, hat, haR]
    change plProb y S _ = _
    rw [plProb, plMean_step y ⟨a, haS⟩, sum_eq_single a]
    · rw [he]
      simp only [List.cons_prefix_cons, true_and, List.cons_append]
      rw [prefixWeight, mul_assoc]
      apply congrArg (y a / (∑ i ∈ S, y i) * ·)
      have hi := ih (List.nodup_cons.mp hd).2
        (hdis.mono_left (by simp)) (fun π => E (a :: π))
      rw [← hi]
      unfold plProb
      apply congrArg (plMean y (t.toFinset ∪ R))
      funext π
      by_cases hb : t <+: π ∧ E (a :: π) <;> simp [hb]
    · intro b _ hba
      simp [List.cons_prefix_cons, Ne.symm hba, plMean]
    · exact fun h => (h haS).elim

theorem prefixWeight_pos {y : P → ℝ} (R : Finset P) (σ : List P)
    (hy : ∀ e ∈ σ.toFinset ∪ R, 0 < y e) : 0 < prefixWeight y R σ := by
  induction σ with
  | nil => exact zero_lt_one
  | cons a t ih =>
    have ha : a ∈ (a :: t).toFinset ∪ R := by simp
    exact mul_pos (div_pos (hy a ha) (sum_pos hy ⟨a,ha⟩))
      (ih (fun e he => hy e (by simpa [List.toFinset_cons,insert_union,or_assoc] using
        (Or.inr he : e = a ∨ e ∈ t.toFinset ∪ R))))

/-- Conditioning as a quotient of two probabilities on the original permutation
space agrees with restarting the race on exactly the remaining labels. -/
theorem pl_conditional_event {y : P → ℝ} (R : Finset P) (σ : List P) (hd : σ.Nodup)
    (hdis : Disjoint σ.toFinset R) (hy : ∀ e ∈ σ.toFinset ∪ R, 0 < y e) (E : List P → Prop) :
    plProb y (σ.toFinset ∪ R) (fun π => σ <+: π ∧ E π) /
      plProb y (σ.toFinset ∪ R) (fun π => σ <+: π) = plProb y R (fun t => E (σ ++ t)) := by
  classical
  have hyR : ∀ e ∈ R, 0 < y e := fun e he => hy e (mem_union_right _ he)
  have hσ := pl_prefix_factor y R σ hd hdis (fun _ => True)
  simp only [and_true] at hσ
  have h1 : plProb y R (fun _ => True) = 1 := by
    simp [plProb,plMean_const hyR]
  rw [h1, mul_one] at hσ
  rw [pl_prefix_factor y R σ hd hdis, hσ]
  field_simp [(prefixWeight_pos R σ hy).ne']

theorem plProb_congr (y : P → ℝ) (S : Finset P) {E H : List P → Prop}
    (h : ∀ t, E t ↔ H t) : plProb y S E = plProb y S H :=
  congrArg (plProb y S) (funext fun t => propext (h t))

private theorem untouched_subset {σ : List P} {A R : Finset P}
    (hAR : A ⊆ σ.toFinset ∪ R) (hσ : σ.find? (fun e => decide (e ∈ A)) = none) : A ⊆ R := by
  intro e he
  refine (mem_union.mp (hAR he)).resolve_left ?_
  intro hm
  have h := List.find?_eq_none.mp hσ e (List.mem_toFinset.mp hm)
  simp [he] at h

/-- Table 1 for a single first occurrence; also used for root marks. -/
theorem pl_prefix_first {y : P → ℝ} {R A : Finset P} {g : P} (σ : List P)
    (hy : ∀ e ∈ R, 0 < y e) (hAR : A ⊆ σ.toFinset ∪ R) (hg : g ∈ A) :
    plProb y R (fun t => firstIn (σ ++ t) A g) =
      match σ.find? (fun e => decide (e ∈ A)) with
      | none => y g / (∑ e ∈ A, y e)
      | some a => if a = g then 1 else 0 := by
  classical
  cases h : σ.find? (fun e => decide (e ∈ A)) with
  | none =>
    rw [← pl_first hy (untouched_subset hAR h) hg]
    exact plProb_congr _ _ (fun t => by simp [firstIn, List.find?_append, h])
  | some a => simp [plProb, firstIn, List.find?_append, h, plMean_const hy]

/-- Table 1, all three prefix cases for the two-stage witness event. -/
theorem pl_prefix_twoStage {y : P → ℝ} {R A H : Finset P} {g f : P} (σ : List P)
    (hy : ∀ e ∈ R, 0 < y e) (hAR : A ⊆ σ.toFinset ∪ R) (hHA : H ⊆ A)
    (hg : g ∈ A \ H) (hf : f ∈ H) :
    plProb y R (fun t => twoStage (σ ++ t) A H g f) =
      match σ.find? (fun e => decide (e ∈ A)), σ.find? (fun e => decide (e ∈ H)) with
      | none, _ => y g / (∑ e ∈ A, y e) * (y f / (∑ e ∈ H, y e))
      | some a, none => if a = g then y f / (∑ e ∈ H, y e) else 0
      | some a, some b => if a = g ∧ b = f then 1 else 0 := by
  classical
  cases ha : σ.find? (fun e => decide (e ∈ A)) with
  | none =>
    have hh : σ.find? (fun e => decide (e ∈ H)) = none := by
      apply List.find?_eq_none.mpr
      intro e he
      have h := List.find?_eq_none.mp ha e he
      simpa using (fun h' => h (by simp [hHA h']) : e ∉ H)
    rw [← pl_twoStage hy (untouched_subset hAR ha) hHA hg hf]
    exact plProb_congr _ _ (fun t => by simp [twoStage, firstIn, List.find?_append, ha, hh])
  | some a =>
    cases hh : σ.find? (fun e => decide (e ∈ H)) with
    | none =>
      by_cases hag : a = g
      · simp only [hag, ite_true]
        rw [← pl_first hy (untouched_subset (hHA.trans hAR) hh) hf]
        apply plProb_congr
        intro t
        simp [twoStage, firstIn, List.find?_append, ha, hh, hag]
      · simp [plProb, twoStage, firstIn, List.find?_append, ha, hh, hag, plMean_const hy]
    | some b => simp [plProb, twoStage, firstIn, List.find?_append, ha, hh, plMean_const hy]

def bestNext (y : P → ℝ) (S : Finset P) (F : List P → ℝ) (hs : S.Nonempty) : P :=
  Classical.choose (S.exists_max_image (fun a => plMean y (S.erase a) (fun t => F (a :: t))) hs)

def greedySteps (y : P → ℝ) : ℕ → Finset P → (List P → ℝ) → List P
  | 0, _, _ => []
  | n+1, S, F =>
    if hs : S.Nonempty then
      let a := bestNext y S F hs
      a :: greedySteps y n (S.erase a) (fun t => F (a :: t))
    else []

/-- Algorithm 4, prefix extension maximizing the exact conditional mean. -/
def mlstGreedyOrder (y : P → ℝ) (S : Finset P) (F : List P → ℝ) : List P :=
  greedySteps y S.card S F

theorem mlstGreedyOrder_spec {y : P → ℝ} {S : Finset P} (hy : ∀ a ∈ S, 0 < y a)
    (F : List P → ℝ) :
    (mlstGreedyOrder y S F).Nodup ∧ (mlstGreedyOrder y S F).toFinset = S ∧
      plMean y S F ≤ F (mlstGreedyOrder y S F) := by
  classical
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [mlstGreedyOrder, greedySteps]
    let a := bestNext y S F hs
    obtain ⟨ha, hmax⟩ := Classical.choose_spec
      (S.exists_max_image (fun e => plMean y (S.erase e) (fun t => F (e :: t))) hs)
    change a ∈ S at ha
    change ∀ e ∈ S, _ ≤ plMean y (S.erase a) (fun t => F (a :: t)) at hmax
    have hrecur : mlstGreedyOrder y S F =
        a :: mlstGreedyOrder y (S.erase a) (fun t => F (a :: t)) := by
      unfold mlstGreedyOrder
      have hsize : S.card = (S.erase a).card + 1 := by
        rw [card_erase_of_mem ha]
        have := card_pos.mpr hs
        omega
      conv_lhs => rw [hsize]
      simp [greedySteps, hs, a]
    rw [hrecur]
    obtain ⟨hd, he, hval⟩ := ih (S.erase a) (erase_ssubset ha)
      (fun e h => hy e (mem_of_mem_erase h)) (fun t => F (a :: t))
    refine ⟨List.nodup_cons.mpr ⟨?_,hd⟩, ?_, le_trans ?_ hval⟩
    · simp [← List.mem_toFinset, he]
    · simp [he, insert_erase ha]
    · rw [plMean_step y hs]
      let c := plMean y (S.erase a) (fun t => F (a :: t))
      have pos := sum_pos hy hs
      calc
        _ ≤ ∑ e ∈ S, y e / (∑ i ∈ S, y i) * c :=
          sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (hmax e he) (div_pos (hy e he) pos).le)
        _ = c := by rw [← sum_mul, ← Finset.sum_div, div_self pos.ne', one_mul]

end
end MWISTMLST.MLST
