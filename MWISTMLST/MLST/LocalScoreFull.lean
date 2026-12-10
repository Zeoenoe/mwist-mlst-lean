module

public import MWISTMLST.MLST.LocalScoreBasic
public import MWISTMLST.MLST.PrefixScore
public import MWISTMLST.MLST.OrderPMF
import Mathlib.Tactic

/-! # Witness maximization and the full-child score identity (Section 7) -/

@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

theorem plProb_nonneg {X : Type*} [DecidableEq X] {w : X → ℝ} {A : Finset X}
    (h : ∀ i ∈ A, 0 < w i) (E : List X → Prop) : 0 ≤ plProb w A E := by
  classical
  exact sum_nonneg fun _ ht => mul_nonneg (orderWeight_nonneg_on h ht) (by split <;> norm_num)

theorem le_choiceValue {A : Type*} {s : Finset A} {x : A} (hx : x ∈ s) (w : A → ℝ) :
    w x ≤ choiceValue s w := by
  have h : s.Nonempty := ⟨x,hx⟩
  simp only [choiceValue,maximizingChoice,dite_eq_left h,Option.map_some,Option.getD_some]
  exact (s.exists_max_image w h).choose_spec.2 x hx

theorem choiceValue_nonneg {A : Type*} {s : Finset A} {w : A → ℝ} (h : ∀ x ∈ s, 0 ≤ w x) :
    0 ≤ choiceValue s w := by
  by_cases hs : s.Nonempty
  · obtain ⟨x,hx⟩ := hs
    exact (h x hx).trans (le_choiceValue hx w)
  · simp [choiceValue,maximizingChoice,hs]

theorem choiceValue_mono {A : Type*} {s t : Finset A} {w : A → ℝ}
    (h : s ⊆ t) (hw : ∀ i ∈ t, 0 ≤ w i) : choiceValue s w ≤ choiceValue t w := by
  by_cases hs : s.Nonempty
  · simp only [choiceValue,maximizingChoice,dite_eq_left hs,Option.map_some,Option.getD_some]
    exact le_choiceValue (h (s.exists_max_image w hs).choose_spec.1) w
  · simpa [choiceValue,maximizingChoice,hs] using choiceValue_nonneg hw

section
omit [Fintype V]
theorem witnessValue_nonneg {y : P → ℝ} {S : Finset P} (hy : ∀ g ∈ S, 0 < y g)
    (v : V) (g f : P) (J : Finset V) : 0 ≤ witnessValue y S v g f J := by
  unfold witnessValue
  split
  · rfl
  · exact choiceValue_nonneg (fun _ _ => plProb_nonneg hy _)

theorem crossScore_mono {y : P → ℝ} {S : Finset P} (hy : ∀ g ∈ S, 0 < y g)
    {v : V} {f : P} (hf : f ∈ S) {J K : Finset V} (hJK : J ⊆ K) :
    crossScore y S v f J ≤ crossScore y S v f K := by
  apply div_le_div_of_nonneg_right _ (hy f hf).le
  apply sum_le_sum
  intro g _
  simp only [witnessValue]
  split
  · rfl
  · apply choiceValue_mono (fun _ hc => mem_filter.mpr
        ⟨(mem_filter.mp hc).1,(mem_filter.mp hc).2.trans hJK⟩)
    exact fun _ _ => plProb_nonneg hy _

theorem normalizedScore_nonneg {y : P → ℝ} {S : Finset P} (hy : ∀ g ∈ S, 0 < y g)
    (v : V) {f : P} (hf : f ∈ S) (J : Finset V) : 0 ≤ normalizedScore y S v f J := by
  apply add_nonneg
  · apply div_nonneg _ (hy f hf).le
    exact sum_nonneg fun _ hπ => mul_nonneg (orderWeight_nonneg_on hy hπ) (Nat.cast_nonneg _)
  · exact div_nonneg (sum_nonneg (fun g _ => witnessValue_nonneg hy v g f J)) (hy f hf).le

theorem restrictedChoices_full (v : V) (g f : P) :
    restrictedChoices v g f (f.children v) = witnessChoices v g f := by
  apply filter_eq_self.mpr
  intro c hc
  have h := (mem_filter.mp (mem_product.mp hc).2).1
  exact (mem_powerset.mp h).trans sdiff_subset

private theorem witnessValue_full (y : P → ℝ) (S : Finset P) (v : V) (g f : P) :
    witnessValue y S v g f (f.children v) =
      if g = f then 0 else
        ((bestWitness y S v g f).map (fun c => plProb y S (witnessUnion S v g f c))).getD 0 := by
  rw [witnessValue,restrictedChoices_full]
  rfl
end

/-- Summing normalized contributions on the original child sets recovers
exactly the expected local score of Lemma 7. -/
theorem normalizedScore_full {y : P → ℝ} {S : Finset P} (hy : ∀ g ∈ S, 0 < y g) {v : V}
    (h0 : 0 < activeMass y v) (h1 : activeMass y v < 1) :
    (∑ f ∈ activePieces S v, y f * normalizedScore y S v f (f.children v)) =
      plMean y S (localScore y S v) := by
  classical
  let A := activePieces S v
  have hcancel (f : P) (hf : f ∈ A) (a b : ℝ) : y f * (a / y f + b / y f) = a + b := by
    have h := (hy f (mem_filter.mp hf).1).ne'
    field_simp
  have swap : ∑ f ∈ A, ∑ g ∈ A, witnessValue y S v g f (f.children v) =
      plMean y S (fun π => ((successfulPairs y S v π).card : ℝ)) := by
    rw [sum_comm,← sum_product']
    unfold successfulPairs
    change _ = plMean y S (fun π => (((A ×ˢ A).filter _).card : ℝ))
    simp only [← sum_boole, mean_sum]
    apply sum_congr rfl
    rintro ⟨g,f⟩ _
    rw [witnessValue_full]
    by_cases he : g = f
    · simp [he,plMean_const hy]
    · cases bestWitness y S v g f with
      | none => simp [he,plMean_const hy]
      | some c => simp [he,plProb]
  change (∑ f ∈ A, _) = _
  simp only [normalizedScore,withinScore,crossScore]
  rw [sum_congr rfl (fun f hf => hcancel f hf _ _),sum_add_distrib,swap]
  change _ = plMean y S (fun π => localScore y S v π)
  simp only [localScore,h0.ne',not_le.mpr h1,ite_false,mean_add,mean_sum]
  rfl

end
end MWISTMLST.MLST
