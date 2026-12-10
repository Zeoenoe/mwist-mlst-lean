module

public import MWISTMLST.MLST.Rounding
import Mathlib.Tactic

/-! # Section 6.3. Table lookups for conditional probabilities -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {P : Type*} [DecidableEq P]

def firstTable (y : P → ℝ) (σ : List P) (A : Finset P) (f : P) : ℝ :=
  match σ.find? (fun e => decide (e ∈ A)) with
  | none => y f / ∑ e ∈ A, y e
  | some a => if a = f then 1 else 0

def twoStageTable (y : P → ℝ) (σ : List P) (A H : Finset P) (g f : P) : ℝ :=
  match σ.find? (fun e => decide (e ∈ A)), σ.find? (fun e => decide (e ∈ H)) with
  | none, _ => y g / (∑ e ∈ A, y e) * (y f / ∑ e ∈ H, y e)
  | some a, none => if a = g then y f / ∑ e ∈ H, y e else 0
  | some a, some b => if a = g ∧ b = f then 1 else 0

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P₁" => Piece G r B

def witnessTable (y : P₁ → ℝ) (S : Finset P₁) (σ : List P₁) (v : V) (g f : P₁)
    (choice : V × Finset V) : ℝ :=
  let base := activePieces S v ∪ covering S choice.1
  let H := choice.2.biUnion (covering S)
  (∑ i ∈ choice.2, twoStageTable y σ (base ∪ covering S i) (covering S i) g f) -
    (if choice.2.card = 2 then twoStageTable y σ (base ∪ H) H g f else 0)

/-- At most two individual entries and one intersection entry suffice for a
candidate, both during preselection and while extending an order. -/
theorem witnessTable_correct {y : P₁ → ℝ} {S R : Finset P₁} (σ : List P₁)
    (hy : ∀ a ∈ R, 0 < y a) (hs : S ⊆ σ.toFinset ∪ R) {v : V} {g f : P₁}
    (hg : g ∈ activePieces S v) (hf : f ∈ activePieces S v)
    {c : V × Finset V} (hchoice : c ∈ witnessChoices v g f) :
    plProb y R (fun t => witnessUnion S v g f c (σ ++ t)) = witnessTable y S σ v g f c := by
  classical
  obtain ⟨j, I⟩ := c
  obtain ⟨_, hI⟩ := mem_product.mp hchoice
  obtain ⟨hsub, hlo, hhi⟩ := mem_filter.mp hI
  change 1 ≤ I.card at hlo
  change I.card ≤ 2 at hhi
  have hfI {i : V} (hi : i ∈ I) := mem_sdiff.mp (mem_powerset.mp hsub hi)
  have hfc {i : V} (hi : i ∈ I) : f ∈ covering S i :=
    mem_filter.mpr ⟨(mem_filter.mp hf).1, (mem_filter.mp (hfI hi).1).1⟩
  have hgc {i : V} (hi : i ∈ I) : g ∉ covering S i := fun he => (hfI hi).2 (mem_filter.mp he).2
  let base := activePieces S v ∪ covering S j
  have base_sub : base ⊆ S := union_subset (filter_subset ..) (filter_subset ..)
  have hbase : g ∈ base := mem_union_left _ hg
  have eval (H : Finset P₁) (hH : H ⊆ S) (hgH : g ∉ H) (hfH : f ∈ H) :
      plProb y R (fun t => twoStage (σ ++ t) (base ∪ H) H g f) =
        twoStageTable y σ (base ∪ H) H g f :=
    pl_prefix_twoStage σ hy ((union_subset base_sub hH).trans hs) subset_union_right
      (mem_sdiff.mpr ⟨mem_union_left _ hbase, hgH⟩) hfH
  have single (i : V) (hi : i ∈ I) :
      plProb y R (fun t => witnessEvent S v j i g f (σ ++ t)) =
        twoStageTable y σ (base ∪ covering S i) (covering S i) g f :=
    eval _ (filter_subset ..) (hgc hi) (hfc hi)
  rcases (show I.card = 1 ∨ I.card = 2 by omega) with h | h
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    have hi := single i (mem_singleton_self i)
    simpa [witnessUnion, witnessTable, base] using hi
  · obtain ⟨i, k, hik, rfl⟩ := card_eq_two.mp h
    have hi : i ∈ ({i, k} : Finset V) := by simp
    have hk : k ∈ ({i, k} : Finset V) := by simp
    have hsum := witness_union_probability y S R σ v j i k g f hg (hfc hi) (hfc hk)
    have hgate : (base ∪ covering S i) ∪ (base ∪ covering S k) =
        base ∪ (covering S i ∪ covering S k) := by ext; simp; tauto
    change plProb y R _ = _ + _ -
      plProb y R (fun t => twoStage (σ ++ t) ((base ∪ covering S i) ∪ (base ∪ covering S k))
        (covering S i ∪ covering S k) g f) at hsum
    rw [hgate, eval (covering S i ∪ covering S k)
      (union_subset (filter_subset ..) (filter_subset ..))
      (by simpa using And.intro (hgc hi) (hgc hk)) (mem_union_left _ (hfc hi)),
      single i hi, single k hk] at hsum
    simpa [witnessTable, hik, base] using hsum

end
end MWISTMLST.MLST
