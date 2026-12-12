module

public import MWISTMLST.Upgrade.TightChain
import Mathlib.Tactic.Linarith

/-! Restrict tight rows to J. We count independent conditions by giving a
small family of rows whose common kernel is contained in every tight kernel. -/
@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
variable {E : Type*} [DecidableEq E]

private theorem split_sum (d : E → ℝ) {A B C : Finset E} (h : A ⊆ C) (k : C ⊆ B)
    (S : Finset E) (h₁ : ∑ e ∈ (C \ A) ∩ S, d e = 0) (h₂ : ∑ e ∈ (B \ C) ∩ S, d e = 0) :
    ∑ e ∈ (B \ A) ∩ S, d e = 0 := by
  have hu : (B \ A) ∩ S = ((C \ A) ∩ S) ∪ ((B \ C) ∩ S) := by
    ext e
    simp only [mem_sdiff,mem_union,mem_inter]
    grind
  have hd : Disjoint ((C \ A) ∩ S) ((B \ C) ∩ S) := by
    apply disjoint_left.mpr
    intro e h₁ h₂
    exact (mem_sdiff.mp (mem_inter.mp h₂).1).2 (mem_sdiff.mp (mem_inter.mp h₁).1).1
  rw [hu,sum_union hd,h₁,h₂,zero_add]

/-- A maximal tight chain, constructed by splitting at any intermediate tight set.
The rank increase pays for each block meeting the restricted columns. -/
theorem tight_rows_interval (r : Finset E → ℕ) (z : E → ℝ)
    (mono : Monotone r) (submod : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (feas : ∀ A, ∑ e ∈ A, z e ≤ r A)
    (J : Finset E) (pos : ∀ e ∈ J, 0 < z e)
    (A B : Finset E) (ab : A ⊆ B)
    (ta : ∑ e ∈ A, z e = r A) (tb : ∑ e ∈ B, z e = r B) :
    ∃ P : Finset (Finset E), P.card + r (A ∩ J) ≤ r (B ∩ J) ∧
      ∀ d : E → ℝ, (∀ e, e ∉ J → d e = 0) → (∀ I ∈ P, ∑ e ∈ I, d e = 0) →
        ∀ S : Finset E, (∑ e ∈ S, z e) = r S → ∑ e ∈ (B \ A) ∩ S, d e = 0 := by
  classical
  by_cases step : ∃ C : Finset E, (∑ e ∈ C, z e) = r C ∧ A ⊂ C ∧ C ⊂ B
  · obtain ⟨C,tc,ac,cb⟩ := step
    obtain ⟨L,hl,kl⟩ := tight_rows_interval r z mono submod feas J pos A C ac.1 ta tc
    obtain ⟨R,hr,kr⟩ := tight_rows_interval r z mono submod feas J pos C B cb.1 tc tb
    refine ⟨L ∪ R, ?_, ?_⟩
    · have := card_union_le L R; omega
    intro d hd eqs S ts
    apply split_sum d ac.1 cb.1 S
    · exact kl d hd (fun I h => eqs I (mem_union_left _ h)) S ts
    · exact kr d hd (fun I h => eqs I (mem_union_right _ h)) S ts
  by_cases hit : ((B \ A) ∩ J).Nonempty
  · obtain ⟨e,he⟩ := hit
    obtain ⟨hg,hj⟩ := mem_inter.mp he
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hg
    have inc : r A < r (insert e A) := by
      have h := feas (insert e A)
      rw [sum_insert ha,ta] at h
      exact_mod_cast (show (r A : ℝ) < r (insert e A) by linarith [pos e hj])
    have hu : A ∪ (B ∩ J) ⊇ insert e A :=
      insert_subset (mem_union_right _ (mem_inter.mpr ⟨hb,hj⟩)) subset_union_left
    have hi : A ∩ (B ∩ J) = A ∩ J := by rw [← inter_assoc,inter_eq_left.mpr ab]
    have hs := submod A (B ∩ J)
    rw [hi] at hs
    refine ⟨{B \ A},by rw [card_singleton]; have := mono hu; omega, ?_⟩
    intro d _ eqs S ts
    have gap : ∀ C : Finset E, (∑ e ∈ C, z e) = r C → A ⊆ C → C ⊆ B → C = A ∨ C = B := by
      intro C tc ac cb
      by_contra! hn
      exact step ⟨C,tc,Finset.ssubset_iff_subset_ne.mpr ⟨ac,Ne.symm hn.1⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨cb,hn.2⟩⟩
    rcases tight_block (tight := fun X => (∑ e ∈ X, z e) = r X)
        (fun h k => (tight_union_inter r z submod feas h k).2)
        (fun h k => (tight_union_inter r z submod feas h k).1) ta tb ts ab gap with h|h
    · rw [inter_eq_left.mpr h]; exact eqs _ (mem_singleton_self _)
    · rw [disjoint_iff_inter_eq_empty.mp h,sum_empty]
  · refine ⟨∅,by simpa using mono (inter_subset_inter ab (Subset.refl J)),?_⟩
    intro d hd _ S _
    exact sum_eq_zero fun e he => hd e fun hj => hit ⟨e,mem_inter.mpr ⟨(mem_inter.mp he).1,hj⟩⟩
termination_by B.card - A.card
decreasing_by
  all_goals have h₁ := card_lt_card ac
            have h₂ := card_lt_card cb
            omega

end MWISTMLST.Upgrade.Internal
