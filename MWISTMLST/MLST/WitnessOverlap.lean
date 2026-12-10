module

public import MWISTMLST.MLST.WitnessClasses
import Mathlib.Tactic

/-! # A maximal pair overlap and the active one-miss classes (Appendix A.4) -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B
variable {y : Piece G r B → ℝ} {θ : V → ℝ}

theorem overlapAt_bounds (hf : PieceFeasible y θ) {i j : V} (hi : i ≠ r) :
    0 ≤ overlapAt y (positivePieces y) i j ∧ overlapAt y (positivePieces y) i j ≤ 1 := by
  refine ⟨sum_nonneg (fun g _ => hf.nonneg g),?_⟩
  rw [← cover_gate_mass hf hi]
  exact gateMass_mono inter_subset_left (fun g _ => hf.nonneg g)

omit [Fintype V] in
theorem exists_max_overlap (y : P → ℝ) (F : Finset P) (J : Finset V) (hJ : 2 ≤ J.card) :
    ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧
      ∀ u ∈ J, ∀ w ∈ J, u ≠ w → overlapAt y F u w ≤ overlapAt y F i j := by
  classical
  let A := (J ×ˢ J).filter (fun p => p.1 ≠ p.2)
  obtain ⟨i,hi,j,hj,he⟩ := Finset.one_lt_card.mp hJ
  obtain ⟨p,hp,hmax⟩ := A.exists_max_image (fun p => overlapAt y F p.1 p.2)
    ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,he⟩⟩
  obtain ⟨hp,hn⟩ := mem_filter.mp hp
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  exact ⟨p.1,hl,p.2,hr,hn,fun u hu w hw ne => hmax (u,w) (mem_filter.mpr
    ⟨mem_product.mpr ⟨hu,hw⟩,ne⟩)⟩

theorem common_oneMiss_le_overlap (hf : PieceFeasible y θ) {v : V} {J : Finset V}
    {i u w : V} (hi : i ∈ J) (hu : u ∈ J) (hw : w ∈ J) (hnu : u ≠ i) (hnw : w ≠ i) :
    commonAt y (positivePieces y) v J + oneMissAt y (positivePieces y) v J i ≤
      overlapAt y (positivePieces y) u w := by
  let A := (activePieces (positivePieces y) v).filter (fun g => J ⊆ g.covered)
  let C := (activePieces (positivePieces y) v).filter (fun g => J \ g.covered = {i})
  have dis : Disjoint A C := disjoint_left.mpr fun g hg hc => by
    have he := (mem_filter.mp hc).2
    have hs := (mem_filter.mp hg).2
    have : i ∈ J \ g.covered := he ▸ mem_singleton_self i
    exact (mem_sdiff.mp this).2 (hs hi)
  have sub : A ∪ C ⊆ covering (positivePieces y) u ∩ covering (positivePieces y) w := by
    intro g hg
    rcases mem_union.mp hg with h|h
    · have hs := (mem_filter.mp h).2
      have hS := (mem_filter.mp (mem_filter.mp h).1).1
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hS,hs hu⟩,mem_filter.mpr ⟨hS,hs hw⟩⟩
    · have hs := (mem_filter.mp h).2
      have hS := (mem_filter.mp (mem_filter.mp h).1).1
      have hit {i' : V} (hm : i' ∈ J) (hne : i' ≠ i) : i' ∈ g.covered := by
        by_contra hn
        have hmiss := mem_sdiff.mpr ⟨hm,hn⟩
        exact hne (mem_singleton.mp (hs ▸ hmiss))
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hS,hit hu hnu⟩,mem_filter.mpr ⟨hS,hit hw hnw⟩⟩
  have h := gateMass_mono (y := y) sub (fun g _ => hf.nonneg g)
  change (∑ g ∈ A, y g) + (∑ g ∈ C, y g) ≤ _
  rw [← sum_union dis]
  exact h

theorem common_oneMiss_sum_le (hf : PieceFeasible y θ) {v : V} {J : Finset V} (hJ : 3 ≤ J.card)
    {b : ℝ} (hb : ∀ u ∈ J, ∀ w ∈ J, u ≠ w → overlapAt y (positivePieces y) u w ≤ b) :
    (J.card : ℝ) * commonAt y (positivePieces y) v J +
      (∑ i ∈ J, oneMissAt y (positivePieces y) v J i) ≤ J.card * b := by
  have pt (i : V) (hi : i ∈ J) :
      commonAt y (positivePieces y) v J + oneMissAt y (positivePieces y) v J i ≤ b := by
    have hc : 1 < (J.erase i).card := by rw [card_erase_of_mem hi]; omega
    obtain ⟨u,hu,w,hw,ne⟩ := Finset.one_lt_card.mp hc
    obtain ⟨hnu,hu⟩ := mem_erase.mp hu
    obtain ⟨hnw,hw⟩ := mem_erase.mp hw
    exact (common_oneMiss_le_overlap hf hi hu hw hnu hnw).trans (hb u hu w hw ne)
  simpa [sum_add_distrib] using sum_le_sum pt

end
end MWISTMLST.MLST
