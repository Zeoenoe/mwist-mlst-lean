module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset

/-! # Weighted spanning-tree families (Section 3)

Keeping original edge identities lets deletion and contraction act on finite families
of edge sets, even when contraction creates parallel edges. -/

@[expose] public section

namespace MWISTMLST
open Finset
noncomputable section
variable {E : Type*} [DecidableEq E]

/-- Product-form tree weight. -/
def treeWeight (l : E → ℝ) (T : Finset E) : ℝ := ∏ e ∈ T, l e

/-- Total mass of a family of trees. -/
def treeMass (S : Finset (Finset E)) (l : E → ℝ) : ℝ := ∑ T ∈ S, treeWeight l T

/-- Probability of a member of the tree family. -/
def treeProb (S : Finset (Finset E)) (l : E → ℝ) (T : Finset E) : ℝ :=
  treeWeight l T / treeMass S l

/-- Probability of including an edge. -/
def marginal (S : Finset (Finset E)) (l : E → ℝ) (e : E) : ℝ :=
  treeMass (S.filter (fun T => e ∈ T)) l / treeMass S l

/-- Family consistent with forced edges F and deleted edges D. -/
def completions (S : Finset (Finset E)) (F D : Finset E) : Finset (Finset E) :=
  S.filter (fun T => F ⊆ T ∧ Disjoint T D)

omit [DecidableEq E] in
theorem treeWeight_pos {l : E → ℝ} (hl : ∀ e, 0 < l e) (T : Finset E) :
    0 < treeWeight l T := Finset.prod_pos fun e _ => hl e

omit [DecidableEq E] in
theorem treeMass_nonneg (S : Finset (Finset E)) {l : E → ℝ} (hl : ∀ e, 0 < l e) :
    0 ≤ treeMass S l := Finset.sum_nonneg fun T _ => (treeWeight_pos hl T).le

omit [DecidableEq E] in
theorem treeMass_pos {S : Finset (Finset E)} {l : E → ℝ} (hS : S.Nonempty)
    (hl : ∀ e, 0 < l e) : 0 < treeMass S l :=
  Finset.sum_pos (fun T _ => treeWeight_pos hl T) hS

omit [DecidableEq E] in
theorem treeProb_sum {S : Finset (Finset E)} {l : E → ℝ} (hS : S.Nonempty)
    (hl : ∀ e, 0 < l e) : ∑ T ∈ S, treeProb S l T = 1 := by
  simp only [treeProb, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self (treeMass_pos hS hl).ne'

theorem marginal_eq_sum (S : Finset (Finset E)) (l : E → ℝ) (e : E) :
    marginal S l e = ∑ T ∈ S.filter (fun T => e ∈ T), treeProb S l T := by
  simp [marginal, treeMass, treeProb, div_eq_mul_inv, Finset.sum_mul]

theorem marginal_mem_Icc {S : Finset (Finset E)} {l : E → ℝ} (hS : S.Nonempty)
    (hl : ∀ e, 0 < l e) (e : E) : marginal S l e ∈ Set.Icc 0 1 := by
  have hm := treeMass_pos hS hl
  refine ⟨div_nonneg (treeMass_nonneg _ hl) hm.le, (div_le_one hm).2 ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun T _ _ => (treeWeight_pos hl T).le)

/-- The contracted family retains the identities of all edges except the contracted edge. -/
def contracted (S : Finset (Finset E)) (e : E) : Finset (Finset E) :=
  (S.filter (fun T => e ∈ T)).image (fun T => T.erase e)

theorem include_mass (S : Finset (Finset E)) (l : E → ℝ) (e : E) :
    treeMass (S.filter (fun T => e ∈ T)) l = l e * treeMass (contracted S e) l := by
  classical
  unfold treeMass contracted
  rw [Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro T hT
    exact (Finset.mul_prod_erase _ _ (Finset.mem_filter.mp hT).2).symm
  · intro T hT U hU heq
    simpa [Finset.insert_erase (Finset.mem_filter.mp hT).2,
      Finset.insert_erase (Finset.mem_filter.mp hU).2] using congrArg (insert e) heq

/-- Deletion–contraction, by partition and the weight-preserving erase/insert bijection. -/
theorem deletion_contraction (S : Finset (Finset E)) (l : E → ℝ) (e : E) :
    treeMass S l = l e * treeMass (contracted S e) l +
      treeMass (S.filter (fun T => e ∉ T)) l := by
  rw [← include_mass]
  exact (Finset.sum_filter_add_sum_filter_not ..).symm

theorem marginal_bridge {S : Finset (Finset E)} {l : E → ℝ} (hS : S.Nonempty)
    (hl : ∀ e, 0 < l e) {e : E} (he : ∀ T ∈ S, e ∈ T) : marginal S l e = 1 := by
  rw [marginal, Finset.filter_true_of_mem he, div_self (treeMass_pos hS hl).ne']

/-- Summing the contracted masses counts each tree exactly once per edge in the tree. -/
theorem sum_contracted_mass (B : Finset E) (S : Finset (Finset E)) (l : E → ℝ)
    (r : ℕ) (hB : ∀ T ∈ S, T ⊆ B) (hr : ∀ T ∈ S, T.card = r) :
    ∑ e ∈ B, l e * treeMass (contracted S e) l = r * treeMass S l := by
  simp_rw [← include_mass]
  simp only [treeMass, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  rw [← Finset.sum_filter]
  have hf : B.filter (fun e => e ∈ T) = T := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun he => ⟨hB T hT he, he⟩⟩
  simp [hf, hr T hT]

/-- Section 4.3. Removing the forced edges from each completion is injective and
removes their product from every tree weight. The remaining labels retain their identities. -/
theorem completion_mass_factor (S : Finset (Finset E)) (l : E → ℝ) (F D : Finset E) :
    treeMass (completions S F D) l =
      treeWeight l F * treeMass ((completions S F D).image (fun T => T \ F)) l := by
  have hf {T : Finset E} (hT : T ∈ completions S F D) : F ⊆ T := (Finset.mem_filter.mp hT).2.1
  unfold treeMass
  rw [Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro T hT
    rw [mul_comm]
    exact (Finset.prod_sdiff (f := l) (hf hT)).symm
  · intro T hT U hU heq
    simpa only [Finset.sdiff_union_of_subset (hf hT), Finset.sdiff_union_of_subset (hf hU)] using
      congrArg (fun A : Finset E => A ∪ F) heq

end
end MWISTMLST
