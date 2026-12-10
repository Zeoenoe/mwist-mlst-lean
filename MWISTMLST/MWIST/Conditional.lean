module

public import MWISTMLST.MWIST.SamplingMass
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Conditional expectation on tree completions

Section 4.3 works with original edge identities. Branches are finite families
of completions, so parallel edges after contraction require no relabelling.
-/
@[expose] public section
namespace MWISTMLST
open Finset
open scoped BigOperators
noncomputable section

variable {E : Type*} [DecidableEq E]

/-- The mass of completions after forcing `F` and forbidding `D`. -/
def conditionalMass (S : Finset (Finset E)) (l : E → ℝ) (F D : Finset E) : ℝ :=
  treeMass (completions S F D) l

def branchSum (S : Finset (Finset E)) (f : Finset E → ℝ) (F D : Finset E) :=
  ∑ T ∈ completions S F D, f T

/-- Conditional mean of the payoff `f`. Only positive-mass states are used
by the decision algorithm. -/
def conditionalExpectation (S : Finset (Finset E)) (l : E → ℝ) (f : Finset E → ℝ)
    (F D : Finset E) : ℝ :=
  branchSum S (fun T => treeWeight l T * f T) F D / conditionalMass S l F D

private theorem forced_eq (S : Finset (Finset E)) (F D : Finset E) (e : E) :
    completions S (insert e F) D = (completions S F D).filter (fun T => e ∈ T) := by
  classical
  ext T
  simp [completions, Finset.insert_subset_iff, and_assoc, and_left_comm, and_comm]

private theorem forbidden_eq (S : Finset (Finset E)) (F D : Finset E) (e : E) :
    completions S F (insert e D) = (completions S F D).filter (fun T => e ∉ T) := by
  classical
  ext T
  simp [completions, and_assoc, and_left_comm, and_comm]

private theorem split_sum (S : Finset (Finset E)) (f : Finset E → ℝ) (F D : Finset E)
    (e : E) : branchSum S f F D =
      branchSum S f (insert e F) D + branchSum S f F (insert e D) := by
  classical
  simp only [branchSum, forced_eq S F D e, forbidden_eq S F D e]
  exact (Finset.sum_filter_add_sum_filter_not ..).symm

/-- The two edge decisions partition conditional tree mass. -/
theorem conditionalMass_partition (S : Finset (Finset E)) (l : E → ℝ) (F D : Finset E)
    (e : E) : conditionalMass S l F D =
      conditionalMass S l (insert e F) D + conditionalMass S l F (insert e D) :=
  split_sum S (treeWeight l) F D e

private theorem mass_nonneg (S : Finset (Finset E)) {l : E → ℝ} (hl : ∀ e, 0 < l e)
    (F D : Finset E) : 0 ≤ conditionalMass S l F D :=
  treeMass_nonneg _ hl

private theorem mass_pos_iff (S : Finset (Finset E)) {l : E → ℝ} (hl : ∀ e, 0 < l e)
    (F D : Finset E) : 0 < conditionalMass S l F D ↔ (completions S F D).Nonempty := by
  classical
  constructor
  · contrapose!
    intro h
    simp [conditionalMass, treeMass, h]
  · exact fun h => treeMass_pos h hl

private theorem mass_mul_mean (S : Finset (Finset E)) {l : E → ℝ} (hl : ∀ e, 0 < l e)
    (f : Finset E → ℝ) (F D : Finset E) :
    conditionalMass S l F D * conditionalExpectation S l f F D =
      branchSum S (fun T => treeWeight l T * f T) F D := by
  classical
  by_cases h : (completions S F D).Nonempty
  · have hm := (mass_pos_iff S hl F D).2 h
    unfold conditionalExpectation
    field_simp
  · have hz := Finset.not_nonempty_iff_eq_empty.mp h
    simp [conditionalMass, treeMass, branchSum, hz]

/-- Clearing the parent denominator gives the conditional weighted-average
identity, including branches of mass zero. -/
theorem conditionalExpectation_partition (S : Finset (Finset E)) {l : E → ℝ}
    (hl : ∀ e, 0 < l e) (f : Finset E → ℝ) (F D : Finset E) (e : E) :
    conditionalMass S l F D * conditionalExpectation S l f F D =
      conditionalMass S l (insert e F) D * conditionalExpectation S l f (insert e F) D +
      conditionalMass S l F (insert e D) * conditionalExpectation S l f F (insert e D) := by
  simpa only [mass_mul_mean S hl] using split_sum S (fun T => treeWeight l T * f T) F D e

/-- The branch probabilities in the weighted-average formula are the branch
masses divided by the same positive parent mass. -/
theorem conditionalExpectation_average (S : Finset (Finset E)) {l : E → ℝ}
    (hl : ∀ e, 0 < l e) (f : Finset E → ℝ) (F D : Finset E) (e : E)
    (hm : 0 < conditionalMass S l F D) :
    conditionalExpectation S l f F D =
      (conditionalMass S l (insert e F) D / conditionalMass S l F D) *
        conditionalExpectation S l f (insert e F) D +
      (conditionalMass S l F (insert e D) / conditionalMass S l F D) *
        conditionalExpectation S l f F (insert e D) := by
  field_simp [hm.ne']
  linarith only [conditionalExpectation_partition S hl f F D e]

/-- Algorithm 3 chooses a positive-mass branch of maximum conditional mean.
Inclusion has priority on ties. -/
def chooseInclusion (S : Finset (Finset E)) (l : E → ℝ) (f : Finset E → ℝ)
    (F D : Finset E) (e : E) : Prop :=
  0 < conditionalMass S l (insert e F) D ∧
    (conditionalMass S l F (insert e D) = 0 ∨
      conditionalExpectation S l f F (insert e D) ≤ conditionalExpectation S l f (insert e F) D)

private theorem better_branch {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a + b)
    (havg : (a + b) * c = a * u + b * v) :
    (0 < a ∧ (b = 0 ∨ v ≤ u) → 0 < a ∧ c ≤ u) ∧
    (¬ (0 < a ∧ (b = 0 ∨ v ≤ u)) → 0 < b ∧ c ≤ v) := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, (le_of_mul_le_mul_left ?_ hs)⟩
    rw [havg, add_mul]
    rcases h' with rfl | h'
    · simp
    · exact add_le_add_right (mul_le_mul_of_nonneg_left h' hb) _
  · intro h
    by_cases hz : a = 0
    · subst a
      simp only [zero_add, zero_mul] at hs havg
      exact ⟨hs, (mul_left_cancel₀ hs.ne' havg).le⟩
    · have hp := lt_of_le_of_ne ha (Ne.symm hz)
      have hh : ¬(b = 0 ∨ v ≤ u) := fun hh => h ⟨hp, hh⟩
      push Not at hh
      refine ⟨lt_of_le_of_ne hb (Ne.symm hh.1), (le_of_mul_le_mul_left ?_ hs)⟩
      rw [havg, add_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hh.2.le ha) _

private theorem choose_spec (S : Finset (Finset E)) {l : E → ℝ} (hl : ∀ e, 0 < l e)
    (f : Finset E → ℝ) (F D : Finset E) (e : E) (h : 0 < conditionalMass S l F D) :
    (chooseInclusion S l f F D e → 0 < conditionalMass S l (insert e F) D ∧
      conditionalExpectation S l f F D ≤ conditionalExpectation S l f (insert e F) D) ∧
    (¬ chooseInclusion S l f F D e → 0 < conditionalMass S l F (insert e D) ∧
      conditionalExpectation S l f F D ≤ conditionalExpectation S l f F (insert e D)) := by
  have hsum := conditionalMass_partition S l F D e
  have havg := conditionalExpectation_partition S hl f F D e
  rw [hsum] at h havg
  exact better_branch (mass_nonneg S hl _ _) (mass_nonneg S hl _ _) h havg

/-- Process the given edge order from the current state, returning the set of
forced edges. The real-valued mass and payoff comparisons have their usual
classical decidability. -/
def mwistDerand (S : Finset (Finset E)) (l : E → ℝ) (f : Finset E → ℝ) :
    List E → Finset E → Finset E → Finset E
  | [], F, _ => F
  | e :: es, F, D => by
    classical
    exact if chooseInclusion S l f F D e then mwistDerand S l f es (insert e F) D
      else mwistDerand S l f es F (insert e D)

private theorem greedy_spec (S : Finset (Finset E)) {l : E → ℝ} (hl : ∀ e, 0 < l e)
    (f : Finset E → ℝ) (order : List E) (F D : Finset E)
    (hm : 0 < conditionalMass S l F D)
    (cover : ∀ T ∈ completions S F D, ∀ e ∈ T, e ∈ F ∨ e ∈ order) :
    mwistDerand S l f order F D ∈ S ∧
      conditionalExpectation S l f F D ≤ f (mwistDerand S l f order F D) := by
  classical
  induction order generalizing F D with
  | nil =>
    have eqF : ∀ T ∈ completions S F D, T = F := by
      intro T hT
      exact Finset.Subset.antisymm (fun e he => by simpa using cover T hT e he)
        (Finset.mem_filter.mp hT).2.1
    obtain ⟨T, hT⟩ := (mass_pos_iff S hl F D).1 hm
    have heq := eqF T hT
    subst T
    have hone : completions S F D = {F} := by
      ext T
      simp only [Finset.mem_singleton]
      exact ⟨eqF T, fun h => h ▸ hT⟩
    refine ⟨(Finset.mem_filter.mp hT).1, ?_⟩
    simp [mwistDerand, conditionalExpectation, branchSum, conditionalMass, treeMass, hone,
      (treeWeight_pos hl F).ne', mul_comm (treeWeight l F)]
  | cons e es ih =>
    have hs := choose_spec S hl f F D e hm
    by_cases hc : chooseInclusion S l f F D e
    · rw [mwistDerand, ite_eq_left hc]
      obtain ⟨hmem, hbound⟩ := ih (insert e F) D (hs.1 hc).1 (by
        intro T ht u hu
        rw [forced_eq] at ht
        have := cover T (Finset.mem_filter.mp ht).1 u hu
        simp only [List.mem_cons] at this
        simpa only [Finset.mem_insert, or_assoc, or_left_comm, or_comm] using this)
      exact ⟨hmem, (hs.1 hc).2.trans hbound⟩
    · rw [mwistDerand, ite_eq_right hc]
      obtain ⟨hmem, hbound⟩ := ih F (insert e D) (hs.2 hc).1 (by
        intro T ht u hu
        rw [forbidden_eq] at ht
        obtain ⟨ht, hne⟩ := Finset.mem_filter.mp ht
        rcases cover T ht u hu with h | h
        · exact Or.inl h
        · exact Or.inr ((List.mem_cons.mp h).resolve_left (fun h' => hne (h' ▸ hu))))
      exact ⟨hmem, (hs.2 hc).2.trans hbound⟩

/-- For any ordering covering the ground edges, the result is a tree in the
input family and its payoff dominates the initial conditional expectation. -/
theorem mwistDerand_spec (S : Finset (Finset E)) (hS : S.Nonempty) {l : E → ℝ}
    (hl : ∀ e, 0 < l e) (f : Finset E → ℝ) (order : List E)
    (horder : ∀ T ∈ S, ∀ e ∈ T, e ∈ order) :
    mwistDerand S l f order ∅ ∅ ∈ S ∧
      conditionalExpectation S l f ∅ ∅ ≤ f (mwistDerand S l f order ∅ ∅) := by
  classical
  have hroot : completions S ∅ ∅ = S := by simp [completions]
  apply greedy_spec S hl
  · exact (mass_pos_iff S hl _ _).2 (by simpa only [hroot] using hS)
  · simpa [hroot] using horder

theorem initial_conditionalExpectation (S : Finset (Finset E)) (l : E → ℝ)
    (f : Finset E → ℝ) :
    conditionalExpectation S l f ∅ ∅ = ∑ T ∈ S, treeProb S l T * f T := by
  classical
  have hroot : completions S ∅ ∅ = S := by simp [completions]
  simp only [conditionalExpectation, branchSum, conditionalMass, hroot, treeProb, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro T _
  ring

private theorem leaf_branch (S : Finset (Finset E)) (F D A : Finset E) {e : E} (he : e ∈ A) :
    completions S (insert e F) (D ∪ A.erase e) =
      (completions S F D).filter (fun T => T ∩ A = {e}) := by
  classical
  ext T
  simp only [completions, Finset.mem_filter, Finset.insert_subset_iff, Finset.disjoint_union_right]
  constructor
  · rintro ⟨ht, ⟨het, hf⟩, hd, ha⟩
    refine ⟨⟨ht, hf, hd⟩, Finset.Subset.antisymm ?_ ?_⟩
    · intro u hu
      obtain ⟨hut, hua⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_singleton.mpr (by
        by_contra hne
        exact Finset.disjoint_left.mp ha hut (Finset.mem_erase.mpr ⟨hne, hua⟩))
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨het, he⟩)
  · rintro ⟨⟨ht, hf, hd⟩, h⟩
    have heT : e ∈ T ∩ A := by simp [h]
    refine ⟨ht, ⟨(Finset.mem_inter.mp heT).1, hf⟩, hd, Finset.disjoint_left.mpr ?_⟩
    intro u hut hua
    obtain ⟨hne, hua⟩ := Finset.mem_erase.mp hua
    exact hne (Finset.mem_singleton.mp (h ▸ Finset.mem_inter.mpr ⟨hut, hua⟩))

private theorem singleton_sum (A T : Finset E) (a : ℝ) :
    (∑ e ∈ A, if T ∩ A = {e} then a else 0) = if (T ∩ A).card = 1 then a else 0 := by
  classical
  split_ifs with h
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h
    have heA : e ∈ A := (Finset.mem_inter.mp (he ▸ Finset.mem_singleton_self e)).2
    simp [he, heA]
  · apply Finset.sum_eq_zero
    intro e _
    exact ite_eq_right (fun he => h (Finset.card_eq_one.mpr ⟨e, he⟩))

/-- Partition the completions having exactly one edge in `A` by that edge. -/
theorem leafMass_partition (S : Finset (Finset E)) (l : E → ℝ) (F D A : Finset E) :
    (∑ e ∈ A, conditionalMass S l (insert e F) (D ∪ A.erase e)) =
      ∑ T ∈ completions S F D, if (T ∩ A).card = 1 then treeWeight l T else 0 := by
  classical
  calc
    _ = ∑ e ∈ A, ∑ T ∈ completions S F D, if T ∩ A = {e} then treeWeight l T else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      simp [conditionalMass, treeMass, leaf_branch S F D A he, Finset.sum_filter]
    _ = _ := by rw [Finset.sum_comm]; simp only [singleton_sum]

end
end MWISTMLST
