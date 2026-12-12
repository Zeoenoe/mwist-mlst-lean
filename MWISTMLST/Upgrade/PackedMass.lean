module

public import MWISTMLST.Upgrade.CompletionDet
public import MWISTMLST.Upgrade.MassBits
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

def intMass (G : SimpleGraph V) (u : Sym2 V → ℕ) (F D : Finset (Sym2 V)) :=
  ∑ T ∈ completions (trees G) F D, ∏ e ∈ T, u e

theorem intMass_spec (G : SimpleGraph V) (u : Sym2 V → ℕ) (d : ℕ)
    (F D : Finset (Sym2 V)) :
    conditionalMass (trees G) (fun e => (u e:ℝ)/d) F D =
      (intMass G u F D:ℝ)/((d:ℝ)^(Fintype.card V-1)) := by
  unfold conditionalMass treeMass intMass
  rw [Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro T h
  have ht : T ∈ trees G := (mem_filter.mp h).1
  simp [treeWeight,prod_div_distrib,tree_card ht]

def blockBits (n m b : ℕ) := m + b*(n-1) + 1
def massBase (G : SimpleGraph V) (b : ℕ) := 2^blockBits (Fintype.card V) (edges G).card b

theorem base_bound (G : SimpleGraph V) {u : Sym2 V → ℕ} {b : ℕ} (hu : ∀ e, u e ≤ 2^b) :
    (∑ T ∈ trees G, ∏ e ∈ T, u e) < massBase G b := by
  have size : (trees G).card ≤ 2^(edges G).card := by
    rw [← card_powerset]
    exact card_le_card fun _ ht => mem_powerset.mpr (tree_subset ht)
  have row (T) (ht : T ∈ trees G) : (∏ e ∈ T, u e) ≤ (2^b)^(Fintype.card V-1) := by
    simpa [tree_card ht] using Finset.prod_le_prod (s := T)
      (fun e _ => hu e)
  have h := sum_le_sum row
  rw [sum_const,smul_eq_mul] at h
  refine (h.trans (Nat.mul_le_mul_right _ size)).trans_lt ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)

def packedWeight (B : ℕ) (u : Sym2 V → ℕ) (F D : Finset (Sym2 V)) (e : Sym2 V) : ℕ :=
  if e ∈ D then 0 else u e * if e ∈ F then B else 1

def packed (G : SimpleGraph V) (B : ℕ) (u : Sym2 V → ℕ) (F D : Finset (Sym2 V)) :=
  ∑ T ∈ trees G, ∏ e ∈ T, packedWeight B u F D e

private theorem digits {I : Type*} (S : Finset I) (w v a : I → ℕ) (B k : ℕ)
    (pb : 0 < B) (small : (∑ i ∈ S, w i) < B)
    (term : ∀ i ∈ S, (v i = w i * B^k ∧ a i = w i) ∨
      (a i = 0 ∧ (v i = 0 ∨ ∃ j < k, v i = w i * B^j))) :
    (∑ i ∈ S, v i) < B^(k+1) ∧ (∑ i ∈ S, v i) / B^k = ∑ i ∈ S, a i := by
  have row (i) (h : i ∈ S) :
      a i * B^k ≤ v i ∧ v i ≤ w i * B^k ∧
      v i * B ≤ (a i * B^k) * B + w i * B^k := by
    rcases term i h with ⟨e,d⟩|⟨d,hv⟩
    · simp [e,d]
    rcases hv with e|⟨j,hj,e⟩
    · simp [e,d]
    · simp only [d,e,zero_mul,zero_add,zero_le,true_and]
      constructor
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pb hj.le)
      · rw [mul_assoc,← pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pb hj)
  have low := sum_le_sum fun i h => (row i h).1
  have hi := sum_le_sum fun i h => (row i h).2.1
  have top := sum_le_sum fun i h => (row i h).2.2
  rw [← Finset.sum_mul] at low
  rw [← Finset.sum_mul] at hi
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,
    ← Finset.sum_mul] at top
  have h := Nat.mul_lt_mul_of_pos_right small (pow_pos pb k)
  rw [mul_comm B (B^k)] at h
  refine ⟨by rw [pow_succ]; exact hi.trans_lt h,le_antisymm ?_
    ((Nat.le_div_iff_mul_le (pow_pos pb k)).mpr low)⟩
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (pow_pos pb k)).mpr
  apply lt_of_mul_lt_mul_right _ pb.le
  rw [Nat.succ_mul,add_mul]
  exact top.trans_lt (Nat.add_lt_add_left h _)

theorem packed_spec (G : SimpleGraph V) {u : Sym2 V → ℕ} {b : ℕ} (hu : ∀ e, u e ≤ 2^b)
    (F D : Finset (Sym2 V)) :
    packed G (massBase G b) u F D < (massBase G b)^(F.card+1) ∧
    packed G (massBase G b) u F D / (massBase G b)^F.card = intMass G u F D := by
  let B := massBase G b
  unfold intMass completions packed
  rw [sum_filter]
  refine digits _ (fun T => ∏ e ∈ T, u e) _ _ _ _ (by unfold massBase; positivity)
    (base_bound G hu) ?_
  intro T _
  by_cases hd : Disjoint T D
  · have hz (e) (he : e ∈ T) : e ∉ D := Finset.disjoint_left.mp hd he
    have eq : (∏ e ∈ T, packedWeight B u F D e) = (∏ e ∈ T, u e)*B^(T ∩ F).card := by
      unfold packedWeight
      rw [prod_congr rfl (fun e he => ite_eq_right (hz e he)),prod_mul_distrib,← prod_filter]
      simp [filter_mem_eq_inter]
    by_cases h : F ⊆ T
    · rw [inter_eq_right.mpr h] at eq
      exact Or.inl ⟨eq,by simp [h,hd]⟩
    · refine Or.inr ⟨by simp [h],Or.inr ⟨(T ∩ F).card,?_,eq⟩⟩
      exact lt_of_not_ge fun j => h (inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right j))
  · obtain ⟨e,he,hd'⟩ := Finset.not_disjoint_iff.mp hd
    exact Or.inr ⟨by simp [hd],Or.inl (prod_eq_zero he (by simp [packedWeight,hd']))⟩

theorem packed_det {W : Type*} [Fintype W] [LinearOrder W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (r : W) (B : ℕ) (u : Sym2 W → ℕ) (F D : Finset (Sym2 W)) :
    let N := G.reducedIncMatrix ℤ r
    ((N * diagonal (fun e => (packedWeight B u F D e:ℤ))) * Nᵀ).det =
      (packed G B u F D:ℤ) := by
  dsimp only
  rw [weighted_matrix_tree]
  simp [packed]

end
end MWISTMLST.Upgrade.Internal
