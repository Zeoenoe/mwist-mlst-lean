module

public import MWISTMLST.Upgrade.MatchingBits
public import MWISTMLST.MWIST.Conditional
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

/-- For any subfamily of spanning trees, a common edge denominator d gives
a common tree denominator d^(n-1). Adding all the trees costs at most m
additional numerator bits, even for the full family. -/
theorem treeFamily_encoding {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset (Finset (Sym2 V))) (hS : S ⊆ trees G)
    (l : Sym2 V → ℝ) (u : Sym2 V → ℕ) {d b : ℕ} (_hd : 0 < d)
    (hu : ∀ e, u e ≤ 2^b) (hb : d ≤ 2^b) (rep : ∀ e, l e = (u e : ℝ)/d) :
    let k := Fintype.card V - 1
    ∃ a : ℕ, treeMass S l = (a:ℝ)/(d^k : ℕ) ∧ a.size ≤ 1+(edges G).card+b*k ∧
        (d^k).size ≤ 1+b*k := by
  classical
  let k := Fintype.card V - 1
  let m := (edges G).card
  let num := fun T : Finset (Sym2 V) => ∏ e ∈ T, u e
  have cardS : S.card ≤ 2^m := by
    rw [← Finset.card_powerset]
    exact card_le_card (fun T ht => mem_powerset.mpr (tree_subset (hS ht)))
  have treeRep (T) (ht : T ∈ S) : treeWeight l T = (num T : ℝ)/(d^k : ℕ) := by
    simp [treeWeight,rep,prod_div_distrib,num,k,tree_card (hS ht)]
  refine ⟨∑ T ∈ S, num T,?_,?_,?_⟩
  · unfold treeMass
    rw [Nat.cast_sum, Finset.sum_div]
    exact sum_congr rfl treeRep
  · have one (T) (ht : T ∈ S) : num T ≤ (2^b)^k := by
      calc
        _ ≤ ∏ _ ∈ T, 2^b := Finset.prod_le_prod (fun e _ => hu e)
        _ = _ := by simp [k, tree_card (hS ht)]
    have sumle := sum_le_sum one
    simp only [sum_const,smul_eq_mul] at sumle
    have hn := sumle.trans (Nat.mul_le_mul_right _ cardS)
    rw [← pow_mul, ← pow_add] at hn
    simpa [Nat.size_pow,m,k,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Nat.size_le_size hn
  · have hh := Nat.pow_le_pow_left hb k
    rw [← pow_mul] at hh
    simpa [Nat.size_pow,k,Nat.add_comm] using Nat.size_le_size hh

/-- This is the mass queried by the actual rounding decisions, including
empty, impossible and fully decided branches. -/
theorem matchingBranch_bits {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (order : List (Sym2 V)) (z : Sym2 V → ℝ) {p d b : ℕ} (hd : 0 < d) (hp : p ≤ d)
    (hb : d+p ≤ 2^b) (τ : ℝ) (step : τ/2 = (p:ℝ)/d) (k : ℕ)
    (F D : Finset (Sym2 V)) :
    let l := matchingPasses order (trees G) z τ k (fun _ => 1)
    let h := Fintype.card V - 1
    ∃ a : ℕ, conditionalMass (trees G) l F D = (a:ℝ)/((d^k)^h : ℕ) ∧
      a.size ≤ 1+(edges G).card+(1+k*b)*h ∧ ((d^k)^h).size ≤ 1+(1+k*b)*h := by
  classical
  let l := matchingPasses order (trees G) z τ k (fun _ => 1)
  choose u hu hbits using matchingPasses_parameter_bits order (trees G) z hd hp hb τ step k
  have base : d^k ≤ 2^(1+k*b) := by
    calc
      _ ≤ (2^b)^k := Nat.pow_le_pow_left ((Nat.le_add_right d p).trans hb) k
      _ ≤ _ := by rw [← pow_mul, Nat.mul_comm b k]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact treeFamily_encoding G _ (Finset.filter_subset _ _) l u (pow_pos hd _)
    (fun e => (Nat.size_le.mp (hbits e).1).le) base hu

/-- For the tolerance in the 7/10 theorem, the actual scan budget is at
most 4*m*(100000*n*(m+1))^2, whether or not a scan finds a violation. -/
theorem manuscript_matching_fuel (n m : ℕ) (hn : 0 < n) :
    let τ : ℝ := 1/(n:ℝ)/100000/((m:ℝ)+1)
    ⌊4*(m:ℝ)*Real.log 2/τ^2⌋₊ ≤ 4*m*(100000*n*(m+1))^2 := by
  dsimp only
  apply Nat.floor_le_of_le
  push_cast
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hpos : (0:ℝ) < 1/(n:ℝ)/100000/((m:ℝ)+1) := by positivity
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  have eq : (4*(m:ℝ)*(100000*n*(m+1))^2) * (1/n/100000/(m+1))^2 = 4*m := by
    field_simp [show (n:ℝ) ≠ 0 by positivity,show (m:ℝ)+1 ≠ 0 by positivity]
  rw [eq]
  exact le_trans (mul_le_mul_of_nonneg_left hlog (by positivity)) (by norm_num)

end
end MWISTMLST.Upgrade.Internal
