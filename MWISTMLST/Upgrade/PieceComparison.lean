module

public import MWISTMLST.Upgrade.PieceLP
public import MWISTMLST.Upgrade.CoreCount
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem hand {T : Finset (Sym2 V)} (ht : T ∈ trees G) :
    ∑ v, degree T v = 2*T.card := by
  classical
  obtain ⟨H, _, _, rfl⟩ := mem_trees.mp ht
  simp_rw [degree_edges]
  exact H.sum_degrees_eq_twice_card_edges

/-- An actual input tree, rooted internally, supplies a feasible point of
the ordinary piece LP and a lower bound on its objective. -/
theorem ordinary_comparison {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (hn : 2 ≤ Fintype.card V) {r : V} (hr : 2 ≤ degree T r) {B : ℕ} (hB : 0 < B) :
    ∃ y, Feasible (columns G r B) r B y ∧
      (2/3 : ℝ)*(leaves T).card + 2/9 + (branchExcess T : ℝ)/1800 -
        2*(T.card : ℝ)/B ≤ ordinary r (columns G r B) y := by
  classical
  obtain ⟨M,_,feas,budget,_,localBd⟩ := comparisonCover ht r hB
  let y : Col V → ℝ := fun c => M.count c
  let D := columns G r B
  let k := fun v => degree T v - (if v = r then 0 else 1)
  have hk (v) : k v + 1 = degree T v + (if v = r then 1 else 0) := by
    have hp := tree_degree_pos ht hn v
    by_cases h : v = r <;> simp [k,h] <;> omega
  have h1 (v) : k v - 1 = degree T v - 2 + (if v = r then 1 else 0) := by
    by_cases h : v = r
    · subst v; simp [k]; omega
    · simp [k,h]; omega
  have h2 (v) : degree T v - 3 ≤ k v - 2 := by
    by_cases h : v = r <;> simp [k,h] <;> omega
  have K := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hk v)
  have J := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => h1 v)
  simp [sum_add_distrib,hand ht] at K J
  have card := tree_card ht
  have lc := leaf_count_eq_two_add_sum_excess ht hn
  have K' : (∑ v, k v) = T.card := by omega
  have J' : (∑ v, (k v - 1)) + 1 = (leaves T).card := by omega
  have summed (s : ℕ) :
      ((∑ v, (k v - s) : ℕ) : ℝ) ≤
        ∑ v : V, total D y (fun c => credit s (fan c v)) := by
    push_cast
    exact sum_le_sum fun v _ => localBd v s
  have zero : (T.card : ℝ) ≤ ∑ v : V, total D y (fun c => fan c v) := by
    simpa [GroupTree.credit,K'] using summed 0
  have one := summed 1
  have J'' : ((∑ v, (k v - 1) : ℕ) : ℝ) + 1 = (leaves T).card := by exact_mod_cast J'
  have two : (branchExcess T : ℝ) ≤ ∑ v : V, total D y (fun c => credit 2 (fan c v)) :=
    le_trans (Nat.cast_le.mpr (sum_le_sum fun v _ => h2 v)) (summed 2)
  have cost : total D y (away r) ≤ (T.card : ℝ)/B := by
    apply (le_div_iff₀ (by exact_mod_cast hB : (0:ℝ) < B)).mpr
    rwa [mul_comm]
  have nc : (Fintype.card V : ℝ) = T.card + 1 := by
    exact_mod_cast (show Fintype.card V = T.card+1 by omega)
  refine ⟨y,feas,?_⟩
  change _ ≤ ordinary r D y
  simp only [ordinary,div_eq_mul_inv,sum_add_distrib,← sum_mul,← mul_sum,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [div_eq_mul_inv] at cost
  linarith only [cost,nc,zero,one,two,J'']

/-- For a connected graph with at least three vertices, one of the root
LPs has a feasible value witnessed by a maximum-leaf tree. -/
theorem ordinary_opt_comparison (conn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {B : ℕ} (hB : 0 < B) :
    ∃ T ∈ trees G, (leaves T).card = optLeaf G ∧
    ∃ r : V, ∃ y, Feasible (columns G r B) r B y ∧
      (2/3 : ℝ)*(optLeaf G) + 2/9 + (branchExcess T : ℝ)/1800 -
        2*(T.card : ℝ)/B ≤ ordinary r (columns G r B) y := by
  classical
  obtain ⟨T,ht,hl⟩ := exists_optLeaf conn
  have internalRoot : ∃ r, 2 ≤ degree T r := by
    by_contra! no
    have h := sum_le_sum (s := (univ : Finset V))
      (g := fun _ => 1) (fun v _ => Nat.le_of_lt_succ (no v))
    simp [hand ht] at h
    have := tree_card ht
    omega
  obtain ⟨r,hr⟩ := internalRoot
  refine ⟨T,ht,hl,r,?_⟩
  simpa only [← hl] using ordinary_comparison ht (by omega) hr hB

end
end MWISTMLST.Upgrade.Leaf.PieceLP
