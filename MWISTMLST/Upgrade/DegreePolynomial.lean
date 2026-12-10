module

public import MWISTMLST.Upgrade.Matched
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Polynomial Finset
noncomputable section

private theorem padFactors (s : Multiset ℝ) (k : ℕ) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1)
    (hk : s.card ≤ k) : ∃ p : Fin k → ℝ, (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧
    (∑ i, p i) = s.sum ∧ ∀ t : ℝ,
    (∏ i, (1-p i+p i*t)) = (s.map fun x => 1-x+x*t).prod := by
  induction s using Multiset.induction_on generalizing k with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons x s ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      obtain ⟨p,hp,h1,h2⟩ := ih k (fun a ha => hs a (Multiset.mem_cons_of_mem ha))
        (by simpa using hk)
      refine ⟨Fin.cons x p, Fin.forall_fin_succ.mpr ⟨hs x (by simp), hp⟩, ?_, ?_⟩
      · simp [Fin.sum_univ_succ, h1]
      · intro t; simp [Fin.prod_univ_succ, h2 t]

/-- Normalize each real root to a Bernoulli factor; include zero-mean
variables when the degree of the polynomial is below the support bound. -/
theorem bernoulliFactors {P : Polynomial ℝ} {k : ℕ} (split : P.Splits)
    (unitMass : P.eval 1 = 1) (noPos : ∀ r ∈ P.roots, r ≤ 0) (hk : P.natDegree ≤ k) :
    ∃ p : Fin k → ℝ, (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧
      (∑ i, p i) = P.derivative.eval 1 ∧
      ∀ t : ℝ, (∏ i, (1-p i+p i*t)) = P.eval t := by
  let s := P.roots.map fun r => 1/(1-r)
  have hs (x) (hx : x ∈ s) : x ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hx
    have h := noPos r hr
    exact ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  obtain ⟨p,hp,h1,h2⟩ := padFactors s k hs (by simpa [s, ← split.natDegree_eq_card_roots] using hk)
  refine ⟨p,hp,?_,?_⟩
  · rw [split.eval_derivative_eq_eval_mul_sum (by simp [unitMass]), unitMass, one_mul]
    exact h1
  · intro t
    rw [h2, show (s.map (fun x => 1-x+x*t)) =
      P.roots.map (fun r => (t-r)/(1-r)) by
        unfold s; rw [Multiset.map_map]; apply Multiset.map_congr rfl
        intro r hr; have h : 1-r ≠ 0 := by linarith [noPos r hr]
        dsimp; field_simp; ring, Multiset.prod_map_div]
    have hu := split.eval_eq_prod_roots 1
    rw [unitMass] at hu
    have hden : (P.roots.map (fun z => 1-z)).prod ≠ 0 := by
      intro he; rw [he, mul_zero] at hu; norm_num at hu
    apply (div_eq_iff hden).mpr
    rw [split.eval_eq_prod_roots t]
    linear_combination (P.roots.map (fun z => t-z)).prod * hu

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Probability generating polynomial of the tree degree minus one. -/
def excessPGF (H : SimpleGraph V) (l : Sym2 V → ℝ) (v : V) : Polynomial ℝ :=
  ∑ T ∈ trees H, monomial (degree T v - 1) (treeProb (trees H) l T)

theorem degreeLaw_of_splits {H : SimpleGraph V} (hc : H.Connected)
    (hn : 2 ≤ Fintype.card V) {l : Sym2 V → ℝ} (hl : ∀ e, 0 < l e)
    (split : ∀ v, (excessPGF H l v).Splits) : Nonempty (SupportDegreeLaw H l) := by
  classical
  have hS := trees_nonempty hc
  have hsum := treeProb_sum hS hl
  have h1 (v : V) : (excessPGF H l v).eval 1 = 1 := by
    simpa [excessPGF, eval_finsetSum, eval_monomial] using hsum
  have hroot (v : V) (r : ℝ) (hr : r ∈ (excessPGF H l v).roots) : r ≤ 0 := by
    by_contra! h
    have he := (isRoot_of_mem_roots hr).eq_zero
    have pos : 0 < (excessPGF H l v).eval r := by
      simp only [excessPGF, eval_finsetSum, eval_monomial]
      exact sum_pos (fun T _ => mul_pos (div_pos (treeWeight_pos hl _) (treeMass_pos hS hl))
        (pow_pos h _)) hS
    linarith
  have hk (v : V) : (excessPGF H l v).natDegree ≤ arity H v := by
    apply natDegree_sum_le_of_forall_le
    intro T hT
    have hd : degree T v ≤ degree (edges H) v := card_le_card (filter_subset_filter _ (tree_subset hT))
    exact (natDegree_monomial_le ..).trans ((Nat.sub_le_sub_right hd 1).trans (le_max_right ..))
  choose p hp hd hf using fun v => bernoulliFactors (split v) (h1 v) (hroot v) (hk v)
  refine ⟨⟨p,hp,?_,?_⟩⟩
  · intro v; rw [hd v, excessPGF, map_sum, eval_finsetSum]
    simp only [derivative_monomial, eval_monomial, one_pow, mul_one]
    have step (T) (hT : T ∈ trees H) : ((degree T v-1:ℕ):ℝ) = (degree T v:ℝ)-1 := by
      rw [Nat.cast_sub (tree_degree_pos hT hn v), Nat.cast_one]
    calc
      _ = (∑ T ∈ trees H, treeProb (trees H) l T * (degree T v:ℝ)) - 1 := by
        rw [← hsum, ← sum_sub_distrib]; apply sum_congr rfl; intro T hT; rw [step T hT]; ring
      _ = _ := by rw [expected_degree_eq]; rfl
  · intro v
    have h0 := hf v 0
    simp only [mul_zero, add_zero, excessPGF, eval_finsetSum, eval_monomial] at h0
    rw [h0, ← hsum, ← sum_sub_distrib]
    apply sum_congr rfl; intro T hT
    have hd' := tree_degree_pos hT hn v
    split_ifs with h
    · simp [zero_pow (by omega : degree T v - 1 ≠ 0)]
    · simp [show degree T v = 1 by omega]

end
end MWISTMLST.Upgrade.Internal
