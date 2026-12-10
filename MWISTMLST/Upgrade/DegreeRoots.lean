module

public import MWISTMLST.Upgrade.WeightedMatrixTree
public import MWISTMLST.Upgrade.GramPencil
public import MWISTMLST.Upgrade.DegreePolynomial
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Matrix Finset Polynomial
noncomputable section

private theorem rootsOrdered {V : Type*} [Fintype V] [LinearOrder V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hc : H.Connected) (hn : 2 ≤ Fintype.card V)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 < w e) (v : V) : (excessPGF H w v).Splits := by
  classical
  let D := H.reducedIncMatrix ℂ v
  have adj : Dᴴ = Dᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, D,
      SimpleGraph.reducedIncMatrix, Matrix.submatrix_apply, SimpleGraph.orientedIncMatrix,
      Matrix.of_apply]
    split_ifs <;> simp
  have mass := treeMass_pos (trees_nonempty hc) hw
  have base : ((D * diagonal (fun e => (w e : ℂ))) * Dᴴ).det ≠ 0 := by
    rw [adj, weighted_matrix_tree]
    exact_mod_cast mass.ne'
  apply Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  suffices h : z.im = 0 by
    exact ⟨z.re, Complex.ext (by simp) (by simpa using h.symm)⟩
  by_contra him
  have nz := marked_gram_det_ne_zero D w hw (fun e => v ∈ e) z him base
  rw [adj, weighted_matrix_tree] at nz
  apply nz
  have zero := (isRoot_of_mem_roots hz).eq_zero
  rw [Polynomial.eval_map, excessPGF, Polynomial.eval₂_finsetSum] at zero
  simp only [Polynomial.eval₂_monomial] at zero
  let M := treeMass (trees H) w
  have cM : (M : ℂ) ≠ 0 := by exact_mod_cast mass.ne'
  calc
    _ = ∑ T ∈ trees H, ((M : ℂ) * z) *
        (Complex.ofRealHom (treeProb (trees H) w T) * z ^ (degree T v - 1)) := by
      refine sum_congr rfl fun T ht => ?_
      rw [Finset.prod_mul_distrib]
      have hdeg : (∏ e ∈ T, (if v ∈ e then z else 1)) = z ^ degree T v := by
        rw [← Finset.prod_filter]
        simp [degree,incident]
      rw [hdeg]
      have hwt : (∏ e ∈ T, (w e : ℂ)) = ((treeWeight w T : ℝ) : ℂ) := by simp [treeWeight]
      rw [hwt, show degree T v = (degree T v - 1) + 1 by have := tree_degree_pos ht hn v; omega,
        pow_succ]
      simp only [Nat.add_sub_cancel, treeProb]
      change _ = _ * (((treeWeight w T / M : ℝ) : ℂ) * _)
      rw [Complex.ofReal_div]
      field_simp [cM]
    _ = 0 := by rw [← Finset.mul_sum, zero, mul_zero]

/-- The actual excess-degree PGF of a product-weighted spanning tree splits
over the reals. No splitting or stability hypothesis is supplied by the caller. -/
theorem excessPGF_splits {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hc : H.Connected) (hn : 2 ≤ Fintype.card V)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 < w e) (v : V) : (excessPGF H w v).Splits := by
  classical
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have eqn (d₁ d₂ : DecidableEq V) : @excessPGF V _ d₁ H w v = @excessPGF V _ d₂ H w v := by
    rw [Subsingleton.elim d₁ d₂]
  rw [eqn _ o.toDecidableEq]
  exact @rootsOrdered V _ o H (Classical.decRel _) hc hn w hw v

theorem weightedTreeDegreeLaw {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hc : H.Connected) (hn : 2 ≤ Fintype.card V)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 < w e) : Nonempty (SupportDegreeLaw H w) :=
  degreeLaw_of_splits hc hn hw (excessPGF_splits H hc hn w hw)

end
end MWISTMLST.Upgrade.Internal
