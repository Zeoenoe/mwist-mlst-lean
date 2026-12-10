module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal

open Matrix Finset
open scoped ComplexConjugate

/-- Scaling some columns of a positive weighted Gram matrix by a nonreal scalar
cannot make the determinant vanish. Taking imaginary parts kills exactly the
marked coordinates of any proposed kernel vector. -/
theorem marked_gram_det_ne_zero {I E : Type*} [Fintype I] [Fintype E]
    [DecidableEq I] [DecidableEq E] (D : Matrix I E ℂ) (w : E → ℝ)
    (hw : ∀ e, 0 < w e) (P : E → Prop) [DecidablePred P] (z : ℂ) (hz : z.im ≠ 0)
    (base : ((D * diagonal (fun e => (w e : ℂ))) * Dᴴ).det ≠ 0) :
    ((D * diagonal (fun e => (w e : ℂ) * (if P e then z else 1))) * Dᴴ).det ≠ 0 := by
  intro hs
  obtain ⟨x,hx,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  let y := Dᴴ *ᵥ x
  let c := fun e => (w e : ℂ) * (if P e then z else 1)
  have h0 : D *ᵥ (diagonal c *ᵥ y) = 0 := by
    simpa only [y, c, Matrix.mulVec_mulVec, Matrix.mul_assoc] using h
  have hstar : star x ᵥ* D = star y := by simp [y, Matrix.star_mulVec]
  have dot := congrArg (fun t => star x ⬝ᵥ t) h0
  change star x ⬝ᵥ (D *ᵥ (diagonal c *ᵥ y)) = star x ⬝ᵥ (0 : I → ℂ) at dot
  rw [Matrix.dotProduct_mulVec, hstar, dotProduct_zero] at dot
  let a := fun e => w e * ‖y e‖ ^ 2
  have entry (e : E) : (star y e) * ((diagonal c *ᵥ y) e) =
      (a e : ℂ) * (if P e then z else 1) := by
    rw [Matrix.mulVec_diagonal]
    change conj (y e) * (c e * y e) = _
    calc
      _ = (conj (y e) * y e) * c e := by ring
      _ = _ := by rw [Complex.conj_mul']; simp [a,c]; ring
  change (∑ e, (star y e) * ((diagonal c *ᵥ y) e)) = 0 at dot
  simp_rw [entry] at dot
  have im := congrArg Complex.im dot
  have term (e : E) : ((a e : ℂ) * (if P e then z else 1)).im =
      (if P e then a e else 0) * z.im := by split_ifs <;> simp [Complex.mul_im]
  simp only [Complex.im_sum, term, Complex.zero_im, ← Finset.sum_mul] at im
  have ha := (mul_eq_zero.mp im).resolve_right hz
  have vanish (e : E) (he : P e) : y e = 0 := by
    have nonneg (j : E) : 0 ≤ (if P j then a j else 0) := by
      split_ifs <;> first | exact mul_nonneg (hw j).le (sq_nonneg _) | exact le_rfl
    have he0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp ha e (mem_univ e)
    rw [ite_eq_left he] at he0
    have := (mul_eq_zero.mp he0).resolve_left (hw e).ne'
    simpa using this
  apply base
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x,hx,?_⟩
  have hu : diagonal (fun e => (w e : ℂ)) *ᵥ y = diagonal c *ᵥ y := by
    funext e
    simp only [Matrix.mulVec_diagonal, c]
    by_cases he : P e
    · simp [he, vanish e he]
    · simp [he]
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc, y] using (congrArg (fun t => D *ᵥ t) hu).trans h0

end MWISTMLST.Upgrade.Internal
