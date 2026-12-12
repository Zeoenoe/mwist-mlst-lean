module

public import MWISTMLST.Upgrade.Stationary
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

private theorem slope_shift : MonotoneOn (fun x => slope x+x) (Set.Ici 0) := by
  have hd (x : ℝ) : HasDerivAt slope (-x*(x+2)*Real.exp (-(x+x^2/2))) x := by
    have h := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).mul
      (((hasDerivAt_id x).add (((hasDerivAt_id x).pow 2).div_const 2)).neg.exp)
    change HasDerivAt slope ((0+1)*Real.exp (-(x+x^2/2))+
      (1+x)*(Real.exp (-(x+x^2/2)) * -(1 + (2:ℝ)*x^(2-1:ℕ)*1/2))) x at h
    convert h using 1; ring
  have hder (x : ℝ) := (hd x).add (hasDerivAt_id' x)
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun x _ => (hder x).continuousAt.continuousWithinAt
  · exact fun x _ => (hder x).differentiableAt.differentiableWithinAt
  intro x hx
  have h : 0 ≤ x := interior_subset hx
  change 0 ≤ deriv (slope + fun x => x) x
  rw [(hder x).deriv,Real.exp_neg]
  have b : x*(x+2) ≤ Real.exp (x+x^2/2) := by
    let a := (x+x^2/2)/2
    have he : x+x^2/2 = a+a := by unfold a; ring
    rw [he,Real.exp_add]
    have ha : 0 ≤ a := by unfold a; positivity
    have hj := mul_self_le_mul_self (show 0 ≤ a+1 by linarith) (Real.add_one_le_exp a)
    have := sq_nonneg (a-1)
    unfold a at *
    nlinarith
  have hpos := Real.exp_pos (x+x^2/2)
  have k := mul_le_mul_of_nonneg_right b (inv_pos.mpr hpos).le
  rw [mul_inv_cancel₀ hpos.ne'] at k
  linarith

theorem phi_lower {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    phi s + slope s*(t-s) - (t-s)^2/2 ≤ phi t := by
  let f := fun x => phi x + x^2/2
  have df (x : ℝ) : HasDerivAt f (slope x+x) x := by
    have h := (derivPhi x).add (((hasDerivAt_id' x).pow 2).div_const 2)
    convert h using 1
    norm_num
  have d : Differentiable ℝ f := fun x => (df x).differentiableAt
  rcases le_total s t with h | h
  · have b := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv d.continuous.continuousOn
      d.differentiableOn (C := slope s+s) (fun x hx => by
        have h' := (interior_subset hx : x ∈ Set.Icc s t).1
        rw [(df x).deriv]; exact slope_shift hs (hs.trans h') h')
      s ⟨le_rfl,h⟩ t ⟨h,le_rfl⟩ h
    unfold f at b; linarith
  · have b := (convex_Icc t s).image_sub_le_mul_sub_of_deriv_le d.continuous.continuousOn
      d.differentiableOn (C := slope s+s) (fun x hx => by
        have h' := (interior_subset hx : x ∈ Set.Icc t s)
        rw [(df x).deriv]; exact slope_shift (ht.trans h'.1) hs h'.2)
      t ⟨le_rfl,h⟩ s ⟨h,le_rfl⟩ h
    unfold f at b; linarith

end
end MWISTMLST.Upgrade.Internal
