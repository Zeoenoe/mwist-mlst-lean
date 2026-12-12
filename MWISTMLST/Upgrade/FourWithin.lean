module

public import MWISTMLST.Upgrade.FourNumbers
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open MLST
noncomputable section

/-- Homogenize by a+s+u = 1. After clearing the three positive
denominators all nonzero coefficients of the difference are positive. -/
theorem four_h {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hw : a+s ≤ 1) :
    23/12+4*a/9+7*(a+s)/24 ≤ localH4 a s := by
  let u := 1-a-s
  have hu : 0 ≤ u := by unfold u; linarith
  have eq : a+s+u = 1 := by unfold u; ring
  have c : 0 < 4-3*a-2*s := by linarith
  have b : 0 < 3-2*a-5*s/4 := by linarith
  have x : 0 < 2-a-s/2 := by linarith
  have h : 0 ≤ (a+s+u)^2 *
      (6*(a+7*s/4+3*u)*(a+2*s+4*u) - 4*(a+3*s/2+2*u)*(a+2*s+4*u) +
        (a+3*s/2+2*u)*(a+7*s/4+3*u)) -
      (23*(a+s+u)/12+4*a/9+7*(a+s)/24)*(a+3*s/2+2*u)*(a+7*s/4+3*u)*(a+2*s+4*u) := by
    ring_nf
    positivity
  rw [eq, show a+7*s/4+3*u = 3-2*a-5*s/4 by linarith,
    show a+2*s+4*u = 4-3*a-2*s by linarith,show a+3*s/2+2*u = 2-a-s/2 by linarith] at h
  unfold localH4
  have x' : 0 < 2*(2-a)-s := by linarith
  have b' : 0 < 4*(3-a*2)-s*5 := by linarith
  have c' : 0 < 4-a*3-s*2 := by linarith
  field_simp
  linarith only [h]

set_option maxHeartbeats 2400000 in
private theorem p_poly (a v u : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v) (hu : 0 ≤ u) :
    let z := a+v+u
    let A := a+2*v+2*u
    let B := a+v+2*u
    let C := a+3*v+3*u
    let D := a+2*v+3*u
    let E := a+3*v+4*u
    let F := 2*a+2*v+3*u
    let G := 3*a+3*v+4*u
    0 ≤ z^2*(5*B*C*D*E*F*G + A*C*D*E*F*G - 2*A*B*D*E*F*G -
      2*A*B*C*E*F*G + A*B*C*D*F*G) - 2*z^4*A*C*D*E -
      (11*z/6+a/2)*A*B*C*D*E*F*G := by
  dsimp only
  ring_nf
  positivity

set_option maxHeartbeats 1200000 in
theorem four_p {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    23/12+a/2+extra4 b ≤ localP4 a b := by
  have h := p_poly a (b-a) (1-b) ha (sub_nonneg.mpr hab) (sub_nonneg.mpr hb)
  dsimp only at h
  rw [show a+(b-a)+(1-b) = 1 by ring,
      show a+2*(b-a)+2*(1-b) = 2-a by ring,
      show a+(b-a)+2*(1-b) = 2-b by ring,
      show a+3*(b-a)+3*(1-b) = 3-2*a by ring,
      show a+2*(b-a)+3*(1-b) = 3-a-b by ring,
      show a+3*(b-a)+4*(1-b) = 4-2*a-b by ring,
      show 2*a+2*(b-a)+3*(1-b) = 3-b by ring,
      show 3*a+3*(b-a)+4*(1-b) = 4-b by ring] at h
  have h1 : 0 < 2-a := by linarith
  have h2 : 0 < 2-b := by linarith
  have h3 : 0 < 3-2*a := by linarith
  have h4 : 0 < 3-a-b := by linarith
  have h5 : 0 < 4-2*a-b := by linarith
  have h6 : 0 < 3-b := by linarith
  have h7 : 0 < 4-b := by linarith
  unfold extra4 localP4
  have h3' : 0 < 3-a*2 := by linarith
  have h5' : 0 < 4-a*2-b := by linarith
  field_simp
  linarith only [h]

end
end MWISTMLST.Upgrade.Leaf.PieceRace
