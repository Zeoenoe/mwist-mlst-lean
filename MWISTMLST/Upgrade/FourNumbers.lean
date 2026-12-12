module

public import MWISTMLST.Upgrade.ThreeColumn
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open MLST
noncomputable section

def gamma4 (b : ℝ) := 5*(1-b)/(4*(2-b))
def extra4 (b : ℝ) := 2/((2-b)*(3-b)*(4-b))-1/12

/-- Squaring a rational minorant avoids a floating-point check of
the small gap above 22/9. -/
theorem four_polynomial {k z : ℝ} (hk : 0 ≤ k) (hu : k ≤ 1) (hz : 0 < z) :
    7/12 + 1/900 ≤
      (13-5*k)/8*z + 1/(18*z) + k*(1+20*k)*(13+5*k)/1512 := by
  let p := (36-7*k-k^2)/10
  let q := p + 4/725
  have kp : 0 ≤ k^3 := by positivity
  have kr := mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hu)
  have ks := mul_nonneg kp (sub_nonneg.mpr hu)
  have gap : p^2 + 1/25 ≤ 13-5*k := by
    unfold p
    nlinarith only [hk,kr,ks,sq_nonneg k]
  have upper : p ≤ 18/5 := by unfold p; linarith only [hk,sq_nonneg k]
  have sq : q^2 ≤ 13-5*k := by unfold q; nlinarith only [gap,upper]
  have am : q/6 ≤ (13-5*k)/8*z + 1/(18*z) := by
    rw [add_comm (_/8*z) _,← sub_le_iff_le_add,le_div_iff₀ (by positivity : (0:ℝ)<18*z)]
    nlinarith only [sq_nonneg (3*q*z-2),mul_le_mul_of_nonneg_right sq (sq_nonneg z)]
  have rest : 1/5040 ≤ p/6 + k*(1+20*k)*(13+5*k)/1512 - 7/12 := by
    unfold p
    nlinarith only [sq_nonneg (2*1449*(k-1/4)-495/4),mul_nonneg hk (sq_nonneg (k-1/4))]
  unfold q at am
  linarith only [am,rest]

theorem four_floor {b d : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) (hd : 0 < d) :
    22/9 + 1/900 ≤ 23/12 + (1-32*gamma4 b/21)*extra4 b +
      (1+gamma4 b)*d/(2+d) + 1/(9*d) := by
  let k := b/(2-b)
  have pb : 0 < 2-b := by linarith
  have k0 : 0 ≤ k := div_nonneg hb pb.le
  have k1 : k ≤ 1 := (div_le_iff₀ pb).mpr (by linarith)
  have gamma : gamma4 b = 5*(1-k)/8 := by unfold k gamma4; field_simp; ring
  have bk : b = 2*k/(1+k) := by unfold k; field_simp; ring
  have ek : extra4 b = k*(13+5*k)/72 +
      k^2*(1-k)*(7+5*k)/(72*(6+5*k+k^2)) := by
    unfold extra4
    rw [sub_eq_iff_eq_add]
    field_simp (disch := first | positivity | linarith)
    rw [bk]
    field_simp
    ring
  have dk : (1-32*gamma4 b/21)*extra4 b ≥ k*(1+20*k)*(13+5*k)/1512 := by
    rw [gamma,ek]
    have hk := sub_nonneg.mpr k1
    have p : 0 ≤ k^2*(1-k)*(7+5*k)/(72*(6+5*k+k^2)) := by positivity
    have m := mul_nonneg (show 0 ≤ 1-32*(5*(1-k)/8)/21 by linarith) p
    linarith only [m]
  have low := four_polynomial k0 k1 (show 0 < d/(2+d) by positivity)
  have e1 : 1/(18*(d/(2+d))) = 1/(9*d) + 1/18 := by field_simp; ring
  have e2 : (13-5*k)/8*(d/(2+d)) = (1+gamma4 b)*d/(2+d) := by rw [gamma]; ring
  rw [e1,e2] at low
  linarith only [dk,low]

theorem four_scalar {a w b d within cross : ℝ}
    (ha : 0 ≤ a) (aw : a ≤ w) (wd : w ≤ d) (hd : 0 < d) (hd1 : d ≤ 1)
    (hb : 0 ≤ b) (hu : b ≤ 1)
    (h : 23/12 + 4*a/9 + 7*w/24 ≤ within)
    (p : 23/12 + a/2 + extra4 b ≤ within)
    (g : (d-a+(d-w)*gamma4 b)/(2+d) ≤ cross) :
    22/9 + 1/900 ≤ within + cross + 1/(9*d) := by
  have pb : 0 < 2-b := by linarith
  have gp : 0 ≤ gamma4 b := div_nonneg (by linarith) (by linarith)
  have gu : gamma4 b ≤ 5/8 := (div_le_iff₀ (by linarith : (0:ℝ)<4*(2-b))).mpr (by linarith)
  have den : 0 < 2+d := by positivity
  rcases le_or_gt d (1/4) with small|big
  · have c : (d-a)/(2+d) ≤ cross :=
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr wd) gp)) den.le).trans g
    have lo : 5/9 ≤ d/(2+d)+1/(9*d) := by
      field_simp
      nlinarith only [small, mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 2-4*d by linarith)]
    have al : a/(2+d) ≤ a/2 := div_le_div_of_nonneg_left ha (by norm_num) (by linarith)
    rw [sub_div] at c
    linarith only [lo,al,c,h,aw,ha]
  have alpha : 0 ≤ 1-32*gamma4 b/21 := by linarith
  have av : a/(2+d) ≤ 4*a/9 :=
    (div_le_iff₀ den).mpr (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr big.le)])
  have wv : w*gamma4 b/(2+d) ≤ 4*w*gamma4 b/9 :=
    (div_le_iff₀ den).mpr (by nlinarith only [mul_nonneg (mul_nonneg (ha.trans aw) gp) (sub_nonneg.mpr big.le)])
  have e : (d-a+(d-w)*gamma4 b)/(2+d) =
      (1+gamma4 b)*d/(2+d)-a/(2+d)-w*gamma4 b/(2+d) := by ring
  rw [e] at g
  have e1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 32*gamma4 b/21 by positivity)
  have e2 := mul_le_mul_of_nonneg_left p alpha
  linarith only [four_floor hb hu hd,av,wv,g,e1,e2,mul_nonneg alpha ha]

end
end MWISTMLST.Upgrade.Leaf.PieceRace
