module

public import MWISTMLST.MLST.LocalThree
public import MWISTMLST.MLST.LocalFourWithin
import Mathlib.Tactic

/-! # Appendix A.4. Four-child cross scores and the shifted cubic -/
@[expose] public section
namespace MWISTMLST.MLST
noncomputable section

def localGamma (b : ℝ) := 5*(1-b)/(4*(2-b))

/-- Gain over the single witness from two missing children. -/
theorem local_gamma_bound {b d : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) :
    localGamma b/(2+d) ≤ 1/(2+d)-1/((2-b)*(3+d-b)) := by
  have q : 0 < 2+d := by linarith
  have p : 0 < 2-b := by linarith
  have r : 0 < 3+d-b := by linarith
  have eq : 1/(2+d)-1/((2-b)*(3+d-b)) =
      (1-b)/((2+d)*(2-b)) * (1+1/(3+d-b)) := by field_simp; ring
  have fourth : 1/4 ≤ 1/(3+d-b) := by apply (le_div_iff₀ r).mpr; linarith
  rw [eq,show localGamma b/(2+d)=(1-b)/((2+d)*(2-b))*(1+1/4) by
    unfold localGamma; field_simp (disch := linarith); ring]
  gcongr

/-- Positivity certificate for the cubic at the shift 1/4. -/
theorem local_shifted_cubic {x : ℝ} (hx : 0 ≤ x) :
    0 < 500*x^3+1199*x^2-817*x+126 := by
  let δ := x-1/4
  have e : 500*x^3+1199*x^2-817*x+126 = 9/2-495/4*δ+(1449+500*x)*δ^2 := by
    dsimp [δ]; ring
  have h : 0 < 4-124*|δ|+1400*δ^2 := by
    nlinarith only [sq_nonneg (2800*|δ|-124),sq_abs δ]
  rw [e]
  nlinarith only [h,le_abs_self δ,abs_nonneg δ,sq_nonneg δ,mul_nonneg hx (sq_nonneg δ)]

/-- Minorizing the square root on the unit interval gives the A.4 cubic. -/
theorem local_phi {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    7/12 ≤ Real.sqrt (13-5*x)/6 + x*(1+20*x)*(13+5*x)/1512 := by
  have h2 := Real.sq_sqrt (show 0 ≤ 13-5*x by linarith)
  have h0 := Real.sqrt_nonneg (13-5*x)
  have h3 : x^3 ≤ x^2 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)]
  have h4 : x^4 ≤ x^3 := by nlinarith [mul_nonneg (pow_nonneg hx 3) (sub_nonneg.mpr hx1)]
  have bound : (36-7*x-x^2)^2 ≤ 100*(13-5*x) := by nlinarith [sq_nonneg x]
  have root : (36-7*x-x^2)/10 ≤ Real.sqrt (13-5*x) := by
    by_contra! h
    nlinarith only [bound,h2,mul_pos (sub_pos.mpr h) (show
      0 < (36-7*x-x^2)/10 + Real.sqrt (13-5*x) by linarith)]
  nlinarith only [root,local_shifted_cubic hx]

/-- The transformed overlap variable simultaneously controls the two
coefficients of the convex combination in the four-child inequality. -/
theorem local_xi_bound {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    7/12 ≤ Real.sqrt (2*(1+localGamma b))/3+(1-32*localGamma b/21)*localD4 b := by
  let x := b/(2-b)
  have p : 0 < 2-b := by linarith
  have hx : 0 ≤ x := div_nonneg hb p.le
  have hx1 : x ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  have xp : 0 < 1+x := by linarith
  have xb : b = 2*x/(1+x) := by
    apply (eq_div_iff xp.ne').mpr
    have := div_mul_cancel₀ b p.ne'
    change x*(2-b) = b at this
    nlinarith only [this]
  have gam : localGamma b = 5*(1-x)/8 := by
    unfold localGamma x
    field_simp
    ring
  have den : 0 < 6+5*x+x^2 := by positivity
  have q1 : 0 < 2-(2*x/(1+x)) := xb ▸ p
  have q2 : 0 < 3-(2*x/(1+x)) := by rw [← xb]; linarith
  have q3 : 0 < 4-(2*x/(1+x)) := by rw [← xb]; linarith
  have gap : localD4 b-x*(13+5*x)/72 = x^2*(1-x)*(7+5*x)/(72*(6+5*x+x^2)) := by
    have b2 : 2-b=2/(1+x) := by rw [xb]; field_simp; ring
    have b3 : 3-b=(3+x)/(1+x) := by rw [xb]; field_simp; ring
    have b4 : 4-b=(4+2*x)/(1+x) := by rw [xb]; field_simp; ring
    rw [localD4,b2,b3,b4]
    field_simp (disch := positivity)
    ring
  have dlo : x*(13+5*x)/72 ≤ localD4 b := sub_nonneg.mp (gap ▸
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx1)) (by linarith))
      (by positivity))
  have sqeq : Real.sqrt (2*(1+localGamma b)) = Real.sqrt (13-5*x)/2 := by
    have hsn := Real.sqrt_nonneg (2*(1+localGamma b))
    have hxsn := Real.sqrt_nonneg (13-5*x)
    have h1 := Real.sq_sqrt (show 0 ≤ 2*(1+localGamma b) by rw [gam]; linarith)
    have h2 := Real.sq_sqrt (show 0 ≤ 13-5*x by linarith)
    apply (sq_eq_sq₀ hsn (by positivity)).mp
    rw [div_pow,h1,h2,gam]
    ring
  rw [sqeq,gam]
  have := mul_le_mul_of_nonneg_left dlo (show 0 ≤ 1-32*(5*(1-x)/8)/21 by linarith)
  nlinarith only [this,local_phi hx hx1]

/-- Two positive active masses in the small interval, compared by taking
the difference over a common positive denominator. -/
theorem local_four_small_antitone :
    AntitoneOn (fun d : ℝ => d / (2 + d) + 1 / (9 * d)) (Set.Ioc 0 (1 / 4)) := by
  intro x hx y hy hxy
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  have hprod : x*y ≤ (1/4:ℝ)*(1/4) := mul_le_mul hx' hy' hy.le (by norm_num)
  have hs : 0 ≤ (2+x)*(2+y)-18*x*y := by
    nlinarith only [hprod,hx,hy,mul_pos hx hy]
  have he : (x/(2+x)+1/(9*x))-(y/(2+y)+1/(9*y)) =
      (y-x)*((2+x)*(2+y)-18*x*y)/(9*x*y*(2+x)*(2+y)) := by
    field_simp (disch := positivity)
    ring
  exact sub_nonneg.mp (he ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) hs) (by positivity))

private theorem local_cross4_gamma {a s b d : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (had : a + s ≤ d) :
    (d-a)/(2+d)+(d-a-s)*(localGamma b/(2+d)) ≤ localCross4 a s b d := by
  unfold localCross4
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (local_gamma_bound hb0 hb1 hd hd1)
    (show 0 ≤ d-a-s by linarith))

/-- For `0 < d ≤ 1/4` the common-clock/one-miss bound already gives
a strict improvement over the four-child target. -/
theorem local_four_small {a s b d W ν : ℝ} (hd : 0 < d) (small : d ≤ 1 / 4)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (had : a + s ≤ d) (hab : a ≤ b) (hb : b ≤ 1)
    (hH : localH4 a s ≤ W) (hcross : W + localCross4 a s b d ≤ ν) :
    22 / 9 < ν + 1 / (9 * d) := by
  have d1 : d ≤ 1 := by linarith
  have H := (local_H4_bound ha hs (had.trans d1)).trans hH
  have gamma := local_cross4_gamma (ha.trans hab) hb hd d1 had
  have nonneg : 0 ≤ localGamma b := div_nonneg (by linarith) (by linarith)
  have extra := mul_nonneg (show 0 ≤ d-a-s by linarith)
    (div_nonneg nonneg (show 0 ≤ 2+d by linarith))
  have inv : a/(2+d) ≤ a/2 := div_le_div_of_nonneg_left ha (by norm_num) (by linarith)
  have endpoint : 5/9 ≤ d/(2+d)+1/(9*d) := calc
    (5:ℝ)/9 = (1/4)/(2+1/4)+1/(9*(1/4)) := by norm_num
    _ ≤ _ := local_four_small_antitone ⟨hd,small⟩ ⟨by norm_num,le_rfl⟩ small
  rw [sub_div] at gamma
  linarith only [endpoint,H,gamma,hcross,extra,inv,ha,hs]

/-- Four-child conclusion, combining the two explicit within-piece and
gate bounds from the clock and witness calculations. -/
theorem local_four {a s b d W ν : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (had : a + s ≤ d) (hab : a ≤ b) (hb : b ≤ 1)
    (hH : localH4 a s ≤ W) (hP : localP4 a b ≤ W)
    (hcross : W + localCross4 a s b d ≤ ν) : 22/9 ≤ ν+1/(9*d) := by
  let γ := localGamma b
  let q := 2+d
  have hq : 0 < q := by dsimp [q]; linarith
  have hb0 := ha.trans hab
  have hγ : 0 ≤ γ := div_nonneg (by linarith) (by linarith)
  have hγ1 : γ ≤ 5/8 := by
    apply (div_le_iff₀ (show 0 < 4*(2-b) by linarith)).mpr
    linarith
  have H := (local_H4_bound ha hs (had.trans hd1)).trans hH
  have P := (local_P4_bound ha hab hb).trans hP
  have gain := local_cross4_gamma hb0 hb hd hd1 had
  have bound : W+(d-a)/q+(d-a-s)*(γ/q) ≤ ν := by
    dsimp [γ,q]; linarith only [gain,hcross]
  by_cases small : d ≤ 1/4
  · exact (local_four_small hd small ha hs had hab hb hH hcross).le
  · let α := 32*γ/21
    have hα : 0 ≤ α := by dsimp [α]; positivity
    have hα1 : α ≤ 1 := by dsimp [α]; linarith
    have W1 := mul_le_mul_of_nonneg_left H hα
    have W2 := mul_le_mul_of_nonneg_left P (sub_nonneg.mpr hα1)
    have q9 : 1/q ≤ 4/9 := by apply (div_le_iff₀ hq).mpr; dsimp [q]; linarith
    have ab1 := mul_le_mul_of_nonneg_left q9 ha
    have ab2 := mul_le_mul_of_nonneg_left (show 1/q ≤ (1/2:ℝ) by linarith) ha
    have a1 := mul_le_mul_of_nonneg_left ab1 hα
    have a2 := mul_le_mul_of_nonneg_left ab2 (sub_nonneg.mpr hα1)
    have wt := mul_le_mul_of_nonneg_left q9 (mul_nonneg hγ (add_nonneg ha hs))
    have lower : 23/12+(1-α)*localD4 b+(1+γ)*(d/q) ≤ ν := by
      dsimp only [α] at *
      linear_combination W1 + W2 + a1 + a2 + wt + bound
    let z := d/q
    have hz : 0 < z := div_pos hd hq
    have hr := Real.sq_sqrt (show 0 ≤ 2*(1+γ) by linarith)
    have am : Real.sqrt (2*(1+γ))/3 ≤ (1+γ)*z + 1/(18*z) := by
      have e : ((1+γ)*z+1/(18*z))-Real.sqrt (2*(1+γ))/3 =
          (3*Real.sqrt (2*(1+γ))*z-1)^2/(18*z) := by
        have hsq := congrArg (fun t : ℝ => t*z^2) hr
        generalize he : Real.sqrt (2*(1+γ)) = c at hsq ⊢
        field_simp
        nlinarith only [hsq]
      apply sub_nonneg.mp
      rw [e]
      positivity
    have recip : 1/(18*z) = 1/(9*d)+1/18 := by
      dsimp [z,q]; field_simp; ring
    rw [recip] at am
    have xi := local_xi_bound hb0 hb
    change 7/12 ≤ Real.sqrt (2*(1+γ))/3+(1-α)*localD4 b at xi
    change 23/12+(1-α)*localD4 b+(1+γ)*z ≤ ν at lower
    linarith

end
end MWISTMLST.MLST
