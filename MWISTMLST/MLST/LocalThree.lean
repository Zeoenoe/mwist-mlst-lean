module

public import MWISTMLST.MLST.LocalScoringAlgebraDefs
import Mathlib.Tactic

/-! # Appendix A.4. Three-child scoring inequalities -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

/-- Two-term Cauchy--Schwarz in quotient form. -/
theorem local_cauchy (x y p q : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (p+q)^2/(x+y) ≤ p^2/x + q^2/y := by
  have he : (p^2/x + q^2/y)*(x+y) - (p+q)^2 = (p*y-q*x)^2/(x*y) := by
    field_simp
    ring
  apply (div_le_iff₀ (add_pos hx hy)).2
  exact sub_nonneg.mp (he ▸ div_nonneg (sq_nonneg _) (mul_pos hx hy).le)

/-- Large-overlap case for three children. -/
theorem local_three_large_sharp {a b d ν : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (ha : 0 ≤ a)
    (had : a ≤ d) (_hab : a ≤ b) (hb : b ≤ 1) (half : 1 / 2 ≤ b)
    (hscore : localP3 a b + (d - a) / (2 + d - a) ≤ ν) : 5 / 3 + 1/1800 ≤ ν + 1 / (9 * d) := by
  have hA : 0 < 2-a := by linarith
  have hB : 0 < 2-b := by linarith
  have hC : 0 < 3-a-b := by linarith
  have hD : 0 < 5/2-a := by linarith
  have pair (u : ℝ) (hu : 0 < 2-u) (hu' : 0 < 3-a-u) :
      1/(2-u)-1/(3-a-u) = (1-a)/((2-u)*(3-a-u)) := by field_simp; ring
  have mono : 2/3 - 1/(5/2-a) ≤ 1/(2-b)-1/(3-a-b) := by
    rw [pair b hB hC]
    have p := pair (1/2) (by norm_num) (by linarith)
    have he : 3-a-1/2 = 5/2-a := by ring
    rw [he] at p
    norm_num at p
    rw [one_div (5/2-a),p]
    apply div_le_div_of_nonneg_left (by linarith) (mul_pos hB hC)
    exact mul_le_mul (by linarith) (by linarith) hC.le (by norm_num)
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hsr := Real.sqrt_nonneg (2:ℝ)
  have hcw := local_cauchy d (2-a) (1/3) (Real.sqrt 2-1/3) hd hA
  have eq1 : ((1/3 + (Real.sqrt 2 - 1/3))^2)/(d+(2-a)) = 2/(2+d-a) := by
    congr 1 <;> nlinarith
  have eq2 : (1/3:ℝ)^2/d = 1/(9*d) := by field_simp; ring
  rw [eq1,eq2] at hcw
  have leftover : 1/(5/2-a) + 1/1800 ≤ (2-(Real.sqrt 2-1/3)^2)/(2-a) := by
    have part : 1/(5/2-a) ≤ (4/5)/(2-a) := (div_le_div_iff₀ hD hA).mpr (by linarith)
    have extra : (1:ℝ)/1800 ≤ (1/100)/(2-a) := (le_div_iff₀ hA).mpr (by linarith)
    refine (add_le_add part extra).trans ?_
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hA.le
    have low : 7/5 ≤ Real.sqrt 2 := by nlinarith
    nlinarith
  have single : (d-a)/(2+d-a) = 1-2/(2+d-a) := by
    field_simp [show 2+d-a ≠ 0 by linarith]; ring
  rw [single] at hscore
  unfold localP3 at hscore
  rw [sub_div] at leftover
  linarith

theorem local_three_large {a b d ν : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (ha : 0 ≤ a)
    (had : a ≤ d) (_hab : a ≤ b) (hb : b ≤ 1) (half : 1 / 2 ≤ b)
    (hscore : localP3 a b + (d - a) / (2 + d - a) ≤ ν) : 5 / 3 ≤ ν + 1 / (9 * d) := by
  linarith only [local_three_large_sharp hd hd1 ha had _hab hb half hscore]

/-- The reciprocal expansions in the three-child one-miss estimate. -/
theorem local_I3 {a s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb : 2 * a + s ≤ 5 / 4) :
    7/6+19*a/36-s/9+3*a^2/8-(2*a+s)^2/15 ≤ 3/(2-a)-1/(3-(2*a+s)) := by
  let β := 2*a+s
  have qa : 0 < 2-a := by linarith
  have qb : 0 < 3-β := by dsimp [β]; linarith
  have e1 : 3/(2-a) = 3/2+3*a/4+3*a^2/8+3*a^3/(8*(2-a)) := by field_simp; ring
  have e2 : 1/(3-β) = 1/3+β/9+β^2/(9*(3-β)) := by field_simp; ring
  have le : β^2/(9*(3-β)) ≤ β^2/15 := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    dsimp [β]
    linarith
  have pos : 0 ≤ 3*a^3/(8*(2-a)) := by positivity
  change _ ≤ 3/(2-a)-1/(3-β)
  rw [e1,e2]
  dsimp [β] at *
  linarith

/-- The tangent minorant for the one-miss Cauchy coefficient. -/
theorem local_A3 {a R : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hR : 0 ≤ R) :
    13/18+7*a/24-7*R/36 ≤ (1+1/Real.sqrt (2-a))^2/(4-a+R) := by
  have hA : 0 < 2-a := by linarith
  have hr := Real.sq_sqrt hA.le
  have hs := Real.sqrt_pos.mpr hA
  have hl : 25/36+a/8 ≤ 1/Real.sqrt (2-a) := by
    apply (le_div_iff₀ hs).mpr
    have small : ((25/36+a/8)*Real.sqrt (2-a))^2 ≤ 1 := by
      rw [mul_pow,hr]
      nlinarith [sq_nonneg a,pow_nonneg ha 3]
    nlinarith [sq_nonneg ((25/36+a/8)*Real.sqrt (2-a)-1)]
  have inv : 1/2+a/4 ≤ 1/(2-a) := by apply (le_div_iff₀ hA).mpr; nlinarith [sq_nonneg a]
  have e : (1/Real.sqrt (2-a))^2 = 1/(2-a) := by rw [div_pow,hr,one_pow]
  have tangent : 26/9+a/2 ≤ (1+1/Real.sqrt (2-a))^2 := by nlinarith only [hl,e,inv]
  apply (le_div_iff₀ (by linarith)).mpr
  apply le_trans _ tangent
  nlinarith [sq_nonneg (R-5*a/4),mul_nonneg ha (show 1/2-a ≥ 0 by linarith)]

/-- The two-miss gate coefficient, including the quadratic discriminant at zero. -/
theorem local_T3 {a d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hd : 0 < d) (hd' : d ≤ 1) :
    25/36-d/4+5*a/72 ≤ 2/(2-a+d)-2/(3*(5/2+d-2*a)) := by
  have q : 0 < 2-a+d := by linarith
  have p : 0 < 5/2+d-2*a := by linarith
  have q0 : 0 < 2+d := by linarith
  have p0 : 0 < 5/2+d := by linarith
  have p1 : 0 < 2*d+5 := by linarith
  have p2 : 0 < d+2 := by linarith
  have base : 25/36-d/4 ≤ 2/(2+d)-2/(3*(5/2+d)) := by
    have e : 2/(2+d)-2/(3*(5/2+d))-(25/36-d/4) =
        (14-39*d+31*d^2+18*d^3)/(36*(d+2)*(2*d+5)) := by field_simp; ring
    apply sub_nonneg.mp
    rw [e]
    apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg (62*d-39),pow_nonneg hd.le 3]
  have inc : (2/(2-a+d)-2/(3*(5/2+d-2*a))) - (2/(2+d)-2/(3*(5/2+d))) =
      a*(2/((2-a+d)*(2+d))-4/(3*((5/2+d-2*a)*(5/2+d)))) := by
    field_simp (disch := linarith)
    ring
  have den := mul_le_mul (show 2-a+d ≤ 5/2+d-2*a by linarith)
    (show 2+d ≤ 5/2+d by linarith) q0.le p.le
  have e : 4/(3*((5/2+d-2*a)*(5/2+d))) ≤ (4/3)/((2-a+d)*(2+d)) := by
    rw [show 4/(3*((5/2+d-2*a)*(5/2+d))) = (4/3)/((5/2+d-2*a)*(5/2+d)) by rw [div_div]]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos q q0) den
  have qle := mul_le_mul (show 2-a+d ≤ 3 by linarith) (show 2+d ≤ 3 by linarith)
    q0.le (by norm_num)
  have le : 5/72 ≤ (2-4/3)/((2-a+d)*(2+d)) := by
    apply (le_div_iff₀ (mul_pos q q0)).mpr
    linarith
  rw [sub_div] at le
  have := mul_le_mul_of_nonneg_left (show 5/72 ≤
    2/((2-a+d)*(2+d))-4/(3*((5/2+d-2*a)*(5/2+d))) by linarith) ha
  linarith

/-- Quadratic reciprocal minorant used at both endpoints in Table A.4. -/
theorem local_recip_endpoint {d d₀ : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (h₀ : 0 < d₀) :
    (2*d₀-d+(d-d₀)^2)/(9*d₀^2) ≤ 1/(9*d) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg (d-d₀))]

/-- The numerator quadratics at the endpoints `a = 0` and `a = d` have
discriminants `-180` and `-12375`, respectively. Completing their squares
proves both lower bounds. -/
private theorem endpoint3 {a d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (ha : 0 ≤ a) (had : a ≤ d) :
    5/3 ≤ 7/6+25*d/36-d^2/4+(7*d-3)*a/24-2*(d/18-1/12)^2+1/(9*d) := by
  have left := local_recip_endpoint hd hd1 (by norm_num : (0:ℝ)<1/2)
  have right := local_recip_endpoint hd hd1 (by norm_num : (0:ℝ)<4/9)
  have hl : 0 ≤ 122*d^2-114*d+27 := by nlinarith only [sq_nonneg (244*d-114)]
  have hr : 0 ≤ 775*d^2-615*d+126 := by nlinarith only [sq_nonneg (1550*d-615)]
  by_cases slope : 0 ≤ 7*d-3
  · linear_combination left + (mul_nonneg slope ha)/24 + hl/648
  · linear_combination right + (mul_nonneg (show 0 ≤ 3-7*d by linarith) (sub_nonneg.mpr had))/24 +
      hr/1296

/-- Small-overlap case for three children, with unaveraged one-miss masses. -/
theorem local_three_small_estimate {a d ν : ℝ} {t : Fin 3 → ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : 0 ≤ a) (ht : ∀ i, 0 ≤ t i) (hsum : a + ∑ i, t i ≤ d)
    (hpair : 3 * a + ∑ i, t i ≤ 3 / 2)
    (hscore : localWithin3 a t + localCross3 a d t ≤ ν) :
      7/6+25*d/36-d^2/4+(7*d-3)*a/24-2*(d/18-1/12)^2 ≤ ν := by
  let s := ∑ i, t i
  let R := d-a-s
  have s0 : 0 ≤ s := sum_nonneg fun i _ => ht i
  change a+s ≤ d at hsum
  change 3*a+s ≤ 3/2 at hpair
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hA : a ≤ 1/2 := by linarith
  have hB : 2*a+s ≤ 5/4 := by linarith
  have apos : 0 < 2-a := by linarith
  have hr := Real.sq_sqrt apos.le
  have hrpos := Real.sqrt_pos.mpr apos
  let A := (1+1/Real.sqrt (2-a))^2/(4-a+R)
  have entry (i : Fin 3) : 1/(2-a)+t i*A ≤ 1/(2-a-t i)+t i/(2+R+t i) := by
    have hti : t i ≤ s := single_le_sum (fun j _ => ht j) (mem_univ i)
    have u : 0 < 2-a-t i := by linarith
    have v : 0 < 2+R+t i := by linarith [ht i]
    have c := local_cauchy (2-a-t i) (2+R+t i) (1/Real.sqrt (2-a)) 1 u v
    rw [show 2-a-t i+(2+R+t i)=4-a+R by ring,
      show 1/Real.sqrt (2-a)+1=1+1/Real.sqrt (2-a) by ring,div_pow,hr,one_pow] at c
    change A ≤ _ at c
    have e : 1/(2-a)+t i*((1/(2-a))/(2-a-t i)+1/(2+R+t i)) =
        1/(2-a-t i)+t i/(2+R+t i) := by field_simp; ring
    rw [← e]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left c (ht i))
  have sum := sum_le_sum (s := univ) (fun i _ => entry i)
  simp only [sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at sum
  change 3*(1/(2-a))+s*A ≤ _ at sum
  have i3 := local_I3 ha hA hB
  have a3 := mul_le_mul_of_nonneg_left (local_A3 ha hA hR) s0
  have t3 := mul_le_mul_of_nonneg_left (local_T3 ha hA hd hd1) hR
  change _ ≤ s*A at a3
  change (∑ i, 1/(2-a-t i)) - 1/(3-2*a-s) + ((∑ i, t i/(2+R+t i)) +
    R*(2/(2-a+d)-2/(3*(5/2+d-2*a)))) ≤ ν at hscore
  rw [show 3-(2*a+s)=3-2*a-s by ring] at i3
  dsimp only [R] at *
  have sq := sq_nonneg (s+a/2+4*(d/18-1/12))
  have coll : (7/6+19*a/36-s/9+3*a^2/8-(2*a+s)^2/15) +
      s*(13/18+7*a/24-7*(d-a-s)/36) + (d-a-s)*(25/36-d/4+5*a/72) ≤ ν := by
    linear_combination hscore + sum + i3 + a3 + t3
  have ease : 7/6+25*d/36-d^2/4+(7*d-3)*a/24-2*(d/18-1/12)^2 ≤ ν := by
    nlinarith only [coll,sq,sq_nonneg a,mul_nonneg ha s0,sq_nonneg s]
  exact ease

theorem local_three_small {a d ν : ℝ} {t : Fin 3 → ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : 0 ≤ a) (ht : ∀ i, 0 ≤ t i) (hsum : a + ∑ i, t i ≤ d)
    (hpair : 3 * a + ∑ i, t i ≤ 3 / 2)
    (hscore : localWithin3 a t + localCross3 a d t ≤ ν) : 5/3 ≤ ν + 1/(9*d) := by
  have had : a ≤ d := (le_add_of_nonneg_right (sum_nonneg fun i _ => ht i)).trans hsum
  linarith only [local_three_small_estimate hd hd1 ha ht hsum hpair hscore,endpoint3 hd hd1 ha had]

end
end MWISTMLST.MLST
