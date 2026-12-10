module

public import MWISTMLST.MLST.LocalScoringAlgebraDefs
import Mathlib.Tactic

/-! # Appendix A.4. Four-child within-piece estimates -/
@[expose] public section
namespace MWISTMLST.MLST
noncomputable section

def localD4 (b : ℝ) := 2/((2-b)*(3-b)*(4-b))-1/12

/-- The partial fraction factorization for the averaged one-miss model. -/
theorem local_H4_bound {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (has : a + s ≤ 1) :
    23/12+4*a/9+7*(a+s)/24 ≤ localH4 a s := by
  let ω := a+s
  let θ := ω/(4-a-2*ω)
  have ho : 0 ≤ ω := add_nonneg ha hs
  have ho1 : ω ≤ 1 := has
  have ha1 : a ≤ 1 := by linarith
  have hq : 0 < 4-a-2*ω := by linarith
  have hA : 0 < 2-a := by linarith
  have h4 : 0 < 4-a := by linarith
  have ht : 0 ≤ θ := div_nonneg ho hq.le
  have htA : θ ≤ 1/(2-a) := by
    apply (div_le_div_iff₀ hq hA).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ho1) h4.le]
  have ht1 : θ ≤ 1 := htA.trans ((div_le_iff₀ hA).mpr (by linarith))
  have hta : 1-2*θ ≥ -a := by
    have le : 1/(2-a) ≤ (1+a)/2 := by
      apply (div_le_iff₀ hA).mpr
      nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
    linarith
  let R := (1+2*θ)*(23-10*θ+3*θ^2)/((1+θ)*(3+θ))
  let ψ := 1-(1-θ)^2/3
  have hψ : 0 ≤ ψ := by dsimp [ψ]; nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hψ1 : ψ ≤ 1 := by dsimp [ψ]; nlinarith [sq_nonneg (1-θ)]
  have q1 : 0 < 1+θ := by linarith
  have q3 : 0 < 3+θ := by linarith
  have fac : R-7-(1-2*θ)*ψ =
      θ*(1-θ)^2*(22-7*θ-2*θ^2)/(3*(1+θ)*(3+θ)) := by
    dsimp only [R,ψ]
    field_simp
    ring
  have hp : 0 ≤ 22-7*θ-2*θ^2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have rem := div_nonneg (mul_nonneg (mul_nonneg ht (sq_nonneg (1-θ))) hp)
    (show 0 ≤ 3*(1+θ)*(3+θ) by positivity)
  have hR : 7-a ≤ R := by
    nlinarith [mul_nonneg (show 0 ≤ 1-2*θ+a by linarith) hψ,
      mul_nonneg ha (sub_nonneg.mpr hψ1)]
  have eq : localH4 a s-23/12 =
      23*a/(12*(4-a))+(2*ω/(3*(4-a)^2))*R := by
    have u : 0 < 2-a-s/2 := by linarith
    have v : 0 < 3-2*a-5*s/4 := by linarith
    have w : 0 < 4-3*a-2*s := by linarith
    have qθ : θ*(4-a-2*ω)=ω := div_mul_cancel₀ _ hq.ne'
    dsimp only [localH4,R]
    field_simp (disch := linarith)
    dsimp [θ,ω]
    field_simp (disch := linarith)
    ring
  have wl : 7/24 ≤ 2*(7-a)/(3*(4-a)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg ha (show 0 ≤ 40-7*a by linarith)]
  have al : 4*a/9 ≤ 23*a/(12*(4-a)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg a]
  have scaled := mul_le_mul_of_nonneg_left hR (div_nonneg (by linarith : 0 ≤ 2*ω)
    (by positivity : 0 ≤ 3*(4-a)^2))
  have wbound := mul_le_mul_of_nonneg_left wl ho
  change 23/12+4*a/9+7*ω/24 ≤ _
  linear_combination -eq + scaled + wbound + al

private def pairIntegral (u x : ℝ) := 1/u-2/(u+x)+1/(u+2*x)

private theorem pair_difference {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    pairIntegral u 1 - pairIntegral u x =
      2*(1-x)*(1/((u+1)*(u+2)*(u+x)) + x/((u+2)*(u+x)*(u+2*x))) := by
  have h1 : 0 < u+1 := by linarith
  have h2 : 0 < u+2 := by linarith
  have h3 : 0 < u+x := by linarith
  have h4 : 0 < u+2*x := by linarith
  unfold pairIntegral
  norm_num
  field_simp
  ring

/-- The paired-child comparison. The loss at overlap b versus one is
largest when the common mass vanishes. -/
theorem local_P4_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    23/12+a/2+localD4 b ≤ localP4 a b := by
  let x := 1-a
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have u1 : 1 ≤ 2-b := by linarith
  have hu : 0 < 2-b := by linarith
  have pair : pairIntegral (2-b) 1 - pairIntegral (2-b) x ≤
      pairIntegral 1 1 - pairIntegral 1 x := by
    rw [pair_difference hu hx,pair_difference (by norm_num : (0:ℝ)<1) hx]
    gcongr
  have h1 : 0 < 2-a := by linarith
  have h2 : 0 < 3-2*a := by linarith
  have h3 : 0 < 3-a-b := by linarith
  have h4 : 0 < 4-2*a-b := by linarith
  have hb3 : 0 < 3-b := by linarith
  have hb4 : 0 < 4-b := by linarith
  have e (t : ℝ) (ht : 0 < 2-t) (ht3 : 0 < 3-a-t) (ht4 : 0 < 4-2*a-t) :
      localP4 a t - localP4 0 t =
        (5/(2-a)-2/(3-2*a) - (5/2-2/3)) +
        (pairIntegral (2-t) x - pairIntegral (2-t) 1) := by
    dsimp [localP4,pairIntegral,x]
    ring_nf
  have hbase : localP4 0 b = 23/12 + localD4 b := by
    dsimp [localP4,localD4]
    norm_num
    field_simp
    ring
  have edge : localP4 a 1 - localP4 0 1 - a/2 =
      a*(1+7*a-6*a^2)/(6*(2-a)*(3-2*a)) := by
    dsimp [localP4]
    norm_num
    field_simp (disch := linarith)
    ring
  have hp : 0 ≤ 1+7*a-6*a^2 := by nlinarith [mul_nonneg ha (show 0 ≤ 1-a by linarith)]
  have pos : 0 ≤ a*(1+7*a-6*a^2)/(6*(2-a)*(3-2*a)) := by positivity
  have eb := e b hu h3 h4
  have eo := e 1 (by norm_num) (by linarith) (by linarith)
  norm_num at eo
  linarith only [pos,edge,eb,eo,pair,hbase]

end
end MWISTMLST.MLST
