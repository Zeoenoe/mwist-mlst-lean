module

public import MWISTMLST.Upgrade.Quad
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace.Quad
open MLST
noncomputable section

def tripleModel (a i j k l : ℝ) : Quad := ⟨a+k+l,
   a+j+l,
   a+j+k,
   a+i+l,
   a+i+k,
   a+i+j,
   a+l,
   a+k,
   a+j,
   a+i,
   a⟩

def pairModel (a b : ℝ) : Quad := ⟨b,
   a,
   a,
   a,
   a,
   a,
   a,
   a,
   a,
   a,
   a⟩

theorem triple_valid {a i j k l : ℝ} (ha : 0 ≤ a) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (bound : a+(i+j+k+l) ≤ 1) :
    (tripleModel a i j k l).cap.Valid := by
  simp only [tripleModel,cap]
  constructor <;> constructor <;> linarith

theorem pair_valid {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (pairModel a b).cap.Valid := by
  simp only [pairModel,cap]
  constructor <;> constructor <;> linarith

theorem pair_eval (a b : ℝ) : (pairModel a b).cap.eval = localP4 a b := by
  simp only [pairModel,cap,eval,localP4]
  ring

private theorem taylor (x r : ℝ) (hx : 0 < x) (hr : 0 < r) :
    1/r - 1/x - (x-r)/x^2 = (x-r)^2 * (1/(r*x^2)) := by
  field_simp

private theorem lower (x r : ℝ) (hx : 0 < x) (hr : 0 < r) (hr2 : r ≤ 2) :
    (x-r)^2*(1/(2*x^2)) ≤ 1/r - 1/x - (x-r)/x^2 := by
  rw [taylor x r hx hr]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right hr2 (sq_nonneg _))) (sq_nonneg _)

private theorem upper (x z r : ℝ) (hx : 0 < x) (hz : x ≤ z) (hr : 1 ≤ r) :
    1/r - 1/z - (z-r)/z^2 ≤ (z-r)^2*(2*(1/(2*x^2))) := by
  rw [taylor z r (by linarith) (by linarith)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [show 2*(1/(2*x^2)) = 1/x^2 by ring]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith only [sq_le_sq₀ hx.le (hx.le.trans hz) |>.mpr hz,
    mul_le_mul_of_nonneg_right hr (sq_nonneg z)]

/- The six pair deviations have twice the total squared deviation of
the four triples. Reciprocal remainders therefore pay for averaging
the four one-miss clocks. -/
set_option maxHeartbeats 1600000 in
theorem triple_eval {a i j k l : ℝ} (ha : 0 ≤ a) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (bound : a+(i+j+k+l) ≤ 1) :
    localH4 a (i+j+k+l) ≤ (tripleModel a i j k l).cap.eval := by
  let s := i+j+k+l
  let x := 2-a-s/2
  let z := 3-2*a-5*s/4
  have hx : 0 < x := by unfold x s; linarith
  have hz : x ≤ z := by unfold x z s; linarith
  have hab := lower x (2-(a+k+l)) hx (by linarith) (by linarith)
  have hac := lower x (2-(a+j+l)) hx (by linarith) (by linarith)
  have had := lower x (2-(a+j+k)) hx (by linarith) (by linarith)
  have hbc := lower x (2-(a+i+l)) hx (by linarith) (by linarith)
  have hbd := lower x (2-(a+i+k)) hx (by linarith) (by linarith)
  have hcd := lower x (2-(a+i+j)) hx (by linarith) (by linarith)
  have habc := upper x z (3-2*a-s-l) hx hz (by unfold s; linarith)
  have habd := upper x z (3-2*a-s-k) hx hz (by unfold s; linarith)
  have hacd := upper x z (3-2*a-s-j) hx hz (by unfold s; linarith)
  have hbcd := upper x z (3-2*a-s-i) hx hz (by unfold s; linarith)
  have eq : (tripleModel a i j k l).cap.eval =
      (1/(2-(a+k+l)) + 1/(2-(a+j+l)) + 1/(2-(a+j+k)) + 1/(2-(a+i+l)) + 1/(2-(a+i+k)) + 1/(2-(a+i+j))) -
      (1/(3-2*a-s-l) + 1/(3-2*a-s-k) + 1/(3-2*a-s-j) + 1/(3-2*a-s-i)) +
        1/(4-3*a-2*s) := by simp only [s,tripleModel,cap,eval]; ring
  rw [eq]
  change 6/x-4/z+1/(4-3*a-2*s) ≤ _
  simp only [div_eq_mul_inv,x,z,s] at hab hac had hbc hbd hcd habc habd hacd hbcd ⊢
  linear_combination hab + hac + had + hbc + hbd + hcd + habc + habd + hacd + hbcd

end
end MWISTMLST.Upgrade.Leaf.PieceRace.Quad
