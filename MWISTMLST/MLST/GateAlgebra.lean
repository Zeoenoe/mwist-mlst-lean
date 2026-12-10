module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The uniform two-witness denominator bound (Section 7) -/

@[expose] public section
namespace MWISTMLST.MLST

/-- Replacing the two gate masses by a common upper bound is valid because
the possible increase of their union is at most the sum of their increases. -/
theorem two_gate_uniform_bound {x y z q d b₀ b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxq : x ≤ q) (hyq : y ≤ q) (hxz : x ≤ z) (hyz : y ≤ z)
    (hxy : x + y - d - 1 - b₀ ≤ z) (hb : b₀ ≤ b) (hb1 : b ≤ 1) :
    2/q - 1/((2-b) * max q (2*q-d-1-b)) ≤ 1/x + 1/y - 1/((2-b₀)*z) := by
  let Q := max q (2*q-d-1-b)
  have hq := hx.trans_le hxq
  have hz := hx.trans_le hxz
  have hp : q ≤ Q := le_max_left .. 
  have hQ := hq.trans_le hp
  have hc : 0 < 2-b := by linarith
  have hc' : 0 < 2-b₀ := by linarith
  have hbound : Q-z ≤ (q-x)+(q-y) := by
    dsimp [Q]
    rw [sub_le_iff_le_add,max_le_iff]
    constructor <;> linarith
  have step (u : ℝ) (hu : 0 < u) (huq : u ≤ q) (huz : u ≤ z) :
      (q-u) / ((2-b)*z*Q) ≤ 1/u - 1/q := by
    have hden : u*q ≤ (2-b)*z*Q := by
      calc
        u*q ≤ z*Q := mul_le_mul huz hp hq.le hz.le
        _ = 1*(z*Q) := by ring
        _ ≤ _ := by rw [mul_assoc]; gcongr; linarith
    calc
      _ ≤ (q-u)/(u*q) := div_le_div_of_nonneg_left (sub_nonneg.mpr huq) (by positivity) hden
      _ = _ := by field_simp
  have ri : 1/((2-b)*z) - 1/((2-b)*Q) ≤ (1/x-1/q)+(1/y-1/q) := by
    calc
      _ = (Q-z)/((2-b)*z*Q) := by field_simp
      _ ≤ ((q-x)+(q-y))/((2-b)*z*Q) := by gcongr
      _ ≤ _ := by rw [add_div]; exact add_le_add (step x hx hxq hxz) (step y hy hyq hyz)
  have corr : 1/((2-b₀)*z) ≤ 1/((2-b)*z) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  change 2/q - 1/((2-b)*Q) ≤ _
  rw [show (2 : ℝ)/q = 1/q+1/q by ring]
  linarith only [ri,corr]

end MWISTMLST.MLST
