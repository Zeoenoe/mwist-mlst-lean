module

public import MWISTMLST.Upgrade.Internal

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
noncomputable section

theorem derivPhi (s : ℝ) : HasDerivAt phi (slope s) s := by
  have h := (hasDerivAt_const s (1 : ℝ)).sub
    (((hasDerivAt_id s).add (((hasDerivAt_id s).pow 2).div_const 2)).neg.exp)
  change HasDerivAt phi (0 - Real.exp (-(s+s^2/2)) * -(1 + (2:ℝ)*s^(2-1:ℕ)*1/2)) s at h
  convert h using 1
  unfold slope; ring

theorem slopeBounds {s : ℝ} (hs : 0 ≤ s) : 0 ≤ slope s ∧ slope s ≤ 1 := by
  refine ⟨mul_nonneg (by linarith) (Real.exp_pos _).le, ?_⟩
  rw [slope, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have h := Real.add_one_le_exp (s+s^2/2)
  linarith [sq_nonneg s]

theorem phi_le_self {s : ℝ} (hs : 0 ≤ s) : phi s ≤ s := by
  let g := fun x : ℝ => x-phi x
  have hg (x : ℝ) : HasDerivAt g (1-slope x) x := (hasDerivAt_id x).sub (derivPhi x)
  have hm : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => (hg x).continuousAt.continuousWithinAt
    · exact fun x _ => (hg x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hg x).deriv]
      exact sub_nonneg.mpr (slopeBounds (interior_subset hx : x ∈ Set.Ici 0)).2
  have h := hm (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) hs hs
  change 0-phi 0 ≤ s-phi s at h
  have hz : phi 0 = 0 := by norm_num [phi]
  linarith

theorem hit_exponential {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : s ≤ k) :
    1-Real.exp (-s) ≤ hit k s := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h : 1-s/k ≤ Real.exp (-s/k) := by
    convert Real.add_one_le_exp (-s/k) using 1; ring
  have h' := pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hk').mpr hs)) h k
  rw [← Real.exp_nat_mul, show (k:ℝ)*(-s/k) = -s by field_simp] at h'
  exact sub_le_sub_left h' 1

def scalarOK (k : ℕ) (s : ℝ) : Prop :=
  rho*phi s ≤ hit k s + eta*(slope s*((k:ℝ)-2*s-1))

theorem scalar_one {s : ℝ} (hs : 0 ≤ s) : scalarOK 1 s := by
  have h := mul_le_mul_of_nonneg_right (slopeBounds hs).2 hs
  have hp := phi_le_self hs
  unfold scalarOK hit rho eta
  push_cast
  simp only [div_one, pow_one]
  nlinarith

theorem scalar_small {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/25) :
    scalarOK k s := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hx := hit_exponential (by omega : 0 < k) (show s ≤ (k:ℝ) by linarith)
  have hi := one_div_le_one_div_of_le (show 0 < s+1 by linarith) (Real.add_one_le_exp s)
  rw [Real.exp_neg, ← one_div] at hx
  have hr : rho*s ≤ 1-1/(s+1) := by
    rw [show 1-1/(s+1) = s/(s+1) by field_simp (disch := linarith); ring]
    apply (le_div_iff₀ (by linarith)).mpr
    unfold rho; nlinarith [mul_nonneg hs (sub_nonneg.mpr hu)]
  have hc := mul_nonneg (slopeBounds hs).1 (show 0 ≤ (k:ℝ)-2*s-1 by linarith)
  unfold scalarOK rho eta at *
  linarith [phi_le_self hs]

theorem scalar_large {k : ℕ} {s : ℝ} (hs : 4 ≤ s) (hk : s ≤ k) :
    scalarOK k s := by
  have hk' : (0:ℝ) < k := by linarith
  have hbase := hit_exponential (by exact_mod_cast hk') hk
  have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ (4:ℝ) by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hexp
  have h20 : (20:ℝ) ≤ Real.exp s := by linarith [Real.exp_le_exp.mpr hs]
  have half : 8 ≤ s^2/2 := by nlinarith [sq_nonneg (s-4)]
  have h9 : (9:ℝ) ≤ Real.exp (s^2/2) := by linarith [Real.add_one_le_exp (s^2/2)]
  have sq : (1+s)^2 ≤ 4*Real.exp s := by
    have a : 1+s ≤ 2*Real.exp (s/2) := by linarith [Real.add_one_le_exp (s/2)]
    have b := pow_le_pow_left₀ (by linarith : 0 ≤ 1+s) a 2
    rw [mul_pow, pow_two (Real.exp (s/2)), ← Real.exp_add, show s/2+s/2=s by ring] at b
    linarith
  have corr : slope s * (s+1) ≤ 4/9 := by
    rw [slope, Real.exp_neg, Real.exp_add]
    have pos := mul_pos (Real.exp_pos s) (Real.exp_pos (s^2/2))
    rw [show (1+s)*(Real.exp s*Real.exp (s^2/2))⁻¹*(s+1) =
      (1+s)^2/(Real.exp s*Real.exp (s^2/2)) by ring]
    apply (div_le_iff₀ pos).mpr
    nlinarith only [sq,mul_nonneg (Real.exp_pos s).le (sub_nonneg.mpr h9)]
  have hc := mul_le_mul_of_nonneg_left (show -(s+1) ≤ (k:ℝ)-2*s-1 by linarith)
    (slopeBounds (by linarith : 0 ≤ s)).1
  rw [Real.exp_neg, ← one_div] at hbase
  have hφ : phi s ≤ 1 := by unfold phi; linarith [Real.exp_pos (-(s+s^2/2))]
  unfold scalarOK rho eta
  nlinarith only [hc, corr, hbase, hφ, one_div_le_one_div_of_le (by norm_num : (0:ℝ)<20) h20]

end
end MWISTMLST.Upgrade.Internal
