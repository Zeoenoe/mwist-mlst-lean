module

public import MWISTMLST.MLST.LocalThree
public import MWISTMLST.Upgrade.LeafGain

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
noncomputable section

/-- One two-child piece, in the light-parent case. -/
theorem twoChildPrice {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1/2) :
    1/(2-c) ≤ 1/(2-a)+(c-a)/(2+c-a) := by
  have den : 2+c-a ≤ (2-c)*(2-a) := by nlinarith [mul_nonneg ha (ha.trans hac)]
  have h := mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (show 0 < 2+c-a by linarith) den) (sub_nonneg.mpr hac)
  calc 1/(2-c) = 1/(2-a)+(c-a)*(1/((2-c)*(2-a))) := by
         field_simp (disch := linarith); ring
       _ ≤ _ := by simpa [div_eq_mul_inv] using add_le_add_right h (1/(2-a))

/-- Cycle-vertex price, including zero active mass and the switch at 1/2. -/
theorem ringPrice {c w U : ℝ} (hw : 0 ≤ w) (hwc : w ≤ c)
    (ordinary : 2/3*w+(c+w-1)/9 ≤ U)
    (light : c ≤ 1/2 → w/(2-c) ≤ U) :
    2/3*w+(c+w-1)/9+price*(1/2-1/150-c) ≤ U := by
  unfold price
  by_cases hc : c ≤ 1/2
  · have hp : 0 < 2-c := by linarith
    have hi : 1/(2-c) ≤ 7/9 := (div_le_iff₀ hp).mpr (by linarith)
    have hs := mul_nonneg (sub_nonneg.mpr hwc) (sub_nonneg.mpr hi)
    have hid : c/(2-c)-(2/3*c+(c+c-1)/9) = 2*(2*c-1)^2/(9*(2-c)) := by
      field_simp; ring
    have hq : 4/9*(1/2-c)^2 ≤ 2*(2*c-1)^2/(9*(2-c)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [mul_nonneg (hw.trans hwc) (sq_nonneg (1/2-c))]
    simp only [div_eq_mul_inv, one_mul] at hs hid hq ⊢
    have h := light hc
    rw [div_eq_mul_inv] at h
    nlinarith only [hs, hid, hq, h, sq_nonneg (1/2-c-2*(1/150))]
  · linarith

/-- The two endpoint quadratics retain enough surplus for three children. -/
theorem threeEndpoint {a d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : 0 ≤ a) (had : a ≤ d) :
    5/3 + 1/1800 ≤ 7/6+25*d/36-d^2/4+(7*d-3)*a/24-2*(d/18-1/12)^2+1/(9*d) := by
  have left := MLST.local_recip_endpoint hd hd1 (by norm_num : (0:ℝ)<1/2)
  have right := MLST.local_recip_endpoint hd hd1 (by norm_num : (0:ℝ)<4/9)
  have hl : 648/1800 ≤ 122*d^2-114*d+27 := by nlinarith only [sq_nonneg (244*d-114)]
  have hr : 1296/1800 ≤ 775*d^2-615*d+126 := by nlinarith only [sq_nonneg (1550*d-615)]
  by_cases h : 0 ≤ 7*d-3
  · linear_combination left + (mul_nonneg h ha)/24 + hl/648
  · linear_combination right + (mul_nonneg (show 0 ≤ 3-7*d by linarith) (sub_nonneg.mpr had))/24 + hr/1296

def harmonic : ℕ → ℝ
  | 0 => 0
  | n+1 => harmonic n + 1/((n:ℝ)+1)

theorem largeArity (k : ℕ) (hk : 16 ≤ k) :
    7*((k:ℝ)-1)/9+2/3+(k:ℝ)/1800 ≤ (k:ℝ)-harmonic k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [harmonic]
  | succ k hk ih =>
    have hk' : (16:ℝ) ≤ k := by exact_mod_cast hk
    have hi : 1/((k:ℝ)+1) ≤ 1/17 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [harmonic, Nat.cast_succ]; linarith

/-- Port witnesses lost in repair and leaf loss in the Petersen attachments. -/
theorem repairedSurplus {s ordinary witnesses q marks leaves : ℝ}
    {after kept : ℝ} (hq : q ≤ marks) (ho : ordinary-2*q-1 ≤ after)
    (hw : witnesses-2*q ≤ kept) (hexpand : 2+after+s+kept ≤ leaves) :
    1+s+ordinary+witnesses-4*marks ≤ leaves := by linarith

theorem attachmentLeaves {l d₂ d₃ : ℕ}
    (hv : l+d₂+d₃ = 11) (hd : l+2*d₂+3*d₃ = 21) : l ≤ 6 := by omega

end
end MWISTMLST.Upgrade.Leaf
