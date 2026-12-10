module

public import MWISTMLST.Upgrade.Scalar
public import MWISTMLST.Upgrade.Compact4
public import MWISTMLST.Upgrade.CompactLow
public import MWISTMLST.Upgrade.CompactHigh

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
noncomputable section

private theorem unscale {k : ℕ} {s : ℝ}
    (h : 0 ≤ 987-10000*(1-s*((1/(k:ℚ):ℚ):ℝ))^k+
      (9013+490*(1+s)*((k:ℝ)-2*s-1))*Real.exp (-(s+s^2*0.5))) : scalarOK k s := by
  push_cast at h
  simp only [div_eq_mul_inv, one_mul] at h ⊢
  unfold scalarOK rho eta phi hit slope
  simp only [div_eq_mul_inv]
  norm_num at h ⊢
  linarith only [h]

/-- The manuscript's scalar bound for all integer arities and all real excess degrees. -/
theorem scalarBound (k : ℕ) (hk : 0 < k) (s : ℝ) (hs : 0 ≤ s) (hsk : s ≤ k) :
    scalarOK k s := by
  by_cases h4 : 4 ≤ s
  · exact scalar_large h4 hsk
  have hu : s ≤ 4 := by linarith
  by_cases h14 : 14 ≤ k
  · have h := compact14 s ⟨hs, hu⟩
    unfold P14 at h
    have hhit := hit_exponential hk hsk
    have hk' : (14:ℝ) ≤ k := by exact_mod_cast h14
    have hcmp := mul_le_mul_of_nonneg_left
      (show (14:ℝ)-2*s-1 ≤ (k:ℝ)-2*s-1 by linarith)
      (slopeBounds hs).1
    unfold scalarOK rho eta phi slope at *
    rw [show s^2*(0.5:ℝ) = s^2/2 by ring] at h
    nlinarith only [h, hhit, hcmp]
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scalar_one hs
  · exact unscale (compact2 s ⟨hs, by exact_mod_cast hsk⟩)
  · exact unscale (compact3 s ⟨hs, by exact_mod_cast hsk⟩)
  · exact unscale (compact4 s ⟨hs, hu⟩)
  · exact unscale (compact5 s ⟨hs, hu⟩)
  · exact unscale (compact6 s ⟨hs, hu⟩)
  · exact unscale (compact7 s ⟨hs, hu⟩)
  · exact unscale (compact8 s ⟨hs, hu⟩)
  · exact unscale (compact9 s ⟨hs, hu⟩)
  · exact unscale (compact10 s ⟨hs, hu⟩)
  · exact unscale (compact11 s ⟨hs, hu⟩)
  · exact unscale (compact12 s ⟨hs, hu⟩)
  · exact unscale (compact13 s ⟨hs, hu⟩)

/-- The rounding stage on support G returns a tree of the original graph.
Its benchmark is the optimum on the original graph, not the support optimum. -/
theorem round_on_support {V : Type*} [Fintype V] [DecidableEq V]
    {input G : SimpleGraph V} (hsub : G ≤ input) (hG : G.Connected) (w s : V → ℝ) (k : V → ℕ)
    (l : Sym2 V → ℝ) (hl : ∀ e, 0 < l e) (order : List (Sym2 V))
    (horder : ∀ e ∈ edges G, e ∈ order)
    (p : (v : V) → Fin (k v) → ℝ) (hp : ∀ v i, 0 ≤ p v i ∧ p v i ≤ 1)
    (hk : ∀ v, 0 < k v) (hs : ∀ v, 0 ≤ s v ∧ s v ≤ k v)
    (hw : ∀ v, 0 ≤ w v) (hnorm : ∑ v, w v = 1) {δ : ℝ}
    (hopt : 0 ≤ optInt input w) (htol : δ ≤ optInt input w / 100000)
    (hmean : ∀ v, |s v - ∑ i, p v i| ≤ δ)
    (hlaw : ∀ v, (∑ T ∈ trees G, if 2 ≤ degree T v then treeProb (trees G) l T else 0)
      = 1 - ∏ i, (1-p v i))
    (hobj : (1-Real.exp (-(3/2)))*optInt input w-δ ≤ ∑ v, w v*phi (s v))
    (hcancel : (∑ v, w v * (slope (s v)*((k v:ℝ)-2*s v-1))) ≤ 2*δ) :
    let T := mwistDerand (trees G) l (internalWeight w) order ∅ ∅
    T ∈ trees input ∧ (7/10:ℝ)*optInt input w ≤ internalWeight w T :=
  round_of_estimates hsub hG w s k l hl order horder p hp hk hs hw hnorm hopt htol hmean
    hlaw hobj hcancel (fun v => scalarBound _ (hk v) _ (hs v).1 (hs v).2)

end
end MWISTMLST.Upgrade.Internal
