module

public import MWISTMLST.MWIST.Derandomization

/-! The local-to-global implication for MWIST on a fixed sparse support. -/

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

def phi (s : ℝ) := 1 - Real.exp (-(s + s^2/2))
def slope (s : ℝ) := (1+s) * Real.exp (-(s + s^2/2))
def hit (k : ℕ) (s : ℝ) := 1 - (1-s/k)^k
abbrev rho : ℝ := 9013/10000
abbrev eta : ℝ := 49/1000

theorem hit_le_success {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    hit k (∑ i, p i) ≤ 1-∏ i, (1-p i) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm := Real.geom_mean_le_arith_mean (univ : Finset (Fin k))
    (fun _ => 1) (fun i => 1-p i) (by simp) (by simpa using hk')
    (fun i _ => sub_nonneg.mpr (hp i).2)
  have hm' : (∏ i, (1-p i)) ^ (k : ℝ)⁻¹ ≤ ((k : ℝ) - ∑ i, p i)/k := by
    simpa [sum_sub_distrib] using hm
  have h0 := prod_nonneg (s := (univ : Finset (Fin k))) (fun i _ => sub_nonneg.mpr (hp i).2)
  have h := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) hm' k
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, inv_mul_cancel₀ hk'.ne', Real.rpow_one,
    sub_div, div_self hk'.ne'] at h
  exact sub_le_sub_left h 1

theorem hit_lipschitz {k : ℕ} (hk : 0 < k) {s t : ℝ}
    (hs : 0 ≤ s ∧ s ≤ k) (ht : 0 ≤ t ∧ t ≤ k) :
    |hit k s - hit k t| ≤ |s-t| := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have box (u : ℝ) (hu : 0 ≤ u ∧ u ≤ k) : |1-u/k| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hk').mpr hu.2))]
    linarith [div_nonneg hu.1 hk'.le]
  have hmax := max_le (box s hs) (box t ht)
  have hpow : (max |1-s/k| |1-t/k|)^(k-1) ≤ 1 :=
    pow_le_one₀ ((abs_nonneg _).trans (le_max_left ..)) hmax
  have h := abs_pow_sub_pow_le (1-t/(k:ℝ)) (1-s/(k:ℝ)) k
  rw [max_comm] at h
  calc |hit k s - hit k t| = |(1-t/k)^k-(1-s/k)^k| := by unfold hit; congr 1; ring
       _ ≤ |(1-t/k)-(1-s/k)| * k * (max |1-s/k| |1-t/k|)^(k-1) := h
       _ ≤ |(1-t/k)-(1-s/k)| * k * 1 := by gcongr
       _ = |s-t| := by
         rw [show (1-t/(k:ℝ))-(1-s/k) = (s-t)/k by ring, abs_div, abs_of_pos hk']
         field_simp

theorem ratioCertificate :
    (7/10 : ℝ) < rho*(1-Real.exp (-(3/2)))-(1+rho+2*eta)/100000 := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ (3/2:ℝ) by norm_num) 8
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
  have h' := one_div_le_one_div_of_le (show (0:ℝ) < 321193/71680 by norm_num) h
  rw [Real.exp_neg, ← one_div]
  unfold rho eta
  linarith

/-- Section 4, conditional on the sparse-support cancellation, the scalar
bound at each actual vertex, the objective comparison and the degree law.
The output and its internal weight are those of the original tree library. -/
theorem round_of_estimates {V : Type*} [Fintype V] [DecidableEq V]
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
    (hcancel : (∑ v, w v * (slope (s v)*((k v:ℝ)-2*s v-1))) ≤ 2*δ)
    (hscalar : ∀ v, rho*phi (s v) ≤ hit (k v) (s v)+eta*(slope (s v)*((k v:ℝ)-2*s v-1))) :
    let T := mwistDerand (trees G) l (internalWeight w) order ∅ ∅
    T ∈ trees input ∧ (7/10:ℝ)*optInt input w ≤ internalWeight w T := by
  classical
  let P := fun v => ∑ T ∈ trees G, if 2 ≤ degree T v then treeProb (trees G) l T else 0
  have hpoint (v : V) : rho*phi (s v) ≤ P v+δ+eta*(slope (s v)*((k v:ℝ)-2*s v-1)) := by
    have hb := hit_lipschitz (hk v) (hs v) (t := ∑ i, p v i)
      ⟨sum_nonneg (fun i _ => (hp v i).1), by simpa using
        (sum_le_sum (s := univ) (fun i _ => (hp v i).2))⟩
    have hb' := (abs_le.mp (hb.trans (hmean v))).2
    have hsuc := hit_le_success (hk v) (p v) (hp v)
    dsimp [P]; rw [hlaw]; linarith [hscalar v]
  have hsum := sum_le_sum (s := univ) (fun v _ => mul_le_mul_of_nonneg_left (hpoint v) (hw v))
  simp only [mul_add, sum_add_distrib] at hsum
  simp_rw [show ∀ a b : ℝ, a*(rho*b) = rho*(a*b) by intros; ring,
    show ∀ a b : ℝ, a*(eta*b) = eta*(a*b) by intros; ring] at hsum
  rw [← mul_sum, ← mul_sum, ← sum_mul, hnorm, one_mul] at hsum
  have hdet := mwistDerand_spec (trees G) (trees_nonempty hG) hl (internalWeight w) order
    (fun _ hT e he => horder e (tree_subset hT he))
  obtain ⟨S, hS, ht, he⟩ := mem_trees.mp hdet.1
  refine ⟨mem_trees.mpr ⟨S, hS.trans hsub, ht, he⟩, le_trans ?_ hdet.2⟩
  rw [initial_conditionalExpectation, expected_internal_weight_eq]
  change _ ≤ ∑ v, w v * P v
  have hc := mul_le_mul_of_nonneg_right ratioCertificate.le hopt
  unfold rho eta at *
  linarith

end
end MWISTMLST.Upgrade.Internal
