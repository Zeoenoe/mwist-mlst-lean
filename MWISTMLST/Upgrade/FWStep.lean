module

public import MWISTMLST.Upgrade.RationalGradient
public import MWISTMLST.Upgrade.Curvature
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x : Sym2 V → ℝ} {w : V → ℝ} {T : Finset (Sym2 V)}

def fwObjective (G : SimpleGraph V) (w : V → ℝ) (x : Sym2 V → ℝ) :=
  ∑ v, w v * phi (excess G x v)
def fwGap (G : SimpleGraph V) (w : V → ℝ) (x : Sym2 V → ℝ)
    (T : Finset (Sym2 V)) (f : ℝ → ℝ) :=
  ∑ v, w v * (f (excess G x v) * ((degree T v:ℝ)-1-excess G x v))

def fwMove (x : Sym2 V → ℝ) (T : Finset (Sym2 V)) (γ : ℝ) :=
  (1-γ) • x + γ • chi T

theorem move_feasible (hx : InSTPoly G x) (ht : T ∈ trees G)
    {γ : ℝ} (lo : 0 ≤ γ) (hi : γ ≤ 1) : InSTPoly G (fwMove x T γ) := by
  have c : Convex ℝ {x | InSTPoly G x} := by
    rw [inSTPoly_eq_convexHull]; exact convex_convexHull ..
  exact c hx (chi_inSTPoly ht) (sub_nonneg.mpr hi) lo (by ring)

theorem move_excess (ht : T ∈ trees G) (γ : ℝ) (v : V) :
    excess G (fwMove x T γ) v = excess G x v + γ*((degree T v:ℝ)-1-excess G x v) := by
  simp only [fwMove,excess,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    sum_add_distrib,← mul_sum,sum_incident_chi ht]
  ring

theorem fw_box (hn : 2 ≤ Fintype.card V) (hx : InSTPoly G x) (v : V) :
    0 ≤ excess G x v ∧ excess G x v ≤ Fintype.card V := by
  classical
  have hh : degree (edges G) v ≤ Fintype.card V := by
    rw [degree_edges]; exact (G.degree_lt_card_verts v).le
  exact ⟨(excessBox hx hn v).1,(excessBox hx hn v).2.trans
    (Nat.cast_le.mpr (by unfold arity; omega))⟩

theorem fw_diff (hn : 2 ≤ Fintype.card V) (hx : InSTPoly G x)
    (ht : T ∈ trees G) (v : V) :
    |(degree T v:ℝ)-1-excess G x v| ≤ Fintype.card V := by
  obtain ⟨lo,hi⟩ := fw_box hn hx v
  have h : degree T v ≤ Fintype.card V := (card_le_card (filter_subset _ T)).trans
    ((tree_card ht).le.trans (Nat.sub_le _ _))
  have hd : (degree T v:ℝ) ≤ Fintype.card V := by exact_mod_cast h
  have hl : (1:ℝ) ≤ degree T v := by exact_mod_cast tree_degree_pos ht hn v
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem fw_range (hn : 2 ≤ Fintype.card V) (hx : InSTPoly G x)
    (hw : ∀ v, 0 ≤ w v) (normal : ∑ v, w v = 1) :
    0 ≤ fwObjective G w x ∧ fwObjective G w x ≤ 1 := by
  constructor
  · exact sum_nonneg fun v _ => mul_nonneg (hw v) (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (fw_box hn hx v).1
        (div_nonneg (sq_nonneg _) (by norm_num))))))
  · refine le_trans (sum_le_sum ?_) normal.le
    intro v _
    exact mul_le_of_le_one_right (hw v) (sub_le_self _ (Real.exp_pos _).le)

def approximate (n : ℕ) : ℝ → ℝ := approxSlope (subdivisions n)

/-- The oracle maximizes the approximate directional derivative. The
subtracted part does not depend on the tree. -/
theorem fw_error (hn : 2 ≤ Fintype.card V) (hx : InSTPoly G x)
    (hw : ∀ v, 0 ≤ w v) (normal : ∑ v, w v = 1) (ht : T ∈ trees G) :
    |fwGap G w x T (approximate (Fintype.card V)) - fwGap G w x T slope| ≤
      precision (Fintype.card V)/4 := by
  let n := Fintype.card V
  have hn' : 0 < n := by unfold n; omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  unfold fwGap
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ v, w v * (precision n / (16*n) * n) := by
      apply sum_le_sum
      intro v _
      rw [← mul_sub,← sub_mul,abs_mul,abs_of_nonneg (hw v),abs_mul]
      obtain ⟨l,h⟩ := fw_box hn hx v
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (gradient_accuracy hn' l h) (fw_diff hn hx ht v) (abs_nonneg _)
          (by unfold precision; positivity)) (hw v)
    _ ≤ precision n/4 := by
      rw [← sum_mul,normal,one_mul]
      unfold precision
      field_simp
      <;> norm_num

def curvature (G : SimpleGraph V) : ℝ := 4*(edges G).card * Fintype.card V

theorem fw_curve (hn : 2 ≤ Fintype.card V) (ht : T ∈ trees G) :
    (Fintype.card V:ℝ)^2 ≤ curvature G := by
  have count := card_le_card (tree_subset ht)
  rw [tree_card ht] at count
  have h : (Fintype.card V:ℝ) ≤ 4*(edges G).card := by
    exact_mod_cast (by omega : Fintype.card V ≤ 4*(edges G).card)
  unfold curvature; rw [sq]; exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

theorem fw_progress (hn : 2 ≤ Fintype.card V) (hx : InSTPoly G x)
    (hw : ∀ v, 0 ≤ w v) (normal : ∑ v, w v = 1) (ht : T ∈ trees G)
    {γ : ℝ} (lo : 0 ≤ γ) (hi : γ ≤ 1) :
    fwObjective G w x + γ*fwGap G w x T slope - curvature G*γ^2/2 ≤
      fwObjective G w (fwMove x T γ) := by
  have my := move_feasible hx ht lo hi
  have row (v : V) :
      w v * phi (excess G x v) +
      γ * (w v * (slope (excess G x v) * ((degree T v:ℝ)-1-excess G x v))) -
      w v * (curvature G*γ^2/2) ≤ w v * phi (excess G (fwMove x T γ) v) := by
    let d := (degree T v:ℝ)-1-excess G x v
    have bd : d^2 ≤ curvature G := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (fw_diff hn hx ht v) 2).trans (fw_curve hn ht)
    have h := phi_lower (fw_box hn hx v).1 (fw_box hn my v).1
    rw [move_excess ht] at h ⊢
    have k := mul_le_mul_of_nonneg_left h (hw v)
    have j := mul_le_mul_of_nonneg_left bd (mul_nonneg (hw v) (sq_nonneg γ))
    unfold d at j
    linarith only [k,j]
  have h := sum_le_sum (s := univ) (fun v _ => row v)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,normal,one_mul] at h
  exact h

end
end MWISTMLST.Upgrade.Internal
