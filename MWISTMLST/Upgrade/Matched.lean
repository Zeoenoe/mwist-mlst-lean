module

public import MWISTMLST.Upgrade.Support

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def arity (H : SimpleGraph V) (v : V) : ℕ := max 1 (degree (edges H) v - 1)
def excess (H : SimpleGraph V) (x : Sym2 V → ℝ) (v : V) : ℝ :=
  (∑ e ∈ incident (edges H) v, x e) - 1

/-- The support-size version of the tree degree law, stated as the two
identities the rounding consumes. Independent incident edges are not assumed. -/
structure SupportDegreeLaw (H : SimpleGraph V) (l : Sym2 V → ℝ) where
  p : (v : V) → Fin (arity H v) → ℝ
  bounds : ∀ v i, 0 ≤ p v i ∧ p v i ≤ 1
  mean : ∀ v, (∑ i, p v i) = excess H (marginal (trees H) l) v
  internal : ∀ v, (∑ T ∈ trees H, if 2 ≤ degree T v then treeProb (trees H) l T else 0)
    = 1 - ∏ i, (1-p v i)

theorem matchedExcess {H : SimpleGraph V} {x l : Sym2 V → ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ e ∈ edges H, |marginal (trees H) l e-x e| ≤ τ) (v : V) :
    |excess H x v - excess H (marginal (trees H) l) v| ≤ (edges H).card * τ := by
  unfold excess
  rw [sub_sub_sub_cancel_right, ← sum_sub_distrib]
  calc
    _ ≤ ∑ e ∈ incident (edges H) v, |x e - marginal (trees H) l e| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _e ∈ incident (edges H) v, τ := sum_le_sum fun e he =>
      (abs_sub_comm ..).trans_le (h e (mem_filter.mp he).1)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      gcongr
      exact filter_subset (fun e : Sym2 V => v ∈ e) (edges H)

theorem excessBox {H : SimpleGraph V} {x : Sym2 V → ℝ} (hx : InSTPoly H x)
    (hn : 2 ≤ Fintype.card V) (v : V) :
    0 ≤ excess H x v ∧ excess H x v ≤ arity H v := by
  classical
  obtain ⟨a, ha, hsum, hdecomp⟩ := hx
  have hid : (∑ e ∈ incident (edges H) v, x e) =
      ∑ T ∈ trees H, a T * degree T v := by
    simp_rw [hdecomp]; rw [sum_comm]; apply sum_congr rfl
    intro T hT; rw [← mul_sum, sum_incident_chi hT]
  have hlo := sum_le_sum (s := trees H) (fun T hT =>
    mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ degree T v by exact_mod_cast tree_degree_pos hT hn v) (ha T hT))
  have hhi := sum_le_sum (s := trees H) (fun T hT =>
    mul_le_mul_of_nonneg_left (show (degree T v:ℝ) ≤ degree (edges H) v by
      exact_mod_cast card_le_card (filter_subset_filter (fun e : Sym2 V => v ∈ e) (tree_subset hT))) (ha T hT))
  simp only [mul_one, hsum] at hlo
  rw [← sum_mul, hsum, one_mul] at hhi
  have hN : 1 ≤ degree (edges H) v := by
    exact_mod_cast (hlo.trans hhi)
  have hAr : degree (edges H) v ≤ arity H v + 1 := by unfold arity; omega
  have hR : (degree (edges H) v:ℝ) ≤ arity H v + 1 := by exact_mod_cast hAr
  unfold excess; rw [hid]; constructor <;> linarith

def roundMatched (H : SimpleGraph V) (x : Sym2 V → ℝ) (w : V → ℝ) (τ : ℝ) :=
  mwistDerand (trees H) (matchTreeMarginals H x τ) (internalWeight w) (edges H).toList ∅ ∅

/-- Sections 2--4 after the stationary fractional point and the sparse cover
are supplied. Parameter fitting and the returned tree are defined algorithms. -/
theorem roundMatched_guarantee {G H : SimpleGraph V} (hG : G.Connected) (hH : H.Connected)
    (sub : H ≤ G) (hn : 2 ≤ Fintype.card V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (normal : ∑ v, w v = 1) (x : Sym2 V → ℝ) (hx : InSTPoly H x)
    {δ τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (tol : (edges H).card * τ ≤ δ)
    (scale : δ ≤ optInt G w / 100000)
    (st : Stationary G w (excess H x) δ)
    (cover : ∃ A ∈ trees H, ∃ B ∈ trees H, edges H ⊆ A ∪ B)
    (law : SupportDegreeLaw H (matchTreeMarginals H x τ)) :
    roundMatched H x w τ ∈ trees G ∧ 7/10*optInt G w ≤ internalWeight w (roundMatched H x w τ) := by
  classical
  have box := excessBox hx hn
  obtain ⟨A, ha, B, hb, hc⟩ := cover
  obtain ⟨hl, hm⟩ := matchTreeMarginals_spec hx hτ hτ1
  obtain ⟨T,hT⟩ := trees_nonempty hG
  have hopt : 0 ≤ optInt G w :=
    (sum_nonneg (fun v _ => hw v) : 0 ≤ internalWeight w T).trans (tree_weight_le_optInt w hT)
  apply round_on_support sub hH w (excess H x) (arity H) _ hl (edges H).toList
    (by simp) law.p law.bounds (fun v => lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
    box hw normal hopt scale
  · intro v; rw [law.mean]; exact (matchedExcess hτ.le hm v).trans tol
  · exact law.internal
  · exact objectiveComparison hG hw (fun v => (box v).1) hn st
  · exact coverCancellation sub hn w _ hw (fun v => (box v).1) st ha hb hc

end
end MWISTMLST.Upgrade.Internal
