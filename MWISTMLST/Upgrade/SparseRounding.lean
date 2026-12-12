module

public import MWISTMLST.Upgrade.SupportCount
public import MWISTMLST.Upgrade.DegreeRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The half-vector is feasible for the forest inequalities of the support.
Greedy comparison is enough: we need no forest partition as input. -/
@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private def endWeight (a : V → ℝ) (e : Sym2 V) := ∑ v : V, if v ∈ e then a v else 0

private theorem endWeight_sum (a : V → ℝ) (S : Finset (Sym2 V)) :
    ∑ e ∈ S, endWeight a e = ∑ v, a v * (degree S v : ℝ) := by
  unfold endWeight
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl

/-- Comparison with a single original tree. We omit weights at support leaves
in the greedy call, since every spanning tree has degree one there. -/
theorem sparse_cancellation {G H : SimpleGraph V} (sub : H ≤ G) (hH : H.Connected)
    (hn : 2 ≤ Fintype.card V) (w s : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hs : ∀ v, 0 ≤ s v) {δ : ℝ} (st : Stationary G w s δ)
    (hr : ∀ J ⊆ edges H, J.card ≤ 2 * gRank J) :
    (∑ v, w v * (slope (s v)*((arity H v : ℝ)-2*s v-1))) ≤ 2*δ := by
  let a (v : V) := if 2 ≤ degree (edges H) v then w v * slope (s v) else 0
  have ha (v) : 0 ≤ a v := by
    unfold a; split
    · exact mul_nonneg (hw v) (slopeBounds (hs v)).1
    · exact le_rfl
  have hf (J : Finset (Sym2 V)) (hj : J ⊆ edges H) :
      (∑ _e ∈ J, (1/2:ℝ)) ≤ gRank J := by
    rw [sum_const,nsmul_eq_mul]
    have h : (J.card:ℝ) ≤ 2 * (gRank J : ℝ) := by exact_mod_cast hr J hj
    linarith
  have hp (e : Sym2 V) (_he : e ∈ edges H) : 0 ≤ endWeight a e :=
    sum_nonneg fun v _ => by
      split
      · exact ha v
      · exact le_rfl
  obtain ⟨T,hT,hc⟩ := greedyTree hH (fun _ => 1/2) (endWeight a) hf hp
  rw [← sum_mul,endWeight_sum,endWeight_sum] at hc
  have ht : T ∈ trees G := by
    obtain ⟨K,hk,hkt,he⟩ := mem_trees.mp hT
    exact mem_trees.mpr ⟨K,hk.trans sub,hkt,he⟩
  have point (v : V) :
      w v * (slope (s v)*((arity H v:ℝ)-2*s v-1)) ≤
        2 * (w v * (slope (s v)*((degree T v:ℝ)-1-s v))) +
        (a v * degree (edges H) v - 2*(a v * degree T v)) := by
    by_cases hv : 2 ≤ degree (edges H) v
    · have hk : (arity H v:ℝ) = (degree (edges H) v:ℝ)-1 := by
        unfold arity
        rw [max_eq_right (by omega),Nat.cast_sub (by omega),Nat.cast_one]
      rw [hk,show a v = w v * slope (s v) by simp [a,hv]]
      exact le_of_eq (by ring)
    · have hk : arity H v = 1 := by unfold arity; omega
      have pos : (1:ℝ) ≤ degree T v := by exact_mod_cast tree_degree_pos hT hn v
      rw [hk,Nat.cast_one,show a v = 0 by simp [a,hv]]
      have h := mul_nonneg (mul_nonneg (hw v) (slopeBounds (hs v)).1) (sub_nonneg.mpr pos)
      linarith only [h]
  have h := sum_le_sum (s := univ) fun v _ => point v
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  linarith only [hc,h,st T ht]

/-- Every admissible approximate stationary point and *every* extreme point
of its degree slice works. The tolerance controls both first-order error
and marginal fitting. -/
theorem round_extreme {G : SimpleGraph V} (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (normal : ∑ v, w v = 1) {x y : Sym2 V → ℝ}
    (hy : y ∈ (degreeSlice G x).extremePoints ℝ) {δ τ : ℝ}
    (st : Stationary G w (excess G x) δ) (scale : δ ≤ optInt G w / 100000)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (tol : (edges (positiveSupport G y)).card * τ ≤ δ) :
    let H := positiveSupport G y
    roundMatched H y w τ ∈ trees G ∧ 7/10*optInt G w ≤ internalWeight w (roundMatched H y w τ) := by
  classical
  let H := positiveSupport G y
  have hyP : InSTPoly G y := hy.1.1
  obtain ⟨hH,sub,hp,hd⟩ := positiveSupport_spec hyP
  have st' : Stationary G w (excess H y) δ := by rw [hd,hy.1.2]; exact st
  have box := excessBox hp hn
  obtain ⟨hl,hm⟩ := matchTreeMarginals_spec hp hτ hτ1
  obtain ⟨law⟩ := weightedTreeDegreeLaw hH hn hl
  obtain ⟨T,hT⟩ := trees_nonempty hc
  have hopt : 0 ≤ optInt G w :=
    (sum_nonneg (fun v _ => hw v) : 0 ≤ internalWeight w T).trans (tree_weight_le_optInt w hT)
  apply round_on_support sub hH w (excess H y) (arity H) _ hl (edges H).toList
    (by simp [H]) law.p law.bounds (fun v => lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
    box hw normal hopt scale
  · intro v; rw [law.mean]; exact (matchedExcess hτ.le hm v).trans tol
  · exact law.internal
  · exact objectiveComparison hc hw (fun v => (box v).1) hn st'
  · exact sparse_cancellation sub hH hn w _ hw (fun v => (box v).1) st'
      (fun _ hj => support_rank hc hy hj)

end
end MWISTMLST.Upgrade.Internal
