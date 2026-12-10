module

public import MWISTMLST.MLST.PieceLP
public import MWISTMLST.MLST.PrefixScore
import Mathlib.Tactic

/-! # Summing the local scores on the compressed graph, Section 7.3 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

/-- The expected number of children assigned to a parent. -/
def localLoad (y : P → ℝ) (v : V) : ℝ :=
  ∑ f ∈ activePieces (positivePieces y) v, ((f.children v).card : ℝ) * y f

def localBranch (y : P → ℝ) (v : V) : ℝ :=
  ∑ f, (((f.children v).card - 1 : ℕ) : ℝ) * y f

theorem active_sum {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) (v : V) :
    (∑ f ∈ activePieces (positivePieces y) v, y f) = activeMass y v := by
  classical
  simp only [activePieces,positivePieces,sum_filter,activeMass]
  apply sum_congr rfl
  intro f _
  by_cases hp : 0 < y f
  · simp [hp]
  · simp [le_antisymm (le_of_not_gt hp) (h.nonneg f)]

theorem branch_load {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) (v : V) :
    localBranch y v = localLoad y v - activeMass y v := by
  classical
  rw [localLoad, ← active_sum h, ← sum_sub_distrib]
  simp only [activePieces,positivePieces,sum_filter,localBranch]
  apply sum_congr rfl
  intro f _
  by_cases pos : 0 < y f
  · by_cases act : (f.children v).Nonempty
    · simp [pos,act,Nat.cast_sub (card_pos.mpr act),sub_mul]
    · simp [not_nonempty_iff_eq_empty.mp act]
  · simp [le_antisymm (le_of_not_gt pos) (h.nonneg f)]

theorem mean_children {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) (v : V) :
    plMean y (positivePieces y) (fun π => (childCount π (positivePieces y) v : ℝ)) =
      localLoad y v := by
  classical
  have e := conditional_childCount h (positivePieces y) [] (by simp) v
  simp only [List.nil_append] at e
  rw [e, localLoad]
  apply sum_congr rfl
  intro f hf
  calc
    _ = ∑ _i ∈ f.children v, y f := by
      apply sum_congr rfl
      intro i hi
      have cov := (mem_filter.mp hi).1
      have ir : i ≠ r := fun he => f.no_root (he ▸ cov)
      rw [pl_first (S := positivePieces y) (A := covering (positivePieces y) i)
        (fun _ ha => (mem_filter.mp ha).2) (filter_subset ..)
        (mem_filter.mpr ⟨(mem_filter.mp hf).1,cov⟩),sum_positive_cover h,h.coverage _ ir,div_one]
    _ = _ := by simp

theorem root_load {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) :
    localLoad y r = degree (edges G) r := by
  classical
  let S := positivePieces y
  rw [← mean_children h, ← plMean_const (S := S) (y := y)
    (fun _ ha => (mem_filter.mp ha).2) (degree (edges G) r : ℝ)]
  apply sum_congr rfl
  intro π hπ
  have hl : ∀ f ∈ S, f ∈ π := fun f hf =>
    List.mem_toFinset.mp ((mem_orders.mp hπ).2 ▸ hf)
  dsimp only
  rw [root_childCount h π hl]

/-- The charge equals `c / min 1 c` at active parents and vanishes at an
inactive parent. The activation constraints pay at most `n + h` in total. -/
def activationCharge (c : ℝ) : ℝ := if c = 0 then 0 else max 1 c

theorem charge_eq {c : ℝ} (hc : 0 < c) : activationCharge c = c / min 1 c := by
  rcases le_total c 1 with h | h <;> simp [activationCharge,hc.ne',h]

/-- The piece LP budgets one unit per vertex plus its excess variable. -/
theorem activationCharge_le {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) (v : V) :
    activationCharge (activeMass y v) ≤ 1 + θ v := by
  by_cases hz : activeMass y v = 0
  · simpa [activationCharge,hz] using (show 0 ≤ 1 + θ v by linarith [h.theta_nonneg v])
  · rw [activationCharge,ite_eq_right hz]
    exact max_le (by linarith [h.theta_nonneg v]) (h.active_le v)

private theorem high_vertex_mean {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) {v : V}
    (hh : 1 ≤ activeMass y v) :
    plMean y (positivePieces y) (localScore y (positivePieces y) v) = localLoad y v - 1 := by
  let S := positivePieces y
  have hp (f : P) (hf : f ∈ S) : 0 < y f := (mem_filter.mp hf).2
  have hz : activeMass y v ≠ 0 := by linarith
  have sc : localScore y S v = fun π => (childCount π S v : ℝ) - 1 := by
    funext π
    simp [localScore,hh,hz]
  rw [sc,mean_sub,plMean_const hp,mean_children h]

/-- Equation (37), given its low-mass case at this parent. The charge is
`c_v / min 1 c_v` at a positive-mass parent and zero at an inactive one. -/
theorem vertex_score_of_low {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) (v : V)
    (low : 0 < activeMass y v → activeMass y v < 1 →
      7 / 9 * localLoad y v - 2 / 3 * activeMass y v - 1 / 9 ≤
        plMean y (positivePieces y) (localScore y (positivePieces y) v)) :
    2 / 3 * localBranch y v + (localLoad y v - activationCharge (activeMass y v)) / 9 ≤
      plMean y (positivePieces y) (localScore y (positivePieces y) v) := by
  classical
  let S := positivePieces y
  have hp (f : P) (hf : f ∈ S) : 0 < y f := (mem_filter.mp hf).2
  have hn : 0 ≤ activeMass y v := by rw [← active_sum h]; exact sum_nonneg fun f _ => h.nonneg f
  rw [branch_load h]
  by_cases hz : activeMass y v = 0
  · have none : activePieces S v = ∅ := eq_empty_iff_forall_notMem.mpr (fun f hf => by
      have hh := (single_le_sum (fun g _ => h.nonneg g) hf).trans_eq (active_sum h v)
      exact (hp f (mem_filter.mp hf).1).not_ge (hh.trans_eq hz))
    have sc : localScore y S v = fun _ => 0 := by funext π; simp [localScore,hz]
    rw [sc,plMean_const hp]
    simp [localLoad,show activePieces (positivePieces y) v = ∅ from none,hz,activationCharge]
  by_cases hh : 1 ≤ activeMass y v
  · rw [high_vertex_mean h hh]
    have br : 0 ≤ localBranch y v :=
      sum_nonneg (fun f _ => mul_nonneg (by positivity) (h.nonneg f))
    rw [branch_load h] at br
    simp only [activationCharge,ite_eq_right hz,max_eq_right hh]
    linarith
  · have hv := low (lt_of_le_of_ne hn (Ne.symm hz)) (lt_of_not_ge hh)
    rw [activationCharge,ite_eq_right hz,max_eq_left (le_of_not_ge hh)]
    linarith

theorem global_score_of_vertex_bounds {y : P → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ)
    (nbr : ∃ i, G.Adj r i)
    (low : ∀ v, 0 < activeMass y v → activeMass y v < 1 →
      7 / 9 * localLoad y v - 2 / 3 * activeMass y v - 1 / 9 ≤
        plMean y (positivePieces y) (localScore y (positivePieces y) v)) :
    2 / 3 * pieceValue y - (1 + budget (V := V) B) / 9 + 2 * (degree (edges G) r - 1 : ℝ) / 9 ≤
      plMean y (positivePieces y) (totalScore y (positivePieces y)) := by
  classical
  let S := positivePieces y
  obtain ⟨i,hi⟩ := nbr
  have root := root_active_mass_ge_one h hi
  have sharp (v : V) :
      2 / 3 * localBranch y v + (localLoad y v - activationCharge (activeMass y v)) / 9 +
        (if v = r then 2 * (degree (edges G) r - 1 : ℝ) / 9 else 0) ≤
        plMean y S (localScore y S v) := by
    by_cases vr : v = r
    · subst v
      rw [high_vertex_mean h root,branch_load h,root_load h]
      have hz : activeMass y r ≠ 0 := by linarith
      simp only [ite_true,activationCharge,ite_eq_right hz,max_eq_right root]
      linarith
    · have hv := vertex_score_of_low h v (low v)
      rw [ite_eq_right_iff.mpr (fun he => (vr he).elim),add_zero]
      exact hv
  have row (v : V) :
      2 / 3 * localBranch y v + (localLoad y v - (1 + θ v)) / 9 +
        (if v = r then 2 * (degree (edges G) r - 1 : ℝ) / 9 else 0) ≤
        plMean y S (localScore y S v) :=
    le_trans (by linarith only [activationCharge_le h v]) (sharp v)
  have hs := sum_le_sum (s := univ) (fun v _ => row v)
  simp only [sum_add_distrib, ← sum_div, sum_sub_distrib, ← mul_sum, sum_ite_eq', mem_univ,
    ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mean_sum] at hs
  have sumLoad := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => branch_load h v)
  rw [sum_sub_distrib] at sumLoad
  change pieceValue y = _ at sumLoad
  have obj := pieceValue_identity h
  have npos := Fintype.card_pos_iff.mpr (Nonempty.intro r)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at obj
  change _ ≤ plMean y S (fun π => ∑ v, localScore y S v π)
  change _ ≤ plMean y S (fun π => ∑ v, localScore y S v π) at hs
  change (2 / 3 * pieceValue y + _ + _ : ℝ) ≤ _ at hs
  linarith [h.excess_le]

end
end MWISTMLST.MLST

