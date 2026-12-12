module

public import MWISTMLST.Upgrade.ActiveScore
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def surplus (S : Finset (Col V)) (v : V) (l : List (Col V)) :=
  (((∑ c ∈ S, count S v l c)-1 : ℕ) : ℝ)

def localValue (D : Finset (Col V)) (v : V) (y : Col V → ℝ) :=
  (2/3:ℝ)*total D y (fun c => credit 1 (fan c v)) +
   (total D y (fun c => fan c v)-1)/9 +
   total D y (fun c => credit 2 (fan c v))/1800

theorem active_total {D : Finset (Col V)} {r v : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible D r B y) (g : ℕ → ℝ) (hz : g 0 = 0) :
    ∑ c ∈ active (support D y) v, y c * g (fan c v) = total D y (fun c => g (fan c v)) := by
  simp only [active,support,sum_filter,total]
  refine sum_congr rfl fun c hc => ?_
  by_cases hy : 0 < y c
  · by_cases h : (offers v c).Nonempty
    · simp [hy,h]
    · have zero : fan c v = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      simp [zero,h,hz]
  · simp [(feas.pos c hc).antisymm' (le_of_not_gt hy)]

theorem local_identity {D : Finset (Col V)} {r v : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible D r B y) :
    localValue D v y + 1/9 = ∑ c ∈ active (support D y) v, y c * priceOf (fan c v) := by
  rw [active_total feas priceOf (by norm_num [priceOf,credit,GroupTree.credit])]
  unfold localValue total
  have row (c : Col V) :
      y c * priceOf (fan c v) =
      (2/3:ℝ)*(y c*credit 1 (fan c v)) + y c*fan c v/9 + y c*credit 2 (fan c v)/1800 := by
    unfold priceOf; ring
  rw [sum_congr rfl (fun c _ => row c)]
  simp only [sum_add_distrib,← mul_sum,← sum_div]
  ring

theorem assigned_eq (S : Finset (Col V)) (v : V) (l : List (Col V)) :
    assigned S v l = ((∑ c ∈ S, count S v l c : ℕ) : ℝ) := by
  classical
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  change (∑ e ∈ offers v c, gate (claim S e) c (fun _ => 1) l) = _
  simp_rw [first_gate,← first_won (claim S)]
  simp [count,winners,sum_boole]

theorem paid_sum (S : Finset (Col V)) (v : V) (l : List (Col V)) :
    ∑ c ∈ active S v, paid S v c l ≤ surplus S v l := by
  have h := joint_sum (active S v) (count S v l) l
  have bound := h.trans (Nat.sub_le_sub_right (sum_le_sum_of_subset
    (f := count S v l) (show active S v ⊆ S from filter_subset _ _)) 1)
  unfold paid surplus
  exact_mod_cast bound

/-- The remaining local estimates concern only light parents and only
subsets of three and four children in columns of arity three to nine. -/
def BaseCases (D : Finset (Col V)) (y : Col V → ℝ) : Prop :=
  let S := support D y
  ∀ v, (∑ c ∈ active S v, y c) < 1 →
    ∀ c ∈ active S v, 3 ≤ fan c v → fan c v ≤ 9 → critical S v c y

theorem local_expected {r v : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) (base : BaseCases (columns G r B) y) :
    let D := columns G r B; let S := support D y
    localValue D v y ≤ mean y S (surplus S v) := by
  classical
  intro D S
  let A := active S v
  let d := ∑ c ∈ A, y c
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  rcases le_or_gt 1 d with heavy|light
  · have mass : d = total D y (fun c => if 0 < fan c v then 1 else 0) := by
      have e := active_total (v := v) feas (fun k => if 0 < k then 1 else 0) (by simp)
      refine Eq.trans ?_ e
      exact sum_congr rfl fun c hc => by
        have k : 0 < fan c v := card_pos.mpr (mem_filter.mp hc).2
        simp [k]
    refine (high_mass_score (v := v) feas (heavy.trans_eq mass)).trans (mean_mono pos ?_)
    intro l
    rw [assigned_eq]
    unfold surplus
    by_cases h : (∑ c ∈ S, count S v l c) = 0
    · change (((∑ c ∈ S, count S v l c):ℕ):ℝ) - 1 ≤ _
      rw [h,Nat.cast_zero]; norm_num
    · rw [Nat.cast_sub (show 1 ≤ ∑ c ∈ S, count S v l c by omega),Nat.cast_one]
  have low := local_identity (v := v) feas
  change localValue D v y + 1/9 = ∑ c ∈ A, y c * priceOf (fan c v) at low
  have netBound : (∑ c ∈ A, mean y S (paid S v c)) ≤ mean y S (surplus S v) := by
    rw [← mean_sum y S pos]
    exact mean_mono pos (paid_sum S v)
  apply le_trans _ netBound
  rcases A.eq_empty_or_nonempty with eq|ne
  · rw [eq,sum_empty] at low
    rw [eq,sum_empty]
    linarith
  have hd : 0 < d := sum_pos (fun c hc => pos c (mem_filter.mp hc).1) ne
  have loc (c) (hc : c ∈ A) :
      y c * priceOf (fan c v) ≤ mean y S (paid S v c) + y c/(9*d) :=
    pay_active feas hc light.le (base v light c hc)
  have s := sum_le_sum (s := A) loc
  rw [sum_add_distrib,← sum_div,← low] at s
  have off : (∑ c ∈ A, y c)/(9*d) = 1/9 := by change d / (9*d) = _; field_simp
  rw [off] at s
  linarith

def realizedScore (r : V) (S : Finset (Col V)) (l : List (Col V)) : ℝ :=
  1 + (∑ v, surplus S v l) - 2 * ∑ v ∈ ({r}ᶜ : Finset V), mark S v l

theorem ordinary_expected {r : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) (base : BaseCases (columns G r B) y) :
    let D := columns G r B; let S := support D y
    ordinary r D y ≤ mean y S (realizedScore r S) := by
  classical
  intro D S
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  let Z := fun l => ∑ v ∈ ({r}ᶜ : Finset V), mark S v l
  have mz : mean y S Z ≤ total D y (away r) := mark_total feas
  have eq : realizedScore r S = fun l => (1+∑ v, surplus S v l)+(-2)*Z l := by
    funext l; unfold realizedScore Z; ring
  rw [eq,mean_add,mean_add,mean_const y S pos,mean_sum y S pos,mean_scale]
  have localSum : ∑ v, localValue D v y ≤ ∑ v, mean y S (surplus S v) :=
    sum_le_sum fun v _ => local_expected feas base
  change 1-2*total D y (away r) + (∑ v, localValue D v y) ≤ _
  linarith only [localSum,mz]

theorem ordinary_tree {r : V} {B : ℕ} {y : Col V → ℝ} (conn : G.Connected)
    (hn : 2 ≤ Fintype.card V)
    (feas : Feasible (columns G r B) r B y) (base : BaseCases (columns G r B) y) :
    ∃ T ∈ trees G, ordinary r (columns G r B) y ≤ (leaves T).card := by
  obtain ⟨T,ht,hpay⟩ := repair_payoff conn hn feas
    (realizedScore r (support (columns G r B) y)) (fun _ => le_rfl)
  exact ⟨T,ht,(ordinary_expected feas base).trans hpay⟩

/-- A direct comparison with any internally rooted input tree. The only
local estimates required are for light parents in optimal LP solutions. -/
theorem ordinary_gain {B : ℕ} (hB : 0 < B) (conn : G.Connected)
    (hn : 2 ≤ Fintype.card V) {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    {r : V} (hr : 2 ≤ degree T r)
    (localCases : ∀ y, Feasible (columns G r B) r B y →
      (∀ q, Feasible (columns G r B) r B q →
        ordinary r (columns G r B) q ≤ ordinary r (columns G r B) y) →
      BaseCases (columns G r B) y) :
    ∃ y, Feasible (columns G r B) r B y ∧
      (∀ q, Feasible (columns G r B) r B q →
        ordinary r (columns G r B) q ≤ ordinary r (columns G r B) y) ∧
      ∃ Tout ∈ trees G, (2/3:ℝ)*(leaves T).card + 2/9 + (branchExcess T:ℝ)/1800 -
        2*(T.card : ℝ)/B ≤ ordinary r (columns G r B) y ∧
        ordinary r (columns G r B) y ≤ (leaves Tout).card := by
  obtain ⟨q,fq,low⟩ := ordinary_comparison ht hn hr hB
  obtain ⟨y,fy,best⟩ := exists_ordinary_max fq
  obtain ⟨U,hu,repair⟩ := ordinary_tree conn hn fy (localCases y fy best)
  exact ⟨y,fy,best,U,hu,low.trans (best q fq),repair⟩

end
end MWISTMLST.Upgrade.Leaf.PieceLP
