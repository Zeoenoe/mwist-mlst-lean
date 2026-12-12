module

public import MWISTMLST.Upgrade.ModularQuery
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V) → Finset (Sym2 V) → ℕ)
    (w : V → ℕ)

def leafNum (F D : Finset (Sym2 V)) :=
  ∑ v, w v * ∑ e ∈ incident (edges G) v, M (insert e F) (D ∪ (incident (edges G) v).erase e)

def intInclude (F D : Finset (Sym2 V)) (e : Sym2 V) : Bool :=
  let a := M (insert e F) D
  let b := M F (insert e D)
  decide (0 < a ∧ (b = 0 ∨ leafNum G M w (insert e F) D * b ≤ leafNum G M w F (insert e D) * a))

def intRound : List (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V)
  | [], F, _ => F
  | e :: es, F, D =>
    if intInclude G M w F D e then intRound es (insert e F) D else intRound es F (insert e D)

variable {l : Sym2 V → ℝ} {d t : ℝ}

theorem expect_as_int (hn : 2 ≤ Fintype.card V) (hd : 0 < d)
    (eq : ∀ F D, conditionalMass (trees G) l F D = (M F D:ℝ)/d)
    (ht : 0 < t) {F D : Finset (Sym2 V)} (hm : 0 < M F D) :
    conditionalExpectation (trees G) l (internalWeight (fun v => (w v:ℝ)/t)) F D =
      ((∑ v, (w v:ℝ)) - (leafNum G M w F D:ℝ)/M F D)/t := by
  have pos : (0:ℝ) < M F D := by exact_mod_cast hm
  have h : 0 < conditionalMass (trees G) l F D := by rw [eq]; positivity
  rw [(conditionalExpectation_mass_queries hn l _ F D h).1]
  simp only [leafNum,Nat.cast_sum,Nat.cast_mul,eq]
  conv_rhs => rw [Finset.sum_div,← sum_sub_distrib,Finset.sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_div]
  field_simp
  <;> ring

theorem include_exact (hn : 2 ≤ Fintype.card V) (hd : 0 < d)
    (eq : ∀ F D, conditionalMass (trees G) l F D = (M F D:ℝ)/d)
    (ht : 0 < t) (F D : Finset (Sym2 V)) (e : Sym2 V) :
    intInclude G M w F D e = true ↔
      chooseInclusion (trees G) l (internalWeight (fun v => (w v:ℝ)/t)) F D e := by
  dsimp only [intInclude,chooseInclusion]
  rw [decide_eq_true_eq,eq,eq,lt_div_iff₀ hd,zero_mul,div_eq_zero_iff]
  simp only [hd.ne',or_false,Nat.cast_eq_zero,Nat.cast_pos]
  by_cases ha : 0 < M (insert e F) D
  · by_cases hb : M F (insert e D) = 0
    · simp [ha,hb]
    have hp := Nat.pos_of_ne_zero hb
    rw [expect_as_int G M w hn hd eq ht hp,expect_as_int G M w hn hd eq ht ha,
      div_le_div_iff_of_pos_right ht,sub_le_sub_iff_left,
      div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hp)]
    norm_cast
  · simp [ha]

theorem round_exact (hn : 2 ≤ Fintype.card V) (hd : 0 < d)
    (eq : ∀ F D, conditionalMass (trees G) l F D = (M F D:ℝ)/d)
    (ht : 0 < t) (es : List (Sym2 V)) (F D : Finset (Sym2 V)) :
    intRound G M w es F D =
      mwistDerand (trees G) l (internalWeight (fun v => (w v:ℝ)/t)) es F D := by
  induction es generalizing F D with
  | nil => rfl
  | cons e es ih =>
    rw [intRound,mwistDerand]
    have he := include_exact G M w hn hd eq ht F D e
    by_cases h : intInclude G M w F D e = true
    · rw [if_pos h,if_pos (he.mp h),ih]
    · rw [if_neg h,if_neg (mt he.mpr h),ih]

theorem decision_bits {B W : ℕ} (hw : ∀ v, w v ≤ 2^W)
    (hm : ∀ F D, M F D ≤ 2^B) (F D F' D' : Finset (Sym2 V)) :
    (leafNum G M w F D * M F' D').size ≤
      1 + (Fintype.card V + (edges G).card + W + B + B) := by
  let m := (edges G).card
  let n := Fintype.card V
  have row (v : V) : (∑ e ∈ incident (edges G) v,
      M (insert e F) (D ∪ (incident (edges G) v).erase e)) ≤ 2^m * 2^B := by
    have h := sum_le_sum (s := incident (edges G) v) (fun e _ =>
      hm (insert e F) (D ∪ (incident (edges G) v).erase e))
    rw [sum_const,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _
      ((card_le_card (filter_subset _ (edges G))).trans Nat.lt_two_pow_self.le))
  have h : leafNum G M w F D ≤ 2^n * (2^W*(2^m*2^B)) := by
    have s := sum_le_sum (s := univ) fun v _ => Nat.mul_le_mul (hw v) (row v)
    rw [sum_const,card_univ,smul_eq_mul] at s
    exact s.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have hi := Nat.mul_le_mul h (hm F' D')
  simp only [← pow_add] at hi
  have hh := Nat.size_le_size hi
  rw [Nat.size_pow] at hh
  unfold m n at hh; omega

end
end MWISTMLST.Upgrade.Internal
