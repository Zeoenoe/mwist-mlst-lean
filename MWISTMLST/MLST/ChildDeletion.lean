module

public import MWISTMLST.MLST.PrefixScore
public import MWISTMLST.MLST.LocalScoreBasic
import Mathlib.Tactic

/-! # Uniform deletion of a proposed child, Section 7.2 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

variable {I P : Type*} [DecidableEq I] [DecidableEq P]

open Classical in
def winning (C : I → Finset P) (f : P) (J : Finset I) (π : List P) : Finset I :=
  J.filter (fun i => firstIn π (C i) f)

omit [DecidableEq I] in
/-- Once only one unclaimed child remains, its unit-rate gate gives the
distinguished piece probability `y f`. Conditioning on the next piece proves
the corresponding bound for any number of children. -/
theorem singleton_win_le {y : P → ℝ} {C : I → Finset P} {f : P} {S : Finset P} (J : Finset I)
    (hy : ∀ g ∈ S, 0 < y g) (hf : 0 ≤ y f)
    (hc : ∀ i ∈ J, C i ⊆ S ∧ f ∈ C i ∧ ∑ e ∈ C i, y e = 1) :
    plProb y S (fun π => (winning C f J π).card = 1) ≤ y f := by
  classical
  induction S using Finset.strongInductionOn generalizing J with
  | _ S ih =>
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · simpa [winning,plProb,plMean_const hy] using hf
    by_cases one : J.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp one
      obtain ⟨hsub,hfC,hm⟩ := hc i (mem_singleton_self i)
      have eq := plProb_congr y S (E := fun π => (winning C f {i} π).card = 1)
        (H := fun π => firstIn π (C i) f) (fun π => by
          by_cases h : firstIn π (C i) f <;> simp [winning,filter_singleton,h])
      rw [eq,pl_first hy hsub hfC,hm,div_one]
    obtain ⟨i,hi⟩ := hJ
    have hs : S.Nonempty := ⟨f,(hc i hi).1 (hc i hi).2.1⟩
    change plMean y S _ ≤ _
    rw [plMean_step y hs]
    calc
      _ ≤ ∑ e ∈ S, y e / (∑ g ∈ S, y g) * y f := by
        apply sum_le_sum
        intro e he
        apply mul_le_mul_of_nonneg_left _ (div_pos (hy e he) (sum_pos hy hs)).le
        by_cases ef : e = f
        · subst e
          have wins (π : List P) : winning C f J (f :: π) = J := by
            ext j
            by_cases hj : j ∈ J
            · simp [winning,hj,(hc j hj).2.1]
            · simp [winning,hj]
          simpa [wins,one,plMean_const (fun g hg => hy g (mem_of_mem_erase hg))] using hf
        · let K := J.filter (fun i => e ∉ C i)
          have wins (π : List P) : winning C f J (e :: π) = winning C f K π := by
            ext j
            by_cases h : e ∈ C j <;> simp [winning,K,h,ef]
          have valid (j : I) (hj : j ∈ K) := hc j (mem_filter.mp hj).1
          have bound := ih _ (erase_ssubset he) K (fun g hg => hy g (mem_of_mem_erase hg))
            (fun j hj => And.intro (fun g hg => mem_erase.mpr
              ⟨fun eq => (mem_filter.mp hj).2 (eq ▸ hg),(valid j hj).1 hg⟩) (valid j hj).2)
          apply le_trans _ bound
          apply le_of_eq
          unfold plProb
          apply congrArg (plMean y (S.erase e))
          funext π
          by_cases h : (winning C f K π).card = 1 <;> simp [wins,h]
      _ = y f := by rw [← sum_mul, ← Finset.sum_div, div_self (sum_pos hy hs).ne', one_mul]

omit [DecidableEq I] in
theorem mean_win_count {y : P → ℝ} {C : I → Finset P} {f : P} {S : Finset P} (J : Finset I)
    (hy : ∀ g ∈ S, 0 < y g) (hc : ∀ i ∈ J, C i ⊆ S ∧ f ∈ C i ∧ ∑ e ∈ C i, y e = 1) :
    plMean y S (fun π => ((winning C f J π).card : ℝ)) = J.card * y f := by
  classical
  simp only [winning, ← sum_boole, mean_sum]
  calc
    _ = ∑ _i ∈ J, y f := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hS,hf,hm⟩ := hc i hi
      change plProb y S _ = _
      rw [pl_first hy hS hf,hm,div_one]
    _ = _ := by simp

theorem erase_surplus_sum (W J : Finset I) (hs : W ⊆ J) :
    (∑ i ∈ J, (((W.card - 1 : ℕ) : ℝ) - (((W.erase i).card - 1 : ℕ) : ℝ))) =
      W.card - (if W.card = 1 then (1 : ℝ) else 0) := by
  classical
  calc
    _ = ∑ i ∈ J, if i ∈ W ∧ 2 ≤ W.card then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ W
      · rw [card_erase_of_mem hi]
        have pos := card_pos.mpr (show W.Nonempty from ⟨i,hi⟩)
        by_cases many : 2 ≤ W.card
        · rw [ite_eq_left_iff.mpr (fun hn => (hn ⟨hi,many⟩).elim),
            Nat.cast_sub (by omega : 1 ≤ W.card - 1), Nat.cast_sub (by omega : 1 ≤ W.card)]
          simp
        · simp [show W.card = 1 by omega]
      · simp [hi]
    _ = _ := by
      by_cases h : 2 ≤ W.card
      · simp [h, show W.card ≠ 1 by omega,inter_eq_right.mpr hs]
      · have hh : ∀ i, ¬(i ∈ W ∧ 2 ≤ W.card) := fun i hi => h hi.2
        simp only [hh,ite_false,sum_const_zero]
        interval_cases e : W.card <;> norm_num

/-- Summed decrease in the unnormalized within-piece surplus on uniformly
deleting one child. Division by `k * y f` yields the increment `1 - 1/k`. -/
theorem within_erase_gain {y : P → ℝ} {C : I → Finset P} {f : P} {S : Finset P} (J : Finset I)
    (hy : ∀ g ∈ S, 0 < y g) (hf : 0 ≤ y f)
    (hc : ∀ i ∈ J, C i ⊆ S ∧ f ∈ C i ∧ ∑ e ∈ C i, y e = 1) :
    (J.card - 1 : ℝ) * y f ≤
      ∑ i ∈ J, (plMean y S (fun π => (((winning C f J π).card - 1 : ℕ) : ℝ)) -
        plMean y S (fun π => (((winning C f (J.erase i) π).card - 1 : ℕ) : ℝ))) := by
  classical
  have er (π : List P) (i : I) : winning C f (J.erase i) π = (winning C f J π).erase i := by
    ext j
    simp [winning,and_assoc]
  have sing := singleton_win_le J hy hf hc
  have bound : plMean y S (fun π => if (winning C f J π).card = 1 then (1 : ℝ) else 0) ≤ y f := by
    apply le_trans _ sing
    unfold plProb
    apply le_of_eq
    apply congrArg (plMean y S)
    funext π
    by_cases hh : (winning C f J π).card = 1 <;> simp [hh]
  have eq (π : List P) := erase_surplus_sum (winning C f J π) J (filter_subset ..)
  simp_rw [er, ← mean_sub, ← mean_sum, eq, mean_sub, mean_win_count J hy hc]
  linarith only [bound]

/-- Summed deletion gain for the actual normalized surplus of a positive
piece, using the unit covering mass of each of its nonroot vertices. -/
theorem withinScore_erase_gain {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r : V} {B : ℕ} {y : Piece G r B → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ)
    {f : Piece G r B} (hf : f ∈ positivePieces y) {J : Finset V} (hJ : J ⊆ f.covered) :
    let S := positivePieces y
    (J.card : ℝ) - 1 ≤ ∑ i ∈ J, (withinScore y S f J - withinScore y S f (J.erase i)) := by
  classical
  let S := positivePieces y
  have hy (g : Piece G r B) (hg : g ∈ S) : 0 < y g := (mem_filter.mp hg).2
  have gate (i : V) (hi : i ∈ J) :
      covering S i ⊆ S ∧ f ∈ covering S i ∧ (∑ e ∈ covering S i, y e) = 1 :=
    ⟨filter_subset .., mem_filter.mpr ⟨hf, hJ hi⟩,
      (sum_positive_cover h i).trans (h.coverage i (fun e => f.no_root (e ▸ hJ hi)))⟩
  have gain := within_erase_gain J hy (hy f hf).le gate
  have eval (K : Finset V) :
      plMean y S (fun π => (((winning (covering S) f K π).card - 1 : ℕ) : ℝ)) =
        withinScore y S f K * y f := by
    rw [withinScore, div_mul_cancel₀ _ (hy f hf).ne']
    apply congrArg (plMean y S)
    funext π
    have eq : winning (covering S) f K π = K.filter (fun i => claimant π S i = some f) := by
      ext i
      exact Iff.trans mem_filter (Iff.symm mem_filter)
    rw [eq]
  simp_rw [eval, ← sub_mul] at gain
  rw [← sum_mul] at gain
  exact le_of_mul_le_mul_right gain (hy f hf)

end
end MWISTMLST.MLST

