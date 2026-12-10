module

public import MWISTMLST.MLST.ClockSurvival
import Mathlib.Tactic

/-! # Section 7.1. Averaging the one-miss rates -/
@[expose] public section
namespace MWISTMLST.MLST.Clock
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

def independentSurplus (p : ι → ℝ) := (∑ i, p i) - 1 + ∏ i, (1 - p i)

/-- At fixed product of independent survival probabilities, their expected
surplus is minimized when they agree. Taking a secondary minimizer of their
sum handles the tie when two survivors are the only ones present. -/
theorem geometric_averaging [Nonempty ι] (p : ι → ℝ) (c : ℝ) (pc : ∀ i, p i ∈ Set.Icc 0 1)
    (hc : 0 ≤ c) (hprod : ∏ i, p i = c ^ Fintype.card ι) :
    independentSurplus (fun _ : ι => c) ≤ independentSurplus p := by
  classical
  let A := Set.Icc (0 : ι → ℝ) 1 ∩ {q | ∏ i, q i = c ^ Fintype.card ι}
  have compact : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hp : p ∈ A := ⟨⟨fun i => (pc i).1, fun i => (pc i).2⟩, hprod⟩
  have cont : Continuous (independentSurplus (ι := ι)) := by unfold independentSurplus; fun_prop
  obtain ⟨z,hz,hzmin⟩ := compact.exists_isMinOn ⟨_,hp⟩ cont.continuousOn
  let B := A ∩ {q | independentSurplus q = independentSurplus z}
  have compB : IsCompact B := compact.inter_right (isClosed_eq cont continuous_const)
  obtain ⟨x,hx,hxmin⟩ := compB.exists_isMinOn (show B.Nonempty from ⟨z,hz,rfl⟩)
    (f := fun q => ∑ i, q i) (by fun_prop)
  have allEq (i j : ι) : x i = x j := by
    by_contra ne
    have hne : i ≠ j := fun e => ne (congrArg x e)
    let m := Real.sqrt (x i * x j)
    let w := fun k => if k = i ∨ k = j then m else x k
    let T := (univ.erase i).erase j
    have h₀ (k) : 0 ≤ x k := hx.1.1.1 k
    have h₁ (k) : x k ≤ 1 := hx.1.1.2 k
    have hm : 0 ≤ m := Real.sqrt_nonneg _
    have hms : m^2 = x i * x j := Real.sq_sqrt (mul_nonneg (h₀ _) (h₀ _))
    have hm1 : m ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right (h₁ i) (h₀ j), h₁ j]
    have strict : m+m < x i + x j := by
      by_contra! h
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne),
        mul_self_le_mul_self (add_nonneg (h₀ _) (h₀ _)) h]
    have hT (k) (hk : k ∈ T) : w k = x k := by
      simp [w, (mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).1]
    have sum_split (u : ι → ℝ) : (∑ k, u k) = (∑ k ∈ T, u k) + u j + u i := by
      rw [sum_erase_add _ _ (mem_erase.mpr ⟨hne.symm, mem_univ _⟩), sum_erase_add _ _ (mem_univ i)]
    have prod_split (u : ι → ℝ) : (∏ k, u k) = (∏ k ∈ T, u k) * u j * u i := by
      rw [prod_erase_mul _ _ (mem_erase.mpr ⟨hne.symm, mem_univ _⟩),
        prod_erase_mul _ _ (mem_univ i)]
    have hs : (∑ k, w k) = (∑ k ∈ T, x k) + m + m := by
      rw [sum_split, sum_congr rfl hT]; simp [w]
    have hw : w ∈ A := by
      refine ⟨⟨fun k => by dsimp [w]; split <;> first | exact hm | exact h₀ k,
        fun k => by dsimp [w]; split <;> first | exact hm1 | exact h₁ k⟩, ?_⟩
      have prodx : ∏ k, x k = c ^ Fintype.card ι := hx.1.2
      change (∏ k, w k) = _
      rw [← prodx, prod_split w, prod_split x, prod_congr rfl hT]
      simp only [w, true_or, or_true, ite_true]
      nlinarith only [congrArg ((∏ k ∈ T, x k) * ·) hms]
    let P := ∏ k ∈ T, (1 - x k)
    have hpp : P ≤ 1 := calc
      _ ≤ ∏ _k ∈ T, (1 : ℝ) :=
        prod_le_prod₀ (fun k _ => sub_nonneg.mpr (h₁ k)) (fun k _ => by linarith [h₀ k])
      _ = _ := by simp
    have hobj : independentSurplus w ≤ independentSurplus x := by
      unfold independentSurplus
      rw [hs, sum_split x, prod_split, prod_split (fun k => 1 - x k),
        prod_congr rfl (fun k hk => congrArg (1 - ·) (hT k hk))]
      simp only [w, or_true, true_or, ite_true]
      change _ + P * _ * _ ≤ _ + P * _ * _
      nlinarith only [mul_nonneg (sub_nonneg.mpr hpp) (sub_nonneg.mpr strict.le),
        congrArg (P * ·) hms]
    have hwB : w ∈ B := ⟨hw, le_antisymm (hobj.trans_eq hx.2) (hzmin hw)⟩
    have : (∑ k, x k) ≤ ∑ k, w k := hxmin hwB
    rw [hs, sum_split x] at this
    linarith
  let i : ι := Classical.arbitrary ι
  have hxc : x i = c := by
    apply (pow_left_inj₀ (hx.1.1.1 i) hc (Fintype.card_pos_iff.mpr ⟨i⟩).ne').mp
    calc
      (x i)^Fintype.card ι = ∏ _k : ι, x i := by simp
      _ = ∏ k, x k := prod_congr rfl fun _ _ => allEq _ _
      _ = _ := hx.1.2
  have he : x = fun _ : ι => c := funext (fun j => (allEq j i).trans hxc)
  exact he ▸ hx.2.le.trans (hzmin hp)

end
end MWISTMLST.MLST.Clock
