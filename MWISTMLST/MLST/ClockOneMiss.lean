module

public import MWISTMLST.MLST.ClockCommon
import Mathlib.Tactic

/-! # Section 7.1. Keeping the common clock and every one-miss clock -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem correction_erase {I J : Finset V} (hs : I ⊆ J) (hsize : 2 ≤ I.card) (k : V) :
    Clock.correction I (J.erase k) =
      1 - (I.card : ℝ) + (if k ∈ I then 1 else 0) := by
  have hne : (I.erase k).Nonempty := card_pos.mp (by
    rw [card_erase_eq_ite]; split <;> omega)
  obtain ⟨b,hb⟩ := hne
  obtain ⟨hb',hbI⟩ := mem_erase.mp hb
  have hd : ¬ Disjoint I (J.erase k) :=
    not_disjoint_iff.mpr ⟨b, hbI, mem_erase.mpr ⟨hb',hs hbI⟩⟩
  rw [Clock.correction, ite_eq_right hd]
  have he : I.filter (fun i => i ∈ J.erase k) = I.erase k := by ext; simp; grind
  rw [sum_boole, he, card_erase_eq_ite]
  split <;> simp_all [Nat.cast_sub (show 1 ≤ I.card by omega)]
  ring

variable [Fintype V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

omit [Fintype V] in
theorem oneMiss_weight (y : P → ℝ) (S : Finset P) (v : V) (J : Finset V) (i : V) :
    oneMissAt y S v J i = ∑ g ∈ S,
      if g ∈ activePieces S v ∧ J \ g.covered = {i} then y g else 0 := by
  unfold oneMissAt gateMass
  have he : (activePieces S v).filter (fun g => J \ g.covered = {i}) =
      S.filter (fun g => g ∈ activePieces S v ∧ J \ g.covered = {i}) := by
    ext g; simp [activePieces]; tauto
  rw [he, sum_filter]

/-- Unsymmetrized bound for every child subset. In particular this retains
each of the individual one-miss rates used by the three-child argument. -/
theorem withinScore_oneMiss {y : P → ℝ} {θ : V → ℝ} (feas : PieceFeasible y θ)
    {f : P} (hf : f ∈ positivePieces y) {J : Finset V} (hJ : J ⊆ f.covered) (v : V) :
    (∑ I ∈ Clock.subsets J, (-1 : ℝ)^I.card /
      oneMissRate J I (commonAt y (positivePieces y) v J) (oneMissAt y (positivePieces y) v J)) ≤
        withinScore y (positivePieces y) f J := by
  classical
  let S := positivePieces y
  let A := activePieces S v
  let C (g : P) := g ∈ A ∧ J ⊆ g.covered
  let D (g : P) (i : V) := g ∈ A ∧ J \ g.covered = {i}
  let K (g : P) := if C g then J else
    if h : ∃ i ∈ J, D g i then J.erase h.choose else ∅
  have excl {g : P} (h : C g) (i : V) : ¬D g i := by
    intro hi
    have hzero := sdiff_eq_empty_iff_subset.mpr h.2
    simpa [hzero] using hi.2
  have uniq {g : P} {i k : V} (hi : D g i) (hk : D g k) : i = k :=
    singleton_inj.mp (hi.2.symm.trans hk.2)
  apply withinScore_block feas hf hJ K
  · intro g
    unfold K
    split
    next h => exact h.2
    split
    next h =>
      intro j hj
      obtain ⟨hji,hj⟩ := mem_erase.mp hj
      by_contra hbad
      have he := h.choose_spec.2.2
      have hm : j ∈ J \ g.covered := mem_sdiff.mpr ⟨hj,hbad⟩
      exact hji (mem_singleton.mp (he ▸ hm))
    · exact empty_subset _
  · intro I hi
    obtain ⟨hs,hsize⟩ := mem_filter.mp hi
    have sub : I ⊆ J := mem_powerset.mp hs
    let a := commonAt y S v J
    let s := oneMissAt y S v J
    let t := ∑ i ∈ J, s i
    have arith : oneMissRate J I a s =
        I.card + ((1 - I.card)*a + ∑ i ∈ J, (1 - I.card + (if i ∈ I then 1 else 0)) * s i) := by
      have he : (∑ i ∈ J, if i ∈ I then s i else 0) = ∑ i ∈ I, s i := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
      simp only [oneMissRate, sum_add_distrib, sum_const, nsmul_eq_mul,
        add_mul, ite_mul, one_mul, zero_mul, he, ← mul_sum]
      ring
    rw [arith]
    congr 1
    change _ * commonAt y S v J + (∑ i ∈ J, _ * oneMissAt y S v J i) = _
    simp only [common_weight, oneMiss_weight, mul_sum, mul_ite, mul_zero]
    rw [sum_comm (s := J) (t := S), ← sum_add_distrib]
    apply sum_congr rfl
    intro g hg
    change (if C g then _ else 0) + (∑ i ∈ J, if D g i then _ else 0) = _
    by_cases hc : C g
    · simp [K, hc, excl hc, correction_of_subset (card_pos.mp (by omega)) sub, mul_comm]
    by_cases hd : ∃ i ∈ J, D g i
    · let l := hd.choose
      have hl := hd.choose_spec
      have test (i : V) (hi : i ∈ J) : D g i ↔ i = l :=
        ⟨fun h => uniq h hl.2, fun eq => eq ▸ hl.2⟩
      rw [sum_congr rfl (fun i hi => if_congr (test i hi) rfl rfl)]
      simp [K,hc,hd,correction_erase sub hsize, l, hl.1, mul_comm]
    · have no (i : V) (hi : i ∈ J) : ¬D g i := fun hh => hd ⟨i,hi,hh⟩
      rw [sum_eq_zero (fun i hi => ite_eq_right (no i hi))]
      simp [K,hc,hd]

end
end MWISTMLST.MLST
