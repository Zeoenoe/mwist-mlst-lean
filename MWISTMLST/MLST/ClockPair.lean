module

public import MWISTMLST.MLST.ClockCommon
import Mathlib.Tactic

/-! # Section 7.1. Retaining a chosen pair's overlap -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem correction_pair (I : Finset V) {i j : V} (hn : i ≠ j) :
    Clock.correction I {i, j} = if i ∈ I ∧ j ∈ I then -1 else 0 := by
  classical
  unfold Clock.correction
  rw [sum_boole, filter_mem_eq_inter, inter_comm]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
    simp [hi, hj, hn, Finset.disjoint_insert_right, Finset.disjoint_singleton_right,
      insert_inter_of_mem, insert_inter_of_notMem]
  norm_num

private theorem sum_pair_subsets (J : Finset V) {i j : V}
    (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j) (F : ℕ → ℝ) :
    (∑ I ∈ Clock.subsets J, if i ∈ I ∧ j ∈ I then F I.card else 0) =
      ∑ n ∈ range (J.card-2+1), ((J.card-2).choose n : ℝ) * F (n+2) := by
  classical
  let T := (J.erase i).erase j
  have hi' : i ∉ T := fun h => notMem_erase i J (mem_erase.mp h).2
  have hj' : j ∉ T := notMem_erase j (J.erase i)
  have hj'' : j ∈ J.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  have hcard : T.card = J.card - 2 := by
    simp only [T, card_erase_of_mem hj'', card_erase_of_mem hi]; omega
  have dec : J = insert i (insert j T) := by simp [T, hj'', hi]
  rw [Clock.subsets, sum_filter, dec, sum_powerset_insert, sum_powerset_insert, sum_powerset_insert]
  · have hI {I : Finset V} (h : I ∈ T.powerset) : i ∉ I ∧ j ∉ I :=
      ⟨fun h' => hi' (mem_powerset.mp h h'), fun h' => hj' (mem_powerset.mp h h')⟩
    have count {I : Finset V} (h : I ∈ T.powerset) :
        (insert i (insert j I)).card = I.card+2 := by
      rw [card_insert_of_notMem (by simp [hij,(hI h).1]), card_insert_of_notMem (hI h).2]
    suffices eq : (∑ u ∈ T.powerset, F (u.card+2)) =
        ∑ n ∈ range (J.card-2+1), ((J.card-2).choose n : ℝ) * F (n+2) by
      simpa +contextual [hI, hij, hij.symm, count, ← dec] using eq
    rw [← hcard, sum_powerset]
    exact sum_congr rfl (fun n _ => by simpa using sum_powersetCard n T (fun j => F (j+2)))
  · exact hj'
  · exact hj'
  · simp [hij, hi']

def pairRate (I : Finset V) (i j : V) (a b : ℝ) :=
  (I.card : ℝ) - (I.card-1 : ℝ)*a - (if i ∈ I ∧ j ∈ I then b-a else 0)

theorem clockP_subsets (J : Finset V) {i j : V} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j)
    (a b : ℝ) : clockP J.card a b =
      ∑ I ∈ Clock.subsets J, (-1 : ℝ)^I.card / pairRate I i j a b := by
  let base (n : ℕ) := (n : ℝ) - (n-1 : ℝ)*a
  let D (n : ℕ) := (-1 : ℝ)^n * (1 / (base n - (b-a)) - 1 / base n)
  have each (I : Finset V) : (-1 : ℝ)^I.card / pairRate I i j a b =
      (-1 : ℝ)^I.card / base I.card + (if i ∈ I ∧ j ∈ I then D I.card else 0) := by
    by_cases h : i ∈ I ∧ j ∈ I <;> simp [pairRate, D, base, h]
    ring
  simp_rw [each]
  rw [sum_add_distrib, sum_pair_subsets J hi hj hij, clockP, clockF_subsets]
  congr 1
  apply sum_congr rfl
  intro n _
  have eq : base (n+2) = 2-a+(n : ℝ)*(1-a) := by dsimp [base]; push_cast; ring
  simp [D, eq, pow_add]; ring

variable [Fintype V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

omit [Fintype V] in
theorem overlap_weight (y : P → ℝ) (S : Finset P) (i j : V) :
    overlapAt y S i j = ∑ g ∈ S, if i ∈ g.covered ∧ j ∈ g.covered then y g else 0 := by
  unfold overlapAt gateMass
  have eq : covering S i ∩ covering S j =
      S.filter (fun g => i ∈ g.covered ∧ j ∈ g.covered) := by ext g; simp [covering]; tauto
  rw [eq, sum_filter]

theorem withinScore_P {y : P → ℝ} {θ : V → ℝ} (feas : PieceFeasible y θ)
    {f : P} (hf : f ∈ positivePieces y) {J : Finset V} (hJ : J ⊆ f.covered) (v : V)
    {i j : V} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j) :
    clockP J.card (commonAt y (positivePieces y) v J) (overlapAt y (positivePieces y) i j) ≤
      withinScore y (positivePieces y) f J := by
  classical
  let S := positivePieces y
  let Q (g : P) := g ∈ activePieces S v ∧ J ⊆ g.covered
  let O (g : P) := i ∈ g.covered ∧ j ∈ g.covered
  have qo (g : P) (h : Q g) : O g := ⟨h.2 hi,h.2 hj⟩
  let K (g : P) := if Q g then J else if O g then {i,j} else ∅
  rw [clockP_subsets J hi hj hij]
  apply withinScore_block feas hf hJ K
  · intro g
    by_cases h : Q g
    · simpa [K,h] using h.2
    by_cases hh : O g
    · simpa [K,h,hh] using (insert_subset hh.1 (singleton_subset_iff.mpr hh.2))
    · simp [K,h,hh]
  · intro I hI
    obtain ⟨hs,hsize⟩ := mem_filter.mp hI
    have hne : I.Nonempty := card_pos.mp (by omega)
    let z : ℝ := if i ∈ I ∧ j ∈ I then 1 else 0
    have arith (a b : ℝ) : pairRate I i j a b =
        I.card + ((1-I.card+z)*a - z*b) := by
      by_cases h : i ∈ I ∧ j ∈ I <;> simp [pairRate,z,h] <;> ring
    rw [arith, common_weight, overlap_weight, mul_sum, mul_sum, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro g hg
    change _ * (if Q g then y g else 0) - z * (if O g then y g else 0) = _
    by_cases h : Q g
    · simp [K,h,qo g h,correction_of_subset hne (mem_powerset.mp hs)]; ring
    by_cases h' : O g <;> by_cases h'' : i ∈ I ∧ j ∈ I <;>
      simp [K,h,h',h'',z,correction_pair I hij]

end
end MWISTMLST.MLST
