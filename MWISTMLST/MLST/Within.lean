module

public import MWISTMLST.MLST.FirstClaim
public import MWISTMLST.MLST.OrderConditional
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

/-! # Inclusion–exclusion for the within-piece score (Lemma 9) -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

private theorem alternating_powerset {V : Type*} [DecidableEq V] (W : Finset V) :
    (∑ I ∈ W.powerset, (-1 : ℝ) ^ I.card) = if W = ∅ then 1 else 0 := by
  induction W using Finset.induction_on with
  | empty => simp
  | insert a W ha _ =>
    rw [sum_powerset_insert ha]
    have hsign (I : Finset V) (hI : I ∈ W.powerset) :
        (-1 : ℝ) ^ (insert a I).card = -((-1 : ℝ) ^ I.card) := by
      rw [card_insert_of_notMem (fun h => ha (mem_powerset.mp hI h)), pow_succ]
      ring
    rw [sum_congr rfl hsign, sum_neg_distrib]
    simp

theorem surplus_alternating {V : Type*} (W : Finset V) :
    ((W.card - 1 : ℕ) : ℝ) =
      ∑ I ∈ W.powerset.filter (fun I => 2 ≤ I.card), (-1 : ℝ) ^ I.card := by
  classical
  have h := sum_filter_add_sum_filter_not W.powerset (fun I => 2 ≤ I.card)
    (fun I => (-1 : ℝ) ^ I.card)
  have low : (∑ I ∈ W.powerset.filter (fun I => ¬ 2 ≤ I.card), (-1 : ℝ) ^ I.card) =
      1 - W.card := by
    rw [sum_filter]
    calc
      _ = ∑ I ∈ W.powerset,
          ((if I = ∅ then (1 : ℝ) else 0) - (if I.card = 1 then 1 else 0)) := by
        apply sum_congr rfl
        intro I _
        rcases Nat.eq_zero_or_pos I.card with h | h
        · simp [card_eq_zero.mp h]
        · have hne := (card_pos.mp h).ne_empty
          by_cases h1 : I.card = 1
          · simp [h1,hne]
          · simp [hne,h1,show 2 ≤ I.card by omega]
      _ = _ := by
        rw [sum_sub_distrib]
        have h1 : W.powerset.filter (fun I => I.card = 1) = W.powersetCard 1 := by
          ext; simp
        simp [h1]
  rw [low, alternating_powerset] at h
  rcases eq_empty_or_nonempty W with rfl | hn
  · norm_num [sum_filter]
  · rw [Nat.cast_sub (card_pos.mpr hn), Nat.cast_one]
    rw [ite_eq_right hn.ne_empty] at h
    linarith

theorem firstIn_biUnion {V P : Type*} [DecidableEq P]
    (A : V → Finset P) (I : Finset V) (f : P) (π : List P)
    (hI : I.Nonempty) (hf : ∀ i ∈ I, f ∈ A i) :
    firstIn π (I.biUnion A) f ↔ ∀ i ∈ I, firstIn π (A i) f := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at hI
  | insert i J hi ih =>
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp
    · rw [biUnion_insert, firstIn_union (hf _ (mem_insert_self ..)) (by
        obtain ⟨j,hj⟩ := hJ
        exact mem_biUnion.mpr ⟨j,hj,hf _ (mem_insert_of_mem hj)⟩)]
      rw [ih hJ (fun j hj => hf _ (mem_insert_of_mem hj))]
      simp

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B


open Classical in
private theorem within_pointwise (S : Finset P) (v : V) (f : P) (hf : f ∈ S) (π : List P) :
    ((claimedCount π S v f - 1 : ℕ) : ℝ) =
      ∑ I ∈ (f.children v).powerset.filter (fun I => 2 ≤ I.card),
        (if firstIn π (I.biUnion (covering S)) f then (-1 : ℝ)^I.card else 0) := by
  classical
  let W := wonChildren π S v f
  let J := f.children v
  have hw : W ⊆ J := filter_subset .. 
  have hI (I : Finset V) (hi : I ⊆ J) (hne : I.Nonempty) :
      firstIn π (I.biUnion (covering S)) f ↔ I ⊆ W := by
    rw [firstIn_biUnion (covering S) I f π hne (fun i h =>
      mem_filter.mpr ⟨hf,(mem_filter.mp (hi h)).1⟩)]
    exact ⟨fun h i h' => mem_filter.mpr ⟨hi h',h i h'⟩, fun h i h' => (mem_filter.mp (h h')).2⟩
  rw [← sum_filter]
  change ((W.card - 1 : ℕ) : ℝ) = _
  rw [surplus_alternating]
  apply sum_congr _ (fun _ _ => rfl)
  ext I
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hi,hs⟩
    have hJ := hi.trans hw
    exact ⟨⟨hJ,hs⟩,(hI _ hJ (card_pos.mp (by omega))).2 hi⟩
  · rintro ⟨⟨hi,hs⟩,h⟩
    exact ⟨(hI _ hi (card_pos.mp (by omega))).1 h,hs⟩

/-- Lemma 9. Given a prefix, winning every child in `I` means that the
piece is first among the union of their covering families. -/
theorem within_conditional (y : P → ℝ) (S R : Finset P) (σ : List P)
    (v : V) (f : P) (hf : f ∈ S) :
    plMean y R (fun t => ((claimedCount (σ ++ t) S v f - 1 : ℕ) : ℝ)) =
      ∑ I ∈ (f.children v).powerset.filter (fun I => 2 ≤ I.card),
        (-1 : ℝ)^I.card * plProb y R (fun t => firstIn (σ ++ t) (I.biUnion (covering S)) f) := by
  classical
  simp only [plMean, plProb, within_pointwise S v f hf, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  apply sum_congr rfl
  intro t _
  split_ifs <;> ring

/-- The number of inclusion–exclusion terms per active piece is at most
`2^(2B)`. -/
theorem within_term_bound (v : V) (f : P) :
    ((f.children v).powerset.filter (fun I => 2 ≤ I.card)).card ≤ 2 ^ (2 * B) := by
  have h := card_le_card (filter_subset (fun I : Finset V => 2 ≤ I.card) (f.children v).powerset)
  rw [card_powerset] at h
  exact h.trans (Nat.pow_le_pow_right (by decide)
    ((card_le_card (filter_subset ..)).trans f.size_le))

end
end MWISTMLST.MLST
