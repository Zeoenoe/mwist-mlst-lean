module

public import MWISTMLST.MLST.Within
public import MWISTMLST.MLST.CycleRepair
import Mathlib.Tactic

/-! # Section 6. Conditional evaluation and deterministic piece orders -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B


/-- Pinning makes the root's assigned children exactly its graph neighbors,
independently of which positive piece makes the first claim. -/
theorem root_childCount {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ) (π : List P)
    (hπ : ∀ f ∈ positivePieces y, f ∈ π) :
    childCount π (positivePieces y) r = degree (edges G) r := by
  classical
  rw [degree_edges, ← G.card_neighborFinset_eq_degree]
  unfold childCount
  congr 1
  ext i
  simp only [mem_filter, mem_erase, mem_univ, and_true, G.mem_neighborFinset]
  by_cases hi : i = r
  · simp [hi]
  obtain ⟨f,win⟩ := claimant_exists hπ (covering_nonempty hf hi)
  have covered := (mem_filter.mp (firstIn_mem_set (A := covering (positivePieces y) i) win)).2
  simp only [assignedParent, win, Option.map_some, Option.getD_some]
  constructor
  · rintro ⟨_,h⟩
    simpa only [h] using f.adj i covered
  · exact fun hadj => ⟨hi,f.pinned i covered hadj⟩

/-- The root mark is decided by the first member of the two families in the
prefix. If the prefix has missed both, the original mark probability applies. -/
theorem prefix_mark_probability {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    {v : V} (hv : v ≠ r) (R : Finset P) (σ : List P)
    (hR : R ⊆ positivePieces y) (hS : positivePieces y ⊆ σ.toFinset ∪ R) :
    let S := positivePieces y
    let A := covering S v ∪ rootedPieces S v
    plProb y R (fun t => marked S (σ ++ t) v) =
      match σ.find? (fun e => decide (e ∈ A)) with
      | none => rootMass y v / (1 + rootMass y v)
      | some a => if a ∈ rootedPieces S v then 1 else 0 := by
  classical
  dsimp only
  let S := positivePieces y
  let K := rootedPieces S v
  let A := covering S v ∪ K
  have hA : A ⊆ σ.toFinset ∪ R := (union_subset (filter_subset ..) (filter_subset ..)).trans hS
  have hp (e : P) (he : e ∈ R) : 0 < y e := (mem_filter.mp (hR he)).2
  have hsum : ∑ f ∈ A, y f = 1 + rootMass y v := by
    change (∑ f ∈ covering S v ∪ rootedPieces S v, y f) = _
    rw [sum_union (rooted_disjoint_covering S v),sum_positive_cover hf,hf.coverage v hv]
    rfl
  have hprob (f : P) (hf' : f ∈ K) := pl_prefix_first (g := f) σ hp hA (mem_union_right _ hf')
  calc
    _ = ∑ f ∈ K, plProb y R (fun t => firstIn (σ ++ t) A f) := by
      unfold plProb plMean
      change (∑ t ∈ orders R, orderWeight y t * (if marked S (σ ++ t) v then 1 else 0)) = _
      simp_rw [marked_indicator]
      simp only [mul_sum]
      rw [sum_comm]
    _ = _ := by
      change _ = match σ.find? (fun e => decide (e ∈ A)) with
        | none => rootMass y v / (1 + rootMass y v)
        | some a => if a ∈ K then 1 else 0
      cases h : σ.find? (fun e => decide (e ∈ A)) with
      | none =>
        rw [← hsum]
        exact (sum_congr rfl (fun f hf' => by simpa [h] using hprob f hf')).trans
          (Finset.sum_div ..).symm
      | some a =>
        calc
          _ = ∑ f ∈ K, if a = f then (1:ℝ) else 0 :=
            sum_congr rfl fun f hf' => by simpa [h] using hprob f hf'
          _ = _ := by simp

omit [Fintype V] in
/-- The two witnesses for a fixed pair use the same `g,f,j`. Their
intersection is a single two-stage event with the union of the two gates. -/
theorem witness_intersection (S : Finset P) (v j i k : V) (g f : P)
    (hg : g ∈ activePieces S v) (hi : f ∈ covering S i) (hk : f ∈ covering S k) (π : List P) :
    witnessEvent S v j i g f π ∧ witnessEvent S v j k g f π ↔
      twoStage π ((activePieces S v ∪ covering S j ∪ covering S i) ∪
        (activePieces S v ∪ covering S j ∪ covering S k)) (covering S i ∪ covering S k) g f :=
  twoStage_inter (mem_union_left _ (mem_union_left _ hg))
    (mem_union_left _ (mem_union_left _ hg)) hi hk π

omit [Fintype V] in
/-- Two-child witness choices use two table entries and one intersection entry. -/
theorem witness_union_probability (y : P → ℝ) (S R : Finset P) (σ : List P)
    (v j i k : V) (g f : P) (hg : g ∈ activePieces S v)
    (hi : f ∈ covering S i) (hk : f ∈ covering S k) :
    plProb y R (fun t => witnessUnion S v g f (j, {i, k}) (σ ++ t)) =
      plProb y R (fun t => witnessEvent S v j i g f (σ ++ t)) +
      plProb y R (fun t => witnessEvent S v j k g f (σ ++ t)) -
      plProb y R (fun t => twoStage (σ ++ t)
        ((activePieces S v ∪ covering S j ∪ covering S i) ∪
          (activePieces S v ∪ covering S j ∪ covering S k)) (covering S i ∪ covering S k) g f) := by
  classical
  simp only [plProb, plMean, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  simp only [← witness_intersection S v j i k g f hg hi hk]
  have hu : witnessUnion S v g f (j, {i, k}) (σ ++ t) ↔
      witnessEvent S v j i g f (σ ++ t) ∨ witnessEvent S v j k g f (σ ++ t) := by
    simp [witnessUnion]
  simp only [hu]
  by_cases ei : witnessEvent S v j i g f (σ ++ t) <;>
    by_cases ek : witnessEvent S v j k g f (σ ++ t) <;> simp [ei, ek]

/-- There are at most cubically many eligible choices for a fixed ordered
pair of pieces. The two child indices form an unordered singleton or pair. -/
theorem witness_choice_bound (v : V) (g f : P) :
    (witnessChoices v g f).card ≤
      Fintype.card V * (Fintype.card V + (Fintype.card V).choose 2) := by
  classical
  let J := (f.children v) \ g.covered
  have sub : J.powerset.filter (fun A => 1 ≤ A.card ∧ A.card ≤ 2) ⊆
      (univ : Finset V).powersetCard 1 ∪ univ.powersetCard 2 := by
    intro A ha
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp ha
    simp only [mem_union, mem_powersetCard, subset_univ, true_and]
    omega
  have bound := (card_le_card sub).trans (card_union_le ..)
  rw [card_powersetCard, card_powersetCard, card_univ, Nat.choose_one_right] at bound
  exact (card_product ..).le.trans (Nat.mul_le_mul (card_le_univ _) bound)

/-- The signed score whose conditional expectation is maximized. -/
def repairScore (y : P → ℝ) (π : List P) : ℝ :=
  totalScore y (positivePieces y) π - 2 * (marks (positivePieces y) π).card

/-- The conditional child count in the high-active-mass branch uses a
single first-arrival entry for each proposed child. -/
theorem conditional_childCount {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (R : Finset P) (σ : List P) (hS : positivePieces y ⊆ σ.toFinset ∪ R) (v : V) :
    let S := positivePieces y
    plMean y R (fun t => (childCount (σ ++ t) S v : ℝ)) =
      ∑ f ∈ activePieces S v, ∑ i ∈ f.children v,
        plProb y R (fun t => firstIn (σ ++ t) (covering S i) f) := by
  classical
  dsimp only
  let S := positivePieces y
  have hit (t : List P) (ht : t ∈ orders R) (i : V) (hi : i ≠ r) :
      ∃ f, claimant (σ ++ t) S i = some f := by
    apply claimant_exists _ (covering_nonempty hf hi)
    intro f hf'
    rcases mem_union.mp (hS hf') with h | h
    · exact List.mem_append_left _ (List.mem_toFinset.mp h)
    · exact List.mem_append_right _ (List.mem_toFinset.mp ((mem_orders.mp ht).2 ▸ h))
  unfold plMean plProb
  calc
    _ = ∑ t ∈ orders R, ∑ f ∈ activePieces S v, ∑ i ∈ f.children v,
        orderWeight y t * (if firstIn (σ ++ t) (covering S i) f then 1 else 0) := by
      apply sum_congr rfl
      intro t ht
      change orderWeight y t * (childCount (σ ++ t) S v : ℝ) = _
      rw [childCount_eq_sum (hit t ht)]
      simp only [Nat.cast_sum, mul_sum]
      apply sum_congr rfl
      intro f _
      simp only [claimedCount, wonChildren, ← sum_boole, mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases h : claimant (σ ++ t) S i = some f
      · simp [h, show firstIn (σ ++ t) (covering S i) f from h]
      · simp [h, show ¬firstIn (σ ++ t) (covering S i) f from h]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

/-- Lemma 9. Maximizing the prefix conditional value of the Section 6
score produces a permutation of the positive support with the asserted value. -/
theorem lem_mlst_conditional (y : P → ℝ) :
    let S := positivePieces y
    let π := mlstGreedyOrder y S (repairScore y)
    π.Nodup ∧ π.toFinset = S ∧ plMean y S (repairScore y) ≤ repairScore y π :=
  mlstGreedyOrder_spec (S := positivePieces y) (fun _ hf => (mem_filter.mp hf).2) _

/-- Sections 5–6 interface: every feasible cover gives a deterministically
chosen order and admits a repaired spanning tree meeting its expected score. -/
theorem mlst_order_repaired_tree {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    let S := positivePieces y
    let π := mlstGreedyOrder y S (repairScore y)
    ∃ T ∈ trees G, 1 + plMean y S (repairScore y) ≤ (leaves T).card ∧
      1 + repairScore y π ≤ (leaves T).card := by
  obtain ⟨_, he, hmean⟩ := lem_mlst_conditional y
  let π := mlstGreedyOrder y (positivePieces y) (repairScore y)
  have hcover (f : P) (hf' : f ∈ positivePieces y) : f ∈ π := by
    exact List.mem_toFinset.mp (he ▸ hf')
  obtain ⟨_, _, _, _, _, _, T, hT, _, hl⟩ := lem_mlst_repair hf hG hn π hcover
  refine ⟨T, hT, ?_, ?_⟩
  · change plMean y (positivePieces y) (repairScore y) ≤
      totalScore y (positivePieces y) π - 2 * (marks (positivePieces y) π).card at hmean
    linarith
  · change 1 + (totalScore y (positivePieces y) π - _) ≤ _
    linarith

end
end MWISTMLST.MLST
