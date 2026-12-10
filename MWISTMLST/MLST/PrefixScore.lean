module

public import MWISTMLST.MLST.PrefixTables
import Mathlib.Tactic

/-! # Section 6.3. Evaluation of the entire conditional score by Table 1 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

private theorem choose_congr_pred {A : Type*} {p q : A → Prop}
    (h : p = q) (hp : ∃ a, p a) (hq : ∃ a, q a) : hp.choose = hq.choose := by
  subst q
  rfl

theorem choose_max_congr {A : Type*} (s : Finset A) (hs : s.Nonempty)
    {f g : A → ℝ} (h : ∀ a ∈ s, f a = g a) :
    (s.exists_max_image f hs).choose = (s.exists_max_image g hs).choose := by
  apply choose_congr_pred
  funext a
  apply propext
  by_cases ha : a ∈ s
  · simp only [ha, true_and, h a ha]
    exact forall₂_congr fun b hb => by rw [h b hb]
  · simp [ha]

/-- Preselection uses the empty-prefix table on each eligible choice. -/
def cachedWitness (y : P → ℝ) (v : V) (g f : P) : Option (V × Finset V) :=
  let S := positivePieces y
  if h : (witnessChoices v g f).Nonempty then
    some (((witnessChoices v g f).exists_max_image (witnessTable y S [] v g f) h).choose)
  else none

theorem cachedWitness_eq {y : P → ℝ} {v : V} {g f : P}
    (hg : g ∈ activePieces (positivePieces y) v) (hf : f ∈ activePieces (positivePieces y) v) :
    cachedWitness y v g f = bestWitness y (positivePieces y) v g f := by
  unfold cachedWitness bestWitness
  dsimp only
  split
  next h =>
    congr 1
    apply choose_max_congr _ h
    intro c hc
    exact (witnessTable_correct (R := positivePieces y) [] (fun _ h => (mem_filter.mp h).2)
      (by simp) hg hf hc).symm
  · rfl

/-- Conditional score at a prefix using the previously selected witness choices. -/
def prefixScore (y : P → ℝ) (σ : List P)
    (cache : V → P → P → Option (V × Finset V)) : ℝ :=
  let S := positivePieces y
  let localValue v :=
    let A := activePieces S v
    if activeMass y v = 0 then 0 else if 1 ≤ activeMass y v then
      (∑ f ∈ A, ∑ i ∈ f.children v, firstTable y σ (covering S i) f) - 1
    else
      (∑ f ∈ A, ∑ I ∈ (f.children v).powerset.filter (fun I => 2 ≤ I.card),
        (-1 : ℝ)^I.card * firstTable y σ (I.biUnion (covering S)) f) +
        ∑ gf ∈ A ×ˢ A, if gf.1 = gf.2 then 0 else
          ((cache v gf.1 gf.2).map (witnessTable y S σ v gf.1 gf.2)).getD 0
  let markValue v :=
    match σ.find? (fun e => decide (e ∈ covering S v ∪ rootedPieces S v)) with
    | none => rootMass y v / (1 + rootMass y v)
    | some a => if a ∈ rootedPieces S v then (1 : ℝ) else 0
  (∑ v, localValue v) - 2 * ∑ v ∈ univ.erase r, markValue v

theorem mean_sum {ι X : Type*} [DecidableEq X] (y : X → ℝ) (R : Finset X)
    (I : Finset ι) (F : ι → List X → ℝ) :
    plMean y R (fun t => ∑ i ∈ I, F i t) = ∑ i ∈ I, plMean y R (F i) := by
  simp only [plMean, mul_sum]
  exact sum_comm

theorem mean_add {X : Type*} [DecidableEq X] (y : X → ℝ) (R : Finset X)
    (F H : List X → ℝ) :
    plMean y R (fun t => F t + H t) = plMean y R F + plMean y R H := by
  simp [plMean, mul_add, sum_add_distrib]

theorem mean_sub {X : Type*} [DecidableEq X] (y : X → ℝ) (R : Finset X)
    (F H : List X → ℝ) :
    plMean y R (fun t => F t - H t) = plMean y R F - plMean y R H := by
  simp [plMean, mul_sub, sum_sub_distrib]

theorem mean_mul {X : Type*} [DecidableEq X] (y : X → ℝ) (R : Finset X)
    (c : ℝ) (F : List X → ℝ) :
    plMean y R (fun t => c * F t) = c * plMean y R F := by
  simp [plMean, mul_sum, mul_left_comm]

/-- Computing the score for each candidate next piece requires only the
single-arrival and two-stage tables, and the within-piece inclusion–exclusion sum. -/
theorem prefixScore_correct {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (R : Finset P) (σ : List P) (hR : R ⊆ positivePieces y)
    (hs : positivePieces y ⊆ σ.toFinset ∪ R) :
    plMean y R (fun t => repairScore y (σ ++ t)) =
      prefixScore y σ (cachedWitness y) := by
  classical
  let S := positivePieces y
  have hy (e : P) (he : e ∈ R) : 0 < y e := (mem_filter.mp (hR he)).2
  have first {A : Finset P} {f : P} (ha : A ⊆ S) (h : f ∈ A) :
      plProb y R (fun t => firstIn (σ ++ t) A f) = firstTable y σ A f :=
    pl_prefix_first σ hy (ha.trans hs) h
  unfold prefixScore
  change plMean y R (fun t => totalScore y S (σ ++ t) - 2 * ((marks S (σ ++ t)).card : ℝ)) = _
  rw [mean_sub, mean_mul]
  congr 1
  · change plMean y R (fun t => ∑ v, localScore y S v (σ ++ t)) = _
    rw [mean_sum]
    apply sum_congr rfl
    intro v _
    by_cases h0 : activeMass y v = 0
    · simp [localScore, h0, plMean_const hy]
    by_cases h1 : 1 ≤ activeMass y v
    · simp only [localScore, h0, h1, ite_false, ite_true, mean_sub, plMean_const hy]
      rw [conditional_childCount hf R σ hs v]
      congr 1
      apply sum_congr rfl
      intro f hfa
      apply sum_congr rfl
      intro i hi
      exact first (filter_subset ..) (mem_filter.mpr ⟨(mem_filter.mp hfa).1, (mem_filter.mp hi).1⟩)
    simp only [localScore, h0, h1, ite_false, mean_add, mean_sum]
    congr 1
    · apply sum_congr rfl
      intro f hfa
      rw [within_conditional y S R σ v f (mem_filter.mp hfa).1]
      apply sum_congr rfl
      intro I hI
      congr 1
      obtain ⟨hsub, hsize⟩ := mem_filter.mp hI
      obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < I.card)
      exact first (biUnion_subset.mpr fun _ _ => filter_subset ..)
        (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨(mem_filter.mp hfa).1,
          (mem_filter.mp (mem_powerset.mp hsub hi)).1⟩⟩)
    · let A := activePieces S v
      let wins (gf : P × P) (t : List P) := gf.1 ≠ gf.2 ∧
        ∃ c, bestWitness y S v gf.1 gf.2 = some c ∧ witnessUnion S v gf.1 gf.2 c (σ ++ t)
      change plMean y R (fun t => (((A ×ˢ A).filter (fun gf => wins gf t)).card : ℝ)) = _
      simp only [← sum_boole, mean_sum]
      apply sum_congr rfl
      rintro ⟨g, f⟩ hgf
      obtain ⟨hg, hfa⟩ := mem_product.mp hgf
      rw [cachedWitness_eq hg hfa]
      by_cases he : g = f
      · simp [wins, he, plMean_const hy]
      have casesO (o : Option (V × Finset V)) : o = none ∨ ∃ c, o = some c := by
        cases o <;> simp
      rcases casesO (bestWitness y S v g f) with hc | ⟨c, hc⟩
      · change plMean y R _ = if g = f then 0 else
          ((bestWitness y S v g f).map (witnessTable y S σ v g f)).getD 0
        simp [wins, hc, he, plMean_const hy]
      · change plMean y R _ = if g = f then 0 else
          ((bestWitness y S v g f).map (witnessTable y S σ v g f)).getD 0
        have ec := witnessTable_correct σ hy hs hg hfa (bestWitness_spec hc).1
        obtain ⟨j, I⟩ := c
        simpa [wins, hc, he, plProb] using ec
  · congr 1
    change plMean y R (fun t => (((univ.erase r).filter (marked S (σ ++ t))).card : ℝ)) = _
    simp only [← sum_boole, mean_sum]
    apply sum_congr rfl
    intro v hv
    exact prefix_mark_probability hf (mem_erase.mp hv).1 R σ hR hs

/-- Each greedy prefix extension can use table scores for all candidates.
The maxima agree including the deterministic choice among ties. -/
theorem bestNext_eq_prefixScore {y : P → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    (R : Finset P) (σ : List P) (hne : R.Nonempty) (hR : R ⊆ positivePieces y)
    (hs : positivePieces y ⊆ σ.toFinset ∪ R) :
    bestNext y R (fun t => repairScore y (σ ++ t)) hne =
      (R.exists_max_image (fun e => prefixScore y (σ ++ [e]) (cachedWitness y)) hne).choose := by
  unfold bestNext
  apply choose_max_congr R hne
  intro e he
  have cover : positivePieces y ⊆ (σ ++ [e]).toFinset ∪ R.erase e := by
    intro a ha
    rcases mem_union.mp (hs ha) with h | h
    · simp [List.mem_toFinset.mp h]
    · by_cases h' : a = e <;> simp [h', h]
  simpa only [List.append_assoc, List.singleton_append] using
    prefixScore_correct hf (R.erase e) (σ ++ [e]) ((erase_subset ..).trans hR) cover

end
end MWISTMLST.MLST
