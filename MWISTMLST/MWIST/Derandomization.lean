module

public import MWISTMLST.MWIST.Conditional
public import MWISTMLST.MWIST.Analysis
public import MWISTMLST.MWIST.Sampling
public import MWISTMLST.MWIST.MatchAlgorithm
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! # Part I, Section 4.3: rounding by conditional expectations -/

@[expose] public section
namespace MWISTMLST
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Conditional probability that the tree has internal vertex `v`. -/
def conditionalInternalProb (G : SimpleGraph V) (l : Sym2 V → ℝ)
    (F D : Finset (Sym2 V)) (v : V) : ℝ :=
  treeMass ((completions (trees G) F D).filter (fun T => 2 ≤ degree T v)) l /
    conditionalMass (trees G) l F D

/-- Lemma 4. In each consistent tree on at least two vertices, a vertex
is internal or has a unique incident edge. The latter events partition
the conditional leaf mass. -/
theorem lem_conditional_leaf_partition (hn : 2 ≤ Fintype.card V) (l : Sym2 V → ℝ)
    (F D : Finset (Sym2 V)) (hm : 0 < conditionalMass (trees G) l F D) (v : V) :
    conditionalInternalProb G l F D v = 1 -
      (∑ e ∈ incident (edges G) v, conditionalMass (trees G) l (insert e F)
        (D ∪ (incident (edges G) v).erase e)) / conditionalMass (trees G) l F D := by
  classical
  rw [leafMass_partition]
  apply (eq_sub_iff_add_eq).2
  unfold conditionalInternalProb
  rw [← add_div, div_eq_iff hm.ne', one_mul]
  unfold treeMass conditionalMass
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have ht : T ∈ trees G := (Finset.mem_filter.mp hT).1
  have hinter : T ∩ incident (edges G) v = incident T v := by
    ext e
    simp only [incident, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, tree_subset ht h.1, h.2⟩⟩
  rw [hinter, ← degree]
  have hd := tree_degree_pos ht hn v
  by_cases h : 2 ≤ degree T v
  · simp [h, show degree T v ≠ 1 by omega]
  · simp [show degree T v = 1 by omega]

/-- Conditional mean expressed as the sum of weighted conditional
internal-vertex probabilities. -/
theorem conditionalExpectation_internalWeight (l : Sym2 V → ℝ) (w : V → ℝ)
    (F D : Finset (Sym2 V)) :
    conditionalExpectation (trees G) l (internalWeight w) F D =
      ∑ v, w v * conditionalInternalProb G l F D v := by
  classical
  unfold conditionalExpectation conditionalInternalProb branchSum internalWeight
  simp only [treeMass, internal, Finset.sum_filter, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp [mul_comm]

/-- The explicit evaluation in Lemma 4 shares the parent mass among all
vertices. The handshaking identity counts the remaining mass queries. -/
theorem conditionalExpectation_mass_queries (hn : 2 ≤ Fintype.card V) (l : Sym2 V → ℝ)
    (w : V → ℝ) (F D : Finset (Sym2 V)) (hm : 0 < conditionalMass (trees G) l F D) :
    conditionalExpectation (trees G) l (internalWeight w) F D =
      ∑ v, w v * (1 - (∑ e ∈ incident (edges G) v,
        conditionalMass (trees G) l (insert e F) (D ∪ (incident (edges G) v).erase e)) /
        conditionalMass (trees G) l F D) ∧
      1 + (∑ v, (incident (edges G) v).card) = 1 + 2 * (edges G).card := by
  classical
  refine ⟨?_, ?_⟩
  · rw [conditionalExpectation_internalWeight]
    simp_rw [lem_conditional_leaf_partition hn l F D hm]
  · change 1 + (∑ v, degree (edges G) v) = _
    simp_rw [degree_edges]
    exact congrArg (1 + ·) G.sum_degrees_eq_twice_card_edges

/-- Theorem 1 for a fixed optimal LP solution and matching parameter vector.
Each comparison in the conclusion concerns the same output and the same law. -/
theorem thm_mwist_main {w x : V → ℝ} {z l : Sym2 V → ℝ}
    (hG : G.Connected) (hw : ∀ v, 0 ≤ w v) (hn : 3 ≤ Fintype.card V)
    (hm : 0 < (edges G).card) (hf : LPFeasible G z x) (ho : obj w x = optLP G w)
    (hl : ∀ e, 0 < l e)
    (hmatch : ∀ e ∈ edges G, |marginal (trees G) l e - z e| ≤ mwistTolerance G)
    (bbl : BBLDegreeDecomposition G l) (order : List (Sym2 V))
    (horder : ∀ e ∈ edges G, e ∈ order) :
    let T := mwistDerand (trees G) l (internalWeight w) order ∅ ∅
    let Φ := conditionalExpectation (trees G) l (internalWeight w) ∅ ∅
    T ∈ trees G ∧ Φ ≤ internalWeight w T ∧
      Φ = ∑ U ∈ trees G, treeProb (trees G) l U * internalWeight w U ∧
      (1 - Real.exp (-1)) * optLP G w ≤ Φ ∧
      (1 - Real.exp (-1)) * optInt G w ≤ (1 - Real.exp (-1)) * optLP G w := by
  dsimp only
  have hg := mwistDerand_spec (trees G) (trees_nonempty hG) hl (internalWeight w) order
    (fun _ ht e he => horder e (tree_subset ht he))
  have hmean := initial_conditionalExpectation (trees G) l (internalWeight w)
  refine ⟨hg.1, hg.2, hmean, ?_, ?_⟩
  · rw [hmean, ← ho]
    exact prop_expectation hw hn hm hf ho hl hmatch bbl
  · apply mul_le_mul_of_nonneg_left (optInt_le_optLP hG hw (by omega))
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))

omit [DecidableEq V] in
private theorem tolerance_bounds (hn : 3 ≤ Fintype.card V) (hm : 0 < (edges G).card) :
    0 < mwistTolerance G ∧ mwistTolerance G ≤ 1 := by
  have hm' : (1 : ℝ) ≤ (edges G).card := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hk' : (1 : ℝ) ≤ (Fintype.card V - 2 : ℕ) := by
    exact_mod_cast (by omega : 1 ≤ Fintype.card V - 2)
  have hden : (1 : ℝ) ≤ 9 * (edges G).card * Fintype.card V * (Fintype.card V - 2 : ℕ) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hm') hn') hk'
  have hpos := lt_of_lt_of_le zero_lt_one hden
  exact ⟨one_div_pos.mpr hpos, (div_le_one hpos).2 hden⟩

/-- Algorithm 3 on all connected graphs. The LP solver is specified by
selection of an attained optimum. Marginal matching and edge decisions are
given by their explicit finite recursions. -/
def mwistRound (G : SimpleGraph V) (w : V → ℝ) (hG : G.Connected) (hw : ∀ v, 0 ≤ w v)
    (order : List (Sym2 V)) : Finset (Sym2 V) :=
  if hn : 3 ≤ Fintype.card V then
    let z := Classical.choose (exists_optLP hG hw (by omega : 2 ≤ Fintype.card V))
    let l := matchTreeMarginals G z (mwistTolerance G)
    mwistDerand (trees G) l (internalWeight w) order ∅ ∅
  else edges G

/-- End-to-end Theorem 1, including the small-graph branch. BBL is needed
only when there are at least three vertices. The graph, weights, and edge
order determine the output independently of the BBL certificate. -/
theorem mwistRound_guarantee {w : V → ℝ} (hG : G.Connected) (hw : ∀ v, 0 ≤ w v)
    (bbl : 3 ≤ Fintype.card V → ∀ l : Sym2 V → ℝ,
      (∀ e, 0 < l e) → BBLDegreeDecomposition G l)
    (order : List (Sym2 V)) (horder : ∀ e ∈ edges G, e ∈ order) :
    mwistRound G w hG hw order ∈ trees G ∧
      (1 - Real.exp (-1)) * optInt G w ≤ internalWeight w (mwistRound G w hG hw order) := by
  classical
  obtain ⟨U, hU⟩ := trees_nonempty hG
  by_cases hn : 3 ≤ Fintype.card V
  · let z := Classical.choose (exists_optLP hG hw (by omega : 2 ≤ Fintype.card V))
    obtain ⟨x, hf, ho⟩ : ∃ x, LPFeasible G z x ∧ obj w x = optLP G w :=
      Classical.choose_spec (exists_optLP hG hw (by omega))
    have hr := tree_card hU
    have hle := Finset.card_le_card (tree_subset hU)
    have hm : 0 < (edges G).card := by omega
    obtain ⟨ht, ht'⟩ := tolerance_bounds hn hm
    obtain ⟨hl, hmatch⟩ := matchTreeMarginals_spec hf.poly ht ht'
    obtain ⟨hmem, hweight, _, hop, hi⟩ :=
      thm_mwist_main hG hw hn hm hf ho hl hmatch (bbl hn _ hl) order horder
    simpa only [mwistRound, dite_eq_left hn, z] using And.intro hmem ((hi.trans hop).trans hweight)
  · have hs : Fintype.card V ≤ 2 := by omega
    have hu := tree_eq_edges_of_small hU hs
    simpa [mwistRound, hn, ← hu, internalWeight, internal_empty_of_small hU hs,
      optInt_eq_zero_of_small w hG hs] using hU

end
end MWISTMLST
