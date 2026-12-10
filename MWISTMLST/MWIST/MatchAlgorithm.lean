module

public import MWISTMLST.MWIST.Sampling

/-! # Algorithm 1, marginal matching in a fixed scan order

The real-valued specification chooses the first violated edge at each pass. The budget from
Proposition A.1 bounds the recursion. The bound on all legal runs rules out a remaining
violation at the end of the final pass.
-/

@[expose] public section
namespace MWISTMLST
open Finset
noncomputable section
variable {E : Type*} [DecidableEq E]

/-- First coordinate whose absolute error exceeds the tolerance. -/
def firstViolation (order : List E) (S : Finset (Finset E)) (z l : E → ℝ) (τ : ℝ) :=
  order.find? (fun e => decide (τ < |marginal S l e - z e|))

/-- A bounded number of scans starting from arbitrary parameters. -/
def matchingPasses (order : List E) (S : Finset (Finset E)) (z : E → ℝ) (τ : ℝ) :
    ℕ → (E → ℝ) → E → ℝ
  | 0, l => l
  | fuel + 1, l =>
    match firstViolation order S z l τ with
    | none => l
    | some e => matchingPasses order S z τ fuel (rescale l e (stepSize (marginal S l e) (z e) τ))

/-- Algorithm 1. Scan in the supplied order, update the first violated coordinate, and
restart the scan. All parameters initially equal one. -/
def matchMarginals (order : List E) (S : Finset (Finset E)) (z : E → ℝ) (τ : ℝ) : E → ℝ :=
  matchingPasses order S z τ ⌊4 * order.toFinset.card * Real.log 2 / τ ^ 2⌋₊ (fun _ => 1)

/-- If the initial parameters already meet the tolerance, Algorithm 1 returns them unchanged.
In particular this applies to the symmetric complete-graph optimum in Remark 1. -/
theorem matchMarginals_eq_one_of_accurate (order : List E) (S : Finset (Finset E))
    (z : E → ℝ) (τ : ℝ) (hgood : ∀ e ∈ order.toFinset, |marginal S (fun _ => 1) e - z e| ≤ τ) :
    matchMarginals order S z τ = fun _ => 1 := by
  have h : firstViolation order S z (fun _ => 1) τ = none := by
    simpa [firstViolation] using hgood
  unfold matchMarginals
  cases ⌊4 * order.toFinset.card * Real.log 2 / τ ^ 2⌋₊ <;> simp [matchingPasses, h]

private theorem passes_run (order : List E) (S : Finset (Finset E)) (z : E → ℝ)
    (τ : ℝ) (fuel : ℕ) (l : E → ℝ) :
    let out := matchingPasses order S z τ fuel l
    ∃ k ≤ fuel, MatchingRun order.toFinset S z τ l k out ∧
      (k = fuel ∨ ∀ e ∈ order.toFinset, |marginal S out e - z e| ≤ τ) := by
  dsimp only
  induction fuel generalizing l with
  | zero => exact ⟨0, le_rfl, .stop l, Or.inl rfl⟩
  | succ fuel ih =>
    cases hv : firstViolation order S z l τ with
    | none =>
      simp only [matchingPasses, hv]
      refine ⟨0, Nat.zero_le _, .stop l, Or.inr ?_⟩
      simpa [firstViolation] using hv
    | some e =>
      have hm : e ∈ order.toFinset := List.mem_toFinset.mpr (List.mem_of_find?_eq_some hv)
      have he : τ < |marginal S l e - z e| := of_decide_eq_true
        (List.find?_some (p := fun a => decide (τ < |marginal S l a - z a|)) hv)
      simp only [matchingPasses, hv]
      obtain ⟨k, hk, run, hfin⟩ := ih (rescale l e (stepSize (marginal S l e) (z e) τ))
      exact ⟨k + 1, Nat.succ_le_succ hk, .step e hm he run,
        hfin.imp (fun h => congrArg Nat.succ h) id⟩

private theorem MatchingRun.append_step {B : Finset E} {S : Finset (Finset E)}
    {z l out : E → ℝ} {τ : ℝ} {k : ℕ} (run : MatchingRun B S z τ l k out)
    (e : E) (he : e ∈ B) (herr : τ < |marginal S out e - z e|) :
    MatchingRun B S z τ l (k + 1) (rescale out e (stepSize (marginal S out e) (z e) τ)) := by
  induction run with
  | stop l => exact .step e he herr (.stop _)
  | step f hf hbad _ ih => exact .step f hf hbad (ih herr)

/-- Proposition A.1 for the concrete first-violation implementation. -/
theorem matchMarginals_spec (order : List E) {S : Finset (Finset E)} {z : E → ℝ}
    (hB : ∀ T ∈ S, T ⊆ order.toFinset) (hz : IncidenceMixture S z) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (∃ k ≤ ⌊4 * order.toFinset.card * Real.log 2 / τ ^ 2⌋₊,
      MatchingRun order.toFinset S z τ (fun _ => 1) k (matchMarginals order S z τ)) ∧
    (∀ e, 0 < matchMarginals order S z τ e) ∧ ∀ e ∈ order.toFinset,
      |marginal S (matchMarginals order S z τ) e - z e| ≤ τ := by
  unfold matchMarginals
  obtain ⟨k, hk, run, hfin⟩ := passes_run order S z τ _ (fun _ => 1)
  refine ⟨⟨k, hk, run⟩, (run.descent hz hτ hτ1 (fun _ => zero_lt_one)).1, ?_⟩
  rcases hfin with heq | hgood
  · intro e he
    by_contra! herr
    have bound := (run.append_step e he herr).length_le hB hz hτ hτ1
    omega
  · exact hgood

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matching output on a graph, scanning its edges in their finite enumeration. -/
def matchTreeMarginals (G : SimpleGraph V) (z : Sym2 V → ℝ) (τ : ℝ) : Sym2 V → ℝ :=
  matchMarginals (edges G).toList (trees G) z τ

theorem matchTreeMarginals_spec {G : SimpleGraph V} {z : Sym2 V → ℝ} (hz : InSTPoly G z)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (∀ e, 0 < matchTreeMarginals G z τ e) ∧ ∀ e ∈ edges G,
      |marginal (trees G) (matchTreeMarginals G z τ) e - z e| ≤ τ := by
  have hm : IncidenceMixture (trees G) z := by
    simpa [IncidenceMixture, InSTPoly, chi, mul_ite] using hz
  have hs : ∀ T ∈ trees G, T ⊆ (edges G).toList.toFinset := by
    simpa using (fun T hT => tree_subset hT : ∀ T ∈ trees G, T ⊆ edges G)
  simpa [matchTreeMarginals] using ((matchMarginals_spec (edges G).toList hs hm hτ hτ1).2)

end
end MWISTMLST
