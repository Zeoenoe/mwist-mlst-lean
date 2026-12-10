module

public import MWISTMLST.MWIST.SamplingMass
public import MWISTMLST.MWIST.LP
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Deletion–contraction sampling and marginal matching (Section 3 and Appendix A.1) -/

@[expose] public section

namespace MWISTMLST
open Finset
noncomputable section
variable {E : Type*} [DecidableEq E]

/-- The child family along the branch describing the candidate output U. -/
def sampleChild (S : Finset (Finset E)) (U : Finset E) (e : E) : Finset (Finset E) :=
  S.filter (fun T => decide (e ∈ T) = decide (e ∈ U))

/-- Branch probabilities along a sequence of edge queries. The state retains original edge
identities. Forced decisions (including loops and bridges) have probability one. -/
def pathFactors (l : E → ℝ) (U : Finset E) (S : Finset (Finset E)) : List E → List ℝ
  | [] => []
  | e :: rest =>
    let C := sampleChild S U e
    treeMass C l / treeMass S l :: pathFactors l U C rest

/-- At a feasible node the two outgoing transition probabilities are q and 1 − q. -/
theorem sampleChild_probability {S : Finset (Finset E)} {l : E → ℝ} (hS : S.Nonempty)
    (hl : ∀ a, 0 < l a) (U : Finset E) (e : E) :
    treeMass (sampleChild S U e) l / treeMass S l =
      if e ∈ U then marginal S l e else 1 - marginal S l e := by
  by_cases he : e ∈ U
  · simp [sampleChild, he, marginal]
  · have hsplit := deletion_contraction S l e
    rw [← include_mass S l e] at hsplit
    simp [sampleChild, he, marginal]
    field_simp [(treeMass_pos hS hl).ne']
    linarith

private theorem telescoping {l : E → ℝ} (hl : ∀ e, 0 < l e) (U : Finset E)
    (order : List E) (S : Finset (Finset E)) :
    (pathFactors l U S order).prod * treeMass S l =
      treeMass (S.filter (fun T => ∀ e ∈ order, e ∈ T ↔ e ∈ U)) l := by
  induction order generalizing S with
  | nil => simp [pathFactors]
  | cons e rest ih =>
    let C := sampleChild S U e
    have hfil : S.filter (fun T => ∀ a ∈ e :: rest, a ∈ T ↔ a ∈ U) =
        C.filter (fun T => ∀ a ∈ rest, a ∈ T ↔ a ∈ U) := by
      ext T
      simp [C, sampleChild, and_assoc]
    rw [hfil, ← ih C]
    by_cases hS : S.Nonempty
    · have hpos := treeMass_pos hS hl
      simp only [pathFactors, List.prod_cons]
      change treeMass C l / treeMass S l * _ * _ = _
      field_simp
      rfl
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simp [C, sampleChild, treeMass]

/-- Lemma 1. For every candidate output the probability is the product of the branch
probabilities. Outputs of positive probability are precisely the input trees. -/
theorem lem_sampling_law {S : Finset (Finset E)} {l : E → ℝ} (hl : ∀ e, 0 < l e)
    (hS : S.Nonempty) (order : List E) (hcover : ∀ T ∈ S, T ⊆ order.toFinset)
    (U : Finset E) (hU : U ⊆ order.toFinset) :
    (pathFactors l U S order).prod = if U ∈ S then treeProb S l U else 0 := by
  have hfil : S.filter (fun T => ∀ e ∈ order, e ∈ T ↔ e ∈ U) =
      S.filter (fun T => T = U) := by
    apply Finset.filter_congr
    intro T hT
    refine ⟨fun h => Finset.ext fun e => ?_, fun h => by simp [h]⟩
    by_cases he : e ∈ order
    · exact h e he
    · have ht : e ∉ T := fun hx => he (List.mem_toFinset.mp (hcover T hT hx))
      have hu : e ∉ U := fun hx => he (List.mem_toFinset.mp (hU hx))
      simp [ht, hu]
  have H := telescoping hl U order S
  rw [hfil] at H
  by_cases h : U ∈ S
  · simp [Finset.filter_eq', h, treeMass] at H
    simpa [h, treeProb] using (eq_div_iff (treeMass_pos hS hl).ne').2 H
  · have hz : (pathFactors l U S order).prod * treeMass S l = 0 := by
      simpa [Finset.filter_eq', h, treeMass] using H
    simpa [h] using (mul_eq_zero.mp hz).resolve_right (treeMass_pos hS hl).ne'

/-- Normalization over all possible edge-decision outputs. -/
theorem sampling_normalized {S : Finset (Finset E)} {l : E → ℝ} (hl : ∀ e, 0 < l e)
    (hS : S.Nonempty) (order : List E) (hcover : ∀ T ∈ S, T ⊆ order.toFinset) :
    (∑ U ∈ order.toFinset.powerset, (pathFactors l U S order).prod) = 1 := by
  calc
    _ = ∑ U ∈ order.toFinset.powerset, if U ∈ S then treeProb S l U else 0 := by
      apply Finset.sum_congr rfl
      exact fun U hU => lem_sampling_law hl hS order hcover U (Finset.mem_powerset.mp hU)
    _ = ∑ U ∈ S, treeProb S l U := by
      rw [← Finset.sum_filter]
      congr 1
      ext U
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨And.right, fun h => ⟨hcover U h, h⟩⟩
    _ = 1 := treeProb_sum hS hl

theorem sampling_marginal {S : Finset (Finset E)} {l z : E → ℝ} {τ : ℝ}
    (hl : ∀ e, 0 < l e) (hS : S.Nonempty) (order : List E)
    (hcover : ∀ T ∈ S, T ⊆ order.toFinset) (e : E) (hmatch : |marginal S l e - z e| ≤ τ) :
    (∑ T ∈ S.filter (fun T => e ∈ T), (pathFactors l T S order).prod) = marginal S l e ∧
    |(∑ T ∈ S.filter (fun T => e ∈ T), (pathFactors l T S order).prod) - z e| ≤ τ := by
  suffices h : (∑ T ∈ S.filter (fun T => e ∈ T), (pathFactors l T S order).prod) =
      marginal S l e from ⟨h, h ▸ hmatch⟩
  rw [marginal_eq_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have h := (Finset.mem_filter.mp hT).1
  simp [lem_sampling_law hl hS order hcover T (hcover T h), h]

/-- Appendix A.1 potential for target edge vector z. -/
def potential (B : Finset E) (S : Finset (Finset E)) (z l : E → ℝ) : ℝ :=
  Real.log (treeMass S l) - ∑ e ∈ B, z e * Real.log (l e)

/-- Convex combination of incidence vectors, in coordinates. -/
def IncidenceMixture (S : Finset (Finset E)) (z : E → ℝ) : Prop :=
  ∃ a : Finset E → ℝ, (∀ T ∈ S, 0 ≤ a T) ∧ (∑ T ∈ S, a T) = 1 ∧
    ∀ e, z e = ∑ T ∈ S, if e ∈ T then a T else 0

theorem IncidenceMixture.nonempty {S : Finset (Finset E)} {z : E → ℝ}
    (hz : IncidenceMixture S z) : S.Nonempty := by
  obtain ⟨a, _, ha, _⟩ := hz
  by_contra! h
  simp_all

theorem IncidenceMixture.mem_Icc {S : Finset (Finset E)} {z : E → ℝ}
    (hz : IncidenceMixture S z) (e : E) : z e ∈ Set.Icc 0 1 := by
  obtain ⟨a, ha, hs, hz⟩ := hz
  rw [hz e]
  refine ⟨Finset.sum_nonneg (fun T hT => by split <;> simp [ha T hT]), ?_⟩
  rw [← hs]
  exact Finset.sum_le_sum fun T hT => by split <;> simp [ha T hT]

omit [DecidableEq E] in
theorem potential_one {B : Finset E} {S : Finset (Finset E)} (z : E → ℝ)
    (hS : S.Nonempty) (hB : ∀ T ∈ S, T ⊆ B) :
    potential B S z (fun _ => 1) = Real.log S.card ∧
      Real.log S.card ≤ B.card * Real.log 2 := by
  classical
  refine ⟨by simp [potential, treeMass, treeWeight], ?_⟩
  have hc : S.card ≤ 2 ^ B.card := by
    rw [← Finset.card_powerset]
    exact Finset.card_le_card (fun T hT => Finset.mem_powerset.mpr (hB T hT))
  have hcast : (S.card : ℝ) ≤ (2 : ℝ) ^ B.card := by exact_mod_cast hc
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hS.card_pos) hcast
  simpa [Real.log_pow] using hlog

theorem potential_nonneg {B : Finset E} {S : Finset (Finset E)} {z l : E → ℝ}
    (hB : ∀ T ∈ S, T ⊆ B) (hz : IncidenceMixture S z) (hl : ∀ e, 0 < l e) :
    0 ≤ potential B S z l := by
  obtain ⟨a, ha, hs, hcoord⟩ := hz
  have hexp : (∑ e ∈ B, z e * Real.log (l e)) = ∑ T ∈ S, a T * Real.log (treeWeight l T) := by
    simp_rw [hcoord, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T hT
    rw [treeWeight, Real.log_prod (fun e _ => (hl e).ne'), Finset.mul_sum]
    calc
      _ = ∑ e ∈ B.filter (fun e => e ∈ T), a T * Real.log (l e) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        split <;> simp
      _ = _ := by
        congr 1
        ext e
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun he => ⟨hB T hT he, he⟩⟩
  rw [potential, hexp, sub_nonneg]
  calc
    _ ≤ ∑ T ∈ S, a T * Real.log (treeMass S l) := by
      apply Finset.sum_le_sum
      intro T hT
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (treeWeight_pos hl T)
        (Finset.single_le_sum (fun U _ => (treeWeight_pos hl U).le) hT)) (ha T hT)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

/-- Appendix A.1, the scalar logarithm estimate for either update direction. -/
theorem log_update_lower {σ : ℝ} (hs : -(1 / 2 : ℝ) ≤ σ) (_ht : σ ≤ 1 / 2) :
    σ - σ ^ 2 ≤ Real.log (1 + σ) := by
  let f := fun x : ℝ => Real.log (1+x) - x + x^2
  let d := fun x : ℝ => x * (1+2*x) / (1+x)
  have hd (x : ℝ) (hx : 0 < 1+x) : HasDerivAt f (d x) x := by
    have h := ((((hasDerivAt_id x).const_add 1).log hx.ne').sub (hasDerivAt_id x)).add
      (hasDerivAt_pow 2 x)
    apply h.congr_deriv
    dsimp [d]
    norm_num
    field_simp
    ring
  have hf : f 0 ≤ f σ := by
    by_cases h : 0 ≤ σ
    · have hm : MonotoneOn f (Set.Icc 0 σ) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 σ)
          (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
          (fun x hx => (hd x (by linarith [(interior_subset hx).1])).hasDerivWithinAt)
        intro x hx
        have hx0 := (interior_subset hx).1
        dsimp [d]
        positivity
      exact hm ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    · have hm : AntitoneOn f (Set.Icc σ 0) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc σ 0)
          (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
          (fun x hx => (hd x (by linarith [(interior_subset hx).1])).hasDerivWithinAt)
        intro x hx
        have hu := (interior_subset hx).1
        have hv := (interior_subset hx).2
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hv (by linarith))
          (by linarith)
      exact hm ⟨le_rfl, le_of_not_ge h⟩ ⟨le_of_not_ge h, le_rfl⟩ (le_of_not_ge h)
  simp [f] at hf
  linarith

/-- Multiplicative rescaling in one coordinate. -/
def rescale (l : E → ℝ) (e : E) (σ : ℝ) (a : E) : ℝ :=
  (if e = a then 1 + σ else 1) * l a

theorem rescale_pos {l : E → ℝ} (hl : ∀ a, 0 < l a) {σ : ℝ} (hs : 0 < 1 + σ)
    (e a : E) : 0 < rescale l e σ a := by
  unfold rescale
  apply mul_pos _ (hl a)
  split <;> first | exact hs | exact zero_lt_one

theorem mass_rescale (S : Finset (Finset E)) (l : E → ℝ) (e : E) (σ : ℝ) :
    treeMass S (rescale l e σ) =
      treeMass S l + σ * treeMass (S.filter (fun T => e ∈ T)) l := by
  simp only [treeMass, treeWeight, rescale, Finset.prod_mul_distrib, Finset.prod_ite_eq,
    Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  split <;> ring

theorem potential_rescale {B : Finset E} {S : Finset (Finset E)} {z l : E → ℝ}
    (hS : S.Nonempty) (hl : ∀ a, 0 < l a) {e : E} (he : e ∈ B) {σ : ℝ}
    (hs : 0 < 1 + σ) :
    potential B S z (rescale l e σ) - potential B S z l =
      Real.log (1 + σ * marginal S l e) - z e * Real.log (1 + σ) := by
  have hm := treeMass_pos hS hl
  have hm' := treeMass_pos hS (rescale_pos hl hs e)
  have hr : treeMass S (rescale l e σ) / treeMass S l = 1 + σ * marginal S l e := by
    rw [mass_rescale, marginal]
    field_simp
  have hsum : (∑ a ∈ B, z a * Real.log (rescale l e σ a)) =
      (∑ a ∈ B, z a * Real.log (l a)) + z e * Real.log (1 + σ) := by
    have hc (a : E) : z a * Real.log (rescale l e σ a) =
        z a * Real.log (l a) + (if e = a then z a * Real.log (1 + σ) else 0) := by
      by_cases ha : e = a
      · rw [rescale, ite_eq_left ha, ite_eq_left ha, Real.log_mul hs.ne' (hl a).ne']
        ring
      · simp [rescale, ha]
    simp_rw [hc]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left he]
  rw [← hr, Real.log_div hm'.ne' hm.ne']
  unfold potential
  rw [hsum]
  ring

/-- Algorithm 1 chooses the direction opposite to the marginal error. -/
def stepSize (q z τ : ℝ) : ℝ := if q < z then τ/2 else -(τ/2)

theorem one_step_drop {B : Finset E} {S : Finset (Finset E)} {z l : E → ℝ}
    (hz : IncidenceMixture S z) (hl : ∀ a, 0 < l a) {e : E} (he : e ∈ B)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (herr : τ < |marginal S l e - z e|) :
    potential B S z (rescale l e (stepSize (marginal S l e) (z e) τ)) - potential B S z l
      ≤ -(τ^2/4) := by
  let q := marginal S l e
  let σ := stepSize q (z e) τ
  have hσ : -(1 / 2 : ℝ) ≤ σ ∧ σ ≤ 1 / 2 := by
    dsimp [σ, stepSize]
    split <;> constructor <;> linarith
  have hp : 0 < 1 + σ := by linarith [hσ.1]
  have hdiff : σ * (q - z e) ≤ -(τ^2/2) := by
    change τ < |q - z e| at herr
    dsimp only [σ, stepSize]
    split
    next h =>
      rw [abs_of_neg (sub_neg.mpr h)] at herr
      nlinarith [mul_nonneg hτ.le (show 0 ≤ z e - q - τ by linarith)]
    next h =>
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at herr
      nlinarith [mul_nonneg hτ.le (show 0 ≤ q - z e - τ by linarith)]
  have hsq : σ^2 = τ^2/4 := by dsimp [σ, stepSize]; split <;> ring
  obtain ⟨hq0,hq1⟩ := marginal_mem_Icc hz.nonempty hl e
  change 0 ≤ q at hq0
  change q ≤ 1 at hq1
  have hprod : 0 < 1 + σ*q := by nlinarith [mul_nonneg (show 0 ≤ σ + 1 / 2 by linarith [hσ.1]) hq0]
  obtain ⟨hz0,hz1⟩ := hz.mem_Icc e
  change potential B S z (rescale l e σ) - potential B S z l ≤ _
  rw [potential_rescale hz.nonempty hl he hp]
  change Real.log (1 + σ*q) - z e * Real.log (1 + σ) ≤ _
  nlinarith [Real.log_le_sub_one_of_pos hprod,
    mul_le_mul_of_nonneg_left (log_update_lower hσ.1 hσ.2) hz0,
    mul_nonneg (sub_nonneg.mpr hz1) (sq_nonneg σ)]

/-- Every recorded step of a run updates the coordinate of an actual violated edge. -/
inductive MatchingRun (B : Finset E) (S : Finset (Finset E)) (z : E → ℝ) (τ : ℝ) :
    (E → ℝ) → ℕ → (E → ℝ) → Prop
  | stop (l) : MatchingRun B S z τ l 0 l
  | step {l out k} (e : E) (he : e ∈ B) (hbad : τ < |marginal S l e - z e|)
      (tail : MatchingRun B S z τ (rescale l e (stepSize (marginal S l e) (z e) τ)) k out) :
      MatchingRun B S z τ l (k+1) out

/-- The potential accounts for every update in any legal run, including runs stopped early. -/
theorem MatchingRun.descent {B : Finset E} {S : Finset (Finset E)} {z l out : E → ℝ}
    {τ : ℝ} {k : ℕ} (run : MatchingRun B S z τ l k out) (hz : IncidenceMixture S z)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hl : ∀ e, 0 < l e) :
    (∀ e, 0 < out e) ∧ potential B S z out + k * (τ ^ 2 / 4) ≤ potential B S z l := by
  induction run with
  | stop => exact ⟨hl, by simp⟩
  | @step l out k e he herr tail ih =>
    have hs : 0 < 1 + stepSize (marginal S l e) (z e) τ := by
      unfold stepSize
      split <;> linarith
    obtain ⟨hp, hdrop⟩ := ih (rescale_pos hl hs e)
    refine ⟨hp, ?_⟩
    push_cast
    linarith [one_step_drop hz hl he hτ hτ1 herr]

/-- Uniform update bound, irrespective of the order in which violated edges are selected. -/
theorem MatchingRun.length_le {B : Finset E} {S : Finset (Finset E)} {z out : E → ℝ}
    {τ : ℝ} {k : ℕ} (run : MatchingRun B S z τ (fun _ => 1) k out)
    (hB : ∀ T ∈ S, T ⊆ B) (hz : IncidenceMixture S z) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    k ≤ ⌊4 * B.card * Real.log 2 / τ ^ 2⌋₊ := by
  obtain ⟨hp, hdrop⟩ := run.descent hz hτ hτ1 (fun _ => zero_lt_one)
  obtain ⟨hi, hb⟩ := potential_one z hz.nonempty hB
  apply Nat.le_floor
  apply (le_div_iff₀ (sq_pos_of_pos hτ)).2
  linarith [potential_nonneg hB hz hp]

private theorem matching_fuel {B : Finset E} {S : Finset (Finset E)} {z : E → ℝ}
    (hB : ∀ T ∈ S, T ⊆ B) (hz : IncidenceMixture S z) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (fuel : ℕ) (l : E → ℝ) (hl : ∀ e, 0 < l e)
    (hbudget : potential B S z l < (fuel + 1 : ℝ) * (τ ^ 2 / 4)) :
    ∃ k ≤ fuel, ∃ out, MatchingRun B S z τ l k out ∧ (∀ e, 0 < out e) ∧
      ∀ e ∈ B, |marginal S out e - z e| ≤ τ := by
  induction fuel generalizing l with
  | zero =>
    refine ⟨0, le_rfl, l, .stop l, hl, ?_⟩
    intro e he
    by_contra! hbad
    let σ := stepSize (marginal S l e) (z e) τ
    have hs : 0 < 1 + σ := by dsimp [σ, stepSize]; split <;> linarith
    have hdrop := one_step_drop hz hl he hτ hτ1 hbad
    have hpos := potential_nonneg hB hz (rescale_pos hl hs e)
    dsimp [σ] at hpos
    norm_num at hbudget
    linarith
  | succ fuel ih =>
    by_cases hgood : ∀ e ∈ B, |marginal S l e - z e| ≤ τ
    · exact ⟨0, Nat.zero_le _, l, .stop l, hl, hgood⟩
    push Not at hgood
    obtain ⟨e, he, hbad⟩ := hgood
    let σ := stepSize (marginal S l e) (z e) τ
    have hs : 0 < 1 + σ := by dsimp [σ, stepSize]; split <;> linarith
    have hdrop := one_step_drop hz hl he hτ hτ1 hbad
    obtain ⟨k, hk, out, run, hp, hfin⟩ := ih (rescale l e σ) (rescale_pos hl hs e) (by
      dsimp only [σ]
      push_cast at hbudget
      linarith)
    exact ⟨k+1, Nat.succ_le_succ hk, out, .step e he hbad run, hp, hfin⟩

/-- Proposition A.1. Starting at unit weights, a run reaches the target tolerances within
the stated integer update budget. The descent estimate applies to every violated coordinate. -/
theorem prop_marginals {B : Finset E} {S : Finset (Finset E)} {z : E → ℝ}
    (hB : ∀ T ∈ S, T ⊆ B) (hz : IncidenceMixture S z) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ k ≤ ⌊4 * B.card * Real.log 2 / τ^2⌋₊, ∃ l,
      MatchingRun B S z τ (fun _ => 1) k l ∧ (∀ e, 0 < l e) ∧
        ∀ e ∈ B, |marginal S l e - z e| ≤ τ := by
  apply matching_fuel hB hz hτ hτ1 _ _ (fun _ => zero_lt_one)
  obtain ⟨hinit,hmax⟩ := potential_one z hz.nonempty hB
  rw [hinit]
  apply hmax.trans_lt
  have hf := Nat.lt_floor_add_one (4 * B.card * Real.log 2 / τ^2 : ℝ)
  have := (div_lt_iff₀ (sq_pos_of_pos hτ)).mp hf
  linarith

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Summed contraction identity of Section 3, specialized to spanning trees. -/
theorem sum_contracted_tree_mass (G : SimpleGraph V) (l : Sym2 V → ℝ) :
    ∑ e ∈ edges G, l e * treeMass (contracted (trees G) e) l =
      (Fintype.card V - 1 : ℕ) * treeMass (trees G) l :=
  sum_contracted_mass _ _ _ _ (fun _ h => tree_subset h) (fun _ h => tree_card h)

/-- Proposition A.1 for the graph's actual spanning tree polytope. -/
theorem prop_tree_marginals {z : Sym2 V → ℝ} (hz : InSTPoly G z) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ k ≤ ⌊4 * (edges G).card * Real.log 2 / τ ^ 2⌋₊, ∃ l,
      MatchingRun (edges G) (trees G) z τ (fun _ => 1) k l ∧ (∀ e, 0 < l e) ∧
        ∀ e ∈ edges G, |marginal (trees G) l e - z e| ≤ τ := by
  apply prop_marginals (fun _ h => tree_subset h) _ hτ hτ1
  simpa [InSTPoly, IncidenceMixture, chi, mul_ite] using hz

/-- Feasibility and full support in Lemma 1: exactly the spanning trees occur with
strictly positive probability when all original edges have been considered. -/
theorem sampling_support (hG : G.Connected) {l : Sym2 V → ℝ} (hl : ∀ e, 0 < l e)
    (order : List (Sym2 V)) (hcover : edges G ⊆ order.toFinset)
    (U : Finset (Sym2 V)) (hU : U ⊆ order.toFinset) :
    0 < (pathFactors l U (trees G) order).prod ↔ U ∈ trees G := by
  rw [lem_sampling_law hl (trees_nonempty hG) order (fun _ h => (tree_subset h).trans hcover) U hU]
  by_cases h : U ∈ trees G
  · simp [h, treeProb, div_pos (treeWeight_pos hl U) (treeMass_pos (trees_nonempty hG) hl)]
  · simp [h]

end Graph
end
end MWISTMLST
