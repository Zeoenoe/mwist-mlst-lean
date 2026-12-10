module

public import MWISTMLST.External
public import MWISTMLST.MWIST.FiniteSize
public import MWISTMLST.MWIST.SymmetricPoint

/-! # Expected approximation guarantee for MWIST (Sections 4.1–4.2) -/

@[expose] public section

namespace MWISTMLST
open Finset

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {z l : Sym2 V → ℝ} {w x : V → ℝ}

/-- The discrepancy budget in Algorithm 1. -/
def mwistTolerance (G : SimpleGraph V) : ℝ :=
  1 / (9 * ((edges G).card : ℝ) * (Fintype.card V : ℝ) *
    ((Fintype.card V - 2 : ℕ) : ℝ))

/-- Expected degree is the sum of the incident edge marginals. -/
lemma expected_degree_eq (v : V) :
    (∑ T ∈ trees G, treeProb (trees G) l T * (degree T v : ℝ)) =
      ∑ e ∈ incident (edges G) v, marginal (trees G) l e := by
  classical
  calc
    _ = ∑ T ∈ trees G, ∑ e ∈ incident (edges G) v,
        treeProb (trees G) l T * chi T e := by
          apply sum_congr rfl
          intro T hT
          rw [← mul_sum, sum_incident_chi hT]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      simp [marginal_eq_sum, chi, sum_filter, mul_ite]

/-- Section 4.2, the degree discrepancy at a single vertex. -/
lemma bernoulli_sum_ge {τ : ℝ} (hτ : 0 ≤ τ) (hf : LPFeasible G z x)
    (hmatch : ∀ e ∈ edges G, |marginal (trees G) l e - z e| ≤ τ)
    (bbl : BBLDegreeDecomposition G l) (v : V) :
    x v - (edges G).card * τ ≤ ∑ i, bbl.p v i := by
  classical
  rw [bbl.mean, expected_degree_eq]
  have d := hf.degree_le v
  have h := Finset.sum_le_sum (s := incident (edges G) v)
    (f := fun e => z e - τ) (g := fun e => marginal (trees G) l e)
    (fun e he => by
      have := (abs_le.mp (hmatch e (Finset.mem_filter.mp he).1)).1
      linarith)
  rw [sum_sub_distrib] at h
  simp only [sum_const, nsmul_eq_mul] at h
  have hc : ((incident (edges G) v).card : ℝ) ≤ (edges G).card := by
    exact_mod_cast card_le_card (filter_subset (fun e => v ∈ e) (edges G))
  linarith [mul_le_mul_of_nonneg_right hc hτ]

/-- Section 4.2 bounds the total weight of the positive support of every
feasible point by `n OPTLP`. -/
theorem positive_support_le_optLP (hw : ∀ v, 0 ≤ w v) (hn : 2 ≤ Fintype.card V)
    (hf : LPFeasible G z x) :
    (∑ v ∈ univ.filter (fun v => 0 < x v), w v) ≤ Fintype.card V * optLP G w := by
  classical
  have hobj : 0 ≤ obj w x := sum_nonneg fun v _ => mul_nonneg (hw v) (hf.box v).1
  rw [sum_filter]
  calc
    _ ≤ ∑ _v : V, optLP G w := by
      apply sum_le_sum
      intro v _
      split_ifs with hv
      · exact weight_le_optLP_of_pos hw hn hf hv
      · exact hobj.trans (obj_le_optLP hw hf)
    _ = _ := by simp

/-- At an optimal solution the support bound is relative to its own objective. -/
theorem positive_support_weight_le (hw : ∀ v, 0 ≤ w v) (hn : 2 ≤ Fintype.card V)
    (hf : LPFeasible G z x) (ho : obj w x = optLP G w) :
    (∑ v ∈ univ.filter (fun v => 0 < x v), w v) ≤ Fintype.card V * obj w x := by
  rw [ho]
  exact positive_support_le_optLP hw hn hf

/-- The tree expectation can equivalently be summed over vertex events. -/
lemma expected_internal_weight_eq :
    (∑ T ∈ trees G, treeProb (trees G) l T * internalWeight w T) =
      ∑ v, w v * (∑ T ∈ trees G, if 2 ≤ degree T v then treeProb (trees G) l T else 0) := by
  classical
  simp only [internalWeight, internal, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [mul_comm]

/-- Proposition 2. For an optimum of the LP, the finite-size surplus absorbs
the cumulative discrepancy in the matched edge marginals. -/
theorem prop_expectation (hw : ∀ v, 0 ≤ w v) (hn : 3 ≤ Fintype.card V)
    (hm : 0 < (edges G).card) (hf : LPFeasible G z x) (ho : obj w x = optLP G w)
    (_hl : ∀ e, 0 < l e)
    (hmatch : ∀ e ∈ edges G, |marginal (trees G) l e - z e| ≤ mwistTolerance G)
    (bbl : BBLDegreeDecomposition G l) :
    (1-Real.exp (-1)) * obj w x ≤
      ∑ T ∈ trees G, treeProb (trees G) l T * internalWeight w T := by
  classical
  let k := Fintype.card V - 2
  let m : ℝ := (edges G).card
  let n : ℝ := Fintype.card V
  let τ := mwistTolerance G
  let c := 1 - (1-1/(k : ℝ))^k
  let b := fun v => max 0 (x v - m*τ)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hm0 : 0 < m := by dsimp [m]; exact_mod_cast hm
  have hn0 : 0 < n := by dsimp [n]; exact_mod_cast (by omega : 0 < Fintype.card V)
  have hτ : 0 ≤ τ := by change 0 ≤ 1 / (9*m*n*(k : ℝ)); positivity
  have hobj : 0 ≤ obj w x := sum_nonneg fun v _ => mul_nonneg (hw v) (hf.box v).1
  have hc1 : c ≤ 1 := by
    have := pow_nonneg (sub_nonneg.2 ((div_le_one hk0).2 hk1)) k
    dsimp [c]
    linarith
  have hsur : 1-Real.exp (-1) + 1/(9*(k : ℝ)) ≤ c := surplus_factors k hk
  have hc0 : 0 ≤ c := by
    have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith [show 0 ≤ 1/(9*(k : ℝ)) by positivity]
  have hcor : m * τ * n = 1/(9*(k : ℝ)) := by
    change m * (1/(9*m*n*(k : ℝ))) * n = _
    field_simp
  have hsupport := positive_support_weight_le hw (by omega) hf ho
  have hbsum : obj w x - m*τ * ∑ v ∈ univ.filter (fun v => 0 < x v), w v ≤
      ∑ v, w v * b v := by
    rw [obj, sum_filter, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro v _
    by_cases hx : 0 < x v
    · simp only [ite_eq_left hx]
      have := mul_le_mul_of_nonneg_left (le_max_right 0 (x v-m*τ)) (hw v)
      dsimp [b]
      linarith
    · have hx0 := le_antisymm (le_of_not_gt hx) (hf.box v).1
      simp [hx0, b, mul_nonneg hm0.le hτ]
  have hbl : (1 - m*τ*n) * obj w x ≤ ∑ v, w v * b v := by
    have := mul_le_mul_of_nonneg_left hsupport (mul_nonneg hm0.le hτ)
    change m*τ*_ ≤ m*τ*(n*obj w x) at this
    linarith
  have hchord (v : V) : c * b v ≤
      ∑ T ∈ trees G, if 2 ≤ degree T v then treeProb (trees G) l T else 0 := by
    rw [bbl.internal_prob]
    apply bernoulli_internal_chord hk _ (bbl.bounds v) (le_max_left ..)
    · exact max_le (by norm_num) (by linarith [(hf.box v).2, mul_nonneg hm0.le hτ])
    · exact max_le (sum_nonneg fun i _ => (bbl.bounds v i).1) (bernoulli_sum_ge hτ hf hmatch bbl v)
  rw [expected_internal_weight_eq]
  calc
    _ ≤ c * ((1-m*τ*n) * obj w x) := by
      rw [← mul_assoc, hcor]
      apply mul_le_mul_of_nonneg_right _ hobj
      nlinarith [mul_le_mul_of_nonneg_right hc1 (by positivity : 0 ≤ 1/(9*(k : ℝ)))]
    _ ≤ c * (∑ v, w v * b v) := mul_le_mul_of_nonneg_left hbl hc0
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro v _
      simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (hchord v) (hw v)

/-- Remark 1. At unit parameters the fixed-vertex leaf probability is the
ratio of the two labelled-tree counts. -/
theorem complete_graph_leaf_probability (n : ℕ) (hn : 3 ≤ n)
    (counts : CayleyKnCounts n) (v : Fin n) :
    (∑ T ∈ (trees (⊤ : SimpleGraph (Fin n))).filter (fun T => degree T v = 1),
      treeProb (trees (⊤ : SimpleGraph (Fin n))) (fun _ => 1) T) =
      (1 - 1/(n : ℝ))^(n-2) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  simp only [treeProb, treeWeight, treeMass, prod_const_one, sum_const, nsmul_eq_mul, mul_one,
    counts.total, counts.leaf, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [mul_one_div, ← div_pow]
  congr 1
  field_simp

/-- Remark 1. Summing the internal-event probabilities gives the finite ratio
whose limit is `rem_mwist_tightness`. The denominator is the number of
internal vertices of a Hamiltonian path. -/
theorem complete_graph_expected_ratio (n : ℕ) (hn : 3 ≤ n) (counts : CayleyKnCounts n) :
    (∑ T ∈ trees (⊤ : SimpleGraph (Fin n)),
      treeProb (trees (⊤ : SimpleGraph (Fin n))) (fun _ => 1) T *
        internalWeight (fun _ => 1) T) / (n-2 : ℝ) =
      (n : ℝ) / (n-2 : ℝ) * (1 - (1-1/(n : ℝ))^(n-2)) := by
  classical
  let S := trees (⊤ : SimpleGraph (Fin n))
  let P := treeProb S (fun _ => (1 : ℝ))
  have hs : S.Nonempty := Finset.card_pos.mp (by
    change 0 < (trees (⊤ : SimpleGraph (Fin n))).card
    rw [counts.total]; exact pow_pos (by omega) _)
  have htotal : ∑ T ∈ S, P T = 1 := treeProb_sum hs (fun _ => one_pos)
  have hv (v : Fin n) : (∑ T ∈ S, if 2 ≤ degree T v then P T else 0) =
      1-(1-1/(n : ℝ))^(n-2) := by
    have hl := complete_graph_leaf_probability n hn counts v
    rw [sum_filter] at hl
    change (∑ T ∈ S, if degree T v = 1 then P T else 0) = _ at hl
    have hpart : (∑ T ∈ S, if 2 ≤ degree T v then P T else 0) +
        (∑ T ∈ S, if degree T v = 1 then P T else 0) = ∑ T ∈ S, P T := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro T hT
      have hpos := tree_degree_pos hT (by simpa using (by omega : 2 ≤ n)) v
      split_ifs <;> first | omega | ring
    linarith
  rw [expected_internal_weight_eq]
  change (∑ v : Fin n, 1 * (∑ T ∈ S, if 2 ≤ degree T v then P T else 0)) / _ = _
  simp_rw [hv]
  simp
  ring

/-- The numerator and denominator of the rounding ratio on the actual unit-weight
complete graph, for every size. -/
def completeRoundingRatio (n : ℕ) : ℝ :=
  (∑ T ∈ trees (⊤ : SimpleGraph (Fin n)),
    treeProb (trees (⊤ : SimpleGraph (Fin n))) (fun _ => 1) T *
      internalWeight (fun _ => 1) T) /
    optInt (⊤ : SimpleGraph (Fin n)) (fun _ => 1)

/-- Remark 1, the finite-size ratio relative to the integer optimum. -/
theorem complete_ratio_eq (n : ℕ) (hn : 3 ≤ n) (counts : CayleyKnCounts n) :
    completeRoundingRatio n = (n : ℝ) / (n-2 : ℝ) * (1 - (1-1/(n : ℝ))^(n-2)) := by
  rw [completeRoundingRatio, (complete_optima n hn).1]
  exact complete_graph_expected_ratio n hn counts

/-- The actual expectation-to-optimum ratio tends to the factor in Theorem 1. -/
theorem complete_ratio_tendsto (counts : ∀ n, 3 ≤ n → CayleyKnCounts n) :
    Filter.Tendsto completeRoundingRatio Filter.atTop (nhds (1-Real.exp (-1))) := by
  apply rem_mwist_tightness.congr'
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  exact (complete_ratio_eq n hn (counts n hn)).symm

end
end MWISTMLST
