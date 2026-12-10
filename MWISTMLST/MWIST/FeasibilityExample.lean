module

public import MWISTMLST.MWIST.Analysis
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic

/-! # Why Proposition 2 uses an LP optimum

On the triangle put unit vertex weight at vertex zero and take `x₀ = 1/81`.
The target incidence vector is a mixture of the three stars with probabilities
`1/81, 40/81, 40/81`. Giving the opposite edge parameter 100 instead
gives those stars probabilities `1/201, 100/201, 100/201`. -/

@[expose] public section
namespace MWISTMLST
open Finset SimpleGraph

namespace TriangleExample
noncomputable section
private abbrev G := (⊤ : SimpleGraph (Fin 3))
private abbrev a : Sym2 (Fin 3) := s(0,1)
private abbrev b : Sym2 (Fin 3) := s(0,2)
private abbrev c : Sym2 (Fin 3) := s(1,2)
private abbrev A : Finset (Sym2 (Fin 3)) := {a,b}
private abbrev B : Finset (Sym2 (Fin 3)) := {a,c}
private abbrev C : Finset (Sym2 (Fin 3)) := {b,c}

private theorem edge_list : edges G = {a,b,c} := by
  ext e
  induction e using Sym2.inductionOn with | _ u v
  simp only [edges, mem_edgeFinset, mem_edgeSet, top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem star_edges (i : Fin 3) :
    edges (starGraph i) = (![A,B,C] i) := by
  ext e
  induction e using Sym2.inductionOn with | _ u v
  simp only [edges, mem_edgeFinset, mem_edgeSet, starGraph_adj]
  fin_cases i <;> fin_cases u <;> fin_cases v <;> decide

private theorem tree_list : trees G = {A,B,C} := by
  ext T
  constructor
  · intro hT
    have hpair : T ∈ (edges G).powersetCard 2 :=
      mem_powersetCard.mpr ⟨tree_subset hT, by simpa using tree_card hT⟩
    rw [edge_list] at hpair
    have : ({a,b,c} : Finset _).powersetCard 2 = {A,B,C} := by decide
    rwa [this] at hpair
  · have hstar (i : Fin 3) : ![A,B,C] i ∈ trees G :=
      mem_trees.mpr ⟨_, le_top, isTree_starGraph i, star_edges i⟩
    simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hstar 0
    · exact hstar 1
    · exact hstar 2

private def z (e : Sym2 (Fin 3)) : ℝ :=
  (chi A e + 40 * chi B e + 40 * chi C e) / 81
private def x (v : Fin 3) : ℝ := if v = 0 then 1/81 else 0
private def w (v : Fin 3) : ℝ := if v = 0 then 1 else 0
private def l (e : Sym2 (Fin 3)) : ℝ := if e = c then 100 else 1

local macro "triangle_num" : tactic => `(tactic|
  simp +decide [tree_list, edge_list, z, x, w, l, chi, incident, degree,
    internalWeight, internal, treeWeight, treeProb, treeMass, marginal, obj,
    mwistTolerance, Finset.sum_filter, Fin.sum_univ_three, Finset.filter_insert,
    Finset.filter_singleton, A, B, C, a, b, c, Sym2.eq_iff] <;> norm_num)

private theorem feasible : LPFeasible G z x := by
  constructor
  · refine ⟨fun T => if T = A then 1/81 else 40/81, ?_, ?_, ?_⟩
    · intro T _
      dsimp only; split <;> norm_num
    · triangle_num
    · intro e
      rw [tree_list]
      simp +decide [z]
      ring
  · intro v
    fin_cases v <;> triangle_num
  · intro v
    fin_cases v <;> triangle_num

/-- With one factor at each vertex, the Bernoulli mean is its probability
of being the center of the sampled star. -/
private def decomposition : BBLDegreeDecomposition G l where
  p v _ := if v = 0 then 1/201 else 100/201
  bounds v _ := by fin_cases v <;> norm_num
  mean v := by fin_cases v <;> triangle_num
  internal_prob v := by fin_cases v <;> triangle_num

/-- Both objective-relative estimates fail for a feasible point on `K₃`.
The edge opposite the weighted vertex has parameter 100 and the other edges
have parameter one. The internal probability is 1/201 while the feasible
target has `x₀ = 1/81`. Marginal matching and BBL both hold. -/
theorem feasible_counterexample :
    ∃ (z : Sym2 (Fin 3) → ℝ) (x w : Fin 3 → ℝ) (l : Sym2 (Fin 3) → ℝ),
      LPFeasible (⊤ : SimpleGraph (Fin 3)) z x ∧ (∀ v, 0 ≤ w v) ∧
      (∀ e, 0 < l e) ∧ Nonempty (BBLDegreeDecomposition (⊤ : SimpleGraph (Fin 3)) l) ∧
      (∀ e ∈ edges (⊤ : SimpleGraph (Fin 3)),
        |marginal (trees (⊤ : SimpleGraph (Fin 3))) l e - z e| ≤
          mwistTolerance (⊤ : SimpleGraph (Fin 3))) ∧
      3 * obj w x < ∑ v ∈ univ.filter (fun v => 0 < x v), w v ∧
      (∑ T ∈ trees (⊤ : SimpleGraph (Fin 3)),
        treeProb (trees (⊤ : SimpleGraph (Fin 3))) l T * internalWeight w T) <
        (1-Real.exp (-1)) * obj w x := by
  refine ⟨z, x, w, l, feasible, ?_, ?_, ⟨decomposition⟩, ?_, ?_, ?_⟩
  · intro v
    unfold w
    split <;> norm_num
  · intro e
    unfold l
    split <;> norm_num
  · intro e he
    rw [edge_list] at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> triangle_num
  · triangle_num
  · have he : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [Real.add_one_le_exp 1])
    triangle_num
    linarith

end
end TriangleExample
end MWISTMLST
