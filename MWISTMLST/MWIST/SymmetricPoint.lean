module

public import MWISTMLST.MWIST.CompleteGraph
public import MWISTMLST.MWIST.SamplingMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The symmetric LP optimum in Remark 1

Permuting the labels of a complete graph bijects the trees containing any two specified
edges. The edge sum fixes the common uniform marginal at `2/n`.
-/

@[expose] public section
namespace MWISTMLST
open Finset SimpleGraph
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem map_complete_tree (σ : Equiv.Perm V) {T : Finset (Sym2 V)}
    (ht : T ∈ trees (⊤ : SimpleGraph V)) :
    T.map σ.toEmbedding.sym2Map ∈ trees (⊤ : SimpleGraph V) := by
  classical
  obtain ⟨H, _, htree, rfl⟩ := mem_trees.mp ht
  refine mem_trees.mpr ⟨H.map σ.toEmbedding, le_top, (Iso.map σ H).isTree_iff.mp htree, ?_⟩
  ext e
  simp only [edges, mem_edgeFinset, Finset.mem_map]
  exact Set.ext_iff.mp (edgeSet_map σ.toEmbedding H) e

omit [DecidableEq V] in
private theorem edge_transitive (e f : Sym2 V) (he : e ∈ edges (⊤ : SimpleGraph V))
    (hf : f ∈ edges (⊤ : SimpleGraph V)) :
    ∃ σ : Equiv.Perm V, σ.toEmbedding.sym2Map e = f := by
  classical
  induction e using Sym2.inductionOn with | _ a b
  induction f using Sym2.inductionOn with | _ c d
  have hab : a ≠ b := by simpa [edges] using he
  have hcd : c ≠ d := by simpa [edges] using hf
  let τ := Equiv.swap a c
  have ha : τ a = c := Equiv.swap_apply_left _ _
  have hc : c ≠ τ b := fun h => hab (τ.injective (ha.trans h))
  use τ.trans (Equiv.swap (τ b) d)
  change s(Equiv.swap (τ b) d (τ a), Equiv.swap (τ b) d (τ b)) = s(c, d)
  rw [ha, Equiv.swap_apply_of_ne_of_ne hc hcd, Equiv.swap_apply_left]

private theorem count_containing_le {e f : Sym2 V} (he : e ∈ edges (⊤ : SimpleGraph V))
    (hf : f ∈ edges (⊤ : SimpleGraph V)) :
    ((trees (⊤ : SimpleGraph V)).filter (fun T => e ∈ T)).card ≤
    ((trees (⊤ : SimpleGraph V)).filter (fun T => f ∈ T)).card := by
  classical
  obtain ⟨σ, heq⟩ := edge_transitive e f he hf
  apply card_le_card_of_injOn (Finset.map σ.toEmbedding.sym2Map) _ (Finset.map_injective _).injOn
  intro T ht
  obtain ⟨hT, heT⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨map_complete_tree σ hT, heq ▸ mem_map_of_mem _ heT⟩

private theorem same_marginal {e f : Sym2 V} (he : e ∈ edges (⊤ : SimpleGraph V))
    (hf : f ∈ edges (⊤ : SimpleGraph V)) :
    marginal (trees (⊤ : SimpleGraph V)) (fun _ => 1) e =
    marginal (trees (⊤ : SimpleGraph V)) (fun _ => 1) f := by
  have h := le_antisymm (count_containing_le he hf) (count_containing_le hf he)
  simp [marginal, treeMass, treeWeight, h]

/-- Every edge of the uniform spanning tree of the complete graph has marginal `2/n`. -/
theorem complete_uniform_marginal (n : ℕ) (hn : 3 ≤ n) {e : Sym2 (Fin n)}
    (he : e ∈ edges (⊤ : SimpleGraph (Fin n))) :
    marginal (trees (⊤ : SimpleGraph (Fin n))) (fun _ => 1) e = 2 / (n : ℝ) := by
  classical
  let G : SimpleGraph (Fin n) := ⊤
  let S := trees G
  let l : Sym2 (Fin n) → ℝ := fun _ => 1
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hmass := treeMass_pos (trees_nonempty (connected_top (V := Fin n))) (l := l)
    (fun _ => zero_lt_one)
  have hsum := sum_contracted_mass (edges G) S l (n - 1)
    (fun _ hT => tree_subset hT) (fun _ hT => by simpa [S] using tree_card hT)
  simp_rw [← include_mass] at hsum
  have hs : (∑ f ∈ edges G, marginal S l f) = n - 1 := by
    simp only [marginal, div_eq_mul_inv, ← Finset.sum_mul, hsum]
    rw [mul_assoc, mul_inv_cancel₀ (show treeMass S l ≠ 0 from hmass.ne'), mul_one,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have heq : (∑ f ∈ edges G, marginal S l f) =
      ((edges G).card : ℝ) * marginal S l e := by
    calc
      _ = ∑ _f ∈ edges G, marginal S l e := sum_congr rfl fun _ h => same_marginal h he
      _ = _ := by simp
  have hand := G.sum_degrees_eq_twice_card_edges
  have hd (v : Fin n) : G.degree v = n - 1 :=
    (complete_graph_degree v).trans (by simp)
  simp only [hd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hand
  have hc : (n : ℝ) * (n - 1) = 2 * ((edges G).card : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ n)]
    have hedges : edges G = G.edgeFinset := by ext; simp [edges]
    rw [hedges]
    exact_mod_cast hand
  change marginal S l e = 2 / (n : ℝ)
  apply (eq_div_iff (by positivity)).mpr
  have hn' : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply mul_right_cancel₀ hn'
  calc
    _ = marginal S l e * ((n : ℝ) * (n - 1)) := by ring
    _ = 2 * (((edges G).card : ℝ) * marginal S l e) := by rw [hc]; ring
    _ = _ := by rw [← heq, hs]

/-- Remark 1. The uniform marginal vector together with `x_v=(n-2)/n` attains the LP
optimum, so marginal matching already succeeds at the all-ones initial parameters. -/
theorem complete_symmetric_point (n : ℕ) (hn : 3 ≤ n) :
    let G := (⊤ : SimpleGraph (Fin n))
    let z := marginal (trees G) (fun _ => 1)
    let x := fun _ : Fin n => ((n : ℝ) - 2) / n
    LPFeasible G z x ∧ obj (fun _ => 1) x = optLP G (fun _ => 1) ∧
      ∀ e ∈ edges G, z e = 2 / (n : ℝ) := by
  classical
  dsimp only
  let G : SimpleGraph (Fin n) := ⊤
  let S := trees G
  let l : Sym2 (Fin n) → ℝ := fun _ => 1
  let z := marginal S l
  let x := fun _ : Fin n => ((n : ℝ) - 2) / n
  change LPFeasible G z x ∧ obj _ x = optLP G _ ∧ _
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun _ he => complete_uniform_marginal n hn he⟩
  · refine ⟨treeProb S l, fun T _ => div_nonneg (treeWeight_pos (l := l)
        (fun _ => zero_lt_one) T).le (treeMass_nonneg S (l := l) (fun _ => zero_lt_one)),
      treeProb_sum (trees_nonempty connected_top) (fun _ => zero_lt_one), ?_⟩
    intro e
    simp [z, marginal_eq_sum, chi, sum_filter, mul_ite, S]
  · intro v
    have heq : (∑ e ∈ incident (edges G) v, z e) =
        (degree (edges G) v : ℝ) * (2 / n) := by
      calc
        _ = ∑ _e ∈ incident (edges G) v, 2 / (n : ℝ) :=
          sum_congr rfl (fun _ he => complete_uniform_marginal n hn (mem_filter.mp he).1)
        _ = _ := by simp [degree]
    have hd : degree (edges G) v = n - 1 := (degree_edges _ _).trans
      ((complete_graph_degree v).trans (by simp))
    rw [heq, hd, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    dsimp [x]
    apply le_of_eq
    field_simp
    ring
  · intro v
    exact ⟨div_nonneg (sub_nonneg.mpr hn₂) hn'.le, (div_le_one hn').mpr (by linarith)⟩
  · rw [(complete_optima n hn).2]
    simp only [obj, x, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end
end MWISTMLST
