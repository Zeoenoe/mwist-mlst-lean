module

public import MWISTMLST.MWIST.LP
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! # The complete-graph optimum in Remark 1 -/
@[expose] public section
namespace MWISTMLST
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem total_degree {T : Finset (Sym2 V)} (ht : T ∈ trees G) :
    (∑ v, (degree T v : ℝ)) = 2 * (T.card : ℝ) := by
  classical
  obtain ⟨H, _, _, rfl⟩ := mem_trees.mp ht
  simp_rw [degree_edges]
  exact_mod_cast H.sum_degrees_eq_twice_card_edges

/-- Summing the LP degree rows bounds the unit-weight objective by `n-2`. -/
theorem unit_obj_le {z : Sym2 V → ℝ} {x : V → ℝ} (hf : LPFeasible G z x)
    (hn : 1 ≤ Fintype.card V) : obj (fun _ => 1) x ≤ (Fintype.card V : ℝ) - 2 := by
  classical
  obtain ⟨a, _, ha, hz⟩ := hf.poly
  have hd (v : V) : (∑ e ∈ incident (edges G) v, z e) =
      ∑ T ∈ trees G, a T * (degree T v : ℝ) := by
    simp_rw [hz]
    rw [sum_comm]
    exact sum_congr rfl (fun T hT => by rw [← mul_sum, sum_incident_chi hT])
  have hs := sum_le_sum (s := (univ : Finset V)) (fun v _ => hf.degree_le v)
  simp_rw [hd] at hs
  rw [sum_sub_distrib, sum_comm] at hs
  have hcalc : (∑ T ∈ trees G, ∑ v, a T * (degree T v : ℝ)) =
      2 * ((Fintype.card V : ℝ) - 1) := by
    calc
      _ = ∑ T ∈ trees G, a T * (2 * ((Fintype.card V : ℝ) - 1)) := by
        exact sum_congr rfl (fun T ht => by rw [← mul_sum, total_degree ht, tree_card ht,
          Nat.cast_sub hn, Nat.cast_one])
      _ = _ := by rw [← sum_mul, ha, one_mul]
  rw [hcalc] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  simpa [obj] using hs.trans (by linarith : 2 * ((Fintype.card V : ℝ) - 1) -
    Fintype.card V ≤ Fintype.card V - 2)

private theorem path_internal_lower (k : ℕ) :
    k ≤ (internal (edges (pathGraph (k + 2)))).card := by
  classical
  let mid : Fin k → Fin (k + 2) := fun i => ⟨i.val + 1, by omega⟩
  have hinj : Function.Injective mid := fun i j h => Fin.ext (by
    have h' := congrArg Fin.val h
    simpa [mid] using h')
  have hsub : univ.image mid ⊆ internal (edges (pathGraph (k + 2))) := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    let u : Fin (k + 2) := ⟨i.val, by omega⟩
    let v : Fin (k + 2) := ⟨i.val + 2, by omega⟩
    have huv : u ≠ v := fun h => by
      have h' := congrArg Fin.val h
      simp [u, v] at h'
    have hs : ({u, v} : Finset _) ⊆ (pathGraph (k + 2)).neighborFinset (mid i) := by
      simp [Finset.insert_subset_iff, SimpleGraph.pathGraph_adj, u, v, mid]
    have hc := Finset.card_le_card hs
    simpa [internal, degree_edges, huv] using hc
  simpa [card_image_of_injective _ hinj] using Finset.card_le_card hsub

/-- For unit vertex weights on the labelled complete graph, a spanning path
attains the upper bound from the sum of the LP degree constraints. -/
theorem complete_optima (n : ℕ) (hn : 3 ≤ n) :
    optInt (⊤ : SimpleGraph (Fin n)) (fun _ => 1) = (n : ℝ) - 2 ∧
    optLP (⊤ : SimpleGraph (Fin n)) (fun _ => 1) = (n : ℝ) - 2 := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let G := (⊤ : SimpleGraph (Fin (k + 2)))
  have hG : G.Connected := SimpleGraph.connected_top
  have hsize : 2 ≤ Fintype.card (Fin (k + 2)) := by simp
  have hP : edges (pathGraph (k + 2)) ∈ trees G :=
    mem_trees.mpr ⟨_, le_top, isTree_pathGraph.mpr (by omega), rfl⟩
  have hwi := tree_weight_le_optInt (fun _ => (1 : ℝ)) hP
  have hlow : (k : ℝ) ≤ optInt G (fun _ => 1) := by
    apply le_trans _ hwi
    simpa [internalWeight] using (Nat.cast_le.mpr (path_internal_lower k) :
      (k : ℝ) ≤ ((internal (edges (pathGraph (k + 2)))).card : ℝ))
  have hi := optInt_le_optLP hG (fun _ => zero_le_one) hsize
  obtain ⟨_, _, hf, hval⟩ := exists_optLP hG (fun _ => zero_le_one) hsize
  have hu := unit_obj_le hf (by omega)
  rw [hval, Fintype.card_fin] at hu
  change optInt G _ = _ ∧ optLP G _ = _
  push_cast at hu ⊢
  constructor <;> linarith

end MWISTMLST
