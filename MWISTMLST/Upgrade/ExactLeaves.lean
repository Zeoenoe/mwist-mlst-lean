module

public import MWISTMLST.Upgrade.Candidates
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.List.MinMax

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def subsets {α : Type*} [DecidableEq α] : List α → List (Finset α)
  | [] => [∅]
  | a :: l => let tail := subsets l; tail ++ tail.map (insert a)

private theorem mem_subsets {α : Type*} [DecidableEq α] (l : List α) (S : Finset α) :
    S ∈ subsets l ↔ S ⊆ l.toFinset := by
  induction l generalizing S with
  | nil => simp [subsets]
  | cons a l ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.toFinset_cons]
    constructor
    · rintro (h | ⟨T,h,rfl⟩)
      · exact h.trans (subset_insert ..)
      · exact insert_subset_insert _ h
    · intro h
      by_cases ha : a ∈ S
      · right
        exact ⟨S.erase a, fun e he => (mem_insert.mp (h (mem_of_mem_erase he))).resolve_left
          (ne_of_mem_erase he), insert_erase ha⟩
      · exact Or.inl (fun e he => (mem_insert.mp (h he)).resolve_left (fun eq => ha (eq ▸ he)))

local instance (S : Finset (Sym2 V)) : DecidablePred (· ∈ (S : Set (Sym2 V))) :=
  fun e => inferInstanceAs (Decidable (e ∈ S))

/-- Enumerate subsets of the input edge list, using a decidable connectivity
test. Edge count together with connectivity characterizes spanning trees. -/
def enumerateTrees (es : List (Sym2 V)) : List (Finset (Sym2 V)) :=
  (subsets es).filter fun (S : Finset (Sym2 V)) => decide (S.card + 1 = Fintype.card V ∧
    (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Connected)

omit [DecidableEq V] in
private theorem edges_coe (K : SimpleGraph V) : (edges K : Set (Sym2 V)) = K.edgeSet := by
  classical unfold edges; exact SimpleGraph.coe_edgeFinset K

omit [DecidableEq V] in
private theorem edges_card (K : SimpleGraph V) : (edges K).card = Nat.card K.edgeSet := by
  classical unfold edges; rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

theorem mem_enumerateTrees {G : SimpleGraph V} {es : List (Sym2 V)}
    (input : es.toFinset = edges G) (T : Finset (Sym2 V)) :
    T ∈ enumerateTrees es ↔ T ∈ trees G := by
  classical
  simp only [enumerateTrees, List.mem_filter, mem_subsets, input, decide_eq_true_eq]
  constructor
  · rintro ⟨hsub,hcard,hconn⟩
    let K := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
    have he : K.edgeSet = (T : Set (Sym2 V)) := by
      apply (SimpleGraph.edgeSet_eq_iff _ _).mpr
      exact ⟨rfl, Set.disjoint_left.mpr (fun e he => G.not_isDiag_of_mem_edgeFinset (hsub he))⟩
    have hT : edges K = T := by
      apply Finset.coe_injective
      exact (edges_coe K).trans he
    have hle : K ≤ G := SimpleGraph.edgeSet_subset_edgeSet.mp (by
      rw [he, ← SimpleGraph.coe_edgeFinset G]; exact hsub)
    apply mem_trees.mpr
    refine ⟨K, hle, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩, hT⟩
    rw [← edges_card K, hT, Nat.card_eq_fintype_card]; exact hcard
  · intro hT
    refine ⟨tree_subset hT, ?_⟩
    obtain ⟨K, -, ht, rfl⟩ := mem_trees.mp hT
    exact ⟨ht.card_edgeFinset, by simpa [edges, SimpleGraph.fromEdgeSet_edgeSet] using ht.connected⟩

def countLeaves (T : Finset (Sym2 V)) : ℕ :=
  (Finset.univ.filter (fun v : V => (T.filter fun e => v ∈ e).card = 1)).card

def exactLeaves (es : List (Sym2 V)) : Option (Finset (Sym2 V)) :=
  (enumerateTrees es).argmax countLeaves

theorem exactLeaves_spec {G : SimpleGraph V} (hG : G.Connected) {es : List (Sym2 V)}
    (input : es.toFinset = edges G) :
    ∃ T, exactLeaves es = some T ∧ T ∈ trees G ∧ (leaves T).card = optLeaf G := by
  obtain ⟨U,hU⟩ := trees_nonempty hG
  cases h : exactLeaves es with
  | none =>
    have hnil := (List.argmax_eq_none (f := countLeaves) (l := enumerateTrees es)).mp h
    have hmem := (mem_enumerateTrees input U).mpr hU
    rw [hnil] at hmem
    contradiction
  | some T =>
    have hm : T ∈ (enumerateTrees es).argmax countLeaves := h
    have ht := (mem_enumerateTrees input T).mp (List.argmax_mem hm)
    refine ⟨T, rfl, ht, le_antisymm (leaf_count_le_optLeaf ht) ?_⟩
    apply Finset.sup_le
    intro S hS
    change countLeaves S ≤ countLeaves T
    exact List.le_of_mem_argmax ((mem_enumerateTrees input S).mpr hS) hm

-- A singleton, a disconnected input, and a triangle with three possible outputs.
example : (exactLeaves ([] : List (Sym2 (Fin 1)))).map countLeaves = some 0 := by decide
example : exactLeaves ([] : List (Sym2 (Fin 2))) = none := by decide
example : (exactLeaves ([s(0,1),s(1,2),s(0,2)] : List (Sym2 (Fin 3)))).map countLeaves =
    some 2 := by decide

/-- On small instances the supplied large-instance generator is never run. -/
def selectLeaves (es : List (Sym2 V)) (large : Unit → List (Finset (Sym2 V))) :=
  if Fintype.card V ≤ 10^18 then exactLeaves es else (large ()).argmax countLeaves

theorem selectLeaves_spec {G : SimpleGraph V} (hc : G.Connected) {es : List (Sym2 V)}
    (input : es.toFinset = edges G) (large : Unit → List (Finset (Sym2 V)))
    (caseSpec : budget < (Fintype.card V : ℝ) →
      let C := (large ()).toFinset
      C.Nonempty ∧ C ⊆ trees G ∧
      (((C.sup countLeaves : ℕ) : ℝ) < (2/3+eps)*optLeaf G →
        Nonempty (GainData (Fintype.card V) (optLeaf G) (C.sup countLeaves : ℕ)))) :
    ∃ T, selectLeaves es large = some T ∧ T ∈ trees G ∧
      (2/3+eps)*(optLeaf G : ℝ) ≤ (leaves T).card := by
  classical
  by_cases small : Fintype.card V ≤ 10^18
  · obtain ⟨T,h,ht,he⟩ := exactLeaves_spec hc input
    refine ⟨T,by simpa only [selectLeaves, ite_eq_left small] using h,ht,?_⟩
    rw [he]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num [eps])
  · have big : budget < (Fintype.card V : ℝ) := by
      unfold budget; exact_mod_cast (lt_of_not_ge small)
    obtain ⟨hne,hs,hgain⟩ := caseSpec big
    cases hm : (large ()).argmax countLeaves with
    | none =>
      have he := List.argmax_eq_none.mp hm
      simp [he] at hne
    | some T =>
      have chosen : T ∈ (large ()).argmax countLeaves := hm
      have ht := List.argmax_mem chosen
      have hC : T ∈ (large ()).toFinset := List.mem_toFinset.mpr ht
      have hmax : (large ()).toFinset.sup countLeaves = countLeaves T := by
        refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup hC)
        intro U hu; exact List.le_of_mem_argmax (List.mem_toFinset.mp hu) chosen
      obtain ⟨-,bound⟩ := bestTree_of_candidate_estimates (G := G) _ hne hs
        (fun h => (big.not_ge h).elim) (fun _ => hgain)
      have hbest := Classical.choose_spec (exists_mem_eq_sup (large ()).toFinset hne countLeaves)
      change _ ∧ _ = countLeaves (bestTree _ hne) at hbest
      change _ ≤ ((countLeaves (bestTree _ hne) : ℕ) : ℝ) at bound
      rw [← hbest.2,hmax] at bound
      exact ⟨T,by simpa only [selectLeaves, ite_eq_right small] using hm,hs hC,bound⟩

end MWISTMLST.Upgrade.Leaf
