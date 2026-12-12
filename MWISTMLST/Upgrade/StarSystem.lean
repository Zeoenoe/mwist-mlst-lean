module

public import MWISTMLST.Upgrade.StarGains
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- First neighbors on the representative paths. The final core
endpoints and the first neighbors need not be the same vertices. -/
structure Arms (G : SimpleGraph V) (C : Finset V) (k : V → ℕ) where
  starts : V → Finset V
  enough : ∀ u ∈ C, k u ≤ (starts u).card
  edge : ∀ u ∈ C, ∀ v ∈ starts u, G.Adj u v
  away : ∀ u ∈ C, ∀ v ∈ starts u, v ∉ C
  unique : ∀ u ∈ C, ∀ w ∈ C, ∀ v ∈ starts u, v ∈ starts w → u = w

variable {C : Finset V} {k : V → ℕ}

theorem Arms.forest (a : Arms G C k) (I : Finset V) (sub : I ⊆ C) :
    ∃ A : SimpleGraph V, A ≤ G ∧
      (∀ {u v}, A.Adj u v → (u ∈ I ∧ v ∉ I) ∨ (v ∈ I ∧ u ∉ I)) ∧
      (∀ v ∉ I, (A.neighborSet v).Subsingleton) ∧ (∀ u ∈ I, k u ≤ degree (edges A) u) := by
  classical
  let A : SimpleGraph V := {
    Adj := fun u v => (u ∈ I ∧ v ∈ a.starts u) ∨ (v ∈ I ∧ u ∈ a.starts v)
    symm := by constructor; intro u v h; exact Or.symm h
    loopless := by
      constructor
      intro u h
      rcases h with h|h <;> exact a.away u (sub h.1) u h.2 (sub h.1) }
  refine ⟨A,?_,?_,?_,?_⟩
  · intro u v h
    rcases h with h|h
    · exact a.edge u (sub h.1) v h.2
    · exact (a.edge v (sub h.1) u h.2).symm
  · intro u v h
    rcases h with h|h
    · exact Or.inl ⟨h.1,fun e => a.away u (sub h.1) v h.2 (sub e)⟩
    · exact Or.inr ⟨h.1,fun e => a.away v (sub h.1) u h.2 (sub e)⟩
  · intro v hv u hu w hw
    have get (i) (hi : i ∈ A.neighborSet v) : i ∈ I ∧ v ∈ a.starts i :=
      Or.resolve_left hi (fun h => hv h.1)
    exact a.unique u (sub (get u hu).1) w (sub (get w hw).1) v (get u hu).2 (get w hw).2
  · intro u hu
    rw [degree_edges,← SimpleGraph.card_neighborFinset_eq_degree]
    refine (a.enough u (sub hu)).trans (card_le_card ?_)
    intro v hv
    exact (A.mem_neighborFinset u v).mpr (.inl ⟨hu,hv⟩)

def quota (N : Finset V) (assign : V → V) (v : V) :=
  (N.filter fun u => assign u = v).card

theorem quota_sum {N X : Finset V} {assign : V → V} (assigned : ∀ u ∈ N, assign u ∈ X) :
    ∑ v ∈ X, (quota N assign v:ℝ) = N.card := by
  have term (v) : (quota N assign v:ℝ) = ∑ u ∈ N, if assign u = v then (1:ℝ) else 0 := by
    simp [quota]
  simp_rw [term]
  rw [sum_comm]
  calc
    _ = ∑ _u ∈ N, (1:ℝ) := sum_congr rfl fun u hu => by simp [assigned u hu]
    _ = _ := by simp

structure StarSystem (G : SimpleGraph V) where
  centers : Finset V
  X : Finset V
  N : Finset V
  size : X.card = 5*centers.card
  assign : V → V
  assigned : ∀ u ∈ N, assign u ∈ X
  four : Arms G centers (fun _ => 4)
  outer : Arms G (X.filter (fun v => 6 ≤ quota N assign v)) (quota N assign)

def StarSystem.big (P : StarSystem G) := P.X.filter (fun v => 6 ≤ quota P.N P.assign v)

/-- The three LP families are fixed *before* the comparison optimum is chosen. -/
structure Portfolio (G : SimpleGraph V) (P : StarSystem G) where
  core : Runs G cap .core
  stars : Runs G cap (.centers .harmonicFan P.centers)
  neighbors : Runs G cap (.centers .minusOne P.big)

theorem portfolio_exists (conn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (P : StarSystem G) : Nonempty (Portfolio G P) := by
  have h := runs_exist conn hn (by decide : 0 < cap)
  obtain ⟨a⟩ := h .core
  obtain ⟨b⟩ := h (.centers .harmonicFan P.centers)
  obtain ⟨c⟩ := h (.centers .minusOne P.big)
  exact ⟨⟨a,b,c⟩⟩

variable {P : StarSystem G}
def Portfolio.treesOf (a : Portfolio G P) := a.core.family ∪ (a.stars.family ∪ a.neighbors.family)
def Portfolio.checked (a : Portfolio G P) := a.core.checked ∧ a.stars.checked ∧ a.neighbors.checked

theorem Portfolio.valid (a : Portfolio G P) : a.treesOf ⊆ trees G :=
  union_subset a.core.valid (union_subset a.stars.valid a.neighbors.valid)

theorem Portfolio.bounds (a : Portfolio G P) (ha : a.checked)
    {F : Finset (Finset (Sym2 V))} (inc : a.treesOf ⊆ F)
    (hn : 2 ≤ Fintype.card V) (hk : 2 < optLeaf G)
    (bad : value F < (2/3+eps)*(optLeaf G:ℝ))
    (red : ((coreSet G).card : ℝ) + 4 ≤ 3*value F)
    {T : Finset (Sym2 V)} (ht : T ∈ trees G) (opt : (leaves T).card = optLeaf G) :
    ((lowLeaves G T).card : ℝ) ≤ 9*slack G ∧ (branchExcess T:ℝ) ≤ 1800*slack G ∧
      ((coreTwos G T).card : ℝ)+(lowLeaves G T).card ≤ 1821*slack G ∧
      (P.X.card:ℝ) ≤ 45045*slack G ∧ (P.N.card:ℝ) ≤ 5*(P.X.card:ℝ) + 9*slack G/2 := by
  have ic : a.core.family ⊆ F := Subset.trans subset_union_left inc
  have is : a.stars.family ⊆ F := Subset.trans subset_union_left (Subset.trans subset_union_right inc)
  have io : a.neighbors.family ⊆ F := Subset.trans subset_union_right (Subset.trans subset_union_right inc)
  obtain ⟨hl,hj,hu⟩ := core_losses a.core ha.1 ic hn hk bad red ht opt
  refine ⟨hl,hj,hu,?_,?_⟩
  · obtain ⟨A,sub,shape,one,four⟩ := P.four.forest (P.centers \ leaves T) sdiff_subset
    have cnt := four_center_count a.core ha.1 ic hn hk bad red ht opt P.centers A sub shape one four
    rw [P.size,Nat.cast_mul,Nat.cast_ofNat]
    exact star_bound a.stars ha.2.1 is hn hk bad ht opt cnt
  · obtain ⟨A,sub,shape,one,arms⟩ := P.outer.forest P.big Subset.rfl
    rw [← quota_sum P.assigned]
    exact neighbor_bound P.X _ rfl a.neighbors ha.2.2 io hn bad ht opt A sub shape one arms

end
end MWISTMLST.Upgrade.Leaf.PieceLP
