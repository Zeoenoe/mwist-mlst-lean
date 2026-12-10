module

public import MWISTMLST.MLST.Leaves
import Mathlib.Tactic

/-! # The radius-three count outside a maximal star packing (Lemma 6) -/

@[expose] public section
namespace MWISTMLST
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A run of three consecutive degree-two interiors. Its boundary vertices
may coincide, so a chain returning to its initial vertex is detected as well. -/
def LongDegreeTwoRun (G : SimpleGraph V) : Prop := by
  classical
  exact ∃ a b c d e : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧
    a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧
    G.degree b = 2 ∧ G.degree c = 2 ∧ G.degree d = 2

omit [Fintype V] [DecidableEq V] in
/-- Distance layers from a nonempty vertex set in a connected graph. -/
private theorem distance_labels (hG : G.Connected) {X : Finset V} (hX : X.Nonempty) :
    ∃ d : V → ℕ, (∀ v, d v = 0 ↔ v ∈ X) ∧
      (∀ {u v}, G.Adj u v → d u ≤ d v + 1) ∧
      (∀ v, 0 < d v → ∃ u, G.Adj v u ∧ d v = d u + 1) := by
  classical
  let W := fun (v : V) (k : ℕ) => ∃ x ∈ X, ∃ p : G.Walk v x, p.length = k
  have ex (v : V) : ∃ k, W v k := by
    obtain ⟨x,hx⟩ := hX
    obtain ⟨p⟩ := hG.preconnected v x
    exact ⟨_,x,hx,p,rfl⟩
  let d := fun v => Nat.find (ex v)
  have hd (v : V) : W v (d v) := Nat.find_spec (ex v)
  have minD {v : V} {i : ℕ} (h : W v i) : d v ≤ i := Nat.find_min' (ex v) h
  have step {u v : V} (ha : G.Adj u v) : d u ≤ d v + 1 := by
    obtain ⟨x,hx,p,hp⟩ := hd v
    exact minD ⟨x,hx,p.cons ha,by simp [hp]⟩
  refine ⟨d,?_,@step,?_⟩
  · intro v
    constructor
    · intro h
      obtain ⟨x,hx,p,hp⟩ := hd v
      rw [h] at hp
      cases p with
      | nil => exact hx
      | cons => simp at hp
    · intro hv
      exact Nat.le_zero.mp (minD ⟨v,hv,.nil,rfl⟩)
  · intro v hv
    obtain ⟨x,hx,p,hp⟩ := hd v
    cases p with
    | nil => simp_all
    | @cons v u x ha q =>
      have hmin := minD (v := u) ⟨x,hx,q,rfl⟩
      have hs := step ha
      simp only [Walk.length_cons] at hp
      exact ⟨u, ha,by omega⟩

/-- The first layer around the occupied stars. -/
def outerBoundary (G : SimpleGraph V) (X : Finset V) : Finset V := by
  classical exact univ.filter (fun v => v ∉ X ∧ ∃ u ∈ X, G.Adj v u)

omit [DecidableEq V] in
private theorem deg_two_neighbors [DecidableRel G.Adj] {v a b : V} (ha : G.Adj v a)
    (hb : G.Adj v b) (hab : a ≠ b) (h : G.degree v ≤ 2) : G.degree v = 2 := by
  classical
  have hs : ({a,b} : Finset _) ⊆ G.neighborFinset v := by
    simp [Finset.insert_subset_iff, ha, hb]
  have := Finset.card_le_card hs
  simp [hab] at this
  omega

open Classical in
/-- In the graph left after deleting `X`, there are at most two possible
first steps per boundary vertex, and at most one continuation thereafter.
A shortest route longer than three would exhibit three degree-two interiors. -/
theorem radius_three_count (hG : G.Connected) {X : Finset V} (hX : X.Nonempty)
    (short : ¬ LongDegreeTwoRun G)
    (outside : ∀ v ∉ X, (univ.filter (fun u => G.Adj v u ∧ u ∉ X)).card ≤ 2) :
    Fintype.card V ≤ X.card + 7 * (outerBoundary G X).card := by
  classical
  obtain ⟨d,zero,step,prev⟩ := distance_labels hG hX
  let L := fun k : ℕ => univ.filter (fun v => d v = k)
  have mem {k v} : v ∈ L k ↔ d v = k := by simp [L]
  have nonX {v : V} (h : 0 < d v) : v ∉ X := fun hv => by have := (zero v).2 hv; omega
  have allOut {v : V} (h : 2 ≤ d v) {u : V} (ha : G.Adj v u) : u ∉ X := by
    intro hu
    have := step ha
    have := (zero u).2 hu
    omega
  have degB {v : V} (h : 2 ≤ d v) : G.degree v ≤ 2 := by
    have eq : univ.filter (fun u => G.Adj v u ∧ u ∉ X) = G.neighborFinset v := by
      ext u
      simp only [mem_filter,mem_univ,true_and,mem_neighborFinset]
      exact ⟨And.left,fun ha => ⟨ha,allOut h ha⟩⟩
    simpa [eq] using outside v (nonX (by omega))
  have bound (v : V) : d v ≤ 4 := by
    by_contra! hn
    obtain ⟨b, hab, hb⟩ := prev v (by omega)
    obtain ⟨c, hbc, hc⟩ := prev b (by omega)
    obtain ⟨e, hce, he⟩ := prev c (by omega)
    obtain ⟨f, hef, hf⟩ := prev e (by omega)
    apply short
    refine ⟨v,b,c,e,f,hab,hbc,hce,hef,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try (intro h; subst_vars; omega)
    · exact deg_two_neighbors hab.symm hbc (by rintro rfl; omega) (degB (by omega))
    · exact deg_two_neighbors hbc.symm hce (by rintro rfl; omega) (degB (by omega))
    · exact deg_two_neighbors hce.symm hef (by rintro rfl; omega) (degB (by omega))
  have l0 : L 0 = X := by ext v; exact mem.trans (zero v)
  have l1 : L 1 = outerBoundary G X := by
    ext v
    simp only [outerBoundary,mem_filter,mem_univ,true_and,mem]
    constructor
    · intro hd
      obtain ⟨u,hu,h⟩ := prev v (by omega)
      exact ⟨nonX (by omega),u,(zero u).1 (by omega),hu⟩
    · rintro ⟨hv,u,hu,ha⟩
      have := step ha
      have := (zero u).2 hu
      have := mt (zero v).1 hv
      omega
  let children := fun k (v : V) => (L (k+1)).filter (G.Adj v)
  have cover (k : ℕ) : L (k+1) ⊆ (L k).biUnion (children k) := by
    intro v hv
    have hd := mem.mp hv
    obtain ⟨u,ha,hu⟩ := prev v (by omega)
    exact mem_biUnion.mpr ⟨u,mem.mpr (by omega),mem_filter.mpr ⟨hv,ha.symm⟩⟩
  have first (v : V) (hv : v ∈ L 1) : (children 1 v).card ≤ 2 := by
    have hh := mem.mp hv
    apply le_trans (Finset.card_le_card ?_) (outside v (nonX (by omega)))
    intro u hu
    obtain ⟨hu,ha⟩ := mem_filter.mp hu
    have := mem.mp hu
    exact mem_filter.mpr ⟨mem_univ _,ha,nonX (by omega)⟩
  have later (k : ℕ) (hk : 2 ≤ k) (v : V) (hv : v ∈ L k) : (children k v).card ≤ 1 := by
    have hd := mem.mp hv
    obtain ⟨u,ha,hu⟩ := prev v (by omega)
    have sub : insert u (children k v) ⊆ G.neighborFinset v := by
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact (G.mem_neighborFinset _ _).mpr ha
      · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2
    have hu' : u ∉ children k v := by
      intro h
      have := mem.mp (mem_filter.mp h).1
      omega
    have hc := (card_le_card sub).trans (degB (by omega))
    rw [card_insert_of_notMem hu'] at hc
    omega
  have h2 : (L 2).card ≤ 2 * (L 1).card := by
    calc
      _ ≤ ∑ v ∈ L 1, (children 1 v).card := (card_le_card (cover 1)).trans card_biUnion_le
      _ ≤ ∑ _v ∈ L 1, 2 := sum_le_sum first
      _ = _ := by simp [Nat.mul_comm]
  have hn (k : ℕ) (hk : 2 ≤ k) : (L (k+1)).card ≤ (L k).card := by
    calc
      _ ≤ ∑ v ∈ L k, (children k v).card := (card_le_card (cover k)).trans card_biUnion_le
      _ ≤ ∑ _v ∈ L k, 1 := sum_le_sum (later k hk)
      _ = _ := by simp
  have all : univ ⊆ (L 0 ∪ L 1 ∪ L 2 ∪ L 3 ∪ L 4) := by
    intro v _
    have := bound v
    simp only [mem_union, mem]
    omega
  have hc := card_le_card all
  rw [card_univ] at hc
  have h3 := hn 2 (by decide)
  have h4 := hn 3 (by decide)
  norm_num at h3 h4
  have h01 := Finset.card_union_le (L 0) (L 1)
  have h02 := Finset.card_union_le (L 0 ∪ L 1) (L 2)
  have h03 := Finset.card_union_le (L 0 ∪ L 1 ∪ L 2) (L 3)
  have h04 := Finset.card_union_le (L 0 ∪ L 1 ∪ L 2 ∪ L 3) (L 4)
  rw [← l1, ← l0]
  omega

end
end MWISTMLST
