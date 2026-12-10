module

public import MWISTMLST.Upgrade.Pieces
public import MWISTMLST.MLST.Leaves

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset
noncomputable section

/-- The estimates required of the large reduced instance. They refer to
the same optimum, selected cycles, and largest candidate tree. -/
structure GainData (n K L : ℝ) where
  N : ℝ
  ℓ : ℝ
  J : ℝ
  u : ℝ
  x : ℝ
  nX : ℝ
  s : ℝ
  e : ℝ
  j : ℝ
  positive : 0 < K
  density : n ≤ 25*K
  large : 1 ≤ n/budget
  triangles : 0 ≤ j
  core : 2*K-2-ℓ-J ≤ N
  lowLeaves : ℓ ≤ 9*(eps*K+10*(n/budget))
  branching : J ≤ 1800*(eps*K+10*(n/budget))
  twoVertices : u ≤ 1821*(eps*K+10*(n/budget))
  stars : x ≤ 45045*(eps*K+10*(n/budget))
  neighbors : nX ≤ 5*x+9*(eps*K+10*(n/budget))/2
  cycles : s = 0 ∨
    (price*(e+j/2-4*(1/150)*s-u-1)-3*(n/budget) ≤ L-2/3*(K-ℓ) ∧
     s/6-(19/18)*e-(7/18)*j-u/9-2-5*(n/budget) ≤ L-2/3*(K-ℓ))
  girth : 2/5*(N-x)-8/5*(14*ℓ+9*nX+48*s)-2*(1+nX) ≤ L

variable {V : Type*} [Fintype V] [DecidableEq V]

def bestTree (C : Finset (Finset (Sym2 V))) (hne : C.Nonempty) : Finset (Sym2 V) :=
  Classical.choose (exists_mem_eq_sup C hne (fun T => (leaves T).card))

/-- A graph-level consequence for a supplied candidate family. In the exact
enumeration branch the family contains all trees. The structural graph-to-data
construction for the other branch is *not* asserted by this theorem. -/
theorem bestTree_of_candidate_estimates {G : SimpleGraph V} (C : Finset (Finset (Sym2 V)))
    (hne : C.Nonempty) (hfeas : C ⊆ trees G)
    (small : Fintype.card V ≤ budget → trees G ⊆ C)
    (largeCase : budget < (Fintype.card V:ℝ) →
      ((C.sup (fun T => (leaves T).card):ℕ):ℝ) < (2/3+eps)*(optLeaf G:ℝ) →
      Nonempty (GainData (Fintype.card V) (optLeaf G) (C.sup (fun T => (leaves T).card) : ℕ))) :
    bestTree C hne ∈ trees G ∧ (2/3+eps)*(optLeaf G:ℝ) ≤ (leaves (bestTree C hne)).card := by
  have spec := Classical.choose_spec (exists_mem_eq_sup C hne (fun T => (leaves T).card))
  change bestTree C hne ∈ C ∧ _ = (leaves (bestTree C hne)).card at spec
  refine ⟨hfeas spec.1, ?_⟩
  rw [← spec.2]
  by_cases h : (Fintype.card V:ℝ) ≤ budget
  · rw [Finset.Subset.antisymm hfeas (small h)]
    change _ ≤ (optLeaf G:ℝ)
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num [eps])
  · by_contra! bad
    obtain ⟨q⟩ := largeCase (lt_of_not_ge h) bad
    exact bad.not_ge (candidateGain q.positive q.density rfl q.large rfl q.triangles rfl
      q.core q.lowLeaves q.branching q.twoVertices q.stars q.neighbors q.cycles q.girth)

end
end MWISTMLST.Upgrade.Leaf
