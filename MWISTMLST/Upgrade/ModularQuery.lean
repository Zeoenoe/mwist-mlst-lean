module

public import MWISTMLST.Upgrade.PackedMass
public import MWISTMLST.Upgrade.BirdCost
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

open Matrix
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : V) (u : Sym2 V → ℕ) (b : ℕ)

def massWidth (n m b k : ℕ) := blockBits n m b * (k+1)

def massQuery (F D : Finset (Sym2 V)) : ℕ × ℕ :=
  let N := G.reducedIncMatrix ℤ r
  let B := massBase G b
  let A := (N * diagonal (fun e => (packedWeight B u F D e:ℤ))) * Nᵀ
  let out := modBird A (massWidth (Fintype.card V) (edges G).card b F.card)
  (out.1 / B^F.card,out.2)

theorem massQuery_spec (hu : ∀ e, u e ≤ 2^b) (F D : Finset (Sym2 V)) :
    (massQuery G r u b F D).1 = intMass G u F D ∧
    (massQuery G r u b F D).2 ≤ birdGates (Fintype.card V-1) := by
  let W := massWidth (Fintype.card V) (edges G).card b F.card
  have h := packed_spec G hu F D
  have bound : packed G (massBase G b) u F D < 2^W := by
    unfold W massWidth; rw [pow_mul]; exact h.1
  obtain ⟨exactVal,cost⟩ := modBird_spec _ (packed_det G r (massBase G b) u F D) bound
  have size : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by simp
  dsimp only [massQuery]
  rw [exactVal,h.2]
  rw [size] at cost
  exact ⟨rfl,cost⟩

theorem massQuery_width (hu : ∀ e, u e ≤ 2^b) (F D : Finset (Sym2 V)) :
    (massQuery G r u b F D).1 < massBase G b := by
  rw [(massQuery_spec G r u b hu F D).1]
  exact lt_of_le_of_lt
    (sum_le_sum_of_subset (show completions (trees G) F D ⊆ trees G from filter_subset _ _))
    (base_bound G hu)

theorem massQuery_exact (hu : ∀ e, u e ≤ 2^b) (d : ℕ) (F D : Finset (Sym2 V)) :
    conditionalMass (trees G) (fun e => (u e:ℝ)/d) F D =
      ((massQuery G r u b F D).1:ℝ)/((d:ℝ)^(Fintype.card V-1)) := by
  rw [(massQuery_spec G r u b hu F D).1,intMass_spec]

/-- The blocking base depends on n, m and the bit size of the *edge*
numerators; no enumeration of the tree family is needed. -/
theorem mass_width_bound {F : Finset (Sym2 V)} (hF : F ⊆ edges G) (b : ℕ) :
    massWidth (Fintype.card V) (edges G).card b F.card ≤
      ((edges G).card+b*Fintype.card V+1)*((edges G).card+1) := by
  unfold massWidth blockBits
  have := card_le_card hF
  gcongr
  exact Nat.sub_le _ _

end
end MWISTMLST.Upgrade.Internal
