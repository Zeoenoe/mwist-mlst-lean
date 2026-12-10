module

public import MWISTMLST.MLST.ColorGrammar
public import MWISTMLST.MLST.Leaves
import Mathlib.Tactic

/-! # Size of the coloring formulation (Appendix A.3) -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset SimpleGraph
noncomputable section

/-- An ordered listing padded with empty slots encodes a palette in `k`
entries. In particular the palette count has exponent `k`, even when the
number of available colors is quadratic in `k`. -/
theorem palette_card_bound (C : Type*) [Fintype C] (k : ℕ) :
    Fintype.card (Palette C k) ≤ (Fintype.card C + 1)^k := by
  classical
  let num (s : Palette C k) : s.val ≃ Fin s.val.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let code (s : Palette C k) (i : Fin k) : Option C :=
    if h : i.val < s.val.card then some (((num s).symm ⟨i.val,h⟩).val) else none
  have cover (s : Palette C k) (c : C) : c ∈ s.val ↔ ∃ i, code s i = some c := by
    constructor
    · intro hc
      let j := num s ⟨c,hc⟩
      refine ⟨⟨j.val, j.isLt.trans_le s.property⟩,?_⟩
      simp only [code, dite_eq_left j.isLt]
      exact congrArg (fun x : s.val => some x.val) ((num s).symm_apply_apply _)
    · rintro ⟨i,hi⟩
      dsimp only [code] at hi
      split at hi
      · exact Option.some.inj hi ▸ ((num s).symm _).property
      · contradiction
  have hinj : Function.Injective code := by
    intro s t he
    apply Subtype.ext
    ext c
    rw [cover,cover,he]
  simpa using Fintype.card_le_of_injective _ hinj

variable {D V C : Type*} [Fintype D] [Fintype V] [Fintype C] [DecidableEq C]

/-- Each join has a coloring index, an oriented edge and two palettes.
The ordered adjacent endpoint pairs are the graph's `2m` darts. -/
theorem colorJoin_card_bound (G : SimpleGraph V) (r : V) (col : D → V → C) (k : ℕ) :
    Fintype.card (ColorJoin G r col k) ≤
      Fintype.card D * (2 * (edges G).card) * ((Fintype.card C + 1)^k)^2 := by
  classical
  let code (j : ColorJoin G r col k) : D × G.Dart × Palette C k × Palette C k :=
    (j.id,⟨(j.u,j.v),j.allowed.1⟩,j.left.2.2,j.right.2.2)
  have inj : Function.Injective code := by
    rintro ⟨id,u,v,L,R,_,_,_,_,_⟩ ⟨id',u',v',L',R',_,_,_,_,_⟩ h
    simp only [code,ColorJoin.left,ColorJoin.right,Prod.mk.injEq,Subtype.mk.injEq] at h
    rcases h with ⟨rfl,he,rfl,rfl⟩
    cases he
    rfl
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod,G.dart_card_eq_twice_card_edges] at bound
  have hp := palette_card_bound C k
  change _ ≤ Fintype.card D * (2 * G.edgeFinset.card) * _
  calc
    _ ≤ _ := bound
    _ ≤ Fintype.card D * (2*G.edgeFinset.card *
        ((Fintype.card C + 1)^k * (Fintype.card C + 1)^k)) := by gcongr
    _ = _ := by ring

/-- Number of states and rules in the actual grammar used by the extended
formulation, including the singleton rules. -/
theorem colorGrammar_size (G : SimpleGraph V) (r : V) (col : D → V → C) (k : ℕ)
    (hD : Fintype.card D ≤ 2 * Fintype.card V) (hC : Fintype.card C ≤ 2 * k ^ 2)
    (hn : Fintype.card V ≤ 2 * (edges G).card) :
    Fintype.card (ColorState D V C k) + Fintype.card (ColorRule G r col k) ≤
      12 * Fintype.card V * (edges G).card * (2*k^2 + 1)^(2*k) := by
  classical
  let A := (2*k^2 + 1)^k
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by dsimp [A]; positivity)
  have hP : Fintype.card (Palette C k) ≤ A := (palette_card_bound C k).trans (by dsimp [A];gcongr)
  have hB : (Fintype.card C + 1)^k ≤ A := by dsimp [A];gcongr
  have hbig : A ≤ A^2 := by nlinarith
  have hbig1 : 1 ≤ A^2 := hA.trans hbig
  have hs : Fintype.card (ColorState D V C k) ≤
      (2*Fintype.card V) * (2*(edges G).card * A^2) := by
    simp only [ColorState,Fintype.card_prod]
    exact Nat.mul_le_mul hD (Nat.mul_le_mul hn (hP.trans hbig))
  have ht : Fintype.card D * Fintype.card V ≤
      (2*Fintype.card V) * (2*(edges G).card * A^2) := by
    apply Nat.mul_le_mul hD
    calc
      _ ≤ 2*(edges G).card := hn
      _ = 2*(edges G).card * 1 := by simp
      _ ≤ _ := by gcongr
  have hj := colorJoin_card_bound G r col k
  have hj' : Fintype.card (ColorJoin G r col k) ≤
      (2*Fintype.card V) * (2*(edges G).card * A^2) := by
    apply hj.trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hD (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 2))
  change _ + Fintype.card ((D × V) ⊕ ColorJoin G r col k) ≤ _
  rw [Fintype.card_sum,Fintype.card_prod (α := D) (β := V)]
  calc
    _ ≤ _ := Nat.add_le_add hs (Nat.add_le_add ht hj')
    _ = _ := by dsimp [A]; rw [show 2*k = k*2 by omega, pow_mul]; ring

end
end MWISTMLST.MLST
