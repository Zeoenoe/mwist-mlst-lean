module

public import MWISTMLST.MLST.LocalScoringAlgebraDefs
public import MWISTMLST.MLST.ClockOneMiss
import Mathlib.Tactic

/-! # Evaluating the unaveraged three-child one-miss integral -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*}

theorem sum_three_children (J : Finset V) (e : Fin 3 ≃ ↥J) (t : V → ℝ) :
    ∑ i ∈ J, t i = ∑ i : Fin 3, t (e i) := by
  calc
    _ = ∑ i : ↥J, t i := (sum_attach J t).symm
    _ = _ := (e.sum_comp (fun i : ↥J => t i)).symm

/-- Inclusion--exclusion has three positive pair terms and one negative
triple term. In the pair opposite child i only the i-th one-miss clock
duplicates the common clock's pair coverage. -/
theorem three_clock_value (J : Finset V) (e : Fin 3 ≃ ↥J) (a : ℝ) (t : V → ℝ) :
    (∑ I ∈ Clock.subsets J, (-1 : ℝ)^I.card /
      (a+(∑ i ∈ J, t i)+∑ i ∈ I, (1-a-(∑ j ∈ J, t j)+t i))) =
      localWithin3 a (fun i => t (e i)) := by
  classical
  let g (i : Fin 3) : V := e i
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  have im : univ.image g = J := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact (e j).2
    · intro hi
      obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
  have sub : Clock.subsets J = (Clock.subsets (univ : Finset (Fin 3))).image (·.image g) := by
    rw [← im]
    simp only [Clock.subsets,powerset_image,filter_image,card_image_of_injective _ inj]
  rw [sub,sum_image]
  · simp only [card_image_of_injective _ inj,sum_image inj.injOn,sum_three_children J e]
    let T (i : Fin 3) := t (g i)
    change (∑ I ∈ Clock.subsets (univ : Finset (Fin 3)), (-1 : ℝ)^I.card /
      (a+(∑ i, T i)+∑ i ∈ I, (1-a-(∑ j, T j)+T i))) = localWithin3 a T
    have enum : Clock.subsets (univ : Finset (Fin 3)) =
        {{0,1},{0,2},{1,2},(univ : Finset (Fin 3))} := by decide
    rw [enum]
    simp [localWithin3,Fin.sum_univ_three,Finset.sum_insert,
      show ({0,1} : Finset (Fin 3)) ≠ {0,2} by decide,
      show ({0,1} : Finset (Fin 3)) ≠ {1,2} by decide,
      show ({0,2} : Finset (Fin 3)) ≠ {1,2} by decide,
      show ({0,1} : Finset (Fin 3)) ≠ univ by decide,
      show ({0,2} : Finset (Fin 3)) ≠ univ by decide,
      show ({1,2} : Finset (Fin 3)) ≠ univ by decide]
    ring_nf
  · exact (image_injOn_powerset_of_injOn (s := univ) inj.injOn).mono (filter_subset ..)

/-- The unaveraged three-child lower bound with the actual masses of the
one-miss classes of the input cover. -/
theorem withinScore_unaveraged_three {G : SimpleGraph V} {r : V} {B : ℕ}
    [Fintype V] [DecidableEq V] {y : Piece G r B → ℝ} {θ : V → ℝ} {f : Piece G r B}
    {J : Finset V} (h : PieceFeasible y θ) (hf : f ∈ positivePieces y) (hJ : J ⊆ f.covered)
    (v : V) (e : Fin 3 ≃ ↥J) :
    localWithin3 (commonAt y (positivePieces y) v J)
      (fun i => oneMissAt y (positivePieces y) v J (e i)) ≤
        withinScore y (positivePieces y) f J := by
  rw [← three_clock_value J e]
  exact withinScore_oneMiss h hf hJ v

end
end MWISTMLST.MLST
