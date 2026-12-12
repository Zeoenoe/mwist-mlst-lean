module

public import MWISTMLST.Upgrade.Quad
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I]

def intersections (y : I → ℝ) (A B C D : Finset I) : Quad :=
  ⟨mass y (A ∩ B),
   mass y (A ∩ C),
   mass y (A ∩ D),
   mass y (B ∩ C),
   mass y (B ∩ D),
   mass y (C ∩ D),
   mass y (A ∩ B ∩ C),
   mass y (A ∩ B ∩ D),
   mass y (A ∩ C ∩ D),
   mass y (B ∩ C ∩ D),
   mass y (A ∩ B ∩ C ∩ D)⟩

def unions (y : I → ℝ) (A B C D : Finset I) : Quad :=
  ⟨mass y (A ∪ B),
   mass y (A ∪ C),
   mass y (A ∪ D),
   mass y (B ∪ C),
   mass y (B ∪ D),
   mass y (C ∪ D),
   mass y (A ∪ B ∪ C),
   mass y (A ∪ B ∪ D),
   mass y (A ∪ C ∪ D),
   mass y (B ∪ C ∪ D),
   mass y (A ∪ B ∪ C ∪ D)⟩

private theorem union3 (y : I → ℝ) (A B C : Finset I) :
    mass y (A ∪ B ∪ C) = mass y A + mass y B + mass y C -
      (mass y (A ∩ B) + mass y (A ∩ C) + mass y (B ∩ C)) + mass y (A ∩ B ∩ C) := by
  have eq (U W) : mass y (U ∪ W) + mass y (U ∩ W) = mass y U + mass y W := sum_union_inter
  have h := eq (A ∩ C) (B ∩ C)
  rw [show (A ∩ C) ∪ (B ∩ C) = (A ∪ B) ∩ C by ext; simp only [mem_union,mem_inter]; tauto,
      show (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C by ext; simp only [mem_inter]; tauto] at h
  linarith only [eq A B,eq (A ∪ B) C,h]

theorem cap_intersections (y : I → ℝ) (A B C D : Finset I)
    (a : mass y A = 1) (b : mass y B = 1) (c : mass y C = 1) (d : mass y D = 1) :
    (intersections y A B C D).cap = unions y A B C D := by
  have eq (U W) : mass y (U ∪ W) + mass y (U ∩ W) = mass y U + mass y W := sum_union_inter
  have h := union3 y (A ∩ D) (B ∩ D) (C ∩ D)
  rw [show (A ∩ D) ∪ (B ∩ D) ∪ (C ∩ D) = (A ∪ B ∪ C) ∩ D by
        ext; simp only [mem_union,mem_inter]; tauto,
      show (A ∩ D) ∩ (B ∩ D) ∩ (C ∩ D) = A ∩ B ∩ C ∩ D by ext; simp only [mem_inter]; tauto,
      show (A ∩ D) ∩ (B ∩ D) = A ∩ B ∩ D by ext; simp only [mem_inter]; tauto,
      show (A ∩ D) ∩ (C ∩ D) = A ∩ C ∩ D by ext; simp only [mem_inter]; tauto,
      show (B ∩ D) ∩ (C ∩ D) = B ∩ C ∩ D by ext; simp only [mem_inter]; tauto] at h
  simp only [intersections,Quad.cap,unions,Quad.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [eq A B,a,b]
  · linarith only [eq A C,a,c]
  · linarith only [eq A D,a,d]
  · linarith only [eq B C,b,c]
  · linarith only [eq B D,b,d]
  · linarith only [eq C D,c,d]
  · linarith only [union3 y A B C,a,b,c]
  · linarith only [union3 y A B D,a,b,d]
  · linarith only [union3 y A C D,a,c,d]
  · linarith only [union3 y B C D,b,c,d]
  · linarith only [eq (A ∪ B ∪ C) D,h,union3 y A B C,a,b,c,d]

variable {y : I → ℝ} {S A B C D : Finset I} {f : I}

private theorem square_union (pos : ∀ i ∈ S, 0 < y i) (xs : D ⊆ S)
    (fa : f ∈ A) (ab : A ⊆ B) (ac : A ⊆ C) (eq : B ∪ C = D) :
    Quad.Square (mass y A) (mass y B) (mass y C) (mass y D) := by
  subst D
  have mono {U W : Finset I} (le : U ⊆ W) (ws : W ⊆ S) : mass y U ≤ mass y W :=
    sum_le_sum_of_subset_of_nonneg le fun i hi _ => (pos i (ws hi)).le
  have bs := Subset.trans subset_union_left xs
  have cs := Subset.trans subset_union_right xs
  have eq : mass y (B ∪ C) + mass y (B ∩ C) = mass y B + mass y C := sum_union_inter
  exact ⟨sum_pos (fun i hi => pos i (bs (ab hi))) ⟨f,fa⟩,mono ab bs,mono ac cs,
    mono subset_union_left xs,mono subset_union_right xs,by
      linarith only [eq,mono (subset_inter ab ac) (Subset.trans inter_subset_left bs)]⟩

theorem valid_unions (pos : ∀ i ∈ S, 0 < y i)
    (asub : A ⊆ S) (bs : B ⊆ S) (cs : C ⊆ S) (ds : D ⊆ S)
    (fa : f ∈ A) (fb : f ∈ B) (fc : f ∈ C) :
    (unions y A B C D).Valid := by
  have sub := (union_subset (union_subset (union_subset asub bs) cs) ds)
  unfold unions
  constructor
  · apply square_union pos sub (mem_union_left B fa) <;>
      first | (ext; simp only [mem_union]; tauto) | (intro i h; simp only [mem_union] at h ⊢; tauto)
  · apply square_union pos sub (mem_union_left C fa) <;>
      first | (ext; simp only [mem_union]; tauto) | (intro i h; simp only [mem_union] at h ⊢; tauto)
  · apply square_union pos sub (mem_union_left D fa) <;>
      first | (ext; simp only [mem_union]; tauto) | (intro i h; simp only [mem_union] at h ⊢; tauto)
  · apply square_union pos sub (mem_union_left C fb) <;>
      first | (ext; simp only [mem_union]; tauto) | (intro i h; simp only [mem_union] at h ⊢; tauto)
  · apply square_union pos sub (mem_union_left D fb) <;>
      first | (ext; simp only [mem_union]; tauto) | (intro i h; simp only [mem_union] at h ⊢; tauto)
  · apply square_union pos sub (mem_union_left D fc) <;>
      first | (ext; simp only [mem_union]; tauto) | (intro i h; simp only [mem_union] at h ⊢; tauto)

def withinFour (A B C D : Finset I) (f : I) (l : List I) :=
  max (gate A f (fun _ => 1) l + gate B f (fun _ => 1) l +
    gate C f (fun _ => 1) l + gate D f (fun _ => 1) l - 1) 0

set_option maxHeartbeats 800000 in
theorem four_exact (pos : ∀ i ∈ S, 0 < y i)
    (asub : A ⊆ S) (bs : B ⊆ S) (cs : C ⊆ S) (ds : D ⊆ S)
    (fa : f ∈ A) (fb : f ∈ B) (fc : f ∈ C) (fd : f ∈ D) :
    mean y S (withinFour A B C D f) = y f * (unions y A B C D).eval := by
  let e := fun U => gate U f (fun _ => 1)
  have eq : (fun l => withinFour A B C D f l + (e (A ∪ B ∪ C) l + e (A ∪ B ∪ D) l + e (A ∪ C ∪ D) l + e (B ∪ C ∪ D) l)) =
      fun l => e (A ∪ B) l + e (A ∪ C) l + e (A ∪ D) l + e (B ∪ C) l + e (B ∪ D) l + e (C ∪ D) l + e (A ∪ B ∪ C ∪ D) l := by
    funext l
    unfold withinFour e
    rw [← gate_inter _ _ f (mem_union_left C (mem_union_left B fa)) fd,
        ← gate_inter _ _ f (mem_union_left C fb) fd,
        ← gate_inter _ _ f (mem_union_left C fa) fd,
        ← gate_inter _ _ f (mem_union_left B fa) fd,
        ← gate_inter _ _ f (mem_union_left B fa) fc,
        ← gate_inter _ _ f fc fd,
        ← gate_inter _ _ f fb fd,
        ← gate_inter _ _ f fb fc,
        ← gate_inter _ _ f fa fd,
        ← gate_inter _ _ f fa fc,
        ← gate_inter _ _ f fa fb]
    simp only [first_gate]
    split_ifs <;> norm_num
  have h := congrArg (mean y S) eq
  unfold e at h
  simp only [mean_add] at h
  rw [first_probability _ _ _ (mem_union_left B fa) (union_subset asub bs) pos,
      first_probability _ _ _ (mem_union_left C fa) (union_subset asub cs) pos,
      first_probability _ _ _ (mem_union_left D fa) (union_subset asub ds) pos,
      first_probability _ _ _ (mem_union_left C fb) (union_subset bs cs) pos,
      first_probability _ _ _ (mem_union_left D fb) (union_subset bs ds) pos,
      first_probability _ _ _ (mem_union_left D fc) (union_subset cs ds) pos,
      first_probability _ _ _ (mem_union_left C (mem_union_left B fa)) (union_subset (union_subset asub bs) cs) pos,
      first_probability _ _ _ (mem_union_left D (mem_union_left B fa)) (union_subset (union_subset asub bs) ds) pos,
      first_probability _ _ _ (mem_union_left D (mem_union_left C fa)) (union_subset (union_subset asub cs) ds) pos,
      first_probability _ _ _ (mem_union_left D (mem_union_left C fb)) (union_subset (union_subset bs cs) ds) pos,
      first_probability _ _ _ (mem_union_left D (mem_union_left C (mem_union_left B fa))) (union_subset (union_subset (union_subset asub bs) cs) ds) pos] at h
  rw [eq_sub_of_add_eq h]
  simp only [Quad.eval,unions,mass]
  ring

end
end MWISTMLST.Upgrade.Leaf.PieceRace
