module

public import MWISTMLST.Upgrade.WordInput
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] {G H : SimpleGraph V}
  [DecidableRel H.Adj]

def charge (H : SimpleGraph V) [DecidableRel H.Adj] (r : V) (a : Grid V)
    (F D : Finset (Sym2 V)) : ℕ :=
  let n := Fintype.card V
  let w := massWidth n (edges H).card a.bits F.card
  (laplaceGates (n-1) (Fintype.card (Sym2 V)) + (massQuery H r a.num a.bits F D).2) *
    gateBits w

def price (G : SimpleGraph V) : ℕ :=
  let m := (edges G).card
  detBudget (Fintype.card V) (blockWidth (Fintype.card V) m * (m+1))

/-- Check both the denominator and each term of the leaf numerator,
even on a branch that is discarded by a short-circuit zero test. -/
def branchOK (G H : SimpleGraph V) [DecidableRel H.Adj] (r : V) (a : Grid V)
    (F D : Finset (Sym2 V)) : Prop :=
  charge H r a F D ≤ price G ∧
    ∀ v, ∀ e ∈ incident (edges H) v,
      charge H r a (insert e F) (D ∪ (incident (edges H) v).erase e) ≤ price G

theorem branch_bound (sub : H ≤ G) (r : V) (a : Grid V)
    (ha : a.bits ≤ scanWidth (Fintype.card V) (edges H).card)
    (F D : Finset (Sym2 V)) (hf : F ⊆ edges H) : branchOK G H r a F D := by
  refine ⟨mass_gate_bound sub r a ha F D hf,?_⟩
  intro v e he
  exact mass_gate_bound sub r a ha _ _ (insert_subset (mem_filter.mp he).1 hf)

def roundOK (G H : SimpleGraph V) [DecidableRel H.Adj] (r : V) (a : Grid V)
    (w : V → ℕ) : List (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) → Prop
  | [],_,_ => True
  | e::es,F,D =>
    branchOK G H r a (insert e F) D ∧ branchOK G H r a F (insert e D) ∧
      (if intInclude H (a.mass H r) w F D e then roundOK G H r a w es (insert e F) D
       else roundOK G H r a w es F (insert e D))

theorem round_bound (sub : H ≤ G) (r : V) (a : Grid V)
    (ha : a.bits ≤ scanWidth (Fintype.card V) (edges H).card)
    (w : V → ℕ) (es : List (Sym2 V)) (he : ∀ e ∈ es, e ∈ edges H)
    (F D : Finset (Sym2 V)) (hf : F ⊆ edges H) : roundOK G H r a w es F D := by
  induction es generalizing F D with
  | nil => trivial
  | cons e es ih =>
    have hi := insert_subset (he e (by simp)) hf
    have t := ih (fun i h => he i (List.mem_cons_of_mem _ h))
    rw [roundOK]
    refine ⟨branch_bound sub r a ha _ _ hi,branch_bound sub r a ha _ _ hf,?_⟩
    split
    · exact t _ _ hi
    · exact t _ _ hf

/-- A stronger trace property than the deterministic scan needs: allow
every sequence of up/down choices, including early termination. -/
def scanOK (G H : SimpleGraph V) [DecidableRel H.Adj] (r : V)
    {d : ℕ} (hd : 0 < d) : ℕ → Grid V → Prop
  | 0,_ => True
  | k+1,a =>
    charge H r a ∅ ∅ ≤ price G ∧
    ∀ e ∈ edges H, charge H r a {e} ∅ ≤ price G ∧
      ∀ up, scanOK G H r hd k (a.update hd e up)

theorem scan_bound (sub : H ≤ G) (r : V) {d : ℕ} (hd : 0 < d)
    (k : ℕ) (a : Grid V) (ha : a.bits + k*d ≤ scanWidth (Fintype.card V) (edges H).card) :
    scanOK G H r hd k a := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    have b := (Nat.le_add_right a.bits _).trans ha
    rw [scanOK]
    refine ⟨mass_gate_bound sub r a b _ _ (empty_subset _),?_⟩
    intro e he
    refine ⟨mass_gate_bound sub r a b _ _ (singleton_subset_iff.mpr he),?_⟩
    intro up
    apply ih
    change d+a.bits+k*d ≤ _
    rw [Nat.succ_mul] at ha
    omega

theorem queries_bound (sub : H ≤ G) (r : V) (z : Sym2 V → ℚ) (w : V → ℕ) :
    let n := Fintype.card V
    let m := (edges H).card
    ∃ hd : 0 < scanDen n m, scanOK G H r hd (scanFuel n m) (Grid.one V) ∧
      roundOK G H r (ratOut H r z) w (edges H).toList ∅ ∅ := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  refine ⟨by unfold scanDen; positivity,scan_bound sub r _ _ _ ?_,
    round_bound sub r _ (out_width H r z) w _ (by simp) _ _ (empty_subset _)⟩
  change 0 + _ ≤ _
  rw [zero_add]
  exact le_rfl

end
end MWISTMLST.Upgrade.Internal
