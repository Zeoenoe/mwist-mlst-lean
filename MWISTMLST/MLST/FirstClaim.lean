module

public import MWISTMLST.MLST.PieceBasic
public import MWISTMLST.MLST.OrderLaw

import Mathlib.Tactic

/-! # First claims and the local branching score, Section 6.1 -/

@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

variable {P : Type*} [DecidableEq P]

theorem firstIn_mem_set {π : List P} {A : Finset P} {g : P} (h : firstIn π A g) : g ∈ A :=
  of_decide_eq_true (List.find?_some (p := fun e => decide (e ∈ A)) h)

theorem firstIn_mono_subset {π : List P} {A B : Finset P} {g : P} (h : firstIn π A g)
    (hBA : B ⊆ A) (hg : g ∈ B) : firstIn π B g := by
  induction π with
  | nil => simp [firstIn] at h
  | cons a t ih =>
    by_cases ha : a ∈ A
    · have he : a = g := by simpa [firstIn, List.find?, ha] using h
      subst a
      simp [firstIn, List.find?, hg]
    · have hb : a ∉ B := fun hh => ha (hBA hh)
      simpa [firstIn, List.find?, hb] using ih (by simpa [firstIn, List.find?, ha] using h)

theorem firstIn_idxOf_le {π : List P} {A : Finset P} {g f : P} (h : firstIn π A g)
    (hf : f ∈ A) : π.idxOf g ≤ π.idxOf f := by
  induction π with
  | nil => simp [firstIn] at h
  | cons a t ih =>
    by_cases ha : a ∈ A
    · have he : a = g := by simpa [firstIn, List.find?, ha] using h
      subst a
      simp
    · have h' : firstIn t A g := by simpa [firstIn, List.find?, ha] using h
      have hag : a ≠ g := fun he => ha (he ▸ firstIn_mem_set h')
      have haf : a ≠ f := fun he => ha (he ▸ hf)
      simpa [List.idxOf_cons, hag, haf, Ne.symm hag, Ne.symm haf] using ih h'

theorem idxOf_eq_imp_eq {π : List P} {g f : P} (hg : g ∈ π) (hf : f ∈ π)
    (he : π.idxOf g = π.idxOf f) : g = f := by
  exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem hg)).symm.trans
    (by simpa only [he] using List.getElem_idxOf (List.idxOf_lt_length_of_mem hf))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "PieceT" => Piece G r B
noncomputable instance roundingPieceDecidableEq : DecidableEq PieceT := Classical.decEq _

def positivePieces (y : PieceT → ℝ) : Finset PieceT := univ.filter (fun f => 0 < y f)
def covering (S : Finset PieceT) (i : V) := S.filter (fun f => i ∈ f.covered)
def activePieces (S : Finset PieceT) (v : V) := S.filter (fun f => (f.children v).Nonempty)
def rootedPieces (S : Finset PieceT) (v : V) := S.filter (fun f => f.root = v)
def claimant (π : List PieceT) (S : Finset PieceT) (i : V) :=
  π.find? (fun f => decide (f ∈ covering S i))
def assignedParent (π : List PieceT) (S : Finset PieceT) (i : V) :=
  ((claimant π S i).map (fun f => f.parent i)).getD r

def wonChildren (π : List PieceT) (S : Finset PieceT) (v : V) (f : PieceT) :=
  (f.children v).filter (fun i => claimant π S i = some f)
def claimedCount (π : List PieceT) (S : Finset PieceT) (v : V) (f : PieceT) :=
  (wonChildren π S v f).card
def childCount (π : List PieceT) (S : Finset PieceT) (v : V) :=
  ((univ.erase r).filter (fun i => assignedParent π S i = v)).card

theorem covering_nonempty {y : PieceT → ℝ} {θ : V → ℝ} (hf : PieceFeasible y θ)
    {i : V} (hi : i ≠ r) : (covering (positivePieces y) i).Nonempty := by
  classical
  by_contra h
  have hsum : coverMass y i = 0 := by
    unfold coverMass
    apply sum_eq_zero
    intro f _
    by_cases hc : i ∈ f.covered
    · have hn : ¬0 < y f := fun hp => h ⟨f, by simp [covering, positivePieces, hp, hc]⟩
      simp [hc, le_antisymm (le_of_not_gt hn) (hf.nonneg f)]
    · simp [hc]
  linarith [hf.coverage i hi]

omit [Fintype V] in
theorem claimant_exists {π : List PieceT} {S : Finset PieceT} {i : V}
    (hord : ∀ f ∈ S, f ∈ π) (hcov : (covering S i).Nonempty) :
    ∃ f, claimant π S i = some f := by
  obtain ⟨f,hf⟩ := hcov
  cases h : claimant π S i with
  | some g => exact ⟨_,rfl⟩
  | none =>
    have hh := List.find?_eq_none.mp h f (hord f (mem_filter.mp hf).1)
    simp [hf] at hh

theorem childCount_eq_sum {π : List PieceT} {S : Finset PieceT}
    (hex : ∀ i ≠ r, ∃ f, claimant π S i = some f) (v : V) :
    childCount π S v = ∑ f ∈ activePieces S v, claimedCount π S v f := by
  classical
  let D := (univ.erase r).filter (fun i => assignedParent π S i = v)
  let winner (i : V) := if h : i ≠ r then some (hex i h).choose else none
  have hwin {i} (hi : i ≠ r) : claimant π S i = winner i := by
    simpa [winner, hi] using (hex i hi).choose_spec
  let D₁ := (activePieces S v).image some
  have hm : Set.MapsTo winner (↑D : Set V) (↑D₁ : Set (Option PieceT)) := by
    intro i hi
    obtain ⟨hier, hp⟩ := mem_filter.mp hi
    obtain ⟨f, hclaim⟩ := hex i (mem_erase.mp hier).1
    rw [← hwin (mem_erase.mp hier).1, hclaim]
    have hfc := mem_filter.mp (firstIn_mem_set (A := covering S i) hclaim)
    have hpar : f.parent i = v := by simpa [assignedParent, hclaim] using hp
    exact mem_image_of_mem some (mem_filter.mpr ⟨hfc.1, i, mem_filter.mpr ⟨hfc.2,hpar⟩⟩)
  change D.card = _
  rw [card_eq_sum_card_fiberwise hm, sum_image (fun _ _ _ _ h => Option.some.inj h)]
  apply sum_congr rfl
  intro f _
  congr 1
  ext i
  simp only [D, wonChildren, Piece.children, mem_filter, mem_erase, mem_univ,
    and_true]
  constructor
  · rintro ⟨⟨hir,hp⟩,he⟩
    have hc := (hwin hir).trans he
    have hi := (mem_filter.mp (firstIn_mem_set (A := covering S i) hc)).2
    exact ⟨⟨hi, by simpa [assignedParent, hc] using hp⟩,hc⟩
  · rintro ⟨⟨hi,hp⟩,hc⟩
    have hir : i ≠ r := fun eq => f.no_root (eq ▸ hi)
    exact ⟨⟨hir, by simpa [assignedParent,hc] using hp⟩,(hwin hir).symm.trans hc⟩

/-- Candidate witness choices: one child of the first piece, and either one or
two children of the second piece which the first piece does not cover. -/
def witnessChoices (v : V) (g f : PieceT) : Finset (V × Finset V) :=
  (g.children v) ×ˢ (((f.children v) \ g.covered).powerset.filter
    (fun A => 1 ≤ A.card ∧ A.card ≤ 2))

def witnessEvent (S : Finset PieceT) (v j i : V) (g f : PieceT) (π : List PieceT) : Prop :=
  firstIn π (activePieces S v ∪ covering S j ∪ covering S i) g ∧ firstIn π (covering S i) f

def witnessUnion (S : Finset PieceT) (v : V) (g f : PieceT) (choice : V × Finset V)
    (π : List PieceT) : Prop := ∃ i ∈ choice.2, witnessEvent S v choice.1 i g f π

/-- Preselect a maximizer of the unconditional union probability. The empty
family of eligible choices is represented by `none`. -/
def bestWitness (y : PieceT → ℝ) (S : Finset PieceT) (v : V) (g f : PieceT) :
    Option (V × Finset V) :=
  if h : (witnessChoices v g f).Nonempty then
    some (((witnessChoices v g f).exists_max_image
      (fun choice => plProb y S (witnessUnion S v g f choice)) h).choose)
  else none

omit [Fintype V] in
theorem bestWitness_spec {y : PieceT → ℝ} {S : Finset PieceT} {v : V} {g f : PieceT}
    {c : V × Finset V} (hc : bestWitness y S v g f = some c) :
    c ∈ witnessChoices v g f ∧ ∀ d ∈ witnessChoices v g f,
      plProb y S (witnessUnion S v g f d) ≤ plProb y S (witnessUnion S v g f c) := by
  unfold bestWitness at hc
  split at hc
  next h =>
    cases hc
    exact ((witnessChoices v g f).exists_max_image
      (fun d => plProb y S (witnessUnion S v g f d)) h).choose_spec
  · contradiction

open Classical in
def successfulPairs (y : PieceT → ℝ) (S : Finset PieceT) (v : V) (π : List PieceT) :=
  ((activePieces S v) ×ˢ (activePieces S v)).filter (fun gf => gf.1 ≠ gf.2 ∧
    ∃ c, bestWitness y S v gf.1 gf.2 = some c ∧ witnessUnion S v gf.1 gf.2 c π)

omit [Fintype V] in
private theorem pair_spec {y : PieceT → ℝ} {S : Finset PieceT} {v : V} {π : List PieceT}
    {gf : PieceT × PieceT} (h : gf ∈ successfulPairs y S v π) :
    firstIn π (activePieces S v) gf.1 ∧
      0 < claimedCount π S v gf.1 ∧ 0 < claimedCount π S v gf.2 ∧ gf.1 ≠ gf.2 := by
  classical
  obtain ⟨hg,hne,c,hc,i,hi,hgA,hf⟩ := mem_filter.mp h
  obtain ⟨hj,hP⟩ := mem_product.mp (bestWitness_spec hc).1
  have hif := mem_sdiff.mp (mem_powerset.mp (mem_filter.mp hP).1 hi)
  have hgS := (mem_filter.mp (mem_product.mp hg).1).1
  have hgc : gf.1 ∈ covering S c.1 := mem_filter.mpr ⟨hgS,(mem_filter.mp hj).1⟩
  refine ⟨firstIn_mono_subset hgA (subset_union_left.trans subset_union_left) (mem_product.mp hg).1,
    card_pos.mpr ⟨c.1,mem_filter.mpr ⟨hj,firstIn_mono_subset hgA
      (subset_union_right.trans subset_union_left) hgc⟩⟩,
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hif.1,hf⟩⟩,hne⟩

/-- The `N_v - 1` branch is signed, including when no child is won. -/
def localScore (y : PieceT → ℝ) (S : Finset PieceT) (v : V) (π : List PieceT) : ℝ :=
  if activeMass y v = 0 then 0 else if 1 ≤ activeMass y v then (childCount π S v : ℝ) - 1 else
    (∑ f ∈ activePieces S v, ((claimedCount π S v f - 1 : ℕ) : ℝ)) +
      (successfulPairs y S v π).card

def totalScore (y : PieceT → ℝ) (S : Finset PieceT) (π : List PieceT) : ℝ :=
  ∑ v, localScore y S v π

/-- Lemma 7. Successful pairs all start at the same winning active piece,
and their second coordinates inject into the other winning pieces. -/
theorem lem_mlst_score {y : PieceT → ℝ} {S : Finset PieceT} {π : List PieceT}
    (hex : ∀ i ≠ r, ∃ f, claimant π S i = some f) :
    (∀ v, localScore y S v π ≤ ((childCount π S v - 1 : ℕ) : ℝ)) ∧
      totalScore y S π ≤ ∑ v, ((childCount π S v - 1 : ℕ) : ℝ) := by
  classical
  suffices H : ∀ v, localScore y S v π ≤ ((childCount π S v - 1 : ℕ) : ℝ) by
    refine ⟨H, ?_⟩
    exact sum_le_sum (s := univ) (fun v _ => H v)
  intro v
  unfold localScore
  split_ifs with h0 h1
  · positivity
  · cases childCount π S v <;> simp
  let active := activePieces S v
  let m := claimedCount π S v
  let wins := active.filter (fun f => 0 < m f)
  let pairs := successfulPairs y S v π
  have hsum : (∑ f ∈ active, (m f - 1)) + wins.card = childCount π S v := by
    rw [childCount_eq_sum hex]
    change _ = ∑ f ∈ active, m f
    rw [show wins.card = ∑ f ∈ active, if 0 < m f then 1 else 0 by simp [wins], ← sum_add_distrib]
    exact sum_congr rfl (fun f _ => by split <;> omega)
  have hp : pairs.card ≤ wins.card - 1 := by
    by_cases h : pairs.Nonempty
    · obtain ⟨gf,hgf⟩ := h
      have hg := pair_spec hgf
      have hw : gf.1 ∈ wins := mem_filter.mpr ⟨firstIn_mem_set hg.1, hg.2.1⟩
      have uniq {t} (ht : t ∈ pairs) : t.1 = gf.1 :=
        Option.some.inj ((pair_spec ht).1.symm.trans hg.1)
      have hmap : Set.MapsTo Prod.snd (↑pairs : Set (PieceT × PieceT))
          (↑(wins.erase gf.1) : Set PieceT) := by
        intro t ht
        have hs := pair_spec ht
        refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp ht).1).2,hs.2.2.1⟩⟩
        exact fun eq => hs.2.2.2 ((uniq ht).trans eq.symm)
      simpa [card_erase_of_mem hw] using card_le_card_of_injOn Prod.snd hmap
        (fun a ha b hb he => Prod.ext ((uniq ha).trans (uniq hb).symm) he)
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hzero : wins.card = 0 → (∑ f ∈ active, (m f - 1)) = 0 := by
    intro h
    apply sum_eq_zero
    intro f hf
    have hnot : ¬0 < m f := fun hmf => (card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,hmf⟩⟩ :
      0 < wins.card).ne' h
    omega
  change (∑ f ∈ active, ((m f - 1 : ℕ) : ℝ)) + (pairs.card : ℝ) ≤ _
  exact_mod_cast (by omega : (∑ f ∈ active, (m f - 1)) + pairs.card ≤ childCount π S v - 1)

end
end MWISTMLST.MLST
