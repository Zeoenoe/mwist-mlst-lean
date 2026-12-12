module

public import MWISTMLST.Upgrade.EraseChild
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def offers (v : V) (c : Col V) := c.2.filter fun e => e.2 = v
def active (S : Finset (Col V)) (v : V) := S.filter fun c => (offers v c).Nonempty
def claim (S : Finset (Col V)) (e : V × V) := covers S e.1
def count (S : Finset (Col V)) (v : V) (l : List (Col V)) (c : Col V) :=
  (winners (claim S) c (offers v c) l).card
def paid (S : Finset (Col V)) (v : V) (c : Col V) (l : List (Col V)) :=
  (joint (active S v) (count S v l) l c : ℝ)

theorem from_arc {S : Finset (Col V)} {v u : V} {l : List (Col V)} {c : Col V}
    (e : (u,v) ∈ c.2) (win : firstIn (covers S u) l = some c) :
    (u,v) ∈ winners (claim S) c (offers v c) l :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨e,rfl⟩,(first_won ..).mpr win⟩

theorem pay_two {B : ℕ} {r v : V} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) {c : Col V}
    (hc : c ∈ support (columns G r B) y) (k : fan c v = 2) :
    let S := support (columns G r B) y; let D := active S v
    (8/9 : ℝ)*y c ≤ mean y S (paid S v c) + y c/(9*(∑ g ∈ D, y g)) := by
  classical
  intro S D
  obtain ⟨⟨i,a⟩,⟨j,b⟩,ne,eq⟩ := card_eq_two.mp (show (offers v c).card = 2 from k)
  obtain ⟨ei,ea⟩ := mem_filter.mp (show (i,a) ∈ offers v c by simp [eq])
  obtain ⟨ej,eb⟩ := mem_filter.mp (show (j,b) ∈ offers v c by simp [eq])
  change a = v at ea; change b = v at eb
  subst a; subst b
  obtain ⟨t,arcs,h⟩ := column_two feas hc (show i ≠ j by rintro rfl; contradiction) ei ej
  refine h.trans (add_le_add_left (mean_mono (S := S) (w := y)
    (fun g hg => (mem_filter.mp hg).2) ?_) _)
  intro l
  have fi : c ∈ covers S i := mem_filter.mpr ⟨hc,mem_image_of_mem Prod.fst ei⟩
  have fj : c ∈ covers S j := mem_filter.mpr ⟨hc,mem_image_of_mem Prod.fst ej⟩
  refine twoPay_le_joint D (covers S i) (covers S j) (fun g => covers S (t g)) c l
    (count S v l) fi fj ?_ ?_ ?_
  · intro wi wj
    have sub : offers v c ⊆ winners (claim S) c (offers v c) l := by
      intro e he
      rw [eq] at he
      rcases mem_insert.mp he with rfl|h
      · exact from_arc ei wi
      · rw [mem_singleton.mp h]; exact from_arc ej wj
    exact k.ge.trans (card_le_card sub)
  · rintro (wi|wj)
    · exact card_pos.mpr ⟨_,from_arc ei wi⟩
    · exact card_pos.mpr ⟨_,from_arc ej wj⟩
  · intro g hg
    exact ⟨mem_filter.mpr ⟨(mem_filter.mp hg).1,mem_image_of_mem Prod.fst (arcs g hg)⟩,
      fun hit => card_pos.mpr ⟨_,from_arc (arcs g hg) hit⟩⟩

def priceOf (k : ℕ) : ℝ := 2/3*credit 1 k + (k:ℝ)/9 + (credit 2 k : ℝ)/1800

theorem smallPrice (k : ℕ) (lo : 2 ≤ k) (hi : k < 16) :
    priceOf k = (7*(k:ℝ)-6)/9 + ((k:ℝ)-2)/1800 := by
  unfold priceOf credit GroupTree.credit
  simp only [if_neg (not_le.mpr hi),Nat.cast_sub lo,Nat.cast_sub (show 1 ≤ k by omega)]
  push_cast; ring

theorem column_harmonic {B : ℕ} {r v : V} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) {c : Col V}
    (hc : c ∈ support (columns G r B) y) :
    let S := support (columns G r B) y
    y c*((fan c v : ℝ)-harmonic (fan c v)) ≤ mean y S (paid S v c) := by
  intro S
  have leg := (mem_columns.mp (mem_filter.mp hc).1).1
  have inT (e : V × V) (he : e ∈ offers v c) : e.1 ∈ tails c := mem_image_of_mem _ (mem_filter.mp he).1
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  have bound := within_lower y (claim S) c S (offers v c) pos (fun _ _ => filter_subset _ _)
    (fun e he => cover_mass feas (fun h => leg.2.1 (h ▸ inT e he)))
    (fun e he => mem_filter.mpr ⟨hc,inT e he⟩)
  exact bound.trans (mean_mono pos fun l => Nat.cast_le.mpr
    (joint_low (active S v) (count S v l) l c))

def bonus (S : Finset (Col V)) (v : V) (c : Col V) (l : List (Col V)) : Bool :=
  decide (∃ g ∈ active S v, firstIn (active S v) l = some g ∧ 0 < count S v l g ∧ g ≠ c)

theorem paid_net (S : Finset (Col V)) (v : V) (c : Col V) :
    paid S v c = net (claim S) c (bonus S v c) (offers v c) := by
  funext l
  by_cases h : ∃ g ∈ active S v, firstIn (active S v) l = some g ∧ 0 < count S v l g ∧ g ≠ c
  · simp only [paid,joint,net,bonus,if_pos h,decide_eq_true h,if_true,Nat.sub_zero]; rfl
  · simp only [paid,joint,net,bonus,if_neg h,decide_eq_false h,Bool.false_eq_true,if_false]; rfl

/-- The two critical arities are checked on subsets with the original
covering families, active competitors and bonus rule held fixed. -/
def critical (S : Finset (Col V)) (v : V) (c : Col V) (y : Col V → ℝ) : Prop :=
  ∀ A ⊆ offers v c, A.card = 3 ∨ A.card = 4 →
    y c * priceOf A.card ≤ mean y S (net (claim S) c (bonus S v c) A) +
      y c/(9*(∑ g ∈ active S v, y g))

theorem pay_active {B : ℕ} {r v : V} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) {c : Col V}
    (hc : c ∈ active (support (columns G r B) y) v)
    (light : ∑ g ∈ active (support (columns G r B) y) v, y g ≤ 1)
    (base : 3 ≤ fan c v → fan c v ≤ 9 → critical (support (columns G r B) y) v c y) :
    let S := support (columns G r B) y
    y c * priceOf (fan c v) ≤ mean y S (paid S v c) + y c/(9*(∑ g ∈ active S v, y g)) := by
  classical
  intro S
  let d := ∑ g ∈ active S v, y g
  have hs : c ∈ S := (mem_filter.mp hc).1
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  have hd : 0 < d := sum_pos (fun i hi => pos i (mem_filter.mp hi).1) ⟨c,hc⟩
  have hp := pos c hs
  have kp : 0 < fan c v := card_pos.mpr (mem_filter.mp hc).2
  have aux : 1/(9:ℝ) ≤ 1/(9*d) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have harm := column_harmonic (v := v) feas hs
  have useH (h : priceOf (fan c v) ≤ (fan c v:ℝ)-harmonic (fan c v)+1/(9*d)) :
      y c * priceOf (fan c v) ≤ mean y S (paid S v c) + y c/(9*d) := by
    have h' := mul_le_mul_of_nonneg_left h hp.le
    change _ ≤ mean y S (paid S v c) at harm
    rw [mul_add,← mul_div_assoc,mul_one] at h'
    exact h'.trans (add_le_add_left harm _)
  by_cases one : fan c v = 1
  · apply useH; rw [one]; norm_num [priceOf,credit,GroupTree.credit,harmonic] at aux ⊢; exact aux
  by_cases two : fan c v = 2
  · have h := pay_two feas hs two
    rw [two]; norm_num [priceOf,credit,GroupTree.credit]; rw [mul_comm]; exact h
  by_cases big : 16 ≤ fan c v
  · apply useH
    have h := largeArity _ big
    simp only [priceOf,credit,GroupTree.credit,if_pos big]
    linarith
  by_cases mid : 10 ≤ fan c v
  · apply useH
    rw [smallPrice _ (by omega) (by omega)]
    exact medium_harmonic _ mid (by omega) hd light
  rw [smallPrice _ (by omega) (by omega)]
  have crit := base (by omega) (by omega)
  rw [paid_net]
  by_cases three : fan c v = 3
  · have h := crit (offers v c) Subset.rfl (Or.inl three)
    change y c * priceOf (fan c v) ≤ _ at h
    rwa [smallPrice _ (by omega) (by omega)] at h
  have leg := (mem_columns.mp (mem_filter.mp hs).1).1
  have inT (e : V × V) (he : e ∈ offers v c) : e.1 ∈ tails c := mem_image_of_mem _ (mem_filter.mp he).1
  refine extend_four y (claim S) c S (bonus S v c) (offers v c) _ pos hs
    (fun _ _ => filter_subset _ _)
    (fun e he => cover_mass feas (fun h => leg.2.1 (h ▸ inT e he)))
    (fun e he => mem_filter.mpr ⟨hs,inT e he⟩) ?_ (show 4 ≤ fan c v by omega)
  intro P sub sz
  have h := crit P sub (Or.inr sz)
  rw [sz,show priceOf 4 = 22/9+1/900 by norm_num [priceOf,credit,GroupTree.credit]] at h
  exact h

end
end MWISTMLST.Upgrade.Leaf.PieceLP
