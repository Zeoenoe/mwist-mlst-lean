module

public import MWISTMLST.Upgrade.ThreeCross
public import MWISTMLST.Upgrade.FullScore
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Every successful prize has the same first active column. It must
win an offered arc, and f must win at least one of the selected arcs. -/
theorem net_prize (S : Finset (Col V)) (v : V) (f : Col V) (P : Finset (V × V))
    (J : Col V → Finset (Col V))
    (wins : ∀ g ∈ active S v, ∀ l, firstIn (J g) l = some g → 0 < count S v l g)
    (l : List (Col V)) :
    max (((winners (claim S) f P l).card:ℝ)-1) 0 +
      ∑ g ∈ active S v, prize (active S v) J f (P.image (claim S)) g l ≤
      net (claim S) f (bonus S v f) P l := by
  classical
  let D := active S v
  let W := winners (claim S) f P l
  let p := fun g => prize D J f (P.image (claim S)) g l
  change max ((W.card:ℝ)-1) 0 + ∑ g ∈ D, p g ≤
    ((W.card - (if bonus S v f l then 0 else 1) : ℕ) : ℝ)
  by_cases hit : ∃ g ∈ D, p g ≠ 0
  · obtain ⟨g,hg,non⟩ := hit
    have ok (i) (ne : p i ≠ 0) :
        firstIn D l = some i ∧ i ≠ f ∧ firstIn (J i) l = some i ∧
          ∃ A ∈ P.image (claim S), firstIn A l = some f := by
      by_contra no; exact ne (if_neg no)
    obtain ⟨first,ne,child,A,hA,fa⟩ := ok g non
    obtain ⟨e,he,rfl⟩ := mem_image.mp hA
    have b : bonus S v f l = true := decide_eq_true ⟨g,hg,first,wins g hg l child,ne⟩
    have n : 0 < W.card := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,(first_won ..).mpr fa⟩⟩
    have sum : ∑ i ∈ D, p i = 1 := by
      rw [sum_eq_single_of_mem g hg]
      · exact if_pos (ok g non)
      · intro i _ ni; by_contra h
        exact ni (Option.some.inj ((ok i h).1.symm.trans first))
    have h : (1:ℝ) ≤ W.card := by exact_mod_cast n
    rw [sum,b,if_pos rfl,Nat.sub_zero,max_eq_left (by linarith)]
    linarith
  · push Not at hit
    rw [sum_eq_zero hit,add_zero]
    have low : ((W.card-1:ℕ):ℝ) ≤ ((W.card - (if bonus S v f l then 0 else 1):ℕ):ℝ) :=
      Nat.cast_le.mpr (by split <;> omega)
    refine le_trans ?_ low
    cases W.card <;> simp

theorem column_race {B : ℕ} {r v : V} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) {f : Col V}
    (hf : f ∈ active (support (columns G r B) y) v)
    (light : ∑ g ∈ active (support (columns G r B) y) v, y g ≤ 1)
    (P : Finset (V × V)) (sub : P ⊆ offers v f) :
    let S := support (columns G r B) y
    ∃ J : Col V → Finset (Col V), Race y S (active S v) f J ∧
      (∀ g ∈ active S v, ∀ l, firstIn (J g) l = some g → 0 < count S v l g) ∧
      (∀ e ∈ P, Target y S f (P.image (claim S)) (claim S e)) := by
  classical
  intro S
  let D := active S v
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  let chosen := fun g => if h : (offers v g).Nonempty then h.choose else (r,r)
  let J := fun g => claim S (chosen g)
  let H := P.image (claim S)
  have good (g) (hg : g ∈ D) : chosen g ∈ offers v g := by
    have h := (mem_filter.mp hg).2
    simpa [chosen,h] using h.choose_spec
  have valid {g e} (hg : g ∈ D) (he : e ∈ offers v g) :
      g ∈ claim S e ∧ mass y (claim S e) = 1 := by
    have gs := (mem_filter.mp hg).1
    have inT : e.1 ∈ tails g := mem_image_of_mem _ (mem_filter.mp he).1
    have leg := (mem_columns.mp (mem_filter.mp gs).1).1
    exact ⟨mem_filter.mpr ⟨gs,inT⟩,cover_mass feas (fun h => leg.2.1 (h ▸ inT))⟩
  have race : Race y S D f J := ⟨pos,filter_subset _ _,hf,fun _ _ => filter_subset _ _,
    fun g hg => (valid hg (good g hg)).1,fun g hg => (valid hg (good g hg)).2,light⟩
  have wins (g) (hg : g ∈ D) (l) (win : firstIn (J g) l = some g) : 0 < count S v l g :=
    card_pos.mpr ⟨chosen g,mem_filter.mpr ⟨good g hg,(first_won ..).mpr win⟩⟩
  have target (e) (he : e ∈ P) : Target y S f H (claim S e) :=
    ⟨mem_image_of_mem _ he,filter_subset _ _,valid hf (sub he)⟩
  exact ⟨J,race,wins,target⟩

theorem pay_three {B : ℕ} {r v : V} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) {f : Col V}
    (hf : f ∈ active (support (columns G r B) y) v)
    (light : ∑ g ∈ active (support (columns G r B) y) v, y g ≤ 1)
    (P : Finset (V × V)) (sub : P ⊆ offers v f) (sz : P.card = 3) :
    let S := support (columns G r B) y
    y f * priceOf P.card ≤ mean y S (net (claim S) f (bonus S v f) P) +
      y f/(9*(∑ g ∈ active S v, y g)) := by
  classical
  intro S
  let D := active S v
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  obtain ⟨J,race,wins,target⟩ := column_race feas hf light P sub
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp sz
  have h := race.three (target i (by simp [eq])) (target j (by simp [eq])) (target k (by simp [eq]))
  have pay : priceOf P.card = 5/3 + 1/1800 := by rw [sz]; norm_num [priceOf,GroupTree.credit]
  rw [pay]
  refine h.trans (add_le_add_left ?_ _)
  unfold earn
  rw [← mean_sum y S pos,← mean_add]
  apply mean_mono pos
  intro l
  have eq' : threeWithin (claim S i) (claim S j) (claim S k) f l =
      max (((winners (claim S) f P l).card:ℝ)-1) 0 := by
    have count' : ((winners (claim S) f P l).card:ℝ) =
        ∑ e ∈ P, gate (claim S e) f (fun _ => 1) l := by
      simp_rw [first_gate,← first_won (claim S)]
      simp [winners]
    rw [count',eq]
    simp [threeWithin,ij,ik,jk,add_assoc]
  rw [eq']
  exact net_prize S v f P J wins l

/-- Only four-element subsets remain. This predicate is vacuous when
the light columns at every parent have arity at most three. -/
def FourCases (D : Finset (Col V)) (y : Col V → ℝ) : Prop :=
  let S := support D y
  ∀ v, (∑ g ∈ active S v, y g) < 1 →
    ∀ f ∈ active S v, fan f v ≤ 9 →
      ∀ P ⊆ offers v f, P.card = 4 →
        y f * (22/9 + 1/900) ≤ mean y S (net (claim S) f (bonus S v f) P) +
          y f/(9*(∑ g ∈ active S v, y g))

theorem base_of_four {B : ℕ} {r : V} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) (h : FourCases (columns G r B) y) :
    BaseCases (columns G r B) y := by
  intro v light f hf _ bound P sub card
  rcases card with three|four
  · exact pay_three feas hf light.le P sub three
  · rw [four,show priceOf 4 = 22/9+1/900 by norm_num [priceOf,GroupTree.credit]]
    exact h v light f hf bound P sub four

theorem base_small_fans {B : ℕ} {r : V} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y)
    (small : ∀ v, ∀ f ∈ active (support (columns G r B) y) v, fan f v ≤ 3) :
    BaseCases (columns G r B) y := by
  apply base_of_four feas
  intro v _ f hf _ P sub card
  have h : P.card ≤ 3 := (card_le_card sub).trans (small v f hf)
  omega

end
end MWISTMLST.Upgrade.Leaf.PieceLP
