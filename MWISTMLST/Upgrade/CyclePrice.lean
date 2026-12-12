module

public import MWISTMLST.Upgrade.ScoreTheorem
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {B : ℕ} {r v : V} {y : Col V → ℝ}

/-- The nonroot anchor reserves one incident edge. At other vertices
the strictly decreasing level rules out the reverse of the parent arc. -/
theorem fan_lt_degree {c : Col V} (hc : c ∈ columns G r B) (vr : v ≠ r)
    (on : (offers v c).Nonempty) : fan c v < G.degree v := by
  obtain ⟨leg,sub,_⟩ := mem_columns.mp hc
  obtain ⟨_,_,_,_,parent,⟨level,dec⟩,reserve⟩ := leg
  have adj {u w} (h : (u,w) ∈ c.2) : G.Adj u w := (mem_filter.mp (sub h)).2
  have vacant : ∃ u, G.Adj v u ∧ (u,v) ∉ c.2 := by
    obtain ⟨⟨i,j⟩,h⟩ := on
    obtain ⟨e,eq⟩ := mem_filter.mp h
    change j = v at eq; subst j
    rcases parent _ e with h|h
    · change v = c.1 at h; rw [h] at vr ⊢; exact reserve vr
    · obtain ⟨⟨u,w⟩,edge,eq⟩ := mem_image.mp h
      change u = v at eq; subst u
      exact ⟨w,adj edge,fun rev => (lt_asymm (dec _ edge) (dec _ rev))⟩
  obtain ⟨u,au,no⟩ := vacant
  have le : (offers v c).image Prod.fst ⊂ G.neighborFinset v := by
    constructor
    · intro i hi
      obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hi
      obtain ⟨edge,eq⟩ := mem_filter.mp he
      change b = v at eq; subst b
      exact (G.mem_neighborFinset ..).mpr (adj edge).symm
    · intro h
      obtain ⟨⟨a,b⟩,e,eq⟩ := mem_image.mp (h ((G.mem_neighborFinset ..).mpr au))
      obtain ⟨edge,ev⟩ := mem_filter.mp e
      exact no (by simpa only [show a = u from eq, show b = v from ev] using edge)
  have inj : Set.InjOn Prod.fst (offers v c : Set (V × V)) := by
    intro a ha b hb eq
    exact Prod.ext eq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have h := card_lt_card le
  rw [card_image_of_injOn inj,SimpleGraph.card_neighborFinset_eq_degree] at h
  exact h

theorem pair_priced (feas : Feasible (columns G r B) r B y) {f : Col V}
    (hf : f ∈ active (support (columns G r B) y) v)
    (light : ∑ g ∈ active (support (columns G r B) y) v, y g ≤ 1/2) (sz : fan f v = 2) :
    let S := support (columns G r B) y
    y f/(2-mass y (active S v)) ≤ mean y S (paid S v f) := by
  intro S
  let D := active S v
  let P := offers v f
  obtain ⟨J,R,wins,tg⟩ := column_race feas hf (by linarith) P Subset.rfl
  obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp (show P.card = 2 from sz)
  let A := claim S i
  let B' := claim S j
  let a := mass y (D ∩ (A ∩ B'))
  have ta := tg i (by simp [eq])
  have tb := tg j (by simp [eq])
  have ha : 0 ≤ a := sum_nonneg fun c hc => (R.pos c (R.ds (mem_inter.mp hc).1)).le
  have hd : a ≤ mass y D := R.mono inter_subset_left R.ds
  have m : mass y (A ∪ B') ≤ 2-a := by
    have id : mass y (A ∪ B')+mass y (A ∩ B') = mass y A+mass y B' := sum_union_inter
    have sub : a ≤ mass y (A ∩ B') := R.mono inter_subset_right (Subset.trans inter_subset_left ta.2.1)
    have x : mass y A = 1 := ta.2.2.2
    have z : mass y B' = 1 := tb.2.2.2
    linarith only [id,sub,x,z]
  let W := gate (A ∪ B') f (fun _ => 1)
  have sub := union_subset ta.2.1 tb.2.1
  have mem : f ∈ A ∪ B' := mem_union_left _ ta.2.2.1
  have pos := R.pos _ (R.ds R.fd)
  have first : y f/(2-a) ≤ mean y S W := by
    unfold W
    rw [first_probability y S _ mem sub R.pos]
    exact div_le_div_of_nonneg_left pos.le (sum_pos (fun c hc => R.pos c (sub hc)) ⟨_,mem⟩) m
  have cross := R.large_cross ta tb tb
  rw [show claim S i ∩ claim S j ∩ claim S j = claim S i ∩ claim S j by ext; simp only [mem_inter]; tauto] at cross
  have price := mul_le_mul_of_nonneg_left (twoChildPrice ha hd light) pos.le
  rw [mul_add,← mul_div_assoc (y f) 1,← mul_div_assoc (y f) 1,mul_one] at price
  refine price.trans ((add_le_add first cross).trans ?_)
  unfold earn
  rw [← mean_sum y S R.pos,← mean_add,paid_net]
  apply mean_mono R.pos
  intro l
  have w : W l ≤ max (((winners (claim S) f P l).card:ℝ)-1) 0 := by
    unfold W; rw [first_gate]
    split
    next h =>
      have ci := first_restrict h subset_union_left ta.2.2.1
      have cj := first_restrict h subset_union_right tb.2.2.1
      have inc : P ⊆ winners (claim S) f P l := by
        intro e he
        refine mem_filter.mpr ⟨he,(first_won ..).mpr ?_⟩
        rw [eq] at he
        rcases mem_insert.mp he with rfl|k
        · exact ci
        · rw [mem_singleton.mp k]; exact cj
      have le : (2:ℝ) ≤ (winners (claim S) f P l).card := by
        exact_mod_cast (show 2 ≤ _ from (show P.card = 2 from sz).ge.trans (card_le_card inc))
      exact le_max_of_le_left (by linarith)
    · exact le_max_right ..
  exact (add_le_add_left w _).trans (net_prize S v f P J wins l)

theorem cycle_local (feas : Feasible (columns G r B) r B y) (vr : v ≠ r)
    (cubic : G.degree v = 3) :
    let D := columns G r B; let S := support D y
    localValue D v y + price*(1/2-1/150-mass y (active S v)) ≤ mean y S (surplus S v) := by
  intro D S
  let A := active S v
  let T := A.filter (fun c => fan c v = 2)
  have ts : T ⊆ A := filter_subset _ _
  have pos (c) (hc : c ∈ S) : 0 < y c := (mem_filter.mp hc).2
  have p (c) (hc : c ∈ A) := (pos c (mem_filter.mp hc).1).le
  have nw : 0 ≤ mass y T := sum_nonneg fun c hc => p c (ts hc)
  have wc : mass y T ≤ mass y A := sum_le_sum_of_subset_of_nonneg ts fun c hc _ => p c hc
  have eq (c) (hc : c ∈ A) :
      y c * priceOf (fan c v) = y c/9 + (if fan c v = 2 then y c else 0)*(7/9) := by
    obtain ⟨hs,on⟩ := mem_filter.mp hc
    have h := fan_lt_degree (mem_filter.mp hs).1 vr on
    have lo : 0 < fan c v := card_pos.mpr on
    rcases (show fan c v = 1 ∨ fan c v = 2 by omega) with e|e <;>
      rw [e] <;> norm_num [priceOf,GroupTree.credit] <;> ring
  have s := local_identity (v := v) feas
  rw [sum_congr rfl eq,sum_add_distrib,← sum_div,← sum_mul,← sum_filter] at s
  change localValue D v y + 1/9 = mass y A/9 + mass y T*(7/9) at s
  have val : localValue D v y = 2/3*mass y T+(mass y A+mass y T-1)/9 := by linarith
  rw [val]
  refine ringPrice nw wc (val ▸ local_expected (v := v) feas (base_all feas)) ?_
  intro light
  have m := sum_le_sum (s := T) fun c hc =>
    pair_priced feas (ts hc) light (mem_filter.mp hc).2
  rw [← sum_div,← mean_sum y S pos] at m
  refine m.trans (mean_mono pos fun l => le_trans ?_ (paid_sum S v l))
  exact sum_le_sum_of_subset_of_nonneg ts fun c _ _ => Nat.cast_nonneg _

end
end MWISTMLST.Upgrade.Leaf.PieceLP
