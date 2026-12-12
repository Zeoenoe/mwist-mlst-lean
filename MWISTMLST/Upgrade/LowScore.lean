module

public import MWISTMLST.Upgrade.FullScore
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def coreScore (G : SimpleGraph V) (r : V) (B : ℕ) (y : Col V → ℝ) :=
  1 - 2 * total (columns G r B) y (away r) +
    ∑ v ∈ coreSet G, localValue (columns G r B) v y

theorem core_expected {r : V} {B : ℕ} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) (base : BaseCases (columns G r B) y) :
    let S := support (columns G r B) y
    coreScore G r B y ≤ mean y S (realizedScore r S) := by
  classical
  let D := columns G r B
  intro S
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  let Z := fun l => ∑ v ∈ ({r}ᶜ : Finset V), mark S v l
  have mz : mean y S Z ≤ total D y (away r) := mark_total feas
  have eq : realizedScore r S = fun l => (1+∑ v, surplus S v l)+(-2)*Z l := by
    funext l; unfold realizedScore Z; ring
  rw [eq,mean_add,mean_add,mean_const y S pos,mean_sum y S pos,mean_scale]
  have localSum : ∑ v ∈ coreSet G, localValue D v y ≤ ∑ v, mean y S (surplus S v) := by
    refine (sum_le_sum (s := coreSet G) (fun v _ => local_expected (v := v) feas base)).trans ?_
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro v _ _
    rw [← mean_const y S pos 0]
    exact mean_mono pos (fun l => Nat.cast_nonneg _)
  change 1-2*total D y (away r) + (∑ v ∈ coreSet G, localValue D v y) ≤ _
  linarith only [localSum,mz]

theorem core_tree {r : V} {B : ℕ} {y : Col V → ℝ} (conn : G.Connected)
    (hn : 2 ≤ Fintype.card V)
    (feas : Feasible (columns G r B) r B y) (base : BaseCases (columns G r B) y) :
    ∃ T ∈ trees G, coreScore G r B y ≤ (leaves T).card := by
  classical
  let D := columns G r B
  let S := support D y
  obtain ⟨T,ht,hpay⟩ := repair_payoff conn hn feas (realizedScore r S) (fun _ => le_rfl)
  exact ⟨T,ht,(core_expected feas base).trans hpay⟩

/-- Drop low graph degrees from the LP objective. The comparator gains
one ninth per low leaf and still earns the full branch-excess bonus. -/
theorem core_comparison {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (hn : 2 ≤ Fintype.card V) {r : V} (hr : 3 ≤ degree T r) {B : ℕ} (hB : 0 < B) :
    ∃ y, Feasible (columns G r B) r B y ∧
      (2/3 : ℝ)*(leaves T).card + 2/9 + (branchExcess T : ℝ)/1800 +
        ((lowLeaves G T).card : ℝ)/9 - 2*(T.card : ℝ)/B ≤ coreScore G r B y := by
  classical
  obtain ⟨M,_,feas,cost,_,bounds⟩ := comparisonCover ht r hB
  let y : Col V → ℝ := fun c => M.count c
  let D := columns G r B
  let k := fun v => degree T v - (if v = r then 0 else 1)
  have localBd (v : V) :
      2/3*(((degree T v - 2:ℕ):ℝ)+(if v = r then 1 else 0)) +
      ((k v:ℝ) - 1)/9 + ((degree T v - 3:ℕ):ℝ)/1800 +
      (if v ∈ lowLeaves G T then (1:ℝ) else 0)/9 ≤
      if v ∈ coreSet G then localValue D v y else 0 := by
    have hpos := tree_degree_pos ht hn v
    have hdeg : degree T v ≤ degree (edges G) v :=
      card_le_card (filter_subset_filter _ (tree_subset ht))
    by_cases core : v ∈ coreSet G
    · have low : v ∉ lowLeaves G T := fun h => (mem_sdiff.mp h).2 core
      rw [if_pos core,if_neg low]
      have hk : k v - 1 = degree T v - 2 + (if v = r then 1 else 0) := by
        by_cases e : v = r <;> simp [k,e] <;> omega
      have h1 : ((degree T v - 2:ℕ):ℝ)+(if v = r then 1 else 0) ≤
          total D y (fun c => credit 1 (fan c v)) := by
        have h := bounds v 1
        change ((k v-1:ℕ):ℝ) ≤ _ at h
        rw [hk] at h
        push_cast at h
        simpa [apply_ite] using h
      have h2 : ((degree T v - 3:ℕ):ℝ) ≤ total D y (fun c => credit 2 (fan c v)) :=
        le_trans (Nat.cast_le.mpr (show degree T v - 3 ≤ k v - 2 by
          unfold k; split <;> omega)) (bounds v 2)
      have h0 : (k v:ℝ) ≤ total D y (fun c => fan c v) := by
        simpa [GroupTree.credit,k] using bounds v 0
      unfold localValue
      linarith only [h1,h2,h0]
    · have small : degree T v ≤ 2 := by simp [coreSet] at core; omega
      have nr : v ≠ r := by rintro rfl; omega
      rcases (show degree T v = 1 ∨ degree T v = 2 by omega) with e|e <;>
        norm_num [lowLeaves,leaves,k,nr,core,e]
  have sum := sum_le_sum (s := univ) (fun v _ => localBd v)
  have lc := leaf_count_eq_two_add_sum_excess ht hn
  have excess : (leaves T).card = (2:ℝ) + ∑ v, ((degree T v - 2:ℕ):ℝ) := by exact_mod_cast lc
  have br : ((branchExcess T):ℝ) = ∑ v, ((degree T v - 3:ℕ):ℝ) := by
    simp [branchExcess]
  have hand : ∑ v, degree T v = 2*T.card := by
    obtain ⟨H, _, _, rfl⟩ := mem_trees.mp ht
    simp_rw [degree_edges]; exact H.sum_degrees_eq_twice_card_edges
  have point (v) : k v + 1 = degree T v + (if v = r then 1 else 0) := by
    have hp := tree_degree_pos ht hn v
    by_cases h : v = r <;> simp [k,h] <;> omega
  have hs := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => point v)
  simp [sum_add_distrib,hand] at hs
  have card := tree_card ht
  have countK : (∑ v, (k v:ℝ)) + 1 = Fintype.card V := by
    exact_mod_cast (show (∑ v, k v)+1 = Fintype.card V by omega)
  have pay : total D y (away r) ≤ (T.card : ℝ)/B := by
    apply (le_div_iff₀ (by exact_mod_cast hB : (0:ℝ) < B)).mpr
    rwa [mul_comm]
  rw [← sum_filter] at sum
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_one,sum_boole] at sum
  have singleton : (univ : Finset V).filter (fun v => v = r) = {r} := by ext; simp
  simp [singleton] at sum
  refine ⟨y,feas,?_⟩
  change _ ≤ 1-2*total D y (away r) + ∑ v ∈ coreSet G, localValue D v y
  rw [show 2*(T.card : ℝ)/B = 2*((T.card : ℝ)/B) by ring]
  linarith only [sum,excess,br,countK,pay]

/-- Every optimal tree with more than two leaves has a branch root. -/
theorem branch_root {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (hn : 2 ≤ Fintype.card V) (hk : 2 < (leaves T).card) :
    ∃ r, 3 ≤ degree T r := by
  by_contra! small
  have h := leaf_count_eq_two_add_sum_excess ht hn
  have zero := sum_eq_zero (s := (univ : Finset V))
    (f := fun v => degree T v - 2) (fun v _ => Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ (small v)))
  rw [zero] at h
  omega

/-- One LP suffices for both losses: a low leaf gains 1/9 while the
branch-excess term is unchanged, since all branches lie in the core. -/
theorem core_gain {T : Finset (Sym2 V)} (ht : T ∈ trees G) (conn : G.Connected)
    (hn : 2 ≤ Fintype.card V) (hk : 2 < (leaves T).card) {B : ℕ} (hB : 0 < B)
    (casesOnOpt : ∀ r y, Feasible (columns G r B) r B y →
      (∀ q, Feasible (columns G r B) r B q → coreScore G r B q ≤ coreScore G r B y) →
      BaseCases (columns G r B) y) :
    ∃ r y, Feasible (columns G r B) r B y ∧
      (∀ q, Feasible (columns G r B) r B q → coreScore G r B q ≤ coreScore G r B y) ∧
      ∃ U ∈ trees G, (2/3 : ℝ)*(leaves T).card + 2/9 + (branchExcess T : ℝ)/1800 +
        ((lowLeaves G T).card : ℝ)/9 - 2*(T.card : ℝ)/B ≤ coreScore G r B y ∧
        coreScore G r B y ≤ (leaves U).card := by
  obtain ⟨r,hr⟩ := branch_root ht hn hk
  obtain ⟨q,fq,bound⟩ := core_comparison ht hn hr hB
  obtain ⟨y,fy,best⟩ := exists_piece_max fq (coreScore G r B)
    (by unfold coreScore localValue total; fun_prop)
    (by intro y p h; unfold coreScore localValue; simp_rw [h])
  obtain ⟨U,hu,leaf⟩ := core_tree conn hn fy (casesOnOpt r y fy best)
  exact ⟨r,y,fy,best,U,hu,bound.trans (best q fq),leaf⟩

/-- Derive the low-leaf, branch and degree-two budgets on a common tree.
Only the comparison with the reduction candidate is used for degree two. -/
theorem structural_losses {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (hn : 2 ≤ Fintype.card V) (opt : (leaves T).card = optLeaf G) {L : ℝ}
    (bad : L < (2/3+eps)*(optLeaf G:ℝ))
    (coreBound : ((coreSet G).card : ℝ) + 4 ≤ 3*L)
    (gain : (2/3 : ℝ)*(leaves T).card + 2/9 + (branchExcess T : ℝ)/1800 +
        ((lowLeaves G T).card : ℝ)/9 - 2*(T.card : ℝ)/budget ≤ L) :
    let ξ := eps*optLeaf G + 10*((Fintype.card V:ℝ)/budget)
    ((lowLeaves G T).card : ℝ) ≤ 9*ξ ∧ (branchExcess T:ℝ) ≤ 1800*ξ ∧
      ((coreTwos G T).card : ℝ)+(lowLeaves G T).card ≤ 1821*ξ := by
  intro ξ
  have h := core_identity ht hn
  have heq : (2:ℝ)*(leaves T).card + (coreTwos G T).card =
      (coreSet G).card + 2 + (lowLeaves G T).card + (branchExcess T:ℝ) := by exact_mod_cast h
  have size : (T.card:ℝ) ≤ Fintype.card V := by exact_mod_cast (tree_card ht).le.trans (Nat.sub_le ..)
  rw [opt] at heq gain
  have pos := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
  have lp := Nat.cast_nonneg (α := ℝ) (lowLeaves G T).card
  have jp := Nat.cast_nonneg (α := ℝ) (branchExcess T)
  dsimp only [ξ,eps,budget] at *
  constructor
  · linarith only [bad,gain,size,pos,jp]
  constructor
  · linarith only [bad,gain,size,pos,lp]
  · linarith only [bad,gain,size,pos,lp,coreBound,heq]

end
end MWISTMLST.Upgrade.Leaf.PieceLP
