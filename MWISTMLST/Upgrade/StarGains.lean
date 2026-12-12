module

public import MWISTMLST.Upgrade.RootRuns
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {F : Finset (Finset (Sym2 V))} {T : Finset (Sym2 V)} {C : Finset V}

def slack (G : SimpleGraph V) := eps*optLeaf G + 10*((Fintype.card V:ℝ)/budget)
def value (F : Finset (Finset (Sym2 V))) : ℝ := (F.sup countLeaves:ℕ)

private theorem charges {M : ℕ} {d : ℝ}
    (bad : value F < (2/3+eps)*(optLeaf G:ℝ))
    (tree : T ∈ trees G)
    (loss : optLeaf G ≤ (leaves T).card + M)
    (bound : 2/3 * ((leaves T).card:ℝ) + 2/9 - 2*(T.card:ℝ)/budget + d ≤ value F) :
    d - 2/3*M ≤ slack G := by
  have h : (optLeaf G:ℝ) ≤ (leaves T).card + (M:ℝ) := by exact_mod_cast loss
  have t : (T.card:ℝ) ≤ Fintype.card V := by exact_mod_cast (tree_card tree).le.trans (Nat.sub_le ..)
  have p := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
  unfold slack
  unfold budget at *
  linarith only [h,t,p,bound,bad]

theorem star_bound (a : Runs G cap (.centers .harmonicFan C)) (ha : a.checked)
    (inc : a.family ⊆ F) (hn : 2 ≤ Fintype.card V) (hk : 2 < optLeaf G)
    (bad : value F < (2/3+eps)*(optLeaf G:ℝ))
    (ht : T ∈ trees G) (opt : (leaves T).card = optLeaf G)
    (internal : ((C \ leaves T).card:ℝ) ≤ 1800 * slack G) :
    5*(C.card:ℝ) ≤ 45045 * slack G := by
  obtain ⟨r,hr⟩ := branch_root ht hn (by rwa [opt])
  obtain ⟨q,fq,hq⟩ := mixed_comparison ht hn (show 2 ≤ degree T r by omega)
    (by decide : 0 < cap) .harmonicFan C (by simp)
  have h := hq.trans (a.dominates ha inc r fq)
  rw [cap_eq] at h
  have pay := charges (M := 0) bad ht (by omega) h
  let k := fun v => degree T v - (if v = r then 0 else 1)
  have eq (v : V) : increment .harmonicFan (k v) =
      1/9 - (if v ∉ leaves T then (5:ℝ)/9 else 0) := by
    have hp := tree_degree_pos ht hn v
    have z : k v = 0 ↔ degree T v = 1 := by unfold k; split <;> grind
    by_cases e : degree T v = 1 <;> norm_num [increment,z,leaves,e]
  change (∑ v ∈ C, increment .harmonicFan (k v)) - 2/3*(↑(0:ℕ):ℝ) ≤ slack G at pay
  simp_rw [eq] at pay
  have filter : C.filter (fun v => v ∉ leaves T) = C \ leaves T := by ext; simp
  rw [sum_sub_distrib,← sum_filter,filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_zero] at pay
  linarith only [pay,internal]

/-- Large assigned stars are lifted to the graph before the comparison.
No distributional assumption is made on the new comparison tree. -/
theorem neighbor_bound (X : Finset V) (k : V → ℕ)
    (centers : C = X.filter (fun v => 6 ≤ k v))
    (a : Runs G cap (.centers .minusOne C)) (ha : a.checked) (inc : a.family ⊆ F)
    (hn : 2 ≤ Fintype.card V) (bad : value F < (2/3+eps)*(optLeaf G:ℝ))
    (ht : T ∈ trees G) (opt : (leaves T).card = optLeaf G)
    (A : SimpleGraph V) (sub : A ≤ G)
    (shape : ∀ {u v}, A.Adj u v → (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C))
    (one : ∀ u ∉ C, (A.neighborSet u).Subsingleton)
    (arms : ∀ u ∈ C, k u ≤ degree (edges A) u) :
    (∑ v ∈ X, (k v:ℝ)) ≤ 5*(X.card:ℝ) + 9*slack G/2 := by
  have ex : (∑ v ∈ C, ((k v:ℝ)-5)) ≤ 9*slack G/2 := by
    rcases C.eq_empty_or_nonempty with empty|ne
    · rw [empty,sum_empty]; unfold slack eps budget; positivity
    obtain ⟨R,hR,subR,_,cost⟩ := forceDisjointStars ht A sub C ne shape one
    have deg (v) (hv : v ∈ C) : k v ≤ degree R v :=
      (arms v hv).trans (card_le_card (filter_subset_filter _ subR))
    have big (v) (hv : v ∈ C) : 6 ≤ k v := (mem_filter.mp (centers ▸ hv : v ∈ X.filter _)).2
    have many (v) (hv : v ∈ C) : 2 ≤ degree R v := le_trans (by decide : 2 ≤ 6)
      ((big v hv).trans (deg v hv))
    obtain ⟨r,hr⟩ := ne
    obtain ⟨q,fq,hq⟩ := mixed_comparison hR hn (many r hr)
      (by decide : 0 < cap) .minusOne C (fun _ => many)
    have h := hq.trans (a.dominates ha inc r fq)
    rw [cap_eq] at h
    have loss : optLeaf G ≤ (leaves R).card + C.card := by
      rw [← opt]
      exact cost.trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)
    have pay := charges bad hR loss h
    have incv (v) (hv : v ∈ C) :
        2/9*((k v:ℝ)-5) + 2/3 ≤ increment .minusOne (degree R v - if v = r then 0 else 1) := by
      have dv : (k v:ℝ) ≤ (degree R v - (if v = r then 0 else 1):ℕ) + (1:ℝ) := by
        have := deg v hv
        exact_mod_cast (show k v ≤ (degree R v - (if v = r then 0 else 1):ℕ)+1 by split <;> omega)
      unfold increment; linarith
    have s := sum_le_sum (s := C) incv
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at s
    linarith only [s,pay]
  have aux := sum_le_sum (s := X) (fun v _ =>
    show (k v:ℝ) ≤ 5 + (if 6 ≤ k v then (k v:ℝ)-5 else 0) by
      split
      · linarith
      · have h : k v ≤ 5 := by omega
        simpa using (show (k v:ℝ) ≤ 5 by exact_mod_cast h))
  rw [sum_add_distrib,← sum_filter,← centers,sum_const,nsmul_eq_mul] at aux
  linarith only [ex,aux]

end
end MWISTMLST.Upgrade.Leaf.PieceLP
