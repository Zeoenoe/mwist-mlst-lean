module

public import MWISTMLST.Upgrade.MixedScore
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem hand {T : Finset (Sym2 V)} (ht : T ∈ trees G) :
    ∑ v, degree T v = 2*T.card := by
  classical
  obtain ⟨H, _, _, rfl⟩ := mem_trees.mp ht
  simp_rw [degree_edges]
  exact H.sum_degrees_eq_twice_card_edges


def increment (rule : CenterRule) (k : ℕ) : ℝ :=
  match rule with
  | .harmonicFan => if k = 0 then 1/9 else -4/9
  | .minusOne => 2*((k:ℝ)-1)/9

private theorem center_comparison {D : Finset (Col V)} {r v : V} {B k : ℕ} {y : Col V → ℝ}
    (feas : Feasible D r B y) (rule : CenterRule) (C : Finset V)
    (exactK : total D y (fun c => fan c v) = k)
    (one : ((k-1:ℕ):ℝ) ≤ total D y (fun c => credit 1 (fan c v)))
    (many : rule = .minusOne → v ∈ C → 1 ≤ k) :
    2/3*((k-1:ℕ):ℝ) + ((k:ℝ)-1)/9 + (if v ∈ C then increment rule k else 0)
      ≤ modified rule C D v y := by
  unfold modified
  by_cases h : v ∈ C
  · rw [if_pos h,if_pos h]
    cases rule with
    | minusOne =>
      simp only [increment,exactK,Nat.cast_sub (many rfl h),Nat.cast_one]
      linarith
    | harmonicFan =>
      have p := sum_le_sum (s := D) fun c hc =>
        mul_le_mul_of_nonneg_left (harmonic_price (fan c v)) (feas.pos c hc)
      have e : 11/9*total D y (fun c => credit 1 (fan c v)) -
          4/9*total D y (fun c => fan c v) ≤
          total D y (fun c => (fan c v:ℝ)-harmonic (fan c v)) := by
        apply le_trans _ p
        unfold total
        rw [mul_sum,mul_sum,← sum_sub_distrib]
        exact le_of_eq (sum_congr rfl fun c _ => by ring)
      rw [exactK] at e
      simp only [increment]
      by_cases hz : k = 0
      · subst k; norm_num at e one ⊢; linarith
      · rw [if_neg hz]
        rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at one ⊢
        linarith
  · have pos : 0 ≤ total D y (fun c => credit 2 (fan c v)) :=
      sum_nonneg fun c hc => mul_nonneg (feas.pos c hc) (Nat.cast_nonneg _)
    rw [if_neg h,if_neg h,localValue,exactK]
    linarith

/-- Both center objectives are compared on the very same grouped
decomposition; all excess over the ordinary baseline is explicit. -/
theorem mixed_moments {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (hn : 2 ≤ Fintype.card V) {r : V} (hr : 2 ≤ degree T r) {B : ℕ} (hB : 0 < B)
    (rule : CenterRule) (C : Finset V) (many : rule = .minusOne → ∀ v ∈ C, 2 ≤ degree T v) :
    ∃ y, Feasible (columns G r B) r B y ∧
      (∀ v, let k := degree T v - if v = r then 0 else 1
            total (columns G r B) y (fun c => fan c v) = k ∧
            ((k-1:ℕ):ℝ) ≤ total (columns G r B) y (fun c => credit 1 (fan c v))) ∧
      (2/3 : ℝ)*(leaves T).card + 2/9 - 2*(T.card : ℝ)/B +
        ∑ v ∈ C, increment rule (degree T v - if v = r then 0 else 1)
        ≤ mixed G r B rule C y := by
  classical
  obtain ⟨M,_,feas,budget,_,localBd⟩ := comparisonCover ht r hB
  let y : Col V → ℝ := fun c => M.count c
  let D := columns G r B
  let k := fun v => degree T v - (if v = r then 0 else 1)
  have hk (v) : k v + 1 = degree T v + (if v = r then 1 else 0) := by
    have hp := tree_degree_pos ht hn v
    by_cases h : v = r <;> simp [k,h] <;> omega
  have h1 (v) : k v - 1 = degree T v - 2 + (if v = r then 1 else 0) := by
    by_cases h : v = r
    · subst v; simp [k]; omega
    · simp [k,h]; omega
  have K := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hk v)
  have J := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => h1 v)
  simp [sum_add_distrib,hand ht] at K J
  have card := tree_card ht
  have lc := leaf_count_eq_two_add_sum_excess ht hn
  have K' : (∑ v, k v) = T.card := by omega
  have J' : (∑ v, (k v - 1)) + 1 = (leaves T).card := by omega

  have zero (v) : (k v:ℝ) ≤ total D y (fun c => fan c v) := by
    simpa [GroupTree.credit,k] using localBd v 0
  have all : (∑ v, total D y (fun c => fan c v)) = ∑ v, (k v:ℝ) := by
    rw [total_fan feas,← Nat.cast_sum,K',tree_card ht]
  have exactK (v) : total D y (fun c => fan c v) = k v := by
    have z := sum_le_sum (s := univ.erase v) fun u _ => zero u
    rw [← sum_erase_add _ _ (mem_univ v),← sum_erase_add _ (fun u => (k u : ℝ)) (mem_univ v)] at all
    exact le_antisymm (by linarith only [all,z]) (zero v)
  have group := sum_le_sum (s := univ) fun v _ =>
    center_comparison feas rule C (exactK v) (localBd v 1) (by
      intro h hv; have := many h v hv; unfold k; split <;> omega)
  have cost : total D y (away r) ≤ (T.card : ℝ)/B := by
    apply (le_div_iff₀ (by exact_mod_cast hB : (0:ℝ) < B)).mpr
    rwa [mul_comm]
  have nc : (Fintype.card V : ℝ) = T.card + 1 := by
    exact_mod_cast (show Fintype.card V = T.card+1 by omega)

  have first : (∑ v, ((k v - 1:ℕ):ℝ)) + 1 = (leaves T).card := by exact_mod_cast J'
  have second : ∑ v, (k v:ℝ) = T.card := by exact_mod_cast K'
  rw [sum_add_distrib,← sum_filter] at group
  have filter : univ.filter (fun v => v ∈ C) = C := by ext; simp
  rw [filter,sum_add_distrib,← mul_sum,← sum_div,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,mul_one] at group
  refine ⟨y,feas,fun v => ⟨exactK v,localBd v 1⟩,?_⟩
  change _ + (∑ v ∈ C, increment rule (k v)) ≤
    1 - 2 * total D y (away r) + ∑ v, modified rule C D v y
  rw [show 2*(T.card:ℝ)/B = 2*((T.card:ℝ)/B) by ring]
  linarith only [group,first,second,cost,nc]

theorem mixed_comparison {T : Finset (Sym2 V)} (ht : T ∈ trees G)
    (hn : 2 ≤ Fintype.card V) {r : V} (hr : 2 ≤ degree T r) {B : ℕ} (hB : 0 < B)
    (rule : CenterRule) (C : Finset V) (many : rule = .minusOne → ∀ v ∈ C, 2 ≤ degree T v) :
    ∃ y, Feasible (columns G r B) r B y ∧
      (2/3 : ℝ)*(leaves T).card + 2/9 - 2*(T.card : ℝ)/B +
        ∑ v ∈ C, increment rule (degree T v - if v = r then 0 else 1)
        ≤ mixed G r B rule C y := by
  obtain ⟨y,fy,_,bound⟩ := mixed_moments ht hn hr hB rule C many
  exact ⟨y,fy,bound⟩

end
end MWISTMLST.Upgrade.Leaf.PieceLP
