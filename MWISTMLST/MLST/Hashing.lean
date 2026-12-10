module

public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Appendix A.3. A deterministic family of perfect hash functions -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

private def multiples (p m : ℕ) : Finset (ZMod p) :=
  (Icc 1 ((p-1)/m)).image (fun j => ((m*j : ℕ) : ZMod p))

private lemma positive_difference {p m : ℕ} [Fact p.Prime] (u v : ZMod p)
    (hm : 0 < m) (hlt : v.val < u.val) (he : u.val % m = v.val % m) :
    u-v ∈ multiples p m := by
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hlt.le).mp he.symm
  apply mem_image.mpr
  refine ⟨j, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · by_contra! h
    have : j = 0 := by omega
    simp [this] at hj
    omega
  · apply (Nat.le_div_iff_mul_le hm).2
    rw [Nat.mul_comm, ← hj]
    have := u.val_lt
    omega
  · rw [← hj, Nat.cast_sub hlt.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private def badPair {p : ℕ} [NeZero p] (m : ℕ) (x y : ZMod p) : Finset (ZMod p) :=
  (univ.erase 0).filter (fun a => (a*x).val % m = (a*y).val % m)

private theorem pair_bound {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m)
    {x y : ZMod p} (hne : x ≠ y) : (badPair m x y).card ≤ 2 * ((p-1)/m) := by
  classical
  let M := multiples p m
  have hinj : Function.Injective (fun a : ZMod p => a * (x-y)) :=
    fun _ _ h => mul_right_cancel₀ (sub_ne_zero.mpr hne) h
  have hsub : (badPair m x y).image (fun a => a*(x-y)) ⊆ M ∪ M.image Neg.neg := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have ha' := (mem_erase.mp ha).1
    have hxy : (a*x).val ≠ (a*y).val := by
      intro h
      have h' := congrArg (fun n : ℕ => (n : ZMod p)) h
      simp only [ZMod.natCast_zmod_val] at h'
      exact hne (mul_left_cancel₀ ha' h')
    rw [mul_sub]
    rcases lt_or_gt_of_ne hxy with h | h
    · apply mem_union_right
      exact mem_image.mpr ⟨a*y-a*x, positive_difference _ _ hm h he.symm, by abel⟩
    · exact mem_union_left _ (positive_difference _ _ hm h he)
  have hc : M.card ≤ (p-1)/m := by
    exact card_image_le.trans (by simp)
  calc
    _ = ((badPair m x y).image (fun a => a*(x-y))).card := (card_image_of_injective _ hinj).symm
    _ ≤ _ := card_le_card hsub
    _ ≤ M.card + (M.image Neg.neg).card := card_union_le .. 
    _ ≤ _ := by have := card_image_le (s := M) (f := Neg.neg); omega

private theorem good_multiplier {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (S : Finset (ZMod p)) (hS : S.card ≤ k) :
    ∃ a : ZMod p, a ≠ 0 ∧ Set.InjOn (fun x : ZMod p => (a*x).val % (2*k^2)) S := by
  classical
  let m := 2*k^2
  let d := (p-1)/m
  let bad := S.biUnion (fun x => (S.erase x).biUnion (fun y => badPair m x y))
  have hm : 0 < m := by dsimp [m]; positivity
  have hsum : bad.card ≤ S.card * (S.card - 1) * (2*d) := by
    calc
      _ ≤ ∑ x ∈ S, ((S.erase x).biUnion (fun y => badPair m x y)).card := card_biUnion_le
      _ ≤ ∑ _x ∈ S, (S.card - 1) * (2*d) := by
        apply sum_le_sum
        intro x hx
        calc
          _ ≤ ∑ y ∈ S.erase x, (badPair m x y).card := card_biUnion_le
          _ ≤ ∑ _y ∈ S.erase x, 2*d :=
            sum_le_sum (fun _ hy => pair_bound hm (mem_erase.mp hy).1.symm)
          _ = _ := by simp [card_erase_of_mem hx]
      _ = _ := by simp [Nat.mul_assoc]
  have hp := (Fact.out : Nat.Prime p).two_le
  have hlt : S.card * (S.card-1) < k^2 := by
    have hs : S.card-1 < k := by omega
    calc
      _ ≤ k * (S.card-1) := Nat.mul_le_mul_right _ hS
      _ < k * k := Nat.mul_lt_mul_of_pos_left hs hk
      _ = _ := (sq k).symm
  have hn : bad.card < p-1 := by
    by_cases hz : d = 0
    · simp only [hz, Nat.mul_zero] at hsum
      omega
    · have hmul := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < 2*d)
      have hd : d*m ≤ p-1 := Nat.div_mul_le_self .. 
      dsimp [m] at hd
      nlinarith
  obtain ⟨a,ha,hgood⟩ := exists_mem_notMem_of_card_lt_card (s := bad)
    (t := (univ : Finset (ZMod p)).erase 0) (by simpa [ZMod.card] using hn)
  refine ⟨a, (mem_erase.mp ha).1, ?_⟩
  intro x hx y hy he
  by_contra hxy
  apply hgood
  exact mem_biUnion.mpr ⟨x, hx, mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨Ne.symm hxy,hy⟩,
    mem_filter.mpr ⟨ha,he⟩⟩⟩

/-- Appendix A.3, FKS. There are at most twice as many colorings as vertices,
and each k-set is injectively colored with at most 2k² colors. -/
theorem fks_colorings (V : Type*) [Fintype V] {k : ℕ} (hk : 0 < k)
    (hn : 0 < Fintype.card V) :
    ∃ colors : Finset (V → Fin (2*k^2)), colors.card ≤ 2*Fintype.card V ∧
      ∀ S : Finset V, S.card ≤ k → ∃ c ∈ colors, Set.InjOn c S := by
  classical
  obtain ⟨p,hp,hnp,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (Fintype.card V) hn.ne'
  let : Fact p.Prime := ⟨hp⟩
  let emb : V → ZMod p := fun v => (((Fintype.equivFin V v).val : ℕ) : ZMod p)
  have hval (v : V) : (emb v).val = (Fintype.equivFin V v).val := by
    exact ZMod.val_natCast_of_lt ((Fintype.equivFin V v).isLt.trans hnp)
  have hinj : Function.Injective emb := by
    intro x y h
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    simpa only [hval] using congrArg ZMod.val h
  let color : ZMod p → V → Fin (2*k^2) :=
    fun a x => ⟨(a*emb x).val % (2*k^2), Nat.mod_lt _ (by positivity)⟩
  refine ⟨((univ : Finset (ZMod p)).erase 0).image color, card_image_le.trans ?_, ?_⟩
  · simp [ZMod.card]; omega
  · intro S hS
    obtain ⟨a,ha,h⟩ := good_multiplier hk (S.image emb) (card_image_le.trans hS)
    refine ⟨color a, mem_image.mpr ⟨a, by simp [ha], rfl⟩, ?_⟩
    exact fun x hx y hy he => hinj (h (mem_image_of_mem emb hx) (mem_image_of_mem emb hy)
      (congrArg Fin.val he))

end
end MWISTMLST.MLST
