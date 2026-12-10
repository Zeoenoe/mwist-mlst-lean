module

public import MWISTMLST.Upgrade.PieceExpected
public import MWISTMLST.Upgrade.Pieces
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset
noncomputable section
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

private theorem harmStep {a m : ℕ} (ha : a ≤ m) :
    ((m-a : ℕ) : ℝ) ≤ m * (harmonic m - harmonic a) := by
  induction m, ha using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have gap : 0 ≤ harmonic m - harmonic a := by
      by_cases h : m = 0
      · have : a = m := by omega
        simp [this]
      · by_contra! neg
        have := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h) : (0:ℝ)<m) neg
        linarith [Nat.cast_nonneg (α := ℝ) (m-a)]
    have div : ((m:ℝ)+1)*(1/((m:ℝ)+1)) = 1 := by field_simp
    rw [harmonic,Nat.cast_succ,show m+1-a = (m-a)+1 by omega,Nat.cast_succ]
    nlinarith only [ih,gap,div]

def won (C : J → Finset I) (f : I) (j : J) : List I → Bool
  | [] => false
  | i::l => if i ∈ C j then decide (i = f) else won C f j l

def winners (C : J → Finset I) (f : I) (A : Finset J) (l : List I) :=
  A.filter fun j => won C f j l = true

def anyWin (C : J → Finset I) (f : I) (A : Finset J) (l : List I) : ℝ :=
  if (winners C f A l).Nonempty then 1 else 0

private theorem others {C : J → Finset I} {f i : I} (h : i ≠ f) (A : Finset J) :
    (fun l => anyWin C f A (i::l)) = anyWin C f (A.filter fun j => i ∉ C j) := by
  funext l
  have eq : winners C f A (i::l) = winners C f (A.filter fun j => i ∉ C j) l := by
    ext j
    by_cases mem : i ∈ C j <;> simp [winners,won,mem,h,and_assoc]
  simp only [anyWin,eq]

private theorem self {C : J → Finset I} {f : I} {A : Finset J} (ne : A.Nonempty)
    (offered : ∀ j ∈ A, f ∈ C j) : (fun l => anyWin C f A (f::l)) = fun _ => 1 := by
  funext l
  obtain ⟨j,hj⟩ := ne
  exact if_pos ⟨j,mem_filter.mpr ⟨hj,by simp [won,offered j hj]⟩⟩

/-- For each unclaimed child the remaining cover mass is one. Erasing
all children touched by a draw makes the harmonic potential pay for
the probability that the designated piece claims any child. -/
theorem anyWin_le (w : I → ℝ) (C : J → Finset I) (f : I) (S : Finset I) (A : Finset J)
    (pos : ∀ i ∈ S, 0 < w i) (sub : ∀ j ∈ A, C j ⊆ S)
    (unit : ∀ j ∈ A, ∑ i ∈ C j, w i = 1) (offered : ∀ j ∈ A, f ∈ C j) :
    mean w S (anyWin C f A) ≤ w f * harmonic A.card := by
  classical
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    rcases A.eq_empty_or_nonempty with rfl|ne
    · have hz : anyWin C f ∅ = fun _ => 0 := by funext l; simp [anyWin,winners]
      rw [hz,mean_const w S pos]; simp [harmonic]
    obtain ⟨j,hj⟩ := (show ∃ j, j ∈ A from ne)
    have ne : A.Nonempty := ⟨j,hj⟩
    have hf := sub j hj (offered j hj)
    let left := fun i => A.filter fun j => i ∉ C j
    let touched := fun i => (A.filter fun j => i ∈ C j).card
    have splitCard (i) : touched i + (left i).card = A.card :=
      card_filter_add_card_filter_not ..
    have mpos : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ne)
    have amort (i) : (touched i : ℝ)/A.card ≤ harmonic A.card - harmonic (left i).card := by
      apply (div_le_iff₀ mpos).mpr
      have h := splitCard i
      have b := harmStep (a := (left i).card) (m := A.card) (by omega)
      rw [show A.card - (left i).card = touched i by omega,mul_comm] at b
      exact b
    have all : left f = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j jmem; exact (mem_filter.mp jmem).2 (offered j (mem_filter.mp jmem).1)
    have each (i) (hi : i ∈ S) :
        mean w (S.erase i) (fun l => anyWin C f A (i::l)) ≤
          (if i = f then 1 else 0) +
          w f * (harmonic A.card - (touched i : ℝ)/A.card) := by
      have p := mul_le_mul_of_nonneg_left (amort i) (pos f hf).le
      have pr (k) (hk : k ∈ S.erase i) := pos k (mem_of_mem_erase hk)
      by_cases eq : i = f
      · subst i
        rw [self ne offered,mean_const w _ pr,if_pos rfl]
        simp only [all,card_empty,harmonic,sub_zero] at p
        linarith only [p]
      · rw [others eq A,if_neg eq,zero_add]
        have rec' := ih _ (erase_ssubset hi) (left i) pr
          (fun j q k h => mem_erase.mpr ⟨fun e => (mem_filter.mp q).2 (e ▸ h),
            sub j (mem_filter.mp q).1 h⟩)
          (fun j q => unit j (mem_filter.mp q).1) (fun j q => offered j (mem_filter.mp q).1)
        linarith only [rec',p]
    have count : (∑ i ∈ S, w i * (touched i : ℝ)) = A.card := by
      have row (i) : (touched i : ℝ) = ∑ j ∈ A, if i ∈ C j then (1:ℝ) else 0 := by
        simp [touched,sum_boole]
      simp_rw [row,mul_sum,mul_ite,mul_one,mul_zero]
      rw [sum_comm]
      have col (j) (h : j ∈ A) :
          (∑ i ∈ S, if i ∈ C j then w i else 0) = 1 := by
        rw [← sum_filter,show S.filter (fun i => i ∈ C j) = C j from
          Finset.ext (fun i => by simp only [mem_filter]; exact ⟨And.right,fun m => ⟨sub j h m,m⟩⟩)]
        exact unit _ h
      rw [sum_congr rfl col]; simp
    rw [step w ⟨f,hf⟩]
    apply (div_le_iff₀ (sum_pos pos ⟨f,hf⟩)).mpr
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (each i hi) (pos i hi).le).trans ?_
    have split (i : I) : w i * ((if i = f then 1 else 0) +
        w f * (harmonic A.card - (touched i : ℝ)/A.card)) =
        (if i = f then w f else 0) + w i*(w f*harmonic A.card) -
          (w i*(touched i : ℝ))*(w f/(A.card:ℝ)) := by
      by_cases h : i = f <;> simp [h] <;> ring
    rw [sum_congr rfl (fun i _ => split i),sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul,count]
    simp [hf]
    field_simp
    nlinarith only [mpos]

private theorem won_gate (C : J → Finset I) (f : I) (j : J) (l : List I) :
    (if won C f j l = true then (1:ℝ) else 0) = gate (C j) f (fun _ => 1) l := by
  induction l with
  | nil => simp [won,gate]
  | cons i l ih =>
    by_cases h : i ∈ C j
    · by_cases e : i = f
      · subst i; simp [won,gate,h]
      · simp [won,gate,h,e]
    · simpa [won,gate,h] using ih

/-- Expected realized within-piece branching. The winners refer to a single
order even when the covering families of different children overlap. -/
theorem within_lower (w : I → ℝ) (C : J → Finset I) (f : I) (S : Finset I) (A : Finset J)
    (pos : ∀ i ∈ S, 0 < w i) (sub : ∀ j ∈ A, C j ⊆ S)
    (unit : ∀ j ∈ A, ∑ i ∈ C j, w i = 1) (offered : ∀ j ∈ A, f ∈ C j) :
    w f * ((A.card : ℝ) - harmonic A.card) ≤
      mean w S (fun l => (((winners C f A l).card - 1 : ℕ) : ℝ)) := by
  classical
  let count := fun l => ((winners C f A l).card : ℝ)
  let surplus := fun l => (((winners C f A l).card-1 : ℕ) : ℝ)
  have repr : count = fun l => ∑ j ∈ A, gate (C j) f (fun _ => 1) l := by
    funext l
    simp_rw [← won_gate]
    simp [count,winners,sum_boole]
  have expected : mean w S count = A.card * w f := by
    rw [repr,mean_sum w S pos]
    have p (j) (hj : j ∈ A) := first_probability w S (C j) (offered j hj) (sub j hj) pos
    rw [sum_congr rfl (fun j hj => (p j hj).trans (by rw [unit j hj,div_one]))]
    simp
  have decomp : count = fun l => surplus l + anyWin C f A l := by
    funext l
    by_cases h : (winners C f A l).Nonempty
    · have hp := card_pos.mpr h
      simp only [count,surplus,anyWin,ite_eq_left h]
      exact_mod_cast (show (winners C f A l).card = (winners C f A l).card-1+1 by omega)
    · have eq := not_nonempty_iff_eq_empty.mp h
      simp [count,surplus,anyWin,eq]
  rw [decomp,mean_add] at expected
  have bound := anyWin_le w C f S A pos sub unit offered
  change _ ≤ mean w S surplus
  linarith only [expected,bound]

/-- Apply the harmonic estimate to a positive column of the graph LP; for
arity at least 16 this pays the manuscript's full large-arity price. -/
theorem column_large {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {B : ℕ} {r v : V} {y : PieceLP.Col V → ℝ}
    (feas : PieceLP.Feasible (PieceLP.columns G r B) r B y) {f : PieceLP.Col V}
    (hf : f ∈ PieceLP.support (PieceLP.columns G r B) y) (hk : 16 ≤ PieceLP.fan f v) :
    let S := PieceLP.support (PieceLP.columns G r B) y
    let C := fun e : V × V => PieceLP.covers S e.1
    let A := f.2.filter fun e => e.2 = v
    y f * (7*((A.card : ℝ)-1)/9 + 2/3 + (A.card : ℝ)/1800) ≤
      mean y S (fun l => (((winners C f A l).card-1 : ℕ) : ℝ)) := by
  classical
  intro S C A
  have actual (e) (he : e ∈ A) : e.1 ∈ PieceLP.tails f :=
    mem_image_of_mem _ (mem_filter.mp he).1
  have leg := (PieceLP.mem_columns.mp (mem_filter.mp hf).1).1
  refine (mul_le_mul_of_nonneg_left (largeArity A.card hk) (mem_filter.mp hf).2.le).trans ?_
  exact within_lower y C f S A (fun i hi => (mem_filter.mp hi).2)
    (fun _ _ => filter_subset _ _)
    (fun e he => PieceLP.cover_mass feas (fun h => leg.2.1 (h ▸ actual e he)))
    (fun e he => mem_filter.mpr ⟨hf,actual e he⟩)

end
end MWISTMLST.Upgrade.Leaf.PieceRace
