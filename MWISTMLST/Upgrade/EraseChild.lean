module

public import MWISTMLST.Upgrade.JointScore
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceRace
open Finset
noncomputable section
variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def singleWin (C : J → Finset I) (f : I) (A : Finset J) (l : List I) : ℝ :=
  if (winners C f A l).card = 1 then 1 else 0

/-- Before reaching one remaining child, drawing f cannot produce a
singleton. At the first singleton, its full covering mass is still one. -/
theorem singleWin_le (w : I → ℝ) (C : J → Finset I) (f : I) (S : Finset I) (A : Finset J)
    (pos : ∀ i ∈ S, 0 < w i) (hf : f ∈ S)
    (sub : ∀ j ∈ A, C j ⊆ S) (unit : ∀ j ∈ A, ∑ i ∈ C j, w i = 1)
    (offered : ∀ j ∈ A, f ∈ C j) : mean w S (singleWin C f A) ≤ w f := by
  classical
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases one : A.card = 1
    · obtain ⟨j,rfl⟩ := card_eq_one.mp one
      have eq : singleWin C f {j} = gate (C j) f (fun _ => 1) := by
        funext l
        rw [first_gate]
        by_cases h : won C f j l = true
        · have eq : winners C f {j} l = {j} := by
            ext u; by_cases e : u = j <;> simp [winners,e,h]
          simp [singleWin,eq,(first_won ..).mp h]
        · have h' := mt (first_won C f j l).mpr h
          have eq : winners C f {j} l = ∅ := by
            ext u; by_cases e : u = j <;> simp [winners,e,h]
          simp [singleWin,eq,h']
      have hj : j ∈ ({j} : Finset J) := mem_singleton_self _
      rw [eq,first_probability _ _ _ (offered j hj) (sub j hj) pos,unit j hj,div_one]
    have ne : S.Nonempty := ⟨f,hf⟩
    rw [step w ne]; apply (div_le_iff₀ (sum_pos pos ne)).mpr
    rw [mul_comm (w f),sum_mul]
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (pos _ hi).le
    have pr (k) (hk : k ∈ S.erase i) := pos k (mem_of_mem_erase hk)
    by_cases eq : i = f
    · subst i
      have zero : (fun l => singleWin C f A (f::l)) = fun _ => 0 := by
        funext l
        have eq : winners C f A (f::l) = A :=
          filter_true_of_mem (fun j hj => by simp [won,offered j hj])
        simp [singleWin,eq,one]
      rw [zero,mean_const w _ pr]; exact (pos f hf).le
    · let B := A.filter fun j => i ∉ C j
      have rest : (fun l => singleWin C f A (i::l)) = singleWin C f B := by
        funext l
        have he : winners C f A (i::l) = winners C f B l := by
          ext j
          by_cases mem : i ∈ C j <;> simp [winners,won,mem,eq,B]
        simp only [singleWin,he]
      rw [rest]
      exact ih _ (erase_ssubset hi) B pr (mem_erase.mpr ⟨Ne.symm eq,hf⟩)
        (fun j q k h => mem_erase.mpr ⟨fun e => (mem_filter.mp q).2 (e ▸ h),
          sub j (mem_filter.mp q).1 h⟩)
        (fun j q => unit j (mem_filter.mp q).1) (fun j q => offered j (mem_filter.mp q).1)

theorem win_count (w : I → ℝ) (C : J → Finset I) (f : I) (S : Finset I) (A : Finset J)
    (pos : ∀ i ∈ S, 0 < w i) (sub : ∀ j ∈ A, C j ⊆ S)
    (unit : ∀ j ∈ A, ∑ i ∈ C j, w i = 1) (offered : ∀ j ∈ A, f ∈ C j) :
    mean w S (fun l => ((winners C f A l).card : ℝ)) = A.card * w f := by
  have repr : (fun l => ((winners C f A l).card : ℝ)) =
      fun l => ∑ j ∈ A, gate (C j) f (fun _ => 1) l := by
    funext l
    simp_rw [first_gate,← first_won C]
    simp [winners,sum_boole]
  rw [repr,mean_sum w S pos]
  have p (j) (hj : j ∈ A) := first_probability w S (C j) (offered j hj) (sub j hj) pos
  rw [sum_congr rfl (fun j hj => (p j hj).trans (by rw [unit j hj,div_one]))]
  simp

/-- A cross-piece bonus depends on the first active piece other than f,
so it does not change when restricting the children offered by f. -/
def net (C : J → Finset I) (f : I) (b : List I → Bool) (A : Finset J) (l : List I) : ℝ :=
  (((winners C f A l).card - (if b l then 0 else 1) : ℕ) : ℝ)

theorem erase_sum (C : J → Finset I) (f : I) (b : List I → Bool) (A : Finset J) (l : List I) :
    (∑ j ∈ A, net C f b (A.erase j) l) + (winners C f A l).card ≤
      A.card * net C f b A l + singleWin C f A l := by
  classical
  let W := winners C f A l
  have sub : W ⊆ A := filter_subset _ _
  have row (j) (_ : j ∈ A) :
      net C f b (A.erase j) l + (if j ∈ W then (1:ℝ) else 0) ≤
        net C f b A l + (if j ∈ W then singleWin C f A l else 0) := by
    have eq : winners C f (A.erase j) l = W.erase j := by
      ext k; simp [W,winners,and_assoc]
    by_cases h : j ∈ W
    · have hp := card_pos.mpr (show W.Nonempty from ⟨j,h⟩)
      simp only [net,eq,card_erase_of_mem h,if_pos h,singleWin]
      change (((W.card - 1 - _ : ℕ) : ℝ) + 1) ≤ ((W.card - _ : ℕ) : ℝ) + (if W.card = 1 then 1 else 0)
      split_ifs <;> norm_cast <;> omega
    · simp [net,eq,h,erase_eq_of_notMem h,show winners C f A l = W from rfl]
  have all := sum_le_sum (s := A) row
  have eq : A.filter (fun j => j ∈ W) = W := by
    ext j; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [sum_add_distrib,sum_add_distrib,sum_boole,eq,← sum_filter,eq,sum_const,sum_const] at all
  have h : (W.card:ℝ)*singleWin C f A l = singleWin C f A l := by
    unfold singleWin
    change (W.card:ℝ)*(if W.card = 1 then 1 else 0) = (if W.card = 1 then 1 else 0)
    by_cases e : W.card = 1 <;> simp [e]
  simp only [nsmul_eq_mul,h] at all
  exact all

theorem erase_price (w : I → ℝ) (C : J → Finset I) (f : I) (S : Finset I)
    (b : List I → Bool) (A : Finset J) (hk : 5 ≤ A.card) (offset : ℝ)
    (pos : ∀ i ∈ S, 0 < w i) (hf : f ∈ S) (sub : ∀ j ∈ A, C j ⊆ S)
    (unit : ∀ j ∈ A, ∑ i ∈ C j, w i = 1) (offered : ∀ j ∈ A, f ∈ C j)
    (prev : ∀ j ∈ A, w f * ((7*((A.card:ℝ)-1)-6)/9 + ((A.card:ℝ)-3)/1800) ≤
      mean w S (net C f b (A.erase j)) + offset) :
    w f * ((7*(A.card:ℝ)-6)/9 + ((A.card:ℝ)-2)/1800) ≤
      mean w S (net C f b A) + offset := by
  have h := mean_mono (w := w) (S := S) pos (erase_sum C f b A)
  rw [mean_add,mean_add,mean_sum w S pos,mean_scale,win_count w C f S A pos sub unit offered] at h
  have single := singleWin_le w C f S A pos hf sub unit offered
  have sum := sum_le_sum prev
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at sum
  have five : (5:ℝ) ≤ A.card := by exact_mod_cast hk
  have p := pos f hf
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<A.card by linarith)
  nlinarith only [h,sum,single,p,mul_le_mul_of_nonneg_right five p.le]

/-- With the same active set and clocks, a four-child estimate propagates
to all intermediate arities. No assumption about independence of wins. -/
theorem extend_four (w : I → ℝ) (C : J → Finset I) (f : I) (S : Finset I)
    (b : List I → Bool) (A : Finset J) (offset : ℝ)
    (pos : ∀ i ∈ S, 0 < w i) (hf : f ∈ S) (sub : ∀ j ∈ A, C j ⊆ S)
    (unit : ∀ j ∈ A, ∑ i ∈ C j, w i = 1) (offered : ∀ j ∈ A, f ∈ C j)
    (four : ∀ P ⊆ A, P.card = 4 →
       w f * (22/9+1/900) ≤ mean w S (net C f b P) + offset)
    (hk : 4 ≤ A.card) :
    w f * ((7*(A.card:ℝ)-6)/9 + ((A.card:ℝ)-2)/1800) ≤
      mean w S (net C f b A) + offset := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases eq : A.card = 4
    · have h := four A Subset.rfl eq
      rw [eq]; push_cast; linarith only [h]
    refine erase_price w C f S b A (by omega) offset pos hf sub unit offered ?_
    intro j hj
    have ss := erase_subset j A
    have sz := card_erase_add_one hj
    have next := ih _ (erase_ssubset hj) (fun u hu => sub u (ss hu))
      (fun u hu => unit u (ss hu)) (fun u hu => offered u (ss hu))
      (fun P h => four P (h.trans ss)) (by omega)
    have cs : ((A.erase j).card:ℝ)+1 = A.card := by exact_mod_cast sz
    rw [← cs]
    linarith only [next]

end
end MWISTMLST.Upgrade.Leaf.PieceRace
