module

public import MWISTMLST.Upgrade.PieceHarmonic
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf
open Finset
noncomputable section
namespace PieceRace
variable {I : Type*} [DecidableEq I]

theorem mean_scale (w : I → ℝ) (S : Finset I) (a : ℝ) (f : List I → ℝ) :
    mean w S (fun l => a*f l) = a*mean w S f := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · rw [mean,mean]; simp
    rw [step w ne,step w ne,mul_div_assoc',mul_sum]
    congr 1
    exact sum_congr rfl fun i hi => by
      rw [ih _ (erase_ssubset hi) (fun l => f (i::l))]; ring
end PieceRace
namespace PieceLP
open PieceRace
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Expected total marks of the actual positive support; the right hand side
is the non-global-root mass appearing in the ordinary piece LP. -/
theorem mark_total {B : ℕ} {r : V} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) :
    let D := columns G r B; let S := support D y
    mean y S (fun l => ∑ v ∈ ({r}ᶜ : Finset V), mark S v l) ≤ total D y (away r) := by
  classical
  intro D S
  let O := ({r}ᶜ : Finset V)
  have pos (i) (hi : i ∈ S) : 0 < y i := (mem_filter.mp hi).2
  rw [mean_sum y S pos]
  have per (v) (hv : v ∈ O) : mean y S (mark S v) ≤ ∑ c ∈ roots S v,y c := by
    rw [mark_mean feas (by simpa [O] using hv)]
    have non : 0 ≤ ∑ c ∈ roots S v,y c := sum_nonneg fun c hc => (pos c (mem_filter.mp hc).1).le
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [sq_nonneg (∑ c ∈ roots S v,y c)]
  refine (sum_le_sum per).trans_eq ?_
  simp only [roots,sum_filter]
  rw [sum_comm]
  have row (c) : (∑ v ∈ O, if c.1 = v then y c else 0) = y c * away r c := by
    by_cases eq : c.1 = r <;> simp [away,O,eq]
  rw [sum_congr rfl (fun c _ => row c)]
  simp only [S,support,sum_filter,total]
  exact sum_congr rfl fun c hc => by
    by_cases h : 0 < y c
    · simp [h]
    · simp [(feas.pos c hc).antisymm' (le_of_not_gt h)]

def withinScore (S : Finset (Col V)) (l : List (Col V)) : ℝ :=
  ∑ v : V, ∑ c ∈ S,
    (((winners (fun e : V × V => covers S e.1) c
      (c.2.filter fun e => e.2 = v) l).card-1 : ℕ) : ℝ)

/-- Sum the actual within-piece payoffs and the cycle-mark penalty on a
single order. This lower bound omits cross-piece bonuses. -/
theorem net_harmonic {B : ℕ} {r : V} {y : Col V → ℝ}
    (feas : Feasible (columns G r B) r B y) :
    let D := columns G r B; let S := support D y
    1 + (∑ v : V, ∑ c ∈ S, y c*((fan c v : ℝ)-harmonic (fan c v))) -
        2*total D y (away r) ≤
      mean y S (fun l => 1 + withinScore S l - 2*∑ v ∈ ({r}ᶜ : Finset V), mark S v l) := by
  classical
  intro D S
  have pos (c) (hc : c ∈ S) : 0 < y c := (mem_filter.mp hc).2
  have expBound : (∑ v : V, ∑ c ∈ S, y c*((fan c v : ℝ)-harmonic (fan c v))) ≤
      mean y S (withinScore S) := by
    unfold withinScore; rw [mean_sum y S pos]
    apply sum_le_sum; intro v _
    rw [mean_sum y S pos]
    apply sum_le_sum; intro c hc
    let A := c.2.filter fun e => e.2 = v
    have leg := (mem_columns.mp (mem_filter.mp hc).1).1
    have inT (e : V × V) (he : e ∈ A) : e.1 ∈ tails c := mem_image_of_mem _ (mem_filter.mp he).1
    exact within_lower y (fun e : V × V => covers S e.1) c S A pos (fun _ _ => filter_subset _ _)
      (fun e he => cover_mass feas (fun h => leg.2.1 (h ▸ inT e he)))
      (fun e he => mem_filter.mpr ⟨hc,inT e he⟩)
  let marks := fun l => ∑ v ∈ ({r}ᶜ : Finset V), mark S v l
  have mh : mean y S marks ≤ total D y (away r) := mark_total feas
  have eq : (fun l => 1 + withinScore S l - 2*marks l) =
      fun l => (1+withinScore S l) + (-2)*marks l := by funext l; ring
  change _ ≤ mean y S (fun l => 1 + withinScore S l - 2*marks l)
  rw [eq,mean_add,mean_add,mean_const y S pos,mean_scale]
  linarith only [expBound,mh]

end PieceLP
end
end MWISTMLST.Upgrade.Leaf
