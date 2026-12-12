module

public import MWISTMLST.Upgrade.MixedComparison
public import MWISTMLST.Upgrade.ExactLeaves
public import MWISTMLST.Upgrade.ForceForest
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset PieceRace
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

inductive Profile (V : Type*) where
  | core
  | centers (rule : CenterRule) (C : Finset V)

def score (G : SimpleGraph V) (B : ℕ) (p : Profile V) (r : V) :=
  match p with
  | .core => coreScore G r B
  | .centers rule C => mixed G r B rule C

/-- One optimizer and one repaired output per root, fixed independently
of any comparison tree. Existence does not assume local score estimates. -/
structure Runs (G : SimpleGraph V) (B : ℕ) (p : Profile V) where
  sol : V → Col V → ℝ
  out : V → Finset (Sym2 V)
  feas : ∀ r, Feasible (columns G r B) r B (sol r)
  best : ∀ r q, Feasible (columns G r B) r B q → score G B p r q ≤ score G B p r (sol r)
  tree : ∀ r, out r ∈ trees G
  repaired : ∀ r, let S := support (columns G r B) (sol r)
                  mean (sol r) S (realizedScore r S) ≤ (leaves (out r)).card

variable {B : ℕ} {p : Profile V}

theorem runs_exist (conn : G.Connected) (hn : 2 ≤ Fintype.card V) (hB : 0 < B)
    (p : Profile V) : Nonempty (Runs G B p) := by
  classical
  obtain ⟨T,ht⟩ := trees_nonempty conn
  have each (r : V) : ∃ y, Feasible (columns G r B) r B y ∧
      ∀ q, Feasible (columns G r B) r B q → score G B p r q ≤ score G B p r y := by
    obtain ⟨M,_,feas,_⟩ := comparisonCover ht r hB
    refine exists_piece_max feas (score G B p r) ?_ ?_
    · cases p with
      | core => unfold score coreScore localValue total; fun_prop
      | centers rule C =>
        change Continuous (mixed G r B rule C)
        unfold mixed
        refine Continuous.add (by unfold total; fun_prop) (continuous_finsetSum _ ?_)
        intro v _
        unfold modified
        by_cases h : v ∈ C <;> cases rule <;>
          simp only [h,ite_true,ite_false,localValue,total] <;> fun_prop
    · intro y q e
      cases p with
      | core => unfold score coreScore localValue; simp_rw [e]
      | centers rule C =>
        cases rule <;> simp only [score,mixed,modified,localValue] <;> simp_rw [e]
  choose y feas best using each
  have pick (r : V) := repair_payoff conn hn (feas r)
    (realizedScore r (support (columns G r B) (y r))) (fun _ => le_rfl)
  choose out tree bound using pick
  exact ⟨⟨y,out,feas,best,tree,bound⟩⟩

def Runs.checked (a : Runs G B p) := ∀ r, BaseCases (columns G r B) (a.sol r)

def Runs.family (a : Runs G B p) := univ.image a.out

theorem Runs.valid (a : Runs G B p) : a.family ⊆ trees G := by
  rintro _ h
  obtain ⟨r,_,rfl⟩ := mem_image.mp h
  exact a.tree r

theorem Runs.dominates (a : Runs G B p) (ha : a.checked) {F : Finset (Finset (Sym2 V))}
    (inc : a.family ⊆ F) (r : V) {q : Col V → ℝ} (fq : Feasible (columns G r B) r B q) :
    score G B p r q ≤ ((F.sup countLeaves : ℕ):ℝ) := by
  have expected : let S := support (columns G r B) (a.sol r)
      score G B p r (a.sol r) ≤ mean (a.sol r) S (realizedScore r S) := by
    cases p with
    | core => exact core_expected (a.feas r) (ha r)
    | centers rule C => exact mixed_expected (a.feas r) (ha r) rule C
  refine (a.best r q fq).trans (expected.trans ((a.repaired r).trans ?_))
  exact Nat.cast_le.mpr (le_sup (f := countLeaves) (inc (mem_image_of_mem _ (mem_univ r))))

abbrev cap : ℕ := 10^18

theorem cap_eq : (cap : ℝ) = budget := by norm_num [cap,budget]

variable {F : Finset (Finset (Sym2 V))} {T : Finset (Sym2 V)}

theorem core_losses (a : Runs G cap .core) (ha : a.checked) (inc : a.family ⊆ F)
    (hn : 2 ≤ Fintype.card V) (hk : 2 < optLeaf G)
    (bad : ((F.sup countLeaves:ℕ):ℝ) < (2/3+eps)*(optLeaf G:ℝ))
    (red : ((coreSet G).card : ℝ) + 4 ≤ 3*((F.sup countLeaves:ℕ):ℝ))
    (ht : T ∈ trees G) (opt : (leaves T).card = optLeaf G) :
    let ξ := eps*optLeaf G + 10*((Fintype.card V:ℝ)/budget)
    ((lowLeaves G T).card : ℝ) ≤ 9*ξ ∧ (branchExcess T:ℝ) ≤ 1800*ξ ∧
      ((coreTwos G T).card : ℝ)+(lowLeaves G T).card ≤ 1821*ξ := by
  obtain ⟨r,hr⟩ := branch_root ht hn (by rwa [opt])
  obtain ⟨q,fq,hq⟩ := core_comparison ht hn hr (by decide : 0 < cap)
  have h := hq.trans (a.dominates ha inc r fq)
  rw [cap_eq] at h
  exact structural_losses ht hn opt bad red h

theorem four_center_count (a : Runs G cap .core) (ha : a.checked) (inc : a.family ⊆ F)
    (hn : 2 ≤ Fintype.card V) (hk : 2 < optLeaf G)
    (bad : ((F.sup countLeaves:ℕ):ℝ) < (2/3+eps)*(optLeaf G:ℝ))
    (red : ((coreSet G).card : ℝ) + 4 ≤ 3*((F.sup countLeaves:ℕ):ℝ))
    (ht : T ∈ trees G) (opt : (leaves T).card = optLeaf G)
    (C : Finset V) (A : SimpleGraph V) (sub : A ≤ G)
    (shape : ∀ {u v}, A.Adj u v → (u ∈ C \ leaves T ∧ v ∉ C \ leaves T) ∨
      (v ∈ C \ leaves T ∧ u ∉ C \ leaves T))
    (one : ∀ u ∉ C \ leaves T, (A.neighborSet u).Subsingleton)
    (four : ∀ u ∈ C \ leaves T, 4 ≤ degree (edges A) u) :
    ((C \ leaves T).card:ℝ) ≤ 1800*(eps*optLeaf G + 10*((Fintype.card V:ℝ)/budget)) := by
  rcases (C \ leaves T).eq_empty_or_nonempty with e|ne
  · rw [e,card_empty,Nat.cast_zero]; unfold eps budget; positivity
  obtain ⟨R,hR,_,hopt,lb⟩ := forceFourArms_on_optimum ht opt A sub _ ne
    (by exact disjoint_sdiff_self_right) shape one four
  exact (Nat.cast_le.mpr lb).trans (core_losses a ha inc hn hk bad red hR hopt).2.1

end
end MWISTMLST.Upgrade.Leaf.PieceLP
