module

public import MWISTMLST.Upgrade.CycleLedger
public import MWISTMLST.Upgrade.ScoreTheorem
public import MWISTMLST.MLST.Compression
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Leaf.PieceLP
open Finset Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {F : Finset (Finset (Sym2 V))}

/-- The remaining structural inputs refer to actual candidates in F.
The score bounds for the three graph LPs are not inputs. -/
structure ReducedInputs (G : SimpleGraph V) (F : Finset (Finset (Sym2 V))) where
  P : StarSystem G
  runs : Portfolio G P
  included : runs.treesOf ⊆ F
  valid : F ⊆ trees G
  reduction : ∃ R ∈ F, (coreSet G).card + 4 ≤ 3*(leaves R).card
  rest : 3 ≤ (coreSet G).card →
    ∀ T ∈ trees G, (leaves T).card = optLeaf G →
    ∃ s : ℕ, ∃ U ∈ F, Nonempty (Completion P T U s) ∧
      (s = 0 ∨ Nonempty (CycleData s ((optLeaf G:ℝ)-(lowLeaves G T).card)
        (((coreTwos G T).card:ℝ)+(lowLeaves G T).card)
        ((Fintype.card V:ℝ)/budget) (value F)))

theorem member_le_value {U : Finset (Sym2 V)} (h : U ∈ F) : ((leaves U).card:ℝ) ≤ value F :=
  Nat.cast_le.mpr (le_sup (f := countLeaves) h)

/-- Recover all fields of the former scalar hypothesis using the same
optimum and family, including the case of no selected cycles. -/
theorem ReducedInputs.gain (a : ReducedInputs G F) (conn : G.Connected)
    (branch : ∃ v, 3 ≤ G.degree v) (short : ¬LongDegreeTwoRun G)
    (large : budget < (Fintype.card V:ℝ))
    (bad : value F < (2/3+eps)*(optLeaf G:ℝ)) :
    Nonempty (GainData (Fintype.card V) (optLeaf G) (value F)) := by
  classical
  have dens := lem_mlst_density G conn branch short
  have nlarge : cap < Fintype.card V := by
    rw [← cap_eq] at large
    exact_mod_cast large
  unfold cap at nlarge
  have hn : 2 ≤ Fintype.card V := by omega
  have hk : 2 < optLeaf G := by omega
  have hd : (Fintype.card V:ℝ) ≤ 25*optLeaf G := by exact_mod_cast dens
  have ht : 1 ≤ (Fintype.card V:ℝ)/budget :=
    (one_le_div (by norm_num [budget] : (0:ℝ) < budget)).mpr large.le
  obtain ⟨T,hT,opt⟩ := exists_optLeaf conn
  obtain ⟨R,hR,hred⟩ := a.reduction
  have red : ((coreSet G).card:ℝ)+4 ≤ 3*value F := by
    have h : ((coreSet G).card:ℝ)+4 ≤ 3*(leaves R).card := by exact_mod_cast hred
    linarith only [h,member_le_value hR]
  obtain ⟨hl,hj,hu,hx,hN⟩ := a.runs.bounds a.runs.check a.included hn hk bad red hT opt
  have core := opt_core_lower hT opt hn
  have three : 3 ≤ (coreSet G).card := by
    have three' : (3:ℝ) ≤ (coreSet G).card := by
      unfold slack eps budget at hl hj
      unfold budget at large
      linarith only [hd,hl,hj,core,large]
    exact_mod_cast three'
  obtain ⟨s,U,hU,⟨comp⟩,cyc⟩ := a.rest three T hT opt
  have girth := (comp.bound (a.valid hU) hn).trans (member_le_value hU)
  have pos : (0:ℝ) < optLeaf G := by exact_mod_cast (by omega : 0 < optLeaf G)
  rcases cyc with empty|nonempty
  · exact ⟨⟨(coreSet G).card,(lowLeaves G T).card,branchExcess T,
        ((coreTwos G T).card:ℝ)+(lowLeaves G T).card,a.P.X.card,a.P.N.card,s,0,0,
        pos,hd,ht,le_rfl,core,hl,hj,hu,hx,hN,Or.inl (by simp [empty]),girth⟩⟩
  · obtain ⟨e,j,jpos,priced,port⟩ := (Classical.choice nonempty).gains
    exact ⟨⟨(coreSet G).card,(lowLeaves G T).card,branchExcess T,
        ((coreTwos G T).card:ℝ)+(lowLeaves G T).card,a.P.X.card,a.P.N.card,s,e,j,
        pos,hd,ht,jpos,core,hl,hj,hu,hx,hN,Or.inr ⟨priced,port⟩,girth⟩⟩

/-- The executable selector, conditional only in the large branch.
The construction of ReducedInputs on every reduced graph is not assumed
by the exact (small graph) branch. -/
theorem select_reduced (conn : G.Connected) {es : List (Sym2 V)}
    (input : es.toFinset = edges G) (large : Unit → List (Finset (Sym2 V)))
    (build : budget < (Fintype.card V:ℝ) → (∃ v, 3 ≤ G.degree v) ∧ ¬LongDegreeTwoRun G ∧
      Nonempty (ReducedInputs G (large ()).toFinset)) :
    ∃ T, selectLeaves es large = some T ∧ T ∈ trees G ∧
      (2/3+eps)*(optLeaf G:ℝ) ≤ (leaves T).card := by
  apply selectLeaves_spec conn input large
  intro big
  obtain ⟨br,short,⟨a⟩⟩ := build big
  obtain ⟨R,hR,_⟩ := a.reduction
  exact ⟨⟨R,hR⟩,a.valid,a.gain conn br short big⟩

end
end MWISTMLST.Upgrade.Leaf.PieceLP
