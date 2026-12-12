module

public import MWISTMLST.Upgrade.RootProjection
public import MWISTMLST.Upgrade.FWIterations
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {E V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x : Sym2 V → ℝ}

structure CoordinateSolver (E : Type*) where
  solve : Set (E → ℝ) → E → (E → ℝ)
  spec : ∀ S, IsCompact S → S.Nonempty → ∀ e,
    solve S e ∈ S ∧ ∀ p ∈ S, p e ≤ solve S e e

/-- A specification witness, not an implementation of a rational LP solver. -/
theorem coordinate_exists (E : Type*) : Nonempty (CoordinateSolver E) := by
  classical
  have pick (S : Set (E → ℝ)) (e : E) :
      ∃ z : E → ℝ, IsCompact S → S.Nonempty → z ∈ S ∧ ∀ p ∈ S, p e ≤ z e := by
    by_cases h : IsCompact S ∧ S.Nonempty
    · obtain ⟨p,hp,hm⟩ := h.1.exists_isMaxOn h.2 (continuous_apply e).continuousOn
      exact ⟨p,fun _ _ => ⟨hp,fun _ hq => hm hq⟩⟩
    · exact ⟨0,fun a b => (h ⟨a,b⟩).elim⟩
  choose f hf using pick
  exact ⟨f,fun S a b e => hf S e a b⟩

/-- Each iteration uses a coordinate objective and adds one equality. -/
def coordRun (alg : CoordinateSolver E) : List E → Set (E → ℝ) → (E → ℝ) → (E → ℝ)
  | [], _, p => p
  | e :: es, S, _ =>
    let q := alg.solve S e
    coordRun alg es (S ∩ {z | z e = q e}) q

private theorem freeze {a b m t u : ℝ} (ht : 0 < t) (hu : 0 < u) (sum : t+u=1)
    (ha : a ≤ m) (hb : b ≤ m) (eq : t*a+u*b=m) : a=m ∧ b=m := by
  have h1 := mul_le_mul_of_nonneg_left ha ht.le
  have h2 := mul_le_mul_of_nonneg_left hb hu.le
  have i := congrArg (fun j => j*m) sum
  constructor
  · exact mul_left_cancel₀ ht.ne' (by linarith only [i,eq,h1,h2] : t*a=t*m)
  · exact mul_left_cancel₀ hu.ne' (by linarith only [i,eq,h1,h2] : u*b=u*m)

theorem coordRun_spec (alg : CoordinateSolver E) (es : List E)
    {S : Set (E → ℝ)} (hS : IsCompact S) {p} (hp : p ∈ S) :
    let z := coordRun alg es S p
    z ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, z ∈ openSegment ℝ a b → ∀ e ∈ es, a e = z e := by
  induction es generalizing S p with
  | nil => exact ⟨hp,by simp⟩
  | cons e es ih =>
    let q := alg.solve S e
    let F := S ∩ {z | z e = q e}
    obtain ⟨hq,best⟩ := alg.spec S hS ⟨p,hp⟩ e
    have hf : IsCompact F := hS.inter_right
      (isClosed_eq (continuous_apply e) continuous_const)
    obtain ⟨hz,unique⟩ := ih hf (show q ∈ F from ⟨hq,rfl⟩)
    let z := coordRun alg es F q
    have he : z e = q e := hz.2
    refine ⟨hz.1,?_⟩
    intro a ha b hb seg i hi
    obtain ⟨t,u,ht,hu,add,eq⟩ := seg
    have h : t*a e + u*b e = q e := by
      rw [← he]; exact congrFun eq e
    obtain ⟨al,bl⟩ := freeze ht hu add (best a ha) (best b hb) h
    rcases List.mem_cons.mp hi with rfl|hi
    · exact al.trans he.symm
    · exact unique a ⟨ha,al⟩ b ⟨hb,bl⟩ ⟨t,u,ht,hu,add,eq⟩ i hi

def coordPoint (G : SimpleGraph V) (alg : CoordinateSolver (Sym2 V)) (x : Sym2 V → ℝ) :=
  coordRun alg (edges G).toList {p | rootedLP G p ∧ excess G p = excess G x} x

theorem coord_extreme (hc : G.Connected) (hx : InSTPoly G x) (alg : CoordinateSolver (Sym2 V)) :
    coordPoint G alg x ∈ (degreeSlice G x).extremePoints ℝ := by
  classical
  have eq : {p | rootedLP G p ∧ excess G p = excess G x} = degreeSlice G x := by
    ext p
    exact and_congr_left' ⟨poly_of_rootedLP hc,rootedLP_of_poly⟩
  have hp : IsCompact {p | InSTPoly G p} := by
    rw [inSTPoly_eq_convexHull]; exact ((trees G).image chi).finite_toSet.isCompact_convexHull ℝ
  have closed : IsClosed {p | excess G p = excess G x} := by
    apply isClosed_eq _ continuous_const
    unfold excess; fun_prop
  have hf : IsCompact (degreeSlice G x) := hp.inter_right closed
  unfold coordPoint; rw [eq]
  obtain ⟨hz,h⟩ := coordRun_spec alg (edges G).toList hf
    (show x ∈ degreeSlice G x from ⟨hx,rfl⟩)
  refine ⟨hz,?_⟩
  intro a ha b hb seg
  funext e
  by_cases he : e ∈ edges G
  · exact h a ha b hb seg e (by simpa)
  · exact ((rootedLP_of_poly ha.1).1 e he).trans ((rootedLP_of_poly hz.1).1 e he).symm

/-- Count the actual list traversal, including the empty case. -/
def coordTrace (alg : CoordinateSolver E) : List E → Set (E → ℝ) → List (E → ℝ)
  | [], _ => []
  | e :: es, S =>
    let q := alg.solve S e
    q :: coordTrace alg es (S ∩ {z | z e = q e})

theorem coordTrace_length (alg : CoordinateSolver E) (es : List E) (S : Set (E → ℝ)) :
    (coordTrace alg es S).length = es.length := by
  induction es generalizing S <;> simp [coordTrace, *]

theorem lp_calls (G : SimpleGraph V) (alg : CoordinateSolver (Sym2 V)) (x : Sym2 V → ℝ) :
    (coordTrace alg (edges G).toList {p | rootedLP G p ∧ excess G p = excess G x}).length =
      (edges G).card := by simp [coordTrace_length]

end
end MWISTMLST.Upgrade.Internal
