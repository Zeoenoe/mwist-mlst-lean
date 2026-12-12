module

public import MWISTMLST.Upgrade.RatFront
public import MWISTMLST.Upgrade.ExtremeBits
import Mathlib.Tactic

@[expose] public section
namespace MWISTMLST.Upgrade.Internal
open Finset
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def pinned (S : Set (E → ℝ)) (p : List (E × ℚ)) : Set (E → ℝ) :=
  {z | z ∈ S ∧ ∀ j ∈ p, z j.1 = (j.2:ℝ)}

def coordDomain (G : SimpleGraph V) (x : Sym2 V → ℚ) :=
  {p | rootedLP G p ∧ excess G p = excess G (liftQ x)}

/-- Queries have only rational input: the FW vector, the list of
previously fixed coordinates and the objective index. -/
def ValueOracle (G : SimpleGraph V)
    (solve : (Sym2 V → ℚ) → List (Sym2 V × ℚ) → Sym2 V → ℚ) : Prop :=
  ∀ x p e, ∀ z ∈ pinned (coordDomain G x) p,
    (∀ y ∈ pinned (coordDomain G x) p, y e ≤ z e) →
    (∃ c : ℚ, z e = c) → (solve x p e:ℝ) = z e

def ratFreeze (solve : List (E × ℚ) → E → ℚ) :
    List E → List (E × ℚ) → List (E × ℚ)
  | [], p => p
  | e :: es, p => ratFreeze solve es ((e,solve p e)::p)

theorem freeze_size (solve : List (E × ℚ) → E → ℚ) (es : List E) (p : List (E × ℚ)) :
    (ratFreeze solve es p).length = es.length + p.length := by
  induction es generalizing p with
  | nil => simp [ratFreeze]
  | cons e es ih => rw [ratFreeze,ih]; simp; omega

theorem freeze_full (solve : List (E × ℚ) → E → ℚ) (es : List E) (p : List (E × ℚ)) :
    ∀ e, e ∈ es ∨ e ∈ p.map Prod.fst → e ∈ (ratFreeze solve es p).map Prod.fst := by
  induction es generalizing p with
  | nil => simp [ratFreeze]
  | cons i es ih =>
    intro e he
    rw [ratFreeze]
    apply ih
    simp only [List.mem_cons,List.map_cons] at *
    tauto

theorem freeze_correct {solve : (Sym2 V → ℚ) → List (Sym2 V × ℚ) → Sym2 V → ℚ}
    (alg : CoordinateSolver (Sym2 V)) (h : ValueOracle G solve) (x : Sym2 V → ℚ)
    (es : List (Sym2 V)) (p : List (Sym2 V × ℚ)) (a : Sym2 V → ℝ)
    (hp : a ∈ pinned (coordDomain G x) p) (hc : IsCompact (pinned (coordDomain G x) p))
    (z : Sym2 V → ℝ) (hz : z = coordRun alg es (pinned (coordDomain G x) p) a)
    (rat : ∀ e, ∃ c : ℚ, z e = c) :
    z ∈ pinned (coordDomain G x) (ratFreeze (solve x) es p) := by
  induction es generalizing p a with
  | nil => rw [hz]; exact hp
  | cons e es ih =>
    let S := pinned (coordDomain G x) p
    let v := alg.solve S e
    let F := S ∩ {y | y e = v e}
    obtain ⟨hv,best⟩ := alg.spec S hc ⟨a,hp⟩ e
    have cf : IsCompact F := hc.inter_right (isClosed_eq (continuous_apply e) continuous_const)
    have vf : v ∈ F := ⟨hv,rfl⟩
    change z = coordRun alg es F v at hz
    have zf : z ∈ F := hz.symm ▸ (coordRun_spec alg es cf vf).1
    have he : (solve x p e:ℝ) = v e :=
      h x p e v hv best (by rw [← show z e = v e from zf.2]; exact rat _)
    have eq : pinned (coordDomain G x) ((e,solve x p e)::p) = F := by
      ext y
      simp [pinned,F,S,he,and_left_comm,and_comm]
    rw [ratFreeze]
    exact ih _ v (by rw [eq]; exact vf) (by rw [eq]; exact cf) (by rw [eq]; exact hz)

def ratPoint (E : Finset (Sym2 V))
    (solve : (Sym2 V → ℚ) → List (Sym2 V × ℚ) → Sym2 V → ℚ) (x : Sym2 V → ℚ) (e : Sym2 V) :=
  ((ratFreeze (solve x) E.toList []).find? (fun j => decide (j.1 = e))).map Prod.snd |>.getD 0

theorem rational_point {solve : (Sym2 V → ℚ) → List (Sym2 V × ℚ) → Sym2 V → ℚ}
    (hc : G.Connected) (alg : CoordinateSolver (Sym2 V)) (h : ValueOracle G solve)
    (x : Sym2 V → ℚ) (hx : InSTPoly G (liftQ x))
    {d : ℕ} (hd : 0 < d) (hg : unitGrid (liftQ x) d) :
    liftQ (ratPoint (edges G) solve x) = coordPoint G alg (liftQ x) := by
  classical
  let z := coordPoint G alg (liftQ x)
  obtain ⟨D,p,_,rep⟩ := lp_output_width hc hd hg hx alg
  have rat (e) : ∃ c : ℚ, z e = c := by
    obtain ⟨a,_,ha⟩ := rep e
    exact ⟨a/(D:ℚ),by push_cast; exact ha⟩
  have start : pinned (coordDomain G x) [] = coordDomain G x := by ext; simp [pinned]
  have c : IsCompact (coordDomain G x) := by
    have eq : coordDomain G x = degreeSlice G (liftQ x) := by
      ext; exact and_congr_left' ⟨poly_of_rootedLP hc,rootedLP_of_poly⟩
    have cp : IsCompact {a | InSTPoly G a} := by
      rw [inSTPoly_eq_convexHull]; exact ((trees G).image chi).finite_toSet.isCompact_convexHull ℝ
    have closed : IsClosed {a | excess G a = excess G (liftQ x)} := by
      apply isClosed_eq _ continuous_const
      unfold excess; fun_prop
    rw [eq]; exact cp.inter_right closed
  have val := freeze_correct alg h x (edges G).toList [] (liftQ x)
    (by rw [start]; exact ⟨rootedLP_of_poly hx,rfl⟩) (by rw [start]; exact c)
    z (by rw [start]; rfl) rat
  let l := ratFreeze (solve x) (edges G).toList []
  funext e
  change ((((l.find? (fun j => decide (j.1 = e))).map Prod.snd).getD 0:ℚ):ℝ) = z e
  cases hh : l.find? (fun j => decide (j.1 = e)) with
  | some j =>
    have he : j.1 = e := of_decide_eq_true (List.find?_some (p := fun i : Sym2 V × ℚ => decide (i.1 = e)) hh)
    rw [← he]; exact (val.2 j (List.mem_of_find?_eq_some hh)).symm
  | none =>
    have out : e ∉ edges G := by
      intro he
      have hm : e ∈ l.map Prod.fst := freeze_full _ _ _ e (Or.inl (by simpa using he))
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp hm
      have no := (List.find?_eq_none.mp hh) j hj
      simp [eq] at no
    simp [val.1.1.1 e out]

end
end MWISTMLST.Upgrade.Internal
