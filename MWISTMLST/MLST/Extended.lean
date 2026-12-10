module

public import MWISTMLST.MLST.ColorExtract
public import MWISTMLST.MLST.ColorLift
public import MWISTMLST.MLST.ColorGrammarSize
public import MWISTMLST.MLST.Hashing

/-! # The extended linear program of Section 5.3 and Appendix A.3 -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section

variable {V D C : Type*} [Fintype V] [Fintype D] [Fintype C]
variable [DecidableEq V] [DecidableEq D] [DecidableEq C]
variable {G : SimpleGraph V} {r : V} {col : D → V → C} {B k : ℕ}

/-- LP rows on state sources and binary/terminal production usages. An edge
is counted when the right subtree is attached. Its parent is activated when
the left subtree was a singleton. -/
structure ExtendedFeasible (G : SimpleGraph V) (r : V) (col : D → V → C) (B k : ℕ)
    (hk : 0 < k) (η : ColorState D V C k → ℝ) (ξ : ColorRule G r col k → ℝ) (θ : V → ℝ) :
    Prop where
  flow : (colorGrammar G r col k hk).Flow η ξ
  singleton : ∀ s, s.2.2.1.card ≤ 1 → η s = 0
  coverage : ∀ v, v ≠ r → ∑ i, ξ i * ruleCover i v = 1
  mass_le : (∑ s, η s) ≤ 1 + budget (V := V) B
  active_le : ∀ v, ∑ i, ξ i * ruleActive i v ≤ 1 + θ v
  excess_le : ∑ v, θ v ≤ budget (V := V) B
  theta_nonneg : ∀ v, 0 ≤ θ v

def extendedValue (ξ : ColorRule G r col k → ℝ) :=
  ((Fintype.card V - 1 : ℕ) : ℝ) - ∑ v, ∑ i, ξ i * ruleActive i v

/-- All LP rows and the objective agree on this projection. -/
structure SamePieceRows (y : Piece G r B → ℝ) (η : ColorState D V C k → ℝ)
    (ξ : ColorRule G r col k → ℝ) : Prop where
  mass : totalMass y = ∑ s, η s
  coverage : ∀ v, coverMass y v = ∑ i, ξ i * ruleCover i v
  active : ∀ v, activeMass y v = ∑ i, ξ i * ruleActive i v
  value : pieceValue y = extendedValue ξ

/-- Every feasible extended point yields a cover, including feasible points
that are fractional and use both children of many productions. -/
theorem project_extended {η : ColorState D V C k → ℝ} {ξ : ColorRule G r col k → ℝ}
    {θ : V → ℝ} {hk : 0 < k} (hkB : k ≤ 2 * B + 1)
    (h : ExtendedFeasible G r col B k hk η ξ θ) :
    ∃ y : Piece G r B → ℝ, PieceFeasible y θ ∧ SamePieceRows y η ξ := by
  obtain ⟨y,hy,hm,hc,ha,_⟩ := extract_piece_rows hk hkB h.flow h.singleton
  have hf : PieceFeasible y θ := ⟨fun v hv => (hc v).trans (h.coverage v hv),
    hm.le.trans h.mass_le,fun v => (ha v).le.trans (h.active_le v),h.excess_le,hy,h.theta_nonneg⟩
  exact ⟨y,hf,hm,hc,ha,by simp only [pieceValue_identity hf,extendedValue,ha]⟩

theorem lift_extended (hk : 0 < k) (hK : min (Fintype.card V) (2 * B + 1) ≤ k)
    (perfect : ∀ S : Finset V, S.card ≤ k → ∃ d, Set.InjOn (col d) (S : Set V))
    {y : Piece G r B → ℝ} {θ : V → ℝ} (h : PieceFeasible y θ) :
    ∃ η ξ, ExtendedFeasible G r col B k hk η ξ θ ∧ SamePieceRows y η ξ := by
  obtain ⟨η,ξ,flow,hs,hm,hc,ha⟩ := lift_piece_cover hk hK perfect y h.nonneg
  refine ⟨η,ξ,⟨flow,hs,fun v hv => (hc v).trans (h.coverage v hv),
    hm.le.trans h.mass_le,fun v => (ha v).le.trans (h.active_le v),h.excess_le,h.theta_nonneg⟩,
    hm.symm,fun v => (hc v).symm,fun v => (ha v).symm,?_⟩
  simp only [pieceValue_identity h,extendedValue,ha]

/-- An explicit bound on the number of variables and constraint rows follows
from the state and rule bound: one source per state, one usage per production,
and one excess variable per vertex. -/
structure ExactColorFormulation (G : SimpleGraph V) (r : V) (B k : ℕ) (hk : 0 < k)
    (family : Finset (V → Fin (2 * k ^ 2))) : Prop where
  small : family.card ≤ 2 * Fintype.card V
  perfect : ∀ U : Finset V, U.card ≤ k → ∃ c ∈ family, Set.InjOn c (U : Set V)
  size : Fintype.card (ColorState (↥family) V (Fin (2 * k ^ 2)) k) +
    Fintype.card (ColorRule G r (Subtype.val : ↥family → V → Fin (2 * k ^ 2)) k) ≤
    12 * Fintype.card V * (edges G).card * (2 * k ^ 2 + 1) ^ (2 * k)
  project : ∀ η ξ θ,
    ExtendedFeasible G r (Subtype.val : ↥family → V → Fin (2 * k ^ 2)) B k hk η ξ θ →
    ∃ y : Piece G r B → ℝ, PieceFeasible y θ ∧ SamePieceRows y η ξ
  lift : ∀ (y : Piece G r B → ℝ) θ, PieceFeasible y θ → ∃ η ξ,
    ExtendedFeasible G r (Subtype.val : ↥family → V → Fin (2 * k ^ 2)) B k hk η ξ θ ∧
    SamePieceRows y η ξ

/-- Count variables and scalar constraints, including nonnegativity. The
second summand counts conservation, exclusions of singleton sources, vertex
coverage, parent activations and the two budget constraints. -/
theorem ExactColorFormulation.lp_size {k B : ℕ} {hk : 0 < k}
    {family : Finset (V → Fin (2 * k ^ 2))} (h : ExactColorFormulation G r B k hk family) :
    let s := Fintype.card (ColorState (↥family) V (Fin (2 * k ^ 2)) k)
    let t := Fintype.card (ColorRule G r (Subtype.val : ↥family → V → Fin (2 * k ^ 2)) k)
    let n := Fintype.card V
    let vars := s + t + n
    vars + (2 * s + 2 * n + 2 + vars) ≤
      48 * n * (edges G).card * (2 * k ^ 2 + 1) ^ (2 * k) + 4 * n + 2 := by
  dsimp only
  have hb := h.size
  rw [show 48 * Fintype.card V * (edges G).card * (2 * k ^ 2 + 1) ^ (2 * k) =
    4 * (12 * Fintype.card V * (edges G).card * (2 * k ^ 2 + 1) ^ (2 * k)) by ring]
  omega

theorem exists_color_formulation (G : SimpleGraph V) (r : V) (B : ℕ)
    (hnm : Fintype.card V ≤ 2 * (edges G).card) :
    let k := min (Fintype.card V) (2 * B + 1)
    ∃ (hk : 0 < k) (family : Finset (V → Fin (2 * k ^ 2))),
      ExactColorFormulation G r B k hk family := by
  classical
  let k := min (Fintype.card V) (2 * B + 1)
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hk : 0 < k := lt_min hn (by omega)
  obtain ⟨family,hsize,hperf⟩ := fks_colorings V hk hn
  refine ⟨hk,family,hsize,hperf,?_,fun _ _ _ h => project_extended (min_le_right ..) h,?_⟩
  · apply colorGrammar_size
    · simpa using hsize
    · simp
    · exact hnm
  · intro y θ h
    apply lift_extended hk (le_refl k) _ h
    intro U hu
    obtain ⟨c,hc,hi⟩ := hperf U hu
    exact ⟨⟨c,hc⟩,hi⟩

end
end MWISTMLST.MLST
