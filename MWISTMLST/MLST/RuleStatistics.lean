module

public import MWISTMLST.MLST.ColorGrammar
public import MWISTMLST.MLST.ColorStatistics
import Mathlib.Tactic

/-! # Appendix A.3. Exact coefficients of the colorful rule-flow formulation -/
@[expose] public section
namespace MWISTMLST.MLST
open Finset
variable {V C D : Type*} [DecidableEq V] [DecidableEq C]
variable {G : SimpleGraph V} {r : V} {col : D → V → C} {k : ℕ}

/-- The right child root is covered by the arc introduced in this join. -/
def ruleCover (i : ColorRule G r col k) (v : V) : ℝ :=
  match i with
  | .inl _ => 0
  | .inr j => if j.v = v then 1 else 0

/-- A join activates its parent precisely when its left palette is a singleton. -/
def ruleActive (i : ColorRule G r col k) (v : V) : ℝ :=
  match i with
  | .inl _ => 0
  | .inr j => if j.u = v ∧ j.L.card = 1 then 1 else 0

private theorem tally_joinScore (hk : 0 < k) {s : ColorState D V C k}
    {t : RuleTree (ColorRule G r col k)} (h : t.Valid (colorGrammar G r col k hk) s) (v : V) :
    t.tally (fun i => ruleCover i v) =
      (colorDecode t).joinScore (fun _ R => if R.root = v then 1 else 0) ∧
    t.tally (fun i => ruleActive i v) =
      (colorDecode t).joinScore (fun L _ => if L.root = v ∧ L.vertices.card = 1 then 1 else 0) := by
  induction t generalizing s with
  | tip i =>
    obtain ⟨_, hi⟩ := h
    cases i with
    | inl p => obtain ⟨d, u⟩ := p; exact ⟨rfl, rfl⟩
    | inr j => cases hi
  | fork i l t il ir =>
    obtain ⟨_, a, b, hab, hl, hr⟩ := h
    cases i with
    | inl _ => cases hab
    | inr j =>
      cases hab
      obtain ⟨ilc, ila⟩ := il hl
      obtain ⟨irc, ira⟩ := ir hr
      obtain ⟨_, rl, palette, inj⟩ := decode_spec hk hl
      have rr := (decode_spec hk hr).2.1
      change _ = j.u at rl
      change _ = j.v at rr
      change (colorDecode l).vertices.image (col j.id) = j.L at palette
      change Set.InjOn (col j.id) _ at inj
      have hsize : (colorDecode l).vertices.card = j.L.card := by
        rw [← palette, card_image_of_injOn inj]
      simp only [RuleTree.tally, colorDecode, ColorTree.joinScore, ilc, ila, irc, ira,
        rl, rr, hsize]
      exact ⟨rfl, rfl⟩

/-- The coverage row counts each nonroot vertex of the extracted piece once. -/
theorem ruleCover_correct (hk : 0 < k) {s : ColorState D V C k}
    {t : RuleTree (ColorRule G r col k)} (h : t.Valid (colorGrammar G r col k hk) s) (v : V) :
    t.tally (fun i => ruleCover i v) =
      if v ∈ (colorDecode t).vertices ∧ v ≠ (colorDecode t).root then 1 else 0 :=
  (tally_joinScore hk h v).1.trans (ColorTree.joinScore_coverage (decode_spec hk h).1 v)

open Classical in
/-- The parent row counts each activated parent of the extracted piece once. -/
theorem ruleActive_correct (hk : 0 < k) {s : ColorState D V C k}
    {t : RuleTree (ColorRule G r col k)} (h : t.Valid (colorGrammar G r col k hk) s) (v : V) :
    t.tally (fun i => ruleActive i v) =
      if ∃ x, (v, x) ∈ (colorDecode t).arcs then 1 else 0 :=
  (tally_joinScore hk h v).2.trans (ColorTree.joinScore_active (decode_spec hk h).1 v)

end MWISTMLST.MLST
