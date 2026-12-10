module

public import MWISTMLST.MLST.Rounding

/-! # Normalized first-claim score on a subset of proposed children (Section 7) -/

@[expose] public section
namespace MWISTMLST.MLST
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {B : ℕ}
local notation "P" => Piece G r B

def gateMass {X : Type*} (y : X → ℝ) (A : Finset X) : ℝ := ∑ g ∈ A, y g

def commonAt (y : P → ℝ) (S : Finset P) (v : V) (J : Finset V) : ℝ :=
  gateMass y ((activePieces S v).filter (fun g => J ⊆ g.covered))

def oneMissAt (y : P → ℝ) (S : Finset P) (v : V) (J : Finset V) (i : V) : ℝ :=
  gateMass y ((activePieces S v).filter (fun g => J \ g.covered = {i}))

def overlapAt (y : P → ℝ) (S : Finset P) (i j : V) : ℝ :=
  gateMass y (covering S i ∩ covering S j)

def withinScore (y : P → ℝ) (S : Finset P) (f : P) (J : Finset V) : ℝ :=
  (plMean y S fun π => (((J.filter (fun i => claimant π S i = some f)).card - 1 : ℕ) : ℝ)) / y f

/-- Restrict only the second piece's witness children. All original clocks and
the first piece's choice of first child remain available. -/
def restrictedChoices (v : V) (g f : P) (J : Finset V) :=
  (witnessChoices v g f).filter (fun c => c.2 ⊆ J)

def maximizingChoice {A : Type*} (s : Finset A) (w : A → ℝ) : Option A :=
  if h : s.Nonempty then some ((s.exists_max_image w h).choose) else none

def choiceValue {A : Type*} (s : Finset A) (w : A → ℝ) : ℝ :=
  ((maximizingChoice s w).map w).getD 0

def witnessValue (y : P → ℝ) (S : Finset P) (v : V) (g f : P) (J : Finset V) : ℝ :=
  if g = f then 0 else choiceValue (restrictedChoices v g f J)
    (fun c => plProb y S (witnessUnion S v g f c))

def crossScore (y : P → ℝ) (S : Finset P) (v : V) (f : P) (J : Finset V) : ℝ :=
  (∑ g ∈ activePieces S v, witnessValue y S v g f J) / y f

/-- The normalized score ν on a proposed child subset. -/
def normalizedScore (y : P → ℝ) (S : Finset P) (v : V) (f : P) (J : Finset V) : ℝ :=
  withinScore y S f J + crossScore y S v f J

end
end MWISTMLST.MLST
