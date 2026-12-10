# MWIST and MLST in Lean 4

Lean proofs accompanying *Deterministic Approximation Algorithms for Maximum
Weight Internal and Maximum Leaf Spanning Trees*. The [proof map](docs/revised-proof-map.md)
lists the verified lemmas, their hypotheses, and the parts of the paper not yet formalized.

| Problem | What Lean verifies |
| --- | --- |
| Maximum Weight Internal Spanning Tree | The [scalar inequality](MWISTMLST/Upgrade/Guarantee.lean) holds for every positive integer arity and every excess degree in its stated range. Given the stationary sparse support and its degree law, [deterministic rounding](MWISTMLST/Upgrade/Matched.lean) returns a spanning tree of weight at least $7/10$ of the original optimum. |
| Maximum Leaf Spanning Tree | Lean checks the [short-cycle port cases and gain estimates](MWISTMLST/Upgrade/LeafGain.lean). Given the candidate family and its structural estimates, [selecting the best candidate](MWISTMLST/Upgrade/Candidates.lean) gives at least $(2/3+1/40{,}000{,}000)$ times the optimal number of leaves. |

Neither polynomial-time algorithm is yet verified end to end for arbitrary input graphs.

## Build and check

With [Elan](https://github.com/leanprover/elan) installed, run the following from
the repository root. The toolchain and Mathlib are pinned to version 4.36.0.

```sh
lake exe cache get
lake build
lake env lean MWISTMLST/AxiomCheck.lean
```

Import `MWISTMLST` for the proof library. The [axiom audit](MWISTMLST/AxiomCheck.lean)
checks the transitive dependencies of the listed results; it does not discharge
their explicit hypotheses.
