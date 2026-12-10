# MWIST and MLST in Lean 4

Lean proofs accompanying *Deterministic Approximation Algorithms for Maximum
Weight Internal and Maximum Leaf Spanning Trees*. The [proof map](docs/revised-proof-map.md)
lists the verified lemmas, their hypotheses, and the parts of the paper not yet formalized.

| Problem | What Lean verifies |
| --- | --- |
| Maximum Weight Internal Spanning Tree | On a normalized input, Lean proves existence of a stationary extreme point of a degree-preserving slice. The [$7/10$ rounding theorem](MWISTMLST/Upgrade/FromInput.lean) still requires a two-forest partition of its positive support and real-rootedness of the excess-degree polynomials. |
| Maximum Leaf Spanning Tree | Lean verifies [exact enumeration](MWISTMLST/Upgrade/ExactLeaves.lean) for the small branch, [chain compression and leaf density](MWISTMLST/MLST/Compression.lean), the [core counting identity](MWISTMLST/Upgrade/CoreCount.lean), and [local port and gain estimates](MWISTMLST/Upgrade/LeafGain.lean). The $(2/3+1/40{,}000{,}000)$ guarantee for the large branch still requires the candidate construction and its structural estimates. |

Neither polynomial-time algorithm is yet verified end to end for arbitrary input graphs.

## Not yet formalized in Lean

| Hypothesis of the Lean theorem | Mathematical source |
| --- | --- |
| MWIST: real-rootedness for weighted trees | A corollary of [Borcea, Brändén and Liggett, §3.4](https://arxiv.org/abs/0707.2340). The [Bernoulli factorization from real-rootedness](MWISTMLST/Upgrade/DegreePolynomial.lean) is verified here. |
| MWIST: cover of the support by two spanning trees | The manuscript's *Support sparsity* lemma supplies the density bound required by [Nash-Williams' forest decomposition theorem](https://doi.org/10.1112/jlms/s1-39.1.12). |
| MLST: structural estimates for the candidate trees | These depend on the manuscript's construction and analysis. The cited leaf bounds are inputs to that argument, not proofs of the candidate estimates. |

The [proof map](docs/revised-proof-map.md#not-yet-formalized-in-lean) gives the precise dependencies. This is a statement about Lean coverage, not a list of open mathematical problems.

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
