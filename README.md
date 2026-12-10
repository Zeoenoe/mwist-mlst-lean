# MWIST and MLST in Lean 4

Lean proofs accompanying *Deterministic Approximation Algorithms for Maximum
Weight Internal and Maximum Leaf Spanning Trees*. The [proof map](docs/revised-proof-map.md)
lists the verified lemmas, their hypotheses, and the parts of the paper not yet formalized.

| Problem | What Lean verifies |
| --- | --- |
| Maximum Weight Internal Spanning Tree | On a normalized input the [$7/10$ rounding theorem](MWISTMLST/Upgrade/FromInput.lean) now requires only the two-forest partition of the extreme support as its remaining structural hypothesis. The [weighted-tree excess-degree polynomial splits over the reals](MWISTMLST/Upgrade/DegreeRoots.lean) without a real-rootedness assumption. |
| Maximum Leaf Spanning Tree | Lean verifies [exact enumeration](MWISTMLST/Upgrade/ExactLeaves.lean) for the small branch, [chain compression and leaf density](MWISTMLST/MLST/Compression.lean), the [core counting identity](MWISTMLST/Upgrade/CoreCount.lean), and [local port and gain estimates](MWISTMLST/Upgrade/LeafGain.lean). The $(2/3+1/40{,}000{,}000)$ guarantee for the large branch still requires the candidate construction and its structural estimates. |

The [grouped cut](MWISTMLST/Upgrade/AuxiliaryGroups.lean) starts from an actual rooted spanning tree and partitions its edges into connected blocks with checked size and count bounds. It does not assume an auxiliary tree as input. Neither polynomial-time algorithm is yet verified end to end for arbitrary input graphs.

**MLST: from the graph to the ordinary LP.** For every connected simple graph on at least three vertices, [`attained_opt_comparison`](MWISTMLST/Upgrade/PieceOpt.lean) gives a root and an attained ordinary LP optimum, bounded below by an actual maximum-leaf tree. The [finite weighted order](MWISTMLST/Upgrade/PieceRace.lean) now yields exact first-claim and two-stage probabilities, [within-piece expected surplus](MWISTMLST/Upgrade/PieceHarmonic.lean), and a [two-child witness bound](MWISTMLST/Upgrade/TwoClaims.lean). A [full order of the positive LP columns](MWISTMLST/Upgrade/ColumnOrder.lean) gives a repaired tree of the input graph. These statements do not yet give the strengthened expected score at every vertex, the short-cycle comparison on the quotient, or the improved ratio for an arbitrary input graph.

For the same maximizing LP vector, [`optimal_lp_and_tree`](MWISTMLST/Upgrade/HarmonicTree.lean) also certifies the **net within-piece score on an actual output tree**. This score omits cross-piece bonuses and cannot be replaced by the ordinary LP objective.

## 没有形式化的已有定理

| Result used from the literature | Source and scope |
| --- | --- |
| MWIST: sparsity of an extreme support; partition into two forests | [Goemans (2006), Thm. 6 and the paragraph after Thm. 7](https://math.mit.edu/~goemans/PAPERS/bmst-focs06.pdf#page=4); [Nash-Williams (1964)](https://doi.org/10.1112/jlms/s1-39.1.12). The extension from forests to spanning trees is already checked. |
| MLST: two-terminal diamond and blossom reductions; leaves after reduction | Bonsma & Zickfeld, [Fig. 25 and Lemma 7](https://arxiv.org/pdf/0707.2760#page=20) for F1/F2; [Thm. 1](https://arxiv.org/pdf/0707.2760#page=2) for the leaf bound in graphs with neither a 2-necklace nor a 2-blossom. |
| MLST: leaves in high-girth graphs | [Mafuta et al. (2025), Thm. 1](https://doi.org/10.4134/BKMS.b210738), for connected simple graphs of minimum degree at least three and girth at least five. |

The [proof map](docs/revised-proof-map.md) distinguishes these published inputs from the manuscript's own candidate construction, lifting arguments and bit-complexity analysis. The latter are not consequences of the cited theorems alone.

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
