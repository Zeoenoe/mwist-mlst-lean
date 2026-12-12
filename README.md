# MWIST and MLST in Lean 4

Lean proofs accompanying *Deterministic Approximation Algorithms for Maximum
Weight Internal and Maximum Leaf Spanning Trees*. The [proof map](docs/revised-proof-map.md)
lists the verified lemmas, their hypotheses, and the parts of the paper not yet formalized.

| Problem | What Lean verifies |
| --- | --- |
| Maximum Weight Internal Spanning Tree | [`mwist_seven_tenths`](MWISTMLST/Upgrade/InputGuarantee.lean) proves the $7/10$ guarantee for connected simple graphs with nonnegative real vertex weights. The [rational algorithm and cost proof](docs/mwist-cost.md) verify bounded search, matrix queries and a polynomial operation bound relative to priced primitives. |
| Maximum Leaf Spanning Tree | [Ordinary LP rounding](MWISTMLST/Upgrade/ScoreTheorem.lean) is proved for arbitrary connected simple graphs with at least three vertices. The [improved selector guarantee](MWISTMLST/Upgrade/ReducedProof.lean) of $2/3+1/40{,}000{,}000$ is conditional in the large branch. |

The [grouped cut](MWISTMLST/Upgrade/AuxiliaryGroups.lean) starts from an actual rooted spanning tree and partitions its edges into connected blocks with checked size and count bounds. It does not assume an auxiliary tree as input.

**MLST: from the graph to a repaired tree.** For every positive integral piece budget $B$, [`graph_lp_gain`](MWISTMLST/Upgrade/ScoreTheorem.lean) proves that there exist an optimal comparison tree $T$, a root, a maximizing LP vector, and a tree $U$ of the input graph with

$$
|L(U)|\ \ge\ \mathrm{LP}_r^*\ \ge
\frac{2}{3}\mathrm{OPT}+\frac{2}{9}
+\frac{1}{1800}\sum_v(\deg_T(v)-3)_+-\frac{2(n-1)}{B}.
$$

The [expected score](MWISTMLST/Upgrade/ScoreTheorem.lean) holds for **every feasible vector**, with the same order for wins, cross-piece bonuses and repair. No local arity bound is an input. This is an existence and score proof, not an efficient implementation for finding that order.

**What is conditional.** [`select_reduced`](MWISTMLST/Upgrade/ReducedProof.lean) verifies exact small-instance selection. In the large branch, [`Portfolio.bounds`](MWISTMLST/Upgrade/StarSystem.lean) proves the low-leaf, branch, degree-two and star estimates. The caller still supplies reduction and star data, cycle comparisons and completion data. The [proof map](docs/revised-proof-map.md) gives the precise boundary; these graph constructions and the polynomial running time do not follow from the ordinary LP guarantee.

## MWIST: references and scope

The [proof map](docs/revised-proof-map.md#mwist-literature-and-proof-dependencies)
records four literature results. The graphic rank characterization (Edmonds)
and the required support bound (related to Goemans) are proved in Lean.
Greedy comparison replaces the Nash-Williams forest decomposition.
The [rational run](MWISTMLST/Upgrade/RunCertificate.lean) uses a
polynomial number of rational LP calls and explicitly accounts for the
determinant and comparison circuits. The LP implementation and the cost
of the other primitives are not verified machine code. No external
optimization theorem is a Lean axiom.

## MLST: literature results not yet formalized

| Result used from the literature | Source and scope |
| --- | --- |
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
lake env lean MWISTMLST/MWISTAudit.lean
```

Import `MWISTMLST` for the proof library. The [input-level MWIST audit](MWISTMLST/MWISTAudit.lean)
and the [component audit](MWISTMLST/AxiomCheck.lean) check transitive axiom
dependencies. Explicit theorem hypotheses are visible in the theorem statements.
