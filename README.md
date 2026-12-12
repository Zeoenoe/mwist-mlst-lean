# MWIST and MLST in Lean 4

This repository accompanies *Deterministic Approximation Algorithms for Maximum
Weight Internal and Maximum Leaf Spanning Trees*. The [proof map](docs/revised-proof-map.md)
links the manuscript to the Lean declarations for both problems.

## MWIST: the 7/10 approximation

**All the paper-specific mathematical arguments needed for the MWIST
$7/10$ approximation guarantee are formalized in Lean.** For every finite
connected simple graph with nonnegative real vertex weights,
[`mwist_seven_tenths`](MWISTMLST/Upgrade/InputGuarantee.lean#L100) proves
that the output is a spanning tree of the input graph and that

$$
w(I(T)) \ge \frac{7}{10}\,\mathrm{OPT}_{\mathrm{int}}.
$$

This theorem has no LP solver or running-time hypothesis. The separate
[rational algorithm](MWISTMLST/Upgrade/MWISTCost.lean#L46) also has a
polynomial operation bound under the [cost assumptions below](#mwist-external-results-and-cost-assumptions).
The [MLST results](#mlst-verified-results-and-remaining-hypotheses) have a different scope.

### MWIST proofs checked in Lean

| Step | What the proof establishes |
| --- | --- |
| 1. Normalize the weights | [Filter vertices and normalize](MWISTMLST/Upgrade/InputGuarantee.lean#L53), [recover the original optimum](MWISTMLST/Upgrade/InputGuarantee.lean#L81), and handle zero eligible weight and small graphs. |
| 2. Optimize the concave objective | [Compare with an optimal tree](MWISTMLST/Upgrade/Support.lean#L49), [bound the gradient error](MWISTMLST/Upgrade/FWIterations.lean#L19), and prove [progress and termination](MWISTMLST/Upgrade/FWIterations.lean#L81) using the [maximum-weight tree algorithm](MWISTMLST/Upgrade/RankAlgorithm.lean#L92). |
| 3. Preserve the degrees | Prove [both directions of the rooted LP projection](MWISTMLST/Upgrade/RootProjection.lean#L62) and [extremality after fixing the coordinates](MWISTMLST/Upgrade/CoordinateLP.lean#L76). Bound the [number and bit lengths of the LP answers](MWISTMLST/Upgrade/OracleTrace.lean#L46). |
| 4. Prove support sparsity | Combine [restricted tight rows](MWISTMLST/Upgrade/ExtremeKernel.lean#L76) and [column independence](MWISTMLST/Upgrade/ExtremeKernel.lean#L25) to bound the number of [support edges inside any nonempty vertex set](MWISTMLST/Upgrade/SupportCount.lean#L108). |
| 5. Compare the sparse support with a tree | [Weighted cancellation](MWISTMLST/Upgrade/SparseRounding.lean#L28) follows by greedy comparison. The proof does not assume a two-forest decomposition. |
| 6. Fit the edge marginals | Prove the [marginal error guarantee](MWISTMLST/Upgrade/ScanCircuit.lean#L110) and [bounds on the parameter sizes](MWISTMLST/Upgrade/MatchingBits.lean#L47). |
| 7. Analyze the tree distribution | Derive the [degree law](MWISTMLST/Upgrade/DegreeRoots.lean#L61) from the [weighted matrix-tree identity](MWISTMLST/Upgrade/WeightedMatrixTree.lean#L36) and [Bernoulli factorization](MWISTMLST/Upgrade/DegreePolynomial.lean#L29). Verify the [scalar inequality](MWISTMLST/Upgrade/Guarantee.lean#L23) and the [final constant](MWISTMLST/Upgrade/Internal.lean#L52). |
| 8. Derandomize | Express [conditional expectations as determinant queries](MWISTMLST/Upgrade/CompletionDet.lean#L49) and prove that [integer comparisons](MWISTMLST/Upgrade/IntegerDecision.lean#L63) and [fixed-width comparisons](MWISTMLST/Upgrade/ConditionalBits.lean#L40) give the same decisions. |
| 9. Compose the algorithm | Check [all reachable determinant queries](MWISTMLST/Upgrade/ReachableQueries.lean#L90) and prove the [output, ratio and polynomial charge bound for the same run](MWISTMLST/Upgrade/MWISTCost.lean#L46). |

### MWIST: external results and cost assumptions

We cite the following standard results rather than formalizing their
general running-time proofs. They justify the individual operations,
not the cost of an entire MWIST iteration.

| Standard result | Reference | Use in MWIST |
| --- | --- | --- |
| Exact optimization of rational linear programs in polynomial bit time | Khachiyan's theorem in [Nemirovski, *Introduction to Linear Optimization*, slide 464](https://www2.isye.gatech.edu/~nemirovs/OPTITR2024.pdf#page=464) | Return the optimal value of each coordinate LP, as specified by [`ValueOracle`](MWISTMLST/Upgrade/RatCoordinates.lean#L22). |
| Integer addition, subtraction, multiplication and division with remainder | Shoup, [*A Computational Introduction to Number Theory and Algebra*, section 3.3](https://shoup.net/ntb/ntb-v0.pdf#page=55) | Arithmetic on rational numerators and denominators, comparisons, packing and extraction. |
| Connected components by depth-first search in linear graph time | Sedgewick and Wayne, [*Algorithms*, 4th ed., section 4.1, `CC`](https://algs4.cs.princeton.edu/code/javadoc/edu/princeton/cs/algs4/CC.html) | Evaluate graphic rank by counting components, including isolated vertices. |

The [six cost fields](MWISTMLST/Upgrade/RunCertificate.lean#L18) and the
[rank and comparison cost](MWISTMLST/Upgrade/MWISTCost.lean#L46) are explicit
hypotheses of the cost theorem. Lean proves how these bounds compose.
It does not derive the cost of a particular solver, data structure or
runtime from machine instructions.

| Cost parameter | Work covered by the assumption |
| --- | --- |
| `setup` | Input preparation, weight normalization and initialization. |
| `fw` | Scalar arithmetic and data handling in one conditional-gradient pass. |
| `coordinate` | Encoding and solving one rational coordinate LP. |
| `overhead` | Preparing a determinant query and extracting the result. |
| `matching` | Scanning the support and updating the edge parameters. |
| `branching` | Maintaining the forced and forbidden edge sets and selecting the next branch. |
| `b` | One graphic-rank query or comparison in the greedy tree algorithm. |

The [cost proof](docs/mwist-cost.md) separately counts the tree scans,
determinant circuits and conditional comparisons. Some results with
[published precedents](docs/revised-proof-map.md#mwist-literature-and-proof-dependencies)
are also checked here: the [graphic rank inequalities](MWISTMLST/Upgrade/GraphicRank.lean#L105)
and their [converse](MWISTMLST/Upgrade/RankGreedy.lean#L71), the support
bound in step 4, and the degree law in step 7. The
[Bird determinant algorithm](https://doi.org/10.1016/j.ipl.2011.08.006)
uses [Mathlib's correctness theorem](MWISTMLST/Upgrade/BirdCost.lean#L55).
The [MWIST audit](MWISTMLST/MWISTAudit.lean) checks transitive axiom
dependencies; the external references are not new Lean axioms.

## MLST: verified results and remaining hypotheses

For Maximum Leaf Spanning Tree, the ordinary LP rounding result holds for
connected simple graphs with at least three vertices. The improved
$2/3+1/40{,}000{,}000$ guarantee remains conditional for large instances.

The [grouped cut](MWISTMLST/Upgrade/AuxiliaryGroups.lean) starts from an actual rooted spanning tree and partitions its edges into connected blocks with checked size and count bounds. It does not assume an auxiliary tree as input.

**MLST: from the graph to a repaired tree.** For every positive integral piece budget $B$, [`graph_lp_gain`](MWISTMLST/Upgrade/ScoreTheorem.lean) proves that there exist an optimal comparison tree $T$, a root, a maximizing LP vector, and a tree $U$ of the input graph with

$$
|L(U)|\ \ge\ \mathrm{LP}_r^*\ \ge
\frac{2}{3}\mathrm{OPT}+\frac{2}{9}
+\frac{1}{1800}\sum_v(\deg_T(v)-3)_+-\frac{2(n-1)}{B}.
$$

The [expected score](MWISTMLST/Upgrade/ScoreTheorem.lean) holds for **every feasible vector**, with the same order for wins, cross-piece bonuses and repair. No local arity bound is an input. This is an existence and score proof, not an efficient implementation for finding that order.

**What is conditional.** [`select_reduced`](MWISTMLST/Upgrade/ReducedProof.lean) verifies exact small-instance selection. In the large branch, [`Portfolio.bounds`](MWISTMLST/Upgrade/StarSystem.lean) proves the low-leaf, branch, degree-two and star estimates. The caller still supplies reduction and star data, cycle comparisons and completion data. The [proof map](docs/revised-proof-map.md) gives the precise boundary; these graph constructions and the polynomial running time do not follow from the ordinary LP guarantee.

### MLST results from the literature not formalized here

| Result used from the literature | Source and scope |
| --- | --- |
| Two-terminal diamond and blossom reductions | Bonsma and Zickfeld, [Fig. 25 and Lemma 7](https://arxiv.org/pdf/0707.2760#page=20), rules F1 and F2. |
| Leaf bound after reduction | Bonsma and Zickfeld, [Theorem 1](https://arxiv.org/pdf/0707.2760#page=2), for connected simple graphs on at least two vertices with neither a 2-necklace nor a 2-blossom. |
| Leaves in high-girth graphs | [Mafuta et al. (2025), Thm. 1](https://doi.org/10.4134/BKMS.b210738), for connected simple graphs of minimum degree at least three and girth at least five. |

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
