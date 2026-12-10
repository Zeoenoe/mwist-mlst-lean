# Revised manuscript: 7/10 MWIST and (2/3 + 1/40,000,000) MLST

This repository accompanies the manuscript **Deterministic Approximation Algorithms
for Maximum Weight Internal and Maximum Leaf Spanning Trees**, version
`MWIST_07_and_MLST_23plus`. It is a **partial formalization**. Neither of
the two graph algorithms has a verified end-to-end polynomial-time theorem
for this version.

## Vertex-weighted internal spanning tree

| Manuscript step | Kernel-checked declaration |
| --- | --- |
| Degree objective and comparison with the optimal tree | [`tangent`, `objectiveComparison`](../MWISTMLST/Upgrade/Support.lean) |
| Ignore vertices that cannot be internal, then bound the optimum after normalization | [`fullDegreeTree`, `eligibleWeight_eq`, `normalizedOptLower`](../MWISTMLST/Upgrade/Preprocess.lean) |
| Existence of a stationary point and an extreme point of its degree-preserving slice; connectedness, polytope membership and degree preservation on its positive support | [`exists_stationary_point`](../MWISTMLST/Upgrade/Stationary.lean), [`exists_extreme_stationary`, `positiveSupport_spec`](../MWISTMLST/Upgrade/SparsePoint.lean) |
| From two covering forests to two covering spanning trees | [`twoTreeCover_of_forests`](../MWISTMLST/Upgrade/Stationary.lean) |
| From a real-splitting excess-degree polynomial to Bernoulli factors and the support-sized degree law | [`bernoulliFactors`, `degreeLaw_of_splits`](../MWISTMLST/Upgrade/DegreePolynomial.lean) |
| Support cancellation from a cover by two trees and the first-order comparison | [`coverCancellation`](../MWISTMLST/Upgrade/Support.lean) |
| AM-GM for Bernoulli failures; sensitivity to mean error; strict final constant | [`hit_le_success`, `hit_lipschitz`, `ratioCertificate`](../MWISTMLST/Upgrade/Internal.lean) |
| Scalar inequality for **all** positive integer arities and real excess degrees in the stated interval | [`scalarBound`](../MWISTMLST/Upgrade/Guarantee.lean) |
| Feasible degree range; edge marginal errors imply an excess-degree error bound | [`excessBox`, `matchedExcess`](../MWISTMLST/Upgrade/Matched.lean) |
| Marginal fitting and deterministic rounding on a supplied support | [`roundMatched_guarantee`](../MWISTMLST/Upgrade/Matched.lean) |

The last theorem constructs the parameters using `matchTreeMarginals` and the
output using `mwistDerand`. It proves that this output belongs to the **input**
graph's spanning trees and has weight at least 7/10 of that graph's integer
optimum. The graph used for fitting and sampling can be a proper subgraph.
The hypotheses include a stationary, degree-preserving fractional tree on a
connected support covered by two spanning trees, a support-sized Bernoulli
degree law, normalized weights, and the stated tolerance budgets.

[`rounding_of_forest_partition_and_real_roots`](../MWISTMLST/Upgrade/FromInput.lean) derives these inputs for a normalized graph from two explicit hypotheses: a forest partition on each relevant extreme support and real-rootedness for the weighted tree law. The proof chooses the extreme point by compactness and sets the tolerance from the graph size. It does not implement the polynomial-time stationary-point search.

### How the scalar certificate works

[`Scalar.lean`](../MWISTMLST/Upgrade/Scalar.lean) handles one Bernoulli
factor and excess degree at least 4 analytically. For smaller degrees the
certificate checks arities 2 through 13 separately. For arity at least 14,
it uses the exponential lower bound on the success probability and replaces
the arity in the correction term by 14. These are both lower bounds. This
partition differs from the manuscript; the inequality and constants do not.

The [generator](../scripts/generate_scalar_domains.py) chooses dyadic
subintervals using ordinary floating-point estimates. **These estimates are
not used as proofs.** The generated Lean files contain closed real intervals
covering the entire domain and use Mathlib's `dyadic_interval +kernel` to
verify each bound. A wrong split can make the build fail but cannot establish
a false inequality. The generator is not needed to build.

## Maximum leaf spanning tree

| Manuscript step | Kernel-checked declaration |
| --- | --- |
| Expansion of a triangle or square for every nonempty set of occupied ports | [`triangleExpansion`, `squareExpansion`](../MWISTMLST/Upgrade/LeafGain.lean) |
| Chain compression preserves the attainable leaf counts; a compressed connected graph with a branching vertex has at most $25\,OPT$ vertices | [`exists_connected_compression`, `lem_mlst_density`](../MWISTMLST/MLST/Compression.lean) |
| Core identity on an actual spanning tree and its consequence for an optimal tree | [`core_identity`, `opt_core_lower`](../MWISTMLST/Upgrade/CoreCount.lean) |
| Bottom-up cutting of the auxiliary group tree: preserves every edge label with multiplicity, bounds each emitted piece by $B$ and $16+17(B-1)$, and bounds the number of full pieces | [`GroupTree.cut_spec`, `GroupTree.fullPieceCount`](../MWISTMLST/Upgrade/GroupedCut.lean) |
| Executable subset enumeration returns an optimal tree, including on a singleton | [`mem_enumerateTrees`, `exactLeaves_spec`](../MWISTMLST/Upgrade/ExactLeaves.lean) |
| Charge for a bad square or triangle given the exchange counts | [`badSquareCharge`, `triangleCharge`](../MWISTMLST/Upgrade/LeafGain.lean) |
| Two-child price, three-child endpoint quadratics, harmonic bound for all arities at least 16 | [`twoChildPrice`, `ringPrice`, `threeEndpoint`, `largeArity`](../MWISTMLST/Upgrade/Pieces.lean) |
| Repair-loss arithmetic and the six-leaf bound for an eleven-vertex attachment | [`repairedSurplus`, `attachmentLeaves`](../MWISTMLST/Upgrade/Pieces.lean) |
| Combining the two cycle prices, including the case of no cycles, and the high-girth estimate | [`cycleCount`, `candidateGain`](../MWISTMLST/Upgrade/LeafGain.lean) |
| Selecting a best actual spanning tree from supplied candidates | [`bestTree_of_candidate_estimates`](../MWISTMLST/Upgrade/Candidates.lean) |

[`selectLeaves_spec`](../MWISTMLST/Upgrade/ExactLeaves.lean) verifies the branch at the manuscript's cutoff. At or below the cutoff it enumerates edge subsets, filters for spanning trees, and returns one with maximum leaf count; there is no supplied candidate family in this branch. Above the cutoff it compares the trees in a supplied list. The improved guarantee there is conditional on feasibility and the structural estimates in `GainData`; the code does not yet construct that list and those estimates from the graph.

## Not yet formalized in Lean

The entries below identify the mathematical source of each hypothesis and the step missing from this repository.

### MWIST: degree decomposition (literature corollary)

For the product-weighted spanning tree of a connected support graph $H$ on at least two vertices, the manuscript's *Vertex Degree Decomposition* lemma follows from the stability result of [Borcea, Brändén and Liggett, §3.4](https://arxiv.org/abs/0707.2340). Set the incident-edge variables to $t$ and the others to $1$. The resulting degree generating polynomial has only nonpositive real roots. It has a factor $t$ because every spanning tree meets the vertex. After removing that factor and normalizing at $t=1$, the remaining factors are Bernoulli generating polynomials. There are at most $\deg_H(v)-1$ of them, and zero-mean terms can be added without changing the law.

The remaining hypothesis is that the actual excess-degree polynomial of each vertex splits over the reals. [`degreeLaw_of_splits`](../MWISTMLST/Upgrade/DegreePolynomial.lean) excludes positive roots using the actual tree weights, pads to the support arity, and proves both identities in `SupportDegreeLaw`. The generic factorization is an identity for every value of the generating variable, not just an equality of means.

### MWIST: two-tree cover (manuscript lemma + classical theorem)

1. **Manuscript step.** For an extreme point of the degree-preserving slice of the spanning-tree polytope, the *Support sparsity* lemma proves that its positive support $H$ satisfies $|E_H(U)|\le 2(|U|-1)$ for every vertex set $U$ of size at least two. This is not a property of arbitrary connected supports.
2. **Classical step.** By [Nash-Williams, *Decomposition of Finite Graphs Into Forests* (1964)](https://doi.org/10.1112/jlms/s1-39.1.12), this inequality allows the edges of $H$ to be partitioned into two forests. Since $H$ is connected, each forest extends to a spanning tree of $H$. The two trees cover every support edge; they need not be edge-disjoint.

The manuscript uses the sparsity bound directly in *Weighted Cancellation* via Kruskal's algorithm. Lean now verifies extension of the two forests to covering trees and cancellation from those trees. The rank count proving sparsity and the use of Nash-Williams to produce the two forests remain unformalized.

### MLST: candidate-tree estimates (manuscript-specific)

The [`largeCase` hypothesis](../MWISTMLST/Upgrade/Candidates.lean) requires the estimates in `GainData` for the **same** reduced instance, optimum and candidate family if its best tree falls below the claimed ratio. No cited theorem supplies that package.

| Step not yet formalized | Source and scope |
| --- | --- |
| Reduction and lifting | Degree-two chain compression and its leaf-density bound are verified. The manuscript also uses the diamond and blossom reductions of [Bonsma and Zickfeld](https://arxiv.org/abs/0707.2760); these and the lift through the combined reductions remain to be verified. |
| Grouped pieces, branching and four-arm stars | The cut on a supplied auxiliary tree is verified. Building that tree from every rooted comparison tree, proving that the pieces induce an admissible cover, the full strengthened scoring bounds and four-arm-star forcing are not yet verified. The old local-scoring proof imposed an extra condition: a covered neighbor of the global root had to choose that root as parent. The revised piece definition does not impose this condition. |
| Short cycles, repair and ports | The manuscript's *Repair and port witnesses* and *Port comparison* lemmas relate exchanges in the labeled quotient to the candidate trees. Lean checks the local port cases and charge arithmetic, not that graph-level comparison. |
| High-girth candidate | [Mafuta, Mukwembi, Munyira and Rodrigues](https://doi.org/10.4134/BKMS.b210738) give a leaf bound for graphs of minimum degree at least three and girth at least five. Constructing a graph to which that bound applies and transferring the bound back to a candidate are the manuscript's *High-Girth Completion* argument. |

**Algorithmic scope.** For MWIST the existential proof of stationarity and extremality is not the manuscript's polynomial-time construction. Bit complexity and the complete implementation remain unverified. For MLST the small-instance enumeration is executable and proved exact; large-instance candidate generation and the end-to-end time bound remain unverified.

## Reproduce

```sh
lake exe cache get
lake build
lake env lean MWISTMLST/AxiomCheck.lean
```

The audit checks transitive Lean axiom dependencies, allowing only
`propext`, `Classical.choice`, and `Quot.sound`. Hypotheses listed in
the theorem signatures are still hypotheses, regardless of the axiom audit.
