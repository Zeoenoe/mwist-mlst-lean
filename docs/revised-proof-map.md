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
| Weighted matrix-tree identity on the LP's tree family; nonreal parameters give nonsingular marked Gram matrices | [`weighted_matrix_tree`](../MWISTMLST/Upgrade/WeightedMatrixTree.lean), [`marked_gram_det_ne_zero`](../MWISTMLST/Upgrade/GramPencil.lean) |
| Real-rooted excess-degree polynomial on every connected positively weighted tree instance with at least two vertices; support-sized degree law | [`excessPGF_splits`, `weightedTreeDegreeLaw`](../MWISTMLST/Upgrade/DegreeRoots.lean), [`bernoulliFactors`](../MWISTMLST/Upgrade/DegreePolynomial.lean) |
| Tight-set uncrossing, chain blocks and the number of blocks meeting a column restriction, for a monotone submodular rank bound | [`tight_union_inter`, `tight_block`, `restricted_tight_block_count`](../MWISTMLST/Upgrade/TightChain.lean) |
| Exact bit bounds for matching parameters and the mass of every completion branch; the actual scan budget at the manuscript tolerance is bounded by a polynomial in the graph size | [`matchingPasses_parameter_bits`](../MWISTMLST/Upgrade/MatchingBits.lean), [`matchingBranch_bits`, `manuscript_matching_fuel`](../MWISTMLST/Upgrade/MassBits.lean) |
| Forced/forbidden tree mass as a polynomial determinant coefficient, and conditional expectation with one shared denominator and two queries per edge | [`completionDet_eq`, `conditionalExpectation_det_queries`](../MWISTMLST/Upgrade/CompletionDet.lean) |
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

[`rounding_of_forest_partition`](../MWISTMLST/Upgrade/FromInput.lean) derives these inputs for a normalized graph using only the forest-partition hypothesis on its extreme support. The proof chooses the extreme point by compactness and sets the tolerance from the graph size. It does not implement the polynomial-time stationary-point search.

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
| Force disjoint stars in the given graph while retaining all original noncenter leaves; four arms at originally nonleaf centers give excess branching on another **optimal** tree | [`forceDisjointStars`, `forceFourArms_on_optimum`](../MWISTMLST/Upgrade/ForceForest.lean) |
| From an actual rooted spanning tree: orient all its edges, group children in batches of 16, build the auxiliary tree, cut connected blocks, preserve every edge with multiplicity, and bound sizes and count | [`rootedGroups_of_tree`](../MWISTMLST/Upgrade/RootedGroups.lean), [`GroupTree.cut_spanning_tree`](../MWISTMLST/Upgrade/AuxiliaryGroups.lean) |
| Executable subset enumeration returns an optimal tree, including on a singleton | [`mem_enumerateTrees`, `exactLeaves_spec`](../MWISTMLST/Upgrade/ExactLeaves.lean) |
| Charge for a bad square or triangle given the exchange counts | [`badSquareCharge`, `triangleCharge`](../MWISTMLST/Upgrade/LeafGain.lean) |
| Two-child price, three-child endpoint quadratics, harmonic bound for all arities at least 16 | [`twoChildPrice`, `ringPrice`, `threeEndpoint`, `largeArity`](../MWISTMLST/Upgrade/Pieces.lean) |
| Repair-loss arithmetic and the six-leaf bound for an eleven-vertex attachment | [`repairedSurplus`, `attachmentLeaves`](../MWISTMLST/Upgrade/Pieces.lean) |
| Combining the two cycle prices, including the case of no cycles, and the high-girth estimate | [`cycleCount`, `candidateGain`](../MWISTMLST/Upgrade/LeafGain.lean) |
| Selecting a best actual spanning tree from supplied candidates | [`bestTree_of_candidate_estimates`](../MWISTMLST/Upgrade/Candidates.lean) |

[`selectLeaves_spec`](../MWISTMLST/Upgrade/ExactLeaves.lean) verifies the branch at the manuscript's cutoff. At or below the cutoff it enumerates edge subsets, filters for spanning trees, and returns one with maximum leaf count; there is no supplied candidate family in this branch. Above the cutoff it compares the trees in a supplied list. The improved guarantee there is conditional on feasibility and the structural estimates in `GainData`; the code does not yet construct that list and those estimates from the graph.

## Not yet formalized in Lean

The entries below identify the mathematical source of each hypothesis and the step missing from this repository.

The degree-decomposition entry is now verified rather than assumed. The proof above uses a weighted determinant directly, not a formalization of the full multivariate stability theorem of [Borcea, Brändén and Liggett](https://arxiv.org/abs/0707.2340). See the [vendored source and license](../MWISTMLST/Vendor/README.md) for the incidence-minor results used by the determinant proof.

### MWIST: two-tree cover (manuscript lemma + classical theorem)

1. **Manuscript step.** For an extreme point of the degree-preserving slice of the spanning-tree polytope, the *Support sparsity* lemma proves that its positive support $H$ satisfies $|E_H(U)|\le 2(|U|-1)$ for every vertex set $U$ of size at least two. This is not a property of arbitrary connected supports.
2. **Classical step.** By [Nash-Williams, *Decomposition of Finite Graphs Into Forests* (1964)](https://doi.org/10.1112/jlms/s1-39.1.12), this inequality allows the edges of $H$ to be partitioned into two forests. Since $H$ is connected, each forest extends to a spanning tree of $H$. The two trees cover every support edge; they need not be edge-disjoint.

Lean verifies the tight-chain block count, extension of the two forests to covering trees, and cancellation from those trees. It does not yet derive the independent-column count on the actual extreme slice, or invoke a checked forest-partition theorem on that support.

### MLST: candidate-tree estimates (manuscript-specific)

The [`largeCase` hypothesis](../MWISTMLST/Upgrade/Candidates.lean) requires the estimates in `GainData` for the **same** reduced instance, optimum and candidate family if its best tree falls below the claimed ratio. No cited theorem supplies that package.

| Step not yet formalized | Source and scope |
| --- | --- |
| Reduction and lifting | Degree-two chain compression and its leaf-density bound are verified. The manuscript also uses the diamond and blossom reductions of [Bonsma and Zickfeld](https://arxiv.org/abs/0707.2760); these and the lift through the combined reductions remain to be verified. |
| Grouped pieces, branching and four-arm stars | The connected grouped cut is verified on simple graphs, as is forcing disjoint stars **in the given graph**. The lift of stars from the simplified core, the translation to all rooted LP piece constraints and scores (including labeled parallel-edge quotients), and the full strengthened scoring bounds remain unverified. The old local-scoring proof imposed an extra condition on covered neighbors of the global root that the revised piece definition does not impose. |
| Short cycles, repair and ports | The manuscript's *Repair and port witnesses* and *Port comparison* lemmas relate exchanges in the labeled quotient to the candidate trees. Lean checks the local port cases and charge arithmetic, not that graph-level comparison. |
| High-girth candidate | [Mafuta, Mukwembi, Munyira and Rodrigues](https://doi.org/10.4134/BKMS.b210738) give a leaf bound for graphs of minimum degree at least three and girth at least five. Constructing a graph to which that bound applies and transferring the bound back to a candidate are the manuscript's *High-Girth Completion* argument. |

**Algorithmic scope.** The matching parameters have a proved linear-in-rounds bit bound, and conditioning has a proved determinant query formula. This is not a bit-cost analysis of the determinant algorithm or an implementation of stationary/extreme-point search. For MLST the small-instance enumeration is executable and proved exact; large-instance candidate generation and the end-to-end time bound remain unverified.

## Reproduce

```sh
lake exe cache get
lake build
lake env lean MWISTMLST/AxiomCheck.lean
```

The audit checks transitive Lean axiom dependencies, allowing only
`propext`, `Classical.choice`, and `Quot.sound`. Hypotheses listed in
the theorem signatures are still hypotheses, regardless of the axiom audit.
