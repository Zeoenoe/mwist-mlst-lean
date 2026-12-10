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

The degree law is **already checked** by a weighted determinant proof. The
alternative route uses spanning-tree stability from [Borcea, Brändén &
Liggett, §3.4](https://arxiv.org/abs/0707.2340). See the [vendored source and
license](../MWISTMLST/Vendor/README.md) for the incidence-minor results.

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
| From a fixed ordered cover to an actual tree: select first parents, count distinct winning pieces, retain the unmarked forest and complete it; obtain one ordinary candidate attaining at least the mean net score for any finite order law | [`PieceOrder.ofCover`, `gateScore_le`, `scoredCandidate`, `scoredCandidate_mean`](../MWISTMLST/Upgrade/OrderRepair.lean) |
| Simultaneous bound on ordinary branching and on labeled square witnesses lost during repair | [`PieceOrder.labeledRepairWithWitnesses`](../MWISTMLST/Upgrade/OrderRepair.lean) |
| Lift a quotient tree with specified physical edge labels through a forest spanning each contraction block; retain the surviving witness edges and count ordinary and block contributions on one tree of the original graph | [`expandQuotientTree`, `PieceOrder.expandedCandidate`](../MWISTMLST/Upgrade/ExpandTree.lean) |
| Repair-loss arithmetic and the six-leaf bound for an eleven-vertex attachment | [`repairedSurplus`, `attachmentLeaves`](../MWISTMLST/Upgrade/Pieces.lean) |
| Combining the two cycle prices, including the case of no cycles, and the high-girth estimate | [`cycleCount`, `candidateGain`](../MWISTMLST/Upgrade/LeafGain.lean) |
| Selecting a best actual spanning tree from supplied candidates | [`bestTree_of_candidate_estimates`](../MWISTMLST/Upgrade/Candidates.lean) |
| From the arcs of an actual rooted tree to a grouped feasible cover of the original simple graph, preserving local degree credits | [`routedPartition`](../MWISTMLST/Upgrade/AuxiliaryGroups.lean), [`comparisonCover`](../MWISTMLST/Upgrade/PieceLP.lean) |
| Attained optimum of the ordinary rooted LP compared with a maximum-leaf tree; neither is supplied as a premise | [`ordinary_opt_comparison`](../MWISTMLST/Upgrade/PieceComparison.lean), [`attained_opt_comparison`](../MWISTMLST/Upgrade/PieceOpt.lean) |
| Weighted sampling without replacement; first-claim and two-stage probabilities; expected children and mark probability | [`first_probability`, `two_stage`](../MWISTMLST/Upgrade/PieceRace.lean), [`assigned_mean`, `mark_mean`](../MWISTMLST/Upgrade/PieceExpected.lean) |
| Expected within-piece surplus for every arity; large-arity price; a concrete two-child within/across witness score; high-active-mass ordinary price | [`within_lower`, `column_large`](../MWISTMLST/Upgrade/PieceHarmonic.lean), [`column_two`](../MWISTMLST/Upgrade/TwoClaims.lean), [`high_mass_score`, `medium_harmonic`](../MWISTMLST/Upgrade/OrdinaryScores.lean) |
| Attain a specified payoff's mean and repair that same order of positive graph LP columns | [`attainable_repair`](../MWISTMLST/Upgrade/ColumnOrder.lean) |
| Sum within-piece expected surplus minus the mark penalty, identify the wins and marks with the first-cover repair, and certify that bound on an actual tree for the same maximizing LP vector | [`net_harmonic`](../MWISTMLST/Upgrade/HarmonicScore.lean), [`harmonic_tree`, `optimal_lp_and_tree`](../MWISTMLST/Upgrade/HarmonicTree.lean) |

**Ordinary LP comparison is not a rounding guarantee.** Write $K$ for the optimal leaf count and $J(T)=\sum_v(\deg_T(v)-3)_+$. For $n\ge3$ and $B>0$, some maximum-leaf tree $T$ and some root have an attained ordinary LP value at least

$$
\frac23 K+\frac29+\frac{J(T)}{1800}-\frac{2(n-1)}B .
$$

This is a lower bound on the **LP objective**, not the leaf count of an output tree. For the same maximizing vector $y$, the repaired tree has at least $1+\sum_{v,f}y_f(k_f(v)-H_{k_f(v)})-2Y_r$ leaves, where $H_0=0$, $H_k=\sum_{j=1}^k 1/j$, and $Y_r$ is the total mass of pieces rooted away from $r$. This bound counts only within-piece branching. Both the score and the marks refer to the same finite order; no independence of child assignments is assumed. The separate two-child bound uses actual witness children offered by earlier pieces. A full ordinary rounding proof still needs the strengthened cross-piece bounds and their aggregation, not just the within-piece bound.

[`selectLeaves_spec`](../MWISTMLST/Upgrade/ExactLeaves.lean) verifies the branch at the manuscript's cutoff. At or below the cutoff it enumerates edge subsets, filters for spanning trees, and returns one with maximum leaf count; there is no supplied candidate family in this branch. Above the cutoff it compares the trees in a supplied list. The improved guarantee there is conditional on feasibility and the structural estimates in `GainData`; the code does not yet construct that list and those estimates from the graph.

**What the repair theorem starts from.** Number the pieces of a nonempty ordered cover. Each covered nonroot has a parent edge in its piece, pointing to its root or another covered vertex at smaller depth. The first such piece determines the parent; there is no condition forcing neighbors of the global root to choose it. An unmarked tail points to a sink or decreases the pair (first-cover index, depth). These retained arcs are a forest. Complete it inside each proposal component, then to a spanning tree of the graph.

For any fixed order with $Z$ marks, the ordinary tree has at least $1+U-2Z$ leaves, where $U$ counts the realized within-piece and successful distinct-second-piece scores (the non-light contribution in Lean uses the positive part of child count minus one, which dominates the signed score). For square witnesses, at most $2Z$ witness centers can lose one of their proposed edges. This does not claim that the LP attains a given expected score or that finding the order is polynomial.

**What lifting verifies.** Supply an original-graph forest whose components are exactly the contraction blocks, and one physical edge for each chosen quotient edge. Their union is a spanning tree of the original graph: the quotient tree connects the blocks, and any cycle using an external edge would contradict that edge being a bridge in the quotient tree. `expandedCandidate` counts the actual degree surplus outside the ordinary singleton blocks and retains both physical edges of every surviving witness on that same tree. Instantiating the internal paths and identifying this degree sum with the separate triangle/square port certificates remain manuscript-specific obligations.

## 没有形式化的已有定理

| Published input | Where it applies |
| --- | --- |
| [Goemans, *Minimum Bounded Degree Spanning Trees* (FOCS 2006), Thm. 6](https://math.mit.edu/~goemans/PAPERS/bmst-focs06.pdf#page=4) | For a basic feasible point of the degree-bounded tree relaxation, the support satisfies $\lvert E_H(U)\rvert\le 2\lvert U\rvert-3$ for $\lvert U\rvert\ge2$. In the degree-preserving slice, use upper bounds $\mu_v$: their sum is $2(n-1)$, exactly the sum of the fractional degrees, so all are tight. The rank argument uses the tight constraint rows, not integrality of their right-hand sides. Lean checks tight-chain counting, not this full rank argument. |
| [Nash-Williams, *Decomposition of Finite Graphs Into Forests* (1964)](https://doi.org/10.1112/jlms/s1-39.1.12) | The weaker bound $\lvert E_H(U)\rvert\le2(\lvert U\rvert-1)$ suffices to partition the edges into two forests. Goemans explicitly makes this deduction after Thm. 7. Extending these forests to two covering trees of a connected support **is** kernel-checked. |
| [Bonsma & Zickfeld, Fig. 25 and Lemma 7](https://arxiv.org/pdf/0707.2760#page=20) | For their two-terminal diamond/blossom rules F1/F2, $(G,k)$ is a yes-instance exactly when $(G',k-1)$ is. This concerns those two local reductions, not the entire preprocessing and lifting sequence in this manuscript. |
| [Bonsma & Zickfeld, Thm. 1](https://arxiv.org/pdf/0707.2760#page=2) | For a connected simple graph on at least two vertices without a 2-necklace or 2-blossom, there are at least $(N+4)/3$ leaves, where $N$ counts vertices of degree at least three. The original bound is stronger when the minimum degree is at most two. The manuscript must establish the exclusions on the reduced graph. |
| [Mafuta, Mukwembi, Munyira & Rodrigues (2025), Thm. 1](https://doi.org/10.4134/BKMS.b210738) | A connected simple graph on $N$ vertices with minimum degree at least three and girth at least five has a spanning tree with at least $(2N+4)/5$ leaves. It applies to the completed graph **after** those hypotheses are established, not directly to the input graph. |

## Manuscript-specific steps

The [`largeCase` hypothesis](../MWISTMLST/Upgrade/Candidates.lean) requires the estimates in `GainData` for the **same** reduced instance, optimum and candidate family if its best tree falls below the claimed ratio. No cited theorem supplies that package.

| Step not yet formalized | Source and scope |
| --- | --- |
| Reduction and lifting | Degree-two chain compression and its leaf-density bound are verified. The lift through the combined sequence, including the two Bonsma–Zickfeld reductions above, remains to be verified. |
| Branching and four-arm stars | The ordinary graph LP, grouped comparison with an optimum tree, and disjoint-star forcing **in the given graph** are checked. Still missing: the full light-parent witness estimates (notably the three- and four-child joint events and extension to intermediate arities), their summation against the realized repaired score, the star lift from the simplified core, and the analogous estimates on labeled quotients. |
| Order, short cycles and ports | The order law and same-order simple-graph repair are checked. Existence of an order attaining its mean is not a polynomial-time conditional-expectation algorithm. The fast gate evaluations, port-optimal block paths, and comparison-tree exchanges in *Port comparison* remain to be connected. The latter is the manuscript's argument, not a consequence of Bonsma–Zickfeld. |
| High-girth candidate | [Mafuta, Mukwembi, Munyira and Rodrigues](https://doi.org/10.4134/BKMS.b210738) give a leaf bound for graphs of minimum degree at least three and girth at least five. Constructing a graph to which that bound applies and transferring the bound back to a candidate are the manuscript's *High-Girth Completion* argument. |

**Algorithmic scope.** Standard rational polyhedral optimization is an external tool (Grötschel, Lovász & Schrijver, [*Geometric Algorithms and Combinatorial Optimization*, Ch. 6](https://doi.org/10.1007/978-3-642-78240-4)). It does not establish the full running time of either algorithm. The matching parameters and scan budget have proved bounds, and conditioning has a proved determinant query formula. A full bit-cost analysis and stationary/extreme-point search are not verified. For MLST the small-instance enumeration is executable and proved exact; large-instance candidate generation and the end-to-end time bound remain unverified.

## Reproduce

```sh
lake exe cache get
lake build
lake env lean MWISTMLST/AxiomCheck.lean
```

The audit checks transitive Lean axiom dependencies, allowing only
`propext`, `Classical.choice`, and `Quot.sound`. Hypotheses listed in
the theorem signatures are still hypotheses, regardless of the axiom audit.
