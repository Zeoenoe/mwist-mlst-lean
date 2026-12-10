# Revised manuscript: 7/10 MWIST and (2/3 + 1/40,000,000) MLST

This branch accompanies the manuscript **Deterministic Approximation Algorithms
for Maximum Weight Internal and Maximum Leaf Spanning Trees**, version
`MWIST_07_and_MLST_23plus`. It is a **partial formalization**. Neither of
the two graph algorithms has a verified end-to-end polynomial-time theorem
for this version. The original results and their hypotheses remain separate.

## Vertex-weighted internal spanning tree

| Manuscript step | Kernel-checked declaration |
| --- | --- |
| Degree objective and comparison with the optimal tree | [`tangent`, `objectiveComparison`](../MWISTMLST/Upgrade/Support.lean) |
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

**Open:** construct the stationary point and its sparse support for arbitrary
input; obtain the two-tree cover from the sparsity inequalities; derive the
support-sized degree law from the weighted matrix-tree polynomial; assemble
preprocessing and the bit-complexity proof. The earlier repository's degree-law
interface has a different arity and does not prove this stronger hypothesis.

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
| Charge for a bad square or triangle given the exchange counts | [`badSquareCharge`, `triangleCharge`](../MWISTMLST/Upgrade/LeafGain.lean) |
| Two-child price, three-child endpoint quadratics, harmonic bound for all arities at least 16 | [`twoChildPrice`, `ringPrice`, `threeEndpoint`, `largeArity`](../MWISTMLST/Upgrade/Pieces.lean) |
| Repair-loss arithmetic and the six-leaf bound for an eleven-vertex attachment | [`repairedSurplus`, `attachmentLeaves`](../MWISTMLST/Upgrade/Pieces.lean) |
| Combining the two cycle prices, including the case of no cycles, and the high-girth estimate | [`cycleCount`, `candidateGain`](../MWISTMLST/Upgrade/LeafGain.lean) |
| Selecting a best actual spanning tree from supplied candidates | [`bestTree_of_candidate_estimates`](../MWISTMLST/Upgrade/Candidates.lean) |

The graph-level theorem uses the existing definitions of spanning trees,
degree-one leaves and `optLeaf`. On small instances it assumes the candidate
family contains every tree. In the large case it proves the improved factor
by contradiction **given the structural estimates** in `GainData`.
It does not construct that data from an arbitrary graph.

**Open:** the revised grouped-piece cover and full strengthened local scores;
four-arm-star forcing; labeled quotient repair and its port comparison;
the high-girth completion and lifting through the initial reductions; the
enumeration and polynomial-time analysis. In particular, checking the local
port cases is not a proof of the quotient-tree construction.

## Reproduce

```sh
lake exe cache get
lake build
lake env lean MWISTMLST/AxiomCheck.lean
```

The audit checks transitive Lean axiom dependencies, allowing only
`propext`, `Classical.choice`, and `Quot.sound`. Hypotheses listed in
the theorem signatures are still hypotheses, regardless of the axiom audit.
