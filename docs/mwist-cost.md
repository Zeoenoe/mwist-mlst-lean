# MWIST: rational algorithm and operation bounds

The [main certificate](../MWISTMLST/Upgrade/MWISTCost.lean) is
`mwist_cost_certificate`. For a connected finite simple graph and
nonnegative vertex weights $u_v/d_v$ with positive integer denominators,
it compares the actual output with the optimum **on the input graph**.
The same run returns a spanning tree, attains at least $7/10$ of the
optimum, and satisfies a polynomial bound **in the specified cost model**.

There are two different requirements:

* Correctness uses the specification of a rational LP value oracle. There
  is no assumption that a stationary point, an extreme point, a sparse
  graph, or a maximum-weight spanning tree has already been found.
* The cost bound uses `PrimitiveBounds` and a bound on the price of a
  rank or comparison operation. These are explicit theorem parameters,
  not a proof of the bit complexity of an LP solver or of Lean's evaluator.

The [axiom audit](../MWISTMLST/MWISTAudit.lean) checks the conclusions and
supporting lemmas transitively. It does not discharge theorem hypotheses.

## C1. Gradient accuracy

For $n=|V|$, $m=|E|$, take $\delta=1/(100000n)$ and
$k=1600000n^2(n+1)^5$. The rational approximation to the derivative is

$$
(1+s)\left(1+\frac{s+s^2/2}{k}\right)^{-k}.
$$

[`gradient_accuracy`](../MWISTMLST/Upgrade/RationalGradient.lean)
bounds its absolute error by $\delta/(16n)$ for $0\le s\le n$.
[`edge_accuracy`](../MWISTMLST/Upgrade/FWIterations.lean) gives the
$\delta/(8n)$ edge bound for normalized weights. The analysis uses real
exponentials, but [`ratFW`](../MWISTMLST/Upgrade/RatFront.lean) does not
evaluate an exponential. [`prefix_width`](../MWISTMLST/Upgrade/OracleTrace.lean)
bounds the common denominator and integer coefficients at every prefix.

## C2. Conditional gradient

[`fw_gain` and `fw_polynomial`](../MWISTMLST/Upgrade/FWIterations.lean)
use curvature bound $C=4mn$ in the nontrivial branch. A failed stopping
test gives an objective increase of at least $\delta^2/(8C)$. The objective
lies in $[0,1]$, so the fuel

$$
N=32mn(100000n)^2+1
$$

suffices, including the last test. [`max_tree`](../MWISTMLST/Upgrade/RankAlgorithm.lean)
proves the maximum-weight tree subroutine: scan for a minimum, process
the remaining edges first, and add the removed edge exactly when it
increases graphic rank. The scan and rank charge is at most $m(m+2)$
per tree. Rank means the number of vertices minus the number of components,
including isolates.

## C3. Extreme point with prescribed degrees

[`rootedLP_of_poly` and `poly_of_rootedLP`](../MWISTMLST/Upgrade/RootProjection.lean)
prove the projection in both directions. [`coordinate_dimensions`](../MWISTMLST/Upgrade/OracleEncoding.lean)
bounds the dense row and column index sets. The algorithm adds the degree
equalities and fixes one maximum coordinate at a time.
[`coord_extreme`](../MWISTMLST/Upgrade/CoordinateLP.lean) proves extremality
in the **projected degree slice**, not merely in its extension.

[`rational_point`](../MWISTMLST/Upgrade/RatCoordinates.lean) identifies the
rational answers with that point. [`all_pins`](../MWISTMLST/Upgrade/OracleTrace.lean)
proves that the answer list has length $m$ and all its entries admit the
same short denominator. [`lp_output_width`](../MWISTMLST/Upgrade/ExtremeBits.lean)
uses the active equations only to prove the size bound. The queries do not
enumerate active rank rows.

## C4. Determinants and conditional comparisons

* [`packed_spec`](../MWISTMLST/Upgrade/PackedMass.lean) marks each forced
  edge by a power-of-two base, sets forbidden weights to zero and recovers
  the top coefficient by a shift. The lower coefficients cannot carry into it.
* [`massQuery_exact`](../MWISTMLST/Upgrade/ModularQuery.lean) identifies that
  integer with the conditional mass after common scaling. The
  [division-free Bird recurrence](../MWISTMLST/Upgrade/BirdCost.lean) works
  modulo $2^w$ with $w=(m+b(n-1)+1)(|F|+1)$, for the current graph,
  forced set $F$ and edge numerators bounded by $2^b$.
* [`residue_product` and `mass_gate_bound`](../MWISTMLST/Upgrade/GateCost.lean)
  verify shift-add multiplication and bound the charged matrix circuit.
  A word addition costs $w$, a bit read costs one, and a stored circuit
  layer is reused. [`queries_bound`](../MWISTMLST/Upgrade/ReachableQueries.lean)
  checks the width and charge on scan prefixes and the branch and leaf queries.
* [`wordRound_exact`](../MWISTMLST/Upgrade/ConditionalBits.lean) proves
  that fixed-width cross products give the same decisions as exact
  integers. [`round_exact`](../MWISTMLST/Upgrade/IntegerDecision.lean)
  identifies those decisions with conditional expectations, including
  zero-mass branches and ties.

These are circuit bounds. They do not measure the allocation or access
costs of evaluating a functional matrix representation in a host runtime.

## C5. Composition

[`clear_width`](../MWISTMLST/Upgrade/WordInput.lean) handles separate input
denominators. The size parameter is
$s=n+m+\sum_v(\operatorname{bits}(u_v)+\operatorname{bits}(d_v))$.
The [instrumented loops](../MWISTMLST/Upgrade/LoopCost.lean) and
[`paidMain_spec`](../MWISTMLST/Upgrade/PipelineCost.lean) bound the charge by

$$
c_{\rm init}+N c_{\rm step}+m c_{\rm lp}
+4m(100000n(m+1))^2(c_{\rm scan}+2(m+1)c_{\rm query})
+m(c_{\rm decision}+2(1+2m)c_{\rm query}).
$$

[`charges_compose`](../MWISTMLST/Upgrade/RunCertificate.lean) adds the
matrix and conditional comparison circuits. [`rank_charges`](../MWISTMLST/Upgrade/MWISTCost.lean)
adds the tree scans to setup and each iteration. The resulting bound
is an explicit polynomial over the naturals, obtained by composing
`runtimePolynomial` with `rankPolynomial p + comparisonPolynomial`.

**Remaining implementation boundary.** A common polynomial $p(s)$ must
cover setup, scalar arithmetic and data handling in a gradient pass, one
rational LP solve, query preparation and unpacking, scan and branch
overheads, and the price of a graph-rank or comparison primitive. The
repository does not implement a verified polynomial-time general LP
solver or derive all these prices from a bit-machine semantics.
`valueOracle_exists` proves consistency of the specification, not the
running time of an implementation. In particular, the theorem is not an
unconditional machine-level bit-complexity result.
