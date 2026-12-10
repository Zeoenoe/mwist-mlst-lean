# MWIST and MLST in Lean 4

Lean formalizations of approximation guarantees for maximum-weight internal
spanning trees (MWIST) and maximum-leaf spanning trees (MLST) in finite connected
simple graphs.

**Toolchain:** Lean **v4.36.0**, Mathlib **v4.36.0**. Exact dependency commits are
recorded in [`lake-manifest.json`](lake-manifest.json).

## Main results

**Revised manuscript.** The stronger MWIST and MLST bounds are being
formalized separately on this branch. The [revised proof map](docs/revised-proof-map.md)
lists the checked declarations and the remaining hypotheses. Neither revised
polynomial-time theorem is formalized end to end. The table below concerns
the earlier manuscript.

| Problem | Guarantee | Lean declaration |
| --- | --- | --- |
| MWIST | Internal weight at least $(1-e^{-1})\operatorname{OPT}_{\mathrm{int}}$, assuming the BBL degree decomposition. The conditional-expectation bound also holds against the LP optimum. | [`MWISTMLST.mwistRound_guarantee`](MWISTMLST/MWIST/Derandomization.lean) |
| MLST | At least $(2/3-\varepsilon)\operatorname{OPT}_{\mathrm{leaf}}$ leaves for every $\varepsilon>0$, with chain expansion returning a tree on the original vertex set. | [`MWISTMLST.MLST.thm_mlst_main`](MWISTMLST/MLST/MainTheorem.lean) |

A tree is a finite edge set belonging to `trees G`, which requires it to be the
edge set of a spanning tree of `G`. The MWIST declaration
[`thm_mwist_main`](MWISTMLST/MWIST/Derandomization.lean) gives the guarantee for
the derandomization stage. The root module [`MWISTMLST.lean`](MWISTMLST.lean)
exports both developments.

## Build

Install [Elan](https://github.com/leanprover/elan), then run from the repository
root. Elan reads [`lean-toolchain`](lean-toolchain) to select the pinned compiler.

```sh
lake exe cache get
lake build
```

The first command downloads the prebuilt Mathlib artifacts. To check individual
entry points:

```sh
lake build MWISTMLST.MWIST.Derandomization
lake build MWISTMLST.MLST.MainTheorem
lake env lean MWISTMLST/AxiomCheck.lean
```

The last command re-elaborates the kernel dependency audit. It rejects any
transitive axiom dependency of the two end-to-end guarantees beyond `propext`,
`Classical.choice`, and `Quot.sound`. Explicit theorem hypotheses, including the
BBL interface below, remain hypotheses.

## Source organization

| Location | Contents |
| --- | --- |
| [`MWISTMLST/MWIST/`](MWISTMLST/MWIST/) | Spanning-tree LP, marginal matching, sampling, probability bounds and conditional-expectation rounding |
| [`MWISTMLST/MLST/`](MWISTMLST/MLST/) | Chain compression, rooted tree-piece LP, first-claim rounding, cycle repair, local scoring and global assembly |
| [`MWISTMLST/External.lean`](MWISTMLST/External.lean) | Explicit interfaces to the classical results used by MWIST |
| [`MWISTMLST/AxiomCheck.lean`](MWISTMLST/AxiomCheck.lean) | Kernel dependency audit for the two main guarantees |
| [`docs/proof-map.md`](docs/proof-map.md) | Section-by-section correspondence between the paper and proof modules |

## External theorem interfaces

Three records express classical results used in the MWIST development. Each use
takes an explicit record argument. MLST uses Mathlib and the project proofs.
The mathematical types are in [`External.lean`](MWISTMLST/External.lean).

- **`BBLDegreeDecomposition G l`** supplies $n-2$ parameters in $[0,1]$ per vertex.
  Their sum is the expected tree degree minus one, and the product of their
  complements is the leaf probability in the connected $n\ge3$ case. The MWIST
  guarantee assumes this consequence of Borcea-Branden-Liggett for positive edge
  parameters on the instance.
- **`CayleyKnCounts n`** gives the labelled complete-graph tree count $n^{n-2}$
  and the count $(n-1)^{n-2}$ of trees with a fixed leaf. The tightness analysis
  uses these counts for $n\ge3$.
- **`WeightedMatrixTree H l`** identifies total weighted tree mass with each
  rooted Laplacian cofactor determinant. The labelled multigraph representation
  permits parallel edges and loops after contraction.

## Algorithms and complexity

The guarantees describe mathematical algorithms on finite graphs using exact
real arithmetic. Classical choice fixes optima, witnesses and tied maximizers.
The MWIST proof bounds the number of marginal updates and gives determinant
identities for conditional expectations. The MLST proof bounds the numbers of
colorings, formulation variables and constraints, extracted pieces and
prefix-evaluation terms.

With the paper's parameter $B=\lceil625/(9\varepsilon)\rceil$, its running-time
analysis combines these bounds with polynomial-time LP solution and graph
operations. Executable LP solvers, floating-point error analysis and machine-level
running times are outside the certified graph and probability guarantees.

## Continuous integration

The [Lean workflow](.github/workflows/lean_action_ci.yml) runs `lake build` and
re-elaborates `AxiomCheck.lean` on pushes and pull requests. It uses read-only
repository permissions and fixed action commits. Dependency updates and release
creation are manual workflows. No GitHub Pages deployment is enabled.
