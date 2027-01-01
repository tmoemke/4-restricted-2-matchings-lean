# 4-restricted 2-matchings and 2-factors in Lean

For every finite simple undirected graph, every prescribed family of
triangles and squares, and every capacity vector with entries in
`{0,1,2}`, the algorithm finds a largest admissible simple b-matching.
It returns a b-factor if one exists and reports infeasibility otherwise.
The objective is cardinality. The input graph has no degree restriction.

With all capacities two, forbidding every triangle and square gives
4-restricted 2-matchings and 2-factors. Forbidding only the squares
permits triangles. Cycles may overlap and a square may have chords.

## Statement of record

The formalization proves Theorem 1 of Tobias Mömke,
*A polynomial-time algorithm for 4-restricted 2-matchings and 2-factors*.
The manuscript is distributed separately. This repository contains the
Lean development, tests and software metadata.

Read [FourRestrictedChallenge.lean](FourRestrictedChallenge.lean) for
the mathematical statement **`FourRestrictedPublication.polynomial_time`**.
It defines the graph conditions, allowed cycles, bit encoding and answer
independently of the implementation. It uses Mathlib and CSLib for the
underlying mathematics and machine model. The two generated modes require
only the graph, capacities and mode flags. In explicit mode, the family
can be listed in any order. Even repeated cycles are allowed for the
input-length bound. The graph-size bound assumes no repeated cycle.

[FourRestrictedSolution.lean](FourRestrictedSolution.lean) proves that
statement for the same machine in all modes. The theorem covers empty
graphs, isolated vertices and zero capacities. On malformed strings it
bounds time and space and leaves the answer unspecified. The theorem
makes no claim about weighted optimization or hardness.

## Main statements

[Machine.lean](FourRestricted/Machine.lean) contains
**`FourRestricted.turing_machine`**. One deterministic multitape Turing
machine solves both tasks in polynomial bit time and work space. Its
states, tape count and polynomial constants are fixed before the input.
The bound holds on every bit string. On the specified graph encodings it
is polynomial in the vertex and edge counts as well.

| Theorem | Input |
| --- | --- |
| `prescribed` | Graph, family of forbidden triangles and squares, capacities |
| `four_restricted_machine` | Graph only, with all capacities two and both lengths forbidden |
| `square_free_machine` | Graph only, with all capacities two and just squares forbidden |

All three use [`Raw.CorrectOutput`](FourRestricted/Encoding.lean). The
first output bit is true exactly when a factor exists. The remaining
bits select a maximum matching in edge order. When the flag is true
this very matching is a factor. The empty graph returns just `true`.

[Solution.lean](FourRestricted/Solution.lean) contains the executable
`maximumMatching` and `factor` algorithms and their correctness proofs.
The latter returns `none` exactly when no admissible factor exists.
The proof of `four_restricted` uses the family of all triangles and
squares as a mathematical specification.

[Decision.lean](FourRestricted/Decision.lean) proves `search_iff`. Given
an admissible matching with total deficit two, the table test succeeds
exactly when the target degrees can be realized. Its proof uses
`minimal_block_cover` and a rational certificate from the weighted
triangle-free development. The algorithm computes neither the obstruction
nor the certificate. Edge deletion uses the same search on reindexed graphs.

[CallBound.lean](FourRestricted/CallBound.lean) proves that the graph
algorithm uses at most `n³ + nm ≤ 2n³` decision calls including deletions.
Each round stops at its first successful pair. Only that pair can incur
deletion tests. [SearchCost.lean](FourRestricted/SearchCost.lean) bounds
the visits in a full table scan.

## Proof map

| Part | Checked in Lean |
| --- | --- |
| [Graph model](FourRestricted/Problem.lean) | Prescribed cycles, integral degrees, handshaking, capacities, the factor criterion and compatibility with the triangle-free model |
| [Exchange](FourRestricted/Exchange.lean) and [augmentation](FourRestricted/Augment.lean) | Monotone augmentation from simultaneous exchange, diagonal pairs included, and the bounded optimization loop |
| [Step lemma](FourRestricted/PathStep.lean) and [degree exchange](FourRestricted/DegreeJump.lean) | A move that increases agreement with a comparison matching, and an induction that upgrades one-sided degree exchange to simultaneous exchange |
| [Blocks](FourRestricted/Cells.lean) and [slots](FourRestricted/Slots.lean) | Decomposition into independent blocks, reassembly of realizations and lifting two-step exchange to pairs of bit flips |
| [Edge reindexing](FourRestricted/Mask.lean) | Transfer of short cycles, matchings, factors and degree exchange to a graph with any subset of its edges retained |
| [Minimal obstructions](FourRestricted/Obstruction.lean) and [signatures](FourRestricted/Signatures.lean) | Minimality, witnesses, saturated vertices, exchange under projection and the finite signature arguments with their stated inputs |
| [Block structure](FourRestricted/BlockCoverStructure.lean) and [covers](FourRestricted/BlockCover.lean) | Each block has at most four vertices or two hubs meeting all its edges. A vertex cover of size at most three always suffices. |
| [Records](FourRestricted/Records.lean) and [moves](FourRestricted/Moves.lean) | Restrictions to stars, legal transitions and acceptance of a given short sequence of genuine moves |
| [Genuine moves](FourRestricted/Path.lean) | A factor gives a sequence of at most `2n` neutral moves followed by a final insertion. |
| [Gates](FourRestricted/Gates.lean), [record interpretation](FourRestricted/Interpretation.lean) and [certificates](FourRestricted/Certificate.lean) | A subfamily obstructing every factor and admitting block covers of size at most three rules out acceptance, at every time bound. |
| [Local preservation](FourRestricted/LocalPreservation.lean) and [table soundness](FourRestricted/TableSoundness.lean) | Paired changes preserve parity. A tight certificate and a suitable interpretation of records rule out a final insertion using six-star records and extensions to at most 15 vertices. |
| [Deletion](FourRestricted/Deletion.lean) and [recovery](FourRestricted/Recovery.lean) | Deletion preserves existence and forces every remaining edge outside the incumbent. |
| [Residual clauses](FourRestricted/TwoSAT.lean) and [elimination](FourRestricted/Elimination.lean) | A concrete 2-SAT reduction, a verified solver and a bound of `(2m + 1)²` distinct clauses after every elimination stage |

### Recovery by edge variables

After deletion, give each edge a Boolean variable. Outside the incumbent
the deletion mask fixes every variable. At a vertex at most two incumbent
edges remain, so the degree condition excludes patterns on at most two bits.

If the available degree of a vertex equals its demand, every available edge
there is compulsory. At any other vertex a completion cannot select two
incident incumbent edges. Otherwise those two edges exhaust the incumbent
star, and all available edges outside the incumbent are already selected.
The available degree would equal the demand.

Consequently, on a forbidden cycle that a degree completion can select,
the edges still undecided by these rules form a matching. A triangle or
square contains at most two such edges. This gives one clause for each
remaining cycle that could be selected. The construction in
[ResidualCycles.lean](FourRestricted/ResidualCycles.lean) avoids a separate
path and even-cycle decomposition.

## Augmentation LP

[AugmentationLP.lean](FourRestricted/AugmentationLP.lean) proves that a
factor exists exactly when the combined LP is feasible, for an incumbent
with total deficit two. Theorems `augmentation_iff`, `augmentation_iff_real`
and `augmentation_iff_field` give the result over the rationals, the reals
and any linearly ordered field. The version with one LP per possible length
is `one_length_iff_field`. Each copy uses local distributions on up to 33
names and at most `4^33 (n+1)^165` variables.
[LP.lean](FourRestricted/LP.lean) bounds the variables and nonzero terms
across the `2n+1` copies. This is a feasibility statement only.

## From lists to a bit machine

[Encoding.lean](FourRestricted/Encoding.lean) uses two Boolean flags,
a list of ordered endpoint pairs, a list of cycle incidence vectors and
a list of capacities. Labels start at zero. Labels and capacities are
unary. The length of the capacity list specifies the number of vertices,
including isolated vertices.

* `Raw.explicitInput` reads the supplied family. Any order works and
  repetitions are harmless. For the graph-size bound, list each cycle
  once. [Length.lean](FourRestricted/Length.lean) proves that input length
  plus one is at most `48 (n+m+1)^5`.
* `Raw.generatedInput` supplies an empty list of cycles and sets the
  generation flag. The other bit selects whether to include triangles.
  [BitCycles.lean](FourRestricted/BitCycles.lean) verifies the generator.

The list implementation uses the same proved acceptance criterion as
the finite-set search. [BitSearch.lean](FourRestricted/BitSearch.lean)
enumerates a larger pool of candidates and may recompute earlier levels.
[BitSearchTime.lean](FourRestricted/BitSearchTime.lean) proves a uniform
polynomial bound by showing that every intermediate table is a sublist
of a fixed polynomial-size list. [BitSAT.lean](FourRestricted/BitSAT.lean)
prunes inconsistent pairs of Boolean assignments and extends a compatible
assignment one bit at a time. [RawTime.lean](FourRestricted/RawTime.lean)
accounts for constructing masked queries, recovering factors and running
the outer loops. The resulting polynomial has a large degree. The code
serves as a verified construction and is impractical on large graphs.

## Mathematical references

The proofs are checked in Lean, including the exchange and parity results.
The following references identify their roles in the argument.

* Degree exchange uses the restricted jump-system result of
  [Kobayashi, Szabó and Takazawa, Proposition 3.1](https://doi.org/10.1016/j.jctb.2012.03.003)
  in the prescribed-family setting of [Iwamasa, Kobayashi and Takazawa,
  ESA 2024, Theorem 9 and Remark 10](https://doi.org/10.4230/LIPIcs.ESA.2024.75).
  Lean derives it directly from the single-edge move argument, followed by
  Geelen's simultaneous exchange property as in
  [Murota, Lemma 2.1](https://doi.org/10.1137/040618710).
* The single-edge exchanges follow [Noguchi and Terao, Lemma 6](https://arxiv.org/abs/2612.02081v3).
  For the parity argument, [Mömke, Theorem 10 and (7)](https://arxiv.org/abs/2612.28292v2)
  corresponds to the imported theorem
  [`TriangleFree.Dual.rational_certificate`](https://github.com/tmoemke/trianglefree-lean/blob/341f3b2552e00b1f947ebc34538823625f095c9d/TriangleFree/RationalCertificate.lean).
* The LP uses [Sherali–Adams](https://doi.org/10.1137/0403036)
  in the local distribution form of
  [Thapper and Živný, Section 3.1](https://doi.org/10.1137/16M1079245).

## Build and verification

Install Lean 4.37.0 through Elan. The manifest pins the public dependency
[trianglefree-lean](https://github.com/tmoemke/trianglefree-lean/tree/341f3b2552e00b1f947ebc34538823625f095c9d)
and its transitive dependencies. This project imports the numbered graph
and the parity certificate interfaces directly. No sibling checkout is
required.

From the repository root, `lake build` checks the default target.
The first build downloads dependencies and may take considerable time.
To use the Mathlib cache and run the complete proof audit plus short
regression tests, run

```sh
lake exe cache get
python3 verify.py --smoke
```

The verifier checks that the compared statement text agrees in both files
and that every proof module is reachable from the solution target. [Audit.lean](tests/Audit.lean) imports each module with its private
declarations, rejects local axioms and checks theorem dependencies against
the list `propext`, `Classical.choice`, `Quot.sound`.

[Examples.lean](FourRestricted/Examples.lean) proves that the chorded
square has 4-restricted optimum three. [Smoke.lean](tests/Smoke.lean)
runs the complete finite-set solver on a single edge with all nine
capacity vectors. It also checks the recovery and optimization reductions
on all 648 combinations of forbidden cycles and capacities on the chorded
square, using exhaustive inner decisions. [Machine.lean](tests/Machine.lean)
checks 28 encoded inputs and both cycle generators. Add `--search` for
four slower tests of the full table procedure on four vertices.
These include a path that needs a neutral move and a chorded square
with and without its rim forbidden.

## Independent comparison

[comparator.json](comparator.json) selects the machine theorem.
The Challenge contains a single intentional `sorry` for the theorem to
be proved. It is a separate Lake target. The solution and the default
build never import it. All compared definitions have explicit bodies.
The solution contains no proof holes or project-specific axioms.

To check the specification separately, run `lake build FourRestrictedChallenge`.
The warning about its missing proof is expected. For the full Lean
comparison use `lake comparator` in a fresh checkout with the pinned
toolchain on Linux with bubblewrap and user namespaces enabled.
The build and regression tests above can run independently.

## Authorship and citation

Tobias Mömke, University of Augsburg, is the author and responsible
maintainer. ChatGPT and Codex assisted substantially with the mathematics,
Lean development, implementation, tests and documentation.
[formalization.yaml](formalization.yaml) records the source version,
proof correspondence, dependencies and review status. The compared result
is the algorithmic theorem. The Lean build also checks the supporting
structural results and the augmentation LP.

Please cite the software version used. [CITATION.cff](CITATION.cff)
and [.zenodo.json](.zenodo.json) give the software metadata.
[Release notes](CHANGELOG.md) summarize the scope of version 1.0.0.

## License

The software is distributed under the [Apache License 2.0](LICENSE).
