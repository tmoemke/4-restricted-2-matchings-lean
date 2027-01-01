# Release notes

## 1.0.0

This Lean 4 formalization proves Theorem 1 of Tobias Mömke,
*A polynomial-time algorithm for 4-restricted 2-matchings and 2-factors*.

For any finite simple undirected graph, any prescribed family of triangles
and squares, and capacities in {0, 1, 2}, the algorithm finds a largest
admissible simple b-matching. It returns an admissible b-factor whenever one
exists and detects infeasibility otherwise. With all capacities two, the
two generated modes solve the square-free and the 4-restricted problems.

Theorem `FourRestrictedPublication.polynomial_time` verifies one
deterministic multitape Turing machine, including polynomial time and
space bounds. Supporting proofs cover degree exchange, the structure of
minimal obstructions, the augmentation LP and recovery via 2-SAT.

The release targets Lean 4.37.0. The dependency manifest pins the public
triangle-free development and all transitive packages. Run
`python3 verify.py --smoke` to build the proof, check its theorem
dependencies and run the short tests. Add `--search` for the slower tests.

The software is licensed under Apache-2.0. The paper is distributed separately.
