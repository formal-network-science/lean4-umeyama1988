# Umeyama 1988, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-umeyama1988/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-umeyama1988/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Shinji Umeyama (1988), "An eigendecomposition approach to weighted graph matching problems",
IEEE Transactions on Pattern Analysis and Machine Intelligence 10(5), 695–703, <https://doi.org/10.1109/34.6778>. It
belongs to the hub [lean4-netsci-alignment](https://github.com/formal-network-science/lean4-netsci-alignment) (Network
alignment and comparison), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

Given two weighted graphs `G` and `H` with `n` nodes each, the paper looks for the one-to-one correspondence between their
nodes that makes the weights agree best. Over the orthogonal matrices, instead of the permutation matrices, the
eigendecompositions of the adjacency matrices solve this problem. The paper derives a method from it: take the absolute
values of the matrices of eigenvectors, and solve an assignment problem.

Every mathematical claim of the paper is stated, and proved or refuted, and so are the results that its proofs cite. The
theorems of the paper are correct. The conclusion on which the method rests is not: **for isomorphic graphs, the method can
return a matching that is not optimum**, even for the path on four nodes. The formalization proves exactly when the
conclusion holds. By results of other authors, which are cited and not formalized, it holds for almost all large undirected graphs with
weights `0` and `1` (E4 in the [report](docs/Umeyama1988/REPORT.md)).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section II, pp. 695–696: weighted graphs, the matching problem | proved |
| Section III-A, pp. 696–697: Theorems 1 and 2, Equations (5) to (23) | proved |
| Section III-A, p. 698: the method for isomorphic and nearly isomorphic graphs | refuted as printed; proved under a condition, which is necessary for isomorphic graphs (E4, E5) |
| Section III-A, p. 698: the assignment problem in time `O(n³)` | proved |
| Section III-B, p. 698: the example | proved, with one corrected digit (E9) |
| Section IV-A, p. 699: Theorem 3, the method for directed graphs | proved, with the same condition; two remarks on the criterion are false (E6, E7) |
| Section IV-B, pp. 700–701: the example | proved |
| Section V, p. 701: Equation (58), hill climbing | proved |
| Section V: the simulations | not a mathematical claim |
| Cited results: Hoffman and Wielandt, the Hungarian method | proved |

## Main results

`J(P) = ‖P A_G Pᵀ - A_H‖²` is the criterion to minimize, for the adjacency matrices `A_G = U_G Λ_G U_Gᵀ` and
`A_H = U_H Λ_H U_Hᵀ` with distinct eigenvalues. `Ū` is the matrix of the absolute values of the entries of `U`. All of these
results are in the Challenge, [`Challenge.lean`](palomar/Umeyama1988/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](Umeyama1988/Spectral/Minimum.lean#L26) | Hoffman and Wielandt: `‖A - B‖² ≥ ∑ᵢ (αᵢ - βᵢ)²` for Hermitian matrices with eigenvalues `αᵢ` and `βᵢ` in decreasing order |
| Theorem 2, Equation (11) | [`theorem2`](Umeyama1988/Section3/Undirected.lean#L33), [`equation11`](Umeyama1988/Section3/Undirected.lean#L53) | the minimum of `‖Q A Qᵀ - B‖²` over the orthogonal matrices is `∑ᵢ (αᵢ - βᵢ)²`, and it is attained by the matrices `U_B S U_Aᵀ`, with `S` a diagonal matrix of signs, and by no other |
| Theorem 3 | [`theorem3`](Umeyama1988/Section4/Directed.lean#L26), [`theorem3_minimizers`](Umeyama1988/Section4/Directed.lean#L38) | the same for Hermitian and unitary matrices |
| Equations (15) to (24) | [`isomorphic`](Umeyama1988/Section3/Undirected.lean#L72), [`directed_isomorphic`](Umeyama1988/Section4/Directed.lean#L86) | the matrix of an isomorphism maximizes `tr(Pᵀ Ū_H Ū_Gᵀ)`, with the value `n` |
| p. 698, after (24) | [`path_counterexample`](Umeyama1988/Section3/Counterexamples.lean#L31), [`directedCycle_counterexample`](Umeyama1988/Section4/Counterexample.lean#L38) | a matrix that maximizes the trace need not be optimum: the path on four nodes, and the directed cycle on three |
| the same, corrected | [`method_correct`](Umeyama1988/Section3/Undirected.lean#L93), [`directed_method_correct`](Umeyama1988/Section4/Directed.lean#L99) | for isomorphic graphs, every matrix that maximizes the trace is optimum if and only if every permutation of the nodes that preserves the rows of `Ū_G` is an automorphism of `G` |
| p. 698, nearly isomorphic graphs | [`nearly_isomorphic`](Umeyama1988/Section3/Undirected.lean#L112), [`directed_nearly_isomorphic`](Umeyama1988/Section4/Directed.lean#L114) | under this condition, the method returns the optimum matchings whenever some matching has a criterion less than a bound that depends on `G` |
| p. 699 | [`equation42`](Umeyama1988/Section4/Criterion.lean#L61), [`hermitianCriterion_eq`](Umeyama1988/Section4/Criterion.lean#L79) | the criterion `J'` for directed graphs is `J` |
| p. 698 | [`assignment`](Umeyama1988/PermutationMatrix.lean#L104), [`hungarian`](palomar/Umeyama1988/Challenge.lean#L434) | the last step is an assignment problem, which one program solves in at most `C n³` steps |
| Sections III-B, IV-B | [`example_undirected`](Umeyama1988/Section3/Example.lean#L181), [`example_directed`](Umeyama1988/Section4/Example.lean#L270) | the method returns the printed matchings, which are the only optimum ones |

Every claim of the paper with its Lean name is in [`REPORT.md`](docs/Umeyama1988/REPORT.md), Section 8.

## What the audit found

| | Finding |
| --- | --- |
| E4 | For isomorphic graphs, the method can return a matching that is not optimum. Nodes with equal rows in `Ū_G` cannot be told apart by it |
| E5 | The claim on nearly isomorphic graphs needs the same condition |
| E1 | "Small perturbations will not effect the result of matching" is false of the method. Of the optimum, it is true that a matching optimum after a small change was optimum before it |
| E7 | The paper says that its criterion for directed graphs has other minimizers than `J`, in general. The two are equal |
| E6 | Minimizing this criterion does not minimize the symmetric and the skew-symmetric difference at the same time |
| E9 | Equation (24) is printed with `≤` for `=`, and one eigenvalue of the first example is wrong in its last digit |

The full list is in [`REPORT.md`](docs/Umeyama1988/REPORT.md), Sections 3 to 5. The formal proofs follow the paper's; where the
paper has a gap, or an argument that fails, another is given (Section 7).

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof
  cites. The differences, with their reasons, are in [`route_differences.tsv`](docs/Umeyama1988/route_differences.tsv).
- Comparator accepts the Solution against the Challenge.
- The statements, the proofs, the tables and the findings were checked against the scan of the paper by AI reviewers other
  than their writers. No person has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | matrices and the spectral theorem, Birkhoff's theorem, the rearrangement inequality |
| [Algorithm Analysis](https://github.com/vltanh/lean4-algorithm-analysis) (`AlgorithmAnalysis`) | the real RAM: programs, their semantics and a logic for their running times |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-alignment](https://github.com/formal-network-science/lean4-netsci-alignment) (`NetSciAlignment`) | the libraries of the collection and of the hub, which every paper of the hub requires |

The definition of the machine is adapted from
[lean4-nagamochi1992](https://github.com/formal-network-science/lean4-nagamochi1992) (Apache-2.0).

## Palomar

The submission is in [`palomar/Umeyama1988/`](palomar/Umeyama1988):
[`Challenge.lean`](palomar/Umeyama1988/Challenge.lean) states the theorems of record in Mathlib's vocabulary,
[`Solution.lean`](palomar/Umeyama1988/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Umeyama1988/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Umeyama1988/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Umeyama1988/`](Umeyama1988) | the paper's library: `Defs` (the definitions of the Challenge), `PermutationMatrix`, and one module or directory for each of Sections 2 to 5 |
| [`Umeyama1988/Spectral/`](Umeyama1988/Spectral) | the arguments that Sections III and IV have in common, over the real and the complex numbers |
| [`Umeyama1988/Examples/`](Umeyama1988/Examples) | what the two numerical examples have in common |
| [`Umeyama1988/Machine.lean`](Umeyama1988/Machine.lean) | the translation of the programs of Algorithm Analysis to the machine of the statements |
| [`Umeyama1988/Basic/`](Umeyama1988/Basic) | general mathematics |
| [`Umeyama1988/External/`](Umeyama1988/External) | the cited results, one directory for each source |
| [`palomar/Umeyama1988/`](palomar/Umeyama1988) | the Palomar submission |
| [`docs/Umeyama1988/`](docs/Umeyama1988) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- The problem over the orthogonal matrices was treated by Schönemann (1968), and the relaxation to them was used for the quadratic
  assignment problem by Finke, Burkard and Rendl (1987). Zhao, Luo, Tang and Ma (2007) name conditions under which the method works well, one of them on the rows of
  the matrices of absolute values.
- No other formalization of the paper was found. The full account, with sources, is in
  [`REPORT.md`](docs/Umeyama1988/REPORT.md), Section 10; what could come next is in its Section 11.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of The-Anh Vu-Le, who
  maintains it. Details in [`CREDITS.md`](docs/Umeyama1988/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
