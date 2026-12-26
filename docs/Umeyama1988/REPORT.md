# Audit of the paper and the formalization

Paper: S. Umeyama, *An eigendecomposition approach to weighted graph matching problems*, IEEE Transactions on Pattern
Analysis and Machine Intelligence 10(5), 1988, 695–703, <https://doi.org/10.1109/34.6778>. The audit was made against the
scan of the published article, which has no TeX source. Section, theorem and equation numbers are the paper's. Every
claim has a label of this formalization, after the number of an equation or a theorem (`eq:24`, `thm:2`) or, for a claim
without one, after its section (`sec3:method`). The label is in the docstring of the Lean statement and in
[`paper_routes.tsv`](paper_routes.tsv). Numbers in brackets are the paper's references.

`G` and `H` are weighted graphs with `n` nodes each, `A_G` and `A_H` are their adjacency matrices, `Φ` is a one-to-one
correspondence between their nodes, `P` is its permutation matrix, and `J(P) = ‖P A_G Pᵀ - A_H‖²` is the criterion to
minimize. `Ū` is the matrix of the absolute values of the entries of `U`.

Status of the formalization:

- Every mathematical claim of the paper is stated: the theorems and equations of Sections II to IV, the assignment problem
  and its running time, the two examples with their numerical tables, and the two claims of Section V. The claims that
  are true are proved. Those that are false are refuted, and the closest correct statement is proved (E1, E4 to E7).
- The two results that the paper cites for its proofs and for its running time are proved, in
  [`Umeyama1988/External/`](../../Umeyama1988/External): the theorem of Hoffman and Wielandt for Hermitian matrices, and
  the solution of the assignment problem in `O(n³)` steps by the Hungarian method (Section 2).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that
  every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution against the Challenge.
- The proofs follow the paper's. Section 7 lists where the formalization argues differently, or supplies an argument that the
  paper does not give.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | for isomorphic graphs, a permutation matrix that maximizes the trace need not be the optimum, so that the method can return a wrong matching (E4); small perturbations can affect the result of the method (E1); the criterion `J'` for directed graphs is said to differ from `J`, and is equal to it (E7); minimizing `J'` does not minimize both components at the same time (E6) |
| Gaps | that the matrices (11) are the only minimizers is not shown (E2); the equality of the eigenvalues of isomorphic graphs is used without a word (E3) |
| Missing hypotheses | for the claims on isomorphic and on nearly isomorphic graphs, a condition on the rows of `Ū_G` (E4, E5) |
| Redundant hypotheses | distinct eigenvalues in Theorems 2 and 3 (Section 5) |
| Cited results | used correctly |

The theorems of the paper are correct, and so are its two examples, up to one digit (E9). What fails is the conclusion that Section III draws
from Equation (24), on which the method rests, and the same conclusion for directed graphs. It holds exactly when every
permutation of the nodes that preserves the rows of `Ū_G` is an automorphism of `G`. This is the case in the paper's
examples.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| Theorem 1: `‖A - B‖² ≥ ∑ᵢ (αᵢ - βᵢ)²` for Hermitian matrices, with the eigenvalues in decreasing order | the proofs of Theorems 2 and 3 | [8] Hoffman and Wielandt 1953 | [`External.HoffmanWielandt1953.sum_sub_sq_le`](../../Umeyama1988/External/HoffmanWielandt1953/Hermitian.lean#L40) | doubly stochastic matrices, Birkhoff's theorem, the rearrangement inequality |
| The assignment problem is solved in `O(n³)` steps | p. 698, the running time of the last step of the method | [9] Papadimitriou and Steiglitz 1982 | [`External.PapadimitriouSteiglitz1982.hungarian`](../../Umeyama1988/External/PapadimitriouSteiglitz1982/Basic.lean#L56) | primal-dual, with potentials and the least slack of each column; one program, at most `78 n³` steps |

Neither source was read. The statements are those that the paper gives. The theorem of [8] is about normal matrices, and
only the Hermitian case is used and proved.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| Permutation matrices are orthogonal | p. 696 | [`permutationMatrix_mem_unitaryGroup`](../../Umeyama1988/PermutationMatrix.lean#L38) |
| The Euclidean norm is invariant under orthogonal matrices | p. 697, after (10) | [`frobenius_norm_unitary_mul`](../../Umeyama1988/Basic/Matrix/Unitary.lean#L48), [`frobenius_norm_mul_unitary`](../../Umeyama1988/Basic/Matrix/Unitary.lean#L55) |
| A unit eigenvector of a simple eigenvalue is determined up to its sign | p. 697, (15) | in the proof of [`IsEigendecomposition.equation15`](../../Umeyama1988/Spectral/Isomorphic.lean#L50) |
| Every matrix is in one way the sum of a symmetric and a skew-symmetric matrix | p. 699, (33) to (36) | [`equation33`](../../Umeyama1988/Section4/Criterion.lean#L21) |
| The variance of the uniform distribution on `[-ε, ε]` is `ε² / 3` | p. 701 | [`integral_sq_of_isUniform`](../../Umeyama1988/Section5.lean#L21) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| [8] Hoffman and Wielandt | Theorem 1, for (9) and for Theorem 3 | correct; the matrices `R A Rᵀ` and `B` are symmetric (or Hermitian) with the eigenvalues `αᵢ` and `βᵢ` |
| [9] Papadimitriou and Steiglitz | p. 698, the running time | correct |

The references [1] to [7] give context only: [1] to [5] earlier matching algorithms and applications, [6] the complexity
of the graph isomorphism problem, [7] fuzzy graphs.

## 3. Errors and gaps in the paper

### E1. Small perturbations (p. 696)

Of matrices with multiple eigenvalues, the paper says: "this can be overcome by perturbing them. Small perturbations will
not effect the result of matching." The first sentence is true: arbitrarily small changes of the weights of the arcs make
the eigenvalues distinct ([`multiple_eigenvalues`](../../Umeyama1988/Section3/Undirected.lean#L126), and [`directed_multiple_eigenvalues`](../../Umeyama1988/Section4/Directed.lean#L54) for the matrix `E_G` of a directed
graph). The second is true of the optimum in one direction: a matching that is optimum after a small enough change of the
weights is optimum before it ([`small_perturbations`](../../Umeyama1988/Section3/Undirected.lean#L156)). The converse fails, since a change can break a tie: a matching that is optimum
before it need not be optimum after it.

The second sentence is false of the matching that the method returns. Let `G` be the cycle on four nodes and `H = G`.
When the three perfect matchings of its four nodes (one of them absent from the cycle) get the weights `1`, `1 + e` and `e`, for a small
`e > 0`, the eigenvalues are distinct, and every entry of the matrix of eigenvectors has the absolute value `1 / 2`. So
every permutation matrix maximizes the trace, and some of them are not optimum ([`perturbation_counterexample`](../../Umeyama1988/Section3/Counterexamples.lean#L106)). The
reason is that of E4: the perturbed graph does not satisfy the condition stated there.

### E2. The minimizers of `J` over the orthogonal matrices (p. 697)

"The orthogonal matrices which minimize `J(Q)` in (3) are given from Theorem 2 by" Equation (11), `Q = U_H S U_Gᵀ`. Theorem 2
says that these matrices attain the minimum. That no other matrix does is not shown. It is true ([`equation11`](../../Umeyama1988/Section3/Undirected.lean#L53)): by the
proof of Hoffman and Wielandt's theorem, a minimizer gives a doubly stochastic matrix that minimizes a linear function,
and since the eigenvalues are distinct, the identity is the only one. The same holds for Theorem 3
([`theorem3_minimizers`](../../Umeyama1988/Section4/Directed.lean#L38)), for which the paper makes no such claim. The rest of the paper does not depend on it.

### E3. The eigenvalues of isomorphic graphs (p. 697)

Equation (15), `P U_G = U_H S`, is deduced from `P U_G Λ_G U_Gᵀ Pᵀ = U_H Λ_H U_Hᵀ` because eigenvectors are determined up to
their sign. This needs `Λ_G = Λ_H`, which the paper does not mention. It holds since both matrices have the same
characteristic polynomial and their eigenvalues are in the same order ([`IsEigendecomposition.eq_of_conj_eq`](../../Umeyama1988/Spectral/Isomorphic.lean#L29)).

### E4. The conclusion for isomorphic graphs (p. 698 and p. 699)

After Equation (24): "This means that `P̂` maximizes `tr(Pᵀ Ū_H Ū_Gᵀ)` […]. Therefore, when `G` and `H` are isomorphic, the
optimum permutation matrix can be obtained as a permutation matrix `P` which maximizes `tr(Pᵀ Ū_H Ū_Gᵀ)`." Here
`P̂` is the matrix of an isomorphism, and `P` any permutation matrix. The first sentence is right: `P̂` maximizes the trace, with the value `n` ([`isomorphic`](../../Umeyama1988/Section3/Undirected.lean#L72)). The conclusion
does not follow, because other permutation matrices can also have the trace `n`, and the Hungarian method may return
any of them.

The path on four nodes, with weights `0` and `1`, is a counterexample with `H = G` ([`path_counterexample`](../../Umeyama1988/Section3/Counterexamples.lean#L31)). Its eigenvalues are
distinct. Its reversal is an automorphism, so that the two ends have equal rows in `Ū_G`, and so have the two inner nodes.
The permutation that exchanges the two ends and fixes the inner nodes therefore has the trace `n`. It is not an
automorphism, and its criterion is `8`. For directed graphs, the directed cycle on three nodes is a counterexample
([`directedCycle_counterexample`](../../Umeyama1988/Section4/Counterexample.lean#L38)): all the entries of `W̄_G` are `1 / √3`, every permutation matrix maximizes the trace, and
three of the six are not optimum, with `J = 6`.

The conclusion holds exactly when every permutation of the nodes of `G` that preserves the rows of `Ū_G` is an automorphism
of `G` ([`method_correct`](../../Umeyama1988/Section3/Undirected.lean#L93), and [`directed_method_correct`](../../Umeyama1988/Section4/Directed.lean#L99) for the matrix `W̄_G`). For this, it is enough that the rows of
`Ū_G` are distinct. The condition depends on `G` only, and not on the choice of the signs of the eigenvectors.

It can be read without eigenvectors. When the eigenvalues are distinct, two rows `i` and `j` of `Ū_G` are equal if and only
if `(A_Gᵏ)ᵢᵢ = (A_Gᵏ)ⱼⱼ` for all `k`, since the squares of the entries of a row are the coefficients of the powers of the
eigenvalues in these numbers. In spectral graph theory such nodes are called cospectral ([Fuhlbrück, Köbler, Verbitsky and
Zhukovskii](https://arxiv.org/abs/2409.03690), Lemma 2.3, for graphs with weights `0` and `1`). Two nodes are cospectral when an automorphism maps one to the
other, which is what happens in the path. For a directed graph, the same holds with `E_G` and `W̄_G` for `A_G` and `Ū_G`, and the rotations of the
directed cycle make its three nodes cospectral. (This remark is not formalized.)

The failure does not need a symmetry. The graph on the nodes `0` to `7` with the edges 03, 04, 07, 12, 16, 17, 23, 26, 34, 35, 46 and 57 has distinct
eigenvalues and no automorphism but the identity, and its nodes `0` and `2` are cospectral. The permutation that exchanges them has the trace `8`, which
is the maximum, and the criterion `16` (an exact computation outside Lean).

The paper also says that "it is possible to apply the same method proposed here to the graph isomorphism problem" (p. 695). A matching that
the method returns can fail to be an isomorphism, as for the path, although the graphs are isomorphic. If its criterion is `0`, it is an isomorphism.

Among the graphs with weights `0` and `1`, without a direction, and with distinct eigenvalues, the condition holds for
all of those with two or three nodes, for 18 of the 30 labelled graphs with four nodes, and for 450 of the 750 with five
nodes (a computation outside Lean, with an exact test of the equality of rows). For large graphs, the exceptions are rare. In
a uniformly random graph with weights `0` and `1`, without a direction, the eigenvalues are distinct ([Tao and
Vu](https://arxiv.org/abs/1412.1438)) and no two nodes are cospectral ([Fuhlbrück, Köbler, Verbitsky and
Zhukovskii](https://arxiv.org/abs/2409.03690), a preprint), each with a probability that tends to `1` with the number of nodes. The rows of
`Ū_G` are then distinct, and the paper's conclusion for isomorphic graphs holds for almost all graphs. (These two results are cited, not
formalized.)

### E5. Nearly isomorphic graphs (abstract, pp. 695, 698 and 699)

The abstract says that "a matching close to the optimum one can be found efficiently when the graphs are sufficiently close
to each other", and Section III that "it can be expected that the permutation matrix `P` which maximizes `tr(Pᵀ Ū_H Ū_Gᵀ)` will
be very close to the optimum permutation matrix when `G` and `H` are nearly isomorphic". By E4 this can fail even for
`H = G`. Under the condition of E4 it is true in a strong form ([`nearly_isomorphic`](../../Umeyama1988/Section3/Undirected.lean#L112), [`directed_nearly_isomorphic`](../../Umeyama1988/Section4/Directed.lean#L114)): there
is an `ε > 0`, which depends on `G` only, such that if some matching has a criterion less than `ε`, then it is optimum, and
the matchings that the method can return are the optimum ones. The value of `ε` is not made explicit.

### E6. The two components (p. 699)

After Equation (42), `J'(P) = ‖P A_GS Pᵀ - A_HS‖² + ‖P A_GN Pᵀ - A_HN‖²`: "a permutation matrix `P` which minimizes `J'(P)` is the
permutation matrix which minimizes the differences of the symmetric and the skew-symmetric components of adjacency
matrices at the same time". It minimizes the sum of the two differences. In general no matrix minimizes both: for the
graph `G` with the arc from 3 to 2, and `H` with the arcs from 2 to 3, from 3 to 1 and from 3 to 2, all of weight `1`, the least
symmetric difference is `1` and the least skew-symmetric one is `0`, and they are attained by different permutations
([`components_counterexample`](../../Umeyama1988/Section4/Counterexample.lean#L96)).

### E7. The criterion for directed graphs (p. 699)

"This matrix `P` is not, in general, the optimum permutation matrix which minimizes `J(P)` in (3). However, we adopt here
`J'(P)` as a criterion instead of `J(P)` because of its simplicity." It adds that `J'(P)` "is usually equivalent to `J(P)` when `G` and `H` are nearly isomorphic, and they are
exactly equivalent when `G` and `H` are isomorphic or if `G` and `H` are not isomorphic, but undirected". The two criteria are equal for all graphs and all
matchings ([`hermitianCriterion_eq`](../../Umeyama1988/Section4/Criterion.lean#L79)): the symmetric and the skew-symmetric component of a real matrix are orthogonal, so
that `‖S‖² + ‖N‖² = ‖S + N‖²`. The method for directed graphs therefore approximates the problem of Section II itself, which is
better than the paper says. The two criteria are also equal over the orthogonal matrices, by the same argument. They differ in general over the unitary
matrices, to which the paper extends `J'`.

### E8. The noise of the experiments (p. 701)

The weights of `H` are those of `G`, uniformly distributed in `[0, 1]`, plus a noise uniformly distributed in `[-ε, ε]`.
They can be negative, and the weighting functions of Section II are nonnegative. Nothing in the paper depends on the sign of the
weights. Equation (58) is stated for matrices ([`equation58`](../../Umeyama1988/Section5.lean#L50)), and it does not need the noises to be independent.

### E9. Typos

- p. 696: "will not effect" for "will not affect".
- p. 697: in Equation (23), the transpose of `U_G` is missing: `tr(P̂ᵀ U_H Ŝ U_Gᵀ) = tr(P̂ᵀ P̂)`.
- p. 698: Equation (24) should read `tr(P̂ᵀ Ū_H Ū_Gᵀ) = n`. As printed, with `≤ n`, it repeats (22), and the next sentence uses the
  equality.
- p. 698: the third eigenvalue in (27) is printed `-4.83`, and is `-4.8247…`, that is, `-4.82`. Every other entry of the
  tables (27) to (31) and (50) to (56) agrees with the exact value to the printed decimals, for a choice of the signs, or in
  Section IV of the factors of absolute value `1`, of the eigenvectors.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| p. 698, isomorphic graphs | every permutation of the nodes that preserves the rows of `Ū_G` is an automorphism of `G` (E4) | the path on four nodes, [`path_counterexample`](../../Umeyama1988/Section3/Counterexamples.lean#L31) | [`method_correct`](../../Umeyama1988/Section3/Undirected.lean#L93): the condition is equivalent to the conclusion |
| p. 699, isomorphic directed graphs | the same for `W̄_G` (E4) | the directed cycle on three nodes, [`directedCycle_counterexample`](../../Umeyama1988/Section4/Counterexample.lean#L38) | [`directed_method_correct`](../../Umeyama1988/Section4/Directed.lean#L99) |
| abstract, pp. 698 and 699, nearly isomorphic graphs | the same (E5) | the same, with `H = G` | the hypothesis `hrows` of [`nearly_isomorphic`](../../Umeyama1988/Section3/Undirected.lean#L112) and [`directed_nearly_isomorphic`](../../Umeyama1988/Section4/Directed.lean#L114) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Theorems 2 and 3 | the eigenvalues are distinct: the proof uses only that both lists are in decreasing order | the statements keep it, in [`IsEigendecomposition`](../../palomar/Umeyama1988/Challenge.lean#L107), which describes the paper's assumption for the whole method |
| Equations (14) to (24), and the same for directed graphs | the weights are nonnegative | the results in [`Umeyama1988/Spectral/`](../../Umeyama1988/Spectral) are about symmetric or Hermitian matrices, without a condition on the signs |

Distinct eigenvalues are needed for Equation (11): for `A = B = I` every orthogonal matrix attains the minimum.

## 6. How the formalization reads the paper

- The nodes of both graphs are `0, …, n - 1`, and a correspondence is a permutation `Φ` of them. `P(i, j)` is `1` when the node
  `j` of `G` corresponds to the node `i` of `H`. This agrees with Equation (3) and with the examples. The permutation `π` of
  Equations (17) and (18) is the inverse of `Φ`.
- A weighted graph has a nonnegative weight for each ordered pair of nodes. The weight of `(i, i)` is the weight of the node
  `i`. The paper's graphs have weights on the arcs only (`ArcsOnly`), and its remark on p. 696 admits weights on the nodes. The results
  hold for both, and the counterexamples have weights on the arcs only.
- Two graphs are isomorphic when `J(Φ) = 0` for some `Φ`, as on p. 696. For graphs with weights `0` and `1` this is the
  isomorphism of graphs ([`isomorphic_ofSimpleGraph_iff`](../../Umeyama1988/Section2.lean#L70)).
- An eigendecomposition is given, as in the paper: `A = U Λ U*` with `U` orthogonal or unitary, and the eigenvalues distinct and in decreasing
  order ([`IsEigendecomposition`](../../palomar/Umeyama1988/Challenge.lean#L107)). The results hold for every choice of the eigenvectors.
- The method is the set of its possible results: [`IsMethodOutput`](../../palomar/Umeyama1988/Challenge.lean#L120) holds of `Φ` when its matrix maximizes the trace. The
  paper does not say which maximizing matrix the Hungarian method returns.
- Sections III and IV make the same argument over the real and over the complex numbers. It is proved once, for both, in
  [`Umeyama1988/Spectral/`](../../Umeyama1988/Spectral).
- "Nearly isomorphic" has no definition in the paper. It is read as: some matching has a criterion less than a bound that
  depends on `G`.
- The running time is the number of steps of a program on a random-access machine with unit costs ([`Runs`](../../palomar/Umeyama1988/Challenge.lean#L217)). It has
  registers and arrays of natural numbers, which can be addresses, and of real numbers, which it can add, subtract and
  compare. On natural numbers a program can only add or subtract one. `O(n³)` says that one program and one constant work
  for every `n > 0` and every matrix. The computation of the eigenvectors is not part of the claim, and the paper gives no time for it.
  The program is written for the real RAM of the library [Algorithm Analysis](https://github.com/vltanh/lean4-algorithm-analysis), which has
  these operations and others, and [`Umeyama1988/Machine.lean`](../../Umeyama1988/Machine.lean) translates it to this machine, with the same number of steps.
- The tables of the examples are inequalities: each printed entry is within half a unit of its last decimal of the exact
  one. For the matrices of eigenvectors, some eigendecomposition agrees with the table. For the matrices of absolute
  values and their products, all do. The proofs use rational approximations, checked by the kernel.
- In Equation (58), the supposition "that the optimum matching is not affected by adding noise" is that the shuffle is almost
  surely an optimum matching.

The statements that correct the paper are [`method_correct`](../../Umeyama1988/Section3/Undirected.lean#L93) and [`directed_method_correct`](../../Umeyama1988/Section4/Directed.lean#L99) (E4), [`nearly_isomorphic`](../../Umeyama1988/Section3/Undirected.lean#L112) and
[`directed_nearly_isomorphic`](../../Umeyama1988/Section4/Directed.lean#L114) (E5), [`components_counterexample`](../../Umeyama1988/Section4/Counterexample.lean#L96) (E6), [`hermitianCriterion_eq`](../../Umeyama1988/Section4/Criterion.lean#L79) (E7), and [`equation23`](../../Umeyama1988/Spectral/Isomorphic.lean#L137), [`equation24`](../../Umeyama1988/Spectral/Isomorphic.lean#L149) and
[`equation27`](../../Umeyama1988/Section3/Example.lean#L85) (E9).

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| The method for isomorphic graphs, [`method_correct`](../../Umeyama1988/Section3/Undirected.lean#L93) and [`directed_method_correct`](../../Umeyama1988/Section4/Directed.lean#L99) | since the matrix of an isomorphism maximizes the trace, a matrix that maximizes it is optimum | the case of equality in (22): the trace is `n` if and only if corresponding rows of `Ū_G` and `Ū_H` are equal | the argument is wrong, and the conclusion false | E4 |
| Nearly isomorphic graphs, [`nearly_isomorphic`](../../Umeyama1988/Section3/Undirected.lean#L112) and [`directed_nearly_isomorphic`](../../Umeyama1988/Section4/Directed.lean#L114) | none ("it can be expected") | eigenvalues and eigenvectors depend continuously on the matrix, by an estimate from the residual and the gap between the eigenvalues; there are finitely many permutations | the paper gives no argument | E5 |
| Equation (11), and the minimizers of Theorem 3, [`equation11`](../../Umeyama1988/Section3/Undirected.lean#L53) | "given from Theorem 2" | the case of equality for doubly stochastic matrices | a gap | E2 |
| Equation (15), [`IsEigendecomposition.eq_of_conj_eq`](../../Umeyama1988/Spectral/Isomorphic.lean#L29) | `Λ_G = Λ_H` is used without a word | the two matrices have the same characteristic polynomial, and their eigenvalues are in the same order | a gap | E3 |

The formalization also gives arguments for true claims that the paper states without one:

- that the eigenvalues become distinct after a perturbation ([`multiple_eigenvalues`](../../Umeyama1988/Section3/Undirected.lean#L126)): the first node of a path is a cyclic vector of its
  adjacency matrix, so that `A + t C`, where `C` is the adjacency matrix of the path on the nodes, has distinct eigenvalues
  for all but finitely many `t`;
- that a matching optimum after a small change was optimum before it ([`small_perturbations`](../../Umeyama1988/Section3/Undirected.lean#L156)): the criterion is continuous, and there
  are finitely many matchings;
- that hill climbing ends ([`hill_climbing`](../../Umeyama1988/Section5.lean#L93)): the criterion decreases, and there are finitely many matchings.

Equation (22) is proved for every permutation matrix, and (23) and (24) for the matrix of an isomorphism, for any choice of the eigenvectors. Theorem 3, whose proof the paper leaves out
as similar to that of Theorem 2, is proved by the same lemmas.

## 8. What each result depends on

The results that use a result from prior work are listed here. All the others depend on Mathlib only.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](../../Umeyama1988/Spectral/Minimum.lean#L26) | [`External.HoffmanWielandt1953.sum_sub_sq_le`](../../Umeyama1988/External/HoffmanWielandt1953/Hermitian.lean#L40) |
| Equation (9) | [`IsEigendecomposition.le_norm_conj_sub_sq`](../../Umeyama1988/Spectral/Minimum.lean#L103) | [`External.HoffmanWielandt1953.sum_sub_sq_le`](../../Umeyama1988/External/HoffmanWielandt1953/Hermitian.lean#L40) |
| Theorem 2 | [`theorem2`](../../Umeyama1988/Section3/Undirected.lean#L33) | [`External.HoffmanWielandt1953.sum_sub_sq_le`](../../Umeyama1988/External/HoffmanWielandt1953/Hermitian.lean#L40) |
| Equation (11) | [`equation11`](../../Umeyama1988/Section3/Undirected.lean#L53) | [`External.HoffmanWielandt1953.sum_sub_sq_le`](../../Umeyama1988/External/HoffmanWielandt1953/Hermitian.lean#L40) |
| Theorem 3 | [`theorem3`](../../Umeyama1988/Section4/Directed.lean#L26), [`theorem3_minimizers`](../../Umeyama1988/Section4/Directed.lean#L38) | [`External.HoffmanWielandt1953.sum_sub_sq_le`](../../Umeyama1988/External/HoffmanWielandt1953/Hermitian.lean#L40) |
| p. 698, the running time | [`method_running_time`](../../Umeyama1988/Section3/Hungarian.lean#L21) | [`External.PapadimitriouSteiglitz1982.hungarian`](../../Umeyama1988/External/PapadimitriouSteiglitz1982/Basic.lean#L56) |

The other claims of the paper and their Lean names:

| Claim | Lean |
| --- | --- |
| Equations (1), (3), (4) | [`equation1`](../../Umeyama1988/Section2.lean#L22), [`criterion_eq`](../../Umeyama1988/Section2.lean#L30), [`equation4`](../../Umeyama1988/Section2.lean#L46) |
| pp. 695 and 696: the graph isomorphism problem; weights on the nodes | [`isomorphic_ofSimpleGraph_iff`](../../Umeyama1988/Section2.lean#L70), [`criterion_eq_arcs_add_nodes`](../../Umeyama1988/Section2.lean#L89) |
| p. 696: permutation matrices are orthogonal; multiple eigenvalues; small perturbations | [`permutationMatrix_mem_unitaryGroup`](../../Umeyama1988/PermutationMatrix.lean#L38), [`multiple_eigenvalues`](../../Umeyama1988/Section3/Undirected.lean#L126), [`small_perturbations`](../../Umeyama1988/Section3/Undirected.lean#L156), [`perturbation_counterexample`](../../Umeyama1988/Section3/Counterexamples.lean#L106) |
| Equations (10), (15), (16) | [`IsEigendecomposition.norm_minimizer_conj_sub_sq`](../../Umeyama1988/Spectral/Minimum.lean#L116), [`IsEigendecomposition.equation15`](../../Umeyama1988/Spectral/Isomorphic.lean#L50), [`IsEigendecomposition.equation16`](../../Umeyama1988/Spectral/Isomorphic.lean#L88) |
| Equations (18) to (24) | [`equation18`](../../Umeyama1988/Spectral/Isomorphic.lean#L98), [`equation20`](../../Umeyama1988/Spectral/Isomorphic.lean#L109), [`equation21`](../../Umeyama1988/Spectral/Isomorphic.lean#L118), [`equation22`](../../Umeyama1988/Spectral/Isomorphic.lean#L128), [`equation23`](../../Umeyama1988/Spectral/Isomorphic.lean#L137), [`equation24`](../../Umeyama1988/Spectral/Isomorphic.lean#L149) |
| p. 698: the matrix of an isomorphism maximizes the trace | [`isMethodOutput_of_eq_zero`](../../Umeyama1988/Spectral/Isomorphic.lean#L159), [`isomorphic`](../../Umeyama1988/Section3/Undirected.lean#L72) |
| p. 698: the method; nearly isomorphic graphs; the assignment problem | [`path_counterexample`](../../Umeyama1988/Section3/Counterexamples.lean#L31), [`method_correct`](../../Umeyama1988/Section3/Undirected.lean#L93), [`nearly_isomorphic`](../../Umeyama1988/Section3/Undirected.lean#L112), [`assignment`](../../Umeyama1988/PermutationMatrix.lean#L104) |
| Section III-B | [`equation27`](../../Umeyama1988/Section3/Example.lean#L85), [`equation28`](../../Umeyama1988/Section3/Example.lean#L93), [`equation29`](../../Umeyama1988/Section3/Example.lean#L127), [`equation30`](../../Umeyama1988/Section3/Example.lean#L138), [`equation31`](../../Umeyama1988/Section3/Example.lean#L159), [`equation32`](../../Umeyama1988/Section3/Example.lean#L173), [`example_undirected`](../../Umeyama1988/Section3/Example.lean#L181) |
| Equations (33) to (40), (42) | [`equation33`](../../Umeyama1988/Section4/Criterion.lean#L21), [`isHermitian_hermitian`](../../Umeyama1988/Section4/Criterion.lean#L40), [`equation42`](../../Umeyama1988/Section4/Criterion.lean#L61) |
| p. 699: the two components; the two criteria; multiple eigenvalues | [`components_counterexample`](../../Umeyama1988/Section4/Counterexample.lean#L96), [`hermitianCriterion_eq`](../../Umeyama1988/Section4/Criterion.lean#L79), [`directed_multiple_eigenvalues`](../../Umeyama1988/Section4/Directed.lean#L54) |
| p. 699: the method for directed graphs | [`directed_isomorphic`](../../Umeyama1988/Section4/Directed.lean#L86), [`directedCycle_counterexample`](../../Umeyama1988/Section4/Counterexample.lean#L38), [`directed_method_correct`](../../Umeyama1988/Section4/Directed.lean#L99), [`directed_nearly_isomorphic`](../../Umeyama1988/Section4/Directed.lean#L114) |
| Section IV-B | [`equation50`](../../Umeyama1988/Section4/Example.lean#L39), [`equation51`](../../Umeyama1988/Section4/Example.lean#L49), [`equation52`](../../Umeyama1988/Section4/Example.lean#L154), [`equation53`](../../Umeyama1988/Section4/Example.lean#L165), [`equation54`](../../Umeyama1988/Section4/Example.lean#L215), [`equation55`](../../Umeyama1988/Section4/Example.lean#L226), [`equation56`](../../Umeyama1988/Section4/Example.lean#L248), [`equation57`](../../Umeyama1988/Section4/Example.lean#L262), [`example_directed`](../../Umeyama1988/Section4/Example.lean#L270) |
| Section V | [`equation58`](../../Umeyama1988/Section5.lean#L50), [`hill_climbing`](../../Umeyama1988/Section5.lean#L93) |

The route check, [`scripts/route_check.py`](../../scripts/route_check.py), finds that every proof uses the results that the
paper's proof cites, except for the differences recorded with their reasons in
[`route_differences.tsv`](route_differences.tsv).

## 9. Not formalized

These are not mathematical claims:

- the results of the simulations of Section V (Tables I to IV), and what the paper concludes from them on the quality and the
  speed of the methods, in Sections V and VI. That the proposed method "almost always gives the real optimum matching" for
  `ε ≤ 0.1` (p. 701) stands beside 37 of 50 trials in Table I, for `n = 7` and `ε = 0.10`;
- that distinct eigenvalues are "not a strong assumption for real data" (p. 696);
- that the matching "gives a good initial correspondence" for hill climbing or relaxation methods when the graphs are not nearly
  isomorphic (pp. 698 and 703);
- the remark on the complexity of the graph isomorphism problem, from [6] (p. 695).

## 10. The paper in the literature

The search was made on 2026-12-26, with web searches and the records of Crossref, for work before and after the paper on
matching by eigendecompositions, for errata, for counterexamples, and for formalizations. The works listed here are those closest to
the paper's results. Where only an abstract could be read, this is said.

### Before the paper

- Umeyama had published [*Weighted graph matching algorithms using eigen-decomposition
  approach*](https://global.ieice.org/en_transactions/transactions/10.1587/e70-e_9_809/_p) in 1987 (Transactions of the IEICE,
  E70-E(9), 809–816), a year before this paper, which does not mention it. Only an extract of its abstract could be read: it uses the
  eigendecomposition of the adjacency matrix for undirected graphs, and for directed ones the singular value decomposition
  of the incidence matrix, not the Hermitian matrix of Section IV.
- [Hoffman and Wielandt (1953)](https://doi.org/10.1215/S0012-7094-53-02004-3) proved Theorem 1, for normal matrices (Section 2).
- [Schönemann (1968)](https://doi.org/10.1007/BF02289673) (Psychometrika 33(1), 19–33) treats the problem of Theorem 2, the "two-sided orthogonal
  Procrustes problem". By its abstract, which alone was read, it derives "a least squares method for approximating a given symmetric matrix `B` by another
  matrix […] which is orthogonally similar to a second given matrix `A`". Klus and Sahai (below) state Theorem 2 with the minimizers (11), for distinct
  eigenvalues, and refer to it for the proof. The paper does not mention it.
- [Finke, Burkard and Rendl (1987)](https://doi.org/10.1016/S0304-0208%2808%2973232-8) relaxed the quadratic assignment
  problem from permutation matrices to orthogonal ones, as [Hadley, Rendl and Wolkowicz
  (1992)](https://doi.org/10.1287/moor.17.3.727) and Fan, Mao, Wu and Xu (below) report. The minimum of `J` is a quadratic assignment problem, since
  `J(P) = ‖A_G‖² + ‖A_H‖² - 2 tr(P A_G Pᵀ A_Hᵀ)`. The paper does not mention this work, which was not read.
- The isomorphism of graphs whose eigenvalues have bounded multiplicity can be decided in polynomial time ([Babai, Grigoryev
  and Mount 1982](https://doi.org/10.1145/800070.802206)). In particular, for graphs with distinct eigenvalues, as the paper assumes, isomorphism is
  decided in polynomial time. This work was not read beyond its title and record. For distinct eigenvalues the result is attributed to an unpublished
  manuscript of Leighton and Miller, *Certificates for graphs with distinct eigenvalues* (1979), which was not read either.

### Concurrent work

None was found besides the relaxation of the quadratic assignment problem, a year earlier.

### Since the paper

- The least and the greatest value of `tr(A X B Xᵀ)` over the orthogonal matrices `X` are given by Theorem 2.1 of [Hadley,
  Rendl and Wolkowicz (1992)](https://doi.org/10.1287/moor.17.3.727), who attribute it to Rendl and Wolkowicz. The greatest
  value is Theorem 2 without distinct eigenvalues.
- [Zhao, Luo, Tang and Ma (2007)](https://doi.org/10.1007/978-3-540-74171-8_131), a conference paper of which only extracts of the abstract could be
  read, say that the method is guaranteed to work well only under three conditions: the graphs are nearly isomorphic, the eigenvalues of each
  adjacency matrix are single and isolated enough from each other, and the rows of the matrices of absolute values are not too similar to
  each other. The third condition is related to that of E4. The condition of E4 is weaker, since equal rows are harmless when
  the permutations that they allow are automorphisms, and it is necessary for isomorphic graphs.
- [Zaslavskiy, Bach and Vert (2009)](https://doi.org/10.1109/TPAMI.2008.245) (IEEE TPAMI 31(12), 2227–2242) follow a path from a convex relaxation to a
  concave one. In their simulations, Umeyama's method is the fastest. There, and in their application to images, it has larger matching
  errors.
- [Aflalo, Bronstein and Kimmel (2015)](https://doi.org/10.1073/pnas.1401651112) (PNAS 112(10), 2942–2947) show that a convex relaxation finds
  the isomorphism of "friendly" graphs: distinct eigenvalues, and no eigenvector orthogonal to the vector of ones. [Fiori and
  Sapiro (2015)](https://doi.org/10.1093/imaiai/iav002) (Information and Inference 4(1), 63–76) weaken this condition, and note that for a graph with
  distinct eigenvalues every automorphism has order at most two.
- [Fan, Mao, Wu and Xu (2023)](https://doi.org/10.1007/s10208-022-09570-y) (Foundations of Computational Mathematics 23, 1511–1565;
  [preprint of 2019](https://arxiv.org/abs/1907.08880)) use all the pairs of eigenvectors, and prove that their method recovers the matching of two
  correlated Gaussian matrices when the noise is at most of the order of `1 / log n`. In their preprint they write that Umeyama's
  method succeeds without noise, for the random matrices of their model, and that in their experiments, on Erdős–Rényi graphs, it fails when the
  noise exceeds the order of `n^(-1/4)`.
- [Gong and Li](https://arxiv.org/abs/2402.15095) (preprint, 2024, revised in 2026) prove that a method that they call the Umeyama algorithm recovers
  the matching of two correlated Gaussian geometric models of dimension `d`, for `5 ≤ d = O(log n)`, when the noise is `o(d⁻³ n^(-2/d))`. It maximizes over all choices of the
  signs of the `d` eigenvectors instead of taking absolute values.
- For uniformly random graphs with weights `0` and `1`, [Tao and Vu (2014)](https://arxiv.org/abs/1412.1438) prove that the eigenvalues are distinct,
  and [Fuhlbrück, Köbler, Verbitsky and Zhukovskii (2024)](https://arxiv.org/abs/2409.03690), in a preprint, that no two nodes are cospectral, with a
  probability that tends to `1`. Together they give the condition of E4 for almost all graphs.
- [Klus and Sahai (2018)](https://arxiv.org/abs/1411.0969) (Information and Inference 7(4), 689–706) test isomorphism by assignment problems on the
  entries of the eigenvectors, with absolute values for the eigenvectors whose sign is ambiguous. For a graph with distinct eigenvalues and a nontrivial
  automorphism, they write that "taking absolute values prevents conflicting information about possible assignments, but also results in spurious
  solutions" (Example 3.11). This is the failure of E4, in a method close to the paper's, which they do not cite. For repeated
  eigenvalues they perturb the matrices and repeat the assignment.
- [Sharma, Horaud and Mateus](https://arxiv.org/abs/2106.11166) (a chapter of a book of 2012) report the paper's conclusion without a reservation: "Umeyama
  concludes that when the two graphs are isomorphic, the optimum permutation matrix maximizes" the trace, "and this can be solved by the
  Hungarian algorithm". They add that the method holds "only weakly" for large and sparse graphs, whose symmetries cause multiple eigenvalues.

The search found no erratum, no work that states the failure of E4 for the paper's own method, and none that states the equality of `J` and `J'`. This does not show
that there is none.

### Formalizations

- No other formalization of the paper was found.
- For the theorem of Hoffman and Wielandt, the page of a [benchmark problem on a related theorem of Lidskii and
  Last](https://lean-lang.org/eval/problems/lidskii_last/) says that "mathlib has no Lidskii, Ky Fan, or Hoffman-Wielandt perturbation
  bounds". The [Atlas](https://rammalahmad.github.io/atlas/docs/Atlas/HighDimensionalStatistics/code/Chapter4/Background_Hoffman_Wielandt.html) project states
  a version for singular values without a proof. Neither was used.
- Abdulaziz, Ammer and Madlener, [*Formal Primal-Dual Algorithm
  Analysis*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol382-itp2026/LIPIcs.ITP.2026.33/LIPIcs.ITP.2026.33.pdf) (ITP 2026), verify in Isabelle/HOL an
  executable Hungarian method for bipartite graphs. They give its running time, `O(n (n + m) log n)`, which they "did not
  formally verify". It was not used here.

## 11. What's next

### Open directions

- **An explicit bound for nearly isomorphic graphs.** [`nearly_isomorphic`](../../Umeyama1988/Section3/Undirected.lean#L112) gives an `ε` that depends on `G`. The proof bounds the change of the
  eigenvectors by the residual over the gap between the eigenvalues, so that an explicit `ε` in terms of the least gap and of the least distance between different
  rows of `Ū_G` should follow. What stands in the way is to keep the constants small.
- **Graphs of different sizes.** The paper leaves this open (p. 703). Relaxations that add variables or nodes treat it approximately (Gold and
  Rangarajan 1996; Zaslavskiy, Bach and Vert 2009, Section 3.8). An analogue of Theorem 2 would replace the orthogonal matrices by the matrices with orthonormal
  columns, for which the eigenvalues interlace.

### Simpler proofs

- **Theorem 2 without Theorem 1.** `‖Q A Qᵀ - B‖²` is `∑ᵢⱼ |Wᵢⱼ|² (αⱼ - βᵢ)²` for `W = U_Bᵀ Q U_A`, a linear function of a doubly stochastic matrix. Birkhoff's theorem and
  the rearrangement inequality then give the minimum, and the case of equality gives Equation (11) at the same time. The paper cites Theorem 1, whose proof here
  makes this argument. Both parts are in Lean: the minimum in the proof of [`External.HoffmanWielandt1953.sum_sub_sq_le`](../../Umeyama1988/External/HoffmanWielandt1953/Hermitian.lean#L40), and the case of equality in
  [`IsEigendecomposition.exists_eq_of_norm_conj_sub_sq_le`](../../Umeyama1988/Spectral/Minimum.lean#L142).
- **Equation (24) without (18) to (23).** `Ū_H` is `P Ū_G` by Equation (15), since the entries of `S` have the absolute value `1`. So
  `tr(Pᵀ Ū_H Ū_Gᵀ) = tr(Ū_G Ū_Gᵀ) = n`, because the rows of `U_G` are unit vectors. That `P̂` maximizes the trace still needs (21) and (22). The
  argument shows that corresponding rows are equal, on which E4 rests. It was checked on paper.

### The formalization

- [`Umeyama1988/Basic/`](../../Umeyama1988/Basic) and `External.HoffmanWielandt1953` could go to Mathlib: the minimum of a linear function on the doubly
  stochastic matrices, the doubly stochastic matrix of a unitary one, and the inequality of Hoffman and Wielandt, whose general case is about normal
  matrices.
- The Hungarian method, [`External.PapadimitriouSteiglitz1982.hungarian`](../../Umeyama1988/External/PapadimitriouSteiglitz1982/Basic.lean#L56), can serve other papers that solve an assignment problem.
- The remark of E4 on cospectral nodes could be proved with the Vandermonde matrix of the eigenvalues, which
  [`Umeyama1988/Spectral/Distinct.lean`](../../Umeyama1988/Spectral/Distinct.lean) uses for another purpose.
