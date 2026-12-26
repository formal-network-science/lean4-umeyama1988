# General mathematics

Lemmas that say nothing about network science, filed by field as Mathlib files them
(`Combinatorics/`, `Probability/`, … in `Umeyama1988/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib.

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).

| Module | Contents |
| --- | --- |
| [`Matrix/DoublyStochastic.lean`](Matrix/DoublyStochastic.lean) | the least value of a linear function on the doubly stochastic matrices, and when only the identity attains it |
| [`Matrix/Unitary.lean`](Matrix/Unitary.lean) | the Euclidean norm under unitary matrices, and the doubly stochastic matrix of a unitary one |
