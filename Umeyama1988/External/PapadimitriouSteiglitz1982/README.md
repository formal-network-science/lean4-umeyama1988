# The Hungarian method: Papadimitriou and Steiglitz 1982

Christos H. Papadimitriou and Kenneth Steiglitz, *Combinatorial Optimization: Algorithms and
Complexity*, Prentice-Hall, 1982. It is reference [9] of the paper.

The paper uses it in Section III: the permutation that its method returns is a solution of an assignment
problem, which "can be solved by the Hungarian method, running in O(n³) time".

## The statement

The book was not read. The statement, [`hungarian`](../../../palomar/Umeyama1988/Challenge.lean#L434) in [`Basic.lean`](Basic.lean), is the one the paper
gives: there are a program `P` and a constant `C` such that, for every `n > 0` and every real matrix `x` of
size `n`, the program `P`, started on a memory that holds `n` and `x`, halts within `C n³` steps, and its
array `p` then holds a permutation `σ` for which the sum of the entries `x i (σ i)` is largest.

The time is counted on the machine of the paper's definitions ([`Defs.lean`](../../Defs.lean)), a
random-access machine with registers and arrays of natural and of real numbers. An assignment or a test is
one step. The machine adds, subtracts and compares real numbers, and has no multiplication; on natural
numbers it has only the successor and the predecessor. The program is the same for all `n`, and nothing is
supposed of the other registers and arrays at its start.

## The argument

It is the primal-dual method in the form that keeps, for each column outside the alternating tree, its least
slack, which brings the time from `O(n⁴)` to `O(n³)`. How the book presents the method was not compared.

1. Potentials `u` and `v` with `x i j ≤ u i + v j` for all `i` and `j` certify optimality: the sum of a
   permutation is at most `∑ u + ∑ v`, with equality when all its entries are tight, `x i j = u i + v j`.
   The first potentials are the largest entries of the rows, and `v = 0`.
2. The rows are inserted one at a time, and the rows inserted are matched along tight entries. To insert a
   row, a tree of alternating paths grows from it. In each iteration the potentials change by the least slack
   `δ` of a column outside the tree: the rows of the tree lose `δ` and its columns gain it, which keeps the
   potentials feasible and the matching and the tree tight. A column of slack `0` then either is free, and the
   search ends, or enters the tree with its row.
3. The tree always leaves a column outside, because its columns have distinct rows, all inserted before. So
   there are at most `n` iterations, of `O(n)` steps each.
4. The augmentation moves rows along the path from the free column to the root. In between, one column is a
   hole, and the other columns, the root among them, hold the inserted rows. The hole moves to columns of
   smaller rank in the tree, so there are at most `n` moves.

The row that is being inserted is the row of an additional column, the root, with the number `n`. The indices
`n i` of the first entries of the rows are computed once by counting, since the machine does not multiply.

| Module | Contents |
| --- | --- |
| [`Potentials.lean`](Potentials.lean) | feasible potentials, tight matchings, the alternating tree and the path, without the machine: `Tree.start`, `Tree.update`, `Tree.add`, `Path.step`, `Matching.isMaximum` |
| [`Program.lean`](Program.lean) | the program |
| [`Loops.lean`](Loops.lean) | what each loop over the columns does to the arrays, and its time |
| [`Search.lean`](Search.lean) | the insertion of a row: the search for a free column and the augmentation |
| [`Basic.lean`](Basic.lean) | the program is correct and halts within `78 n³` steps; the theorem |

The program is written for the real RAM of
[Algorithm Analysis](https://github.com/vltanh/lean4-algorithm-analysis), which has these operations and
others, and its time is proved with the program logic of that library. [`Machine.lean`](../../Machine.lean)
translates the program and its runs to the machine of the statement, with the same number of steps.
