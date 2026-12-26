# The results the paper cites

One directory per source, `Umeyama1988/External/<Source>/`, with modules
`Umeyama1988.External.<Source>.…`,
declarations in the namespace `External.<Source>`, and a [`README.md`](README.md) giving the source, the
statement, and how the paper uses it. Each result is stated in its source's terms and proved
(formalize-math-paper, Phase 5). These modules import Mathlib, [`Umeyama1988/Basic/`](../Basic) and the libraries
this repository requires, not the paper's library. The exception is the machine on which running times are
counted: it is defined with the paper's definitions ([`Umeyama1988/Defs.lean`](../Defs.lean)), and
[`Umeyama1988/Machine.lean`](../Machine.lean) translates the programs of
[Algorithm Analysis](https://github.com/vltanh/lean4-algorithm-analysis) to it.

| Source | Result | Argument |
| --- | --- | --- |
| [`HoffmanWielandt1953/`](HoffmanWielandt1953) | the inequality between the eigenvalues of two Hermitian matrices | doubly stochastic matrices, Birkhoff's theorem, the rearrangement inequality |
| [`PapadimitriouSteiglitz1982/`](PapadimitriouSteiglitz1982) | the assignment problem in `O(n³)` steps, by the Hungarian method | primal-dual, with potentials and the least slack of each column |

A source that another repository of the collection already formalizes (lean4-netsci, a hub's
library, or the repository of a paper) is not formalized again: its statement here is proved from
that repository's theorem (lean4-netsci, docs/CONVENTIONS.md, Sections 4 and 6).
