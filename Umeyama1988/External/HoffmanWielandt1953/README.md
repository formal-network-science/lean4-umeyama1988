# The variation of the spectrum: Hoffman and Wielandt 1953

A. J. Hoffman and H. W. Wielandt, *The variation of the spectrum of a normal matrix*, Duke Mathematical Journal 20
(1953), 37-39, <https://doi.org/10.1215/S0012-7094-53-02004-3>. It is reference [8] of the paper, which states the
Hermitian case as Theorem 1 (p. 696).

## The statement

`sum_sub_sq_le`, in [`Hermitian.lean`](Hermitian.lean): if `A` and `B` are Hermitian matrices of size `n`, real or
complex, with the eigenvalues `α₁ ≥ … ≥ αₙ` and `β₁ ≥ … ≥ βₙ`, counted with multiplicity, then
`∑ᵢ (αᵢ - βᵢ)² ≤ ‖A - B‖²` for the Euclidean (Frobenius) norm. That `α` lists the eigenvalues of `A` is said by its
characteristic polynomial, `∏ᵢ (X - αᵢ)`.

The article was not read. Its theorem is about normal matrices, for some numbering of the eigenvalues; the paper uses
the Hermitian case, with both lists in decreasing order, and that is what is stated and proved here.

## The argument

1. `A = U diag(α) U*` and `B = V diag(β) V*` with unitary `U` and `V`. For `W = V* U`,
   `‖A - B‖² = ∑ᵢⱼ |Wᵢⱼ|² (αⱼ - βᵢ)²`.
2. The matrix of the `|Wᵢⱼ|²` is doubly stochastic, so it is an average of permutation matrices (Birkhoff's theorem, in
   Mathlib), and the sum is at least its least value on the permutation matrices.
3. Among the permutations, the identity gives the least value, because both lists are decreasing (the rearrangement
   inequality, in Mathlib).

The two general lemmas are in [`Basic/Matrix/`](../../Basic/Matrix).
