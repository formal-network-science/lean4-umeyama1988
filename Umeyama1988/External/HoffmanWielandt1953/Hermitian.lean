module

public import Umeyama1988.Basic.Matrix.DoublyStochastic
public import Umeyama1988.Basic.Matrix.Unitary

/-! # The theorem of Hoffman and Wielandt, for Hermitian matrices

A. J. Hoffman and H. W. Wielandt, *The variation of the spectrum of a normal matrix*, Duke
Mathematical Journal 20 (1953), 37-39. For normal matrices `A` and `B` the eigenvalues can be numbered
so that `∑ᵢ |αᵢ - βᵢ|² ≤ ‖A - B‖²`. For Hermitian matrices the decreasing orders are such a numbering,
which is the form stated here.

The proof writes `‖A - B‖²` as a linear function of the doubly stochastic matrix of the numbers
`|Wᵢⱼ|²`, for a unitary matrix `W`; the least value of a linear function on the doubly stochastic
matrices is attained at a permutation matrix (Birkhoff), and among the permutations the identity
gives the least value (the rearrangement inequality). -/

@[expose] public section

namespace External.HoffmanWielandt1953

open Matrix
open scoped Matrix.Norms.Frobenius

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A B U V : Matrix (Fin n) (Fin n) 𝕜} {α β : Fin n → ℝ}

/-- The inequality for diagonalized matrices whose eigenvalues are in decreasing order. -/
theorem sum_sub_sq_le_of_diagonalization (hα : Antitone α) (hβ : Antitone β)
    (hU : U ∈ unitaryGroup (Fin n) 𝕜) (hV : V ∈ unitaryGroup (Fin n) 𝕜)
    (hA : A = U * diagonal (fun i => (α i : 𝕜)) * Uᴴ)
    (hB : B = V * diagonal (fun i => (β i : 𝕜)) * Vᴴ) :
    ∑ i, (α i - β i) ^ 2 ≤ ‖A - B‖ ^ 2 := by
  rw [frobenius_norm_sub_sq_eq hU hV hA hB]
  exact le_sum_mul_of_mem_doublyStochastic (c := fun i j => (α j - β i) ^ 2)
    (normSq_mem_doublyStochastic (mul_mem (Unitary.star_mem hV) hU))
    (sum_sub_sq_le_comp_perm hα hβ)

/-- **Hoffman and Wielandt** (`cited:hoffman-wielandt`), for Hermitian matrices: if `α₁ ≥ … ≥ αₙ` and `β₁ ≥ … ≥ βₙ` are the
eigenvalues of `A` and `B`, counted with multiplicity, then `∑ᵢ (αᵢ - βᵢ)² ≤ ‖A - B‖²`. -/
theorem sum_sub_sq_le (hA : A.IsHermitian) (hB : B.IsHermitian) (hα : Antitone α)
    (hβ : Antitone β) (hAα : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (α i : 𝕜)))
    (hBβ : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (β i : 𝕜))) :
    ∑ i, (α i - β i) ^ 2 ≤ ‖A - B‖ ^ 2 := by
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_diagonalization hAα
  obtain ⟨V, hV, hBV⟩ := hB.exists_unitary_diagonalization hBβ
  exact sum_sub_sq_le_of_diagonalization hα hβ hU hV hAU hBV

end External.HoffmanWielandt1953
