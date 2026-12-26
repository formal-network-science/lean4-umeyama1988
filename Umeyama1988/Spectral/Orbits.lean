module

public import Umeyama1988.Spectral.Isomorphic

/-! # Matchings that the method cannot distinguish from an automorphism

For `H = G`, a matching that sends every node to its image by an automorphism, which may depend on
the node, maximizes the trace. It need not be an automorphism, and then the method can return a
matching that is not optimum. -/

@[expose] public section

namespace Umeyama1988

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {A U U' : Matrix (Fin n) (Fin n) 𝕜} {α α' : Fin n → ℝ}

/-- If `|U(Φ(j), k)| = |U(j, k)|` for all `j` and `k`, then `Φ` maximizes the trace of the matchings of
the graph with itself. -/
theorem isMethodOutput_of_rows (hA : IsEigendecomposition A U α) (hA' : IsEigendecomposition A U' α')
    {Φ : Equiv.Perm (Fin n)} (h : ∀ j k, ‖U (Φ j) k‖ = ‖U j k‖) : IsMethodOutput U U' Φ := by
  have h1 : matrixCriterion A A 1 = 0 := matrixCriterion_eq_zero_iff.2 fun _ _ => rfl
  rw [isMethodOutput_iff_of_eq_zero hA hA' h1]
  intro j k
  rw [← h]
  exact norm_apply_eq_of_eq_zero hA hA' h1 (Φ j) k

/-- If `Φ` sends every node to its image by an automorphism, then it maximizes the trace of the
matchings of the graph with itself. -/
theorem isMethodOutput_of_orbit (hA : IsEigendecomposition A U α)
    (hA' : IsEigendecomposition A U' α') {Φ : Equiv.Perm (Fin n)}
    (h : ∀ j, ∃ ρ : Equiv.Perm (Fin n), matrixCriterion A A ρ = 0 ∧ ρ j = Φ j) :
    IsMethodOutput U U' Φ :=
  isMethodOutput_of_rows hA hA' fun j k => by
    obtain ⟨ρ, hρ, hj⟩ := h j
    rw [← hj]
    exact norm_apply_eq_of_eq_zero hA hA hρ j k

end Umeyama1988
